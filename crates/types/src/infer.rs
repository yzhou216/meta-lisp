// SPDX-FileCopyrightText: 2026 Yiyu Zhou <yiyu@yiyuzhou.io>
//
// SPDX-License-Identifier: GPL-3.0-or-later

//! Inference for resolved terms, patterns and recursive groups.

use std::{collections::HashMap as StandardMap, sync::Arc};

use imbl::{HashMap, OrdMap};
use meta_lisp_diagnostics::{Diagnostic, Span};
use meta_lisp_kernel::{
    BindingTable, ConstructorId, DataDeclaration, KernelType, Literal, ModuleId, Primitive,
    Resolution, TypeId, TypeTarget, VariableId,
};
use meta_lisp_resolver::{Clause, Definition, Group, Guard, Lambda, Pattern, Term};
use meta_lisp_tree::{Symbol, Syntax, SyntaxKind, serialization::sorted_map};
use serde::{Deserialize, Serialize};

use crate::{
    convert::{Conversion, Names, Unbound, lazy_in_place, misplaced_lazy},
    elaboration::{Typed, TypedClause, TypedDefinition, TypedGroup, TypedLambda},
    primitives::primitive_scheme,
    state::{Admission, Inferred, State},
    types::{Constant, Scheme, Type, TypeVariable},
};

/// What is known at a point of a program: the type of every variable and constructor in
/// scope, which data types admit equality, the arity of each data type, and the record of
/// every compiled module.
#[derive(Clone, Debug, Default, Serialize, Deserialize)]
pub struct Environment {
    #[serde(with = "sorted_map")]
    pub values: HashMap<VariableId, Scheme>,
    #[serde(with = "sorted_map")]
    pub constructors: HashMap<ConstructorId, Scheme>,
    #[serde(with = "sorted_map")]
    pub admission: Admission,
    #[serde(with = "sorted_map")]
    pub arities: HashMap<TypeId, usize>,
    #[serde(with = "sorted_map")]
    pub modules: HashMap<ModuleId, OrdMap<Symbol, Scheme>>,
}

impl Environment {
    /// Both environments, with the other's entries winning.
    pub fn union(&self, other: &Environment) -> Self {
        Self {
            values: other.values.clone().union(self.values.clone()),
            constructors: other.constructors.clone().union(self.constructors.clone()),
            admission: other.admission.clone().union(self.admission.clone()),
            arities: other.arities.clone().union(self.arities.clone()),
            modules: other.modules.clone().union(self.modules.clone()),
        }
    }

    /// The environment with every scheme in it canonical, as `Scheme::canonical` makes it.
    pub fn canonical(&self) -> Self {
        let canonical_schemes = |record: &OrdMap<Symbol, Scheme>| {
            record
                .iter()
                .map(|(name, scheme)| (name.clone(), scheme.canonical()))
                .collect::<OrdMap<_, _>>()
        };
        Self {
            values: self
                .values
                .iter()
                .map(|(id, scheme)| (*id, scheme.canonical()))
                .collect(),
            constructors: self
                .constructors
                .iter()
                .map(|(id, scheme)| (*id, scheme.canonical()))
                .collect(),
            admission: self.admission.clone(),
            arities: self.arities.clone(),
            modules: self
                .modules
                .iter()
                .map(|(id, record)| (id.clone(), canonical_schemes(record)))
                .collect(),
        }
    }

    /// The environment with a compiled module's record.
    pub fn with_module(&self, id: ModuleId, record: OrdMap<Symbol, Scheme>) -> Self {
        Self {
            modules: self.modules.update(id, record),
            ..self.clone()
        }
    }

    fn with_value(&self, id: VariableId, scheme: Scheme) -> Self {
        Self {
            values: self.values.update(id, scheme),
            ..self.clone()
        }
    }

    fn with_variables(&self, variables: &[(VariableId, Type)]) -> Self {
        variables
            .iter()
            .fold(self.clone(), |environment, (id, type_)| {
                environment.with_value(*id, Scheme::monomorphic(type_.clone()))
            })
    }
}

fn error(code: &'static str, message: impl Into<String>, span: Option<&Span>) -> Box<Diagnostic> {
    Box::new(Diagnostic::error(code, message).at_optional(span.cloned()))
}

/// A pattern's type, the variables it binds with their types, and the state after it.
type TypedPattern = Result<(Type, Vec<(VariableId, Type)>, State), Box<Diagnostic>>;

pub(crate) struct Checker<'module> {
    pub(crate) bindings: &'module BindingTable,
}

impl Checker<'_> {
    fn conversion<'context>(
        &'context self,
        environment: &'context Environment,
        parameters: &'context StandardMap<VariableId, Type>,
        unbound: Unbound,
        level: u32,
    ) -> Conversion<'context> {
        Conversion {
            bindings: self.bindings,
            parameters,
            arities: &environment.arities,
            unbound,
            level,
        }
    }

    /// A type written in an annotation, whose free names are ordinary type variables.  It may
    /// have `Lazy` only as the type of a function's parameter.
    fn annotation(
        &self,
        syntax: &meta_lisp_kernel::TypeSyntax,
        environment: &Environment,
        level: u32,
        state: State,
    ) -> Inferred<Type> {
        let parameters = StandardMap::new();
        let (type_, state, _) = self
            .conversion(environment, &parameters, Unbound::Variable, level)
            .convert(syntax, state, Names::new())?;
        if lazy_in_place(&type_, false) {
            Ok((type_, state))
        } else {
            Err(misplaced_lazy(syntax.span()))
        }
    }

    fn unify(
        &self,
        expected: &Type,
        found: &Type,
        environment: &Environment,
        span: Option<&Span>,
        state: State,
    ) -> Result<State, Box<Diagnostic>> {
        state.unify(expected, found, &environment.admission, span)
    }

    /// A variable's type at one of its uses, before a lazy value is forced.
    fn variable(
        &self,
        id: VariableId,
        name: &Symbol,
        span: Option<&Span>,
        environment: &Environment,
        level: u32,
        state: State,
    ) -> Result<(Type, Typed, State), Box<Diagnostic>> {
        match environment.values.get(&id) {
            Some(scheme) => {
                let (type_, instantiation, state) = state.instantiation(scheme, level);
                Ok((
                    type_,
                    Typed::Variable {
                        id,
                        name: name.clone(),
                        instantiation,
                    },
                    state,
                ))
            }
            None => Err(error("internal", format!("`{name}` has no type"), span)),
        }
    }

    /// A term's type, its typed elaboration, and the term with the delays and forces that
    /// laziness needs.  A term inferred without an expected type is used as a value, so a
    /// variable of type `Lazy t` is forced there and has type `t`.
    pub(crate) fn infer(
        &self,
        term: &Term,
        environment: &Environment,
        level: u32,
        state: State,
    ) -> Elaborated {
        match term {
            Term::Variable { id, name, span } => {
                let (type_, typed, state) =
                    self.variable(*id, name, span.as_ref(), environment, level, state)?;
                Ok(match state.shallow(&type_) {
                    Type::Lazy(value) => (
                        (*value).clone(),
                        Typed::Force(Arc::new(typed)),
                        Term::Force(Arc::new(term.clone())),
                        state,
                    ),
                    _ => (type_, typed, term.clone(), state),
                })
            }
            Term::Constructor(info, span) => match environment.constructors.get(&info.id) {
                Some(scheme) => {
                    let (type_, instantiation, state) = state.instantiation(scheme, level);
                    Ok((
                        type_,
                        Typed::Constructor {
                            info: info.clone(),
                            instantiation,
                        },
                        term.clone(),
                        state,
                    ))
                }
                None => Err(error(
                    "internal",
                    format!("the constructor `{}` has no type", info.name),
                    span.as_ref(),
                )),
            },
            Term::Primitive(primitive, _) => {
                let (type_, typed, state) = self.primitive(*primitive, level, state);
                Ok((type_, typed, term.clone(), state))
            }
            Term::PrimitiveRecord(record) => {
                let (type_, typed, state) = self.primitive_record(*record, level, state);
                Ok((type_, typed, term.clone(), state))
            }
            Term::Module(id) => {
                let fields = environment.modules.get(id).cloned().unwrap_or_default();
                let (fields, state) = fields.iter().fold(
                    (Vec::new(), state),
                    |(fields, state): (Vec<(Symbol, Type, Vec<Type>)>, State), (label, scheme)| {
                        let (field, instantiation, state) = state.instantiation(scheme, level);
                        (
                            fields
                                .into_iter()
                                .chain([(label.clone(), field, instantiation)])
                                .collect(),
                            state,
                        )
                    },
                );
                let type_ = Type::record(
                    fields
                        .iter()
                        .map(|(label, field, _)| (label.clone(), field.clone())),
                    None,
                );
                let typed = Typed::Module {
                    module: id.clone(),
                    fields: fields
                        .into_iter()
                        .map(|(label, _, instantiation)| (label, instantiation))
                        .collect(),
                };
                Ok((type_, typed, term.clone(), state))
            }
            Term::Literal(literal, _) => Ok((
                literal_type(literal),
                Typed::Literal(literal.clone()),
                term.clone(),
                state,
            )),
            Term::Apply {
                function,
                arguments,
                span,
            } => self.application(function, arguments, span, environment, level, state),
            Term::Lambda(lambda) => self.lambda(lambda, None, environment, level, state),
            Term::Let { groups, body } => self.block(groups, body, None, environment, level, state),
            Term::Record { fields, span } => {
                let (fields, typed_fields, elaborated_fields, state) =
                    self.labeled(fields, environment, level, state)?;
                Ok((
                    Type::record(fields, None),
                    Typed::Record(typed_fields.into()),
                    Term::Record {
                        fields: elaborated_fields.into(),
                        span: span.clone(),
                    },
                    state,
                ))
            }
            Term::Field {
                record,
                label,
                span,
            } => self.field(record, label, span, environment, level, state),
            Term::Update {
                record,
                fields,
                span,
            } => {
                let (record_type, typed_record, elaborated_record, state) =
                    self.infer(record, environment, level, state)?;
                let (fields, typed_fields, elaborated_fields, state) =
                    self.labeled(fields, environment, level, state)?;
                let (rest, state) = state.fresh_variable(level);
                let expected = Type::record(fields, Some(rest));
                let state =
                    self.unify(&expected, &record_type, environment, span.as_ref(), state)?;
                Ok((
                    record_type,
                    Typed::Update {
                        record: Arc::new(typed_record),
                        fields: typed_fields.into(),
                    },
                    Term::Update {
                        record: Arc::new(elaborated_record),
                        fields: elaborated_fields.into(),
                        span: span.clone(),
                    },
                    state,
                ))
            }
            // Annotation gives the type expected of the term, which guides its laziness; the typed
            // elaboration carries the type anyway
            Term::Annotate {
                term: annotated,
                annotation,
                span,
            } => {
                let (expected, state) = self.annotation(annotation, environment, level, state)?;
                let (found, typed, elaborated, state) =
                    self.infer_expecting(annotated, &expected, environment, level, state)?;
                let state = self.unify(&expected, &found, environment, span.as_ref(), state)?;
                Ok((
                    expected,
                    typed,
                    Term::Annotate {
                        term: Arc::new(elaborated),
                        annotation: annotation.clone(),
                        span: span.clone(),
                    },
                    state,
                ))
            }
            Term::Quote {
                template,
                splices,
                span,
            } => {
                // A splice of a list of trees, as `unquoteSplice` annotates its operand, puts
                // the trees among the items of the group around it; any other splice is one tree
                let (typed_splices, elaborated_splices, lists, state) = splices.iter().try_fold(
                    (Vec::new(), Vec::new(), Vec::new(), state),
                    |(typed_splices, elaborated_splices, lists, state), splice| {
                        let (found, typed_splice, elaborated_splice, state) =
                            self.infer(splice, environment, level, state)?;
                        let (is_list, state) = match state.shallow(&found) {
                            Type::Constant(Constant::List, elements) => (
                                true,
                                self.unify(
                                    &Type::tree(),
                                    &elements[0],
                                    environment,
                                    splice.span(),
                                    state,
                                )?,
                            ),
                            _ => (
                                false,
                                self.unify(
                                    &Type::tree(),
                                    &found,
                                    environment,
                                    splice.span(),
                                    state,
                                )?,
                            ),
                        };
                        Ok::<_, Box<Diagnostic>>((
                            typed_splices
                                .into_iter()
                                .chain([typed_splice])
                                .collect::<Vec<_>>(),
                            elaborated_splices
                                .into_iter()
                                .chain([elaborated_splice])
                                .collect::<Vec<_>>(),
                            lists.into_iter().chain([is_list]).collect::<Vec<_>>(),
                            state,
                        ))
                    },
                )?;
                if spliced_index(template).is_some_and(|index| lists[index]) {
                    return Err(Box::new(
                        Diagnostic::error(
                            "misplaced-splice",
                            "a list of trees can only be spliced among the items of a group",
                        )
                        .at_optional(span.clone())
                        .with_hint("put the splice inside a group, as in `quote (f unquoteSplice arguments)`"),
                    ));
                }
                let template = with_list_splices(template, &lists);
                Ok((
                    Type::tree(),
                    Typed::Quote {
                        template: template.clone(),
                        splices: typed_splices.into(),
                    },
                    Term::Quote {
                        template,
                        splices: elaborated_splices.into(),
                        span: span.clone(),
                    },
                    state,
                ))
            }
            Term::Delay(_) | Term::Force(_) => Err(error(
                "internal",
                "the type checker inserts delays and forces, so the terms it checks have none",
                term.span(),
            )),
        }
    }

    /// A term's type and elaboration where its context expects a type, which decides its
    /// laziness.  A term expected at `Lazy t` is delayed, unless it is a variable that already
    /// holds a thunk, and a lambda expected at a function type takes its parameters at the
    /// parameter types, lazy ones included.  The caller still unifies the expected type with
    /// the type found, so that a mismatch is reported where the caller reports it.
    fn infer_expecting(
        &self,
        term: &Term,
        expected: &Type,
        environment: &Environment,
        level: u32,
        state: State,
    ) -> Elaborated {
        match (state.shallow(expected), term) {
            (Type::Lazy(value), _) => self.delayed(term, &value, environment, level, state),
            (arrow @ Type::Arrow(..), Term::Lambda(lambda)) => {
                self.lambda(lambda, Some(&arrow), environment, level, state)
            }
            (_, Term::Let { groups, body }) => {
                self.block(groups, body, Some(expected), environment, level, state)
            }
            _ => self.infer(term, environment, level, state),
        }
    }

    /// A term where a lazy value of type `Lazy value` is expected.  A variable that holds a
    /// thunk passes it on unchanged, and any other term is checked against `value` and
    /// delayed.
    fn delayed(
        &self,
        term: &Term,
        value: &Type,
        environment: &Environment,
        level: u32,
        state: State,
    ) -> Elaborated {
        match term {
            Term::Variable { id, name, span } => {
                let (type_, typed, state) =
                    self.variable(*id, name, span.as_ref(), environment, level, state)?;
                match state.shallow(&type_) {
                    Type::Lazy(held) => {
                        let state = self.unify(value, &held, environment, term.span(), state)?;
                        Ok((Type::Lazy(held), typed, term.clone(), state))
                    }
                    _ => {
                        let state = self.unify(value, &type_, environment, term.span(), state)?;
                        Ok((
                            Type::Lazy(Arc::new(type_)),
                            Typed::Delay(Arc::new(typed)),
                            Term::Delay(Arc::new(term.clone())),
                            state,
                        ))
                    }
                }
            }
            _ => {
                let (found, typed, elaborated, state) =
                    self.infer_expecting(term, value, environment, level, state)?;
                let state = self.unify(value, &found, environment, term.span(), state)?;
                Ok((
                    Type::Lazy(Arc::new(found)),
                    Typed::Delay(Arc::new(typed)),
                    Term::Delay(Arc::new(elaborated)),
                    state,
                ))
            }
        }
    }

    /// An application.  The function's type comes first, and each argument is then checked
    /// against its parameter's type, which delays the arguments of lazy parameters.  A
    /// function whose type is not known to be a function type there has no lazy parameters at
    /// this call, and since a type variable never stands for a lazy type, such a function
    /// that turns out to have one is a type error.
    fn application(
        &self,
        function: &Term,
        arguments: &[Term],
        span: &Option<Span>,
        environment: &Environment,
        level: u32,
        state: State,
    ) -> Elaborated {
        let (function_type, typed_function, elaborated_function, state) =
            self.infer(function, environment, level, state)?;
        let (result, typed_arguments, elaborated_arguments, state) = arguments.iter().try_fold(
            (function_type, Vec::new(), Vec::new(), state),
            |(function_type, typed_arguments, elaborated_arguments, state), argument| {
                let (result, typed_argument, elaborated_argument, state) =
                    match state.shallow(&function_type) {
                        Type::Arrow(parameter, result) => {
                            let (argument_type, typed_argument, elaborated_argument, state) = self
                                .infer_expecting(argument, &parameter, environment, level, state)?;
                            let state = self.unify(
                                &parameter,
                                &argument_type,
                                environment,
                                argument.span(),
                                state,
                            )?;
                            ((*result).clone(), typed_argument, elaborated_argument, state)
                        }
                        Type::Variable(_) => {
                            let (argument_type, typed_argument, elaborated_argument, state) =
                                self.infer(argument, environment, level, state)?;
                            let (result, state) = state.fresh(level);
                            let expected = Type::arrow(argument_type, result.clone());
                            let state = self.unify(
                                &expected,
                                &function_type,
                                environment,
                                function.span(),
                                state,
                            )?;
                            (result, typed_argument, elaborated_argument, state)
                        }
                        other => {
                            return Err(error(
                                "not-a-function",
                                format!(
                                    "this is applied to an argument, but its type {} is not a function type",
                                    state.resolve(&other)
                                ),
                                function.span(),
                            ));
                        }
                    };
                Ok::<_, Box<Diagnostic>>((
                    result,
                    typed_arguments
                        .into_iter()
                        .chain([typed_argument])
                        .collect::<Vec<_>>(),
                    elaborated_arguments
                        .into_iter()
                        .chain([elaborated_argument])
                        .collect::<Vec<_>>(),
                    state,
                ))
            },
        )?;
        Ok((
            result,
            Typed::Apply {
                function: Arc::new(typed_function),
                arguments: typed_arguments.into(),
            },
            Term::Apply {
                function: Arc::new(elaborated_function),
                arguments: elaborated_arguments.into(),
                span: span.clone(),
            },
            state,
        ))
    }

    /// A block: its groups one after another, then its body, which takes the type expected of
    /// the block as its own.
    fn block(
        &self,
        groups: &[Group],
        body: &Term,
        expected: Option<&Type>,
        environment: &Environment,
        level: u32,
        state: State,
    ) -> Elaborated {
        let (environment, typed_groups, elaborated_groups, state) = groups.iter().try_fold(
            (environment.clone(), Vec::new(), Vec::new(), state),
            |(environment, typed_groups, elaborated_groups, state), group| {
                let (environment, typed_group, elaborated_group, state) =
                    self.group(group, &environment, level, state)?;
                Ok::<_, Box<Diagnostic>>((
                    environment,
                    typed_groups
                        .into_iter()
                        .chain([typed_group])
                        .collect::<Vec<_>>(),
                    elaborated_groups
                        .into_iter()
                        .chain([elaborated_group])
                        .collect::<Vec<_>>(),
                    state,
                ))
            },
        )?;
        let (type_, typed_body, elaborated_body, state) = match expected {
            Some(expected) => self.infer_expecting(body, expected, &environment, level, state),
            None => self.infer(body, &environment, level, state),
        }?;
        Ok((
            type_,
            Typed::Let {
                groups: typed_groups.into(),
                body: Arc::new(typed_body),
            },
            Term::Let {
                groups: elaborated_groups.into(),
                body: Arc::new(elaborated_body),
            },
            state,
        ))
    }

    /// The types and elaborations of labeled terms, as a record or an update holds them.
    fn labeled(
        &self,
        fields: &[(Symbol, Term)],
        environment: &Environment,
        level: u32,
        state: State,
    ) -> Result<LabeledTypes, Box<Diagnostic>> {
        fields.iter().try_fold(
            (Vec::new(), Vec::new(), Vec::new(), state),
            |(types, typed, elaborated, state), (label, value)| {
                let (field, typed_field, elaborated_field, state) =
                    self.infer(value, environment, level, state)?;
                // Pushed in place, since a module's value is a record of every name it defines,
                // and collecting the lists anew at each field would copy them each time
                let (mut types, mut typed, mut elaborated) = (types, typed, elaborated);
                types.push((label.clone(), field));
                typed.push((label.clone(), typed_field));
                elaborated.push((label.clone(), elaborated_field));
                Ok((types, typed, elaborated, state))
            },
        )
    }

    fn primitive(&self, primitive: Primitive, level: u32, state: State) -> (Type, Typed, State) {
        let (type_, instantiation, state) =
            state.instantiation(&primitive_scheme(primitive), level);
        (
            type_,
            Typed::Primitive {
                primitive,
                instantiation,
            },
            state,
        )
    }

    /// The record `%integer`, `%float` or `%string` as a value, elaborated as a record of its
    /// primitives.
    fn primitive_record(
        &self,
        record: KernelType,
        level: u32,
        state: State,
    ) -> (Type, Typed, State) {
        let (types, typed, state) = Primitive::of_record(record).fold(
            (Vec::new(), Vec::new(), state),
            |(types, typed, state), (primitive, label)| {
                let (field, typed_field, state) = self.primitive(primitive, level, state);
                (
                    types
                        .into_iter()
                        .chain([(Symbol::from(label), field)])
                        .collect::<Vec<_>>(),
                    typed
                        .into_iter()
                        .chain([(Symbol::from(label), typed_field)])
                        .collect::<Vec<_>>(),
                    state,
                )
            },
        );
        (
            Type::record(types, None),
            Typed::Record(typed.into()),
            state,
        )
    }

    fn field(
        &self,
        record: &Term,
        label: &Symbol,
        span: &Option<Span>,
        environment: &Environment,
        level: u32,
        state: State,
    ) -> Elaborated {
        let missing = |owner: &str| {
            error(
                "missing-field",
                format!("{owner} has no field `{label}`"),
                span.as_ref(),
            )
        };
        let field_term = |elaborated: Term| Term::Field {
            record: Arc::new(elaborated),
            label: label.clone(),
            span: span.clone(),
        };
        match record {
            // A module's fields keep their polymorphic types
            Term::Module(module) => environment
                .modules
                .get(module)
                .and_then(|fields| fields.get(label))
                .map(|scheme| {
                    let (type_, instantiation, state) = state.clone().instantiation(scheme, level);
                    (
                        type_,
                        Typed::ModuleField {
                            module: module.clone(),
                            label: label.clone(),
                            instantiation,
                        },
                        field_term(record.clone()),
                        state,
                    )
                })
                .ok_or_else(|| missing(&format!("the module `{module}`"))),
            Term::PrimitiveRecord(kernel) => Primitive::of_record(*kernel)
                .find(|(_, field)| *field == &**label)
                .map(|(primitive, _)| {
                    let (type_, typed, state) = self.primitive(primitive, level, state.clone());
                    (type_, typed, field_term(record.clone()), state)
                })
                .ok_or_else(|| missing(kernel.name())),
            _ => {
                let (record_type, typed_record, elaborated_record, state) =
                    self.infer(record, environment, level, state)?;
                let (field, state) = state.fresh(level);
                let (rest, state) = state.fresh_variable(level);
                let expected = Type::record([(label.clone(), field.clone())], Some(rest));
                let state =
                    self.unify(&expected, &record_type, environment, span.as_ref(), state)?;
                Ok((
                    field,
                    Typed::Field {
                        record: Arc::new(typed_record),
                        label: label.clone(),
                    },
                    field_term(elaborated_record),
                    state,
                ))
            }
        }
    }

    /// A lambda.  An expected function type gives its parameters their types, lazy ones
    /// included, as far as it is known to be a function type, and the other parameters get
    /// fresh types.  The result always gets a fresh type, which the caller unifies with the
    /// expected one; the expected result only guides the clauses' bodies, so that a lambda
    /// that a body returns takes the lazy parameters that follow.
    fn lambda(
        &self,
        lambda: &Lambda,
        expected: Option<&Type>,
        environment: &Environment,
        level: u32,
        state: State,
    ) -> Elaborated {
        let (known, expected_result) = expected.map_or((Vec::new(), None), |expected| {
            expected_parameters(&state, expected, lambda.arity)
        });
        let (parameters, state) =
            (known.len()..lambda.arity).fold((known, state), |(parameters, state), _| {
                let (parameter, state) = state.fresh(level);
                (
                    parameters
                        .into_iter()
                        .chain([parameter])
                        .collect::<Vec<_>>(),
                    state,
                )
            });
        let (result, state) = state.fresh(level);
        let (clauses, elaborated_clauses, state) = lambda.clauses.iter().try_fold(
            (Vec::new(), Vec::new(), state),
            |(clauses, elaborated_clauses, state), clause| {
                let (typed, elaborated, state) = self.clause(
                    clause,
                    &parameters,
                    &result,
                    expected_result.as_ref(),
                    environment,
                    level,
                    state,
                )?;
                Ok::<_, Box<Diagnostic>>((
                    clauses.into_iter().chain([typed]).collect::<Vec<_>>(),
                    elaborated_clauses
                        .into_iter()
                        .chain([elaborated])
                        .collect::<Vec<_>>(),
                    state,
                ))
            },
        )?;
        Ok((
            Type::function(parameters.clone(), result.clone()),
            Typed::Lambda(Arc::new(TypedLambda {
                parameters,
                result,
                clauses,
            })),
            Term::Lambda(Arc::new(Lambda {
                arity: lambda.arity,
                clauses: elaborated_clauses.into(),
                span: lambda.span.clone(),
            })),
            state,
        ))
    }

    #[allow(clippy::too_many_arguments)]
    fn clause(
        &self,
        clause: &Clause,
        parameters: &[Type],
        result: &Type,
        expected_result: Option<&Type>,
        environment: &Environment,
        level: u32,
        state: State,
    ) -> Result<(TypedClause, Clause, State), Box<Diagnostic>> {
        let (variables, state) = clause.patterns.iter().zip(parameters).try_fold(
            (Vec::new(), state),
            |(variables, state), (pattern, parameter)| {
                let (bound, state) =
                    self.check_pattern(pattern, parameter, environment, level, state)?;
                Ok::<_, Box<Diagnostic>>((
                    variables.into_iter().chain(bound).collect::<Vec<_>>(),
                    state,
                ))
            },
        )?;
        let inner = environment.with_variables(&variables);
        let (inner, guard, state) = match &clause.guard {
            None => (inner, None, state),
            Some(guard) => {
                let (guard_type, typed_guard, elaborated_guard, state) =
                    self.infer(&guard.expression, &inner, level, state)?;
                let (bound, state) =
                    self.check_pattern(&guard.pattern, &guard_type, environment, level, state)?;
                (
                    inner.with_variables(&bound),
                    Some((typed_guard, elaborated_guard, guard.pattern.clone())),
                    state,
                )
            }
        };
        let (body, typed_body, elaborated_body, state) = match expected_result {
            Some(expected) => self.infer_expecting(&clause.body, expected, &inner, level, state),
            None => self.infer(&clause.body, &inner, level, state),
        }?;
        let state = self.unify(result, &body, environment, clause.body.span(), state)?;
        let (typed_guard, elaborated_guard) = guard
            .map(|(typed, elaborated, pattern)| {
                (
                    (typed, pattern.clone()),
                    Guard {
                        expression: elaborated,
                        pattern,
                    },
                )
            })
            .unzip();
        Ok((
            TypedClause {
                patterns: clause.patterns.clone(),
                guard: typed_guard,
                body: typed_body,
            },
            Clause {
                patterns: clause.patterns.clone(),
                guard: elaborated_guard,
                body: Arc::new(elaborated_body),
                span: clause.span.clone(),
            },
            state,
        ))
    }

    /// The variables a pattern binds where a value of the expected type is matched.  A
    /// variable takes the expected type itself, which may be lazy, and since matching any
    /// other pattern would force a lazy value, only a variable or `_` can match one.
    fn check_pattern(
        &self,
        pattern: &Pattern,
        expected: &Type,
        environment: &Environment,
        level: u32,
        state: State,
    ) -> Inferred<Vec<(VariableId, Type)>> {
        match pattern {
            Pattern::Variable { id, .. } => Ok((vec![(*id, expected.clone())], state)),
            Pattern::Wildcard(_) => Ok((Vec::new(), state)),
            _ if matches!(state.shallow(expected), Type::Lazy(_)) => Err(Box::new(
                Diagnostic::error(
                    "lazy-pattern",
                    "a lazy value can only be matched by a variable or `_`, since matching it would force it",
                )
                .at_optional(pattern.span().cloned())
                .with_hint("bind the value to a name and match on the name, which forces it"),
            )),
            _ => {
                let (found, bound, state) = self.pattern(pattern, environment, level, state)?;
                let state = self.unify(expected, &found, environment, pattern.span(), state)?;
                Ok((bound, state))
            }
        }
    }

    /// A pattern's type and the variables it binds.
    fn pattern(
        &self,
        pattern: &Pattern,
        environment: &Environment,
        level: u32,
        state: State,
    ) -> TypedPattern {
        match pattern {
            Pattern::Variable { id, .. } => {
                let (type_, state) = state.fresh(level);
                Ok((type_.clone(), vec![(*id, type_)], state))
            }
            Pattern::Wildcard(_) => {
                let (type_, state) = state.fresh(level);
                Ok((type_, Vec::new(), state))
            }
            Pattern::Literal(literal, _) => Ok((literal_type(literal), Vec::new(), state)),
            Pattern::Constructor {
                info,
                arguments,
                span,
            } => {
                let scheme = environment.constructors.get(&info.id).ok_or_else(|| {
                    error(
                        "internal",
                        format!("the constructor `{}` has no type", info.name),
                        span.as_ref(),
                    )
                })?;
                let (constructor_type, state) = state.instantiate(scheme, level);
                // Each field's pattern is checked against the field's type, so that a lazy
                // field binds its thunk
                arguments.iter().try_fold(
                    (constructor_type, Vec::new(), state),
                    |(constructor_type, variables, state), argument| match state
                        .shallow(&constructor_type)
                    {
                        Type::Arrow(parameter, result) => {
                            let (bound, state) = self.check_pattern(
                                argument,
                                &parameter,
                                environment,
                                level,
                                state,
                            )?;
                            Ok((
                                (*result).clone(),
                                variables.into_iter().chain(bound).collect(),
                                state,
                            ))
                        }
                        _ => Err(error(
                            "constructor-arity",
                            format!("the constructor `{}` takes fewer patterns", info.name),
                            span.as_ref(),
                        )),
                    },
                )
            }
            Pattern::As { id, pattern, .. } => {
                let (type_, bound, state) = self.pattern(pattern, environment, level, state)?;
                Ok((
                    type_.clone(),
                    bound.into_iter().chain([(*id, type_)]).collect(),
                    state,
                ))
            }
            Pattern::Or { alternatives, span } => {
                let (first, rest) = alternatives
                    .split_first()
                    .expect("an or-pattern has alternatives");
                let (type_, bound, state) = self.pattern(first, environment, level, state)?;
                let state = rest.iter().try_fold(state, |state, alternative| {
                    let (other, other_bound, state) =
                        self.pattern(alternative, environment, level, state)?;
                    let state = self.unify(&type_, &other, environment, span.as_ref(), state)?;
                    other_bound
                        .iter()
                        .try_fold(state, |state, (id, variable_type)| {
                            match bound.iter().find(|(first_id, _)| first_id == id) {
                                Some((_, first_type)) => self.unify(
                                    first_type,
                                    variable_type,
                                    environment,
                                    span.as_ref(),
                                    state,
                                ),
                                None => Ok(state),
                            }
                        })
                })?;
                Ok((type_, bound, state))
            }
            Pattern::Annotated {
                pattern,
                annotation,
            } => {
                let (found, bound, state) = self.pattern(pattern, environment, level, state)?;
                let (expected, state) = self.annotation(annotation, environment, level, state)?;
                let state = self.unify(&expected, &found, environment, pattern.span(), state)?;
                Ok((expected, bound, state))
            }
        }
    }

    /// Adds data declarations: their arities, the types of their constructors, and whether
    /// their values can be compared.
    pub(crate) fn data(
        &self,
        declarations: &[Arc<DataDeclaration>],
        environment: &Environment,
        state: State,
    ) -> Result<(Environment, State), Box<Diagnostic>> {
        let arities = declarations
            .iter()
            .fold(environment.arities.clone(), |arities, declaration| {
                arities.update(declaration.id, declaration.parameters.len())
            });
        let environment = Environment {
            arities,
            ..environment.clone()
        };
        let (fields_by_type, constructors, state) = declarations.iter().try_fold(
            (Vec::new(), environment.constructors.clone(), state),
            |(fields_by_type, constructors, state), declaration| {
                let (variables, state) = declaration.parameters.iter().fold(
                    (Vec::new(), state),
                    |(variables, state), _| {
                        let (variable, state) = state.fresh_variable(u32::MAX);
                        (
                            variables
                                .into_iter()
                                .chain([variable])
                                .collect::<Vec<TypeVariable>>(),
                            state,
                        )
                    },
                );
                let parameters: StandardMap<VariableId, Type> = declaration
                    .parameters
                    .iter()
                    .zip(&variables)
                    .filter_map(|(parameter, variable)| {
                        match self.bindings.resolve_type(parameter) {
                            Resolution::Found(binding) => match binding.target {
                                TypeTarget::Parameter(id) => Some((id, Type::Variable(*variable))),
                                _ => None,
                            },
                            _ => None,
                        }
                    })
                    .collect();
                let result = Type::Constant(
                    Constant::Data(declaration.id, declaration.name.name.clone()),
                    variables
                        .iter()
                        .map(|variable| Type::Variable(*variable))
                        .collect(),
                );
                let conversion =
                    self.conversion(&environment, &parameters, Unbound::Error, u32::MAX);
                declaration.constructors.iter().try_fold(
                    (fields_by_type, constructors, state),
                    |(fields_by_type, constructors, state), constructor| {
                        let (fields, state) = constructor.fields.iter().try_fold(
                            (Vec::new(), state),
                            |(fields, state), written| {
                                let (field, state, _) =
                                    conversion.convert(written, state, Names::new())?;
                                if !lazy_in_place(&field, true) {
                                    return Err(misplaced_lazy(written.span()));
                                }
                                Ok::<_, Box<Diagnostic>>((
                                    fields.into_iter().chain([field]).collect::<Vec<_>>(),
                                    state,
                                ))
                            },
                        )?;
                        let scheme = Scheme {
                            quantified: variables
                                .iter()
                                .map(|variable| (*variable, false))
                                .collect(),
                            body: Type::function(fields.clone(), result.clone()),
                        };
                        Ok::<_, Box<Diagnostic>>((
                            fields_by_type
                                .into_iter()
                                .chain([(declaration.id, fields)])
                                .collect::<Vec<_>>(),
                            constructors.update(constructor.info.id, scheme),
                            state,
                        ))
                    },
                )
            },
        )?;
        // Assume every new type admits equality, then withdraw it from types with fields that do
        // not, until nothing changes
        let assumed = declarations
            .iter()
            .fold(environment.admission.clone(), |admission, declaration| {
                admission.update(declaration.id, true)
            });
        let admission = std::iter::successors(Some(assumed), |admission| {
            let next = declarations
                .iter()
                .fold(admission.clone(), |next, declaration| {
                    let admits = fields_by_type
                        .iter()
                        .filter(|(id, _)| *id == declaration.id)
                        .all(|(_, fields)| {
                            fields.iter().all(|field| admits_equality(field, admission))
                        });
                    next.update(declaration.id, admits)
                });
            (next != *admission).then_some(next)
        })
        .last()
        .expect("successors yields its first state");
        Ok((
            Environment {
                constructors,
                admission,
                ..environment
            },
            state,
        ))
    }

    /// Infers a recursive group and adds its definitions to the environment, generalized.
    /// The typed group holds the constructors it declares and its definitions in the order of
    /// their dependencies, and the elaborated group is the group with its delays and forces,
    /// its definitions in their places.
    pub(crate) fn group(
        &self,
        group: &Group,
        environment: &Environment,
        level: u32,
        state: State,
    ) -> Result<(Environment, TypedGroup, Group, State), Box<Diagnostic>> {
        let (environment, state) = self.data(&group.data, environment, state)?;
        let constructors = group
            .data
            .iter()
            .flat_map(|declaration| declaration.constructors.iter())
            .filter_map(|constructor| {
                environment
                    .constructors
                    .get(&constructor.info.id)
                    .map(|scheme| (constructor.info.clone(), scheme.clone()))
            })
            .collect();
        let inner = level + 1;
        let (signatures, state) = group.signatures.iter().try_fold(
            (StandardMap::new(), state),
            |(signatures, state), signature| {
                let parameters = StandardMap::new();
                let (type_, state, names) = self
                    .conversion(&environment, &parameters, Unbound::Variable, inner)
                    .convert(&signature.annotation, state, Names::new())?;
                if !lazy_in_place(&type_, false) {
                    return Err(misplaced_lazy(signature.annotation.span()));
                }
                let scheme = state.generalize(&type_, level);
                let ordered_names: Vec<Symbol> = scheme
                    .quantified
                    .iter()
                    .map(|(variable, _)| {
                        names
                            .iter()
                            .find(|(_, named)| **named == Type::Variable(*variable))
                            .map(|(name, _)| name.clone())
                            .unwrap_or_else(|| Symbol::from("t"))
                    })
                    .collect();
                let mut signatures = signatures;
                signatures.insert(
                    signature.id,
                    (scheme, ordered_names, signature.span.clone()),
                );
                Ok::<_, Box<Diagnostic>>((signatures, state))
            },
        )?;
        let definitions: Vec<&Definition> =
            group.functions.iter().chain(group.values.iter()).collect();
        // Every definition can use the ones with signatures at their declared types
        let environment = signatures
            .iter()
            .fold(environment, |environment, (id, (scheme, _, _))| {
                environment.with_value(*id, scheme.clone())
            });
        let (environment, checked, state) = dependency_components(&definitions, &signatures)
            .iter()
            .try_fold(
                (environment, Vec::new(), state),
                |(environment, checked, state), component| {
                    let (environment, typed, state) =
                        self.component(component, &signatures, &environment, level, state)?;
                    // Extended in place, since collecting both into a new list at every
                    // component would copy the whole list each time
                    let mut checked: Vec<CheckedDefinition> = checked;
                    checked.extend(typed);
                    Ok::<_, Box<Diagnostic>>((environment, checked, state))
                },
            )?;
        let checked_values: StandardMap<VariableId, &Term> = checked
            .iter()
            .map(|(typed, value)| (typed.id, value))
            .collect();
        let elaborated = |definitions: &[Definition]| {
            definitions
                .iter()
                .map(|definition| {
                    checked_values
                        .get(&definition.id)
                        .map(|value| Definition {
                            value: (*value).clone(),
                            ..definition.clone()
                        })
                        .ok_or_else(|| {
                            error(
                                "internal",
                                format!("the definition of `{}` has no type", definition.name),
                                definition.span.as_ref(),
                            )
                        })
                })
                .collect::<Result<Vec<_>, _>>()
        };
        let elaborated_group = Group {
            functions: elaborated(&group.functions)?,
            values: elaborated(&group.values)?,
            data: group.data.clone(),
            signatures: group.signatures.clone(),
        };
        Ok((
            environment,
            TypedGroup {
                constructors,
                definitions: checked.into_iter().map(|(typed, _)| typed).collect(),
            },
            elaborated_group,
            state,
        ))
    }

    /// Infers definitions that depend on each other, and generalizes them together.  A
    /// definition with a signature is checked against it, which gives a lambda its lazy
    /// parameters.  Each definition comes back typed and with its elaborated value.
    fn component(
        &self,
        definitions: &[&Definition],
        signatures: &Signatures,
        environment: &Environment,
        level: u32,
        state: State,
    ) -> Result<(Environment, Vec<CheckedDefinition>, State), Box<Diagnostic>> {
        let environment = environment.clone();
        let inner = level + 1;
        let (assumed, state) = definitions.iter().fold(
            (StandardMap::new(), state),
            |(assumed, state), definition| {
                if signatures.contains_key(&definition.id) {
                    (assumed, state)
                } else {
                    let (type_, state) = state.fresh(inner);
                    let mut assumed = assumed;
                    assumed.insert(definition.id, type_);
                    (assumed, state)
                }
            },
        );
        let recursive =
            definitions
                .iter()
                .fold(environment.clone(), |recursive, definition| {
                    match (signatures.get(&definition.id), assumed.get(&definition.id)) {
                        (Some((scheme, _, _)), _) => {
                            recursive.with_value(definition.id, scheme.clone())
                        }
                        (None, Some(type_)) => {
                            recursive.with_value(definition.id, Scheme::monomorphic(type_.clone()))
                        }
                        (None, None) => recursive,
                    }
                });
        let (state, rigid_checks, values) = definitions.iter().try_fold((state, Vec::new(), Vec::new()), |(state, rigid_checks, values), definition| {
            match (signatures.get(&definition.id), assumed.get(&definition.id)) {
                (Some((scheme, names, span)), _) => {
                    let (expected, rigids, state) = state.skolemize(scheme, names);
                    let (found, typed, elaborated, state) =
                        self.infer_expecting(&definition.value, &expected, &recursive, inner, state)?;
                    let state = self
                        .unify(&expected, &found, &environment, definition.span.as_ref().or(span.as_ref()), state)
                        .map_err(|problem| {
                            Box::new((*problem).with_note(format!(
                                "the definition of `{}` must have the type its signature gives, {scheme}",
                                definition.name
                            )))
                        })?;
                    Ok::<_, Box<Diagnostic>>((
                        state,
                        rigid_checks.into_iter().chain([(definition.id, rigids)]).collect::<Vec<_>>(),
                        values.into_iter().chain([(typed, elaborated)]).collect::<Vec<_>>(),
                    ))
                }
                (None, assumption) => {
                    let (found, typed, elaborated, state) =
                        self.infer(&definition.value, &recursive, inner, state)?;
                    let state = match assumption {
                        Some(assumption) => self.unify(assumption, &found, &environment, definition.span.as_ref(), state)?,
                        None => state,
                    };
                    Ok((state, rigid_checks, values.into_iter().chain([(typed, elaborated)]).collect()))
                }
            }
        })?;
        let rigids_of = |id: VariableId| {
            rigid_checks
                .iter()
                .find(|(checked, _)| *checked == id)
                .map(|(_, rigids)| rigids.clone())
                .unwrap_or_default()
        };
        let generalized = definitions
            .iter()
            .fold(environment, |generalized, definition| {
                match (signatures.get(&definition.id), assumed.get(&definition.id)) {
                    (Some((scheme, _, _)), _) => {
                        // A signature variable the definition compares requires equality
                        let rigids = rigids_of(definition.id);
                        let quantified = scheme
                            .quantified
                            .iter()
                            .map(|(variable, admits)| {
                                let compared = rigids.iter().any(|(quantified, rigid)| {
                                    quantified == variable && state.rigid_admits_equality(rigid)
                                });
                                (*variable, *admits || compared)
                            })
                            .collect();
                        generalized.with_value(
                            definition.id,
                            Scheme {
                                quantified,
                                body: scheme.body.clone(),
                            },
                        )
                    }
                    (None, Some(type_)) => {
                        generalized.with_value(definition.id, state.generalize(type_, level))
                    }
                    (None, None) => generalized,
                }
            });
        let typed = definitions
            .iter()
            .zip(values)
            .filter_map(|(definition, (value, elaborated))| {
                generalized.values.get(&definition.id).map(|scheme| {
                    (
                        TypedDefinition {
                            id: definition.id,
                            name: definition.name.clone(),
                            scheme: scheme.clone(),
                            rigids: rigids_of(definition.id),
                            value,
                        },
                        elaborated,
                    )
                })
            })
            .collect();
        Ok((generalized, typed, state))
    }
}

/// The types of labeled terms with their labels, their typed and elaborated terms, and the
/// state after them.
type LabeledTypes = (
    Vec<(Symbol, Type)>,
    Vec<(Symbol, Typed)>,
    Vec<(Symbol, Term)>,
    State,
);

/// A term's type, its typed elaboration, the term with its delays and forces, and the state
/// after it.
pub(crate) type Elaborated = Result<(Type, Typed, Term, State), Box<Diagnostic>>;

/// The parameter types that an expected type gives a lambda of `arity` parameters, as far as
/// it is known to be a function type, and the type it expects of the lambda's result when it
/// gives them all.
fn expected_parameters(state: &State, expected: &Type, arity: usize) -> (Vec<Type>, Option<Type>) {
    (0..arity)
        .try_fold(
            (Vec::new(), expected.clone()),
            |(parameters, expected), _| match state.shallow(&expected) {
                Type::Arrow(parameter, result) => Ok((
                    parameters
                        .into_iter()
                        .chain([(*parameter).clone()])
                        .collect::<Vec<_>>(),
                    (*result).clone(),
                )),
                _ => Err(parameters),
            },
        )
        .map_or_else(
            |parameters| (parameters, None),
            |(parameters, result)| (parameters, Some(result)),
        )
}

/// A definition typed, and its value with its delays and forces.
type CheckedDefinition = (TypedDefinition, Term);

/// The scheme of each definition with a signature, the names of its variables, and where
/// the signature is.
type Signatures = StandardMap<VariableId, (Scheme, Vec<Symbol>, Option<Span>)>;

/// The index of a quotation's placeholder `(%splice n)`, when the tree is one.
fn spliced_index(template: &Syntax) -> Option<usize> {
    match template.as_group() {
        Some([head, index]) if head.is_name("%splice") => match &index.kind {
            SyntaxKind::Integer(index) => usize::try_from(&**index).ok(),
            _ => None,
        },
        _ => None,
    }
}

/// A quotation's template with the placeholder of each splice of a list of trees written
/// `(%spliceList n)`, which the evaluator and the model replace by the list's trees among the
/// items of the group around it.
fn with_list_splices(template: &Syntax, lists: &[bool]) -> Syntax {
    match (spliced_index(template), template.as_group()) {
        (Some(index), Some([head, number])) if lists.get(index) == Some(&true) => Syntax {
            kind: SyntaxKind::Group(
                [
                    Syntax::name("%spliceList", head.span.clone(), head.scopes.clone()),
                    number.clone(),
                ]
                .into_iter()
                .collect(),
            ),
            ..template.clone()
        },
        (None, Some(items)) => Syntax {
            kind: SyntaxKind::Group(
                items
                    .iter()
                    .map(|item| with_list_splices(item, lists))
                    .collect(),
            ),
            ..template.clone()
        },
        _ => template.clone(),
    }
}

/// Every variable a term refers to, inside lambdas too.
fn references(term: &Term) -> Vec<VariableId> {
    references_after(Vec::new(), term)
}

/// The variables found so far followed by every variable a term refers to.  One list is
/// passed through the whole term, so a deeply nested term takes time linear in its size
/// rather than copying the list at each level.
fn references_after(found: Vec<VariableId>, term: &Term) -> Vec<VariableId> {
    let fields_after = |found, fields: &[(Symbol, Term)]| {
        fields
            .iter()
            .fold(found, |found, (_, value)| references_after(found, value))
    };
    match term {
        Term::Variable { id, .. } => {
            let mut found = found;
            found.push(*id);
            found
        }
        Term::Constructor(..)
        | Term::Primitive(..)
        | Term::PrimitiveRecord(_)
        | Term::Module(_)
        | Term::Literal(..) => found,
        Term::Quote { splices, .. } => splices.iter().fold(found, references_after),
        Term::Apply {
            function,
            arguments,
            ..
        } => arguments
            .iter()
            .fold(references_after(found, function), references_after),
        Term::Lambda(lambda) => lambda.clauses.iter().fold(found, |found, clause| {
            let found = clause.guard.iter().fold(found, |found, guard| {
                references_after(found, &guard.expression)
            });
            references_after(found, &clause.body)
        }),
        Term::Let { groups, body } => {
            let found = groups
                .iter()
                .flat_map(|group| group.functions.iter().chain(group.values.iter()))
                .fold(found, |found, definition| {
                    references_after(found, &definition.value)
                });
            references_after(found, body)
        }
        Term::Record { fields, .. } => fields_after(found, fields),
        Term::Field { record, .. } => references_after(found, record),
        Term::Update { record, fields, .. } => {
            fields_after(references_after(found, record), fields)
        }
        Term::Annotate { term, .. } | Term::Delay(term) | Term::Force(term) => {
            references_after(found, term)
        }
    }
}

/// The definitions of a group split into strongly connected components of their dependencies,
/// each after the components it depends on.  A use of a definition with a signature is not a
/// dependency, since the signature already gives its type.  The members of a component keep
/// the order of the group, the components are numbered by their first members, and each round
/// places the first component whose dependencies are all placed.
fn dependency_components<'group>(
    definitions: &[&'group Definition],
    signatures: &Signatures,
) -> Vec<Vec<&'group Definition>> {
    use std::collections::BTreeSet;
    let positions: StandardMap<VariableId, usize> = definitions
        .iter()
        .enumerate()
        .map(|(position, definition)| (definition.id, position))
        .collect();
    let successors: Vec<Vec<usize>> = definitions
        .iter()
        .map(|definition| {
            references(&definition.value)
                .into_iter()
                .filter(|id| !signatures.contains_key(id))
                .filter_map(|id| positions.get(&id).copied())
                .collect::<BTreeSet<usize>>()
                .into_iter()
                .collect()
        })
        .collect();
    let components = strongly_connected(&successors);
    let component_of = components.iter().enumerate().fold(
        vec![0; definitions.len()],
        |mut component_of, (component, members)| {
            members
                .iter()
                .for_each(|member| component_of[*member] = component);
            component_of
        },
    );
    let needs: Vec<BTreeSet<usize>> = components
        .iter()
        .enumerate()
        .map(|(component, members)| {
            members
                .iter()
                .flat_map(|member| successors[*member].iter().map(|next| component_of[*next]))
                .filter(|other| *other != component)
                .collect()
        })
        .collect();
    meta_lisp_resolver::placement_order(&needs)
        .into_iter()
        .map(|component| {
            components[component]
                .iter()
                .map(|member| definitions[*member])
                .collect()
        })
        .collect()
}

/// The strongly connected components of a graph whose nodes are positions, given the
/// successors of each, by Tarjan's algorithm.  Each component lists its nodes in increasing
/// order, and the components come in the order of their first nodes.  The search keeps its own
/// stack of nodes to return to, so a long chain of dependencies cannot overflow the thread's.
fn strongly_connected(successors: &[Vec<usize>]) -> Vec<Vec<usize>> {
    /// What the search knows of a node it has reached.
    #[derive(Clone, Copy)]
    struct Visit {
        /// When the search reached the node
        order: usize,
        /// The earliest node still open that the node reaches
        lowest: usize,
        open: bool,
    }
    let mut visits: Vec<Option<Visit>> = vec![None; successors.len()];
    let mut open: Vec<usize> = Vec::new();
    let mut components: Vec<Vec<usize>> = Vec::new();
    let mut reached = 0;
    (0..successors.len()).for_each(|root| {
        if visits[root].is_some() {
            return;
        }
        // Nodes being searched, each with the position of its next successor to follow
        let mut path: Vec<(usize, usize)> = Vec::new();
        let mut enter = |node: usize, visits: &mut Vec<Option<Visit>>, open: &mut Vec<usize>| {
            visits[node] = Some(Visit {
                order: reached,
                lowest: reached,
                open: true,
            });
            reached += 1;
            open.push(node);
        };
        enter(root, &mut visits, &mut open);
        path.push((root, 0));
        while let Some(&(node, next)) = path.last() {
            match successors[node].get(next) {
                Some(&successor) => {
                    path.last_mut().expect("the path is not empty").1 += 1;
                    match visits[successor] {
                        None => {
                            enter(successor, &mut visits, &mut open);
                            path.push((successor, 0));
                        }
                        Some(visit) if visit.open => {
                            let current = visits[node]
                                .as_mut()
                                .expect("a node on the path is visited");
                            current.lowest = current.lowest.min(visit.order);
                        }
                        Some(_) => {}
                    }
                }
                None => {
                    path.pop();
                    let visit = visits[node].expect("a node on the path is visited");
                    if let Some(&(parent, _)) = path.last() {
                        let above = visits[parent]
                            .as_mut()
                            .expect("a node on the path is visited");
                        above.lowest = above.lowest.min(visit.lowest);
                    }
                    if visit.lowest == visit.order {
                        let start = open
                            .iter()
                            .rposition(|member| *member == node)
                            .expect("an open node is on the stack");
                        let mut component: Vec<usize> = open.split_off(start);
                        component.iter().for_each(|member| {
                            if let Some(visit) = visits[*member].as_mut() {
                                visit.open = false;
                            }
                        });
                        component.sort_unstable();
                        components.push(component);
                    }
                }
            }
        }
    });
    components.sort_by_key(|component| component[0]);
    components
}

fn literal_type(literal: &Literal) -> Type {
    match literal {
        Literal::Integer(_) => Type::integer(),
        Literal::Float(_) => Type::float(),
        Literal::Text(_) => Type::string(),
    }
}

/// Whether values of a type can be compared, given which data types admit equality.
fn admits_equality(type_: &Type, admission: &Admission) -> bool {
    match type_ {
        Type::Arrow(..) | Type::Lazy(_) => false,
        Type::Variable(_) | Type::Rigid(_) => true,
        Type::Constant(Constant::Data(id, _), arguments) => {
            admission.get(id).copied().unwrap_or(true)
                && arguments
                    .iter()
                    .all(|argument| admits_equality(argument, admission))
        }
        Type::Constant(_, arguments) => arguments
            .iter()
            .all(|argument| admits_equality(argument, admission)),
        Type::Record(row) => row
            .fields
            .values()
            .all(|field| admits_equality(field, admission)),
    }
}

#[cfg(test)]
mod tests {
    use super::*;

    #[test]
    fn components_come_in_the_order_of_their_first_nodes() {
        let successors = [vec![3], vec![2], vec![1, 3], vec![0], vec![4], vec![]];
        assert_eq!(
            strongly_connected(&successors),
            [vec![0, 3], vec![1, 2], vec![4], vec![5]]
        );
    }

    #[test]
    fn a_long_chain_does_not_overflow_the_stack() {
        let nodes = 200_000;
        let chain: Vec<Vec<usize>> = (0..nodes)
            .map(|node| (node + 1..nodes).take(1).collect())
            .collect();
        let components = strongly_connected(&chain);
        assert_eq!(components.len(), nodes);
        let cycle: Vec<Vec<usize>> = (0..nodes).map(|node| vec![(node + 1) % nodes]).collect();
        assert_eq!(strongly_connected(&cycle), [(0..nodes).collect::<Vec<_>>()]);
    }
}
