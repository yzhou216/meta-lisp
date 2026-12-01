// SPDX-FileCopyrightText: 2026 Yiyu Zhou <yiyu@yiyuzhou.io>
//
// SPDX-License-Identifier: GPL-3.0-or-later

//! Inference for resolved terms, patterns and recursive groups.

use std::{collections::HashMap as StandardMap, sync::Arc};

use imbl::{HashMap, OrdMap};
use meta_lisp_diagnostics::{Diagnostic, Span};
use meta_lisp_kernel::{
    BindingTable, ConstructorId, DataDeclaration, KernelType, Literal, ModuleId, Resolution,
    TypeId, TypeTarget, VariableId,
};
use meta_lisp_resolver::{Clause, Group, Lambda, Pattern, Term};
use meta_lisp_tree::Symbol;

use crate::{
    convert::{Conversion, Names, Unbound},
    primitives::{primitive_scheme, record_of_primitives},
    state::{Admission, Inferred, State},
    types::{Constant, Scheme, Type, TypeVariable},
};

/// What is known at a point of a program: the type of every variable and constructor in
/// scope, which data types admit equality, the arity of each data type, and the record of
/// every compiled module.
#[derive(Clone, Debug, Default)]
pub struct Environment {
    pub values: HashMap<VariableId, Scheme>,
    pub constructors: HashMap<ConstructorId, Scheme>,
    pub admission: Admission,
    pub arities: HashMap<TypeId, usize>,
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

    /// A type written in an annotation, whose free names are ordinary type variables.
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
        Ok((type_, state))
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

    pub(crate) fn infer(
        &self,
        term: &Term,
        environment: &Environment,
        level: u32,
        state: State,
    ) -> Inferred<Type> {
        match term {
            Term::Variable { id, name, span } => match environment.values.get(id) {
                Some(scheme) => Ok(state.instantiate(scheme, level)),
                None => Err(error(
                    "internal",
                    format!("`{name}` has no type"),
                    span.as_ref(),
                )),
            },
            Term::Constructor(info, span) => match environment.constructors.get(&info.id) {
                Some(scheme) => Ok(state.instantiate(scheme, level)),
                None => Err(error(
                    "internal",
                    format!("the constructor `{}` has no type", info.name),
                    span.as_ref(),
                )),
            },
            Term::Primitive(primitive, _) => {
                Ok(state.instantiate(&primitive_scheme(*primitive), level))
            }
            Term::PrimitiveRecord(record) => Ok(self.primitive_record(*record, level, state)),
            Term::Module(id) => {
                let fields = environment.modules.get(id).cloned().unwrap_or_default();
                let (fields, state) =
                    fields
                        .iter()
                        .fold((Vec::new(), state), |(fields, state), (label, scheme)| {
                            let (field, state) = state.instantiate(scheme, level);
                            (
                                fields.into_iter().chain([(label.clone(), field)]).collect(),
                                state,
                            )
                        });
                Ok((Type::record(fields, None), state))
            }
            Term::Literal(literal, _) => Ok((literal_type(literal), state)),
            Term::Apply {
                function,
                arguments,
                ..
            } => {
                let (function_type, state) = self.infer(function, environment, level, state)?;
                arguments
                    .iter()
                    .try_fold((function_type, state), |(function_type, state), argument| {
                        let (argument_type, state) = self.infer(argument, environment, level, state)?;
                        match state.shallow(&function_type) {
                            Type::Arrow(parameter, result) => {
                                let state = self.unify(&parameter, &argument_type, environment, argument.span(), state)?;
                                Ok(((*result).clone(), state))
                            }
                            Type::Variable(_) => {
                                let (result, state) = state.fresh(level);
                                let expected = Type::arrow(argument_type.clone(), result.clone());
                                let state = self.unify(&expected, &function_type, environment, function.span(), state)?;
                                Ok((result, state))
                            }
                            other => Err(error(
                                "not-a-function",
                                format!("this is applied to an argument, but its type {} is not a function type", state.resolve(&other)),
                                function.span(),
                            )),
                        }
                    })
            }
            Term::Lambda(lambda) => self.lambda(lambda, environment, level, state),
            Term::Let { groups, body } => {
                let (environment, state) = groups.iter().try_fold(
                    (environment.clone(), state),
                    |(environment, state), group| self.group(group, &environment, level, state),
                )?;
                self.infer(body, &environment, level, state)
            }
            Term::Record { fields, .. } => {
                let (fields, state) = fields.iter().try_fold(
                    (Vec::new(), state),
                    |(fields, state), (label, value)| {
                        let (field, state) = self.infer(value, environment, level, state)?;
                        Ok::<_, Box<Diagnostic>>((
                            fields
                                .into_iter()
                                .chain([(label.clone(), field)])
                                .collect::<Vec<_>>(),
                            state,
                        ))
                    },
                )?;
                Ok((Type::record(fields, None), state))
            }
            Term::Field {
                record,
                label,
                span,
            } => self.field(record, label, span.as_ref(), environment, level, state),
            Term::Update {
                record,
                fields,
                span,
            } => {
                let (record_type, state) = self.infer(record, environment, level, state)?;
                let (fields, state) = fields.iter().try_fold(
                    (Vec::new(), state),
                    |(fields, state), (label, value)| {
                        let (field, state) = self.infer(value, environment, level, state)?;
                        Ok::<_, Box<Diagnostic>>((
                            fields
                                .into_iter()
                                .chain([(label.clone(), field)])
                                .collect::<Vec<_>>(),
                            state,
                        ))
                    },
                )?;
                let (rest, state) = state.fresh_variable(level);
                let expected = Type::record(fields, Some(rest));
                let state =
                    self.unify(&expected, &record_type, environment, span.as_ref(), state)?;
                Ok((record_type, state))
            }
            Term::Annotate {
                term,
                annotation,
                span,
            } => {
                let (found, state) = self.infer(term, environment, level, state)?;
                let (expected, state) = self.annotation(annotation, environment, level, state)?;
                let state = self.unify(&expected, &found, environment, span.as_ref(), state)?;
                Ok((expected, state))
            }
            Term::Quote { splices, .. } => {
                let state = splices.iter().try_fold(state, |state, splice| {
                    let (found, state) = self.infer(splice, environment, level, state)?;
                    self.unify(&Type::tree(), &found, environment, splice.span(), state)
                })?;
                Ok((Type::tree(), state))
            }
            Term::Delay(inner) => {
                let (inner, state) = self.infer(inner, environment, level, state)?;
                Ok((Type::Lazy(Arc::new(inner)), state))
            }
            Term::Force(inner) => {
                let (found, state) = self.infer(inner, environment, level, state)?;
                let (value, state) = state.fresh(level);
                let state = self.unify(
                    &Type::Lazy(Arc::new(value.clone())),
                    &found,
                    environment,
                    inner.span(),
                    state,
                )?;
                Ok((value, state))
            }
        }
    }

    fn primitive_record(&self, record: KernelType, level: u32, state: State) -> (Type, State) {
        record_of_primitives(record)
            .into_iter()
            .fold((Vec::new(), state), |(fields, state), (label, scheme)| {
                let (field, state) = state.instantiate(&scheme, level);
                (
                    fields
                        .into_iter()
                        .chain([(label, field)])
                        .collect::<Vec<_>>(),
                    state,
                )
            })
            .pipe(|(fields, state)| (Type::record(fields, None), state))
    }

    fn field(
        &self,
        record: &Term,
        label: &Symbol,
        span: Option<&Span>,
        environment: &Environment,
        level: u32,
        state: State,
    ) -> Inferred<Type> {
        let missing = |owner: &str| {
            error(
                "missing-field",
                format!("{owner} has no field `{label}`"),
                span,
            )
        };
        match record {
            // A module's fields keep their polymorphic types
            Term::Module(module) => environment
                .modules
                .get(module)
                .and_then(|fields| fields.get(label))
                .map(|scheme| state.clone().instantiate(scheme, level))
                .ok_or_else(|| missing(&format!("the module `{module}`"))),
            Term::PrimitiveRecord(kernel) => record_of_primitives(*kernel)
                .into_iter()
                .find(|(field, _)| field == label)
                .map(|(_, scheme)| state.clone().instantiate(&scheme, level))
                .ok_or_else(|| missing(kernel.name())),
            _ => {
                let (record_type, state) = self.infer(record, environment, level, state)?;
                let (field, state) = state.fresh(level);
                let (rest, state) = state.fresh_variable(level);
                let expected = Type::record([(label.clone(), field.clone())], Some(rest));
                let state = self.unify(&expected, &record_type, environment, span, state)?;
                Ok((field, state))
            }
        }
    }

    fn lambda(
        &self,
        lambda: &Lambda,
        environment: &Environment,
        level: u32,
        state: State,
    ) -> Inferred<Type> {
        let (parameters, state) =
            (0..lambda.arity).fold((Vec::new(), state), |(parameters, state), _| {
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
        let state = lambda.clauses.iter().try_fold(state, |state, clause| {
            self.clause(clause, &parameters, &result, environment, level, state)
        })?;
        Ok((Type::function(parameters, result), state))
    }

    fn clause(
        &self,
        clause: &Clause,
        parameters: &[Type],
        result: &Type,
        environment: &Environment,
        level: u32,
        state: State,
    ) -> Result<State, Box<Diagnostic>> {
        let (variables, state) = clause.patterns.iter().zip(parameters).try_fold(
            (Vec::new(), state),
            |(variables, state), (pattern, parameter)| {
                let (pattern_type, bound, state) =
                    self.pattern(pattern, environment, level, state)?;
                let state =
                    self.unify(parameter, &pattern_type, environment, pattern.span(), state)?;
                Ok::<_, Box<Diagnostic>>((
                    variables.into_iter().chain(bound).collect::<Vec<_>>(),
                    state,
                ))
            },
        )?;
        let inner = environment.with_variables(&variables);
        let (inner, state) = match &clause.guard {
            None => (inner, state),
            Some(guard) => {
                let (guard_type, state) = self.infer(&guard.expression, &inner, level, state)?;
                let (pattern_type, bound, state) =
                    self.pattern(&guard.pattern, environment, level, state)?;
                let state = self.unify(
                    &pattern_type,
                    &guard_type,
                    environment,
                    guard.expression.span(),
                    state,
                )?;
                (inner.with_variables(&bound), state)
            }
        };
        let (body, state) = self.infer(&clause.body, &inner, level, state)?;
        self.unify(result, &body, environment, clause.body.span(), state)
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
                arguments.iter().try_fold(
                    (constructor_type, Vec::new(), state),
                    |(constructor_type, variables, state), argument| {
                        let (argument_type, bound, state) =
                            self.pattern(argument, environment, level, state)?;
                        match state.shallow(&constructor_type) {
                            Type::Arrow(parameter, result) => {
                                let state = self.unify(
                                    &parameter,
                                    &argument_type,
                                    environment,
                                    argument.span(),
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
                        }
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
                            |(fields, state), field| {
                                let (field, state, _) =
                                    conversion.convert(field, state, Names::new())?;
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
    pub(crate) fn group(
        &self,
        group: &Group,
        environment: &Environment,
        level: u32,
        state: State,
    ) -> Result<(Environment, State), Box<Diagnostic>> {
        let (environment, state) = self.data(&group.data, environment, state)?;
        let inner = level + 1;
        let (signatures, state) = group.signatures.iter().try_fold(
            (StandardMap::new(), state),
            |(signatures, state), signature| {
                let parameters = StandardMap::new();
                let (type_, state, names) = self
                    .conversion(&environment, &parameters, Unbound::Variable, inner)
                    .convert(&signature.annotation, state, Names::new())?;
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
        let definitions: Vec<&meta_lisp_resolver::Definition> =
            group.functions.iter().chain(group.values.iter()).collect();
        // Every definition can use the ones with signatures at their declared types
        let environment = signatures
            .iter()
            .fold(environment, |environment, (id, (scheme, _, _))| {
                environment.with_value(*id, scheme.clone())
            });
        dependency_components(&definitions, &signatures)
            .iter()
            .try_fold((environment, state), |(environment, state), component| {
                self.component(component, &signatures, &environment, level, state)
            })
    }

    /// Infers definitions that depend on each other, and generalizes them together.
    fn component(
        &self,
        definitions: &[&meta_lisp_resolver::Definition],
        signatures: &Signatures,
        environment: &Environment,
        level: u32,
        state: State,
    ) -> Result<(Environment, State), Box<Diagnostic>> {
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
        let (state, rigid_checks) = definitions.iter().try_fold((state, Vec::new()), |(state, rigid_checks), definition| {
            let (found, state) = self.infer(&definition.value, &recursive, inner, state)?;
            match (signatures.get(&definition.id), assumed.get(&definition.id)) {
                (Some((scheme, names, span)), _) => {
                    let (expected, rigids, state) = state.skolemize(scheme, names);
                    let state = self
                        .unify(&expected, &found, &environment, definition.span.as_ref().or(span.as_ref()), state)
                        .map_err(|problem| {
                            Box::new((*problem).with_note(format!(
                                "the definition of `{}` must have the type its signature gives, {scheme}",
                                definition.name
                            )))
                        })?;
                    Ok::<_, Box<Diagnostic>>((state, rigid_checks.into_iter().chain([(definition.id, rigids)]).collect::<Vec<_>>()))
                }
                (None, Some(assumption)) => {
                    let state = self.unify(assumption, &found, &environment, definition.span.as_ref(), state)?;
                    Ok((state, rigid_checks))
                }
                (None, None) => Ok((state, rigid_checks)),
            }
        })?;
        let generalized = definitions
            .iter()
            .fold(environment, |generalized, definition| {
                match (signatures.get(&definition.id), assumed.get(&definition.id)) {
                    (Some((scheme, _, _)), _) => {
                        // A signature variable the definition compares requires equality
                        let rigids = rigid_checks
                            .iter()
                            .find(|(id, _)| *id == definition.id)
                            .map(|(_, rigids)| rigids.clone())
                            .unwrap_or_default();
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
        Ok((generalized, state))
    }
}

/// The scheme of each definition with a signature, the names of its variables, and where
/// the signature is.
type Signatures = StandardMap<VariableId, (Scheme, Vec<Symbol>, Option<Span>)>;

/// Every variable a term refers to, inside lambdas too.
fn references(term: &Term) -> Vec<VariableId> {
    match term {
        Term::Variable { id, .. } => vec![*id],
        Term::Constructor(..)
        | Term::Primitive(..)
        | Term::PrimitiveRecord(_)
        | Term::Module(_)
        | Term::Literal(..) => Vec::new(),
        Term::Quote { splices, .. } => splices.iter().flat_map(references).collect(),
        Term::Apply {
            function,
            arguments,
            ..
        } => references(function)
            .into_iter()
            .chain(arguments.iter().flat_map(references))
            .collect(),
        Term::Lambda(lambda) => lambda
            .clauses
            .iter()
            .flat_map(|clause| {
                clause
                    .guard
                    .iter()
                    .flat_map(|guard| references(&guard.expression))
                    .chain(references(&clause.body))
            })
            .collect(),
        Term::Let { groups, body } => groups
            .iter()
            .flat_map(|group| {
                group
                    .functions
                    .iter()
                    .chain(group.values.iter())
                    .flat_map(|definition| references(&definition.value))
            })
            .chain(references(body))
            .collect(),
        Term::Record { fields, .. } => fields
            .iter()
            .flat_map(|(_, value)| references(value))
            .collect(),
        Term::Field { record, .. } => references(record),
        Term::Update { record, fields, .. } => references(record)
            .into_iter()
            .chain(fields.iter().flat_map(|(_, value)| references(value)))
            .collect(),
        Term::Annotate { term, .. } | Term::Delay(term) | Term::Force(term) => references(term),
    }
}

/// The definitions of a group split into strongly connected components of their dependencies,
/// each after the components it depends on.  A use of a definition with a signature is not a
/// dependency, since the signature already gives its type.
fn dependency_components<'group>(
    definitions: &[&'group meta_lisp_resolver::Definition],
    signatures: &Signatures,
) -> Vec<Vec<&'group meta_lisp_resolver::Definition>> {
    use std::collections::BTreeSet;
    let ids: BTreeSet<VariableId> = definitions.iter().map(|definition| definition.id).collect();
    let edges: StandardMap<VariableId, BTreeSet<VariableId>> = definitions
        .iter()
        .map(|definition| {
            let needs = references(&definition.value)
                .into_iter()
                .filter(|id| ids.contains(id) && !signatures.contains_key(id))
                .collect();
            (definition.id, needs)
        })
        .collect();
    // What each definition reaches, by growing the sets until nothing changes
    let reach = std::iter::successors(Some(edges.clone()), |reach| {
        let next: StandardMap<VariableId, BTreeSet<VariableId>> = reach
            .iter()
            .map(|(id, reached)| {
                let grown = reached
                    .iter()
                    .flat_map(|other| reach.get(other).into_iter().flatten().copied())
                    .chain(reached.iter().copied())
                    .collect();
                (*id, grown)
            })
            .collect();
        (next != *reach).then_some(next)
    })
    .last()
    .expect("successors yields its first state");
    let together = |first: VariableId, second: VariableId| {
        first == second || (reach[&first].contains(&second) && reach[&second].contains(&first))
    };
    let components: Vec<Vec<&meta_lisp_resolver::Definition>> =
        definitions
            .iter()
            .fold(Vec::new(), |components, definition| {
                if components
                    .iter()
                    .any(|component: &Vec<&meta_lisp_resolver::Definition>| {
                        component.iter().any(|member| member.id == definition.id)
                    })
                {
                    components
                } else {
                    let component = definitions
                        .iter()
                        .copied()
                        .filter(|other| together(definition.id, other.id))
                        .collect();
                    components.into_iter().chain([component]).collect()
                }
            });
    // Each round places a component whose dependencies outside it are placed
    (0..components.len())
        .fold(
            (Vec::new(), BTreeSet::new()),
            |(ordered, placed): (
                Vec<Vec<&meta_lisp_resolver::Definition>>,
                BTreeSet<VariableId>,
            ),
             _| {
                let ready = components.iter().find(|component| {
                    component.iter().all(|member| !placed.contains(&member.id))
                        && component.iter().all(|member| {
                            edges[&member.id].iter().all(|need| {
                                placed.contains(need)
                                    || component.iter().any(|inside| inside.id == *need)
                            })
                        })
                });
                match ready {
                    Some(component) => {
                        let placed = placed
                            .into_iter()
                            .chain(component.iter().map(|member| member.id))
                            .collect();
                        (
                            ordered.into_iter().chain([component.clone()]).collect(),
                            placed,
                        )
                    }
                    None => (ordered, placed),
                }
            },
        )
        .0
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

/// `value.pipe(f)` is `f(value)`, which keeps a chain readable.
trait Pipe: Sized {
    fn pipe<T>(self, function: impl FnOnce(Self) -> T) -> T {
        function(self)
    }
}

impl<T> Pipe for T {}
