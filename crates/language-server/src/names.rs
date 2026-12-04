// SPDX-FileCopyrightText: 2026 Yiyu Zhou <yiyu@yiyuzhou.io>
//
// SPDX-License-Identifier: GPL-3.0-or-later

//! What the names of a checked module refer to, by the places where they are written.  The
//! resolved terms say which variable each name refers to, parameters included, which only
//! resolution knows, and the expanded terms still hold every other name with its place: the
//! names of definitions, constructors, types, modules and fields, which the binding table
//! that the expander filled resolves.

use std::{
    collections::{HashMap, HashSet},
    sync::Arc,
};

use meta_lisp_diagnostics::{SourceFile, Span};
use meta_lisp_driver::CheckedModule;
use meta_lisp_expander::{is_macro_function, macro_function_name};
use meta_lisp_kernel::{
    Binding, Expression, Fragment, Identifier, KernelForm, Resolution, Target, TypeSyntax,
    TypeTarget, VariableId,
};
use meta_lisp_resolver::{Clause, Group, Pattern, Term};
use meta_lisp_tree::{Symbol, Syntax, SyntaxKind, mixfix_elements};
use meta_lisp_types::{Row, Scheme, Type};

use crate::tokens::{Kind, Modifiers, Named};

/// Where a name occurs in resolved terms: where it refers to a variable, or where it binds one.
pub(crate) enum Occurrence<'term> {
    Use {
        id: VariableId,
        name: &'term Symbol,
        span: &'term Span,
    },
    Binder {
        id: VariableId,
        name: &'term Symbol,
        span: &'term Span,
        /// Whether a clause's patterns bind the variable, rather than a guard's
        parameter: bool,
    },
}

impl Occurrence<'_> {
    pub(crate) fn parts(&self) -> (VariableId, &Symbol, &Span) {
        match self {
            Occurrence::Use { id, name, span } | Occurrence::Binder { id, name, span, .. } => {
                (*id, name, span)
            }
        }
    }
}

pub(crate) fn term_occurrences(term: &Term) -> Vec<Occurrence<'_>> {
    match term {
        Term::Variable {
            id,
            name,
            span: Some(span),
        } => vec![Occurrence::Use {
            id: *id,
            name,
            span,
        }],
        Term::Variable { span: None, .. }
        | Term::Constructor(..)
        | Term::Primitive(..)
        | Term::PrimitiveRecord(_)
        | Term::Module(_)
        | Term::Literal(..) => Vec::new(),
        Term::Apply {
            function,
            arguments,
            ..
        } => std::iter::once(function.as_ref())
            .chain(arguments.iter())
            .flat_map(term_occurrences)
            .collect(),
        Term::Lambda(lambda) => lambda.clauses.iter().flat_map(clause_occurrences).collect(),
        Term::Let { groups, body } => groups
            .iter()
            .flat_map(group_occurrences)
            .chain(term_occurrences(body))
            .collect(),
        Term::Record { fields, .. } => fields
            .iter()
            .flat_map(|(_, field)| term_occurrences(field))
            .collect(),
        Term::Update { record, fields, .. } => term_occurrences(record)
            .into_iter()
            .chain(fields.iter().flat_map(|(_, field)| term_occurrences(field)))
            .collect(),
        Term::Field { record: inner, .. }
        | Term::Annotate { term: inner, .. }
        | Term::Delay(inner)
        | Term::Force(inner) => term_occurrences(inner),
        Term::Quote { splices, .. } => splices.iter().flat_map(term_occurrences).collect(),
    }
}

fn clause_occurrences(clause: &Clause) -> Vec<Occurrence<'_>> {
    let guard = clause.guard.iter().flat_map(|guard| {
        term_occurrences(&guard.expression)
            .into_iter()
            .chain(pattern_occurrences(&guard.pattern, false))
    });
    clause
        .patterns
        .iter()
        .flat_map(|pattern| pattern_occurrences(pattern, true))
        .chain(guard)
        .chain(term_occurrences(&clause.body))
        .collect()
}

fn binding(id: VariableId, name: &Identifier, parameter: bool) -> Option<Occurrence<'_>> {
    name.span.as_ref().map(|span| Occurrence::Binder {
        id,
        name: &name.name,
        span,
        parameter,
    })
}

fn pattern_occurrences(pattern: &Pattern, parameter: bool) -> Vec<Occurrence<'_>> {
    match pattern {
        Pattern::Variable { id, name } => binding(*id, name, parameter).into_iter().collect(),
        Pattern::As { id, name, pattern } => binding(*id, name, parameter)
            .into_iter()
            .chain(pattern_occurrences(pattern, parameter))
            .collect(),
        Pattern::Wildcard(_) | Pattern::Literal(..) => Vec::new(),
        Pattern::Constructor { arguments, .. } => arguments
            .iter()
            .flat_map(|argument| pattern_occurrences(argument, parameter))
            .collect(),
        Pattern::Or { alternatives, .. } => alternatives
            .iter()
            .flat_map(|alternative| pattern_occurrences(alternative, parameter))
            .collect(),
        Pattern::Annotated { pattern, .. } => pattern_occurrences(pattern, parameter),
    }
}

/// The occurrences in a recursive group's definitions.  A definition's own place is its whole
/// line, so the binding table gives the place of its name instead.
pub(crate) fn group_occurrences(group: &Group) -> Vec<Occurrence<'_>> {
    group
        .functions
        .iter()
        .chain(&group.values)
        .flat_map(|definition| term_occurrences(&definition.value))
        .collect()
}

/// The occurrences of a whole module.
pub(crate) fn module_occurrences(checked: &CheckedModule) -> Vec<Occurrence<'_>> {
    checked
        .resolved
        .groups
        .iter()
        .flat_map(group_occurrences)
        .chain(term_occurrences(&checked.resolved.body))
        .collect()
}

/// Where each variable of a module was bound, by the places in the module's binding table that
/// bind a name to it.  The table also holds the names that `open` binds, at the place of the
/// `open`, so a place whose text is the name itself, as the place of a definition's name is,
/// comes first.
pub(crate) fn binding_places(checked: &CheckedModule) -> HashMap<VariableId, Vec<(Symbol, Span)>> {
    let table = &checked.expanded.exports.bindings;
    let places = table.value_names().flat_map(|name| {
        table.value_bindings(name).filter_map(move |binding| {
            match (&binding.target, &binding.span) {
                (Target::Variable(id), Some(span)) => Some((*id, (name.clone(), span.clone()))),
                _ => None,
            }
        })
    });
    places.fold(HashMap::new(), |places, (id, place)| {
        let mut places = places;
        places.entry(id).or_insert_with(Vec::new).push(place);
        places
    })
}

/// The place that a variable was defined at, among the places that bind it.
pub(crate) fn definition_place(places: &[(Symbol, Span)]) -> Option<&Span> {
    places
        .iter()
        .find(|(name, span)| span.text() == &**name)
        .or_else(|| {
            places
                .iter()
                .min_by_key(|(_, span)| span.end() - span.start())
        })
        .map(|(_, span)| span)
}

/// Whether a value of a type is a function.
pub(crate) fn is_function(body: &Type) -> bool {
    match body {
        Type::Arrow(..) => true,
        Type::Lazy(inner) => is_function(inner),
        _ => false,
    }
}

/// The fields of a record type.
pub(crate) fn record_fields(body: &Type) -> Option<&Arc<Row>> {
    match body {
        Type::Record(row) => Some(row),
        Type::Lazy(inner) => record_fields(inner),
        _ => None,
    }
}

/// What the classification of a module's names needs.
pub(crate) struct Classifier<'module> {
    checked: &'module CheckedModule,
    source: &'module Arc<SourceFile>,
    schemes: &'module HashMap<VariableId, Scheme>,
    places: &'module HashMap<VariableId, Vec<(Symbol, Span)>>,
    parameters: HashSet<VariableId>,
    /// The variable that the name at each place refers to
    uses: HashMap<(usize, usize), VariableId>,
    /// Whether a place lies in the library that ships with the compiler
    in_library: &'module dyn Fn(&Span) -> bool,
}

/// The offsets of a place, which tokens are found by.
fn key(span: &Span) -> (usize, usize) {
    (span.start(), span.end())
}

impl<'module> Classifier<'module> {
    pub(crate) fn new(
        checked: &'module CheckedModule,
        schemes: &'module HashMap<VariableId, Scheme>,
        places: &'module HashMap<VariableId, Vec<(Symbol, Span)>>,
        occurrences: &[Occurrence],
        in_library: &'module dyn Fn(&Span) -> bool,
    ) -> Self {
        let parameters = occurrences
            .iter()
            .filter_map(|occurrence| match occurrence {
                Occurrence::Binder {
                    id,
                    parameter: true,
                    ..
                } => Some(*id),
                _ => None,
            })
            .collect();
        let uses = occurrences
            .iter()
            .filter_map(|occurrence| match occurrence {
                Occurrence::Use { id, span, .. } => Some((key(span), *id)),
                Occurrence::Binder { .. } => None,
            })
            .collect();
        Self {
            checked,
            source: &checked.expanded.source,
            schemes,
            places,
            parameters,
            uses,
            in_library,
        }
    }

    fn in_document(&self, span: &Span) -> bool {
        Arc::ptr_eq(span.source(), self.source)
    }

    /// What a name refers to, by the names the module binds and refers to, in the document
    /// only.  What resolution decided comes first, and the names of the expanded terms fill in
    /// the rest.
    pub(crate) fn named(&self, occurrences: &[Occurrence]) -> HashMap<(usize, usize), Named> {
        let resolved = occurrences.iter().map(|occurrence| match occurrence {
            Occurrence::Use { id, name, span } => (*span, self.variable(*id, name)),
            Occurrence::Binder {
                name,
                span,
                parameter,
                ..
            } => {
                let kind = if *parameter {
                    Kind::Parameter
                } else {
                    Kind::Variable
                };
                (*span, named(name, kind, Modifiers::NONE.declared()))
            }
        });
        let expanded = self.expression(&self.checked.expanded.body);
        resolved
            .chain(expanded)
            .filter(|(span, _)| self.in_document(span))
            .fold(HashMap::new(), |found, (span, named)| {
                let mut found = found;
                found.entry(key(span)).or_insert(named);
                found
            })
    }

    /// What a variable is: a parameter, or a function or other value by its type.
    fn variable(&self, id: VariableId, name: &Symbol) -> Named {
        let kind = if self.parameters.contains(&id) {
            Kind::Parameter
        } else if self
            .schemes
            .get(&id)
            .is_some_and(|scheme| is_function(&scheme.body))
        {
            Kind::Function
        } else {
            Kind::Variable
        };
        let in_library = self
            .places
            .get(&id)
            .and_then(|places| definition_place(places))
            .is_some_and(|place| (self.in_library)(place));
        named(name, kind, Modifiers::NONE.in_library(in_library))
    }

    /// Whether a binding that a name resolved to comes from the library that ships with the
    /// compiler: the prelude's names are bound where a module starts, which has no place, and
    /// names that a module of the library binds have their place there.
    fn bound_in_library<T>(&self, binding: &Binding<T>) -> bool {
        binding
            .span
            .as_ref()
            .is_none_or(|span| (self.in_library)(span))
    }

    /// What a name in the value namespace refers to, when it is not a variable, which the
    /// resolved terms classify.
    fn value(&self, name: &Identifier) -> Option<Named> {
        match self.checked.expanded.exports.bindings.resolve(name) {
            Resolution::Found(binding) => {
                let modifiers = Modifiers::NONE.in_library(self.bound_in_library(binding));
                match &binding.target {
                    Target::Constructor(_) => Some(named(&name.name, Kind::EnumMember, modifiers)),
                    Target::Module(_) | Target::PrimitiveRecord(_) => {
                        Some(named(&name.name, Kind::Namespace, modifiers))
                    }
                    Target::Primitive(_) => Some(named(&name.name, Kind::Function, modifiers)),
                    Target::Macro { .. } => Some(named(&name.name, Kind::Macro, modifiers)),
                    Target::Variable(id) => Some(self.variable(*id, &name.name)),
                    Target::Form(_) | Target::ModuleField(..) | Target::Hidden => None,
                }
            }
            Resolution::Unbound | Resolution::Ambiguous(_) => None,
        }
    }

    /// The names of an expression, with their places.
    fn expression(&self, expression: &'module Expression) -> Vec<(&'module Span, Named)> {
        match expression {
            Expression::Name(name) => name
                .span
                .as_ref()
                .and_then(|span| {
                    let found = self.value(name)?;
                    // Variables are classified by the resolved terms, which know parameters
                    (found.kind != Kind::Function && found.kind != Kind::Variable)
                        .then_some((span, found))
                })
                .into_iter()
                .collect(),
            Expression::Literal(..) | Expression::Import { .. } | Expression::Constructor(..) => {
                Vec::new()
            }
            Expression::Apply {
                function,
                arguments,
                ..
            } => std::iter::once(function.as_ref())
                .chain(arguments.iter())
                .flat_map(|part| self.expression(part))
                .collect(),
            Expression::Lambda { clauses, .. } => clauses
                .iter()
                .flat_map(|clause| {
                    let guard = clause.guard.iter().flat_map(|guard| {
                        self.expression(&guard.expression)
                            .into_iter()
                            .chain(self.pattern(&guard.pattern))
                    });
                    clause
                        .patterns
                        .iter()
                        .flat_map(|pattern| self.pattern(pattern))
                        .chain(guard)
                        .chain(self.expression(&clause.body))
                        .collect::<Vec<_>>()
                })
                .collect(),
            Expression::Let {
                fragments, body, ..
            } => fragments
                .iter()
                .flat_map(|fragment| self.fragment(fragment))
                .chain(self.expression(body))
                .collect(),
            Expression::Record { fields, .. } => self.fields(fields),
            Expression::Update { record, fields, .. } => self
                .expression(record)
                .into_iter()
                .chain(self.fields(fields))
                .collect(),
            Expression::Field { record, label, .. } => {
                let member = label
                    .span
                    .as_ref()
                    .map(|span| (span, self.member(record, label)));
                self.expression(record).into_iter().chain(member).collect()
            }
            Expression::Annotate {
                expression,
                annotation,
                ..
            } => self
                .expression(expression)
                .into_iter()
                .chain(self.types(annotation))
                .collect(),
            Expression::Quote { splices, .. } => splices
                .iter()
                .flat_map(|splice| self.expression(splice))
                .collect(),
        }
    }

    /// The labels of a record's fields, and the names of their values.
    fn fields(&self, fields: &'module [(Identifier, Expression)]) -> Vec<(&'module Span, Named)> {
        fields
            .iter()
            .flat_map(|(label, value)| {
                let label = label
                    .span
                    .as_ref()
                    .map(|span| (span, named(&label.name, Kind::Property, Modifiers::NONE)));
                label.into_iter().chain(self.expression(value))
            })
            .collect()
    }

    /// What the label of a projection is: a field of a module or of a record, which is a
    /// function or another value by its type.
    fn member(&self, record: &Expression, label: &Identifier) -> Named {
        let of_module = |module: &Symbol| {
            self.checked
                .types
                .environment
                .modules
                .get(module)
                .and_then(|fields| fields.get(&label.name))
                .map(|scheme| is_function(&scheme.body))
        };
        let is_function = match record {
            Expression::Name(name) => match self.checked.expanded.exports.bindings.resolve(name) {
                Resolution::Found(Binding {
                    target: Target::Module(module),
                    ..
                }) => of_module(module),
                // A variable of a record type, which the resolved terms know by its place
                _ => name
                    .span
                    .as_ref()
                    .and_then(|span| self.uses.get(&key(span)))
                    .and_then(|id| self.schemes.get(id))
                    .and_then(|scheme| record_fields(&scheme.body))
                    .and_then(|fields| fields.fields.get(&label.name))
                    .map(is_function),
            },
            Expression::Import { module, .. } => of_module(module),
            _ => None,
        };
        let kind = if is_function == Some(true) {
            Kind::Function
        } else {
            Kind::Property
        };
        named(&label.name, kind, Modifiers::NONE)
    }

    /// The constructors that a pattern names.  The variables it binds are in the resolved
    /// terms.
    fn pattern(&self, pattern: &'module meta_lisp_kernel::Pattern) -> Vec<(&'module Span, Named)> {
        use meta_lisp_kernel::Pattern;
        match pattern {
            Pattern::Name(name) => name
                .span
                .as_ref()
                .and_then(|span| {
                    self.value(name)
                        .filter(|found| found.kind == Kind::EnumMember)
                        .map(|found| (span, found))
                })
                .into_iter()
                .collect(),
            Pattern::Wildcard(_) | Pattern::Literal(..) => Vec::new(),
            Pattern::Group(patterns, _)
            | Pattern::Or(patterns, _)
            | Pattern::Constructor(_, patterns, _) => patterns
                .iter()
                .flat_map(|pattern| self.pattern(pattern))
                .collect(),
            Pattern::As(_, pattern) => self.pattern(pattern),
            Pattern::Annotated(pattern, annotation) => self
                .pattern(pattern)
                .into_iter()
                .chain(self.types(annotation))
                .collect(),
        }
    }

    /// The names of a type.  A name that is not bound is a type variable, which a signature
    /// quantifies.
    fn types(&self, syntax: &'module TypeSyntax) -> Vec<(&'module Span, Named)> {
        match syntax {
            TypeSyntax::Name(name) => name
                .span
                .as_ref()
                .and_then(|span| Some((span, self.type_name(name)?)))
                .into_iter()
                .collect(),
            TypeSyntax::Apply(function, arguments, _) => std::iter::once(function.as_ref())
                .chain(arguments.iter())
                .flat_map(|part| self.types(part))
                .collect(),
            TypeSyntax::Record { fields, rest, .. } => {
                let fields = fields.iter().flat_map(|(label, field)| {
                    let label = label
                        .span
                        .as_ref()
                        .map(|span| (span, named(&label.name, Kind::Property, Modifiers::NONE)));
                    label.into_iter().chain(self.types(field))
                });
                let rest = rest.iter().filter_map(|rest| {
                    rest.span.as_ref().map(|span| {
                        (
                            span,
                            named(&rest.name, Kind::TypeParameter, Modifiers::NONE),
                        )
                    })
                });
                fields.chain(rest).collect()
            }
        }
    }

    fn type_name(&self, name: &Identifier) -> Option<Named> {
        match self.checked.expanded.exports.bindings.resolve_type(name) {
            Resolution::Found(binding) => {
                let modifiers = Modifiers::NONE.in_library(self.bound_in_library(binding));
                match &binding.target {
                    TypeTarget::Kernel(_) | TypeTarget::Data(_) | TypeTarget::Alias(_) => {
                        Some(named(&name.name, Kind::Type, modifiers))
                    }
                    TypeTarget::Parameter(_) => {
                        Some(named(&name.name, Kind::TypeParameter, Modifiers::NONE))
                    }
                    TypeTarget::Hidden => None,
                }
            }
            Resolution::Unbound => Some(named(&name.name, Kind::TypeParameter, Modifiers::NONE)),
            Resolution::Ambiguous(_) => None,
        }
    }

    /// The names of a binding line.
    fn fragment(&self, fragment: &'module Fragment) -> Vec<(&'module Span, Named)> {
        match fragment {
            Fragment::Define { name, value, .. } => {
                let defined = name.span.as_ref().and_then(|span| {
                    let hidden = macro_function_name("");
                    let found = match name.name.strip_prefix(hidden.as_str()) {
                        Some(macro_name) if is_macro_function(&name.name) => {
                            named(&Symbol::from(macro_name), Kind::Macro, Modifiers::NONE)
                        }
                        _ => self.value(name)?,
                    };
                    Some((span, declared(found)))
                });
                defined.into_iter().chain(self.expression(value)).collect()
            }
            Fragment::Signature {
                name, annotation, ..
            } => {
                let declared = name
                    .span
                    .as_ref()
                    .and_then(|span| Some((span, declared(self.value(name)?))));
                declared.into_iter().chain(self.types(annotation)).collect()
            }
            Fragment::Data(data) => {
                let name = data.name.span.as_ref().map(|span| {
                    (
                        span,
                        named(&data.name.name, Kind::Type, Modifiers::NONE.declared()),
                    )
                });
                let parameters = data.parameters.iter().filter_map(|parameter| {
                    let span = parameter.span.as_ref()?;
                    Some((
                        span,
                        named(
                            &parameter.name,
                            Kind::TypeParameter,
                            Modifiers::NONE.declared(),
                        ),
                    ))
                });
                let constructors = data.constructors.iter().flat_map(|constructor| {
                    let name = constructor.name.span.as_ref().map(|span| {
                        (
                            span,
                            named(
                                &constructor.name.name,
                                Kind::EnumMember,
                                Modifiers::NONE.declared(),
                            ),
                        )
                    });
                    name.into_iter().chain(
                        constructor
                            .fields
                            .iter()
                            .flat_map(|field| self.types(field)),
                    )
                });
                name.into_iter()
                    .chain(parameters)
                    .chain(constructors)
                    .collect()
            }
            Fragment::Module { name, .. } => name
                .span
                .as_ref()
                .map(|span| {
                    (
                        span,
                        named(&name.name, Kind::Namespace, Modifiers::NONE.declared()),
                    )
                })
                .into_iter()
                .collect(),
            Fragment::Step { form, syntax, .. } => self.step(form, syntax),
        }
    }

    /// The names of a step: the module that an `open` opens, the names that an alias binds and
    /// refers to, and the operators that a fixity declaration names.  The other steps hold
    /// nothing but notation.
    fn step(&self, form: &str, syntax: &'module Syntax) -> Vec<(&'module Span, Named)> {
        let form = KernelForm::ALL
            .into_iter()
            .find(|kernel| kernel.name() == form);
        match (form, syntax.as_group()) {
            (Some(KernelForm::Open), Some([_, module])) => names_in(module)
                .into_iter()
                .filter_map(|(name, span)| Some((span, self.value(&name)?)))
                .collect(),
            (Some(KernelForm::Alias), Some([_, new, _])) if new.as_group().is_some() => {
                // A type alias, with its name and parameters in a group, whose definition the
                // binding table keeps with the aliased type as written.  The alias is bound
                // with the scope that its step adds to the lines after it, which the name in
                // the step lacks, and which the scopes at the end of the module hold when the
                // alias is at its top level.
                let names = names_in(new);
                let exports = &self.checked.expanded.exports;
                let aliased = names.first().and_then(|(name, _)| {
                    let at_end = Identifier {
                        scopes: name.scopes.union(&exports.final_scopes),
                        ..name.clone()
                    };
                    match exports.bindings.resolve_type(&at_end) {
                        Resolution::Found(Binding {
                            target: TypeTarget::Alias(definition),
                            ..
                        }) => Some(self.types(&definition.aliased)),
                        _ => None,
                    }
                });
                let declared = names.into_iter().enumerate().map(|(index, (name, span))| {
                    let kind = if index == 0 {
                        Kind::Type
                    } else {
                        Kind::TypeParameter
                    };
                    (span, named(&name.name, kind, Modifiers::NONE.declared()))
                });
                declared.chain(aliased.into_iter().flatten()).collect()
            }
            (Some(KernelForm::Alias), Some([_, new, existing])) => {
                // The new name refers to what the existing name refers to
                let existing = names_in(existing).into_iter().find_map(|(name, span)| {
                    let found = self.value(&name).or_else(|| {
                        self.type_name(&name)
                            .filter(|found| found.kind == Kind::Type)
                    })?;
                    Some((span, found))
                });
                let new = names_in(new).into_iter().next().zip(existing.as_ref()).map(
                    |((name, span), (_, found))| {
                        (
                            span,
                            named(&name.name, found.kind, Modifiers::NONE.declared()),
                        )
                    },
                );
                new.into_iter().chain(existing).collect()
            }
            (Some(KernelForm::Fixity), Some(items)) => items
                .iter()
                .flat_map(names_in)
                .filter(|(name, _)| mixfix_elements(&name.name).is_some())
                .map(|(name, span)| (span, named(&name.name, Kind::Operator, Modifiers::NONE)))
                .collect(),
            _ => Vec::new(),
        }
    }
}

fn named(spelling: &Symbol, kind: Kind, modifiers: Modifiers) -> Named {
    Named {
        spelling: spelling.clone(),
        kind,
        modifiers,
    }
}

fn declared(found: Named) -> Named {
    Named {
        modifiers: found.modifiers.declared(),
        ..found
    }
}

/// The names in a tree that have a place, as identifiers with the scopes they carry.
fn names_in(syntax: &Syntax) -> Vec<(Identifier, &Span)> {
    match &syntax.kind {
        SyntaxKind::Name(name) => syntax
            .span
            .as_ref()
            .map(|span| {
                (
                    Identifier::new(name.clone(), syntax.scopes.clone(), Some(span.clone())),
                    span,
                )
            })
            .into_iter()
            .collect(),
        SyntaxKind::Group(items) => items.iter().flat_map(names_in).collect(),
        _ => Vec::new(),
    }
}
