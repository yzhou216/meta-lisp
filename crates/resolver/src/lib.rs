// SPDX-FileCopyrightText: 2026 Yiyu Zhou <yiyu@yiyuzhou.io>
//
// SPDX-License-Identifier: GPL-3.0-or-later

//! The resolver turns kernel terms into resolved terms.  Every name becomes the binding it
//! refers to, by the largest-subset rule of the sets-of-scopes model; every pattern name becomes
//! a constructor or a new variable, decided by scope; pattern lists are split by constructor
//! arity; and each block becomes a sequence of recursive groups, with the group's non-function
//! values in dependency order.
//!
//! Laziness is elaborated here too.  A function whose signature gives a parameter the type
//! `Lazy t` receives that argument as a thunk at every call that names the function directly,
//! and its body forces the parameter where it uses it.  Inferred types never introduce `Lazy`,
//! so the signatures are all the resolver needs.

mod laziness;
mod patterns;
mod terms;

use std::{
    collections::{BTreeMap, BTreeSet},
    sync::Arc,
};

use imbl::{HashMap, HashSet};
use meta_lisp_diagnostics::{Diagnostic, Outcome, Span};
use meta_lisp_kernel::{
    Binding, BindingTable, Expression, Fragment, Identifier, ModuleId, Resolution, Target,
    VariableId,
};
use meta_lisp_tree::Symbol;

pub use terms::{
    Clause, Definition, Group, Guard, Lambda, Pattern, ResolvedModule, Signature, Term,
};

use crate::patterns::{single_pattern, split_patterns};

/// Which parameters of a function are lazy, for every function that has one.
pub type LazyTable = HashMap<VariableId, Arc<[bool]>>;

fn error(code: &'static str, message: impl Into<String>, span: Option<&Span>) -> Box<Diagnostic> {
    Box::new(Diagnostic::error(code, message).at_optional(span.cloned()))
}

trait BoxedNote {
    fn with_note_boxed(self, note: &str) -> Self;
}

impl BoxedNote for Box<Diagnostic> {
    fn with_note_boxed(self, note: &str) -> Self {
        Box::new((*self).with_note(note))
    }
}

/// Resolves a module's body against the bindings the expander collected.  `known_lazy` holds
/// the lazy parameters of functions in modules compiled before this one.
pub fn resolve_module(
    id: ModuleId,
    body: &Expression,
    bindings: &BindingTable,
    known_lazy: &LazyTable,
) -> Outcome<ResolvedModule> {
    let (fragments, body) = match body {
        Expression::Let {
            fragments, body, ..
        } => (fragments.to_vec(), (**body).clone()),
        other => (Vec::new(), other.clone()),
    };
    let module_lazy = laziness::lazy_functions(&fragments, bindings);
    let context = Context {
        bindings: bindings.clone(),
        lazy_functions: known_lazy.clone().union(module_lazy.clone()),
        lazy_variables: HashSet::new(),
    };
    let groups = context.groups(&fragments)?;
    let body = context.resolve(&body)?;
    Ok(ResolvedModule {
        id,
        groups: groups.into(),
        body,
        bindings: bindings.clone(),
        lazy: module_lazy,
    })
}

/// What resolution needs at a point of the program.
#[derive(Clone)]
struct Context {
    bindings: BindingTable,
    lazy_functions: LazyTable,
    /// Parameters that hold thunks, which a use forces
    lazy_variables: HashSet<VariableId>,
}

impl Context {
    fn with_lazy(&self, lazy: &LazyTable) -> Self {
        Self {
            lazy_functions: self.lazy_functions.clone().union(lazy.clone()),
            ..self.clone()
        }
    }

    /// The variable a definition binds, read back from the table the expander filled in.
    fn defined_variable(&self, name: &Identifier) -> Outcome<VariableId> {
        match self.bindings.resolve(name) {
            Resolution::Found(Binding {
                target: Target::Variable(id),
                ..
            }) => Ok(*id),
            _ => Err(error(
                "internal",
                format!("the definition of `{}` has no variable", name.name),
                name.span.as_ref(),
            )),
        }
    }

    fn groups(&self, fragments: &[Fragment]) -> Outcome<Vec<Group>> {
        let context = self.with_lazy(&laziness::lazy_functions(fragments, &self.bindings));
        fragments
            .chunk_by(|first, second| first.is_value() && second.is_value())
            .filter(|chunk| chunk.iter().all(Fragment::is_value))
            .map(|chunk| context.group(chunk))
            .collect()
    }

    fn group(&self, fragments: &[Fragment]) -> Outcome<Group> {
        let definitions: Vec<Definition> = fragments
            .iter()
            .filter_map(|fragment| match fragment {
                Fragment::Define { name, value, span } => Some((name, value, span)),
                _ => None,
            })
            .map(|(name, value, span)| {
                let id = self.defined_variable(name)?;
                let value = match (value, self.lazy_functions.get(&id)) {
                    (Expression::Lambda { clauses, span }, Some(lazy)) => {
                        self.lambda(clauses, span, Some(lazy))?
                    }
                    (value, _) => self.resolve(value)?,
                };
                Ok(Definition {
                    id,
                    name: name.name.clone(),
                    value,
                    span: span.clone(),
                })
            })
            .collect::<Outcome<_>>()?;
        let signatures: Vec<Signature> = fragments
            .iter()
            .filter_map(|fragment| match fragment {
                Fragment::Signature {
                    name,
                    annotation,
                    span,
                } => Some((name, annotation, span)),
                _ => None,
            })
            .map(|(name, annotation, span)| {
                let id = match self.bindings.resolve(name) {
                    Resolution::Found(Binding {
                        target: Target::Variable(id),
                        ..
                    }) if definitions.iter().any(|definition| definition.id == *id) => *id,
                    _ => {
                        return Err(error(
                            "signature-without-definition",
                            format!(
                                "the signature for `{}` has no definition in the same group",
                                name.name
                            ),
                            span.as_ref(),
                        ));
                    }
                };
                Ok(Signature {
                    id,
                    name: name.name.clone(),
                    annotation: annotation.clone(),
                    span: span.clone(),
                })
            })
            .collect::<Outcome<_>>()?;
        let data = fragments
            .iter()
            .filter_map(|fragment| match fragment {
                Fragment::Data(data) => Some(data.clone()),
                _ => None,
            })
            .collect();
        let (functions, values): (Vec<Definition>, Vec<Definition>) = definitions
            .into_iter()
            .partition(|definition| matches!(definition.value, Term::Lambda(_)));
        Ok(Group {
            functions,
            values: dependency_order(values)?,
            data,
            signatures,
        })
    }

    fn reference(&self, name: &Identifier) -> Outcome<Term> {
        let span = name.span.clone();
        if &*name.name == "_" {
            return Err(error(
                "wildcard-value",
                "`_` is a wildcard and has no value",
                span.as_ref(),
            ));
        }
        let resolution = match self.bindings.resolve(name) {
            Resolution::Unbound => self.bindings.resolve_by_first_part(name),
            other => other,
        };
        match resolution {
            Resolution::Found(binding) => match &binding.target {
                Target::Variable(id) => {
                    let variable = Term::Variable {
                        id: *id,
                        name: name.name.clone(),
                        span,
                    };
                    Ok(if self.lazy_variables.contains(id) {
                        Term::Force(Arc::new(variable))
                    } else {
                        variable
                    })
                }
                Target::Constructor(info) => Ok(Term::Constructor(info.clone(), span)),
                Target::Primitive(primitive) => Ok(Term::Primitive(*primitive, span)),
                Target::PrimitiveRecord(record) => Ok(Term::PrimitiveRecord(*record)),
                Target::Module(id) => Ok(Term::Module(id.clone())),
                Target::ModuleField(module, field) => Ok(Term::Field {
                    record: Arc::new(Term::Module(module.clone())),
                    label: field.clone(),
                    span,
                }),
                Target::Form(form) => Err(error(
                    "form-as-value",
                    format!(
                        "`{}` is the kernel form `{}` and has no value",
                        name.name,
                        form.name()
                    ),
                    span.as_ref(),
                )),
                Target::Macro { .. } => Err(error(
                    "macro-as-value",
                    format!(
                        "`{}` is a macro and has no value; call it with arguments",
                        name.name
                    ),
                    span.as_ref(),
                )),
                Target::Hidden => Err(error(
                    "hidden-name",
                    format!("`{}` is hidden here", name.name),
                    span.as_ref(),
                )),
            },
            Resolution::Unbound => Err(error(
                "unbound-name",
                format!("`{}` is not bound", name.name),
                span.as_ref(),
            )),
            Resolution::Ambiguous(_) => Err(error(
                "ambiguous-name",
                format!("`{}` refers to more than one binding here", name.name),
                span.as_ref(),
            )),
        }
    }

    /// The lazy parameters of a function that a call names directly.
    fn lazy_parameters_of(&self, function: &Term) -> Option<Arc<[bool]>> {
        match function {
            Term::Variable { id, .. } => self.lazy_functions.get(id).cloned(),
            _ => None,
        }
    }

    fn resolve(&self, expression: &Expression) -> Outcome<Term> {
        match expression {
            Expression::Name(name) => self.reference(name),
            Expression::Literal(literal, span) => Ok(Term::Literal(literal.clone(), span.clone())),
            Expression::Apply {
                function,
                arguments,
                span,
            } => {
                let function = self.resolve(function)?;
                let lazy = self.lazy_parameters_of(&function);
                let arguments = arguments
                    .iter()
                    .enumerate()
                    .map(|(index, argument)| {
                        let argument = self.resolve(argument)?;
                        let delayed = lazy
                            .as_ref()
                            .is_some_and(|lazy| lazy.get(index).copied().unwrap_or(false));
                        Ok(if delayed {
                            Term::Delay(Arc::new(argument))
                        } else {
                            argument
                        })
                    })
                    .collect::<Outcome<_>>()?;
                Ok(Term::Apply {
                    function: Arc::new(function),
                    arguments,
                    span: span.clone(),
                })
            }
            Expression::Lambda { clauses, span } => self.lambda(clauses, span, None),
            Expression::Let {
                fragments, body, ..
            } => {
                let context = self.with_lazy(&laziness::lazy_functions(fragments, &self.bindings));
                Ok(Term::Let {
                    groups: context.groups(fragments)?.into(),
                    body: Arc::new(context.resolve(body)?),
                })
            }
            Expression::Record { fields, span } => Ok(Term::Record {
                fields: self.fields(fields)?,
                span: span.clone(),
            }),
            Expression::Field {
                record,
                label,
                span,
            } => Ok(Term::Field {
                record: Arc::new(self.resolve(record)?),
                label: label.name.clone(),
                span: span.clone(),
            }),
            Expression::Update {
                record,
                fields,
                span,
            } => Ok(Term::Update {
                record: Arc::new(self.resolve(record)?),
                fields: self.fields(fields)?,
                span: span.clone(),
            }),
            Expression::Annotate {
                expression,
                annotation,
                span,
            } => Ok(Term::Annotate {
                term: Arc::new(self.resolve(expression)?),
                annotation: annotation.clone(),
                span: span.clone(),
            }),
            Expression::Quote {
                template,
                splices,
                span,
            } => Ok(Term::Quote {
                template: template.clone(),
                splices: splices
                    .iter()
                    .map(|splice| self.resolve(splice))
                    .collect::<Outcome<_>>()?,
                span: span.clone(),
            }),
            Expression::Import { module, .. } => Ok(Term::Module(module.clone())),
            Expression::Constructor(info, span) => {
                Ok(Term::Constructor(info.clone(), span.clone()))
            }
        }
    }

    fn fields(&self, fields: &[(Identifier, Expression)]) -> Outcome<Arc<[(Symbol, Term)]>> {
        fields
            .iter()
            .map(|(label, value)| Ok((label.name.clone(), self.resolve(value)?)))
            .collect()
    }

    /// A lambda; `lazy` marks the parameters that a signature declares lazy.
    fn lambda(
        &self,
        clauses: &[meta_lisp_kernel::Clause],
        span: &Option<Span>,
        lazy: Option<&Arc<[bool]>>,
    ) -> Outcome<Term> {
        let clauses: Vec<Clause> = clauses
            .iter()
            .map(|clause| self.clause(clause, lazy))
            .collect::<Outcome<_>>()?;
        let arity = clauses[0].patterns.len();
        if let Some(odd) = clauses.iter().find(|clause| clause.patterns.len() != arity) {
            return Err(error(
                "clause-arity",
                format!(
                    "every clause of a function needs the same number of patterns, but this one has {} and the first has {arity}",
                    odd.patterns.len()
                ),
                odd.span.as_ref(),
            ));
        }
        Ok(Term::Lambda(Arc::new(Lambda {
            arity,
            clauses: clauses.into(),
            span: span.clone(),
        })))
    }

    /// The context with variables bound, and with the lazy ones marked.
    fn with_variables(&self, variables: &[(Identifier, VariableId)], lazy: &[VariableId]) -> Self {
        let bindings = variables
            .iter()
            .fold(self.bindings.clone(), |table, (name, id)| {
                table.bind(
                    &name.name,
                    Binding {
                        scopes: name.scopes.clone(),
                        target: Target::Variable(*id),
                        span: name.span.clone(),
                    },
                )
            });
        Self {
            bindings,
            lazy_variables: lazy
                .iter()
                .fold(self.lazy_variables.clone(), |set, id| set.update(*id)),
            ..self.clone()
        }
    }

    fn clause(
        &self,
        clause: &meta_lisp_kernel::Clause,
        lazy: Option<&Arc<[bool]>>,
    ) -> Outcome<Clause> {
        let patterns = split_patterns(&clause.patterns, &self.bindings)?;
        let lazy_variables: Vec<VariableId> = patterns
            .iter()
            .enumerate()
            .filter(|(index, _)| lazy.is_some_and(|lazy| lazy.get(*index).copied().unwrap_or(false)))
            .map(|(_, pattern)| match pattern {
                Pattern::Variable { id, .. } => Ok(Some(*id)),
                Pattern::Wildcard(_) => Ok(None),
                other => Err(error(
                    "lazy-pattern",
                    "a lazy parameter can only be matched by a variable or `_`, since matching would force it",
                    other.span(),
                )),
            })
            .filter_map(Result::transpose)
            .collect::<Outcome<_>>()?;
        let guard_pattern = clause
            .guard
            .as_ref()
            .map(|guard| single_pattern(&guard.pattern, &self.bindings))
            .transpose()?;
        let pattern_variables: Vec<(Identifier, VariableId)> = patterns
            .iter()
            .flat_map(|pattern| pattern.variables())
            .collect();
        let variables: Vec<(Identifier, VariableId)> = pattern_variables
            .iter()
            .cloned()
            .chain(guard_pattern.iter().flat_map(|pattern| pattern.variables()))
            .collect();
        if let Some((duplicate, _)) = variables.iter().enumerate().find_map(|(index, variable)| {
            variables[..index]
                .iter()
                .any(|(earlier, _)| earlier.name == variable.0.name)
                .then_some(variable)
        }) {
            return Err(error(
                "duplicate-pattern-variable",
                format!("`{}` is bound twice in one clause", duplicate.name),
                duplicate.span.as_ref(),
            ));
        }
        // The guard expression sees the clause's patterns; the guard's own pattern binds for the
        // body
        let guard = clause
            .guard
            .as_ref()
            .zip(guard_pattern)
            .map(|(guard, pattern)| {
                let context = self.with_variables(&pattern_variables, &lazy_variables);
                Ok::<_, Box<Diagnostic>>(Guard {
                    expression: context.resolve(&guard.expression)?,
                    pattern,
                })
            })
            .transpose()?;
        let body_context = self.with_variables(&variables, &lazy_variables);
        Ok(Clause {
            patterns: patterns.into(),
            guard,
            body: Arc::new(body_context.resolve(&clause.body)?),
            span: clause.span.clone(),
        })
    }
}

/// Orders a group's non-function values so that each comes after the values it uses outside a
/// lambda.  A value that needs itself that way has no value at all, as in `ones = 1 :: ones`.
fn dependency_order(values: Vec<Definition>) -> Outcome<Vec<Definition>> {
    let ids: BTreeSet<VariableId> = values.iter().map(|value| value.id).collect();
    let needs: BTreeMap<VariableId, BTreeSet<VariableId>> = values
        .iter()
        .map(|value| {
            let used = direct_references(&value.value)
                .into_iter()
                .filter(|id| ids.contains(id))
                .collect();
            (value.id, used)
        })
        .collect();
    // Each round places the first value whose needs are all placed; a round that finds none
    // means the rest need themselves
    let placed = (0..values.len()).try_fold(Vec::<usize>::new(), |placed, _| {
        let is_placed = |id: &VariableId| placed.iter().any(|&index| values[index].id == *id);
        values
            .iter()
            .enumerate()
            .find(|(index, value)| {
                !placed.contains(index) && needs[&value.id].iter().all(is_placed)
            })
            .map(|(index, _)| placed.iter().copied().chain([index]).collect())
            .ok_or_else(|| placed.clone())
    });
    match placed {
        Ok(order) => Ok(order
            .into_iter()
            .map(|index| values[index].clone())
            .collect()),
        Err(placed) => {
            let stuck = values
                .iter()
                .enumerate()
                .find(|(index, _)| !placed.contains(index))
                .map(|(_, value)| value)
                .expect("some value is not placed");
            Err(error(
                "recursive-value",
                format!("`{}` needs its own value to be computed, so it has none", stuck.name),
                stuck.span.as_ref(),
            )
            .with_note_boxed("a value can refer to itself only from inside a function, as in `stream = Cons 1 (_ => stream)`"))
        }
    }
}

/// Variables a term uses without going through a lambda or a delayed argument.
fn direct_references(term: &Term) -> Vec<VariableId> {
    match term {
        Term::Variable { id, .. } => vec![*id],
        Term::Lambda(_)
        | Term::Delay(_)
        | Term::Constructor(..)
        | Term::Primitive(..)
        | Term::PrimitiveRecord(_)
        | Term::Module(_)
        | Term::Literal(..) => Vec::new(),
        Term::Quote { splices, .. } => splices.iter().flat_map(direct_references).collect(),
        Term::Force(inner) => direct_references(inner),
        Term::Apply {
            function,
            arguments,
            ..
        } => direct_references(function)
            .into_iter()
            .chain(arguments.iter().flat_map(direct_references))
            .collect(),
        Term::Let { groups, body } => groups
            .iter()
            .flat_map(|group| {
                group
                    .values
                    .iter()
                    .flat_map(|value| direct_references(&value.value))
            })
            .chain(direct_references(body))
            .collect(),
        Term::Record { fields, .. } => fields
            .iter()
            .flat_map(|(_, value)| direct_references(value))
            .collect(),
        Term::Field { record, .. } => direct_references(record),
        Term::Update { record, fields, .. } => direct_references(record)
            .into_iter()
            .chain(
                fields
                    .iter()
                    .flat_map(|(_, value)| direct_references(value)),
            )
            .collect(),
        Term::Annotate { term, .. } => direct_references(term),
    }
}
