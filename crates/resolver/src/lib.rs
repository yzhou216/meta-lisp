// SPDX-FileCopyrightText: 2026 Yiyu Zhou <yiyu@yiyuzhou.io>
//
// SPDX-License-Identifier: GPL-3.0-or-later

//! The resolver turns kernel terms into resolved terms.  Every name becomes the binding it
//! refers to, by the largest-subset rule of the sets-of-scopes model; every pattern name becomes
//! a constructor or a new variable, decided by scope; pattern lists are split by constructor
//! arity; and each block becomes a sequence of recursive groups, with the group's non-function
//! values in dependency order.
//!
//! Laziness is left to the type checker, which knows the types that decide it: the resolved
//! terms have no delays or forces until it inserts them.

mod patterns;
mod terms;

use std::{
    collections::{BTreeMap, BTreeSet},
    sync::Arc,
};

use meta_lisp_diagnostics::{Diagnostic, Outcome, Span};
use meta_lisp_kernel::{
    Binding, BindingTable, Expression, Fragment, Identifier, KERNEL_MODULE, ModuleId, Resolution,
    Target, VariableId, kernel_values,
};
use meta_lisp_tree::Symbol;

pub use terms::{
    Clause, Definition, Group, Guard, Lambda, Pattern, ResolvedModule, Signature, Term,
};

use crate::patterns::{single_pattern, split_patterns};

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

/// A module as a value: its record.  The kernel module has no code of its own, so its record
/// is built where it is used, from the kernel names that have a value.  A primitive of a record
/// such as `%integer` is a field of that record, not of the kernel module.
fn module_term(id: &ModuleId, span: &Option<Span>) -> Term {
    if **id == *KERNEL_MODULE {
        Term::Record {
            fields: kernel_values()
                .into_iter()
                .filter(|(_, target)| {
                    !matches!(target, Target::Primitive(primitive) if primitive.record_field().is_some())
                })
                .filter_map(|(name, target)| kernel_value(&target, span).map(|term| (name, term)))
                .collect(),
            span: span.clone(),
        }
    } else {
        Term::Module(id.clone())
    }
}

/// The value of a kernel name, or `None` for a kernel form, which has none.
fn kernel_value(target: &Target, span: &Option<Span>) -> Option<Term> {
    match target {
        Target::Primitive(primitive) => Some(Term::Primitive(*primitive, span.clone())),
        Target::PrimitiveRecord(record) => Some(Term::PrimitiveRecord(*record)),
        Target::Constructor(info) => Some(Term::Constructor(info.clone(), span.clone())),
        _ => None,
    }
}

/// Resolves a module's body against the bindings the expander collected.
pub fn resolve_module(
    id: ModuleId,
    body: &Expression,
    bindings: &BindingTable,
) -> Outcome<ResolvedModule> {
    let (fragments, body) = match body {
        Expression::Let {
            fragments, body, ..
        } => (fragments.to_vec(), (**body).clone()),
        other => (Vec::new(), other.clone()),
    };
    let context = Context {
        bindings: bindings.clone(),
    };
    let groups = context.groups(&fragments)?;
    let body = context.resolve(&body)?;
    Ok(ResolvedModule {
        id,
        groups: groups.into(),
        body,
        bindings: bindings.clone(),
    })
}

/// What resolution needs at a point of the program.
#[derive(Clone)]
struct Context {
    bindings: BindingTable,
}

impl Context {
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
        fragments
            .chunk_by(|first, second| first.is_value() && second.is_value())
            .filter(|chunk| chunk.iter().all(Fragment::is_value))
            .map(|chunk| self.group(chunk))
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
                Ok(Definition {
                    id: self.defined_variable(name)?,
                    name: name.name.clone(),
                    value: self.resolve(value)?,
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
                Target::Variable(id) => Ok(Term::Variable {
                    id: *id,
                    name: name.name.clone(),
                    span,
                }),
                Target::Constructor(info) => Ok(Term::Constructor(info.clone(), span)),
                Target::Primitive(primitive) => Ok(Term::Primitive(*primitive, span)),
                Target::PrimitiveRecord(record) => Ok(Term::PrimitiveRecord(*record)),
                Target::Module(id) => Ok(module_term(id, &span)),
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

    fn resolve(&self, expression: &Expression) -> Outcome<Term> {
        match expression {
            Expression::Name(name) => self.reference(name),
            Expression::Literal(literal, span) => Ok(Term::Literal(literal.clone(), span.clone())),
            Expression::Apply {
                function,
                arguments,
                span,
            } => Ok(Term::Apply {
                function: Arc::new(self.resolve(function)?),
                arguments: arguments
                    .iter()
                    .map(|argument| self.resolve(argument))
                    .collect::<Outcome<_>>()?,
                span: span.clone(),
            }),
            Expression::Lambda { clauses, span } => self.lambda(clauses, span),
            Expression::Let {
                fragments, body, ..
            } => Ok(Term::Let {
                groups: self.groups(fragments)?.into(),
                body: Arc::new(self.resolve(body)?),
            }),
            Expression::Record { fields, span } => Ok(Term::Record {
                fields: self.fields(fields)?,
                span: span.clone(),
            }),
            Expression::Field {
                record,
                label,
                span,
            } => match self.kernel_field(record, &label.name, span) {
                Some(term) => Ok(term),
                None => Ok(Term::Field {
                    record: Arc::new(self.resolve(record)?),
                    label: label.name.clone(),
                    span: span.clone(),
                }),
            },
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
            Expression::Import { module, span, .. } => Ok(module_term(module, span)),
            Expression::Constructor(info, span) => {
                Ok(Term::Constructor(info.clone(), span.clone()))
            }
        }
    }

    /// A field of the kernel module, as `Kernel.%integer` reaches it, which is the kernel's
    /// value itself rather than a projection from the module's record.
    fn kernel_field(
        &self,
        record: &Expression,
        label: &Symbol,
        span: &Option<Span>,
    ) -> Option<Term> {
        let is_kernel = match record {
            Expression::Name(name) => matches!(
                self.bindings.resolve(name),
                Resolution::Found(Binding {
                    target: Target::Module(id),
                    ..
                }) if **id == *KERNEL_MODULE
            ),
            Expression::Import { module, .. } => **module == *KERNEL_MODULE,
            _ => false,
        };
        is_kernel
            .then(|| {
                kernel_values()
                    .into_iter()
                    .find(|(name, _)| name == label)
                    .and_then(|(_, target)| kernel_value(&target, span))
            })
            .flatten()
    }

    fn fields(&self, fields: &[(Identifier, Expression)]) -> Outcome<Arc<[(Symbol, Term)]>> {
        fields
            .iter()
            .map(|(label, value)| Ok((label.name.clone(), self.resolve(value)?)))
            .collect()
    }

    fn lambda(&self, clauses: &[meta_lisp_kernel::Clause], span: &Option<Span>) -> Outcome<Term> {
        let clauses: Vec<Clause> = clauses
            .iter()
            .map(|clause| self.clause(clause))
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

    /// The context with variables bound.
    fn with_variables(&self, variables: &[(Identifier, VariableId)]) -> Self {
        Self {
            bindings: variables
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
                }),
        }
    }

    fn clause(&self, clause: &meta_lisp_kernel::Clause) -> Outcome<Clause> {
        let patterns = split_patterns(&clause.patterns, &self.bindings)?;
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
                let context = self.with_variables(&pattern_variables);
                Ok::<_, Box<Diagnostic>>(Guard {
                    expression: context.resolve(&guard.expression)?,
                    pattern,
                })
            })
            .transpose()?;
        let body_context = self.with_variables(&variables);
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
    let positions: BTreeMap<VariableId, usize> = values
        .iter()
        .enumerate()
        .map(|(position, value)| (value.id, position))
        .collect();
    let needs: Vec<BTreeSet<usize>> = values
        .iter()
        .map(|value| {
            direct_references(&value.value)
                .into_iter()
                .filter_map(|id| positions.get(&id).copied())
                .collect()
        })
        .collect();
    let order = placement_order(&needs);
    let placed: BTreeSet<usize> = order.iter().copied().collect();
    match (0..values.len()).find(|position| !placed.contains(position)) {
        None => Ok(order
            .into_iter()
            .map(|position| values[position].clone())
            .collect()),
        Some(stuck) => Err(error(
            "recursive-value",
            format!(
                "`{}` needs its own value to be computed, so it has none",
                values[stuck].name
            ),
            values[stuck].span.as_ref(),
        )
        .with_note_boxed("a value can refer to itself only from inside a function, as in `stream = Cons 1 (_ => stream)`")),
    }
}

/// The order to place items in when each needs the items at some positions before it: each
/// round places the first item, by position, whose needs are all placed.  Items that need
/// themselves, directly or through others, are never placed and are left out.  Each item is
/// looked at once for each of its needs, so the order takes time in proportion to the number of
/// items and needs.
pub fn placement_order(needs: &[BTreeSet<usize>]) -> Vec<usize> {
    let needed_by = needs.iter().enumerate().fold(
        vec![Vec::new(); needs.len()],
        |mut needed_by: Vec<Vec<usize>>, (position, needs)| {
            needs
                .iter()
                .for_each(|need| needed_by[*need].push(position));
            needed_by
        },
    );
    // How many needs of each item are not placed yet, and the items whose needs all are
    let mut waiting: Vec<usize> = needs.iter().map(BTreeSet::len).collect();
    let mut ready: BTreeSet<usize> = (0..needs.len())
        .filter(|position| waiting[*position] == 0)
        .collect();
    std::iter::from_fn(|| {
        let placed = ready.pop_first()?;
        needed_by[placed].iter().for_each(|dependent| {
            waiting[*dependent] -= 1;
            if waiting[*dependent] == 0 {
                ready.insert(*dependent);
            }
        });
        Some(placed)
    })
    .collect()
}

/// Variables a term uses without going through a lambda.  A delayed argument still counts,
/// though the resolver's terms have none, since a value that refers to itself through a lazy
/// field or parameter has no value either.
fn direct_references(term: &Term) -> Vec<VariableId> {
    direct_references_after(Vec::new(), term)
}

/// The variables found so far followed by those a term uses without going through a lambda.
/// One list is passed through the whole term, so a deeply nested term takes time linear in
/// its size rather than copying the list at each level.
fn direct_references_after(found: Vec<VariableId>, term: &Term) -> Vec<VariableId> {
    let fields_after = |found, fields: &[(Symbol, Term)]| {
        fields.iter().fold(found, |found, (_, value)| {
            direct_references_after(found, value)
        })
    };
    match term {
        Term::Variable { id, .. } => {
            let mut found = found;
            found.push(*id);
            found
        }
        Term::Lambda(_)
        | Term::Constructor(..)
        | Term::Primitive(..)
        | Term::PrimitiveRecord(_)
        | Term::Module(_)
        | Term::Literal(..) => found,
        Term::Quote { splices, .. } => splices.iter().fold(found, direct_references_after),
        Term::Delay(inner) | Term::Force(inner) => direct_references_after(found, inner),
        Term::Apply {
            function,
            arguments,
            ..
        } => arguments.iter().fold(
            direct_references_after(found, function),
            direct_references_after,
        ),
        Term::Let { groups, body } => {
            let found = groups
                .iter()
                .flat_map(|group| group.values.iter())
                .fold(found, |found, value| {
                    direct_references_after(found, &value.value)
                });
            direct_references_after(found, body)
        }
        Term::Record { fields, .. } => fields_after(found, fields),
        Term::Field { record, .. } => direct_references_after(found, record),
        Term::Update { record, fields, .. } => {
            fields_after(direct_references_after(found, record), fields)
        }
        Term::Annotate { term, .. } => direct_references_after(found, term),
    }
}

#[cfg(test)]
mod tests {
    use super::*;

    fn needs(lists: &[&[usize]]) -> Vec<BTreeSet<usize>> {
        lists
            .iter()
            .map(|list| list.iter().copied().collect())
            .collect()
    }

    #[test]
    fn each_round_places_the_first_item_whose_needs_are_placed() {
        assert_eq!(placement_order(&needs(&[&[2], &[], &[]])), [1, 2, 0]);
        assert_eq!(placement_order(&needs(&[&[1], &[], &[0, 1]])), [1, 0, 2]);
        // Items that need themselves, or another such item, are left out
        assert_eq!(placement_order(&needs(&[&[1], &[1], &[], &[0]])), [2]);
    }

    #[test]
    fn a_long_chain_is_placed_in_one_pass() {
        let items = 100_000;
        let chain: Vec<BTreeSet<usize>> = (0..items)
            .map(|item| (item + 1..items).take(1).collect())
            .collect();
        assert_eq!(
            placement_order(&chain),
            (0..items).rev().collect::<Vec<_>>()
        );
    }
}
