// SPDX-FileCopyrightText: 2026 Yiyu Zhou <yiyu@yiyuzhou.io>
//
// SPDX-License-Identifier: GPL-3.0-or-later

//! The resolver turns kernel terms into resolved terms.  Every name becomes the binding it
//! refers to, by the largest-subset rule of the sets-of-scopes model; every pattern name becomes
//! a constructor or a new variable, decided by scope; pattern lists are split by constructor
//! arity; and each block becomes a sequence of recursive groups, with the group's non-function
//! values in dependency order.

mod terms;

use std::{
    collections::{BTreeMap, BTreeSet},
    hash::{DefaultHasher, Hash, Hasher},
    sync::Arc,
};

use meta_lisp_diagnostics::{Diagnostic, Outcome, Span};
use meta_lisp_kernel::{
    Binding, BindingTable, ConstructorInfo, Expression, Fragment, Identifier, ModuleId,
    Pattern as RawPattern, Resolution, Target, VariableId,
};
use meta_lisp_tree::Symbol;

pub use terms::{
    Clause, Definition, Group, Guard, Lambda, Pattern, ResolvedModule, Signature, Term,
};

fn error(code: &'static str, message: impl Into<String>, span: Option<&Span>) -> Box<Diagnostic> {
    Box::new(Diagnostic::error(code, message).at_optional(span.cloned()))
}

/// Resolves a module's body against the bindings the expander collected.
pub fn resolve_module(
    id: ModuleId,
    body: &Expression,
    bindings: &BindingTable,
) -> Outcome<ResolvedModule> {
    match body {
        Expression::Let {
            fragments, body, ..
        } => {
            let groups = groups(fragments, bindings)?;
            let body = resolve(body, bindings)?;
            Ok(ResolvedModule {
                id,
                groups: groups.into(),
                body,
                bindings: bindings.clone(),
            })
        }
        other => Ok(ResolvedModule {
            id,
            groups: Arc::from([]),
            body: resolve(other, bindings)?,
            bindings: bindings.clone(),
        }),
    }
}

/// The variable a definition binds, read back from the table the expander filled in.
fn defined_variable(name: &Identifier, bindings: &BindingTable) -> Outcome<VariableId> {
    match bindings.resolve(name) {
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

fn groups(fragments: &[Fragment], bindings: &BindingTable) -> Outcome<Vec<Group>> {
    fragments
        .chunk_by(|first, second| first.is_value() && second.is_value())
        .filter(|chunk| chunk.iter().all(Fragment::is_value))
        .map(|chunk| group(chunk, bindings))
        .collect()
}

fn group(fragments: &[Fragment], bindings: &BindingTable) -> Outcome<Group> {
    let definitions: Vec<Definition> = fragments
        .iter()
        .filter_map(|fragment| match fragment {
            Fragment::Define { name, value, span } => Some((name, value, span)),
            _ => None,
        })
        .map(|(name, value, span)| {
            Ok(Definition {
                id: defined_variable(name, bindings)?,
                name: name.name.clone(),
                value: resolve(value, bindings)?,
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
            let id = match bindings.resolve(name) {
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

trait BoxedNote {
    fn with_note_boxed(self, note: &str) -> Self;
}

impl BoxedNote for Box<Diagnostic> {
    fn with_note_boxed(self, note: &str) -> Self {
        Box::new((*self).with_note(note))
    }
}

/// Variables a term uses without going through a lambda.
fn direct_references(term: &Term) -> Vec<VariableId> {
    match term {
        Term::Variable { id, .. } => vec![*id],
        Term::Lambda(_)
        | Term::Constructor(..)
        | Term::Primitive(..)
        | Term::PrimitiveRecord(_)
        | Term::Module(_)
        | Term::Literal(..)
        | Term::Quote(_) => Vec::new(),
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

fn reference(name: &Identifier, bindings: &BindingTable) -> Outcome<Term> {
    let span = name.span.clone();
    if &*name.name == "_" {
        return Err(error(
            "wildcard-value",
            "`_` is a wildcard and has no value",
            span.as_ref(),
        ));
    }
    match bindings.resolve(name) {
        Resolution::Found(binding) => match &binding.target {
            Target::Variable(id) => Ok(Term::Variable {
                id: *id,
                name: name.name.clone(),
                span,
            }),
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

fn resolve(expression: &Expression, bindings: &BindingTable) -> Outcome<Term> {
    match expression {
        Expression::Name(name) => reference(name, bindings),
        Expression::Literal(literal, span) => Ok(Term::Literal(literal.clone(), span.clone())),
        Expression::Apply {
            function,
            arguments,
            span,
        } => Ok(Term::Apply {
            function: Arc::new(resolve(function, bindings)?),
            arguments: arguments
                .iter()
                .map(|argument| resolve(argument, bindings))
                .collect::<Outcome<_>>()?,
            span: span.clone(),
        }),
        Expression::Lambda { clauses, span } => {
            let clauses: Vec<Clause> = clauses
                .iter()
                .map(|clause| resolve_clause(clause, bindings))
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
        Expression::Let {
            fragments, body, ..
        } => Ok(Term::Let {
            groups: groups(fragments, bindings)?.into(),
            body: Arc::new(resolve(body, bindings)?),
        }),
        Expression::Record { fields, span } => Ok(Term::Record {
            fields: resolve_fields(fields, bindings)?,
            span: span.clone(),
        }),
        Expression::Field {
            record,
            label,
            span,
        } => Ok(Term::Field {
            record: Arc::new(resolve(record, bindings)?),
            label: label.name.clone(),
            span: span.clone(),
        }),
        Expression::Update {
            record,
            fields,
            span,
        } => Ok(Term::Update {
            record: Arc::new(resolve(record, bindings)?),
            fields: resolve_fields(fields, bindings)?,
            span: span.clone(),
        }),
        Expression::Annotate {
            expression,
            annotation,
            span,
        } => Ok(Term::Annotate {
            term: Arc::new(resolve(expression, bindings)?),
            annotation: annotation.clone(),
            span: span.clone(),
        }),
        Expression::Quote(syntax) => Ok(Term::Quote(syntax.clone())),
        Expression::Import { module, .. } => Ok(Term::Module(module.clone())),
        Expression::Constructor(info, span) => Ok(Term::Constructor(info.clone(), span.clone())),
    }
}

fn resolve_fields(
    fields: &[(Identifier, Expression)],
    bindings: &BindingTable,
) -> Outcome<Arc<[(Symbol, Term)]>> {
    fields
        .iter()
        .map(|(label, value)| Ok((label.name.clone(), resolve(value, bindings)?)))
        .collect()
}

/// Bindings with a clause's pattern variables added.
fn bind_variables(bindings: &BindingTable, variables: &[(Identifier, VariableId)]) -> BindingTable {
    variables
        .iter()
        .fold(bindings.clone(), |table, (name, id)| {
            table.bind(
                &name.name,
                Binding {
                    scopes: name.scopes.clone(),
                    target: Target::Variable(*id),
                    span: name.span.clone(),
                },
            )
        })
}

fn resolve_clause(clause: &meta_lisp_kernel::Clause, bindings: &BindingTable) -> Outcome<Clause> {
    let patterns = split_patterns(&clause.patterns, bindings)?;
    let guard_pattern = clause
        .guard
        .as_ref()
        .map(|guard| single_pattern(&guard.pattern, bindings))
        .transpose()?;
    let variables: Vec<(Identifier, VariableId)> = patterns
        .iter()
        .chain(guard_pattern.iter())
        .flat_map(|pattern| pattern.variables())
        .collect();
    if let Some((index, (duplicate, _))) =
        variables.iter().enumerate().find(|(index, (name, _))| {
            variables[..*index]
                .iter()
                .any(|(earlier, _)| earlier.name == name.name)
        })
    {
        let _ = index;
        return Err(error(
            "duplicate-pattern-variable",
            format!("`{}` is bound twice in one clause", duplicate.name),
            duplicate.span.as_ref(),
        ));
    }
    let pattern_bindings = bind_variables(bindings, &variables);
    let guard = clause
        .guard
        .as_ref()
        .zip(guard_pattern)
        .map(|(guard, pattern)| {
            // The guard expression sees the clause's patterns; its own pattern binds for the body
            let expression_bindings = bind_variables(
                bindings,
                &patterns
                    .iter()
                    .flat_map(|pattern| pattern.variables())
                    .collect::<Vec<_>>(),
            );
            Ok::<_, Box<Diagnostic>>(Guard {
                expression: resolve(&guard.expression, &expression_bindings)?,
                pattern,
            })
        })
        .transpose()?;
    Ok(Clause {
        patterns: patterns.into(),
        guard,
        body: Arc::new(resolve(&clause.body, &pattern_bindings)?),
        span: clause.span.clone(),
    })
}

fn variable_id(name: &Identifier) -> VariableId {
    let mut hasher = DefaultHasher::new();
    (
        "pattern",
        &*name.name,
        &name.scopes,
        name.span
            .as_ref()
            .map(|span| (span.source().path().to_owned(), span.start(), span.end())),
    )
        .hash(&mut hasher);
    VariableId(hasher.finish())
}

fn constructor_of(name: &Identifier, bindings: &BindingTable) -> Option<Arc<ConstructorInfo>> {
    match bindings.resolve(name) {
        Resolution::Found(Binding {
            target: Target::Constructor(info),
            ..
        }) => Some(info.clone()),
        _ => None,
    }
}

/// Splits a list of patterns by constructor arity: a constructor with `n` fields takes the next
/// `n` patterns.
fn split_patterns(items: &[RawPattern], bindings: &BindingTable) -> Outcome<Vec<Pattern>> {
    let mut remaining = items;
    std::iter::from_fn(|| {
        (!remaining.is_empty()).then(|| {
            let (pattern, rest) = take_pattern(remaining, bindings)?;
            remaining = rest;
            Ok(pattern)
        })
    })
    .collect()
}

/// One pattern from the front of a list, and the rest of the list.
fn take_pattern<'items>(
    items: &'items [RawPattern],
    bindings: &BindingTable,
) -> Outcome<(Pattern, &'items [RawPattern])> {
    let (first, rest) = items
        .split_first()
        .expect("the caller checks for an empty list");
    match first {
        RawPattern::Name(name) => match constructor_of(name, bindings) {
            Some(info) if info.arity > 0 => {
                let (arguments, rest) =
                    (0..info.arity).try_fold((Vec::new(), rest), |(arguments, rest), _| {
                        if rest.is_empty() {
                            Err(error(
                                "constructor-arity",
                                format!(
                                    "the constructor `{}` takes {} patterns",
                                    info.name, info.arity
                                ),
                                name.span.as_ref(),
                            ))
                        } else {
                            let (argument, rest) = take_pattern(rest, bindings)?;
                            let mut arguments = arguments;
                            arguments.push(argument);
                            Ok((arguments, rest))
                        }
                    })?;
                Ok((
                    Pattern::Constructor {
                        info,
                        arguments: arguments.into(),
                        span: name.span.clone(),
                    },
                    rest,
                ))
            }
            _ => Ok((single_pattern(first, bindings)?, rest)),
        },
        _ => Ok((single_pattern(first, bindings)?, rest)),
    }
}

/// A pattern that must stand alone.
fn single_pattern(pattern: &RawPattern, bindings: &BindingTable) -> Outcome<Pattern> {
    match pattern {
        RawPattern::Wildcard(span) => Ok(Pattern::Wildcard(span.clone())),
        RawPattern::Literal(literal, span) => Ok(Pattern::Literal(literal.clone(), span.clone())),
        RawPattern::Name(name) => match constructor_of(name, bindings) {
            Some(info) if info.arity == 0 => Ok(Pattern::Constructor {
                info,
                arguments: Arc::from([]),
                span: name.span.clone(),
            }),
            Some(info) => Err(error(
                "constructor-arity",
                format!(
                    "the constructor `{}` takes {} patterns",
                    info.name, info.arity
                ),
                name.span.as_ref(),
            )),
            None => Ok(Pattern::Variable {
                id: variable_id(name),
                name: name.clone(),
            }),
        },
        RawPattern::Group(items, span) => {
            let mut split = split_patterns(items, bindings)?;
            if split.len() == 1 {
                Ok(split.remove(0))
            } else {
                let head = items.first().and_then(|item| match item {
                    RawPattern::Name(name) => Some(name.name.clone()),
                    _ => None,
                });
                Err(error(
                    "not-a-pattern",
                    match head {
                        Some(head) => format!(
                            "`{head}` is not a constructor, so this group is not one pattern"
                        ),
                        None => "this group is not one pattern".to_owned(),
                    },
                    span.as_ref(),
                ))
            }
        }
        RawPattern::As(name, inner) => Ok(Pattern::As {
            id: variable_id(name),
            name: name.clone(),
            pattern: Arc::new(single_pattern(inner, bindings)?),
        }),
        RawPattern::Or(alternatives, span) => {
            let alternatives: Vec<Pattern> = alternatives
                .iter()
                .map(|alternative| single_pattern(alternative, bindings))
                .collect::<Outcome<_>>()?;
            let names = |pattern: &Pattern| -> BTreeSet<Symbol> {
                pattern
                    .variables()
                    .into_iter()
                    .map(|(name, _)| name.name)
                    .collect()
            };
            let first = names(&alternatives[0]);
            if alternatives
                .iter()
                .any(|alternative| names(alternative) != first)
            {
                return Err(error(
                    "or-pattern-variables",
                    "every alternative of an or-pattern must bind the same variables",
                    span.as_ref(),
                ));
            }
            Ok(Pattern::Or {
                alternatives: alternatives.into(),
                span: span.clone(),
            })
        }
        RawPattern::Annotated(inner, annotation) => Ok(Pattern::Annotated {
            pattern: Arc::new(single_pattern(inner, bindings)?),
            annotation: annotation.clone(),
        }),
        RawPattern::Constructor(info, arguments, span) => Ok(Pattern::Constructor {
            info: info.clone(),
            arguments: arguments
                .iter()
                .map(|argument| single_pattern(argument, bindings))
                .collect::<Outcome<_>>()?,
            span: span.clone(),
        }),
    }
}
