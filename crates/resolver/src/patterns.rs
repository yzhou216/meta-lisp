// SPDX-FileCopyrightText: 2026 Yiyu Zhou <yiyu@yiyuzhou.io>
//
// SPDX-License-Identifier: GPL-3.0-or-later

//! Patterns: a name is a constructor when one is in scope and a new variable otherwise, and a
//! list of patterns is split by constructor arity.

use std::{
    collections::BTreeSet,
    hash::{DefaultHasher, Hash, Hasher},
    sync::Arc,
};

use meta_lisp_diagnostics::Outcome;
use meta_lisp_kernel::{
    Binding, BindingTable, ConstructorInfo, Identifier, Pattern as RawPattern, Resolution, Target,
    VariableId,
};
use meta_lisp_tree::Symbol;

use crate::{Pattern, error};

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
    let resolution = match bindings.resolve(name) {
        Resolution::Unbound => bindings.resolve_by_first_part(name),
        other => other,
    };
    match resolution {
        Resolution::Found(Binding {
            target: Target::Constructor(info),
            ..
        }) => Some(info.clone()),
        _ => None,
    }
}

/// Splits a list of patterns by constructor arity: a constructor with `n` fields takes the next
/// `n` patterns.
pub(crate) fn split_patterns(
    items: &[RawPattern],
    bindings: &BindingTable,
) -> Outcome<Vec<Pattern>> {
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
                            Ok((
                                arguments.into_iter().chain([argument]).collect::<Vec<_>>(),
                                rest,
                            ))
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
pub(crate) fn single_pattern(pattern: &RawPattern, bindings: &BindingTable) -> Outcome<Pattern> {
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
            let split = split_patterns(items, bindings)?;
            match <[Pattern; 1]>::try_from(split) {
                Ok([single]) => Ok(single),
                Err(_) => {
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
            // Every alternative binds the first alternative's variables, so the body sees one
            // variable for each name whichever alternative matched
            let ids: Vec<(Symbol, VariableId)> = alternatives[0]
                .variables()
                .into_iter()
                .map(|(name, id)| (name.name, id))
                .collect();
            Ok(Pattern::Or {
                alternatives: alternatives
                    .iter()
                    .map(|alternative| renamed(alternative, &ids))
                    .collect(),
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

/// A pattern whose variables take the identities given for their names.
fn renamed(pattern: &Pattern, ids: &[(Symbol, VariableId)]) -> Pattern {
    let id_of = |name: &Identifier, current: VariableId| {
        ids.iter()
            .find(|(named, _)| *named == name.name)
            .map_or(current, |(_, id)| *id)
    };
    match pattern {
        Pattern::Variable { id, name } => Pattern::Variable {
            id: id_of(name, *id),
            name: name.clone(),
        },
        Pattern::As { id, name, pattern } => Pattern::As {
            id: id_of(name, *id),
            name: name.clone(),
            pattern: Arc::new(renamed(pattern, ids)),
        },
        Pattern::Constructor {
            info,
            arguments,
            span,
        } => Pattern::Constructor {
            info: info.clone(),
            arguments: arguments
                .iter()
                .map(|argument| renamed(argument, ids))
                .collect(),
            span: span.clone(),
        },
        Pattern::Or { alternatives, span } => Pattern::Or {
            alternatives: alternatives
                .iter()
                .map(|alternative| renamed(alternative, ids))
                .collect(),
            span: span.clone(),
        },
        Pattern::Annotated {
            pattern,
            annotation,
        } => Pattern::Annotated {
            pattern: Arc::new(renamed(pattern, ids)),
            annotation: annotation.clone(),
        },
        Pattern::Wildcard(_) | Pattern::Literal(..) => pattern.clone(),
    }
}
