// SPDX-FileCopyrightText: 2026 Yiyu Zhou <yiyu@yiyuzhou.io>
//
// SPDX-License-Identifier: GPL-3.0-or-later

//! Exhaustiveness and redundancy checking, with the usefulness algorithm of Maranget,
//! "Warnings for pattern matching" (Journal of Functional Programming, 2007).  A function that
//! misses a case is an error, and so is a clause that no value can reach.  Each lambda is
//! checked on its own, so the lambdas of a module are checked in parallel.

use std::{collections::HashMap, sync::Arc};

use meta_lisp_diagnostics::{Diagnostic, Span};
use meta_lisp_kernel::{
    ConstructorId, ConstructorInfo, DataDeclaration, KernelConstructor, Literal, TypeId,
};
use meta_lisp_resolver::{Group, Lambda, Pattern, ResolvedModule, Term};
use rayon::prelude::*;

/// Every data type's constructors, in declaration order.
#[derive(Clone, Debug, Default)]
pub struct Universe(HashMap<TypeId, Arc<[Arc<ConstructorInfo>]>>);

impl Universe {
    /// The kernel's own types: lists and syntax trees.
    pub fn kernel() -> Self {
        let by_type = KernelConstructor::ALL.into_iter().fold(
            HashMap::<TypeId, Vec<Arc<ConstructorInfo>>>::new(),
            |by_type, constructor| {
                let info = Arc::new(ConstructorInfo::kernel(constructor));
                let mut by_type = by_type;
                by_type.entry(info.data).or_default().push(info);
                by_type
            },
        );
        Self(
            by_type
                .into_iter()
                .map(|(id, constructors)| (id, constructors.into()))
                .collect(),
        )
    }

    pub fn with_data(&self, declarations: &[Arc<DataDeclaration>]) -> Self {
        Self(
            self.0
                .clone()
                .into_iter()
                .chain(declarations.iter().map(|declaration| {
                    (
                        declaration.id,
                        declaration
                            .constructors
                            .iter()
                            .map(|constructor| constructor.info.clone())
                            .collect(),
                    )
                }))
                .collect(),
        )
    }

    pub fn union(&self, other: &Universe) -> Self {
        Self(self.0.clone().into_iter().chain(other.0.clone()).collect())
    }

    fn constructors(&self, data: TypeId) -> Option<&Arc<[Arc<ConstructorInfo>]>> {
        self.0.get(&data)
    }
}

/// Every data declaration in a module, nested blocks included.
pub fn module_data(module: &ResolvedModule) -> Vec<Arc<DataDeclaration>> {
    module
        .groups
        .iter()
        .flat_map(group_data)
        .chain(term_data(&module.body))
        .collect()
}

fn group_data(group: &Group) -> Vec<Arc<DataDeclaration>> {
    group
        .data
        .iter()
        .cloned()
        .chain(
            group
                .functions
                .iter()
                .chain(group.values.iter())
                .flat_map(|definition| term_data(&definition.value)),
        )
        .collect()
}

fn term_data(term: &Term) -> Vec<Arc<DataDeclaration>> {
    children(term)
        .into_iter()
        .flat_map(|child| match child {
            Child::Term(term) => term_data(term),
            Child::Group(group) => group_data(group),
        })
        .collect()
}

enum Child<'term> {
    Term(&'term Term),
    Group(&'term Group),
}

/// The terms and groups directly inside a term.
fn children(term: &Term) -> Vec<Child<'_>> {
    match term {
        Term::Variable { .. }
        | Term::Constructor(..)
        | Term::Primitive(..)
        | Term::PrimitiveRecord(_)
        | Term::Module(_)
        | Term::Literal(..) => Vec::new(),
        Term::Quote { splices, .. } => splices.iter().map(Child::Term).collect(),
        Term::Apply {
            function,
            arguments,
            ..
        } => std::iter::once(Child::Term(function))
            .chain(arguments.iter().map(Child::Term))
            .collect(),
        Term::Lambda(lambda) => lambda
            .clauses
            .iter()
            .flat_map(|clause| {
                clause
                    .guard
                    .iter()
                    .map(|guard| Child::Term(&guard.expression))
                    .chain([Child::Term(&clause.body)])
            })
            .collect(),
        Term::Let { groups, body } => groups
            .iter()
            .map(Child::Group)
            .chain([Child::Term(body)])
            .collect(),
        Term::Record { fields, .. } => fields.iter().map(|(_, value)| Child::Term(value)).collect(),
        Term::Field { record, .. } => vec![Child::Term(record)],
        Term::Update { record, fields, .. } => std::iter::once(Child::Term(record))
            .chain(fields.iter().map(|(_, value)| Child::Term(value)))
            .collect(),
        Term::Annotate { term, .. } | Term::Delay(term) | Term::Force(term) => {
            vec![Child::Term(term)]
        }
    }
}

/// Every lambda in a term, nested ones included.
fn lambdas_in(term: &Term) -> Vec<Arc<Lambda>> {
    let own = match term {
        Term::Lambda(lambda) => vec![lambda.clone()],
        _ => Vec::new(),
    };
    own.into_iter()
        .chain(children(term).into_iter().flat_map(|child| match child {
            Child::Term(term) => lambdas_in(term),
            Child::Group(group) => lambdas_in_group(group),
        }))
        .collect()
}

fn lambdas_in_group(group: &Group) -> Vec<Arc<Lambda>> {
    group
        .functions
        .iter()
        .chain(group.values.iter())
        .flat_map(|definition| lambdas_in(&definition.value))
        .collect()
}

/// Checks every lambda of a module, in parallel, and returns the problems in source order.
pub fn check_module(module: &ResolvedModule, universe: &Universe) -> Vec<Diagnostic> {
    let lambdas: Vec<Arc<Lambda>> = module
        .groups
        .iter()
        .flat_map(lambdas_in_group)
        .chain(lambdas_in(&module.body))
        .collect();
    let mut diagnostics: Vec<Diagnostic> = lambdas
        .par_iter()
        .flat_map_iter(|lambda| check_lambda(lambda, universe))
        .collect();
    diagnostics.sort_by_key(|diagnostic| diagnostic.span.as_ref().map(Span::start));
    diagnostics
}

/// A pattern reduced to what matching distinguishes.
#[derive(Clone, Debug)]
enum Shape {
    Any,
    Constructor(Arc<ConstructorInfo>, Vec<Shape>),
    Literal(LiteralKey),
    Or(Vec<Shape>),
}

#[derive(Clone, Debug, PartialEq)]
enum LiteralKey {
    Integer(String),
    Float(u64),
    Text(String),
}

fn shape(pattern: &Pattern) -> Shape {
    match pattern {
        Pattern::Variable { .. } | Pattern::Wildcard(_) => Shape::Any,
        Pattern::As { pattern, .. } | Pattern::Annotated { pattern, .. } => shape(pattern),
        Pattern::Literal(literal, _) => Shape::Literal(match literal {
            Literal::Integer(value) => LiteralKey::Integer(value.to_string()),
            Literal::Float(value) => LiteralKey::Float(value.to_bits()),
            Literal::Text(value) => LiteralKey::Text(value.to_string()),
        }),
        Pattern::Constructor {
            info, arguments, ..
        } => Shape::Constructor(info.clone(), arguments.iter().map(shape).collect()),
        Pattern::Or { alternatives, .. } => Shape::Or(alternatives.iter().map(shape).collect()),
    }
}

type Row = Vec<Shape>;

/// Rows with or-patterns in the first column replaced by one row per alternative.
fn expand_first(matrix: &[Row]) -> Vec<Row> {
    matrix
        .iter()
        .flat_map(|row| match row.first() {
            Some(Shape::Or(alternatives)) => alternatives
                .iter()
                .map(|alternative| {
                    std::iter::once(alternative.clone())
                        .chain(row[1..].iter().cloned())
                        .collect()
                })
                .collect::<Vec<Row>>(),
            _ => vec![row.clone()],
        })
        .collect()
}

fn specialize(matrix: &[Row], constructor: &ConstructorInfo) -> Vec<Row> {
    expand_first(matrix)
        .into_iter()
        .filter_map(|row| match row.first() {
            Some(Shape::Constructor(info, arguments)) if info.id == constructor.id => Some(
                arguments
                    .iter()
                    .cloned()
                    .chain(row[1..].iter().cloned())
                    .collect(),
            ),
            Some(Shape::Any) => Some(
                std::iter::repeat_n(Shape::Any, constructor.arity)
                    .chain(row[1..].iter().cloned())
                    .collect(),
            ),
            _ => None,
        })
        .collect()
}

fn specialize_literal(matrix: &[Row], literal: &LiteralKey) -> Vec<Row> {
    expand_first(matrix)
        .into_iter()
        .filter_map(|row| match row.first() {
            Some(Shape::Literal(key)) if key == literal => Some(row[1..].to_vec()),
            Some(Shape::Any) => Some(row[1..].to_vec()),
            _ => None,
        })
        .collect()
}

fn default_matrix(matrix: &[Row]) -> Vec<Row> {
    expand_first(matrix)
        .into_iter()
        .filter_map(|row| match row.first() {
            Some(Shape::Any) => Some(row[1..].to_vec()),
            _ => None,
        })
        .collect()
}

/// The constructors in the first column, with every constructor of their type when the column
/// names all of them.
struct Signature {
    present: Vec<Arc<ConstructorInfo>>,
    all: Option<Arc<[Arc<ConstructorInfo>]>>,
}

impl Signature {
    fn of(matrix: &[Row], universe: &Universe) -> Self {
        let present: Vec<Arc<ConstructorInfo>> = expand_first(matrix)
            .iter()
            .filter_map(|row| match row.first() {
                Some(Shape::Constructor(info, _)) => Some(info.clone()),
                _ => None,
            })
            .fold(Vec::new(), |present, info| {
                if present
                    .iter()
                    .any(|existing: &Arc<ConstructorInfo>| existing.id == info.id)
                {
                    present
                } else {
                    present.into_iter().chain([info]).collect()
                }
            });
        let all = present
            .first()
            .and_then(|info| universe.constructors(info.data))
            .cloned();
        Self { present, all }
    }

    fn is_complete(&self) -> bool {
        self.all.as_ref().is_some_and(|all| {
            all.iter().all(|constructor| {
                self.present
                    .iter()
                    .any(|present| present.id == constructor.id)
            })
        })
    }

    fn missing(&self) -> Option<Arc<ConstructorInfo>> {
        self.all.as_ref().and_then(|all| {
            all.iter()
                .find(|constructor| {
                    !self
                        .present
                        .iter()
                        .any(|present| present.id == constructor.id)
                })
                .cloned()
        })
    }
}

/// Whether a pattern vector matches some value that no row of the matrix matches.
fn useful(matrix: &[Row], vector: &[Shape], universe: &Universe) -> bool {
    match vector.split_first() {
        None => matrix.is_empty(),
        Some((Shape::Or(alternatives), rest)) => alternatives.iter().any(|alternative| {
            let expanded: Row = std::iter::once(alternative.clone())
                .chain(rest.iter().cloned())
                .collect();
            useful(matrix, &expanded, universe)
        }),
        Some((Shape::Constructor(info, arguments), rest)) => {
            let next: Row = arguments
                .iter()
                .cloned()
                .chain(rest.iter().cloned())
                .collect();
            useful(&specialize(matrix, info), &next, universe)
        }
        Some((Shape::Literal(literal), rest)) => {
            useful(&specialize_literal(matrix, literal), rest, universe)
        }
        Some((Shape::Any, rest)) => {
            let signature = Signature::of(matrix, universe);
            if signature.is_complete() {
                signature
                    .all
                    .iter()
                    .flat_map(|all| all.iter())
                    .any(|constructor| {
                        let next: Row = std::iter::repeat_n(Shape::Any, constructor.arity)
                            .chain(rest.iter().cloned())
                            .collect();
                        useful(&specialize(matrix, constructor), &next, universe)
                    })
            } else {
                useful(&default_matrix(matrix), rest, universe)
            }
        }
    }
}

/// A value of `width` columns that no row matches, if there is one, as written patterns.
fn missing(matrix: &[Row], width: usize, universe: &Universe) -> Option<Vec<String>> {
    if width == 0 {
        return matrix.is_empty().then(Vec::new);
    }
    let signature = Signature::of(matrix, universe);
    if signature.is_complete() {
        signature
            .all
            .iter()
            .flat_map(|all| all.iter())
            .find_map(|constructor| {
                missing(
                    &specialize(matrix, constructor),
                    constructor.arity + width - 1,
                    universe,
                )
                .map(|witness| {
                    let (arguments, rest) = witness.split_at(constructor.arity);
                    std::iter::once(written(constructor, arguments))
                        .chain(rest.iter().cloned())
                        .collect()
                })
            })
    } else {
        missing(&default_matrix(matrix), width - 1, universe).map(|witness| {
            let first = match (signature.present.is_empty(), signature.missing()) {
                (false, Some(constructor)) => {
                    let wildcards = vec!["_".to_owned(); constructor.arity];
                    written(&constructor, &wildcards)
                }
                _ => "_".to_owned(),
            };
            std::iter::once(first).chain(witness).collect()
        })
    }
}

/// A constructor applied to argument patterns, as the standard surface writes it.
fn written(constructor: &ConstructorInfo, arguments: &[String]) -> String {
    let wrapped = |argument: &String| {
        if argument.contains(' ') && !argument.starts_with('(') {
            format!("({argument})")
        } else {
            argument.clone()
        }
    };
    let name = &*constructor.name;
    match (constructor.id, arguments) {
        (ConstructorId::Kernel(KernelConstructor::Nil), _) => "Nil".to_owned(),
        (ConstructorId::Kernel(KernelConstructor::Cons), [head, tail]) => {
            format!("{} :: {}", wrapped(head), wrapped(tail))
        }
        (_, []) => name.to_owned(),
        (_, [left, right]) if name.starts_with('_') && name.ends_with('_') && name.len() > 2 => {
            format!(
                "{} {} {}",
                wrapped(left),
                &name[1..name.len() - 1],
                wrapped(right)
            )
        }
        (_, arguments) => std::iter::once(name.to_owned())
            .chain(arguments.iter().map(wrapped))
            .collect::<Vec<_>>()
            .join(" "),
    }
}

/// Edit distance between two names, for suggesting a constructor a variable may misspell.
fn distance(first: &str, second: &str) -> usize {
    let second: Vec<char> = second.chars().collect();
    first
        .chars()
        .fold(
            (0..=second.len()).collect::<Vec<usize>>(),
            |previous, character| {
                second
                    .iter()
                    .enumerate()
                    .fold(vec![previous[0] + 1], |row, (index, other)| {
                        let substitution = previous[index] + usize::from(character != *other);
                        let value = substitution
                            .min(previous[index + 1] + 1)
                            .min(row[index] + 1);
                        row.into_iter().chain([value]).collect()
                    })
            },
        )
        .last()
        .copied()
        .unwrap_or_default()
}

/// A constructor that a variable pattern in an earlier clause probably means.
fn misspelled_constructor(
    lambda: &Lambda,
    before: usize,
    universe: &Universe,
) -> Option<(String, String)> {
    let constructors: Vec<Arc<ConstructorInfo>> = lambda
        .clauses
        .iter()
        .flat_map(|clause| clause.patterns.iter())
        .filter_map(|pattern| match pattern {
            Pattern::Constructor { info, .. } => universe.constructors(info.data).cloned(),
            _ => None,
        })
        .flat_map(|constructors| constructors.to_vec())
        .collect();
    lambda.clauses[..before]
        .iter()
        .flat_map(|clause| clause.patterns.iter())
        .filter_map(|pattern| match pattern {
            Pattern::Variable { name, .. } => Some(name.name.to_string()),
            _ => None,
        })
        .find_map(|variable| {
            constructors
                .iter()
                .find(|constructor| {
                    *constructor.name != *variable && distance(&variable, &constructor.name) <= 2
                })
                .map(|constructor| (variable, constructor.name.to_string()))
        })
}

fn check_lambda(lambda: &Lambda, universe: &Universe) -> Vec<Diagnostic> {
    let rows: Vec<(Row, bool)> = lambda
        .clauses
        .iter()
        .map(|clause| {
            (
                clause.patterns.iter().map(shape).collect(),
                clause.guard.is_none(),
            )
        })
        .collect();
    let unguarded_before = |index: usize| -> Vec<Row> {
        rows[..index]
            .iter()
            .filter(|(_, unguarded)| *unguarded)
            .map(|(row, _)| row.clone())
            .collect()
    };
    let unreachable = |(index, clause): (usize, &meta_lisp_resolver::Clause)| {
        let diagnostic = Diagnostic::error(
            "unreachable-clause",
            format!("clause {} can never be chosen", index + 1),
        )
        .at_optional(clause.span.clone().or_else(|| lambda.span.clone()))
        .with_note("the clauses before it already match every value it matches");
        match misspelled_constructor(lambda, index, universe) {
            Some((variable, constructor)) => diagnostic.with_hint(format!(
                "`{variable}` is not a constructor in scope, so it is a new variable that \
                 matches every value; did you mean `{constructor}`?"
            )),
            None => diagnostic,
        }
    };
    let redundant = lambda
        .clauses
        .iter()
        .enumerate()
        .filter(|(index, _)| !useful(&unguarded_before(*index), &rows[*index].0, universe))
        .map(unreachable);
    let all_unguarded = unguarded_before(rows.len());
    let exhaustive = missing(&all_unguarded, lambda.arity, universe).map(|witness| {
        Diagnostic::error(
            "non-exhaustive-match",
            "this function does not cover every case",
        )
        .at_optional(lambda.span.clone())
        .with_note(format!(
            "for example, no clause matches `{}`",
            witness.join(" ")
        ))
    });
    redundant.chain(exhaustive).collect()
}

#[cfg(test)]
mod tests {
    use super::*;

    #[test]
    fn edit_distance() {
        assert_eq!(distance("Nnoe", "None"), 2);
        assert_eq!(distance("None", "None"), 0);
        assert_eq!(distance("Some", "None"), 2);
        assert_eq!(distance("Lef", "Leaf"), 1);
        assert_eq!(distance("", "abc"), 3);
    }
}
