// SPDX-FileCopyrightText: 2026 Yiyu Zhou <yiyu@yiyuzhou.io>
//
// SPDX-License-Identifier: GPL-3.0-or-later

//! Decision trees for matching, after Maranget, "Compiling pattern matching to good decision
//! trees".  Each value is tested once on the way to a clause, however many clauses look at it.
//!
//! The clauses are a matrix: one row for each clause, one column for each value still to look
//! at.  The tree tests the column that the first row needs first, splits the rows by what that
//! value can be, and goes on with each part.  Variables a row binds are recorded as the row
//! goes, so a leaf binds them from the values it has found.  A clause with a guard is a leaf
//! whose failure goes on with the rows after it, which keeps the clauses' order.  Every test has
//! a default branch, since a test of some constructors of a type cannot tell here whether they
//! are all of them; exhaustiveness checking already rules out reaching a missing case.

use meta_lisp_tree::Integer;

use crate::{Clause, Pattern, Slot};

/// Where a matched value is: one of the scrutinees, or a field of a constructor found at
/// another occurrence.
#[derive(Clone, Debug, PartialEq, Eq, Hash, PartialOrd, Ord)]
pub struct Occurrence {
    pub scrutinee: usize,
    pub path: Vec<usize>,
}

impl Occurrence {
    pub fn root(scrutinee: usize) -> Self {
        Self {
            scrutinee,
            path: Vec::new(),
        }
    }

    pub fn field(&self, index: usize) -> Self {
        Self {
            scrutinee: self.scrutinee,
            path: self.path.iter().copied().chain([index]).collect(),
        }
    }
}

/// What a value is tested for.
#[derive(Clone, Debug)]
pub enum Test {
    /// A constructor, by its descriptor, with the number of its fields
    Constructor {
        descriptor: usize,
        arity: usize,
    },
    Integer(Integer),
    Float(f64),
    Text(String),
}

impl Test {
    fn arity(&self) -> usize {
        match self {
            Test::Constructor { arity, .. } => *arity,
            _ => 0,
        }
    }

    /// Whether a value that passes this test passes the other: the same constructor or an
    /// equal literal, with the equality the runtime tests with.
    fn same(&self, other: &Test) -> bool {
        match (self, other) {
            (Test::Constructor { descriptor: a, .. }, Test::Constructor { descriptor: b, .. }) => {
                a == b
            }
            (Test::Integer(a), Test::Integer(b)) => a == b,
            (Test::Float(a), Test::Float(b)) => a == b,
            (Test::Text(a), Test::Text(b)) => a == b,
            _ => false,
        }
    }
}

#[derive(Clone, Debug)]
pub enum Decision {
    /// No clause matches
    Fail,
    /// A clause's patterns matched: its variables are bound from these occurrences, and then
    /// its guard, when it has one, decides between the clause and `otherwise`
    Leaf {
        clause: usize,
        bindings: Vec<(Slot, Occurrence)>,
        otherwise: Option<Box<Decision>>,
    },
    /// The value at an occurrence tested against each case in turn
    Switch {
        occurrence: Occurrence,
        cases: Vec<(Test, Decision)>,
        default: Box<Decision>,
    },
}

/// A pattern as the tree sees it: a test with its sub-patterns, or anything.
#[derive(Clone, Debug)]
enum Shape {
    Any,
    Test(Test, Vec<Pattern>),
    Or(Vec<Pattern>),
}

/// One clause still in the running: the patterns left to test, the variables found so far,
/// and the clause.
#[derive(Clone, Debug)]
struct Row {
    patterns: Vec<Pattern>,
    bindings: Vec<(Slot, Occurrence)>,
    clause: usize,
}

/// A pattern's shape, with the variables it binds at its own occurrence recorded.
fn shape(
    pattern: &Pattern,
    occurrence: &Occurrence,
    bindings: Vec<(Slot, Occurrence)>,
) -> (Shape, Vec<(Slot, Occurrence)>) {
    match pattern {
        Pattern::Wildcard => (Shape::Any, bindings),
        Pattern::Bind(slot) => (
            Shape::Any,
            bindings
                .into_iter()
                .chain([(*slot, occurrence.clone())])
                .collect(),
        ),
        Pattern::As(slot, inner) => shape(
            inner,
            occurrence,
            bindings
                .into_iter()
                .chain([(*slot, occurrence.clone())])
                .collect(),
        ),
        Pattern::Integer(value) => (
            Shape::Test(Test::Integer(value.clone()), Vec::new()),
            bindings,
        ),
        Pattern::Float(value) => (Shape::Test(Test::Float(*value), Vec::new()), bindings),
        Pattern::Text(value) => (Shape::Test(Test::Text(value.clone()), Vec::new()), bindings),
        Pattern::Constructor {
            descriptor,
            arguments,
        } => (
            Shape::Test(
                Test::Constructor {
                    descriptor: *descriptor,
                    arity: arguments.len(),
                },
                arguments.clone(),
            ),
            bindings,
        ),
        Pattern::Or(alternatives) => (Shape::Or(alternatives.clone()), bindings),
    }
}

/// The decision tree of a function's clauses over its scrutinees.
pub fn decision(clauses: &[Clause], scrutinees: usize) -> Decision {
    let occurrences = (0..scrutinees).map(Occurrence::root).collect::<Vec<_>>();
    let rows = clauses
        .iter()
        .enumerate()
        .map(|(clause, lowered)| Row {
            patterns: lowered.patterns.clone(),
            bindings: Vec::new(),
            clause,
        })
        .collect::<Vec<_>>();
    let guarded = clauses
        .iter()
        .map(|clause| clause.guard.is_some())
        .collect::<Vec<_>>();
    compile(&occurrences, rows, &guarded)
}

/// The rows with an or-pattern in a column split into one row for each alternative, in order.
/// A variable bound around the or-pattern, as in `(as whole (or a b))`, is recorded in each row.
fn expanded(rows: Vec<Row>, column: usize, occurrence: &Occurrence) -> Vec<Row> {
    rows.into_iter()
        .flat_map(
            |row| match shape(&row.patterns[column], occurrence, row.bindings.clone()) {
                (Shape::Or(alternatives), bindings) => {
                    let row = Row { bindings, ..row };
                    let split = alternatives
                        .into_iter()
                        .map(|alternative| Row {
                            patterns: row
                                .patterns
                                .iter()
                                .enumerate()
                                .map(|(index, pattern)| {
                                    if index == column {
                                        alternative.clone()
                                    } else {
                                        pattern.clone()
                                    }
                                })
                                .collect(),
                            ..row.clone()
                        })
                        .collect::<Vec<_>>();
                    expanded(split, column, occurrence)
                }
                _ => vec![row],
            },
        )
        .collect()
}

fn compile(occurrences: &[Occurrence], rows: Vec<Row>, guarded: &[bool]) -> Decision {
    let Some(first) = rows.first() else {
        return Decision::Fail;
    };
    // The first column the first row tests, after its variables are recorded
    let shapes = first
        .patterns
        .iter()
        .zip(occurrences)
        .map(|(pattern, occurrence)| shape(pattern, occurrence, Vec::new()).0)
        .collect::<Vec<_>>();
    let Some(column) = shapes.iter().position(|shape| !matches!(shape, Shape::Any)) else {
        let bindings = first
            .patterns
            .iter()
            .zip(occurrences)
            .fold(first.bindings.clone(), |bindings, (pattern, occurrence)| {
                shape(pattern, occurrence, bindings).1
            });
        let otherwise = guarded[first.clause]
            .then(|| Box::new(compile(occurrences, rows[1..].to_vec(), guarded)));
        return Decision::Leaf {
            clause: first.clause,
            bindings,
            otherwise,
        };
    };
    let occurrence = &occurrences[column];
    let rows = expanded(rows, column, occurrence);
    // Each row's pattern in the column, with what it binds there recorded
    let split = rows
        .into_iter()
        .map(|row| {
            let (pattern_shape, bindings) =
                shape(&row.patterns[column], occurrence, row.bindings.clone());
            (pattern_shape, Row { bindings, ..row })
        })
        .collect::<Vec<_>>();
    let tests =
        split.iter().fold(
            Vec::<Test>::new(),
            |tests, (pattern_shape, _)| match pattern_shape {
                Shape::Test(test, _) if !tests.iter().any(|seen| seen.same(test)) => {
                    tests.into_iter().chain([test.clone()]).collect()
                }
                _ => tests,
            },
        );
    let without = |row: &Row| -> Vec<Pattern> {
        row.patterns
            .iter()
            .enumerate()
            .filter(|(index, _)| *index != column)
            .map(|(_, pattern)| pattern.clone())
            .collect()
    };
    let remaining = occurrences
        .iter()
        .enumerate()
        .filter(|(index, _)| *index != column)
        .map(|(_, occurrence)| occurrence.clone())
        .collect::<Vec<_>>();
    let cases = tests
        .iter()
        .map(|test| {
            let fields = (0..test.arity()).map(|index| occurrence.field(index));
            let case_occurrences = remaining.iter().cloned().chain(fields).collect::<Vec<_>>();
            let case_rows = split
                .iter()
                .filter_map(|(pattern_shape, row)| match pattern_shape {
                    Shape::Test(other, arguments) if other.same(test) => Some(Row {
                        patterns: without(row)
                            .into_iter()
                            .chain(arguments.iter().cloned())
                            .collect(),
                        ..row.clone()
                    }),
                    Shape::Any => Some(Row {
                        patterns: without(row)
                            .into_iter()
                            .chain(std::iter::repeat_n(Pattern::Wildcard, test.arity()))
                            .collect(),
                        ..row.clone()
                    }),
                    _ => None,
                })
                .collect::<Vec<_>>();
            (test.clone(), compile(&case_occurrences, case_rows, guarded))
        })
        .collect();
    let default_rows = split
        .iter()
        .filter(|(pattern_shape, _)| matches!(pattern_shape, Shape::Any))
        .map(|(_, row)| Row {
            patterns: without(row),
            ..row.clone()
        })
        .collect::<Vec<_>>();
    Decision::Switch {
        occurrence: occurrence.clone(),
        cases,
        default: Box::new(compile(&remaining, default_rows, guarded)),
    }
}

#[cfg(test)]
mod tests {
    use super::*;
    use crate::Code;

    fn occurrence(occurrence: &Occurrence) -> String {
        std::iter::once(format!("#{}", occurrence.scrutinee))
            .chain(occurrence.path.iter().map(|index| index.to_string()))
            .collect::<Vec<_>>()
            .join(".")
    }

    /// A tree as indented text.
    fn rendered(tree: &Decision, indent: usize) -> String {
        let margin = "  ".repeat(indent);
        match tree {
            Decision::Fail => format!("{margin}fail\n"),
            Decision::Leaf {
                clause,
                bindings,
                otherwise,
            } => {
                let bound = bindings
                    .iter()
                    .map(|(slot, found)| format!(" slot {slot} = {}", occurrence(found)))
                    .collect::<String>();
                let guarded = otherwise.as_ref().map_or_else(String::new, |otherwise| {
                    format!(
                        "{margin}  if the guard fails\n{}",
                        rendered(otherwise, indent + 2)
                    )
                });
                format!("{margin}clause {clause}{bound}\n{guarded}")
            }
            Decision::Switch {
                occurrence: found,
                cases,
                default,
            } => {
                let cases = cases
                    .iter()
                    .map(|(test, case)| {
                        let test = match test {
                            Test::Constructor { descriptor, arity } => {
                                format!("constructor {descriptor} of {arity}")
                            }
                            Test::Integer(value) => format!("integer {value}"),
                            Test::Float(value) => format!("float {value}"),
                            Test::Text(value) => format!("text {value:?}"),
                        };
                        format!("{margin}  {test}\n{}", rendered(case, indent + 2))
                    })
                    .collect::<String>();
                format!(
                    "{margin}switch {}\n{cases}{margin}  otherwise\n{}",
                    occurrence(found),
                    rendered(default, indent + 2)
                )
            }
        }
    }

    fn clause(patterns: Vec<Pattern>, guarded: bool) -> Clause {
        Clause {
            patterns,
            guard: guarded.then_some((Code::Nullary(3), Pattern::Wildcard)),
            body: Code::Nullary(2),
        }
    }

    fn constructor(descriptor: usize, arguments: Vec<Pattern>) -> Pattern {
        Pattern::Constructor {
            descriptor,
            arguments,
        }
    }

    // Descriptors in the trees below: 2 is None, 3 is Some, 0 is Nil and 1 is Cons
    #[test]
    fn nested_constructors_are_tested_once() {
        let clauses = [
            clause(
                vec![constructor(3, vec![constructor(3, vec![Pattern::Bind(0)])])],
                false,
            ),
            clause(vec![constructor(3, vec![constructor(2, vec![])])], false),
            clause(vec![constructor(2, vec![])], false),
        ];
        insta::assert_snapshot!(rendered(&decision(&clauses, 1), 0));
    }

    #[test]
    fn literals_switch_with_a_default() {
        let clauses = [
            clause(
                vec![Pattern::Integer(1.into()), Pattern::Text("one".to_owned())],
                false,
            ),
            clause(vec![Pattern::Integer(2.into()), Pattern::Wildcard], false),
            clause(
                vec![Pattern::Bind(0), Pattern::Text("one".to_owned())],
                false,
            ),
            clause(vec![Pattern::Wildcard, Pattern::Wildcard], false),
        ];
        insta::assert_snapshot!(rendered(&decision(&clauses, 2), 0));
    }

    #[test]
    fn a_failed_guard_goes_on_with_the_later_clauses() {
        let clauses = [
            clause(vec![Pattern::Bind(0)], true),
            clause(vec![Pattern::Integer(0.into())], false),
            clause(vec![Pattern::Wildcard], false),
        ];
        insta::assert_snapshot!(rendered(&decision(&clauses, 1), 0));
    }

    #[test]
    fn or_patterns_and_as_patterns_bind_the_same_slots() {
        let clauses = [
            clause(
                vec![Pattern::As(
                    0,
                    Box::new(Pattern::Or(vec![
                        constructor(1, vec![Pattern::Bind(1), constructor(0, vec![])]),
                        constructor(1, vec![Pattern::Wildcard, Pattern::Bind(1)]),
                    ])),
                )],
                false,
            ),
            clause(vec![constructor(0, vec![])], false),
        ];
        insta::assert_snapshot!(rendered(&decision(&clauses, 1), 0));
    }
}
