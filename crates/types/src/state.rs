// SPDX-FileCopyrightText: 2026 Yiyu Zhou <yiyu@yiyuzhou.io>
//
// SPDX-License-Identifier: GPL-3.0-or-later

//! The state of inference: the substitution, the level of each variable, which variables must
//! admit equality, and the next fresh variable.  It is a persistent value that inference
//! threads through, so a step that fails leaves nothing behind.
//!
//! Generalization uses levels, after Rémy: a variable belongs to the innermost `let` that
//! created it, binding lowers the levels of the variables a type contains, and a `let`
//! generalizes the variables whose level is deeper than its own.

use std::sync::Arc;

use imbl::{HashMap, HashSet, OrdMap};
use meta_lisp_diagnostics::{Diagnostic, Span};
use meta_lisp_kernel::TypeId;
use meta_lisp_tree::Symbol;

use crate::types::{Constant, Rigid, Row, Scheme, Type, TypeVariable, written_pair};

#[derive(Clone, Debug)]
enum Bound {
    Type(Type),
    Row(Row),
}

#[derive(Clone, Debug, Default)]
pub(crate) struct State {
    substitution: HashMap<TypeVariable, Bound>,
    levels: HashMap<TypeVariable, u32>,
    equality: HashSet<TypeVariable>,
    /// Rigid variables that a definition compares, which its scheme then requires
    rigid_equality: HashSet<u32>,
    next: u32,
}

pub(crate) type Inferred<T> = Result<(T, State), Box<Diagnostic>>;

/// Whether each data type's values can be compared.
pub(crate) type Admission = HashMap<TypeId, bool>;

pub(crate) fn mismatch(expected: &Type, found: &Type, span: Option<&Span>) -> Box<Diagnostic> {
    let (expected, found) = written_pair(expected, found);
    Box::new(
        Diagnostic::error(
            "type-mismatch",
            format!("this has type {found}, but {expected} was expected"),
        )
        .at_optional(span.cloned()),
    )
}

/// Why a lazy type cannot meet a type variable or a type that is not lazy, for an error where
/// one does.
const LAZY_NOTES: [&str; 2] = [
    "lazy parameters are part of a function's type, so a function with lazy parameters and one that takes its arguments evaluated cannot stand for each other",
    "a call delays an argument only where it knows the function's type, so a function that its own recursive group calls before its type is known needs a signature to take lazy parameters",
];

fn with_lazy_notes(diagnostic: Diagnostic) -> Box<Diagnostic> {
    Box::new(
        LAZY_NOTES
            .iter()
            .fold(diagnostic, |diagnostic, note| diagnostic.with_note(*note))
            .with_hint(
                "pass a lambda that calls the function, since a lambda takes its parameters as the type expected of it gives them",
            ),
    )
}

impl State {
    pub(crate) fn fresh(self, level: u32) -> (Type, State) {
        let (variable, state) = self.fresh_variable(level);
        (Type::Variable(variable), state)
    }

    pub(crate) fn fresh_variable(self, level: u32) -> (TypeVariable, State) {
        let variable = TypeVariable(self.next);
        (
            variable,
            State {
                levels: self.levels.update(variable, level),
                next: self.next + 1,
                ..self
            },
        )
    }

    pub(crate) fn fresh_rigid(self, name: Symbol) -> (Rigid, State) {
        (
            Rigid {
                id: self.next,
                name,
            },
            State {
                next: self.next + 1,
                ..self
            },
        )
    }

    pub(crate) fn rigid_admits_equality(&self, rigid: &Rigid) -> bool {
        self.rigid_equality.contains(&rigid.id)
    }

    fn level(&self, variable: TypeVariable) -> u32 {
        self.levels.get(&variable).copied().unwrap_or(0)
    }

    /// Follows the substitution at the top of a type.
    pub(crate) fn shallow(&self, type_: &Type) -> Type {
        match type_ {
            Type::Variable(variable) => match self.substitution.get(variable) {
                Some(Bound::Type(bound)) => self.shallow(bound),
                _ => type_.clone(),
            },
            _ => type_.clone(),
        }
    }

    /// A row with every bound row variable followed, its fields merged.
    fn row(&self, row: &Row) -> Row {
        match row.rest.and_then(|rest| self.substitution.get(&rest)) {
            Some(Bound::Row(tail)) => {
                let tail = self.row(tail);
                Row {
                    fields: tail.fields.union(row.fields.clone()),
                    rest: tail.rest,
                }
            }
            _ => row.clone(),
        }
    }

    /// The type with the substitution applied everywhere.
    pub(crate) fn resolve(&self, type_: &Type) -> Type {
        match self.shallow(type_) {
            Type::Constant(constant, arguments) => Type::Constant(
                constant,
                arguments
                    .iter()
                    .map(|argument| self.resolve(argument))
                    .collect(),
            ),
            Type::Arrow(parameter, result) => {
                Type::arrow(self.resolve(&parameter), self.resolve(&result))
            }
            Type::Lazy(inner) => Type::Lazy(Arc::new(self.resolve(&inner))),
            Type::Record(row) => {
                let row = self.row(&row);
                Type::Record(Arc::new(Row {
                    fields: row
                        .fields
                        .iter()
                        .map(|(label, field)| (label.clone(), self.resolve(field)))
                        .collect(),
                    rest: row.rest,
                }))
            }
            other => other,
        }
    }

    fn free_variables(&self, type_: &Type) -> Vec<TypeVariable> {
        fn walk(type_: &Type, found: Vec<TypeVariable>) -> Vec<TypeVariable> {
            match type_ {
                Type::Variable(variable) if !found.contains(variable) => {
                    found.into_iter().chain([*variable]).collect()
                }
                Type::Variable(_) | Type::Rigid(_) => found,
                Type::Constant(_, arguments) => arguments
                    .iter()
                    .fold(found, |found, argument| walk(argument, found)),
                Type::Arrow(parameter, result) => walk(result, walk(parameter, found)),
                Type::Lazy(inner) => walk(inner, found),
                Type::Record(row) => {
                    let found = row
                        .fields
                        .values()
                        .fold(found, |found, field| walk(field, found));
                    match row.rest {
                        Some(rest) if !found.contains(&rest) => {
                            found.into_iter().chain([rest]).collect()
                        }
                        _ => found,
                    }
                }
            }
        }
        walk(&self.resolve(type_), Vec::new())
    }

    /// Lowers the level of every variable in a type to at most `level`.
    fn lower_levels(self, type_: &Type, level: u32) -> State {
        let variables = self.free_variables(type_);
        variables.into_iter().fold(self, |state, variable| {
            let current = state.level(variable);
            State {
                levels: state.levels.update(variable, current.min(level)),
                ..state
            }
        })
    }

    /// Marks every variable in a type as needing equality, and rejects types whose values
    /// cannot be compared.
    fn require_equality(
        self,
        type_: &Type,
        admission: &Admission,
        span: Option<&Span>,
    ) -> Result<State, Box<Diagnostic>> {
        match self.resolve(type_) {
            Type::Variable(variable) => Ok(State {
                equality: self.equality.update(variable),
                ..self
            }),
            Type::Rigid(rigid) => Ok(State {
                rigid_equality: self.rigid_equality.update(rigid.id),
                ..self
            }),
            Type::Arrow(..) => Err(Box::new(
                Diagnostic::error(
                    "compare-functions",
                    format!(
                        "values of type {} cannot be compared or shown",
                        self.resolve(type_)
                    ),
                )
                .at_optional(span.cloned())
                .with_note("functions have no structural equality"),
            )),
            Type::Lazy(_) => Err(Box::new(
                Diagnostic::error("compare-lazy", "lazy values cannot be compared or shown")
                    .at_optional(span.cloned()),
            )),
            Type::Constant(Constant::Data(id, name), arguments) => {
                if admission.get(&id).copied().unwrap_or(true) {
                    arguments.iter().try_fold(self, |state, argument| {
                        state.require_equality(argument, admission, span)
                    })
                } else {
                    Err(Box::new(
                        Diagnostic::error(
                            "compare-functions",
                            format!("values of type {name} cannot be compared or shown, because they can hold functions"),
                        )
                        .at_optional(span.cloned()),
                    ))
                }
            }
            Type::Constant(_, arguments) => arguments.iter().try_fold(self, |state, argument| {
                state.require_equality(argument, admission, span)
            }),
            Type::Record(row) => {
                let state = row.fields.values().try_fold(self, |state, field| {
                    state.require_equality(field, admission, span)
                })?;
                Ok(match row.rest {
                    Some(rest) => State {
                        equality: state.equality.update(rest),
                        ..state
                    },
                    None => state,
                })
            }
        }
    }

    fn occurs(&self, variable: TypeVariable, type_: &Type) -> bool {
        self.free_variables(type_).contains(&variable)
    }

    fn bind(
        self,
        variable: TypeVariable,
        type_: &Type,
        admission: &Admission,
        span: Option<&Span>,
    ) -> Result<State, Box<Diagnostic>> {
        // A type variable never stands for a lazy type, so code that is polymorphic in a type
        // never receives a thunk where it expects a value
        if let Type::Lazy(_) = type_ {
            return Err(with_lazy_notes(
                Diagnostic::error(
                    "lazy-type-variable",
                    format!(
                        "a type variable cannot stand for the lazy type {}",
                        self.resolve(type_)
                    ),
                )
                .at_optional(span.cloned()),
            ));
        }
        if self.occurs(variable, type_) {
            return Err(Box::new(
                Diagnostic::error(
                    "infinite-type",
                    format!(
                        "this would need a type that contains itself: {}",
                        self.resolve(type_)
                    ),
                )
                .at_optional(span.cloned()),
            ));
        }
        let level = self.level(variable);
        let needs_equality = self.equality.contains(&variable);
        let state = State {
            substitution: self
                .substitution
                .update(variable, Bound::Type(type_.clone())),
            ..self
        }
        .lower_levels(type_, level);
        if needs_equality {
            state.require_equality(type_, admission, span)
        } else {
            Ok(state)
        }
    }

    fn bind_row(
        self,
        variable: TypeVariable,
        row: Row,
        admission: &Admission,
        span: Option<&Span>,
    ) -> Result<State, Box<Diagnostic>> {
        let as_type = Type::Record(Arc::new(row.clone()));
        if self.occurs(variable, &as_type) {
            return Err(Box::new(
                Diagnostic::error("infinite-type", "this record type would contain itself")
                    .at_optional(span.cloned()),
            ));
        }
        let level = self.level(variable);
        let needs_equality = self.equality.contains(&variable);
        let state = State {
            substitution: self.substitution.update(variable, Bound::Row(row)),
            ..self
        }
        .lower_levels(&as_type, level);
        if needs_equality {
            state.require_equality(&as_type, admission, span)
        } else {
            Ok(state)
        }
    }

    /// Makes two types equal, or explains why they cannot be.
    pub(crate) fn unify(
        self,
        expected: &Type,
        found: &Type,
        admission: &Admission,
        span: Option<&Span>,
    ) -> Result<State, Box<Diagnostic>> {
        let left = self.shallow(expected);
        let right = self.shallow(found);
        let fail = |state: &State| mismatch(&state.resolve(expected), &state.resolve(found), span);
        match (&left, &right) {
            (Type::Variable(first), Type::Variable(second)) if first == second => Ok(self),
            (Type::Variable(variable), other) | (other, Type::Variable(variable)) => {
                let variable = *variable;
                let other = other.clone();
                self.bind(variable, &other, admission, span)
            }
            (Type::Rigid(first), Type::Rigid(second)) if first == second => Ok(self),
            (Type::Constant(first, first_arguments), Type::Constant(second, second_arguments))
                if first == second && first_arguments.len() == second_arguments.len() =>
            {
                first_arguments
                    .iter()
                    .zip(second_arguments.iter())
                    .try_fold(self, |state, (first, second)| {
                        state.unify(first, second, admission, span)
                    })
            }
            (
                Type::Arrow(first_parameter, first_result),
                Type::Arrow(second_parameter, second_result),
            ) => self
                .unify(first_parameter, second_parameter, admission, span)?
                .unify(first_result, second_result, admission, span),
            (Type::Lazy(first), Type::Lazy(second)) => self.unify(first, second, admission, span),
            (Type::Record(first), Type::Record(second)) => {
                let (first, second) = (self.row(first), self.row(second));
                self.unify_rows(&first, &second, admission, span)
            }
            (Type::Lazy(_), _) | (_, Type::Lazy(_)) => Err(with_lazy_notes(*fail(&self))),
            _ => Err(fail(&self)),
        }
    }

    fn unify_rows(
        self,
        first: &Row,
        second: &Row,
        admission: &Admission,
        span: Option<&Span>,
    ) -> Result<State, Box<Diagnostic>> {
        let common: Vec<(Type, Type)> = first
            .fields
            .iter()
            .filter_map(|(label, field)| {
                second
                    .fields
                    .get(label)
                    .map(|other| (field.clone(), other.clone()))
            })
            .collect();
        let state = common.iter().try_fold(self, |state, (field, other)| {
            state.unify(field, other, admission, span)
        })?;
        let only = |row: &Row, other: &Row| -> OrdMap<Symbol, Type> {
            row.fields
                .iter()
                .filter(|(label, _)| !other.fields.contains_key(*label))
                .map(|(label, field)| (label.clone(), field.clone()))
                .collect()
        };
        let only_first = only(first, second);
        let only_second = only(second, first);
        let missing = |fields: &OrdMap<Symbol, Type>| {
            Box::new(
                Diagnostic::error(
                    "record-fields",
                    format!(
                        "the records differ in their fields: {}",
                        fields
                            .keys()
                            .map(ToString::to_string)
                            .collect::<Vec<_>>()
                            .join(", ")
                    ),
                )
                .at_optional(span.cloned()),
            )
        };
        match (first.rest, second.rest) {
            (None, None) => match (only_first.is_empty(), only_second.is_empty()) {
                (true, true) => Ok(state),
                (false, _) => Err(missing(&only_first)),
                (_, false) => Err(missing(&only_second)),
            },
            (Some(rest), None) => {
                if only_first.is_empty() {
                    state.bind_row(
                        rest,
                        Row {
                            fields: only_second,
                            rest: None,
                        },
                        admission,
                        span,
                    )
                } else {
                    Err(missing(&only_first))
                }
            }
            (None, Some(rest)) => {
                if only_second.is_empty() {
                    state.bind_row(
                        rest,
                        Row {
                            fields: only_first,
                            rest: None,
                        },
                        admission,
                        span,
                    )
                } else {
                    Err(missing(&only_second))
                }
            }
            (Some(first_rest), Some(second_rest)) if first_rest == second_rest => {
                if only_first.is_empty() && only_second.is_empty() {
                    Ok(state)
                } else {
                    Err(missing(&only_first.union(only_second)))
                }
            }
            (Some(first_rest), Some(second_rest)) => {
                let level = state.level(first_rest).min(state.level(second_rest));
                let (shared, state) = state.fresh_variable(level);
                state
                    .bind_row(
                        first_rest,
                        Row {
                            fields: only_second,
                            rest: Some(shared),
                        },
                        admission,
                        span,
                    )?
                    .bind_row(
                        second_rest,
                        Row {
                            fields: only_first,
                            rest: Some(shared),
                        },
                        admission,
                        span,
                    )
            }
        }
    }

    /// Generalizes the variables of a type deeper than `level`.
    pub(crate) fn generalize(&self, type_: &Type, level: u32) -> Scheme {
        let body = self.resolve(type_);
        let quantified = self
            .free_variables(&body)
            .into_iter()
            .filter(|variable| self.level(*variable) > level)
            .map(|variable| (variable, self.equality.contains(&variable)))
            .collect();
        Scheme { quantified, body }
    }

    /// A scheme's body with fresh variables for its quantified ones.
    pub(crate) fn instantiate(self, scheme: &Scheme, level: u32) -> (Type, State) {
        let (type_, _, state) = self.instantiation(scheme, level);
        (type_, state)
    }

    /// A scheme's body with fresh variables for its quantified ones, and those variables in
    /// the order the scheme quantifies them, which an elaborated use records.
    pub(crate) fn instantiation(self, scheme: &Scheme, level: u32) -> (Type, Vec<Type>, State) {
        let (fresh, state) =
            scheme
                .quantified
                .iter()
                .fold((Vec::new(), self), |(fresh, state), (_, admits)| {
                    let (variable, state) = state.fresh_variable(level);
                    let state = if *admits {
                        State {
                            equality: state.equality.update(variable),
                            ..state
                        }
                    } else {
                        state
                    };
                    (
                        fresh.into_iter().chain([variable]).collect::<Vec<_>>(),
                        state,
                    )
                });
        let mapping: std::collections::HashMap<TypeVariable, TypeVariable> = scheme
            .quantified
            .iter()
            .map(|(variable, _)| *variable)
            .zip(fresh.iter().copied())
            .collect();
        (
            replace(&scheme.body, &|variable| {
                mapping.get(&variable).map(|fresh| Type::Variable(*fresh))
            }),
            fresh.into_iter().map(Type::Variable).collect(),
            state,
        )
    }

    /// A scheme's body with rigid variables for its quantified ones, to check a definition
    /// against its signature.
    pub(crate) fn skolemize(
        self,
        scheme: &Scheme,
        names: &[Symbol],
    ) -> (Type, Vec<(TypeVariable, Rigid)>, State) {
        let (pairs, state) = scheme.quantified.iter().enumerate().fold(
            (Vec::new(), self),
            |(pairs, state), (index, (variable, _))| {
                let name = names
                    .get(index)
                    .cloned()
                    .unwrap_or_else(|| Symbol::from(format!("t{index}")));
                let (rigid, state) = state.fresh_rigid(name);
                (
                    pairs
                        .into_iter()
                        .chain([(*variable, rigid)])
                        .collect::<Vec<_>>(),
                    state,
                )
            },
        );
        let body = replace(&scheme.body, &|variable| {
            pairs
                .iter()
                .find(|(quantified, _)| *quantified == variable)
                .map(|(_, rigid)| Type::Rigid(rigid.clone()))
        });
        (body, pairs, state)
    }
}

/// A type with some variables replaced.
pub(crate) fn replace(type_: &Type, with: &dyn Fn(TypeVariable) -> Option<Type>) -> Type {
    match type_ {
        Type::Variable(variable) => with(*variable).unwrap_or_else(|| type_.clone()),
        Type::Rigid(_) => type_.clone(),
        Type::Constant(constant, arguments) => Type::Constant(
            constant.clone(),
            arguments
                .iter()
                .map(|argument| replace(argument, with))
                .collect(),
        ),
        Type::Arrow(parameter, result) => {
            Type::arrow(replace(parameter, with), replace(result, with))
        }
        Type::Lazy(inner) => Type::Lazy(Arc::new(replace(inner, with))),
        Type::Record(row) => Type::Record(Arc::new(Row {
            fields: row
                .fields
                .iter()
                .map(|(label, field)| (label.clone(), replace(field, with)))
                .collect(),
            rest: row.rest.map(|rest| match with(rest) {
                Some(Type::Variable(fresh)) => fresh,
                _ => rest,
            }),
        })),
    }
}
