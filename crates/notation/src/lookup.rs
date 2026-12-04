// SPDX-FileCopyrightText: 2026 Yiyu Zhou <yiyu@yiyuzhou.io>
//
// SPDX-License-Identifier: GPL-3.0-or-later

//! The rules and operators of a notation scope by the spellings that start or continue them.
//! The parser classifies every token it reads by its spelling.  Going through every rule and
//! every operator in scope for each token made a token cost as much as the whole notation;
//! looking its spelling up costs the same whatever the notation holds.

use std::{collections::HashMap, sync::Arc};

use meta_lisp_tree::{Fixity, NotationScope, Symbol, SyntaxRule, rule_continuation_index};

use crate::parser::starting_literals;

/// Rules and operators by spelling.  Each list keeps the order of the scope, which decides
/// which of several rules is tried first.
pub(crate) struct Lookup {
    /// Rules that start with a literal, under each literal they can start with
    starting: HashMap<Symbol, Vec<Arc<SyntaxRule>>>,
    /// Rules that start with a hole, under the literal after it
    continuing: HashMap<Symbol, Vec<Arc<SyntaxRule>>>,
    /// Rules that start with no literal at all
    hole_led: Vec<Arc<SyntaxRule>>,
    /// Operators that start with a part, under that part
    prefix: HashMap<Symbol, Vec<Fixity>>,
    /// Operators that start with a hole, under the part after it
    continuation: HashMap<Symbol, Vec<Fixity>>,
}

/// Values under their keys, in the order they come.
fn grouped<Value>(pairs: impl Iterator<Item = (Symbol, Value)>) -> HashMap<Symbol, Vec<Value>> {
    pairs.fold(HashMap::new(), |mut groups, (key, value)| {
        groups.entry(key).or_default().push(value);
        groups
    })
}

impl Lookup {
    pub(crate) fn of(scope: &NotationScope) -> Self {
        let starting = grouped(scope.rules.iter().flat_map(|rule| {
            starting_literals(rule)
                .into_iter()
                .flatten()
                .map(move |literal| (literal, rule.clone()))
        }));
        let continuing = grouped(scope.rules.iter().filter_map(|rule| {
            rule_continuation_index(rule).map(|index| (Symbol::from(index), rule.clone()))
        }));
        let hole_led = scope
            .rules
            .iter()
            .filter(|rule| starting_literals(rule).is_none())
            .cloned()
            .collect();
        let prefix = grouped(
            scope
                .fixities
                .values()
                .filter(|fixity| !fixity.starts_with_hole())
                .map(|fixity| (fixity.index().clone(), fixity.clone())),
        );
        let continuation = grouped(
            scope
                .fixities
                .values()
                .filter(|fixity| fixity.starts_with_hole())
                .map(|fixity| (fixity.index().clone(), fixity.clone())),
        );
        Self {
            starting,
            continuing,
            hole_led,
            prefix,
            continuation,
        }
    }

    /// Rules that can start with a literal of this spelling.
    pub(crate) fn starting_with(&self, spelling: &str) -> &[Arc<SyntaxRule>] {
        self.starting.get(spelling).map_or(&[], Vec::as_slice)
    }

    /// Rules that start with a hole followed by a literal of this spelling.
    pub(crate) fn continued_by(&self, spelling: &str) -> &[Arc<SyntaxRule>] {
        self.continuing.get(spelling).map_or(&[], Vec::as_slice)
    }

    /// Rules that start with no literal.
    pub(crate) fn hole_led(&self) -> &[Arc<SyntaxRule>] {
        &self.hole_led
    }

    /// Operators whose first part has this spelling.
    pub(crate) fn prefix_operators(&self, spelling: &str) -> &[Fixity] {
        self.prefix.get(spelling).map_or(&[], Vec::as_slice)
    }

    /// Operators that start with a hole followed by a part of this spelling.
    pub(crate) fn continuation_operators(&self, spelling: &str) -> &[Fixity] {
        self.continuation.get(spelling).map_or(&[], Vec::as_slice)
    }
}
