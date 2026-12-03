// SPDX-FileCopyrightText: 2026 Yiyu Zhou <yiyu@yiyuzhou.io>
//
// SPDX-License-Identifier: GPL-3.0-or-later

//! Hygiene scopes in the sets-of-scopes model of Flatt, "Binding as Sets of Scopes" (POPL
//! 2016).  A scope is named by a hash of where it came from, such as a module path, a line of a
//! block or the line a rule is used on, so the same program always gets the same scopes and no
//! counter has to be threaded through the expander.  The names avoid byte offsets, so text
//! that only moves keeps its scopes, and with them the interfaces of the modules that hold
//! them.

use std::{
    fmt,
    hash::{DefaultHasher, Hash, Hasher},
    sync::Arc,
};

use serde::{Deserialize, Deserializer, Serialize};

/// One hygiene scope.
#[derive(Clone, Copy, PartialEq, Eq, PartialOrd, Ord, Hash, Serialize, Deserialize)]
pub struct Scope(u64);

impl Scope {
    /// The scope named by the given origin.  Equal origins give equal scopes.
    pub fn named(origin: impl Hash) -> Self {
        let mut hasher = DefaultHasher::new();
        origin.hash(&mut hasher);
        Self(hasher.finish())
    }
}

impl fmt::Debug for Scope {
    fn fmt(&self, formatter: &mut fmt::Formatter<'_>) -> fmt::Result {
        write!(formatter, "scope{:04x}", self.0 & 0xffff)
    }
}

/// A set of scopes, kept sorted so that equal sets compare equal.
#[derive(Clone, Default, PartialEq, Eq, Hash, Serialize)]
pub struct ScopeSet(Arc<[Scope]>);

/// A set is read back through `with`, so that it is sorted whatever order its encoding has.
impl<'de> Deserialize<'de> for ScopeSet {
    fn deserialize<D: Deserializer<'de>>(deserializer: D) -> Result<Self, D::Error> {
        Vec::<Scope>::deserialize(deserializer).map(|scopes| {
            scopes
                .into_iter()
                .fold(ScopeSet::empty(), |set, scope| set.with(scope))
        })
    }
}

impl ScopeSet {
    pub fn empty() -> Self {
        Self::default()
    }

    pub fn of(scope: Scope) -> Self {
        Self(Arc::new([scope]))
    }

    /// The set with one more scope.
    pub fn with(&self, scope: Scope) -> Self {
        match self.0.binary_search(&scope) {
            Ok(_) => self.clone(),
            Err(index) => Self(
                self.0[..index]
                    .iter()
                    .copied()
                    .chain([scope])
                    .chain(self.0[index..].iter().copied())
                    .collect(),
            ),
        }
    }

    /// The set without a scope.
    pub fn without(&self, scope: Scope) -> Self {
        Self(
            self.0
                .iter()
                .copied()
                .filter(|existing| *existing != scope)
                .collect(),
        )
    }

    /// The set with a scope added when it is missing and removed when it is present, as a
    /// macro's introduction scope is flipped on its result.
    pub fn flipped(&self, scope: Scope) -> Self {
        if self.contains(scope) {
            self.without(scope)
        } else {
            self.with(scope)
        }
    }

    /// The set with every scope of both sets.
    pub fn union(&self, other: &ScopeSet) -> Self {
        other
            .iter()
            .fold(self.clone(), |set, scope| set.with(scope))
    }

    pub fn contains(&self, scope: Scope) -> bool {
        self.0.binary_search(&scope).is_ok()
    }

    pub fn is_subset_of(&self, other: &ScopeSet) -> bool {
        self.iter().all(|scope| other.contains(scope))
    }

    pub fn len(&self) -> usize {
        self.0.len()
    }

    pub fn is_empty(&self) -> bool {
        self.0.is_empty()
    }

    pub fn iter(&self) -> impl Iterator<Item = Scope> + '_ {
        self.0.iter().copied()
    }
}

impl fmt::Debug for ScopeSet {
    fn fmt(&self, formatter: &mut fmt::Formatter<'_>) -> fmt::Result {
        formatter.debug_set().entries(self.iter()).finish()
    }
}

#[cfg(test)]
mod tests {
    use super::*;

    #[test]
    fn sets_stay_sorted_and_free_of_duplicates() {
        let first = Scope::named("first");
        let second = Scope::named("second");
        let set = ScopeSet::empty().with(second).with(first).with(second);
        assert_eq!(set.len(), 2);
        assert_eq!(set, ScopeSet::empty().with(first).with(second));
        assert!(ScopeSet::of(first).is_subset_of(&set));
        assert!(!set.is_subset_of(&ScopeSet::of(first)));
    }
}
