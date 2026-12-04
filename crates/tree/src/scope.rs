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

use imbl::OrdSet;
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

/// A set made of any scopes, sorted and with each scope once.
impl FromIterator<Scope> for ScopeSet {
    fn from_iter<Scopes: IntoIterator<Item = Scope>>(scopes: Scopes) -> Self {
        let mut sorted: Vec<Scope> = scopes.into_iter().collect();
        sorted.sort_unstable();
        sorted.dedup();
        Self(sorted.into())
    }
}

impl fmt::Debug for ScopeSet {
    fn fmt(&self, formatter: &mut fmt::Formatter<'_>) -> fmt::Result {
        formatter.debug_set().entries(self.iter()).finish()
    }
}

/// A change to the scopes of every name and block in a tree: some scopes are added, some
/// removed and some flipped.  Changes compose, so a series of them can be recorded on a tree
/// and made on each name only when the name is read.  The three sets are disjoint, which
/// makes the order of the three steps irrelevant.
///
/// The sets are persistent, so that composing a change with one more scope shares the rest.
/// A tree that passes through many macro calls collects the introduction scope of each, and
/// copying the sets each time would take time that grows with the number of calls.
#[derive(Clone, Debug, Default)]
pub struct ScopeChange {
    added: OrdSet<Scope>,
    removed: OrdSet<Scope>,
    flipped: OrdSet<Scope>,
}

impl ScopeChange {
    /// The change that adds one scope.
    pub fn adding(scope: Scope) -> Self {
        Self::default().then_add(scope)
    }

    /// The change that adds every scope of a set.
    pub fn adding_all(scopes: &ScopeSet) -> Self {
        scopes
            .iter()
            .fold(Self::default(), |change, scope| change.then_add(scope))
    }

    /// The change that flips one scope.
    pub fn flipping(scope: Scope) -> Self {
        Self::default().then_flip(scope)
    }

    /// Whether the change leaves every set as it is.
    pub fn is_identity(&self) -> bool {
        self.added.is_empty() && self.removed.is_empty() && self.flipped.is_empty()
    }

    /// Whether the change adds a scope, so that no set is empty after it.
    pub fn adds_scopes(&self) -> bool {
        !self.added.is_empty()
    }

    /// This change followed by a later one.
    pub fn then(&self, later: &ScopeChange) -> Self {
        let added = later
            .added
            .iter()
            .fold(self.clone(), |change, scope| change.then_add(*scope));
        let removed = later
            .removed
            .iter()
            .fold(added, |change, scope| change.then_remove(*scope));
        later
            .flipped
            .iter()
            .fold(removed, |change, scope| change.then_flip(*scope))
    }

    fn then_add(self, scope: Scope) -> Self {
        Self {
            added: self.added.update(scope),
            removed: self.removed.without(&scope),
            flipped: self.flipped.without(&scope),
        }
    }

    fn then_remove(self, scope: Scope) -> Self {
        Self {
            added: self.added.without(&scope),
            removed: self.removed.update(scope),
            flipped: self.flipped.without(&scope),
        }
    }

    /// A flip after an addition removes the scope, after a removal adds it, and after a flip
    /// cancels it.
    fn then_flip(self, scope: Scope) -> Self {
        if self.added.contains(&scope) {
            self.then_remove(scope)
        } else if self.removed.contains(&scope) {
            self.then_add(scope)
        } else if self.flipped.contains(&scope) {
            Self {
                flipped: self.flipped.without(&scope),
                ..self
            }
        } else {
            Self {
                flipped: self.flipped.update(scope),
                ..self
            }
        }
    }

    /// The set with the change made.
    pub fn applied_to(&self, scopes: &ScopeSet) -> ScopeSet {
        if self.is_identity() {
            return scopes.clone();
        }
        let kept = scopes
            .iter()
            .filter(|scope| !self.removed.contains(scope) && !self.flipped.contains(scope));
        let flipped_on = self
            .flipped
            .iter()
            .copied()
            .filter(|scope| !scopes.contains(*scope));
        kept.chain(self.added.iter().copied())
            .chain(flipped_on)
            .collect()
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
