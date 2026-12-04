// SPDX-FileCopyrightText: 2026 Yiyu Zhou <yiyu@yiyuzhou.io>
//
// SPDX-License-Identifier: GPL-3.0-or-later

//! The `Syntax` tree.  Every surface reads into it, `syntax` rules build it, and the expander
//! reads kernel forms out of it.  It is the value that `%quote` produces, so it has only the
//! cases a program can see: names, literals and groups, plus a reference to an indented block
//! that has not been read yet.

use std::{
    fmt,
    ops::Deref,
    sync::{Arc, OnceLock},
};

use malachite::Integer;
use meta_lisp_diagnostics::Span;
use serde::{Deserialize, Deserializer, Serialize, Serializer};

use crate::{BlockReference, Scope, ScopeChange, ScopeSet};

/// A name or other spelling, shared rather than copied.
pub type Symbol = Arc<str>;

#[derive(Clone, Debug, Serialize, Deserialize)]
pub struct Syntax {
    pub kind: SyntaxKind,
    pub span: Option<Span>,
    pub scopes: ScopeSet,
}

#[derive(Clone, Debug, Serialize, Deserialize)]
pub enum SyntaxKind {
    Name(Symbol),
    Integer(#[serde(with = "crate::serialization::integer")] Arc<Integer>),
    Float(f64),
    Text(Arc<str>),
    Group(GroupItems),
    /// An indented block that the expander reads when it reaches it, with the notation in
    /// scope where the block starts.
    Block(Arc<BlockReference>),
}

impl Syntax {
    pub fn new(kind: SyntaxKind, span: Option<Span>, scopes: ScopeSet) -> Self {
        Self { kind, span, scopes }
    }

    pub fn name(text: impl Into<Symbol>, span: Option<Span>, scopes: ScopeSet) -> Self {
        Self::new(SyntaxKind::Name(text.into()), span, scopes)
    }

    /// A group of items.  Its span covers the items when none is given.
    pub fn group(items: impl IntoIterator<Item = Syntax>, span: Option<Span>) -> Self {
        let items: GroupItems = items.into_iter().collect();
        let span = span.or_else(|| covering_span(&items));
        Self::new(SyntaxKind::Group(items), span, ScopeSet::empty())
    }

    pub fn as_name(&self) -> Option<&Symbol> {
        match &self.kind {
            SyntaxKind::Name(name) => Some(name),
            _ => None,
        }
    }

    pub fn is_name(&self, text: &str) -> bool {
        self.as_name().is_some_and(|name| &**name == text)
    }

    pub fn as_group(&self) -> Option<&[Syntax]> {
        match &self.kind {
            SyntaxKind::Group(items) => Some(items),
            _ => None,
        }
    }

    /// The first item of a group when it is a name.
    pub fn head_name(&self) -> Option<&Symbol> {
        self.as_group()
            .and_then(|items| items.first())
            .and_then(Syntax::as_name)
    }

    /// The tree with a scope added to every name and block in it.
    pub fn with_scope(&self, scope: Scope) -> Self {
        self.changed(&ScopeChange::adding(scope))
    }

    /// The tree with every name and block in it given exactly these scopes, as a macro does to
    /// names it introduces at its call site.
    pub fn rescoped(&self, scopes: &ScopeSet) -> Self {
        match &self.kind {
            SyntaxKind::Name(_) | SyntaxKind::Block(_) => Self {
                scopes: scopes.clone(),
                ..self.clone()
            },
            SyntaxKind::Group(items) => Self {
                kind: SyntaxKind::Group(items.rescoped(scopes)),
                ..self.clone()
            },
            _ => self.clone(),
        }
    }

    /// The tree with a scope flipped on every name and block in it.
    pub fn flip_scope(&self, scope: Scope) -> Self {
        self.changed(&ScopeChange::flipping(scope))
    }

    /// The tree with the given scopes added to every name and block in it.
    pub fn with_scopes(&self, scopes: &ScopeSet) -> Self {
        self.changed(&ScopeChange::adding_all(scopes))
    }

    /// The tree with every name that has no scopes given these, as the names a macro builds
    /// from text get the scopes of the macro's module.  A group whose recorded change adds a
    /// scope holds no name without scopes, so it stays as it is without being read.
    pub fn with_scopes_where_missing(&self, scopes: &ScopeSet) -> Self {
        match &self.kind {
            SyntaxKind::Name(_) if self.scopes.is_empty() => Self {
                scopes: scopes.clone(),
                ..self.clone()
            },
            SyntaxKind::Group(items) if !items.adds_scopes() => Self {
                kind: SyntaxKind::Group(
                    items
                        .iter()
                        .map(|item| item.with_scopes_where_missing(scopes))
                        .collect(),
                ),
                ..self.clone()
            },
            _ => self.clone(),
        }
    }

    /// The tree with a change made to the scopes of every name and block in it.  A name or a
    /// block changes at once, and a group records the change for its items.
    fn changed(&self, change: &ScopeChange) -> Self {
        match &self.kind {
            SyntaxKind::Name(_) | SyntaxKind::Block(_) => Self {
                scopes: change.applied_to(&self.scopes),
                ..self.clone()
            },
            SyntaxKind::Group(items) => Self {
                kind: SyntaxKind::Group(items.changed(change)),
                ..self.clone()
            },
            _ => self.clone(),
        }
    }
}

/// The items of a group.  A change to the scopes of a whole tree is recorded on its groups and
/// made on their items when the items are first read, so changing a large tree takes time only
/// for the part of it that is read.  Macro expansion changes the scopes of every argument and
/// of every result, so without this a call nested in the argument of another call would be
/// copied once for each call around it.
#[derive(Clone)]
pub struct GroupItems(Items);

#[derive(Clone)]
enum Items {
    Written(Arc<[Syntax]>),
    Changed(Arc<ChangedItems>),
}

/// Items as they were built, the change still to be made to them, and the changed items once
/// they have been read.
struct ChangedItems {
    written: Arc<[Syntax]>,
    change: ScopeChange,
    items: OnceLock<Arc<[Syntax]>>,
}

impl GroupItems {
    /// The items with every recorded change made.
    pub fn items(&self) -> &[Syntax] {
        match &self.0 {
            Items::Written(items) => items,
            Items::Changed(changed) => changed.items.get_or_init(|| {
                changed
                    .written
                    .iter()
                    .map(|item| item.changed(&changed.change))
                    .collect()
            }),
        }
    }

    /// The items with one more change recorded.
    fn changed(&self, change: &ScopeChange) -> Self {
        let (written, change) = match &self.0 {
            Items::Written(written) => (written.clone(), change.clone()),
            Items::Changed(changed) => (changed.written.clone(), changed.change.then(change)),
        };
        if change.is_identity() {
            Self(Items::Written(written))
        } else {
            Self(Items::Changed(Arc::new(ChangedItems {
                written,
                change,
                items: OnceLock::new(),
            })))
        }
    }

    /// The items with every name and block given exactly these scopes.  A recorded change
    /// would only be overwritten, so the items as built are rescoped without making it.
    fn rescoped(&self, scopes: &ScopeSet) -> Self {
        let written = match &self.0 {
            Items::Written(written) => written,
            Items::Changed(changed) => &changed.written,
        };
        written.iter().map(|item| item.rescoped(scopes)).collect()
    }

    /// Whether the recorded change adds a scope to every name and block in the items.
    fn adds_scopes(&self) -> bool {
        match &self.0 {
            Items::Written(_) => false,
            Items::Changed(changed) => changed.change.adds_scopes(),
        }
    }
}

impl Deref for GroupItems {
    type Target = [Syntax];

    fn deref(&self) -> &[Syntax] {
        self.items()
    }
}

impl AsRef<[Syntax]> for GroupItems {
    fn as_ref(&self) -> &[Syntax] {
        self.items()
    }
}

impl FromIterator<Syntax> for GroupItems {
    fn from_iter<Trees: IntoIterator<Item = Syntax>>(items: Trees) -> Self {
        Self(Items::Written(items.into_iter().collect()))
    }
}

impl From<Vec<Syntax>> for GroupItems {
    fn from(items: Vec<Syntax>) -> Self {
        Self(Items::Written(items.into()))
    }
}

impl fmt::Debug for GroupItems {
    fn fmt(&self, formatter: &mut fmt::Formatter<'_>) -> fmt::Result {
        formatter.debug_list().entries(self.items()).finish()
    }
}

/// The items are encoded with their changes made, as the sequence they read as.
impl Serialize for GroupItems {
    fn serialize<S: Serializer>(&self, serializer: S) -> Result<S::Ok, S::Error> {
        serializer.collect_seq(self.items())
    }
}

impl<'de> Deserialize<'de> for GroupItems {
    fn deserialize<D: Deserializer<'de>>(deserializer: D) -> Result<Self, D::Error> {
        Vec::<Syntax>::deserialize(deserializer).map(Self::from)
    }
}

fn covering_span(items: &[Syntax]) -> Option<Span> {
    items
        .iter()
        .filter_map(|item| item.span.clone())
        .reduce(|first, next| first.join(&next))
}

/// Prints a tree as an s-expression, the way `mlisp expand` shows kernel terms.
impl fmt::Display for Syntax {
    fn fmt(&self, formatter: &mut fmt::Formatter<'_>) -> fmt::Result {
        match &self.kind {
            SyntaxKind::Name(name) => formatter.write_str(name),
            SyntaxKind::Integer(value) => write!(formatter, "{value}"),
            SyntaxKind::Float(value) => formatter.write_str(&float_literal(*value)),
            SyntaxKind::Text(text) => formatter.write_str(&text_literal(text)),
            SyntaxKind::Group(items) => write!(
                formatter,
                "({})",
                items
                    .iter()
                    .map(ToString::to_string)
                    .collect::<Vec<_>>()
                    .join(" ")
            ),
            SyntaxKind::Block(block) => write!(formatter, "(%block at {})", block.start),
        }
    }
}

/// A float in literal notation, which always has digits on both sides of the point.
pub fn float_literal(value: f64) -> String {
    let shortest = format!("{value:?}");
    match shortest.split_once('e') {
        Some((mantissa, exponent)) if !mantissa.contains('.') => {
            format!("{mantissa}.0e{exponent}")
        }
        _ => shortest,
    }
}

/// A string in literal notation, with the escapes that the reader accepts.
pub fn text_literal(text: &str) -> String {
    let escaped: String = text
        .chars()
        .map(|character| match character {
            '"' => "\\\"".to_owned(),
            '\\' => "\\\\".to_owned(),
            '\n' => "\\n".to_owned(),
            '\t' => "\\t".to_owned(),
            control if control.is_control() => format!("\\u{{{:x}}}", control as u32),
            other => other.to_string(),
        })
        .collect();
    format!("\"{escaped}\"")
}

#[cfg(test)]
mod tests {
    use super::*;

    #[test]
    fn floats_print_with_a_point() {
        assert_eq!(float_literal(1.0), "1.0");
        assert_eq!(float_literal(0.1), "0.1");
        assert_eq!(float_literal(1e300), "1.0e300");
        assert_eq!(float_literal(1.5e-10), "1.5e-10");
    }

    #[test]
    fn texts_print_with_escapes() {
        assert_eq!(text_literal("a \"b\"\n"), "\"a \\\"b\\\"\\n\"");
    }

    /// One change to every name of a tree, made eagerly by `eager` and through the methods
    /// that record changes on groups.
    #[derive(Clone, Copy, Debug)]
    enum Operation {
        Add(Scope),
        Flip(Scope),
        AddAll([Scope; 2]),
        Fill(Scope),
        Rescope(Scope),
    }

    impl Operation {
        fn on_name(self, scopes: &ScopeSet) -> ScopeSet {
            match self {
                Operation::Add(scope) => scopes.with(scope),
                Operation::Flip(scope) => scopes.flipped(scope),
                Operation::AddAll(added) => added
                    .iter()
                    .fold(scopes.clone(), |set, scope| set.with(*scope)),
                Operation::Fill(scope) if scopes.is_empty() => ScopeSet::of(scope),
                Operation::Fill(_) => scopes.clone(),
                Operation::Rescope(scope) => ScopeSet::of(scope),
            }
        }

        fn lazy(self, tree: &Syntax) -> Syntax {
            match self {
                Operation::Add(scope) => tree.with_scope(scope),
                Operation::Flip(scope) => tree.flip_scope(scope),
                Operation::AddAll(added) => tree.with_scopes(&added.into_iter().collect()),
                Operation::Fill(scope) => tree.with_scopes_where_missing(&ScopeSet::of(scope)),
                Operation::Rescope(scope) => tree.rescoped(&ScopeSet::of(scope)),
            }
        }

        fn eager(self, tree: &Syntax) -> Syntax {
            match &tree.kind {
                SyntaxKind::Name(_) => Syntax {
                    scopes: self.on_name(&tree.scopes),
                    ..tree.clone()
                },
                SyntaxKind::Group(items) => Syntax {
                    kind: SyntaxKind::Group(items.iter().map(|item| self.eager(item)).collect()),
                    ..tree.clone()
                },
                _ => tree.clone(),
            }
        }
    }

    /// Every name of a tree with its scopes, which reads every group.
    fn shown(tree: &Syntax) -> String {
        match &tree.kind {
            SyntaxKind::Name(name) => format!("{name}{:?}", tree.scopes),
            SyntaxKind::Group(items) => {
                format!(
                    "({})",
                    items.iter().map(shown).collect::<Vec<_>>().join(" ")
                )
            }
            _ => tree.to_string(),
        }
    }

    #[test]
    fn recorded_changes_match_changes_made_at_once() {
        let [a, b, c] = ["a", "b", "c"].map(Scope::named);
        let name = |text: &str, scopes: &[Scope]| {
            Syntax::name(text, None, scopes.iter().copied().collect())
        };
        let inner = Syntax::group([name("x", &[]), name("y", &[a]), name("z", &[a, b])], None);
        let tree = Syntax::group(
            [
                name("f", &[c]),
                Syntax::group([inner.clone(), name("w", &[])], None),
                inner,
            ],
            None,
        );
        let operations = &[
            Operation::Add(a),
            Operation::Flip(a),
            Operation::Flip(b),
            Operation::AddAll([a, c]),
            Operation::Fill(c),
            Operation::Rescope(b),
        ];
        let sequences: Vec<[Operation; 3]> = operations
            .iter()
            .flat_map(|first| {
                operations.iter().flat_map(move |second| {
                    operations
                        .iter()
                        .map(move |third| [*first, *second, *third])
                })
            })
            .collect();
        sequences.iter().for_each(|sequence| {
            let eager = sequence
                .iter()
                .fold(tree.clone(), |tree, operation| operation.eager(&tree));
            let lazy = sequence
                .iter()
                .fold(tree.clone(), |tree, operation| operation.lazy(&tree));
            // Reading the tree between changes makes each change on items already made
            let read = sequence.iter().fold(tree.clone(), |tree, operation| {
                let changed = operation.lazy(&tree);
                shown(&changed);
                changed
            });
            assert_eq!(shown(&lazy), shown(&eager), "{sequence:?}");
            assert_eq!(shown(&read), shown(&eager), "{sequence:?}");
        });
    }
}
