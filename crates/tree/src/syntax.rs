// SPDX-FileCopyrightText: 2026 Yiyu Zhou <yiyu@yiyuzhou.io>
//
// SPDX-License-Identifier: GPL-3.0-or-later

//! The `Syntax` tree.  Every surface reads into it, `syntax` rules build it, and the expander
//! reads kernel forms out of it.  It is the value that `%quote` produces, so it has only the
//! cases a program can see: names, literals and groups, plus a reference to an indented block
//! that has not been read yet.

use std::{fmt, sync::Arc};

use malachite::Integer;
use meta_lisp_diagnostics::Span;
use serde::{Deserialize, Serialize};

use crate::{BlockReference, Scope, ScopeSet};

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
    Group(Arc<[Syntax]>),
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
        let items: Arc<[Syntax]> = items.into_iter().collect();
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
        let kind = match &self.kind {
            SyntaxKind::Group(items) => {
                SyntaxKind::Group(items.iter().map(|item| item.with_scope(scope)).collect())
            }
            other => other.clone(),
        };
        let scopes = match &self.kind {
            SyntaxKind::Name(_) | SyntaxKind::Block(_) => self.scopes.with(scope),
            _ => self.scopes.clone(),
        };
        Self {
            kind,
            span: self.span.clone(),
            scopes,
        }
    }

    /// The tree with every name and block in it given exactly these scopes, as a macro does to
    /// names it introduces at its call site.
    pub fn rescoped(&self, scopes: &ScopeSet) -> Self {
        let kind = match &self.kind {
            SyntaxKind::Group(items) => {
                SyntaxKind::Group(items.iter().map(|item| item.rescoped(scopes)).collect())
            }
            other => other.clone(),
        };
        let scopes = match &self.kind {
            SyntaxKind::Name(_) | SyntaxKind::Block(_) => scopes.clone(),
            _ => self.scopes.clone(),
        };
        Self {
            kind,
            span: self.span.clone(),
            scopes,
        }
    }

    /// The tree with a scope flipped on every name and block in it.
    pub fn flip_scope(&self, scope: Scope) -> Self {
        let kind = match &self.kind {
            SyntaxKind::Group(items) => {
                SyntaxKind::Group(items.iter().map(|item| item.flip_scope(scope)).collect())
            }
            other => other.clone(),
        };
        let scopes = match &self.kind {
            SyntaxKind::Name(_) | SyntaxKind::Block(_) => self.scopes.flipped(scope),
            _ => self.scopes.clone(),
        };
        Self {
            kind,
            span: self.span.clone(),
            scopes,
        }
    }

    /// The tree with the given scopes added to every name and block in it.
    pub fn with_scopes(&self, scopes: &ScopeSet) -> Self {
        scopes
            .iter()
            .fold(self.clone(), |syntax, scope| syntax.with_scope(scope))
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
}
