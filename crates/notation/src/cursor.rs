// SPDX-FileCopyrightText: 2026 Yiyu Zhou <yiyu@yiyuzhou.io>
//
// SPDX-License-Identifier: GPL-3.0-or-later

//! A position in a sequence of items.  Cursors are values: advancing returns a new cursor, so
//! the parser can try a rule and fall back to the cursor it started from.

use std::sync::Arc;

use meta_lisp_diagnostics::{Diagnostic, Outcome};
use meta_lisp_reader::{Item, NestedGroup, Token, read_continuation};
use meta_lisp_tree::TokenRules;

#[derive(Clone, Debug)]
pub(crate) struct Cursor {
    items: Arc<[Item]>,
    position: usize,
    /// Source offset just past the sequence, for errors at its end
    end_offset: usize,
}

impl Cursor {
    pub(crate) fn new(items: Arc<[Item]>, end_offset: usize) -> Self {
        Self {
            items,
            position: 0,
            end_offset,
        }
    }

    pub(crate) fn peek(&self) -> Option<&Item> {
        self.items.get(self.position)
    }

    pub(crate) fn peek_token(&self) -> Option<&Token> {
        self.peek().and_then(Item::as_token)
    }

    pub(crate) fn peek_nested(&self) -> Option<&NestedGroup> {
        match self.peek() {
            Some(Item::Nested(nested)) => Some(nested),
            _ => None,
        }
    }

    pub(crate) fn advance(&self) -> Self {
        Self {
            position: self.position + 1,
            ..self.clone()
        }
    }

    pub(crate) fn is_at_end(&self) -> bool {
        self.position >= self.items.len()
    }

    /// Source offset of the next item, or of the end of the sequence.
    pub(crate) fn offset(&self) -> usize {
        self.peek()
            .map_or(self.end_offset, |item| item.span().start())
    }

    /// Source offset just after the item before the cursor.
    pub(crate) fn previous_end(&self) -> usize {
        self.position
            .checked_sub(1)
            .and_then(|index| self.items.get(index))
            .map_or(self.offset(), |item| item.span().end())
    }

    /// The cursor with the indented group at its position replaced by the group's lines read
    /// as continuation lines.
    pub(crate) fn continue_into_nested(&self, rules: &TokenRules) -> Outcome<Self> {
        match self.peek() {
            Some(Item::Nested(nested)) => {
                let continuation = read_continuation(nested, rules)?;
                let items: Arc<[Item]> = self.items[..self.position]
                    .iter()
                    .cloned()
                    .chain(continuation)
                    .chain(self.items[self.position + 1..].iter().cloned())
                    .collect();
                Ok(Self {
                    items,
                    position: self.position,
                    end_offset: self.end_offset.max(nested.end),
                })
            }
            _ => Err(Box::new(Diagnostic::error(
                "internal",
                "continuation was requested where no indented group starts",
            ))),
        }
    }
}
