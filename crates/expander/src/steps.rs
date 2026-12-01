// SPDX-FileCopyrightText: 2026 Yiyu Zhou <yiyu@yiyuzhou.io>
//
// SPDX-License-Identifier: GPL-3.0-or-later

//! Where the lines of a block come from: text that the reader has not read yet, or `Syntax`
//! that a `%let` form already holds.  Text is read one line at a time, with the token rules
//! that are in scope when the line is reached.

use std::sync::Arc;

use meta_lisp_diagnostics::{Outcome, SourceFile, Span};
use meta_lisp_notation::{Context, parse_line};
use meta_lisp_reader::{BlockShape, Item, next_block_line, peek_line};
use meta_lisp_tree::{BlockReference, ScopeSet, Syntax, SyntaxKind};

use crate::State;

#[derive(Clone, Debug)]
pub(crate) enum Source {
    Text {
        source: Arc<SourceFile>,
        offset: usize,
        shape: BlockShape,
        /// Scopes of the block itself, before the block's own let and step scopes
        base: ScopeSet,
    },
    Syntax {
        items: Arc<[Syntax]>,
        index: usize,
    },
}

impl Source {
    pub(crate) fn of_block(block: &BlockReference, base: ScopeSet) -> Self {
        Source::Text {
            source: block.source.clone(),
            offset: block.start,
            shape: BlockShape {
                column: block.column,
                end: block.end,
            },
            base,
        }
    }

    pub(crate) fn of_file(source: &Arc<SourceFile>, base: ScopeSet) -> Self {
        Source::Text {
            source: source.clone(),
            offset: 0,
            shape: BlockShape::file(source),
            base,
        }
    }
}

/// One line and where reading continues after it.
pub(crate) struct NextLine {
    pub(crate) syntax: Syntax,
    pub(crate) span: Option<Span>,
    pub(crate) rest: Vec<Source>,
}

fn replaced(sources: &[Source], top: Source) -> Vec<Source> {
    sources[..sources.len() - 1]
        .iter()
        .cloned()
        .chain(std::iter::once(top))
        .collect()
}

/// The next line from a stack of sources, read with the notation in `state` and with the scopes
/// the block has added so far.
pub(crate) fn next_line(
    sources: &[Source],
    added: &ScopeSet,
    state: &State,
) -> Outcome<Option<NextLine>> {
    match sources.last() {
        None => Ok(None),
        Some(Source::Text {
            source,
            offset,
            shape,
            base,
        }) => match next_block_line(source, *offset, *shape, &state.notation.tokens)? {
            None => next_line(&sources[..sources.len() - 1], added, state),
            Some(line) => {
                let end = line
                    .items
                    .iter()
                    .rev()
                    .find(|item| !matches!(item, Item::Nested(_)))
                    .map_or(line.start, |item| item.span().end());
                let context = Context {
                    scope: state.notation.clone(),
                    scopes: base.union(added),
                    source: source.clone(),
                };
                let syntax = parse_line(line.items.clone(), end, &context)?;
                let rest = replaced(
                    sources,
                    Source::Text {
                        source: source.clone(),
                        offset: line.end,
                        shape: *shape,
                        base: base.clone(),
                    },
                );
                Ok(Some(NextLine {
                    syntax,
                    span: Some(line.span(source)),
                    rest,
                }))
            }
        },
        Some(Source::Syntax { items, index }) => match items.get(*index) {
            None => next_line(&sources[..sources.len() - 1], added, state),
            Some(item) => {
                let after = replaced(
                    sources,
                    Source::Syntax {
                        items: items.clone(),
                        index: index + 1,
                    },
                );
                match &item.kind {
                    SyntaxKind::Block(block) => {
                        let nested = after
                            .into_iter()
                            .chain([Source::of_block(block, item.scopes.clone())])
                            .collect::<Vec<_>>();
                        next_line(&nested, added, state)
                    }
                    _ => Ok(Some(NextLine {
                        syntax: item.with_scopes(added),
                        span: item.span.clone(),
                        rest: after,
                    })),
                }
            }
        },
    }
}

/// Whether any line remains in a stack of sources.
pub(crate) fn has_more(sources: &[Source], state: &State) -> Outcome<bool> {
    match sources.last() {
        None => Ok(false),
        Some(Source::Text {
            source,
            offset,
            shape,
            ..
        }) => match peek_line(source, *offset, &state.notation.tokens)? {
            Some(start) if start.first < shape.end => Ok(true),
            _ => has_more(&sources[..sources.len() - 1], state),
        },
        Some(Source::Syntax { items, index }) => {
            if *index < items.len() {
                Ok(true)
            } else {
                has_more(&sources[..sources.len() - 1], state)
            }
        }
    }
}
