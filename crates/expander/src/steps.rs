// SPDX-FileCopyrightText: 2026 Yiyu Zhou <yiyu@yiyuzhou.io>
//
// SPDX-License-Identifier: GPL-3.0-or-later

//! Where the lines of a block come from: text that the reader has not read yet, or `Syntax`
//! that a `%let` form already holds.  Text is read one line at a time, with the token rules
//! that are in scope when the line is reached.

use std::sync::Arc;

use meta_lisp_diagnostics::{Outcome, SourceFile, Span};
use meta_lisp_kernel::{Binding, BindingTable, Identifier, Resolution, Target};
use meta_lisp_notation::{Context, Macros, parse_line};
use meta_lisp_reader::{BlockShape, Item, Line, TokenKind, next_block_line, peek_line};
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

/// The macros of a binding table, which a name read from a line names when it resolves to one.
#[derive(Debug)]
struct BoundMacros(BindingTable);

impl Macros for BoundMacros {
    fn is_macro(&self, name: &Syntax) -> bool {
        name.as_name().is_some_and(|spelling| {
            matches!(
                self.0.resolve(&Identifier::new(
                    spelling.clone(),
                    name.scopes.clone(),
                    None
                )),
                Resolution::Found(Binding {
                    target: Target::Macro { .. },
                    ..
                })
            )
        })
    }
}

/// One line and where reading continues after it.
pub(crate) struct NextLine {
    pub(crate) syntax: Syntax,
    pub(crate) span: Option<Span>,
    /// The stretch of text the line was read from, as [`crate::Reading`] describes it, or
    /// `None` for a line that a form already held as `Syntax`
    pub(crate) read: Option<Span>,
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
    is_binding: &dyn Fn(&Syntax) -> bool,
) -> Outcome<Option<NextLine>> {
    match sources.last() {
        None => Ok(None),
        Some(Source::Text {
            source,
            offset,
            shape,
            base,
        }) => match next_block_line(source, *offset, *shape, &state.notation.tokens)? {
            None => next_line(&sources[..sources.len() - 1], added, state, is_binding),
            Some(line) => {
                let context = Context {
                    scope: state.notation.clone(),
                    scopes: base.union(added),
                    source: source.clone(),
                    macros: Some(Arc::new(BoundMacros(state.bindings.clone()))),
                };
                let (syntax, line) = joined_line(source, *shape, line, &context, is_binding)?;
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
                    read: Some(Span::new(
                        source.clone(),
                        line.start,
                        physical_line_end(source, line_end(&line)),
                    )),
                    rest,
                }))
            }
        },
        Some(Source::Syntax { items, index }) => match items.get(*index) {
            None => next_line(&sources[..sources.len() - 1], added, state, is_binding),
            Some(item) => {
                let after = replaced(
                    sources,
                    Source::Syntax {
                        items: items.clone(),
                        index: index + 1,
                    },
                );
                match &item.kind {
                    // A parenthesized group left unread is one item, not lines
                    SyntaxKind::Block(block) if !block.group => {
                        let nested = after
                            .into_iter()
                            .chain([Source::of_block(block, item.scopes.clone())])
                            .collect::<Vec<_>>();
                        next_line(&nested, added, state, is_binding)
                    }
                    _ => Ok(Some(NextLine {
                        syntax: item.with_scopes(added),
                        span: item.span.clone(),
                        read: None,
                        rest: after,
                    })),
                }
            }
        },
    }
}

/// Source offset just after a line's last item, not counting its indented group.
fn line_end(line: &Line) -> usize {
    line.items
        .iter()
        .rev()
        .find(|item| !matches!(item, Item::Nested(_)))
        .map_or(line.start, |item| item.span().end())
}

/// Offset where the physical line after the one that holds an offset starts, or the end of
/// the file.
fn physical_line_end(source: &SourceFile, offset: usize) -> usize {
    let text = source.text();
    text[offset..]
        .find('\n')
        .map_or(text.len(), |newline| offset + newline + 1)
}

/// Whether a line starts with a literal that continues the line before it, such as `else` or
/// a repeated `|`.
fn starts_continuation(line: &Line, context: &Context) -> bool {
    match line.items.first() {
        Some(Item::Token(token)) => {
            matches!(token.kind, TokenKind::Name | TokenKind::Delimiter)
                && context.scope.continues_line(&token.text)
        }
        _ => false,
    }
}

/// Reads a line, joined with the sibling lines after it that continue it.  A line that is a
/// complete binding stands alone; any other line takes the next line when that line starts
/// with a literal that only something already read can be waiting for, so that `else` and
/// further `|` clauses may start lines of their own.
///
/// Whether the joined line is a complete binding can change with each line it takes, so it is
/// read again after each one, and a chain of n such lines is read n times.  Each reading and
/// the joined line before it are dropped once the next line is taken, so that only the reading
/// in progress is kept.
fn joined_line(
    source: &Arc<SourceFile>,
    shape: BlockShape,
    first: Line,
    context: &Context,
    is_binding: &dyn Fn(&Syntax) -> bool,
) -> Outcome<(Syntax, Line)> {
    let mut line = first;
    loop {
        let parsed = parse_line(line.items.clone(), line_end(&line), context);
        if matches!(&parsed, Ok(syntax) if is_binding(syntax)) {
            return parsed.map(|syntax| (syntax, line));
        }
        match next_block_line(source, line.end, shape, &context.scope.tokens)? {
            Some(next) if starts_continuation(&next, context) => line = joined(line, next),
            _ => return parsed.map(|syntax| (syntax, line)),
        }
    }
}

/// A line with the line after it appended.
fn joined(line: Line, next: Line) -> Line {
    Line {
        items: line
            .items
            .iter()
            .chain(next.items.iter())
            .cloned()
            .collect(),
        indentation: line.indentation,
        start: line.start,
        end: next.end,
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
