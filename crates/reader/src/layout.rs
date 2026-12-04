// SPDX-FileCopyrightText: 2026 Yiyu Zhou <yiyu@yiyuzhou.io>
//
// SPDX-License-Identifier: GPL-3.0-or-later

//! Layout: logical lines, the groups that parentheses and brackets make, and indented blocks.
//! Reading is lazy.  A line's indented block is located with the token rules of its owner line
//! but read only when the expander reaches it, because the lines of a block may change the
//! token rules for the lines after them.

use std::{ops::ControlFlow, sync::Arc};

use meta_lisp_diagnostics::{Diagnostic, Outcome, SourceFile, Span};
use meta_lisp_tree::TokenRules;

use crate::lexer::{Lexeme, Lexer, Token, TokenKind};

/// One item of a line.
#[derive(Clone, Debug)]
pub enum Item {
    Token(Token),
    Parenthesized {
        items: Arc<[Item]>,
        span: Span,
    },
    Bracketed {
        open: Token,
        items: Arc<[Item]>,
        close: Token,
        span: Span,
    },
    /// Lines indented under the line that this item ends
    Nested(NestedGroup),
}

impl Item {
    pub fn span(&self) -> Span {
        match self {
            Item::Token(token) => token.span.clone(),
            Item::Parenthesized { span, .. } | Item::Bracketed { span, .. } => span.clone(),
            Item::Nested(nested) => Span::new(nested.source.clone(), nested.start, nested.end),
        }
    }

    pub fn as_token(&self) -> Option<&Token> {
        match self {
            Item::Token(token) => Some(token),
            _ => None,
        }
    }
}

/// Indented lines that belong to the line above them, located but not yet read.
#[derive(Clone, Debug)]
pub struct NestedGroup {
    pub source: Arc<SourceFile>,
    /// Offset where the first nested line's physical line starts
    pub start: usize,
    /// Offset where the first line after the group starts, or the end of the file
    pub end: usize,
    /// Indentation of the nested lines
    pub column: usize,
    /// Indentation of the owner line
    pub owner_column: usize,
}

/// Where the next logical line starts.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub struct LineStart {
    /// Offset where the physical line of the first token starts
    pub line_start: usize,
    /// Offset of the first token
    pub first: usize,
    /// Number of spaces before the first token
    pub indentation: usize,
}

/// A logical line, with its indented group as the last item when it has one.
#[derive(Clone, Debug)]
pub struct Line {
    pub items: Arc<[Item]>,
    pub indentation: usize,
    pub start: usize,
    /// Offset after the line and its indented group
    pub end: usize,
}

impl Line {
    pub fn span(&self, source: &Arc<SourceFile>) -> Span {
        let end = self
            .items
            .iter()
            .rev()
            .find(|item| !matches!(item, Item::Nested(_)))
            .map_or(self.start, |item| item.span().end());
        Span::new(source.clone(), self.start, end)
    }
}

/// The next logical line at or after an offset, skipping lines that hold only whitespace and
/// comments.  `None` means the end of the file.
pub fn peek_line(
    source: &Arc<SourceFile>,
    offset: usize,
    rules: &TokenRules,
) -> Outcome<Option<LineStart>> {
    let first = Lexer::new(source, offset, rules)
        .find_map(|lexeme| match lexeme {
            Ok(Lexeme::Newline(_)) => None,
            Ok(Lexeme::Token(token)) => Some(Ok(token.span.start())),
            Err(error) => Some(Err(error)),
        })
        .transpose()?;
    first
        .map(|first| {
            let text = source.text();
            let line_start = text[..first].rfind('\n').map_or(0, |newline| newline + 1);
            let leading = &text[line_start..first];
            let spaces = leading.len() - leading.trim_start_matches(' ').len();
            if leading[spaces..].starts_with('\t') {
                Err(Box::new(
                    Diagnostic::error(
                        "tab-indentation",
                        "indentation is measured in spaces, and this line is indented with a tab",
                    )
                    .at(Span::new(source.clone(), line_start, first)),
                ))
            } else {
                Ok(LineStart {
                    line_start,
                    first,
                    indentation: leading.chars().count(),
                })
            }
        })
        .transpose()
}

/// The tokens of the logical line that starts at `first`, and the offset after its last
/// physical line.  Newlines inside parentheses and brackets are whitespace.
fn logical_line_tokens(
    source: &Arc<SourceFile>,
    first: usize,
    rules: &TokenRules,
) -> Outcome<(Vec<Token>, usize)> {
    let unmatched = |token: &Token| {
        Box::new(
            Diagnostic::error(
                "unmatched-close",
                format!("`{}` closes nothing", token.text),
            )
            .at(token.span.clone()),
        )
    };
    let folded = Lexer::new(source, first, rules).try_fold(
        (0_i64, Vec::new()),
        |(depth, tokens), lexeme| match lexeme {
            Err(error) => ControlFlow::Break(Err(error)),
            Ok(Lexeme::Newline(after)) if depth == 0 => ControlFlow::Break(Ok((tokens, after))),
            Ok(Lexeme::Newline(_)) => ControlFlow::Continue((depth, tokens)),
            Ok(Lexeme::Token(token)) => {
                let depth = depth + token.depth_change();
                if depth < 0 {
                    ControlFlow::Break(Err(unmatched(&token)))
                } else {
                    ControlFlow::Continue((depth, pushed(tokens, token)))
                }
            }
        },
    );
    match folded {
        ControlFlow::Break(result) => result,
        ControlFlow::Continue((0, tokens)) => Ok((tokens, source.text().len())),
        ControlFlow::Continue((_, tokens)) => {
            let opener = tokens
                .iter()
                .rev()
                .find(|token| token.depth_change() > 0)
                .map(|token| token.span.clone());
            Err(Box::new(
                Diagnostic::error(
                    "unclosed-group",
                    "the file ends before this group is closed",
                )
                .at_optional(opener),
            ))
        }
    }
}

fn pushed<T>(items: Vec<T>, item: T) -> Vec<T> {
    let mut items = items;
    items.push(item);
    items
}

/// A group being built while tokens are folded into items.
struct Frame {
    open: Option<Token>,
    items: Vec<Item>,
}

/// Builds the item tree of a logical line, matching parentheses and brackets.
fn items_of(
    tokens: Vec<Token>,
    source: &Arc<SourceFile>,
    rules: &TokenRules,
) -> Outcome<Vec<Item>> {
    let root = Frame {
        open: None,
        items: Vec::new(),
    };
    let frames = tokens
        .into_iter()
        .try_fold(vec![root], |frames, token| match token.kind {
            TokenKind::OpenParenthesis | TokenKind::OpenBracket => Ok(pushed(
                frames,
                Frame {
                    open: Some(token),
                    items: Vec::new(),
                },
            )),
            TokenKind::CloseParenthesis | TokenKind::CloseBracket => {
                close_frame(frames, token, source, rules)
            }
            _ => Ok(add_item(frames, Item::Token(token))),
        })?;
    Ok(frames
        .into_iter()
        .next()
        .map(|root| root.items)
        .unwrap_or_default())
}

fn add_item(frames: Vec<Frame>, item: Item) -> Vec<Frame> {
    let mut frames = frames;
    if let Some(top) = frames.last_mut() {
        top.items.push(item);
    }
    frames
}

fn close_frame(
    frames: Vec<Frame>,
    close: Token,
    source: &Arc<SourceFile>,
    rules: &TokenRules,
) -> Outcome<Vec<Frame>> {
    let mut frames = frames;
    let frame = frames
        .pop()
        .expect("the root frame is never closed, as depth stays above zero");
    let open = frame.open.expect("only opened frames are closed");
    let span = Span::new(source.clone(), open.span.start(), close.span.end());
    let mismatch = |expected: &str| {
        Box::new(
            Diagnostic::error(
                "mismatched-close",
                format!(
                    "`{}` closes `{}`, which `{expected}` should close",
                    close.text, open.text
                ),
            )
            .at(close.span.clone()),
        )
    };
    let item = match (&open.kind, &close.kind) {
        (TokenKind::OpenParenthesis, TokenKind::CloseParenthesis) => Item::Parenthesized {
            items: frame.items.into(),
            span,
        },
        (TokenKind::OpenParenthesis, _) => return Err(mismatch(")")),
        (_, _) => {
            let expected = rules
                .closing_bracket(&open.text)
                .map_or_else(|| ")".to_owned(), ToString::to_string);
            if close.kind != TokenKind::CloseBracket || *close.text != *expected {
                return Err(mismatch(&expected));
            }
            Item::Bracketed {
                open,
                items: frame.items.into(),
                close,
                span,
            }
        }
    };
    Ok(add_item(frames, item))
}

/// Reads the logical line that starts at `start`, and locates its indented group.
pub fn read_line(source: &Arc<SourceFile>, start: LineStart, rules: &TokenRules) -> Outcome<Line> {
    let (tokens, after) = logical_line_tokens(source, start.first, rules)?;
    let items = items_of(tokens, source, rules)?;
    let nested = match peek_line(source, after, rules)? {
        Some(next) if next.indentation > start.indentation => Some(NestedGroup {
            source: source.clone(),
            start: next.line_start,
            end: block_extent(source, next.line_start, start.indentation, rules)?,
            column: next.indentation,
            owner_column: start.indentation,
        }),
        _ => None,
    };
    let end = nested.as_ref().map_or(after, |group| group.end);
    Ok(Line {
        items: items.into_iter().chain(nested.map(Item::Nested)).collect(),
        indentation: start.indentation,
        start: start.first,
        end,
    })
}

/// The offset where the lines indented deeper than `owner_column` end, starting at `offset`.
fn block_extent(
    source: &Arc<SourceFile>,
    offset: usize,
    owner_column: usize,
    rules: &TokenRules,
) -> Outcome<usize> {
    // Each step skips one deeper logical line, and the first line that is not deeper ends the
    // extent
    let step = |offset: usize| match peek_line(source, offset, rules) {
        Err(error) => ControlFlow::Break(Err(error)),
        Ok(Some(next)) if next.indentation > owner_column => {
            match logical_line_tokens(source, next.first, rules) {
                Ok((_, after)) => ControlFlow::Continue(after),
                Err(error) => ControlFlow::Break(Err(error)),
            }
        }
        Ok(Some(next)) => ControlFlow::Break(Ok(next.line_start)),
        Ok(None) => ControlFlow::Break(Ok(source.text().len())),
    };
    std::iter::repeat(())
        .try_fold(offset, |offset, ()| step(offset))
        .break_value()
        .expect("an endless fold only stops by breaking")
}

/// A block of sibling lines at one column, ending where its extent ends.
#[derive(Clone, Copy, Debug)]
pub struct BlockShape {
    pub column: usize,
    pub end: usize,
}

impl BlockShape {
    /// The shape of a whole file, whose lines start at column zero.
    pub fn file(source: &SourceFile) -> Self {
        Self {
            column: 0,
            end: source.text().len(),
        }
    }

    pub fn of(nested: &NestedGroup) -> Self {
        Self {
            column: nested.column,
            end: nested.end,
        }
    }
}

/// The next line of a block at or after `offset`, or `None` at the end of the block.
pub fn next_block_line(
    source: &Arc<SourceFile>,
    offset: usize,
    block: BlockShape,
    rules: &TokenRules,
) -> Outcome<Option<Line>> {
    match peek_line(source, offset, rules)? {
        Some(start) if start.first < block.end => {
            if start.indentation == block.column {
                read_line(source, start, rules).map(Some)
            } else {
                Err(Box::new(
                    Diagnostic::error(
                        "unmatched-indentation",
                        format!(
                            "this line is indented by {} spaces, which matches no enclosing block (the block here is at {})",
                            start.indentation, block.column
                        ),
                    )
                    .at(Span::new(source.clone(), start.first, start.first)),
                ))
            }
        }
        _ => Ok(None),
    }
}

/// Every line of a block, read with one set of token rules.
pub fn block_lines(
    source: &Arc<SourceFile>,
    offset: usize,
    block: BlockShape,
    rules: &TokenRules,
) -> Outcome<Vec<Line>> {
    let mut position = Some(offset);
    std::iter::from_fn(|| {
        let offset = position.take()?;
        let line = next_block_line(source, offset, block, rules).transpose()?;
        position = line.as_ref().ok().map(|line| line.end);
        Some(line)
    })
    .collect()
}

/// The parenthesized group that starts at `start`, read with the given token rules.  Newlines
/// inside it are whitespace, as they are inside any group, and reading stops where the group
/// closes, whatever follows it on its line.
pub fn read_group(source: &Arc<SourceFile>, start: usize, rules: &TokenRules) -> Outcome<Item> {
    let unclosed = || {
        Box::new(
            Diagnostic::error(
                "unclosed-group",
                "the file ends before this group is closed",
            )
            .at(Span::new(source.clone(), start, start)),
        )
    };
    let folded = Lexer::new(source, start, rules).try_fold(
        (0_i64, Vec::new()),
        |(depth, tokens), lexeme| match lexeme {
            Err(error) => ControlFlow::Break(Err(error)),
            Ok(Lexeme::Newline(_)) => ControlFlow::Continue((depth, tokens)),
            Ok(Lexeme::Token(token)) => {
                let depth = depth + token.depth_change();
                let tokens = pushed(tokens, token);
                if depth <= 0 {
                    ControlFlow::Break(Ok(tokens))
                } else {
                    ControlFlow::Continue((depth, tokens))
                }
            }
        },
    );
    let tokens = match folded {
        ControlFlow::Break(result) => result?,
        ControlFlow::Continue(_) => return Err(unclosed()),
    };
    items_of(tokens, source, rules)?
        .into_iter()
        .next()
        .filter(|item| matches!(item, Item::Parenthesized { .. }))
        .ok_or_else(unclosed)
}

/// The items of an indented group read as continuation lines: the lines follow one another as
/// if they were written on the line that owns the group, and each keeps its own indented group.
pub fn read_continuation(nested: &NestedGroup, rules: &TokenRules) -> Outcome<Vec<Item>> {
    block_lines(&nested.source, nested.start, BlockShape::of(nested), rules).map(|lines| {
        lines
            .into_iter()
            .flat_map(|line| line.items.iter().cloned().collect::<Vec<_>>())
            .collect()
    })
}
