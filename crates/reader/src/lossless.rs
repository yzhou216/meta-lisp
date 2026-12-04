// SPDX-FileCopyrightText: 2026 Yiyu Zhou <yiyu@yiyuzhou.io>
//
// SPDX-License-Identifier: GPL-3.0-or-later

//! What reading losslessly means for a reader that keeps no concrete tree: the tokens and the
//! comments that the lexer finds in a stretch of text, with nothing but whitespace between
//! them, give the stretch back.  The fuzz targets check it on arbitrary text, and the tests of
//! the driver on every stretch of the programs under `tests/`, with the token rules it was read
//! with.

use std::ops::Range;

use meta_lisp_tree::TokenRules;

use crate::lexer::{Comment, Token, TokenKind};

/// Whether a character is whitespace between tokens.
fn is_whitespace(character: char) -> bool {
    matches!(character, ' ' | '\t' | '\n' | '\r')
}

/// Checks that the tokens and the comments that the lexer found in a stretch of a text, read
/// with the given token rules, give the stretch back with nothing but whitespace between them,
/// and that each token's text is what its span holds, or the main spelling of an alias that its
/// span holds.  The error describes the first place where they do not.
pub fn check_lossless(
    text: &str,
    stretch: Range<usize>,
    rules: &TokenRules,
    tokens: &[Token],
    comments: &[Comment],
) -> Result<(), String> {
    let respelled = tokens.iter().find(|token| {
        let written = token.span.text();
        let aliased = matches!(token.kind, TokenKind::Name | TokenKind::Delimiter)
            && rules
                .aliases
                .get(written)
                .is_some_and(|target| *target == token.text);
        *token.text != *written && !aliased
    });
    if let Some(token) = respelled {
        return Err(format!(
            "the token `{}` was read from `{}`",
            token.text,
            token.span.text()
        ));
    }
    let pieces = {
        let mut pieces = tokens
            .iter()
            .map(|token| (token.span.start(), token.span.end()))
            .chain(comments.iter().map(|comment| (comment.start, comment.end)))
            .collect::<Vec<_>>();
        pieces.sort_unstable();
        pieces
    };
    let unread = |start: usize, end: usize| match text.get(start..end) {
        Some(gap) if gap.chars().all(is_whitespace) => None,
        gap => Some(format!(
            "the text {gap:?} at {start} is neither a token, a comment nor whitespace"
        )),
    };
    let end = pieces
        .iter()
        .try_fold(stretch.start, |position, &(start, end)| {
            if position > start || start > end || end > stretch.end {
                Err(format!(
                    "the piece {start}..{end} overlaps the one before it, which ends at \
                     {position}, or lies outside the stretch {}..{}",
                    stretch.start, stretch.end
                ))
            } else {
                unread(position, start).map_or(Ok(end), Err)
            }
        })?;
    unread(end, stretch.end).map_or(Ok(()), Err)
}
