// SPDX-FileCopyrightText: 2026 Yiyu Zhou <yiyu@yiyuzhou.io>
//
// SPDX-License-Identifier: GPL-3.0-or-later

//! The scoped lexer.  It knows the kernel's fixed lexical grammar (whitespace, parentheses,
//! string and number literals, names) and takes comment markers, delimiters, brackets and
//! aliases from the token rules in scope.

use std::{str::FromStr, sync::Arc};

use malachite::Integer;
use meta_lisp_diagnostics::{Diagnostic, Outcome, SourceFile, Span};
use meta_lisp_tree::{Symbol, TokenRules};

#[derive(Clone, Debug, PartialEq)]
pub enum TokenKind {
    Name,
    Integer(Arc<Integer>),
    Float(f64),
    Text(Arc<str>),
    OpenParenthesis,
    CloseParenthesis,
    OpenBracket,
    CloseBracket,
    Delimiter,
}

/// A token.  Its text is the spelling after token aliases, and its span covers the source.
#[derive(Clone, Debug)]
pub struct Token {
    pub kind: TokenKind,
    pub text: Symbol,
    pub span: Span,
}

impl Token {
    /// How the token changes the depth of open parentheses and brackets.
    pub(crate) fn depth_change(&self) -> i64 {
        match self.kind {
            TokenKind::OpenParenthesis | TokenKind::OpenBracket => 1,
            TokenKind::CloseParenthesis | TokenKind::CloseBracket => -1,
            _ => 0,
        }
    }
}

pub(crate) enum Lexeme {
    Token(Token),
    /// The end of a physical line, with the offset where the next one starts
    Newline(usize),
}

/// What starts at a position, once whitespace is skipped.
enum Start {
    Lexeme(Lexeme, usize),
    Comment(CommentExtent),
}

/// Where a comment and its text are: the text lies between its markers.
#[derive(Clone, Copy)]
struct CommentExtent {
    body_start: usize,
    body_end: usize,
    /// Offset after the comment
    end: usize,
}

/// A comment in a source file, as surface conversion and formatting keep it.
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct Comment {
    /// Offset of the opening marker
    pub start: usize,
    /// Offset after the comment
    pub end: usize,
    /// Text between the markers, as written
    pub body: String,
    /// Whether only whitespace comes before the comment on its line
    pub own_line: bool,
    /// Characters before the comment on its line
    pub column: usize,
}

/// An iterator over the lexemes of a source file from an offset on, under fixed token rules.
pub(crate) struct Lexer<'text> {
    source: &'text Arc<SourceFile>,
    rules: &'text TokenRules,
    position: usize,
}

impl<'text> Lexer<'text> {
    pub(crate) fn new(
        source: &'text Arc<SourceFile>,
        position: usize,
        rules: &'text TokenRules,
    ) -> Self {
        Self {
            source,
            rules,
            position,
        }
    }

    fn span(&self, start: usize, end: usize) -> Span {
        Span::new(self.source.clone(), start, end)
    }

    fn error(
        &self,
        code: &'static str,
        message: impl Into<String>,
        start: usize,
        end: usize,
    ) -> Box<Diagnostic> {
        Box::new(Diagnostic::error(code, message).at(self.span(start, end)))
    }

    fn start_at(&self, start: usize) -> Outcome<Start> {
        let text = self.source.text();
        let rest = &text[start..];
        let first = rest
            .chars()
            .next()
            .expect("the caller checks for the end of the text");
        if first == '\n' {
            return Ok(Start::Lexeme(Lexeme::Newline(start + 1), start + 1));
        }
        if rest.starts_with("\r\n") {
            return Ok(Start::Lexeme(Lexeme::Newline(start + 2), start + 2));
        }
        if first.is_control() {
            return Err(self.error(
                "control-character",
                format!(
                    "the control character U+{:04X} cannot appear outside a string",
                    first as u32
                ),
                start,
                start + first.len_utf8(),
            ));
        }
        if let Some(extent) = self.comment_at(start)? {
            return Ok(Start::Comment(extent));
        }
        let token = match first {
            '(' => self.simple(TokenKind::OpenParenthesis, start, start + 1),
            ')' => self.simple(TokenKind::CloseParenthesis, start, start + 1),
            '"' => self.text_at(start)?,
            digit if digit.is_ascii_digit() => self.number_at(start)?,
            _ => self
                .spelling_at(start)
                .unwrap_or_else(|| self.name_at(start)),
        };
        let end = token.span.end();
        Ok(Start::Lexeme(Lexeme::Token(self.aliased(token)), end))
    }

    fn simple(&self, kind: TokenKind, start: usize, end: usize) -> Token {
        Token {
            kind,
            text: Symbol::from(&self.source.text()[start..end]),
            span: self.span(start, end),
        }
    }

    fn aliased(&self, token: Token) -> Token {
        match token.kind {
            TokenKind::Name | TokenKind::Delimiter => match self.rules.aliases.get(&token.text) {
                Some(target) => Token {
                    text: target.clone(),
                    ..token
                },
                None => token,
            },
            _ => token,
        }
    }

    /// The end of a comment that starts here, if one does.
    fn comment_at(&self, start: usize) -> Outcome<Option<CommentExtent>> {
        let text = self.source.text();
        let rest = &text[start..];
        let line = self
            .rules
            .line_comments
            .iter()
            .filter(|marker| rest.starts_with(&***marker))
            .map(|marker| (marker.len(), None));
        let block = self
            .rules
            .block_comments
            .iter()
            .filter(|(open, _)| rest.starts_with(&**open))
            .map(|(open, close)| (open.len(), Some((open, close))));
        match line.chain(block).max_by_key(|(length, _)| *length) {
            None => Ok(None),
            Some((length, None)) => {
                let end = rest
                    .find('\n')
                    .map_or(text.len(), |newline| start + newline);
                Ok(Some(CommentExtent {
                    body_start: start + length,
                    body_end: end,
                    end,
                }))
            }
            Some((length, Some((open, close)))) => self
                .block_comment_end(start + length, open, close, 1)
                .map(|end| {
                    Some(CommentExtent {
                        body_start: start + length,
                        body_end: end - close.len(),
                        end,
                    })
                })
                .ok_or_else(|| {
                    self.error(
                        "unterminated-comment",
                        format!("this comment has no closing `{close}`"),
                        start,
                        start + length,
                    )
                }),
        }
    }

    /// The end of a nesting block comment whose body starts at `position`.
    fn block_comment_end(
        &self,
        position: usize,
        open: &str,
        close: &str,
        depth: usize,
    ) -> Option<usize> {
        let rest = &self.source.text()[position..];
        let next_open = rest.find(open);
        let next_close = rest.find(close)?;
        match next_open {
            Some(opening) if opening < next_close => {
                self.block_comment_end(position + opening + open.len(), open, close, depth + 1)
            }
            _ if depth == 1 => Some(position + next_close + close.len()),
            _ => {
                self.block_comment_end(position + next_close + close.len(), open, close, depth - 1)
            }
        }
    }

    /// A declared delimiter or bracket spelling that starts here, longest first.
    fn spelling_at(&self, start: usize) -> Option<Token> {
        let rest = &self.source.text()[start..];
        let delimiters = self
            .rules
            .delimiters
            .iter()
            .map(|spelling| (spelling, TokenKind::Delimiter));
        let brackets = self.rules.brackets.iter().flat_map(|(open, close)| {
            [
                (open, TokenKind::OpenBracket),
                (close, TokenKind::CloseBracket),
            ]
        });
        delimiters
            .chain(brackets)
            .filter(|(spelling, _)| rest.starts_with(&***spelling))
            .max_by_key(|(spelling, _)| spelling.len())
            .map(|(spelling, kind)| self.simple(kind, start, start + spelling.len()))
    }

    /// Whether a declared delimiter or bracket starts at a position inside a name.  A delimiter
    /// with `_` directly on both sides stays inside the name, so `_,_` is one name.
    fn ends_name_at(&self, position: usize) -> bool {
        let text = self.source.text();
        let rest = &text[position..];
        let brackets = self
            .rules
            .brackets
            .iter()
            .flat_map(|(open, close)| [open, close])
            .any(|spelling| rest.starts_with(&**spelling));
        let delimiters = self.rules.delimiters.iter().any(|spelling| {
            rest.starts_with(&**spelling)
                && !(text[..position].ends_with('_') && rest[spelling.len()..].starts_with('_'))
        });
        brackets || delimiters
    }

    fn ends_token(&self, position: usize) -> bool {
        let text = self.source.text();
        let rest = &text[position..];
        rest.chars().next().is_none_or(|character| {
            matches!(character, ' ' | '\t' | '\n' | '\r' | '(' | ')' | '"')
                || character.is_control()
        }) || self.ends_name_at(position)
    }

    fn name_at(&self, start: usize) -> Token {
        let text = self.source.text();
        let end = text[start..]
            .char_indices()
            .skip(1)
            .map(|(offset, _)| start + offset)
            .find(|&position| self.ends_token(position))
            .unwrap_or(text.len());
        self.simple(TokenKind::Name, start, end)
    }

    fn number_at(&self, start: usize) -> Outcome<Token> {
        let text = self.source.text();
        let digits_end = |from: usize| {
            text[from..]
                .find(|character: char| !character.is_ascii_digit())
                .map_or(text.len(), |offset| from + offset)
        };
        let starts_digit =
            |position: usize| text[position..].starts_with(|c: char| c.is_ascii_digit());
        let integer_end = digits_end(start);
        let fraction_end = (text[integer_end..].starts_with('.') && starts_digit(integer_end + 1))
            .then(|| digits_end(integer_end + 1));
        let exponent_end = fraction_end.and_then(|after_fraction| {
            let rest = &text[after_fraction..];
            let sign = usize::from(rest[1.min(rest.len())..].starts_with(['+', '-']));
            (rest.starts_with(['e', 'E']) && starts_digit(after_fraction + 1 + sign))
                .then(|| digits_end(after_fraction + 1 + sign))
        });
        let end = exponent_end.or(fraction_end).unwrap_or(integer_end);
        let literal = &text[start..end];
        if !self.ends_token(end) && !self.starts_marker(end) {
            let run_end = self.name_at(start).span.end();
            return Err(self.error(
                "malformed-number",
                format!("`{}` is a malformed number literal", &text[start..run_end]),
                start,
                run_end,
            ));
        }
        let kind = match fraction_end {
            Some(_) => {
                let value: f64 = literal
                    .parse()
                    .expect("the literal matches the float grammar");
                if value.is_infinite() {
                    return Err(self.error(
                        "float-overflow",
                        format!("`{literal}` is too large for a float"),
                        start,
                        end,
                    ));
                }
                TokenKind::Float(value)
            }
            None => TokenKind::Integer(Arc::new(
                Integer::from_str(literal).expect("the literal is a run of digits"),
            )),
        };
        Ok(Token {
            kind,
            text: Symbol::from(literal),
            span: self.span(start, end),
        })
    }

    /// Whether a comment marker starts at a position, which also ends a number.
    fn starts_marker(&self, position: usize) -> bool {
        let rest = &self.source.text()[position..];
        self.rules
            .line_comments
            .iter()
            .chain(self.rules.block_comments.iter().map(|(open, _)| open))
            .any(|marker| rest.starts_with(&**marker))
    }

    fn text_at(&self, start: usize) -> Outcome<Token> {
        let text = self.source.text();
        let closing = text[start + 1..]
            .char_indices()
            .scan(false, |escaped, (offset, character)| {
                let found = (start + 1 + offset, character, *escaped);
                *escaped = !*escaped && character == '\\';
                Some(found)
            })
            .find(|&(_, character, escaped)| (character == '"' && !escaped) || character == '\n');
        match closing {
            Some((end, '"', _)) => {
                let value = decode_escapes(&text[start + 1..end], start + 1, self)?;
                Ok(Token {
                    kind: TokenKind::Text(Arc::from(value)),
                    text: Symbol::from(&text[start..=end]),
                    span: self.span(start, end + 1),
                })
            }
            Some((newline, _, _)) => Err(self.error(
                "newline-in-string",
                "a string literal cannot contain a raw newline; write \\n instead",
                start,
                newline,
            )),
            None => Err(self.error(
                "unterminated-string",
                "this string literal has no closing quotation mark",
                start,
                text.len(),
            )),
        }
    }
}

impl Lexer<'_> {
    /// The next lexeme or comment, with the offset where it starts.
    fn advance(&mut self) -> Option<Outcome<(usize, Start)>> {
        let text = self.source.text();
        let start = text[self.position..]
            .find(|character: char| character != ' ' && character != '\t')
            .map_or(text.len(), |offset| self.position + offset);
        if start >= text.len() {
            self.position = text.len();
            return None;
        }
        match self.start_at(start) {
            Ok(Start::Comment(extent)) => {
                self.position = extent.end;
                Some(Ok((start, Start::Comment(extent))))
            }
            Ok(Start::Lexeme(lexeme, end)) => {
                self.position = end;
                Some(Ok((start, Start::Lexeme(lexeme, end))))
            }
            Err(error) => {
                self.position = text.len();
                Some(Err(error))
            }
        }
    }
}

impl Iterator for Lexer<'_> {
    type Item = Outcome<Lexeme>;

    fn next(&mut self) -> Option<Self::Item> {
        match self.advance()? {
            Ok((_, Start::Comment(_))) => self.next(),
            Ok((_, Start::Lexeme(lexeme, _))) => Some(Ok(lexeme)),
            Err(error) => Some(Err(error)),
        }
    }
}

/// The comments that start between two offsets of a source file, read under fixed token
/// rules, in order.
pub fn comments(
    source: &Arc<SourceFile>,
    start: usize,
    end: usize,
    rules: &TokenRules,
) -> Outcome<Vec<Comment>> {
    let text = source.text();
    let mut lexer = Lexer::new(source, start, rules);
    std::iter::from_fn(|| lexer.advance())
        .take_while(|scanned| !matches!(scanned, Ok((offset, _)) if *offset >= end))
        .filter_map(|scanned| match scanned {
            Ok((offset, Start::Comment(extent))) => {
                let line_start = text[..offset].rfind('\n').map_or(0, |newline| newline + 1);
                let before = &text[line_start..offset];
                Some(Ok(Comment {
                    start: offset,
                    end: extent.end,
                    body: text[extent.body_start..extent.body_end].to_owned(),
                    own_line: before.trim().is_empty(),
                    column: before.chars().count(),
                }))
            }
            Ok(_) => None,
            Err(error) => Some(Err(error)),
        })
        .collect()
}

/// The tokens that start between two offsets of a source file, read under fixed token rules,
/// in order.  A token's text is its spelling after token aliases, and its span covers what the
/// source wrote.
pub fn tokens(
    source: &Arc<SourceFile>,
    start: usize,
    end: usize,
    rules: &TokenRules,
) -> Outcome<Vec<Token>> {
    let mut lexer = Lexer::new(source, start, rules);
    std::iter::from_fn(|| lexer.advance())
        .take_while(|scanned| !matches!(scanned, Ok((offset, _)) if *offset >= end))
        .filter_map(|scanned| match scanned {
            Ok((_, Start::Lexeme(Lexeme::Token(token), _))) => Some(Ok(token)),
            Ok(_) => None,
            Err(error) => Some(Err(error)),
        })
        .collect()
}

/// Decodes the escapes of a string literal's contents, which start at `base` in the file.
fn decode_escapes(contents: &str, base: usize, lexer: &Lexer<'_>) -> Outcome<String> {
    let mut characters = contents.char_indices().peekable();
    std::iter::from_fn(|| {
        characters
            .next()
            .map(|(offset, character)| match character {
                '\\' => decode_escape(&mut characters, base + offset, lexer),
                control if control.is_control() && control != '\t' => Err(lexer.error(
                    "control-character",
                    format!(
                        "the control character U+{:04X} must be written as an escape",
                        control as u32
                    ),
                    base + offset,
                    base + offset + control.len_utf8(),
                )),
                other => Ok(other),
            })
    })
    .collect()
}

fn decode_escape(
    characters: &mut std::iter::Peekable<std::str::CharIndices<'_>>,
    position: usize,
    lexer: &Lexer<'_>,
) -> Outcome<char> {
    let invalid = |end: usize| {
        lexer.error(
            "invalid-escape",
            "this escape is not one of \\\", \\\\, \\n, \\t or \\u{...}",
            position,
            end,
        )
    };
    match characters.next() {
        Some((_, '"')) => Ok('"'),
        Some((_, '\\')) => Ok('\\'),
        Some((_, 'n')) => Ok('\n'),
        Some((_, 't')) => Ok('\t'),
        Some((_, 'u')) => {
            if characters
                .next_if(|&(_, character)| character == '{')
                .is_none()
            {
                return Err(invalid(position + 2));
            }
            let digits: String = std::iter::from_fn(|| {
                characters
                    .next_if(|&(_, character)| character.is_ascii_hexdigit())
                    .map(|(_, character)| character)
            })
            .collect();
            let closed = characters
                .next_if(|&(_, character)| character == '}')
                .is_some();
            let end = position + 3 + digits.len() + usize::from(closed);
            (closed && (1..=6).contains(&digits.len()))
                .then(|| u32::from_str_radix(&digits, 16).ok())
                .flatten()
                .and_then(char::from_u32)
                .ok_or_else(|| invalid(end))
        }
        Some((_, other)) => Err(invalid(position + 1 + other.len_utf8())),
        None => Err(invalid(position + 1)),
    }
}
