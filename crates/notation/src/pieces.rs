// SPDX-FileCopyrightText: 2026 Yiyu Zhou <yiyu@yiyuzhou.io>
//
// SPDX-License-Identifier: GPL-3.0-or-later

//! The piece notation of `%syntax`.  The kernel reads pieces from their spelling with a fixed
//! grammar, so the token rules in scope never change what a piece means:
//!
//! ```text
//! piece     = literal | hole | group [ suffix ]
//! hole      = holeName ":" kind | category [ suffix ]
//! kind      = category [ suffix ] | group [ suffix ] | separated
//! separated = "separated" "(" category "," string ")"
//! suffix    = "+" | "*" | "?"
//! ```

use std::sync::Arc;

use meta_lisp_diagnostics::{Diagnostic, Outcome};
use meta_lisp_tree::{Piece, Repeat, Symbol, Syntax, SyntaxKind};

fn error(message: impl Into<String>, at: &Syntax) -> Box<Diagnostic> {
    Box::new(Diagnostic::error("malformed-piece", message).at_optional(at.span.clone()))
}

fn suffix_of(item: Option<&Syntax>) -> Option<Repeat> {
    match item.and_then(Syntax::as_name).map(|name| &**name) {
        Some("+") => Some(Repeat::OneOrMore),
        Some("*") => Some(Repeat::ZeroOrMore),
        Some("?") => Some(Repeat::Optional),
        _ => None,
    }
}

/// A category spelling with an optional suffix, such as `pattern+`.
fn category_with_suffix(spelling: &str) -> (Symbol, Repeat) {
    match spelling.char_indices().last() {
        Some((index, '+')) if index > 0 => (Symbol::from(&spelling[..index]), Repeat::OneOrMore),
        Some((index, '*')) if index > 0 => (Symbol::from(&spelling[..index]), Repeat::ZeroOrMore),
        Some((index, '?')) if index > 0 => (Symbol::from(&spelling[..index]), Repeat::Optional),
        _ => (Symbol::from(spelling), Repeat::One),
    }
}

/// Reads the pieces of a syntax rule.
pub fn parse_pieces(items: &[Syntax]) -> Outcome<Vec<Piece>> {
    match items.split_first() {
        None => Ok(Vec::new()),
        Some((first, rest)) => {
            let (piece, consumed) = parse_piece(first, rest)?;
            let tail = parse_pieces(&rest[consumed..])?;
            Ok(std::iter::once(piece).chain(tail).collect())
        }
    }
}

/// One piece and the number of following items it consumed.
fn parse_piece(item: &Syntax, rest: &[Syntax]) -> Outcome<(Piece, usize)> {
    match &item.kind {
        SyntaxKind::Text(text) => Ok((Piece::Literal(Symbol::from(&**text)), 0)),
        SyntaxKind::Group(inner) => {
            let suffix = suffix_of(rest.first());
            Ok((
                Piece::Group {
                    name: None,
                    alternatives: alternatives(inner)?,
                    repeat: suffix.unwrap_or(Repeat::One),
                },
                usize::from(suffix.is_some()),
            ))
        }
        SyntaxKind::Name(name) => parse_named(name, item, rest),
        _ => Err(error("a piece is a string, a hole or a group", item)),
    }
}

fn parse_named(name: &Symbol, item: &Syntax, rest: &[Syntax]) -> Outcome<(Piece, usize)> {
    if suffix_of(Some(item)).is_some() {
        return Err(error(format!("`{name}` must follow a group"), item));
    }
    match name.split_once(':') {
        Some((hole, "")) => match rest.first().map(|next| &next.kind) {
            Some(SyntaxKind::Group(inner)) => {
                let suffix = suffix_of(rest.get(1));
                Ok((
                    Piece::Group {
                        name: Some(Symbol::from(hole)),
                        alternatives: alternatives(inner)?,
                        repeat: suffix.unwrap_or(Repeat::One),
                    },
                    1 + usize::from(suffix.is_some()),
                ))
            }
            _ => Err(error(
                format!("the hole `{hole}:` needs a category or a group"),
                item,
            )),
        },
        Some((hole, "separated")) => match rest.first() {
            Some(
                group @ Syntax {
                    kind: SyntaxKind::Group(inner),
                    ..
                },
            ) => Ok((separated(Symbol::from(hole), inner, group)?, 1)),
            _ => Err(error("`separated` needs `(category, \"separator\")`", item)),
        },
        Some((hole, kind)) => {
            let (category, repeat) = category_with_suffix(kind);
            Ok((
                Piece::Hole {
                    name: Symbol::from(hole),
                    category,
                    repeat,
                },
                0,
            ))
        }
        None => {
            let (category, repeat) = category_with_suffix(name);
            Ok((
                Piece::Hole {
                    name: category.clone(),
                    category,
                    repeat,
                },
                0,
            ))
        }
    }
}

fn separated(name: Symbol, inner: &[Syntax], group: &Syntax) -> Outcome<Piece> {
    let category = inner
        .iter()
        .find_map(Syntax::as_name)
        .map(|category| Symbol::from(category.trim_end_matches(',')))
        .filter(|category| !category.is_empty() && &**category != ",");
    let separator = inner.iter().find_map(|item| match &item.kind {
        SyntaxKind::Text(text) => Some(Symbol::from(&**text)),
        _ => None,
    });
    match (category, separator) {
        (Some(category), Some(separator)) => Ok(Piece::Separated {
            name,
            category,
            separator,
        }),
        _ => Err(error(
            "`separated` needs `(category, \"separator\")`",
            group,
        )),
    }
}

/// The alternatives of a group, separated by `|`.
fn alternatives(items: &[Syntax]) -> Outcome<Arc<[Arc<[Piece]>]>> {
    items
        .split(|item| item.is_name("|"))
        .map(|alternative| parse_pieces(alternative).map(Arc::from))
        .collect()
}

#[cfg(test)]
mod tests {
    use meta_lisp_tree::ScopeSet;

    use super::*;

    fn name(text: &str) -> Syntax {
        Syntax::name(text, None, ScopeSet::empty())
    }

    fn text(value: &str) -> Syntax {
        Syntax::new(SyntaxKind::Text(Arc::from(value)), None, ScopeSet::empty())
    }

    #[test]
    fn pieces_of_the_syntax_rule() {
        let items = [
            text("syntax"),
            name("category:name"),
            Syntax::group([text("level"), name("level:integer")], None),
            name("?"),
            name("pieces:group+"),
            text("="),
            name("template:block"),
        ];
        let pieces = parse_pieces(&items).expect("pieces read");
        assert_eq!(pieces.len(), 6);
        assert!(matches!(
            &pieces[2],
            Piece::Group {
                name: None,
                repeat: Repeat::Optional,
                ..
            }
        ));
        assert!(matches!(
            &pieces[3],
            Piece::Hole {
                repeat: Repeat::OneOrMore,
                ..
            }
        ));
    }

    #[test]
    fn named_groups_alternatives_and_separated() {
        let items = [
            name("clauses:"),
            Syntax::group(
                [
                    text("|"),
                    name("patterns:pattern+"),
                    text("=>"),
                    name("body:block"),
                ],
                None,
            ),
            name("+"),
            Syntax::group([text("lambda"), name("|"), text("λ")], None),
            name("elements:separated"),
            Syntax::group([name("expression"), name(","), text(",")], None),
        ];
        let pieces = parse_pieces(&items).expect("pieces read");
        assert!(matches!(
            &pieces[0],
            Piece::Group {
                name: Some(_),
                repeat: Repeat::OneOrMore,
                ..
            }
        ));
        assert!(matches!(&pieces[1], Piece::Group { alternatives, .. } if alternatives.len() == 2));
        assert!(matches!(&pieces[2], Piece::Separated { separator, .. } if &**separator == ","));
    }
}
