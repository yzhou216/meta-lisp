// SPDX-FileCopyrightText: 2026 Yiyu Zhou <yiyu@yiyuzhou.io>
//
// SPDX-License-Identifier: GPL-3.0-or-later

//! Standard-surface text for a syntax tree, as `Syntax.render` gives it to macros.  Operators
//! are written in their mixfix form, and an operator in the open first or last hole of another
//! operator is parenthesized, so the text reads back as the same tree whatever the fixities in
//! scope are.  Kernel lists, records and projections are written the way the standard surface
//! writes them.

use crate::{MixfixElement, Syntax, SyntaxKind, float_literal, mixfix_elements, text_literal};

/// Where a rendered tree stands, which decides whether it needs parentheses.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
enum Place {
    /// Delimited on both sides, as the whole text or an element of a list is
    Delimited,
    /// The open first or last hole of an operator
    Operand,
    /// An argument of an application
    Argument,
}

fn wrapped(text: String, needs: bool) -> String {
    if needs { format!("({text})") } else { text }
}

fn joined(items: impl IntoIterator<Item = String>, separator: &str) -> String {
    items.into_iter().collect::<Vec<_>>().join(separator)
}

/// A tree as standard-surface text.
pub fn render(syntax: &Syntax) -> String {
    rendered(syntax, Place::Delimited)
}

fn rendered(syntax: &Syntax, place: Place) -> String {
    match &syntax.kind {
        SyntaxKind::Name(name) => name.to_string(),
        SyntaxKind::Integer(value) => value.to_string(),
        SyntaxKind::Float(value) => float_literal(*value),
        SyntaxKind::Text(text) => text_literal(text),
        SyntaxKind::Block(_) => syntax
            .span
            .as_ref()
            .map_or_else(|| "...".to_owned(), |span| span.text().trim().to_owned()),
        SyntaxKind::Group(items) => match items.as_ref() {
            [] => "()".to_owned(),
            [single] => rendered(single, place),
            [head, elements @ ..] if head.is_name("%list") => format!(
                "[{}]",
                joined(
                    elements
                        .iter()
                        .map(|element| rendered(element, Place::Delimited)),
                    ", "
                )
            ),
            [head, fields @ ..] if head.is_name("%record") => {
                let fields = fields.iter().map(|field| match field.as_group() {
                    Some([label, value]) => format!(
                        "{} = {}",
                        rendered(label, Place::Delimited),
                        rendered(value, Place::Delimited)
                    ),
                    _ => rendered(field, Place::Delimited),
                });
                match joined(fields, ", ") {
                    fields if fields.is_empty() => "{}".to_owned(),
                    fields => format!("{{ {fields} }}"),
                }
            }
            [head, record, field] if head.is_name("%field") => format!(
                "{}.{}",
                rendered(record, Place::Argument),
                rendered(field, Place::Delimited)
            ),
            [head, operands @ ..] => match head.as_name().and_then(|name| mixfix_elements(name)) {
                Some(elements)
                    if elements
                        .iter()
                        .filter(|element| matches!(element, MixfixElement::Hole))
                        .count()
                        == operands.len() =>
                {
                    let text = mixfix(&elements, operands);
                    let pair = head.is_name("_,_");
                    wrapped(text, pair || place != Place::Delimited)
                }
                _ => wrapped(
                    joined(
                        std::iter::once(rendered(head, Place::Argument)).chain(
                            operands
                                .iter()
                                .map(|operand| rendered(operand, Place::Argument)),
                        ),
                        " ",
                    ),
                    place == Place::Argument,
                ),
            },
        },
    }
}

/// An operator applied in its mixfix form.  The first and last holes are open to the operators
/// around them, and a hole between two parts is delimited by them.
fn mixfix(elements: &[MixfixElement], operands: &[Syntax]) -> String {
    let last = elements.len().saturating_sub(1);
    elements
        .iter()
        .enumerate()
        .scan(operands.iter(), |operands, (index, element)| {
            Some(match element {
                MixfixElement::Part(part) => (&**part == ",", part.to_string()),
                MixfixElement::Hole => {
                    let place = if index == 0 || index == last {
                        Place::Operand
                    } else {
                        Place::Delimited
                    };
                    (
                        false,
                        operands
                            .next()
                            .map(|operand| rendered(operand, place))
                            .unwrap_or_default(),
                    )
                }
            })
        })
        .enumerate()
        .fold(String::new(), |text, (index, (attached, word))| {
            match (index, attached) {
                (0, _) | (_, true) => text + &word,
                _ => text + " " + &word,
            }
        })
}
