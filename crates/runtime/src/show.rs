// SPDX-FileCopyrightText: 2026 Yiyu Zhou <yiyu@yiyuzhou.io>
//
// SPDX-License-Identifier: LGPL-3.0-or-later

//! Values in the standard surface's literal notation, exactly as the interpreter's `%show` and
//! `mlisp run` print them.

use crate::{
    Descriptor, View, Word, c_text, constructor_name,
    numbers::integer,
    text::{float_literal, text_literal, text_word},
    view,
};

/// Whether a descriptor is the kernel's constructor of that name.  Only the kernel's
/// constructors have names that start with `%`, so the name identifies them.
fn is_kernel(descriptor: &Descriptor, name: &str) -> bool {
    constructor_name(descriptor) == name
}

/// The elements of a value that is a list.
fn list_elements(value: Word) -> Option<Vec<Word>> {
    let cells = std::iter::successors(Some(value), |cell| match view(*cell) {
        View::Constructed(descriptor, [_, rest]) if is_kernel(descriptor, "%cons") => Some(*rest),
        _ => None,
    })
    .collect::<Vec<_>>();
    match cells.last().map(|last| view(*last)) {
        Some(View::Constructed(descriptor, _)) if is_kernel(descriptor, "%nil") => Some(
            cells[..cells.len() - 1]
                .iter()
                .map(|cell| match view(*cell) {
                    View::Constructed(_, [head, _]) => *head,
                    _ => *cell,
                })
                .collect(),
        ),
        _ => None,
    }
}

/// The holes and parts of a mixfix name, as the notation reads it.
fn mixfix_parts(spelling: &str) -> Option<Vec<Option<&str>>> {
    let pieces: Vec<&str> = spelling.split('_').collect();
    let has_hole = pieces.len() > 1;
    let inner_empty = pieces.len() > 2
        && pieces[1..pieces.len() - 1]
            .iter()
            .any(|piece| piece.is_empty());
    let elements: Vec<Option<&str>> = pieces
        .iter()
        .enumerate()
        .flat_map(|(index, piece)| {
            let hole = (index > 0).then_some(None);
            let part = (!piece.is_empty()).then_some(Some(*piece));
            hole.into_iter().chain(part)
        })
        .collect();
    let has_part = elements.iter().any(Option::is_some);
    (has_hole && has_part && !inner_empty).then_some(elements)
}

/// Whether a value needs parentheses as a constructor's argument.
fn needs_parentheses(value: Word) -> bool {
    match view(value) {
        View::Constructed(descriptor, fields) => {
            !fields.is_empty()
                && list_elements(value).is_none()
                && constructor_name(descriptor) != "_,_"
        }
        View::Integer(small) => small < 0,
        View::Big(big) => big.sign() == num_bigint::Sign::Minus,
        View::Float(float) => float.is_sign_negative(),
        _ => false,
    }
}

fn show_constructed(descriptor: &Descriptor, fields: &[Word]) -> String {
    let argument = |value: Word| {
        if needs_parentheses(value) {
            format!("({})", show(value))
        } else {
            show(value)
        }
    };
    let name = constructor_name(descriptor);
    match mixfix_parts(name) {
        Some(_) if name == "_,_" && fields.len() == 2 => {
            format!("({}, {})", show(fields[0]), show(fields[1]))
        }
        Some(parts) if parts.iter().filter(|part| part.is_none()).count() == fields.len() => {
            let mut remaining = fields.iter();
            parts
                .iter()
                .map(|part| match part {
                    None => remaining
                        .next()
                        .map(|value| argument(*value))
                        .unwrap_or_default(),
                    Some(part) => (*part).to_owned(),
                })
                .collect::<Vec<_>>()
                .join(" ")
        }
        _ => std::iter::once(name.to_owned())
            .chain(fields.iter().map(|value| argument(*value)))
            .collect::<Vec<_>>()
            .join(" "),
    }
}

/// A value in literal notation.
pub(crate) fn show(value: Word) -> String {
    match view(value) {
        View::Integer(small) => small.to_string(),
        View::Big(_) => integer(value).to_string(),
        View::Float(float) => float_literal(float),
        View::Text(text) => text_literal(text),
        View::Record([], _) => "{}".to_owned(),
        View::Record(labels, values) => format!(
            "{{ {} }}",
            labels
                .iter()
                .zip(values)
                .map(|(label, value)| {
                    // SAFETY: shapes hold NUL-terminated UTF-8 labels from generated data
                    let label = unsafe { c_text(*label) };
                    format!("{label} = {}", show(*value))
                })
                .collect::<Vec<_>>()
                .join(", ")
        ),
        View::Closure { .. } | View::Partial { .. } => "<function>".to_owned(),
        View::Thunk {
            state,
            value: inner,
            ..
        } => {
            if state == 2 {
                show(inner)
            } else {
                "<thunk>".to_owned()
            }
        }
        View::Environment(_) => "<environment>".to_owned(),
        View::Constructed(descriptor, fields) => match list_elements(value) {
            Some(elements) => format!(
                "[{}]",
                elements
                    .into_iter()
                    .map(show)
                    .collect::<Vec<_>>()
                    .join(", ")
            ),
            None => show_constructed(descriptor, fields),
        },
    }
}

/// `%show`: a value in literal notation, as a string, consuming the value.
#[unsafe(no_mangle)]
pub extern "C" fn ml_show(value: Word) -> Word {
    let shown = text_word(show(value));
    crate::memory::release(value);
    shown
}
