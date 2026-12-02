// SPDX-FileCopyrightText: 2026 Yiyu Zhou <yiyu@yiyuzhou.io>
//
// SPDX-License-Identifier: LGPL-3.0-or-later

//! Strings, which are UTF-8 and counted in Unicode scalar values, as in the interpreter.  The
//! operations consume their arguments, and the equality test that patterns use borrows them.

use crate::{
    Header, Text, View, Word, fail, kind,
    memory::release,
    numbers::{integer, small},
    object, view,
};

/// The word of a string.
pub(crate) fn text_word(text: String) -> Word {
    object(
        Text {
            header: Header::new(kind::TEXT, 0),
            text: Box::into_raw(text.into_boxed_str()),
        },
        &[],
    )
}

pub(crate) fn text(word: Word) -> &'static str {
    match view(word) {
        View::Text(text) => text,
        _ => fail("a value that is not a string where one was needed"),
    }
}

/// A string literal from generated constant data.
#[unsafe(no_mangle)]
pub unsafe extern "C" fn ml_text(bytes: *const u8, length: u64) -> Word {
    // SAFETY: generated code passes a constant of `length` bytes of UTF-8
    let slice = unsafe { std::slice::from_raw_parts(bytes, length as usize) };
    text_word(
        std::str::from_utf8(slice)
            .unwrap_or_else(|_| fail("a string literal that is not UTF-8"))
            .to_owned(),
    )
}

#[unsafe(no_mangle)]
pub extern "C" fn ml_string_append(left: Word, right: Word) -> Word {
    let result = text_word(format!("{}{}", text(left), text(right)));
    release(left);
    release(right);
    result
}

#[unsafe(no_mangle)]
pub extern "C" fn ml_string_length(value: Word) -> Word {
    let length = small(text(value).chars().count() as i64);
    release(value);
    length
}

/// The byte offset of a character position, which may be the end of the string.
fn byte_index(value: &str, position: Word) -> usize {
    let count = value.chars().count();
    let position = integer(position);
    position
        .to_string()
        .parse::<usize>()
        .ok()
        .filter(|&index| index <= count)
        .map(|index| {
            value
                .char_indices()
                .map(|(byte, _)| byte)
                .chain([value.len()])
                .nth(index)
                .unwrap_or(value.len())
        })
        .unwrap_or_else(|| {
            fail(&format!(
                "the index {position} is outside a string of length {count}"
            ))
        })
}

#[unsafe(no_mangle)]
pub extern "C" fn ml_string_slice(value: Word, start: Word, end: Word) -> Word {
    let whole = text(value);
    let from = byte_index(whole, start);
    let to = byte_index(whole, end);
    if from > to {
        fail(&format!(
            "a slice cannot start at {} and end at {}",
            integer(start),
            integer(end)
        ));
    }
    let result = text_word(whole[from..to].to_owned());
    release(value);
    release(start);
    release(end);
    result
}

/// Whether two strings are equal, as 1 or 0, for literal patterns.
#[unsafe(no_mangle)]
pub extern "C" fn ml_text_equal(left: Word, right: Word) -> u64 {
    u64::from(text(left) == text(right))
}

/// A float in literal notation, always with a point, as the interpreter prints it.
pub(crate) fn float_literal(value: f64) -> String {
    let shortest = format!("{value:?}");
    match shortest.split_once('e') {
        Some((mantissa, exponent)) if !mantissa.contains('.') => {
            format!("{mantissa}.0e{exponent}")
        }
        _ => shortest,
    }
}

/// A string in literal notation, with the escapes that the reader accepts.
pub(crate) fn text_literal(value: &str) -> String {
    let escaped: String = value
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
