// SPDX-FileCopyrightText: 2026 Yiyu Zhou <yiyu@yiyuzhou.io>
//
// SPDX-License-Identifier: LGPL-3.0-or-later

//! Integers of any size and floats.  An integer that fits in 63 bits is a small integer word,
//! and any other is a big integer object, so every integer has one representation.  The
//! operations consume their arguments, and the equality tests that patterns use borrow them.

use std::ffi::c_char;

use num_bigint::BigInt;
use num_integer::Integer as _;
use num_traits::{FromPrimitive, ToPrimitive, Zero};

use crate::{
    Big, Float, Header, View, Word, c_text, fail, kind, memory::release, object, text::text_word,
    view,
};

const SMALL_MINIMUM: i64 = -(1 << 62);
const SMALL_MAXIMUM: i64 = (1 << 62) - 1;

/// A small integer word.  The value must lie in 63 bits.
pub(crate) fn small(value: i64) -> Word {
    ((value as u64) << 1) | 1
}

/// The word of an integer, small when it fits.
pub(crate) fn integer_word(value: BigInt) -> Word {
    match value.to_i64() {
        Some(small_value) if (SMALL_MINIMUM..=SMALL_MAXIMUM).contains(&small_value) => {
            small(small_value)
        }
        _ => object(
            Big {
                header: Header::new(kind::BIG, 0),
                value: Box::into_raw(Box::new(value)),
            },
            &[],
        ),
    }
}

/// The value of an integer word.
pub(crate) fn integer(word: Word) -> BigInt {
    match view(word) {
        View::Integer(value) => BigInt::from(value),
        View::Big(value) => value.clone(),
        _ => fail("a value that is not an integer where one was needed"),
    }
}

fn float(word: Word) -> f64 {
    match view(word) {
        View::Float(value) => value,
        _ => fail("a value that is not a float where one was needed"),
    }
}

/// The word of a float.
#[unsafe(no_mangle)]
pub extern "C" fn ml_float(value: f64) -> Word {
    object(
        Float {
            header: Header::new(kind::FLOAT, 0),
            value,
        },
        &[],
    )
}

/// An integer literal too large for a small integer, written in decimal.
#[unsafe(no_mangle)]
pub unsafe extern "C" fn ml_integer_parse(digits: *const c_char) -> Word {
    // SAFETY: generated literals are NUL-terminated ASCII constants
    let text = unsafe { c_text(digits) };
    integer_word(
        text.parse::<BigInt>()
            .unwrap_or_else(|_| fail("a malformed integer literal")),
    )
}

/// Two integers combined, small ones without allocating when the result fits.
fn arithmetic(
    left: Word,
    right: Word,
    small_operation: fn(i64, i64) -> Option<i64>,
    big_operation: fn(&BigInt, &BigInt) -> BigInt,
) -> Word {
    let result = match (view(left), view(right)) {
        (View::Integer(a), View::Integer(b)) => match small_operation(a, b) {
            Some(result) if (SMALL_MINIMUM..=SMALL_MAXIMUM).contains(&result) => small(result),
            _ => integer_word(big_operation(&BigInt::from(a), &BigInt::from(b))),
        },
        _ => integer_word(big_operation(&integer(left), &integer(right))),
    };
    release(left);
    release(right);
    result
}

/// A float operation's result, consuming its operands.
fn floating(left: Word, right: Word, operation: fn(f64, f64) -> f64) -> Word {
    let result = ml_float(operation(float(left), float(right)));
    release(left);
    release(right);
    result
}

/// A unary operation's result, consuming its operand.
fn consuming(value: Word, operation: impl FnOnce(Word) -> Word) -> Word {
    let result = operation(value);
    release(value);
    result
}

fn nonzero(divisor: Word) {
    if integer(divisor).is_zero() {
        fail("division by zero");
    }
}

#[unsafe(no_mangle)]
pub extern "C" fn ml_integer_add(left: Word, right: Word) -> Word {
    arithmetic(left, right, i64::checked_add, |a, b| a + b)
}

#[unsafe(no_mangle)]
pub extern "C" fn ml_integer_subtract(left: Word, right: Word) -> Word {
    arithmetic(left, right, i64::checked_sub, |a, b| a - b)
}

#[unsafe(no_mangle)]
pub extern "C" fn ml_integer_multiply(left: Word, right: Word) -> Word {
    arithmetic(left, right, i64::checked_mul, |a, b| a * b)
}

/// Division that rounds toward zero, as the interpreter's does.
#[unsafe(no_mangle)]
pub extern "C" fn ml_integer_divide(left: Word, right: Word) -> Word {
    nonzero(right);
    arithmetic(left, right, i64::checked_div, |a, b| a / b)
}

/// The remainder of division that rounds toward zero, with the sign of the dividend.
#[unsafe(no_mangle)]
pub extern "C" fn ml_integer_remainder(left: Word, right: Word) -> Word {
    nonzero(right);
    arithmetic(left, right, i64::checked_rem, |a, b| {
        let (_, remainder) = a.div_rem(b);
        remainder
    })
}

#[unsafe(no_mangle)]
pub extern "C" fn ml_integer_to_string(value: Word) -> Word {
    consuming(value, |value| text_word(integer(value).to_string()))
}

/// Whether two integers are equal, as 1 or 0, for literal patterns.
#[unsafe(no_mangle)]
pub extern "C" fn ml_integer_equal(left: Word, right: Word) -> u64 {
    u64::from(left == right || integer(left) == integer(right))
}

#[unsafe(no_mangle)]
pub extern "C" fn ml_float_add(left: Word, right: Word) -> Word {
    floating(left, right, |a, b| a + b)
}

#[unsafe(no_mangle)]
pub extern "C" fn ml_float_subtract(left: Word, right: Word) -> Word {
    floating(left, right, |a, b| a - b)
}

#[unsafe(no_mangle)]
pub extern "C" fn ml_float_multiply(left: Word, right: Word) -> Word {
    floating(left, right, |a, b| a * b)
}

#[unsafe(no_mangle)]
pub extern "C" fn ml_float_divide(left: Word, right: Word) -> Word {
    floating(left, right, |a, b| a / b)
}

#[unsafe(no_mangle)]
pub extern "C" fn ml_float_square_root(value: Word) -> Word {
    consuming(value, |value| ml_float(float(value).sqrt()))
}

#[unsafe(no_mangle)]
pub extern "C" fn ml_float_from_integer(value: Word) -> Word {
    consuming(value, |value| {
        ml_float(integer(value).to_f64().unwrap_or(f64::NAN))
    })
}

/// The integer part of a float, which an infinity or a NaN does not have.
#[unsafe(no_mangle)]
pub extern "C" fn ml_float_truncate(word: Word) -> Word {
    let value = float(word);
    release(word);
    match BigInt::from_f64(value.trunc()) {
        Some(truncated) if value.is_finite() => integer_word(truncated),
        _ => fail(&format!(
            "{} has no integer part",
            crate::text::float_literal(value)
        )),
    }
}

#[unsafe(no_mangle)]
pub extern "C" fn ml_float_to_string(value: Word) -> Word {
    consuming(value, |value| {
        text_word(crate::text::float_literal(float(value)))
    })
}

/// Whether two floats are equal, as 1 or 0, for literal patterns.
#[unsafe(no_mangle)]
pub extern "C" fn ml_float_equal(left: Word, right: Word) -> u64 {
    u64::from(float(left) == float(right))
}
