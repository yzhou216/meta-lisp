// SPDX-FileCopyrightText: 2026 Yiyu Zhou <yiyu@yiyuzhou.io>
//
// SPDX-License-Identifier: GPL-3.0-or-later

//! The kernel's primitive functions.  Every one is pure; the ones that can fail abort.

use std::{cmp::Ordering, sync::Arc};

use malachite::{
    Integer,
    base::{
        num::{basic::traits::Zero, conversion::traits::RoundingFrom},
        rounding_modes::RoundingMode,
    },
};
use meta_lisp_kernel::Primitive;
use meta_lisp_tree::float_literal;

use crate::value::{Value, compare, show};

/// Why a primitive could not produce a value.
pub(crate) enum Failure {
    /// The program asked for something that has no value, such as a division by zero
    Abort(String),
    /// The arguments have the wrong types, which the type checker rules out
    Type(String),
}

fn integer(value: &Value) -> Result<&Arc<Integer>, Failure> {
    match value {
        Value::Integer(integer) => Ok(integer),
        other => Err(Failure::Type(format!(
            "expected an integer, found {}",
            show(other)
        ))),
    }
}

fn float(value: &Value) -> Result<f64, Failure> {
    match value {
        Value::Float(float) => Ok(*float),
        other => Err(Failure::Type(format!(
            "expected a float, found {}",
            show(other)
        ))),
    }
}

fn text(value: &Value) -> Result<&Arc<str>, Failure> {
    match value {
        Value::Text(text) => Ok(text),
        other => Err(Failure::Type(format!(
            "expected a string, found {}",
            show(other)
        ))),
    }
}

fn integer_value(integer: Integer) -> Value {
    Value::Integer(Arc::new(integer))
}

fn nonzero(divisor: &Integer) -> Result<(), Failure> {
    if *divisor == Integer::ZERO {
        Err(Failure::Abort("division by zero".to_owned()))
    } else {
        Ok(())
    }
}

/// The index of a character position in a string, counted in Unicode scalar values.
fn byte_index(text: &str, position: &Integer) -> Result<usize, Failure> {
    let count = text.chars().count();
    usize::try_from(position)
        .ok()
        .filter(|&index| index <= count)
        .map(|index| {
            text.char_indices()
                .map(|(byte, _)| byte)
                .chain([text.len()])
                .nth(index)
                .unwrap_or(text.len())
        })
        .ok_or_else(|| {
            Failure::Abort(format!(
                "the index {position} is outside a string of length {count}"
            ))
        })
}

pub(crate) fn apply(primitive: Primitive, arguments: &[Value]) -> Result<Value, Failure> {
    match (primitive, arguments) {
        (Primitive::IntegerAdd, [a, b]) => Ok(integer_value(&**integer(a)? + &**integer(b)?)),
        (Primitive::IntegerSubtract, [a, b]) => Ok(integer_value(&**integer(a)? - &**integer(b)?)),
        (Primitive::IntegerMultiply, [a, b]) => Ok(integer_value(&**integer(a)? * &**integer(b)?)),
        (Primitive::IntegerDivide, [a, b]) => {
            let divisor = integer(b)?;
            nonzero(divisor)?;
            Ok(integer_value(&**integer(a)? / &**divisor))
        }
        (Primitive::IntegerRemainder, [a, b]) => {
            let divisor = integer(b)?;
            nonzero(divisor)?;
            Ok(integer_value(&**integer(a)? % &**divisor))
        }
        (Primitive::IntegerToString, [a]) => Ok(Value::Text(Arc::from(integer(a)?.to_string()))),
        (Primitive::FloatAdd, [a, b]) => Ok(Value::Float(float(a)? + float(b)?)),
        (Primitive::FloatSubtract, [a, b]) => Ok(Value::Float(float(a)? - float(b)?)),
        (Primitive::FloatMultiply, [a, b]) => Ok(Value::Float(float(a)? * float(b)?)),
        (Primitive::FloatDivide, [a, b]) => Ok(Value::Float(float(a)? / float(b)?)),
        (Primitive::FloatSquareRoot, [a]) => Ok(Value::Float(float(a)?.sqrt())),
        (Primitive::FloatFromInteger, [a]) => {
            let (value, _) = f64::rounding_from(&**integer(a)?, RoundingMode::Nearest);
            Ok(Value::Float(value))
        }
        (Primitive::FloatTruncate, [a]) => {
            let value = float(a)?;
            if value.is_finite() {
                let (truncated, _) = Integer::rounding_from(value, RoundingMode::Down);
                Ok(integer_value(truncated))
            } else {
                Err(Failure::Abort(format!(
                    "{} has no integer part",
                    float_literal(value)
                )))
            }
        }
        (Primitive::FloatToString, [a]) => Ok(Value::Text(Arc::from(float_literal(float(a)?)))),
        (Primitive::StringAppend, [a, b]) => {
            Ok(Value::Text(Arc::from(format!("{}{}", text(a)?, text(b)?))))
        }
        (Primitive::StringLength, [a]) => {
            Ok(integer_value(Integer::from(text(a)?.chars().count())))
        }
        (Primitive::StringSlice, [a, start, end]) => {
            let value = text(a)?;
            let from = byte_index(value, integer(start)?)?;
            let to = byte_index(value, integer(end)?)?;
            if from > to {
                return Err(Failure::Abort(format!(
                    "a slice cannot start at {} and end at {}",
                    integer(start)?,
                    integer(end)?
                )));
            }
            Ok(Value::Text(Arc::from(&value[from..to])))
        }
        (Primitive::Equal, [a, b]) => compare(a, b)
            .map(|ordering| integer_value(Integer::from(i32::from(ordering == Ordering::Equal))))
            .map_err(Failure::Type),
        (Primitive::Compare, [a, b]) => compare(a, b)
            .map(|ordering| {
                integer_value(Integer::from(match ordering {
                    Ordering::Less => -1,
                    Ordering::Equal => 0,
                    Ordering::Greater => 1,
                }))
            })
            .map_err(Failure::Type),
        (Primitive::Show, [a]) => Ok(Value::Text(Arc::from(show(a)))),
        (Primitive::Abort, [message]) => Err(Failure::Abort(text(message)?.to_string())),
        (Primitive::Introduce, [Value::Syntax(context), Value::Syntax(tree)]) => {
            Ok(Value::Syntax(tree.rescoped(&context.scopes)))
        }
        (Primitive::Render, [Value::Syntax(tree)]) => {
            Ok(Value::Text(Arc::from(meta_lisp_tree::render(tree))))
        }
        (Primitive::Location, [Value::Syntax(tree)]) => match &tree.span {
            Some(span) => {
                let location = span.location();
                Ok(Value::Text(Arc::from(format!(
                    "{}:{}:{}",
                    span.source().path(),
                    location.line,
                    location.column
                ))))
            }
            None => Err(Failure::Abort(format!(
                "`{tree}` was built by a macro, so it has no place in the source"
            ))),
        },
        (primitive, arguments) => Err(Failure::Type(format!(
            "`{}` takes {} arguments, not {}",
            primitive.name(),
            primitive.arity(),
            arguments.len()
        ))),
    }
}
