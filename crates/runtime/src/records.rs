// SPDX-FileCopyrightText: 2026 Yiyu Zhou <yiyu@yiyuzhou.io>
//
// SPDX-License-Identifier: LGPL-3.0-or-later

//! Records.  A record points to its shape, the sorted list of its labels, which generated code
//! emits as constant data, and holds one value for each label in that order.  The operations
//! consume the record and the values they are given.

use std::ffi::c_char;

use crate::{
    Header, Record, Shape, View, Word, arguments, c_text, fail, kind,
    memory::{duplicate, release},
    object, view,
};

/// A record of a shape and its values, in the shape's order.
#[unsafe(no_mangle)]
pub unsafe extern "C" fn ml_record(shape: *const Shape, values: *const Word) -> Word {
    // SAFETY: generated shapes are constant data with `count` labels
    let count = unsafe { (*shape).count };
    let header = Record {
        header: Header::new(kind::RECORD, 0),
        shape,
    };
    // SAFETY: generated code passes one value for each label of the shape
    object(header, unsafe { arguments(values, count) })
}

/// The position of a label in a record's labels.
fn position(labels: &[*const c_char], label: &str) -> Option<usize> {
    labels
        .iter()
        // SAFETY: shapes and updates hold NUL-terminated UTF-8 labels from generated data
        .position(|candidate| unsafe { c_text(*candidate) } == label)
}

/// A field of a record, found by its label.
#[unsafe(no_mangle)]
pub unsafe extern "C" fn ml_record_get(record: Word, label: *const c_char) -> Word {
    // SAFETY: generated labels are NUL-terminated UTF-8 constants
    let label = unsafe { c_text(label) };
    let field = match view(record) {
        View::Record(labels, values) => position(labels, label)
            .map(|index| duplicate(values[index]))
            .unwrap_or_else(|| fail(&format!("a record without the field `{label}`"))),
        _ => fail("a value that is not a record where a field was read"),
    };
    release(record);
    field
}

/// A record with some fields replaced, keeping its shape.
#[unsafe(no_mangle)]
pub unsafe extern "C" fn ml_record_update(
    record: Word,
    count: u64,
    labels: *const *const c_char,
    values: *const Word,
) -> Word {
    // SAFETY: generated code passes `count` labels and `count` values
    let (changed_labels, changed_values) = unsafe {
        (
            std::slice::from_raw_parts(labels, count as usize),
            arguments(values, count),
        )
    };
    match view(record) {
        View::Record(shape_labels, old) => {
            let updated = shape_labels
                .iter()
                .zip(old)
                .map(|(label, value)| {
                    // SAFETY: shapes hold NUL-terminated UTF-8 labels from generated data
                    let name = unsafe { c_text(*label) };
                    position(changed_labels, name)
                        .map_or_else(|| duplicate(*value), |index| changed_values[index])
                })
                .collect::<Vec<_>>();
            // SAFETY: the record's header is followed by a pointer to its shape, as
            // `ml_record` wrote it
            let shape = unsafe { (*(record as usize as *const Record)).shape };
            release(record);
            // SAFETY: `updated` holds one value for each label of the shape
            unsafe { ml_record(shape, updated.as_ptr()) }
        }
        _ => fail("a value that is not a record was updated"),
    }
}
