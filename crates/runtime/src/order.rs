// SPDX-FileCopyrightText: 2026 Yiyu Zhou <yiyu@yiyuzhou.io>
//
// SPDX-License-Identifier: LGPL-3.0-or-later

//! Structural equality and ordering, as the interpreter's `%equal` and `%compare` have them.
//! Constructors order by their position in their type, then by their fields; records by their
//! labels, then by their values.  The comparison keeps its own work list, so long lists
//! compare without deep recursion.

use std::{cmp::Ordering, ops::ControlFlow};

use crate::{
    View, Word, c_text, descriptor, fail,
    memory::release,
    numbers::{integer, small},
    view,
};

/// One comparison from the work list: the order it decides, or the work list to go on with.
fn step(pending: Vec<(Word, Word)>) -> ControlFlow<Ordering, Vec<(Word, Word)>> {
    // The work list is local to one comparison, and pushing to it is the clearest way to queue
    // the fields that come next
    let mut pending = pending;
    match pending.pop() {
        None => ControlFlow::Break(Ordering::Equal),
        Some((left, right)) => {
            let ordering = match (view(left), view(right)) {
                (View::Integer(a), View::Integer(b)) => a.cmp(&b),
                (View::Integer(_) | View::Big(_), View::Integer(_) | View::Big(_)) => {
                    integer(left).cmp(&integer(right))
                }
                (View::Float(a), View::Float(b)) => a.total_cmp(&b),
                (View::Text(a), View::Text(b)) => a.cmp(b),
                (View::Constructed(a, left_fields), View::Constructed(b, right_fields)) => {
                    match descriptor(a).index.cmp(&descriptor(b).index) {
                        Ordering::Equal => {
                            pending.extend(
                                left_fields
                                    .iter()
                                    .copied()
                                    .zip(right_fields.iter().copied())
                                    .rev(),
                            );
                            Ordering::Equal
                        }
                        other => other,
                    }
                }
                (
                    View::Record(left_labels, left_values),
                    View::Record(right_labels, right_values),
                ) => {
                    let names = |labels: &[*const std::ffi::c_char]| {
                        labels
                            .iter()
                            // SAFETY: shapes hold NUL-terminated UTF-8 labels from
                            // generated data
                            .map(|label| unsafe { c_text(*label) })
                            .collect::<Vec<_>>()
                    };
                    match names(left_labels).cmp(&names(right_labels)) {
                        Ordering::Equal => {
                            pending.extend(
                                left_values
                                    .iter()
                                    .copied()
                                    .zip(right_values.iter().copied())
                                    .rev(),
                            );
                            Ordering::Equal
                        }
                        other => other,
                    }
                }
                (View::Thunk { .. }, _) | (_, View::Thunk { .. }) => {
                    fail("lazy values cannot be compared")
                }
                (View::Closure { .. } | View::Partial { .. }, _)
                | (_, View::Closure { .. } | View::Partial { .. }) => {
                    fail("functions cannot be compared")
                }
                _ => fail("values of different types cannot be compared"),
            };
            match ordering {
                Ordering::Equal => ControlFlow::Continue(pending),
                other => ControlFlow::Break(other),
            }
        }
    }
}

fn compare(first: Word, second: Word) -> Ordering {
    match std::iter::repeat(()).try_fold(vec![(first, second)], |pending, ()| step(pending)) {
        ControlFlow::Break(ordering) => ordering,
        ControlFlow::Continue(_) => Ordering::Equal,
    }
}

/// The order of two values, consuming them.
fn ordered(left: Word, right: Word) -> Ordering {
    let ordering = compare(left, right);
    release(left);
    release(right);
    ordering
}

/// Whether two values are equal, as the integer 1 or 0.
#[unsafe(no_mangle)]
pub extern "C" fn ml_equal(left: Word, right: Word) -> Word {
    small(i64::from(ordered(left, right) == Ordering::Equal))
}

/// The order of two values, as the integer -1, 0 or 1.
#[unsafe(no_mangle)]
pub extern "C" fn ml_compare(left: Word, right: Word) -> Word {
    small(match ordered(left, right) {
        Ordering::Less => -1,
        Ordering::Equal => 0,
        Ordering::Greater => 1,
    })
}
