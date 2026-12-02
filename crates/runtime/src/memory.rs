// SPDX-FileCopyrightText: 2026 Yiyu Zhou <yiyu@yiyuzhou.io>
//
// SPDX-License-Identifier: GPL-3.0-or-later

//! Reference counting.  Every object counts the references to it, and is freed when the last
//! one is dropped.  The heap has no cycles except through a recursive group's environment when
//! one of the group's values holds the group's own functions, which is only leaked, so no cycle
//! collector is needed.  Freeing keeps its own work list, so dropping a long list does not
//! recurse.
//!
//! Generated code follows one convention: a function owns its arguments and the closure it is
//! called with, a runtime operation consumes the words it is given and returns a word its
//! caller owns, and only the accessors that pattern matching and application use borrow.

use std::{
    alloc::Layout,
    sync::atomic::{AtomicU64, Ordering},
};

use crate::{
    Big, Closure, Fields, Header, Partial, Record, Text, Thunk, View, Word, fail, kind, state, view,
};

/// How many objects are allocated and not yet freed, for the leak check.
static LIVE: AtomicU64 = AtomicU64::new(0);

pub(crate) fn live() -> u64 {
    LIVE.load(Ordering::Relaxed)
}

/// Whether a word points to an object; small integers and constructors without fields do not,
/// and neither does 0, an environment entry still waiting for its value.
pub(crate) fn is_object(word: Word) -> bool {
    word != 0 && word & 3 == 0
}

fn layout(size: usize) -> Layout {
    Layout::from_size_align(size.max(8), 8)
        .unwrap_or_else(|_| fail("an object too large to allocate"))
}

/// Memory for an object of `size` bytes, aligned to 8.
pub(crate) fn allocate(size: usize) -> *mut u8 {
    // SAFETY: the layout has a nonzero size
    let memory = unsafe { std::alloc::alloc(layout(size)) };
    if memory.is_null() {
        fail("out of memory");
    }
    LIVE.fetch_add(1, Ordering::Relaxed);
    memory
}

/// One more reference to a value.
pub(crate) fn duplicate(word: Word) -> Word {
    if is_object(word) {
        // SAFETY: an object starts with a header, and evaluation runs on one thread
        unsafe { (*(word as usize as *mut Header)).references += 1 };
    }
    word
}

/// The size of an object as it was allocated, and the objects it refers to.
fn contents(word: Word) -> (usize, Vec<Word>) {
    match view(word) {
        View::Constructed(_, fields) => {
            (size_of::<Fields>() + size_of_val(fields), fields.to_vec())
        }
        View::Environment(values) => (size_of::<Fields>() + size_of_val(values), values.to_vec()),
        View::Closure { environment, .. } => (size_of::<Closure>(), vec![environment]),
        View::Partial {
            target, arguments, ..
        } => (
            size_of::<Partial>() + size_of_val(arguments),
            std::iter::once(target)
                .chain(arguments.iter().copied())
                .collect(),
        ),
        View::Thunk {
            state: thunk_state,
            closure,
            value,
        } => (
            size_of::<Thunk>(),
            std::iter::once(closure)
                .chain((thunk_state == state::DONE).then_some(value))
                .collect(),
        ),
        View::Record(_, values) => (size_of::<Record>() + size_of_val(values), values.to_vec()),
        View::Text(_) => (size_of::<Text>(), Vec::new()),
        View::Float(_) => (size_of::<crate::Float>(), Vec::new()),
        View::Big(_) => (size_of::<Big>(), Vec::new()),
        View::Integer(_) => (0, Vec::new()),
    }
}

/// Frees an object whose last reference is gone, and gives back the objects it referred to.
fn free(word: Word) -> Vec<Word> {
    let (size, children) = contents(word);
    // SAFETY: the object's last reference is gone, so nothing reads it again; its text or big
    // integer was boxed when it was built, and it was allocated with this size
    unsafe {
        let header = &*(word as usize as *const Header);
        match header.kind {
            kind::TEXT => drop(Box::from_raw(
                (*(word as usize as *const Text)).text as *mut str,
            )),
            kind::BIG => drop(Box::from_raw(
                (*(word as usize as *const Big)).value as *mut num_bigint::BigInt,
            )),
            _ => {}
        }
        std::alloc::dealloc(word as usize as *mut u8, layout(size));
    }
    LIVE.fetch_sub(1, Ordering::Relaxed);
    children
}

/// One reference fewer to a value, freeing what nothing refers to any more.
pub(crate) fn release(word: Word) {
    // The work list is the clearest way to free a long list without recursion
    let mut pending = vec![word];
    while let Some(word) = pending.pop() {
        if !is_object(word) {
            continue;
        }
        let header = word as usize as *mut Header;
        // SAFETY: an object starts with a header, and evaluation runs on one thread
        let remaining = unsafe {
            (*header).references -= 1;
            (*header).references
        };
        if remaining == 0 {
            pending.extend(free(word));
        }
    }
}

/// One more reference to a value, for a variable that is used.
#[unsafe(no_mangle)]
pub extern "C" fn ml_dup(word: Word) -> Word {
    duplicate(word)
}

/// One reference fewer to a value, at the end of its owner's scope.
#[unsafe(no_mangle)]
pub extern "C" fn ml_drop(word: Word) {
    release(word);
}

impl Header {
    pub(crate) fn new(kind: u32, extra: u32) -> Self {
        Header {
            kind,
            extra,
            references: 1,
        }
    }
}
