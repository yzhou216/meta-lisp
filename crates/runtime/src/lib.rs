// SPDX-FileCopyrightText: 2026 Yiyu Zhou <yiyu@yiyuzhou.io>
//
// SPDX-License-Identifier: LGPL-3.0-or-later

//! The runtime library of native Meta Lisp programs.  Generated code calls these C functions to
//! build values and take them apart, and the runtime runs the program and prints its `main`.
//!
//! Every value is one 64-bit word:
//!
//! - a word whose lowest bit is 1 is a small integer of 63 bits, `(n << 1) | 1`;
//! - a word whose lowest two bits are `10` is a constructor without fields, with the index of
//!   its descriptor in the upper bits;
//! - any other word points to an 8-byte-aligned object, which starts with a header that names
//!   its kind.
//!
//! Objects are reference counted (see `memory`).  A view of an object is valid while the
//! caller holds a reference to it, which every function here does for the words it is given.
//! Values are immutable once built, except that a thunk records its value when it is first
//! forced, and a recursive group's environment is filled with the group's values once.
//!
//! # Safety
//!
//! The functions this library exports trust their arguments: every word must have been built by
//! these functions or by generated code that follows the encoding above, and every pointer to a
//! descriptor table, shape or string must point to the constant data that generated code
//! emits.  The library checks the kinds of objects where the type checker cannot, as when an
//! integer operation meets a big integer, and aborts with a message on anything else.

#![allow(clippy::missing_safety_doc)]

mod memory;
mod numbers;
mod order;
mod records;
mod show;
mod text;

use memory::{allocate, duplicate, release};
use std::{
    ffi::{CStr, c_char, c_void},
    sync::atomic::{AtomicPtr, AtomicU64, Ordering},
};

use num_bigint::BigInt;

pub use memory::{ml_drop, ml_dup};
pub use numbers::*;
pub use order::*;
pub use records::*;
pub use show::*;
pub use text::*;

pub type Word = u64;

/// Descriptor index of the kernel's `%nil`.
pub const NIL: u64 = 0;
/// Descriptor index of the kernel's `%cons`.
pub const CONS: u64 = 1;

/// The kinds of objects, which a header names.
pub(crate) mod kind {
    pub const CONSTRUCTED: u32 = 1;
    pub const CLOSURE: u32 = 2;
    pub const ENVIRONMENT: u32 = 3;
    pub const PARTIAL: u32 = 4;
    pub const THUNK: u32 = 5;
    pub const TEXT: u32 = 6;
    pub const FLOAT: u32 = 7;
    pub const BIG: u32 = 8;
    pub const RECORD: u32 = 9;
}

/// The states of a thunk, which its header holds.
mod state {
    pub const PENDING: u32 = 0;
    pub const RUNNING: u32 = 1;
    pub const DONE: u32 = 2;
}

#[repr(C)]
pub(crate) struct Header {
    pub(crate) kind: u32,
    /// The descriptor of a constructed value, the arity of a closure, the arity a partial
    /// application still needs, or the state of a thunk
    pub(crate) extra: u32,
    /// How many references to the object there are
    pub(crate) references: u64,
}

/// An object with a count of words after it: a constructed value or an environment.
#[repr(C)]
struct Fields {
    header: Header,
    count: u64,
}

#[repr(C)]
struct Closure {
    header: Header,
    code: *const c_void,
    environment: Word,
}

#[repr(C)]
struct Partial {
    header: Header,
    target: Word,
    count: u64,
}

#[repr(C)]
struct Thunk {
    header: Header,
    closure: Word,
    value: Word,
}

#[repr(C)]
struct Text {
    header: Header,
    text: *const str,
}

#[repr(C)]
struct Float {
    header: Header,
    value: f64,
}

#[repr(C)]
struct Big {
    header: Header,
    value: *const BigInt,
}

#[repr(C)]
struct Record {
    header: Header,
    shape: *const Shape,
}

/// The labels of a record, sorted, which generated code emits as constant data.
#[repr(C)]
pub struct Shape {
    pub count: u64,
    pub labels: [*const c_char; 0],
}

/// What the runtime knows of a constructor, which generated code emits as a constant table.
#[repr(C)]
pub struct Descriptor {
    pub name: *const c_char,
    pub arity: u64,
    /// Position among the constructors of its type, which orders values
    pub index: u64,
}

static DESCRIPTORS: AtomicPtr<Descriptor> = AtomicPtr::new(std::ptr::null_mut());
static DESCRIPTOR_COUNT: AtomicU64 = AtomicU64::new(0);

/// A value seen through its encoding.  The view borrows the object for as long as the caller
/// holds a reference to it; the `'static` lifetimes say no more than that.
pub(crate) enum View {
    Integer(i64),
    Big(&'static BigInt),
    Float(f64),
    Text(&'static str),
    /// A constructor with its descriptor and fields; a nullary one has no fields
    Constructed(u64, &'static [Word]),
    Closure {
        arity: u32,
        code: *const c_void,
        environment: Word,
    },
    Environment(&'static [Word]),
    Partial {
        remaining: u32,
        target: Word,
        arguments: &'static [Word],
    },
    Thunk {
        state: u32,
        closure: Word,
        value: Word,
    },
    Record(&'static [*const c_char], &'static [Word]),
}

fn header_of(word: Word) -> *const Header {
    word as usize as *const Header
}

/// The words that follow a header of type `T` in an object.
///
/// # Safety
///
/// `word` must point to an object that starts with a `T` and holds `count` words after it.
unsafe fn words_after<T>(word: Word, count: u64) -> &'static [Word] {
    let start = (word as usize + size_of::<T>()) as *const Word;
    // SAFETY: the caller promises that `count` words follow the `T` at `word`, and holds a
    // reference to the object while it reads them
    unsafe { std::slice::from_raw_parts(start, count as usize) }
}

/// A value seen through its encoding.
pub(crate) fn view(word: Word) -> View {
    if word & 1 == 1 {
        return View::Integer((word as i64) >> 1);
    }
    if word & 3 == 2 {
        return View::Constructed(word >> 2, &[]);
    }
    let header = header_of(word);
    // SAFETY: by the library's contract a word that is not a small integer or a nullary
    // constructor points to a live object that starts with a header
    let kind = unsafe { (*header).kind };
    // SAFETY: each arm reads the object as the kind its header names, which is how the
    // functions below built it
    unsafe {
        match kind {
            kind::CONSTRUCTED => {
                let object = &*(word as usize as *const Fields);
                View::Constructed(
                    u64::from(object.header.extra),
                    words_after::<Fields>(word, object.count),
                )
            }
            kind::ENVIRONMENT => {
                let object = &*(word as usize as *const Fields);
                View::Environment(words_after::<Fields>(word, object.count))
            }
            kind::CLOSURE => {
                let object = &*(word as usize as *const Closure);
                View::Closure {
                    arity: object.header.extra,
                    code: object.code,
                    environment: object.environment,
                }
            }
            kind::PARTIAL => {
                let object = &*(word as usize as *const Partial);
                View::Partial {
                    remaining: object.header.extra,
                    target: object.target,
                    arguments: words_after::<Partial>(word, object.count),
                }
            }
            kind::THUNK => {
                let object = &*(word as usize as *const Thunk);
                View::Thunk {
                    state: object.header.extra,
                    closure: object.closure,
                    value: object.value,
                }
            }
            kind::TEXT => View::Text(&*(*(word as usize as *const Text)).text),
            kind::FLOAT => View::Float((*(word as usize as *const Float)).value),
            kind::BIG => View::Big(&*(*(word as usize as *const Big)).value),
            kind::RECORD => {
                let object = &*(word as usize as *const Record);
                let shape = &*object.shape;
                let labels =
                    std::slice::from_raw_parts(shape.labels.as_ptr(), shape.count as usize);
                View::Record(labels, words_after::<Record>(word, shape.count))
            }
            other => fail(&format!("an object of unknown kind {other}")),
        }
    }
}

/// A new object: a header of type `T` followed by words.
fn object<T>(head: T, words: &[Word]) -> Word {
    let memory = allocate(size_of::<T>() + size_of_val(words));
    // SAFETY: the memory is fresh, aligned to 8, and large enough for the `T` and the words
    unsafe {
        std::ptr::write(memory as *mut T, head);
        std::ptr::copy_nonoverlapping(
            words.as_ptr(),
            memory.add(size_of::<T>()) as *mut Word,
            words.len(),
        );
    }
    memory as usize as Word
}

/// The words at `pointer`, as generated code passes an array of arguments.
///
/// # Safety
///
/// `pointer` must point to `count` words, or `count` must be 0.
pub(crate) unsafe fn arguments<'array>(pointer: *const Word, count: u64) -> &'array [Word] {
    if count == 0 {
        &[]
    } else {
        // SAFETY: the caller promises `count` words at `pointer`
        unsafe { std::slice::from_raw_parts(pointer, count as usize) }
    }
}

/// A C string from generated constant data, as text.
///
/// # Safety
///
/// `pointer` must point to a NUL-terminated string in UTF-8.
pub(crate) unsafe fn c_text(pointer: *const c_char) -> &'static str {
    // SAFETY: the caller promises a NUL-terminated string that lives for the whole program
    unsafe { CStr::from_ptr(pointer) }
        .to_str()
        .unwrap_or_else(|_| fail("a name that is not UTF-8"))
}

/// The descriptor with an index.
pub(crate) fn descriptor(index: u64) -> &'static Descriptor {
    let table = DESCRIPTORS.load(Ordering::Acquire);
    let count = DESCRIPTOR_COUNT.load(Ordering::Acquire);
    if table.is_null() || index >= count {
        fail(&format!("an unknown constructor {index}"));
    }
    // SAFETY: `ml_init` stored a table of `count` descriptors that lives for the whole program
    unsafe { &*table.add(index as usize) }
}

/// The name of a constructor.
pub(crate) fn constructor_name(index: u64) -> &'static str {
    // SAFETY: generated descriptors name their constructors with NUL-terminated UTF-8
    unsafe { c_text(descriptor(index).name) }
}

/// Ends the program with a message and exit status 2, as `mlisp run` does when evaluation
/// aborts.
pub(crate) fn fail(message: &str) -> ! {
    eprintln!("error: evaluation aborted: {message}");
    std::process::exit(2)
}

/// Records the program's table of constructor descriptors.
#[unsafe(no_mangle)]
pub unsafe extern "C" fn ml_init(descriptors: *const Descriptor, count: u64) {
    DESCRIPTORS.store(descriptors as *mut Descriptor, Ordering::Release);
    DESCRIPTOR_COUNT.store(count, Ordering::Release);
}

/// Runs a program on a thread with a large stack, so that deep recursion works as it does in
/// the interpreter, and prints its `main`: the `main` field of the module's record, or the
/// whole value when it has none.  With `MLISP_LEAK_CHECK` set, it then drops every global the
/// program made, through `release`, and reports how many objects are still alive.
#[unsafe(no_mangle)]
pub unsafe extern "C" fn ml_run(
    program: extern "C" fn() -> Word,
    release_globals: extern "C" fn(),
) -> i32 {
    let thread = std::thread::Builder::new()
        .stack_size(1 << 30)
        .spawn(move || {
            let value = program();
            let shown = match view(value) {
                View::Record(labels, values) => labels
                    .iter()
                    .zip(values)
                    // SAFETY: shapes hold NUL-terminated UTF-8 labels from generated data
                    .find(|(label, _)| unsafe { c_text(**label) } == "main")
                    .map_or(value, |(_, main)| *main),
                _ => value,
            };
            println!("{}", show::show(shown));
            release(value);
            if std::env::var_os("MLISP_LEAK_CHECK").is_some() {
                release_globals();
                eprintln!("mlisp: {} objects are alive at exit", memory::live());
            }
        });
    match thread.map(std::thread::JoinHandle::join) {
        Ok(Ok(())) => 0,
        _ => fail("the program's thread could not run"),
    }
}

/// Aborts with a text value as the message.  It never returns; its result type lets generated
/// code use it where a value is expected.
#[unsafe(no_mangle)]
pub unsafe extern "C" fn ml_abort(message: Word) -> Word {
    match view(message) {
        View::Text(text) => fail(text),
        _ => fail("an abort without a message"),
    }
}

/// Aborts with a message from generated constant data.  It never returns.
#[unsafe(no_mangle)]
pub unsafe extern "C" fn ml_abort_literal(message: *const c_char) -> Word {
    // SAFETY: generated messages are NUL-terminated UTF-8 constants
    fail(unsafe { c_text(message) })
}

/// A constructed value with fields.
#[unsafe(no_mangle)]
pub unsafe extern "C" fn ml_construct(descriptor: u64, count: u64, fields: *const Word) -> Word {
    let header = Fields {
        header: Header::new(
            kind::CONSTRUCTED,
            u32::try_from(descriptor).unwrap_or_else(|_| fail("too many constructors")),
        ),
        count,
    };
    // SAFETY: generated code passes `count` fields
    object(header, unsafe { arguments(fields, count) })
}

/// The descriptor index of a constructed value, nullary or not.
#[unsafe(no_mangle)]
pub extern "C" fn ml_descriptor(word: Word) -> u64 {
    match view(word) {
        View::Constructed(descriptor, _) => descriptor,
        _ => fail("a value that is not a constructor where one was matched"),
    }
}

/// A field of a constructed value.
#[unsafe(no_mangle)]
pub extern "C" fn ml_field(word: Word, index: u64) -> Word {
    match view(word) {
        View::Constructed(_, fields) => *fields
            .get(index as usize)
            .unwrap_or_else(|| fail("a field a constructor does not have")),
        _ => fail("a value that is not a constructor where a field was read"),
    }
}

/// An environment of captured values, which closures point to.
#[unsafe(no_mangle)]
pub unsafe extern "C" fn ml_environment(count: u64, values: *const Word) -> Word {
    let header = Fields {
        header: Header::new(kind::ENVIRONMENT, 0),
        count,
    };
    // SAFETY: generated code passes `count` values
    object(header, unsafe { arguments(values, count) })
}

/// A closure: code of the uniform calling convention, its arity, and its environment.
#[unsafe(no_mangle)]
pub unsafe extern "C" fn ml_closure(code: *const c_void, arity: u64, environment: Word) -> Word {
    let header = Closure {
        header: Header::new(
            kind::CLOSURE,
            u32::try_from(arity).unwrap_or_else(|_| fail("a function of too many parameters")),
        ),
        code,
        environment,
    };
    object(header, &[])
}

/// The environment of a closure.
#[unsafe(no_mangle)]
pub extern "C" fn ml_closure_environment(closure: Word) -> Word {
    match view(closure) {
        View::Closure { environment, .. } => environment,
        _ => fail("a value that is not a closure where an environment was read"),
    }
}

/// A captured value: an entry of a closure's environment, borrowed.  An entry is 0 until a
/// recursive group's value fills it, and 0 is never a value, since it would point to nothing.
#[unsafe(no_mangle)]
pub extern "C" fn ml_captured(closure: Word, index: u64) -> Word {
    match view(ml_closure_environment(closure)) {
        View::Environment(values) => match values.get(index as usize) {
            Some(0) => fail("a value of a recursive group was used before it was computed"),
            Some(value) => *value,
            None => fail("a captured value that is missing"),
        },
        _ => fail("a closure without an environment"),
    }
}

/// Fills an entry of a recursive group's environment with the group's value once it is
/// computed.  It is the one change to an environment, made once, before any function of the
/// group can read the entry.
#[unsafe(no_mangle)]
pub extern "C" fn ml_environment_set(environment: Word, index: u64, value: Word) {
    match view(environment) {
        View::Environment(values) if (index as usize) < values.len() => {
            // SAFETY: the view saw an environment with this entry, evaluation runs on one
            // thread, and nothing holds a reference to the entry while it changes
            unsafe {
                let entries = (environment as usize + size_of::<Fields>()) as *mut Word;
                *entries.add(index as usize) = value;
            }
        }
        _ => fail("a recursive group's environment is missing an entry"),
    }
}

/// What applying a function value takes: 1 for a closure, 2 for a partial application, and 0
/// for anything that is not a function.
#[unsafe(no_mangle)]
pub extern "C" fn ml_function_kind(function: Word) -> u64 {
    match view(function) {
        View::Closure { .. } => 1,
        View::Partial { .. } => 2,
        _ => 0,
    }
}

/// The arity of a closure, or what a partial application still needs.
#[unsafe(no_mangle)]
pub extern "C" fn ml_arity(function: Word) -> u64 {
    match view(function) {
        View::Closure { arity, .. } => u64::from(arity),
        View::Partial { remaining, .. } => u64::from(remaining),
        _ => fail("a value that is not a function was applied"),
    }
}

/// The code of a closure.
#[unsafe(no_mangle)]
pub extern "C" fn ml_code(closure: Word) -> *const c_void {
    match view(closure) {
        View::Closure { code, .. } => code,
        _ => fail("a value that is not a closure was called"),
    }
}

/// A partial application of a function to some of its arguments, consuming both.  A partial
/// application of a partial application keeps one target and all the arguments.
#[unsafe(no_mangle)]
pub unsafe extern "C" fn ml_partial(function: Word, count: u64, values: *const Word) -> Word {
    // SAFETY: generated code passes `count` arguments
    let given = unsafe { arguments(values, count) };
    let (target, earlier, remaining) = match view(function) {
        View::Closure { arity, .. } => (function, Vec::new(), arity),
        View::Partial {
            remaining,
            target,
            arguments,
        } => {
            let earlier = arguments
                .iter()
                .map(|argument| duplicate(*argument))
                .collect();
            let target = duplicate(target);
            release(function);
            (target, earlier, remaining)
        }
        _ => fail("a value that is not a function was applied"),
    };
    let all = earlier
        .into_iter()
        .chain(given.iter().copied())
        .collect::<Vec<_>>();
    let header = Partial {
        header: Header::new(
            kind::PARTIAL,
            remaining - u32::try_from(count).unwrap_or(u32::MAX),
        ),
        target,
        count: all.len() as u64,
    };
    object(header, &all)
}

/// Takes a partial application apart to call its target: writes the arguments it holds to
/// `out` and returns the target, all owned, consuming the partial application.
#[unsafe(no_mangle)]
pub unsafe extern "C" fn ml_partial_unpack(partial: Word, out: *mut Word) -> Word {
    match view(partial) {
        View::Partial {
            target, arguments, ..
        } => {
            let held = arguments
                .iter()
                .map(|argument| duplicate(*argument))
                .collect::<Vec<_>>();
            // SAFETY: generated code passes room for every argument of the target's arity
            unsafe { std::ptr::copy_nonoverlapping(held.as_ptr(), out, held.len()) };
            let target = duplicate(target);
            release(partial);
            target
        }
        _ => fail("a value that is not a partial application"),
    }
}

/// How many arguments a partial application holds.
#[unsafe(no_mangle)]
pub extern "C" fn ml_partial_count(partial: Word) -> u64 {
    match view(partial) {
        View::Partial { arguments, .. } => arguments.len() as u64,
        _ => fail("a value that is not a partial application"),
    }
}

/// A pending thunk, whose closure of no parameters computes its value.
#[unsafe(no_mangle)]
pub extern "C" fn ml_thunk(closure: Word) -> Word {
    let header = Thunk {
        header: Header::new(kind::THUNK, state::PENDING),
        closure,
        value: 0,
    };
    object(header, &[])
}

/// The closure of a pending thunk, borrowed, marking the thunk running, or 0 when the value
/// needs no work: it is not a thunk, or the thunk is done.  A thunk forced while it runs needs
/// its own value.
#[unsafe(no_mangle)]
pub extern "C" fn ml_force_begin(value: Word) -> Word {
    match view(value) {
        View::Thunk {
            state: state::PENDING,
            closure,
            ..
        } => {
            // SAFETY: the view saw a thunk at `value`, which is mutable only through its header
            // state and value, and evaluation runs on one thread
            unsafe { (*(value as usize as *mut Thunk)).header.extra = state::RUNNING };
            closure
        }
        View::Thunk {
            state: state::RUNNING,
            ..
        } => fail("a lazy value needs its own value to be computed"),
        _ => 0,
    }
}

/// The closure of a pending thunk that nothing else refers to, owned, consuming the thunk, or 0
/// for any other value.  Forcing such a thunk in tail position need not record its value,
/// since nothing could see it, so the force can be a tail call of the closure, which keeps a
/// chain of lazy branches, such as the prelude's `if`, in constant stack.
#[unsafe(no_mangle)]
pub extern "C" fn ml_force_unshared(value: Word) -> Word {
    match view(value) {
        View::Thunk {
            state: state::PENDING,
            closure,
            ..
        } if {
            // SAFETY: the view saw an object at `value`, which starts with a header
            unsafe { (*(value as usize as *const Header)).references == 1 }
        } =>
        {
            let closure = duplicate(closure);
            release(value);
            closure
        }
        _ => 0,
    }
}

/// Records a thunk's value once its closure has computed it, and returns the value, consuming
/// the thunk.  The closure is dropped, since the thunk needs it no more.
#[unsafe(no_mangle)]
pub extern "C" fn ml_force_end(thunk: Word, result: Word) -> Word {
    // SAFETY: `ml_force_begin` saw a thunk at this word, the generated force holds a reference
    // to it, and evaluation runs on one thread
    let closure = unsafe {
        let object = thunk as usize as *mut Thunk;
        let closure = (*object).closure;
        (*object).closure = 0;
        (*object).value = result;
        (*object).header.extra = state::DONE;
        closure
    };
    release(closure);
    let value = duplicate(result);
    release(thunk);
    value
}

/// The value of a forced value, consuming it: a done thunk's value, or the value itself.
#[unsafe(no_mangle)]
pub extern "C" fn ml_forced(value: Word) -> Word {
    match view(value) {
        View::Thunk {
            state: state::DONE,
            value: inner,
            ..
        } => {
            let inner = duplicate(inner);
            release(value);
            inner
        }
        _ => value,
    }
}
