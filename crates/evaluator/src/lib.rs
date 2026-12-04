// SPDX-FileCopyrightText: 2026 Yiyu Zhou <yiyu@yiyuzhou.io>
//
// SPDX-License-Identifier: GPL-3.0-or-later

//! The evaluator: an abstract machine for resolved terms, the primitives, and runtime values.

mod environment;
mod machine;
mod primitives;
mod value;

pub use environment::{Environment, GroupInstance};
pub use machine::{Abort, CallSite, Context, Stopped, apply_value, run, run_groups};
pub use value::{Constructed, Function, Thunk, Value, compare, show};
