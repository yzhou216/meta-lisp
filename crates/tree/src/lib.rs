// SPDX-FileCopyrightText: 2026 Yiyu Zhou <yiyu@yiyuzhou.io>
//
// SPDX-License-Identifier: GPL-3.0-or-later

//! Data shared by the front end: the `Syntax` tree that every surface reads into, the hygiene
//! scopes on its names, and the notation tables that libraries fill in.  This crate holds data
//! and the pure operations on it; reading, parsing and expansion live in their own crates.

mod notation;
mod render;
mod scope;
pub mod serialization;
mod syntax;

pub use notation::{
    Associativity, BlockReference, Fixity, Level, MixfixElement, NotationBinding, NotationScope,
    Piece, Repeat, SyntaxRule, TokenRule, TokenRules, mixfix_elements, rule_continuation_index,
};
pub use render::render;
pub use scope::{Scope, ScopeChange, ScopeSet};
pub use syntax::{GroupItems, Symbol, Syntax, SyntaxKind, float_literal, text_literal};

/// Arbitrary-precision integers, as the kernel's `%integer` type holds them.
pub use malachite::Integer;
