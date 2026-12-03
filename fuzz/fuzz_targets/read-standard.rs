// SPDX-FileCopyrightText: 2026 Yiyu Zhou <yiyu@yiyuzhou.io>
//
// SPDX-License-Identifier: GPL-3.0-or-later

//! Reads arbitrary text with the token rules that a module of the standard surface starts
//! with: the prelude's comment markers, delimiters and brackets, and the shorthand spellings of
//! its symbols.

#![no_main]

use libfuzzer_sys::fuzz_target;
use meta_lisp_fuzz::{STANDARD_TOKENS, check_reading};

fuzz_target!(|text: &str| check_reading(text, &STANDARD_TOKENS));
