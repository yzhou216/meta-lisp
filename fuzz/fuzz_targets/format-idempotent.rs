// SPDX-FileCopyrightText: 2026 Yiyu Zhou <yiyu@yiyuzhou.io>
//
// SPDX-License-Identifier: GPL-3.0-or-later

//! Formats arbitrary text in the standard and in the Lisp surface, and checks that formatting
//! the result again gives the same text.

#![no_main]

use libfuzzer_sys::fuzz_target;
use meta_lisp_fuzz::check_formatting;

fuzz_target!(|text: &str| check_formatting(text));
