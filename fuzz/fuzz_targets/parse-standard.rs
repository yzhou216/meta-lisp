// SPDX-FileCopyrightText: 2026 Yiyu Zhou <yiyu@yiyuzhou.io>
//
// SPDX-License-Identifier: GPL-3.0-or-later

//! Expands arbitrary text as a module of the standard surface, through the notation parser
//! with the standard prelude's scope, which the target compiles once when it starts.

#![no_main]

use libfuzzer_sys::fuzz_target;
use meta_lisp_fuzz::check_parsing;

fuzz_target!(|text: &str| check_parsing(text));
