// SPDX-FileCopyrightText: 2026 Yiyu Zhou <yiyu@yiyuzhou.io>
//
// SPDX-License-Identifier: GPL-3.0-or-later

//! Reads arbitrary text with the kernel's token rules, which declare no comment marker,
//! delimiter, bracket or alias.

#![no_main]

use libfuzzer_sys::fuzz_target;
use meta_lisp_fuzz::check_reading;
use meta_lisp_tree::TokenRules;

fuzz_target!(|text: &str| check_reading(text, &TokenRules::default()));
