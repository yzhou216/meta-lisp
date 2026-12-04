// SPDX-FileCopyrightText: 2026 Yiyu Zhou <yiyu@yiyuzhou.io>
//
// SPDX-License-Identifier: GPL-3.0-or-later

//! Deeply nested source.  Reading, expansion, checking and printing are recursive, and the
//! tool runs them on a thread with a large stack, so nesting far deeper than a main thread
//! could hold compiles, runs and formats.

mod common;

use std::path::{Path, PathBuf};

use common::{mlisp, shown};

/// Levels of nesting in each program, five times what the main thread's stack held.
const DEPTH: usize = 10_000;

/// A source file in a fresh temporary directory, removed when the test ends.
struct Source(PathBuf);

impl Source {
    fn new(name: &str, text: &str) -> Self {
        let directory =
            std::env::temp_dir().join(format!("mlisp-nesting-{}-{name}", std::process::id()));
        let _ = std::fs::remove_dir_all(&directory);
        std::fs::create_dir_all(&directory).expect("the directory can be made");
        std::fs::write(directory.join("main.mlisp"), text).expect("the source can be written");
        Self(directory)
    }

    fn path(&self) -> &Path {
        &self.0
    }

    /// Runs `mlisp` on the source with the given arguments before its name and returns what it
    /// printed, checking it succeeded.
    fn mlisp(&self, arguments: &[&str]) -> String {
        let output = mlisp()
            .current_dir(self.path())
            .args(arguments)
            .arg("main.mlisp")
            .output()
            .expect("mlisp runs");
        assert!(
            output.status.success() && output.stderr.is_empty(),
            "{}",
            shown(&output)
        );
        String::from_utf8_lossy(&output.stdout).into_owned()
    }
}

impl Drop for Source {
    fn drop(&mut self) {
        let _ = std::fs::remove_dir_all(&self.0);
    }
}

#[test]
fn nested_parentheses_run() {
    let text = format!("main = {}1{}\n", "(".repeat(DEPTH), ")".repeat(DEPTH));
    let source = Source::new("parentheses", &text);
    assert_eq!(source.mlisp(&["run"]), "1\n");
    assert_eq!(source.mlisp(&["format"]), "main = 1\n");
}

#[test]
fn long_operator_chains_run() {
    let terms = vec!["1"; DEPTH];
    let sum = Source::new("sum", &format!("main = {}\n", terms.join(" + ")));
    assert_eq!(sum.mlisp(&["run"]), format!("{DEPTH}\n"));
    assert_eq!(sum.mlisp(&["types"]), "main : Integer\n");
    let list = Source::new("list", &format!("main = {} ∷ []\n", terms.join(" ∷ ")));
    assert_eq!(
        list.mlisp(&["run"]),
        format!("[{}]\n", vec!["1"; DEPTH].join(", "))
    );
}
