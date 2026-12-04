// SPDX-FileCopyrightText: 2026 Yiyu Zhou <yiyu@yiyuzhou.io>
//
// SPDX-License-Identifier: GPL-3.0-or-later

//! Helpers that the integration tests share: running `mlisp`, and building native programs and
//! running them with the leak check.  Each test crate uses some of them.

#![allow(dead_code)]

use std::{
    path::{Path, PathBuf},
    process::{Command, Output},
};

/// The directory `tests/` at the root of the repository, which holds the programs that the
/// milestones name.
pub fn corpus() -> PathBuf {
    Path::new(env!("CARGO_MANIFEST_DIR")).join("../../tests")
}

/// `mlisp` with its diagnostics drawn graphically and without color, whatever the environment
/// of the tests asks for, so that golden output is the same everywhere.  Its standard error is
/// never a terminal under the tests, so no line is wrapped.
pub fn mlisp() -> Command {
    let mut command = Command::new(env!("CARGO_BIN_EXE_mlisp"));
    command
        .env("MLISP_DIAGNOSTICS", "graphical")
        .env("NO_COLOR", "1");
    command
}

/// The message of an abort in what a run printed on standard error: the first line that holds
/// `evaluation aborted:`, from those words on, without trailing spaces, which a drawn
/// diagnostic leaves out.  `mlisp run` prints it at the head of a diagnostic, and native code
/// and the model print it as a line of its own.
pub fn abort_message(errors: &str) -> String {
    errors
        .lines()
        .find_map(|line| {
            line.find("evaluation aborted: ")
                .map(|start| line[start..].trim_end().to_owned())
        })
        .unwrap_or_default()
}

pub fn shown(output: &Output) -> String {
    format!(
        "status {:?}\nstdout {}\nstderr {}",
        output.status.code(),
        String::from_utf8_lossy(&output.stdout),
        String::from_utf8_lossy(&output.stderr)
    )
}

/// What a program printed and how it exited, as interpreter and native code must agree on: the
/// exit status, the output, and the message of an abort.
pub fn observed(output: &Output) -> (Option<i32>, String, String) {
    (
        output.status.code(),
        String::from_utf8_lossy(&output.stdout).into_owned(),
        abort_message(&String::from_utf8_lossy(&output.stderr)),
    )
}

fn runtime_is_built() {
    let runtime = Path::new(env!("CARGO_BIN_EXE_mlisp")).with_file_name("libmeta_lisp_runtime.a");
    assert!(
        std::env::var_os("MLISP_RUNTIME").is_some() || runtime.is_file(),
        "{} is missing; build the whole workspace with `cargo build` before these tests",
        runtime.display()
    );
}

/// Builds the program at `source` into `executable` and runs it with the leak check, returning
/// its output.  A program that finishes must leave no object alive.
pub fn built(source: &Path, executable: &Path) -> Output {
    runtime_is_built();
    let build = mlisp()
        .arg("build")
        .arg(source)
        .arg("--output")
        .arg(executable)
        .output()
        .expect("mlisp runs");
    assert!(
        build.status.success(),
        "building {} failed:\n{}",
        source.display(),
        shown(&build)
    );
    let output = Command::new(executable)
        .env("MLISP_LEAK_CHECK", "1")
        .output()
        .expect("the program runs");
    if output.status.success() {
        assert!(
            String::from_utf8_lossy(&output.stderr).contains("mlisp: 0 objects are alive at exit"),
            "{} leaked:\n{}",
            source.display(),
            shown(&output)
        );
    }
    output
}
