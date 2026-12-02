// SPDX-FileCopyrightText: 2026 Yiyu Zhou <yiyu@yiyuzhou.io>
//
// SPDX-License-Identifier: GPL-3.0-or-later

//! The programs under `tests/` at the root of the repository.  Each one runs under `mlisp run`
//! against its golden output.  On Unix each is also built with `mlisp build`, and the native
//! program must print the same output, exit with the same status, and leave no object alive.
//!
//! A directory may hold an `mlisp.toml`, as `tests/kernel/` does to start from the kernel
//! alone.  The programs run at the same time, since some of them make millions of calls.

mod common;

use std::{
    path::{Path, PathBuf},
    process::Output,
};

use common::{mlisp, observed, shown};

/// The suites of programs, each a directory under `tests/`.
const SUITES: [&str; 3] = ["kernel", "standard", "types"];

fn corpus() -> PathBuf {
    Path::new(env!("CARGO_MANIFEST_DIR")).join("../../tests")
}

/// Every program of every suite, in a stable order.
fn programs() -> Vec<(String, PathBuf)> {
    SUITES
        .iter()
        .flat_map(|suite| {
            let directory = corpus().join(suite);
            let entries = std::fs::read_dir(&directory)
                .unwrap_or_else(|error| panic!("{} cannot be read: {error}", directory.display()));
            let paths = entries
                .map(|entry| entry.expect("the directory can be listed").path())
                .filter(|path| {
                    path.extension()
                        .is_some_and(|extension| extension == "mlisp")
                })
                .collect::<Vec<_>>();
            paths.into_iter().map(move |path| {
                let stem = path
                    .file_stem()
                    .expect("a program has a name")
                    .to_string_lossy()
                    .into_owned();
                (format!("{suite}-{stem}"), path)
            })
        })
        .collect::<std::collections::BTreeMap<_, _>>()
        .into_iter()
        .collect()
}

/// A program's output as its golden file holds it: the exit status, what it printed, and any
/// diagnostic, which names the file relative to its project.
fn golden(output: &Output) -> String {
    let stderr = String::from_utf8_lossy(&output.stderr);
    let diagnostic = if stderr.is_empty() {
        String::new()
    } else {
        format!("stderr:\n{stderr}")
    };
    format!(
        "status: {:?}\nstdout:\n{}{diagnostic}",
        output.status.code(),
        String::from_utf8_lossy(&output.stdout)
    )
}

/// A program run from its own directory, so that a diagnostic names it without the path to
/// the repository.
fn interpreted(path: &Path) -> Output {
    mlisp()
        .current_dir(path.parent().expect("a program is in a suite"))
        .arg("run")
        .arg(path.file_name().expect("a program has a name"))
        .output()
        .expect("mlisp runs")
}

#[cfg(unix)]
fn native(name: &str, path: &Path) -> Option<Output> {
    let directory =
        std::env::temp_dir().join(format!("mlisp-corpus-{}-{name}", std::process::id()));
    std::fs::create_dir_all(&directory).expect("the temporary directory can be made");
    let output = common::built(path, &directory.join(name));
    let _ = std::fs::remove_dir_all(&directory);
    Some(output)
}

#[cfg(not(unix))]
fn native(_name: &str, _path: &Path) -> Option<Output> {
    None
}

#[test]
fn programs_print_their_golden_output_natively_too() {
    let programs = programs();
    let results = std::thread::scope(|scope| {
        let running = programs
            .iter()
            .map(|(name, path)| scope.spawn(move || (interpreted(path), native(name, path))))
            .collect::<Vec<_>>();
        running
            .into_iter()
            .map(|handle| {
                handle
                    .join()
                    .unwrap_or_else(|panic| std::panic::resume_unwind(panic))
            })
            .collect::<Vec<_>>()
    });
    programs
        .iter()
        .zip(&results)
        .for_each(|((name, path), (interpreted, compiled))| {
            insta::with_settings!({
                snapshot_suffix => name.as_str(),
                input_file => path,
                prepend_module_to_snapshot => false,
            }, {
                insta::assert_snapshot!("program", golden(interpreted));
            });
            if let Some(compiled) = compiled {
                assert_eq!(
                    observed(interpreted),
                    observed(compiled),
                    "{name}:\ninterpreted: {}\nnative: {}",
                    shown(interpreted),
                    shown(compiled)
                );
            }
        });
}

/// The formatter leaves every program it can read as it is: those of the suites that use the
/// standard prelude, since the kernel's programs have no surface to format.
#[test]
fn programs_are_formatted() {
    programs()
        .iter()
        .filter(|(name, _)| !name.starts_with("kernel-"))
        .for_each(|(name, path)| {
            let output = mlisp()
                .current_dir(path.parent().expect("a program is in a suite"))
                .arg("format")
                .arg("--check")
                .arg(path.file_name().expect("a program has a name"))
                .output()
                .expect("mlisp runs");
            assert!(
                output.status.success(),
                "{name} is not formatted:\n{}",
                shown(&output)
            );
        });
}
