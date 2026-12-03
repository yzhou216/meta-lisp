// SPDX-FileCopyrightText: 2026 Yiyu Zhou <yiyu@yiyuzhou.io>
//
// SPDX-License-Identifier: GPL-3.0-or-later

//! Computes the fingerprint of the compiler that the cache of compiled modules records: a
//! hash of the source of every crate in the workspace, of the bundled library and of the lock
//! file.  A compiler built from other sources may read or name things differently, so it
//! never reads a cached file that another build wrote, even when the version is the same.

use std::path::{Path, PathBuf};

/// Every file under a directory, in sorted order, or nothing when it cannot be read.
fn files(directory: &Path) -> Vec<PathBuf> {
    let entries = std::fs::read_dir(directory)
        .map(|listing| {
            listing
                .filter_map(Result::ok)
                .map(|entry| entry.path())
                .collect::<Vec<_>>()
        })
        .unwrap_or_default();
    let mut sorted = entries;
    sorted.sort();
    sorted
        .into_iter()
        .flat_map(|path| {
            if path.is_dir() {
                files(&path)
            } else {
                vec![path]
            }
        })
        .collect()
}

fn main() {
    let manifest = PathBuf::from(std::env::var_os("CARGO_MANIFEST_DIR").unwrap_or_default());
    let workspace = manifest.join("../..");
    let crates = std::fs::read_dir(workspace.join("crates"))
        .map(|listing| {
            listing
                .filter_map(Result::ok)
                .map(|entry| entry.path().join("src"))
                .collect::<Vec<_>>()
        })
        .unwrap_or_default();
    let mut sources = crates;
    sources.sort();
    let watched = sources
        .into_iter()
        .chain([workspace.join("library"), workspace.join("Cargo.lock")])
        .collect::<Vec<_>>();
    let hasher = watched
        .iter()
        .flat_map(|path| {
            if path.is_dir() {
                files(path)
            } else {
                vec![path.clone()]
            }
        })
        .fold(blake3::Hasher::new(), |hasher, file| {
            let mut hasher = hasher;
            let name = file.strip_prefix(&workspace).unwrap_or(&file);
            let name = name.to_string_lossy();
            let contents = std::fs::read(&file).unwrap_or_default();
            // Each part with its length first, so that no two lists of files hash alike
            hasher.update(&(name.len() as u64).to_le_bytes());
            hasher.update(name.as_bytes());
            hasher.update(&(contents.len() as u64).to_le_bytes());
            hasher.update(&contents);
            hasher
        });
    watched
        .iter()
        .for_each(|path| println!("cargo::rerun-if-changed={}", path.display()));
    println!(
        "cargo::rustc-env=MLISP_COMPILER_FINGERPRINT={}",
        &hasher.finalize().to_hex()[..16]
    );
}
