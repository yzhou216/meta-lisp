// SPDX-FileCopyrightText: 2026 Yiyu Zhou <yiyu@yiyuzhou.io>
//
// SPDX-License-Identifier: GPL-3.0-or-later

//! The manifest, `mlisp.toml`.

use std::path::PathBuf;

use meta_lisp_diagnostics::{Diagnostic, Outcome};
use serde::Deserialize;

/// Which library supplies a project's notation and standard values.
#[derive(Clone, Debug, PartialEq, Eq)]
pub enum PreludeChoice {
    Standard,
    /// The standard values with the Lisp surface's notation
    Lisp,
    /// The kernel's starting scope, with no notation at all
    None,
    /// A prelude file of the project's own, relative to the manifest
    Path(PathBuf),
}

#[derive(Clone, Debug, PartialEq, Eq)]
pub struct Manifest {
    pub name: Option<String>,
    pub prelude: PreludeChoice,
    /// Directories that bare import paths are looked up in, relative to the manifest
    pub source_directories: Vec<PathBuf>,
    /// The file `mlisp run` runs when it is given none
    pub main: Option<PathBuf>,
}

impl Default for Manifest {
    fn default() -> Self {
        Self {
            name: None,
            prelude: PreludeChoice::Standard,
            source_directories: vec![PathBuf::from("."), PathBuf::from("source")],
            main: None,
        }
    }
}

#[derive(Deserialize)]
#[serde(deny_unknown_fields, rename_all = "kebab-case")]
struct ManifestFile {
    package: Option<PackageTable>,
    prelude: Option<String>,
}

#[derive(Deserialize)]
#[serde(deny_unknown_fields, rename_all = "kebab-case")]
struct PackageTable {
    name: Option<String>,
    #[allow(dead_code)] // Recorded for interface files; no version resolution yet
    version: Option<String>,
    prelude: Option<String>,
    source_directories: Option<Vec<PathBuf>>,
    main: Option<PathBuf>,
}

fn prelude_choice(value: &str) -> PreludeChoice {
    match value {
        "standard" => PreludeChoice::Standard,
        "lisp" => PreludeChoice::Lisp,
        "none" => PreludeChoice::None,
        path => PreludeChoice::Path(PathBuf::from(path)),
    }
}

impl Manifest {
    /// Reads a manifest.  `prelude` may appear at the top level or in `[package]`.
    pub fn parse(text: &str) -> Outcome<Self> {
        let file: ManifestFile = toml::from_str(text).map_err(|error| {
            Box::new(Diagnostic::error(
                "malformed-manifest",
                format!("mlisp.toml: {}", error.message()),
            ))
        })?;
        let package = file.package;
        let prelude = file
            .prelude
            .or_else(|| package.as_ref().and_then(|package| package.prelude.clone()))
            .map_or(PreludeChoice::Standard, |value| prelude_choice(&value));
        let defaults = Manifest::default();
        Ok(Manifest {
            name: package.as_ref().and_then(|package| package.name.clone()),
            prelude,
            main: package.as_ref().and_then(|package| package.main.clone()),
            source_directories: package
                .and_then(|package| package.source_directories)
                .unwrap_or(defaults.source_directories),
        })
    }
}
