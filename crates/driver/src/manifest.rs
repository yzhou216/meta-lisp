// SPDX-FileCopyrightText: 2026 Yiyu Zhou <yiyu@yiyuzhou.io>
//
// SPDX-License-Identifier: GPL-3.0-or-later

//! The manifest, `mlisp.toml`.

use std::path::PathBuf;

use meta_lisp_diagnostics::{Diagnostic, Outcome, SourceFile, Span};
use meta_lisp_printer::FormatOptions;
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

/// The limits that stop a runaway macro.  Both count work, not time, so a build that exceeds
/// one fails the same way on every machine; `None` turns a limit off.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub struct ExpansionLimits {
    /// Nested expansions in one chain
    pub depth: Option<usize>,
    /// Evaluator steps in one run of a macro
    pub steps: Option<u64>,
}

impl Default for ExpansionLimits {
    fn default() -> Self {
        Self {
            depth: Some(1000),
            steps: Some(100_000_000),
        }
    }
}

#[derive(Clone, Debug, PartialEq, Eq)]
pub struct Manifest {
    pub name: Option<String>,
    pub prelude: PreludeChoice,
    /// Directories that bare import paths are looked up in, relative to the manifest
    pub source_directories: Vec<PathBuf>,
    /// The file `mlisp run` runs when it is given none
    pub main: Option<PathBuf>,
    pub expansion: ExpansionLimits,
    /// How `mlisp format` spells what it may spell more than one way
    pub format: FormatOptions,
}

impl Default for Manifest {
    fn default() -> Self {
        Self {
            name: None,
            prelude: PreludeChoice::Standard,
            source_directories: vec![PathBuf::from("."), PathBuf::from("source")],
            main: None,
            expansion: ExpansionLimits::default(),
            format: FormatOptions::default(),
        }
    }
}

#[derive(Deserialize)]
#[serde(deny_unknown_fields, rename_all = "kebab-case")]
struct ManifestFile {
    package: Option<PackageTable>,
    prelude: Option<String>,
    expansion: Option<ExpansionTable>,
    format: Option<FormatTable>,
}

/// `[format]`.
#[derive(Deserialize)]
#[serde(deny_unknown_fields, rename_all = "kebab-case")]
struct FormatTable {
    /// Whether ASCII shorthands of symbols are written with their main Unicode spellings
    unicode_symbols: Option<bool>,
}

/// `[expansion]`, where `0` turns a limit off.
#[derive(Deserialize)]
#[serde(deny_unknown_fields, rename_all = "kebab-case")]
struct ExpansionTable {
    depth_limit: Option<u64>,
    step_limit: Option<u64>,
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
    /// Reads a manifest.  `prelude` may appear at the top level or in `[package]`.  An error
    /// points into the text, which it names `mlisp.toml`.
    pub fn parse(text: &str) -> Outcome<Self> {
        let file: ManifestFile = toml::from_str(text).map_err(|error| {
            let source = SourceFile::new("mlisp.toml", text);
            let span = error
                .span()
                .map(|range| Span::new(source, range.start, range.end));
            Box::new(
                Diagnostic::error(
                    "malformed-manifest",
                    format!("mlisp.toml: {}", error.message().trim_end()),
                )
                .at_optional(span),
            )
        })?;
        let package = file.package;
        let prelude = file
            .prelude
            .or_else(|| package.as_ref().and_then(|package| package.prelude.clone()))
            .map_or(PreludeChoice::Standard, |value| prelude_choice(&value));
        let defaults = Manifest::default();
        let limit = |value: Option<u64>, default: Option<u64>| match value {
            Some(0) => None,
            Some(value) => Some(value),
            None => default,
        };
        let expansion = file
            .expansion
            .map_or(defaults.expansion, |table| ExpansionLimits {
                depth: limit(
                    table.depth_limit,
                    defaults.expansion.depth.map(|depth| depth as u64),
                )
                .map(|depth| usize::try_from(depth).unwrap_or(usize::MAX)),
                steps: limit(table.step_limit, defaults.expansion.steps),
            });
        Ok(Manifest {
            name: package.as_ref().and_then(|package| package.name.clone()),
            prelude,
            main: package.as_ref().and_then(|package| package.main.clone()),
            source_directories: package
                .and_then(|package| package.source_directories)
                .unwrap_or(defaults.source_directories),
            expansion,
            format: file.format.map_or(defaults.format, |table| {
                defaults
                    .format
                    .unicode_symbols(table.unicode_symbols.unwrap_or(true))
            }),
        })
    }
}
