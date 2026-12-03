// SPDX-FileCopyrightText: 2026 Yiyu Zhou <yiyu@yiyuzhou.io>
//
// SPDX-License-Identifier: GPL-3.0-or-later

//! The command line of `mlisp`, which the program parses.

use std::path::PathBuf;

use clap::{Parser, Subcommand, ValueEnum};

#[derive(Parser)]
#[command(
    name = "mlisp",
    version,
    about = "Runs, checks, expands, converts and formats Meta Lisp programs"
)]
pub struct Arguments {
    /// How errors and warnings are drawn on standard error
    #[arg(
        long,
        global = true,
        value_enum,
        value_name = "STYLE",
        env = "MLISP_DIAGNOSTICS",
        default_value_t = Style::Graphical
    )]
    pub diagnostics: Style,
    #[command(subcommand)]
    pub command: Command,
}

#[derive(Subcommand)]
pub enum Command {
    /// Compile a program and print the value of its `main`
    Run {
        /// The program's file; the manifest's `main` when left out
        file: Option<PathBuf>,
    },
    /// Compile files and report their errors
    Check {
        /// Files to check, compiled in parallel
        #[arg(required = true)]
        files: Vec<PathBuf>,
    },
    /// Print a file's kernel terms
    Expand {
        /// The file to expand
        #[arg(required_unless_present = "library")]
        file: Option<PathBuf>,
        /// Expand a module of the bundled library, such as `standard/prelude`, instead of a file
        #[arg(long, conflicts_with = "file")]
        library: Option<String>,
        /// Print the explicitly typed terms that type checking produces, which the Lean model
        /// checks, instead of the terms before resolution
        #[arg(long)]
        typed: bool,
    },
    /// Print the inferred type of everything a file exports
    Types {
        /// The file to check
        file: PathBuf,
    },
    /// Print a file in another surface, for a project whose prelude reads that surface
    Convert {
        /// The surface to write
        #[arg(long)]
        to: SurfaceName,
        /// The file to convert
        file: PathBuf,
    },
    /// Compile a program to a native executable through LLVM, keeping each module's object
    /// file under `build/` for the next build
    Build {
        /// The program's file
        file: PathBuf,
        /// The executable to write; the file's name without its extension when left out
        #[arg(long, short)]
        output: Option<PathBuf>,
        /// Write the main module's LLVM IR instead of an executable
        #[arg(long)]
        emit_llvm: bool,
    },
    /// Print files formatted in the surface their project's prelude reads
    Format {
        /// Rewrite each file that is not formatted, instead of printing it
        #[arg(long, conflicts_with = "check")]
        write: bool,
        /// Name each file that is not formatted, and change nothing
        #[arg(long)]
        check: bool,
        /// Files to format
        #[arg(required = true)]
        files: Vec<PathBuf>,
    },
}

/// The ways `mlisp` can draw a diagnostic.
#[derive(Clone, Copy, Debug, PartialEq, Eq, ValueEnum)]
pub enum Style {
    /// Draw the source around each span, with the notes beside it
    Graphical,
    /// Describe each diagnostic in plain sentences that name every location in words
    Narrated,
}

/// The surfaces a file can be converted to.
#[derive(Clone, Copy, ValueEnum)]
pub enum SurfaceName {
    Standard,
    Lisp,
}
