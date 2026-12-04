// SPDX-FileCopyrightText: 2026 Yiyu Zhou <yiyu@yiyuzhou.io>
//
// SPDX-License-Identifier: GPL-3.0-or-later

//! The command line of `mlisp`.  The program parses it, and the build script reads its
//! definition to render the manual page and the shell completions, so this module depends on
//! clap and the standard library alone.

#[cfg(test)]
mod tests;

use std::path::PathBuf;

use clap::{Parser, Subcommand, ValueEnum, ValueHint};

/// Version with the copyright and license notice that `--version` prints after it, as the GNU
/// Coding Standards set out.
const LONG_VERSION: &str = concat!(
    env!("CARGO_PKG_VERSION"),
    "\nCopyright (C) 2026 Yiyu Zhou",
    "\nLicense GPLv3+: GNU GPL version 3 or later <https://gnu.org/licenses/gpl.html>.",
    "\nThis is free software: you are free to change and redistribute it.",
    "\nThere is NO WARRANTY, to the extent permitted by law.",
);

/// Description that `--help` and the manual page give, where `-h` gives the summary from the
/// manifest of the crate.
pub const LONG_ABOUT: &str = "\
mlisp compiles programs in Meta Lisp, a pure functional language with ML
semantics and Lisp structure.  It runs a program in its interpreter, checks
files for errors, prints the types that a file exports, the kernel terms that it
expands to, the same file in the other surface, or the file formatted,
compiles a program to a native executable through LLVM, and serves editors as a
language server.

Each command finds the package of the files that it is given: the nearest
directory, from that of the first file upwards, or from the current directory
when it is given none, that holds a manifest, mlisp.toml(5), which chooses the
prelude and the directories that imports are looked up in.  A file outside any
package starts in the standard prelude.  Every command but language-server keeps
the interface and code of each module that it compiles under build/ next to the
manifest, and every command loads an imported module from there while its
source is unchanged.

Errors and warnings go to standard error, drawn with the source around them or
narrated in plain sentences, as --diagnostics chooses.";

// Name, version and summary come from the manifest of the crate
#[derive(Parser)]
#[command(
    name = "mlisp",
    version,
    long_version = LONG_VERSION,
    about,
    long_about = LONG_ABOUT,
    subcommand_value_name = "COMMAND"
)]
pub struct Arguments {
    /// Draw errors and warnings on standard error in STYLE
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
    ///
    /// Compiles FILE, or the file that `main` in the manifest names, together with every module
    /// that it imports, evaluates it in the interpreter, and prints the value of its `main`
    /// field, or its whole value when it has no such field.  An abort, such as a failed match,
    /// ends the program with exit status 2.
    Run {
        /// Program to run, instead of the file that `main` in the manifest names
        #[arg(value_name = "FILE", value_hint = ValueHint::FilePath)]
        file: Option<PathBuf>,
    },
    /// Compile files and report their errors
    ///
    /// Compiles and evaluates each FILE as `run` does, in parallel, and prints nothing but the
    /// errors and warnings.  The exit status is that of the first file, in the order given,
    /// that has an error.
    Check {
        /// Files to check
        #[arg(value_name = "FILE", required = true, value_hint = ValueHint::FilePath)]
        files: Vec<PathBuf>,
    },
    /// Print the kernel terms that a file expands to
    ///
    /// Expands FILE, or a module of the bundled library, to the kernel forms that its notation
    /// and macros stand for, and prints them as s-expressions.  The file is not evaluated,
    /// and is type checked only for --typed, but the modules that it imports are compiled as
    /// usual, since reading it needs their notation and macros.
    Expand {
        /// File to expand
        #[arg(
            value_name = "FILE",
            required_unless_present = "library",
            value_hint = ValueHint::FilePath
        )]
        file: Option<PathBuf>,
        /// Expand MODULE of the bundled library, such as `standard/prelude`, instead of a file
        #[arg(long, value_name = "MODULE", conflicts_with = "file")]
        library: Option<String>,
        /// Print the explicitly typed terms that type checking produces, which the Lean model
        /// checks, instead of the terms before resolution
        #[arg(long)]
        typed: bool,
    },
    /// Print the inferred type of everything that a file exports
    ///
    /// Compiles FILE as `run` does and prints each field of its record, one to a line, with
    /// its inferred type scheme.
    Types {
        /// File whose exports to print
        #[arg(value_name = "FILE", value_hint = ValueHint::FilePath)]
        file: PathBuf,
    },
    /// Print a file in another surface
    ///
    /// Expands FILE and prints it in SURFACE, with its comments, and with parentheses only
    /// where the fixities in scope need them.  The result is meant for a package whose prelude
    /// reads that surface.
    Convert {
        /// Surface to write
        #[arg(long, value_name = "SURFACE")]
        to: SurfaceName,
        /// File to convert
        #[arg(value_name = "FILE", value_hint = ValueHint::FilePath)]
        file: PathBuf,
    },
    /// Compile a program to a native executable through LLVM
    ///
    /// Lowers FILE and every module that it imports to LLVM IR, compiles each module to an
    /// object file with clang, and links the objects with the runtime library.  Each module's
    /// IR and object file are kept under build/ next to the manifest, and the next build
    /// compiles again only the modules whose IR changed.  The executable prints the value of
    /// `main` and exits as `run` does.
    Build {
        /// Program to compile
        #[arg(value_name = "FILE", value_hint = ValueHint::FilePath)]
        file: PathBuf,
        /// Write the executable to OUTPUT instead of to FILE without its extension
        #[arg(long, short, value_name = "OUTPUT", value_hint = ValueHint::FilePath)]
        output: Option<PathBuf>,
        /// Write the LLVM IR of the main module instead of an executable, to FILE with the
        /// extension `.ll` unless --output names another file
        #[arg(long)]
        emit_llvm: bool,
    },
    /// Print files formatted in the surface that their package's prelude reads
    ///
    /// Formats each FILE in the surface of its package's prelude, which has to be the
    /// standard or the Lisp prelude.  A result that would expand to other kernel terms than
    /// the file does is reported as an error and never written, so formatting does not change
    /// what a program means.
    Format {
        /// Rewrite each file that is not formatted, instead of printing it
        #[arg(long, conflicts_with = "check")]
        write: bool,
        /// Report each file that is not formatted as an error, and change nothing
        #[arg(long)]
        check: bool,
        /// Files to format
        #[arg(value_name = "FILE", required = true, value_hint = ValueHint::FilePath)]
        files: Vec<PathBuf>,
    },
    /// Serve an editor through the Language Server Protocol
    ///
    /// Speaks the Language Server Protocol on standard input and output, as an editor starts
    /// it, until the editor shuts it down.  After each change to an open document, it checks
    /// every open document as `check` does, but without evaluating it, and publishes the errors
    /// and warnings of each.  Open documents are read as the editor holds them and every other
    /// file from disk, and each document's package is found as for any other command.  It
    /// formats a document as `format` does, shows the inferred type scheme of a name and the
    /// expansion of a macro call on hover, and finds where a name was bound.  It classifies
    /// every token for highlighting, as the notation in scope reads it and by what each name
    /// refers to, lists the top-level declarations of a document, and completes the names in
    /// scope and the fields of a module or record.  It reads the cache under build/ but writes
    /// no file.
    LanguageServer,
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
#[derive(Clone, Copy, Debug, PartialEq, Eq, ValueEnum)]
pub enum SurfaceName {
    /// Notation in the manner of ML and Haskell, which the standard prelude reads
    Standard,
    /// S-expressions, which the Lisp prelude reads
    Lisp,
}
