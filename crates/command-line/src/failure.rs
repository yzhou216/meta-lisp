// SPDX-FileCopyrightText: 2026 Yiyu Zhou <yiyu@yiyuzhou.io>
//
// SPDX-License-Identifier: GPL-3.0-or-later

//! Failures of the tool itself, as opposed to errors in the program it was given: a file it
//! cannot read or write, a missing runtime library, or a native compiler that fails.  Each is a
//! diagnostic without a span, so it prints the way the compiler's diagnostics do, and the
//! reason the system gives is its note.

use std::path::Path;

use meta_lisp_diagnostics::Diagnostic;

/// A failure with a code and a message, and the system's reason as its note.
pub fn failure(
    code: &'static str,
    message: impl Into<String>,
    reason: impl ToString,
) -> Box<Diagnostic> {
    Box::new(Diagnostic::error(code, message).with_note(reason.to_string()))
}

/// A file that cannot be read.
pub fn unreadable(path: &Path, reason: std::io::Error) -> Box<Diagnostic> {
    failure(
        "unreadable-file",
        format!("cannot read {}", path.display()),
        reason,
    )
}

/// A file or directory that cannot be written, created or removed, as `action` says.
pub fn unwritable(action: &str, path: &Path, reason: std::io::Error) -> Box<Diagnostic> {
    failure(
        "unwritable-file",
        format!("cannot {action} {}", path.display()),
        reason,
    )
}
