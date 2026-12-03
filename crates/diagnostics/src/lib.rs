// SPDX-FileCopyrightText: 2026 Yiyu Zhou <yiyu@yiyuzhou.io>
//
// SPDX-License-Identifier: GPL-3.0-or-later

//! Source files, spans into them, and the diagnostics that every stage of the compiler reports.
//! Diagnostics are plain values: a stage returns them next to its result, and only the
//! command-line tool prints them.  They implement the `miette` protocol, so any of its report
//! handlers can draw them; the command-line tool chooses which.

mod reporting;
mod serialization;

use std::{fmt, sync::Arc};

use serde::{Deserialize, Serialize};

pub use serialization::{decode_with_sources, encode_with_sources, source_reference};

/// A source file with its text and the offsets where its lines start.
#[derive(PartialEq, Eq, Hash)]
pub struct SourceFile {
    path: Arc<str>,
    text: Arc<str>,
    line_starts: Arc<[usize]>,
}

impl SourceFile {
    /// Creates a source file.  The path is used only to name the file in diagnostics.
    pub fn new(path: impl Into<Arc<str>>, text: impl Into<Arc<str>>) -> Arc<Self> {
        let text = text.into();
        let line_starts = std::iter::once(0)
            .chain(text.match_indices('\n').map(|(index, _)| index + 1))
            .collect();
        Arc::new(Self {
            path: path.into(),
            text,
            line_starts,
        })
    }

    pub fn path(&self) -> &str {
        &self.path
    }

    pub fn text(&self) -> &str {
        &self.text
    }

    /// Line and column of a byte offset, both counted from 1.  Columns count Unicode scalar
    /// values, so a column number matches what an editor shows for most text.
    pub fn location(&self, offset: usize) -> Location {
        let line_index = self
            .line_starts
            .partition_point(|&start| start <= offset)
            .saturating_sub(1);
        let line_start = self.line_starts[line_index];
        let column = self.text[line_start..offset.min(self.text.len())]
            .chars()
            .count();
        Location {
            line: line_index + 1,
            column: column + 1,
        }
    }

    /// Text of a line counted from 1, without its line ending.
    pub fn line_text(&self, line: usize) -> &str {
        let start = self.line_starts[line - 1];
        let end = self
            .line_starts
            .get(line)
            .map_or(self.text.len(), |&next| next);
        self.text[start..end].trim_end_matches(['\n', '\r'])
    }
}

impl fmt::Debug for SourceFile {
    fn fmt(&self, formatter: &mut fmt::Formatter<'_>) -> fmt::Result {
        formatter
            .debug_tuple("SourceFile")
            .field(&self.path)
            .finish()
    }
}

/// Line and column of a position, both counted from 1.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub struct Location {
    pub line: usize,
    pub column: usize,
}

/// A range of bytes in one source file.
#[derive(Clone, PartialEq, Eq, Hash)]
pub struct Span {
    source: Arc<SourceFile>,
    start: usize,
    end: usize,
}

impl Span {
    pub fn new(source: Arc<SourceFile>, start: usize, end: usize) -> Self {
        Self { source, start, end }
    }

    pub fn source(&self) -> &Arc<SourceFile> {
        &self.source
    }

    pub fn start(&self) -> usize {
        self.start
    }

    pub fn end(&self) -> usize {
        self.end
    }

    pub fn text(&self) -> &str {
        &self.source.text()[self.start..self.end]
    }

    pub fn location(&self) -> Location {
        self.source.location(self.start)
    }

    /// The smallest span that covers both spans.  Spans in different files keep the first.
    pub fn join(&self, other: &Span) -> Span {
        if Arc::ptr_eq(&self.source, &other.source) {
            Span::new(
                self.source.clone(),
                self.start.min(other.start),
                self.end.max(other.end),
            )
        } else {
            self.clone()
        }
    }
}

impl fmt::Debug for Span {
    fn fmt(&self, formatter: &mut fmt::Formatter<'_>) -> fmt::Result {
        let location = self.location();
        write!(
            formatter,
            "{}:{}:{}",
            self.source.path(),
            location.line,
            location.column
        )
    }
}

#[derive(Clone, Copy, Debug, PartialEq, Eq, PartialOrd, Ord, Hash, Serialize, Deserialize)]
pub enum Severity {
    Error,
    Warning,
}

impl fmt::Display for Severity {
    fn fmt(&self, formatter: &mut fmt::Formatter<'_>) -> fmt::Result {
        formatter.write_str(match self {
            Severity::Error => "error",
            Severity::Warning => "warning",
        })
    }
}

/// A problem found in a program, or met by the tool while it compiles one.  The code is a
/// stable, spelled-out identifier such as `unreachable-clause`, which tests match on.  The
/// notes explain what the span shows, and the hint suggests a change.
#[derive(Clone, Debug, PartialEq, Eq, Serialize)]
pub struct Diagnostic {
    pub severity: Severity,
    pub code: &'static str,
    pub message: String,
    pub span: Option<Span>,
    pub notes: Vec<String>,
    pub hint: Option<String>,
}

impl Diagnostic {
    pub fn error(code: &'static str, message: impl Into<String>) -> Self {
        Self {
            severity: Severity::Error,
            code,
            message: message.into(),
            span: None,
            notes: Vec::new(),
            hint: None,
        }
    }

    pub fn warning(code: &'static str, message: impl Into<String>) -> Self {
        Self {
            severity: Severity::Warning,
            ..Self::error(code, message)
        }
    }

    pub fn at(self, span: Span) -> Self {
        Self {
            span: Some(span),
            ..self
        }
    }

    pub fn at_optional(self, span: Option<Span>) -> Self {
        Self {
            span: span.or(self.span),
            ..self
        }
    }

    pub fn with_note(self, note: impl Into<String>) -> Self {
        Self {
            notes: self.notes.into_iter().chain([note.into()]).collect(),
            ..self
        }
    }

    pub fn with_hint(self, hint: impl Into<String>) -> Self {
        Self {
            hint: Some(hint.into()),
            ..self
        }
    }

    pub fn is_error(&self) -> bool {
        self.severity == Severity::Error
    }

    /// Renders the diagnostic in the spelled-out text format: the message, the location in
    /// words, the source line, every note, and the hint.
    pub fn render(&self) -> String {
        let header = format!("{}: {}", self.severity, self.message);
        let location = self.span.iter().flat_map(|span| {
            let place = span.location();
            [
                format!(
                    "  at {}, line {}, column {}",
                    span.source().path(),
                    place.line,
                    place.column
                ),
                format!("  {}", span.source().line_text(place.line).trim()),
            ]
        });
        let notes = self.notes.iter().map(|note| format!("  {note}"));
        let hint = self.hint.iter().map(|hint| format!("  Hint: {hint}"));
        std::iter::once(header)
            .chain(location)
            .chain(notes)
            .chain(hint)
            .collect::<Vec<_>>()
            .join("\n")
    }
}

/// Result of a stage that stops at its first error.
pub type Outcome<T> = Result<T, Box<Diagnostic>>;

#[cfg(test)]
mod tests {
    use super::*;

    #[test]
    fn locations_count_lines_and_characters_from_one() {
        let source = SourceFile::new("test.mlisp", "first\nsécond line\n");
        assert_eq!(source.location(0), Location { line: 1, column: 1 });
        assert_eq!(source.location(6), Location { line: 2, column: 1 });
        assert_eq!(source.location(9), Location { line: 2, column: 3 });
        assert_eq!(source.line_text(2), "sécond line");
    }

    #[test]
    fn rendering_spells_out_the_location() {
        let source = SourceFile::new("main.mlisp", "x = 1\ny = oops\n");
        let rendered = Diagnostic::error("unbound-name", "`oops` is not bound")
            .at(Span::new(source, 10, 14))
            .with_hint("define `oops` first")
            .render();
        assert_eq!(
            rendered,
            "error: `oops` is not bound\n  at main.mlisp, line 2, column 5\n  y = oops\n  Hint: define `oops` first"
        );
    }
}
