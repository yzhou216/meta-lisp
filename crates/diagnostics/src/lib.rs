// SPDX-FileCopyrightText: 2026 Yiyu Zhou <yiyu@yiyuzhou.io>
//
// SPDX-License-Identifier: GPL-3.0-or-later

//! Source files, spans into them, and the diagnostics that every stage of the compiler reports.
//! Diagnostics are plain values: a stage returns them next to its result, and only the
//! command-line tool prints them.  They implement the `miette` protocol, so any of its report
//! handlers can draw them; the command-line tool chooses which.

mod reporting;
mod serialization;

use std::{
    fmt,
    hash::{DefaultHasher, Hash, Hasher},
    sync::Arc,
};

use serde::{Deserialize, Serialize};

pub use serialization::{
    decode_with_sources, encode_with_sources, encode_without_positions, positions_omitted,
    source_reference,
};

/// A source file with its text, the offsets where its lines start and a name for each line.
#[derive(PartialEq, Eq, Hash)]
pub struct SourceFile {
    path: Arc<str>,
    text: Arc<str>,
    line_starts: Arc<[usize]>,
    /// For each line, a hash of its text without trailing whitespace and of how many earlier
    /// lines have the same text, which edits to other lines leave alone
    line_names: Arc<[u64]>,
}

impl SourceFile {
    /// Creates a source file.  The path is used only to name the file in diagnostics.
    pub fn new(path: impl Into<Arc<str>>, text: impl Into<Arc<str>>) -> Arc<Self> {
        let text = text.into();
        let line_starts: Arc<[usize]> = std::iter::once(0)
            .chain(text.match_indices('\n').map(|(index, _)| index + 1))
            .collect();
        let line_names = line_names(&text, &line_starts);
        Arc::new(Self {
            path: path.into(),
            text,
            line_starts,
            line_names,
        })
    }

    pub fn path(&self) -> &str {
        &self.path
    }

    pub fn text(&self) -> &str {
        &self.text
    }

    /// A name for a place in the file that edits to other lines leave alone: the name of its
    /// line, from the line's text and how many earlier lines have the same text, and its byte
    /// offset from the start of the line.  Scopes that must not change when unrelated text
    /// moves are named by it rather than by a byte offset into the file.
    pub fn anchor(&self, offset: usize) -> (u64, usize) {
        let line_index = self.line_index(offset);
        (
            self.line_names[line_index],
            offset - self.line_starts[line_index],
        )
    }

    fn line_index(&self, offset: usize) -> usize {
        self.line_starts
            .partition_point(|&start| start <= offset)
            .saturating_sub(1)
    }

    /// Line and column of a byte offset, both counted from 1.  Columns count Unicode scalar
    /// values, so a column number matches what an editor shows for most text.
    pub fn location(&self, offset: usize) -> Location {
        let line_index = self.line_index(offset);
        let line_start = self.line_starts[line_index];
        let column = self.text[line_start..offset.min(self.text.len())]
            .chars()
            .count();
        Location {
            line: line_index + 1,
            column: column + 1,
        }
    }
}

/// The name of each line of a text: a hash of the line without trailing whitespace and of how
/// many earlier lines read the same, so that equal lines get different names.
fn line_names(text: &str, line_starts: &[usize]) -> Arc<[u64]> {
    let ends = line_starts
        .iter()
        .skip(1)
        .copied()
        .chain(std::iter::once(text.len()));
    line_starts
        .iter()
        .zip(ends)
        .scan(
            std::collections::HashMap::<&str, usize>::new(),
            |seen, (start, end)| {
                let line = text[*start..end].trim_end();
                let occurrence = seen.get(line).copied().unwrap_or(0);
                seen.insert(line, occurrence + 1);
                let mut hasher = DefaultHasher::new();
                (line, occurrence).hash(&mut hasher);
                Some(hasher.finish())
            },
        )
        .collect()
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

    /// Renders the diagnostic as plain narrated text, with every location in words and no
    /// drawing or color, for tests and logs.  No line ends with a space.  The command-line tool
    /// chooses its own handler for what it prints.
    pub fn render(&self) -> String {
        let mut text = String::new();
        let text = miette::NarratableReportHandler::new()
            .render_report(&mut text, self)
            .map_or_else(|_| self.to_string(), |()| text);
        text.lines()
            .map(|line| format!("{}\n", line.trim_end()))
            .collect()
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
    }

    #[test]
    fn anchors_stay_when_other_lines_move() {
        let text = "a = 1\nb = a\nb = a\n";
        let moved = "-- a comment\n\na = 1\nb  =  0\nb = a\nb = a\n";
        let first = SourceFile::new("file.mlisp", text);
        let second = SourceFile::new("file.mlisp", moved);
        // The two equal lines get different names, which an earlier line of other text keeps
        assert_ne!(first.anchor(6), first.anchor(12));
        assert_eq!(first.anchor(6), second.anchor(28));
        assert_eq!(first.anchor(14), second.anchor(36));
        assert_eq!(first.anchor(14).1, 2);
    }

    #[test]
    fn rendering_narrates_the_location() {
        let source = SourceFile::new("main.mlisp", "x = 1\ny = oops\n");
        let rendered = Diagnostic::error("unbound-name", "`oops` is not bound")
            .at(Span::new(source, 10, 14))
            .with_note("no definition of `oops` is in scope")
            .with_hint("define `oops` first")
            .render();
        assert_eq!(
            rendered,
            "`oops` is not bound
    Diagnostic severity: error
Begin snippet for main.mlisp starting at line 1, column 1

snippet line 1: x = 1
snippet line 2: y = oops
    label at line 2, columns 5 to 8: no definition of `oops` is in scope
diagnostic help: define `oops` first
diagnostic code: unbound-name
"
        );
    }
}
