// SPDX-FileCopyrightText: 2026 Yiyu Zhou <yiyu@yiyuzhou.io>
//
// SPDX-License-Identifier: GPL-3.0-or-later

//! The `miette` protocol for diagnostics, through which a report handler draws them.  A
//! diagnostic gives its code, its severity, its hint as help, and its span as the one label,
//! in the source file that the span lies in.  The notes explain what the span shows, so they
//! are the label's text, one note to a line.  A diagnostic without a span has no label, and its
//! notes follow its message instead.  Which handler draws a diagnostic, and whether it uses
//! color, is for the program that prints it to decide.

use std::fmt;

use miette::{LabeledSpan, MietteError, MietteSpanContents, SourceCode, SourceSpan, SpanContents};

use crate::{Diagnostic, Severity, SourceFile};

impl SourceCode for SourceFile {
    /// Reads a span of the text with the lines around it, named by the file's path.
    fn read_span<'a>(
        &'a self,
        span: &SourceSpan,
        context_lines_before: usize,
        context_lines_after: usize,
    ) -> Result<Box<dyn SpanContents<'a> + 'a>, MietteError> {
        let contents = self
            .text()
            .read_span(span, context_lines_before, context_lines_after)?;
        Ok(Box::new(MietteSpanContents::new_named(
            self.path().to_owned(),
            contents.data(),
            *contents.span(),
            contents.line(),
            contents.column(),
            contents.line_count(),
        )))
    }
}

impl From<Severity> for miette::Severity {
    fn from(severity: Severity) -> Self {
        match severity {
            Severity::Error => miette::Severity::Error,
            Severity::Warning => miette::Severity::Warning,
        }
    }
}

impl fmt::Display for Diagnostic {
    /// Writes the message, which a report shows as its heading, and the notes after it on
    /// lines of their own when there is no span to label with them.
    fn fmt(&self, formatter: &mut fmt::Formatter<'_>) -> fmt::Result {
        formatter.write_str(&self.message)?;
        self.notes
            .iter()
            .filter(|_| self.span.is_none())
            .try_for_each(|note| write!(formatter, "\n{note}"))
    }
}

impl std::error::Error for Diagnostic {}

impl miette::Diagnostic for Diagnostic {
    fn code<'a>(&'a self) -> Option<Box<dyn fmt::Display + 'a>> {
        Some(Box::new(self.code))
    }

    fn severity(&self) -> Option<miette::Severity> {
        Some(self.severity.into())
    }

    fn help<'a>(&'a self) -> Option<Box<dyn fmt::Display + 'a>> {
        self.hint
            .as_ref()
            .map(|hint| Box::new(hint) as Box<dyn fmt::Display + 'a>)
    }

    fn source_code(&self) -> Option<&dyn SourceCode> {
        self.span
            .as_ref()
            .map(|span| span.source().as_ref() as &dyn SourceCode)
    }

    fn labels(&self) -> Option<Box<dyn Iterator<Item = LabeledSpan> + '_>> {
        self.span.as_ref().map(|span| {
            let text = (!self.notes.is_empty()).then(|| self.notes.join("\n"));
            let label = LabeledSpan::new_primary_with_span(
                text,
                SourceSpan::from(span.start()..span.end()),
            );
            Box::new(std::iter::once(label)) as Box<dyn Iterator<Item = LabeledSpan>>
        })
    }
}

#[cfg(test)]
mod tests {
    use miette::Diagnostic as _;

    use super::*;
    use crate::Span;

    fn unreachable_clause() -> Diagnostic {
        let source = SourceFile::new("main.mlisp", "value = match x\n  | y => 1\n  | z => 2\n");
        Diagnostic::error("unreachable-clause", "clause 2 can never be chosen")
            .at(Span::new(source, 29, 37))
            .with_note("the clauses before it already match every value it matches")
            .with_note("`y` is a new variable")
            .with_hint("did you mean a constructor?")
    }

    #[test]
    fn the_protocol_gives_the_code_severity_and_hint() {
        let diagnostic = unreachable_clause();
        let shown = |text: Option<Box<dyn fmt::Display + '_>>| text.map(|text| text.to_string());
        assert_eq!(
            shown(diagnostic.code()).as_deref(),
            Some("unreachable-clause")
        );
        assert_eq!(diagnostic.severity(), Some(miette::Severity::Error));
        assert_eq!(
            shown(diagnostic.help()).as_deref(),
            Some("did you mean a constructor?")
        );
        assert_eq!(diagnostic.to_string(), "clause 2 can never be chosen");
    }

    #[test]
    fn the_notes_label_the_span_in_its_file() {
        let diagnostic = unreachable_clause();
        let labels = diagnostic
            .labels()
            .expect("a diagnostic with a span has a label")
            .collect::<Vec<_>>();
        assert_eq!(labels.len(), 1);
        assert!(labels[0].primary());
        assert_eq!((labels[0].offset(), labels[0].len()), (29, 8));
        assert_eq!(
            labels[0].label(),
            Some(
                "the clauses before it already match every value it matches\n`y` is a new variable"
            )
        );
        let source = diagnostic
            .source_code()
            .expect("a diagnostic with a span has source code");
        let contents = source
            .read_span(labels[0].inner(), 0, 0)
            .expect("the span lies in its file");
        assert_eq!(contents.name(), Some("main.mlisp"));
        assert_eq!((contents.line(), contents.column()), (2, 2));
        assert_eq!(contents.data(), b"| z => 2");
    }

    #[test]
    fn without_a_span_the_notes_follow_the_message() {
        let diagnostic = Diagnostic::error("unreadable-file", "cannot read main.mlisp")
            .with_note("No such file or directory");
        assert!(diagnostic.labels().is_none());
        assert!(diagnostic.source_code().is_none());
        assert_eq!(
            diagnostic.to_string(),
            "cannot read main.mlisp\nNo such file or directory"
        );
    }
}
