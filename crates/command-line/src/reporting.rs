// SPDX-FileCopyrightText: 2026 Yiyu Zhou <yiyu@yiyuzhou.io>
//
// SPDX-License-Identifier: GPL-3.0-or-later

//! How `mlisp` draws diagnostics on standard error.  The graphical style draws the source
//! around each span with the notes beside it, through `miette`'s graphical handler, and spells
//! out each severity as a word instead of drawing it as a symbol.  The narrated style describes
//! the same diagnostic in plain sentences that name every location in words, through its
//! narratable handler, for screen readers and for tools.
//!
//! On a terminal, graphical diagnostics are colored unless the environment turns color off, and
//! wrapped at the terminal's width.  Anywhere else they are neither, so what lands in a file or
//! a pipe is the same on every machine.

use std::{ffi::OsString, io::IsTerminal};

use clap::ValueEnum;
use meta_lisp_diagnostics::Diagnostic;
use miette::{
    GraphicalReportHandler, GraphicalTheme, NarratableReportHandler, ThemeCharacters, ThemeStyles,
};

/// The ways `mlisp` can draw a diagnostic.
#[derive(Clone, Copy, Debug, PartialEq, Eq, ValueEnum)]
pub enum Style {
    /// Draw the source around each span, with the notes beside it
    Graphical,
    /// Describe each diagnostic in plain sentences that name every location in words
    Narrated,
}

/// How diagnostics look: their style, whether they are colored, and the width they are wrapped
/// at, if any.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub struct Appearance {
    style: Style,
    colored: bool,
    width: Option<usize>,
}

impl Appearance {
    /// Diagnostics in a style, without color and without wrapping.
    pub fn new(style: Style) -> Self {
        Self {
            style,
            colored: false,
            width: None,
        }
    }

    pub fn colored(self, colored: bool) -> Self {
        Self { colored, ..self }
    }

    /// Wraps long lines at a width, or leaves them whole for `None`.
    pub fn wrapped(self, width: Option<usize>) -> Self {
        Self { width, ..self }
    }

    /// The appearance of diagnostics on standard error.  A terminal gets color, unless the
    /// environment turns it off, and lines wrapped at its width.
    pub fn for_standard_error(style: Style) -> Self {
        let standard_error = std::io::stderr();
        let terminal = standard_error.is_terminal();
        let width = terminal
            .then(|| terminal_size::terminal_size_of(&standard_error))
            .flatten()
            .map(|(terminal_size::Width(width), _)| usize::from(width));
        Self::new(style)
            .colored(colored(|name| std::env::var_os(name), terminal))
            .wrapped(width)
    }

    /// Draws a diagnostic as lines that each end with a line break and none with a space, where
    /// the handlers leave one after the gutter of an empty source line.
    pub fn render(&self, diagnostic: &Diagnostic) -> String {
        let mut text = String::new();
        let drawn = match self.style {
            Style::Graphical => self.graphical().render_report(&mut text, diagnostic),
            Style::Narrated => NarratableReportHandler::new().render_report(&mut text, diagnostic),
        };
        // A handler gives up only on a span outside its file, and the message is still worth
        // printing then
        let text = drawn.map_or_else(
            |_| format!("{}: {diagnostic}", diagnostic.severity),
            |()| text,
        );
        text.lines()
            .map(|line| format!("{}\n", line.trim_end()))
            .collect()
    }

    /// Writes a diagnostic to standard error, followed by an empty line that separates it from
    /// the next.
    pub fn print(&self, diagnostic: &Diagnostic) {
        eprintln!("{}", self.render(diagnostic));
    }

    fn graphical(&self) -> GraphicalReportHandler {
        let characters = ThemeCharacters {
            error: "error:".into(),
            warning: "warning:".into(),
            advice: "advice:".into(),
            ..ThemeCharacters::unicode()
        };
        let styles = if self.colored {
            ThemeStyles::ansi()
        } else {
            ThemeStyles::none()
        };
        let handler = GraphicalReportHandler::new_themed(GraphicalTheme { characters, styles })
            .with_links(false);
        match self.width {
            Some(width) => handler.with_width(width),
            None => handler.with_wrap_lines(false),
        }
    }
}

/// Whether diagnostics are colored, by the common conventions: `NO_COLOR` turns color off,
/// `CLICOLOR_FORCE` turns it on even outside a terminal, and `CLICOLOR=0` or a dumb terminal
/// turns it off on a terminal, which otherwise gets color.  A variable that is set to nothing
/// counts as unset.
fn colored(variable: impl Fn(&str) -> Option<OsString>, terminal: bool) -> bool {
    let set = |name: &str| variable(name).filter(|value| !value.is_empty());
    let refused = set("NO_COLOR").is_some();
    let forced = set("CLICOLOR_FORCE").is_some_and(|value| value != "0");
    let declined = set("CLICOLOR").is_some_and(|value| value == "0")
        || set("TERM").is_some_and(|term| term == "dumb");
    !refused && (forced || (terminal && !declined))
}

#[cfg(test)]
mod tests {
    use meta_lisp_diagnostics::{SourceFile, Span};

    use super::*;

    fn unreachable_clause() -> Diagnostic {
        let text =
            "value option = match option\n  | Nnoe => 0\n  | None => 1\n\nmain = value None\n";
        let start = text.find("| None").expect("the clause is in the text");
        Diagnostic::error("unreachable-clause", "clause 2 can never be chosen")
            .at(Span::new(
                SourceFile::new("main.mlisp", text),
                start,
                start + "| None => 1".len(),
            ))
            .with_note("the clauses before it already match every value it matches")
            .with_hint("`Nnoe` is not a constructor in scope; did you mean `None`?")
    }

    fn environment(variables: &[(&str, &str)]) -> impl Fn(&str) -> Option<OsString> {
        move |name: &str| {
            variables
                .iter()
                .find(|(variable, _)| *variable == name)
                .map(|(_, value)| OsString::from(value))
        }
    }

    #[test]
    fn graphical_diagnostics_draw_the_source_and_spell_out_the_severity() {
        assert_eq!(
            Appearance::new(Style::Graphical).render(&unreachable_clause()),
            "\
unreachable-clause

  error: clause 2 can never be chosen
   ╭─[main.mlisp:3:3]
 2 │   | Nnoe => 0
 3 │   | None => 1
   ·   ─────┬─────
   ·        ╰── the clauses before it already match every value it matches
 4 │
   ╰────
  help: `Nnoe` is not a constructor in scope; did you mean `None`?
"
        );
    }

    #[test]
    fn narrated_diagnostics_name_locations_in_words() {
        assert_eq!(
            Appearance::new(Style::Narrated).render(&unreachable_clause()),
            "\
clause 2 can never be chosen
    Diagnostic severity: error
Begin snippet for main.mlisp starting at line 2, column 1

snippet line 2:   | Nnoe => 0
snippet line 3:   | None => 1
    label at line 3, columns 3 to 13: the clauses before it already match every value it matches
snippet line 4:
diagnostic help: `Nnoe` is not a constructor in scope; did you mean `None`?
diagnostic code: unreachable-clause
"
        );
    }

    #[test]
    fn only_a_width_wraps_lines() {
        let long = Diagnostic::warning("unused-binding", "word ".repeat(30).trim_end());
        let lines = |appearance: Appearance| appearance.render(&long).lines().count();
        assert_eq!(lines(Appearance::new(Style::Graphical)), 3);
        assert!(lines(Appearance::new(Style::Graphical).wrapped(Some(40))) > 3);
    }

    #[test]
    fn color_follows_the_terminal_and_the_conventions() {
        let colored_with =
            |variables: &[(&str, &str)], terminal| colored(environment(variables), terminal);
        assert!(colored_with(&[], true));
        assert!(!colored_with(&[], false));
        assert!(!colored_with(&[("NO_COLOR", "1")], true));
        assert!(colored_with(&[("NO_COLOR", "")], true));
        assert!(!colored_with(
            &[("NO_COLOR", "1"), ("CLICOLOR_FORCE", "1")],
            true
        ));
        assert!(colored_with(&[("CLICOLOR_FORCE", "1")], false));
        assert!(!colored_with(&[("CLICOLOR_FORCE", "0")], false));
        assert!(!colored_with(&[("CLICOLOR", "0")], true));
        assert!(colored_with(&[("CLICOLOR", "1")], true));
        assert!(!colored_with(&[("TERM", "dumb")], true));
        assert!(colored_with(
            &[("TERM", "dumb"), ("CLICOLOR_FORCE", "1")],
            true
        ));
    }
}
