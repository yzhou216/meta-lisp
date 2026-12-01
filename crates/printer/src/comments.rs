// SPDX-FileCopyrightText: 2026 Yiyu Zhou <yiyu@yiyuzhou.io>
//
// SPDX-License-Identifier: GPL-3.0-or-later

//! Comments, which kernel terms do not hold, recovered from the source around the terms.
//!
//! A comment on a line of its own belongs to the item after it, unless it is indented under
//! the item before it, and a comment after code on the same line belongs to the item that
//! code is in.  A printer places the comments of an item inside it where it can, as among
//! the lines of a block, and puts the rest just before the item; a single comment at the end
//! of a line stays at the end of the item's last line.

use meta_lisp_diagnostics::{Outcome, SourceFile, Span};
use meta_lisp_expander::ExpandedModule;
use meta_lisp_kernel::{Expression, Fragment};
use meta_lisp_reader::comments;

pub(crate) use meta_lisp_reader::Comment;

/// Where a span starts, when it is in this source file.  A span can point into another file,
/// such as the file of the rule whose template built a node, and such a span says nothing
/// about where the node is here.
pub(crate) fn start_in(source: &SourceFile, span: Option<&Span>) -> Option<usize> {
    span.filter(|span| std::ptr::eq(span.source().as_ref(), source))
        .map(Span::start)
}

/// Where a printed item is in the source.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub(crate) struct Origin {
    /// Offset of the item's first token
    pub(crate) start: usize,
    /// Offset of the first token of its last clause, which is `start` for most items
    pub(crate) last: usize,
    /// Characters before the first token on its line
    pub(crate) column: usize,
}

impl Origin {
    pub(crate) fn new(source: &SourceFile, start: usize, last: usize) -> Self {
        let text = source.text();
        let line_start = text[..start].rfind('\n').map_or(0, |newline| newline + 1);
        Self {
            start,
            last: last.max(start),
            column: text[line_start..start].chars().count(),
        }
    }

    /// Where a block line or a top-level line is, when the expander recorded it.
    pub(crate) fn of_fragment(source: &SourceFile, fragment: &Fragment) -> Option<Self> {
        let start = start_in(source, fragment.span())?;
        let last = match fragment {
            Fragment::Define {
                value: Expression::Lambda { clauses, .. },
                ..
            } => clauses
                .iter()
                .filter_map(|clause| start_in(source, clause.span.as_ref()))
                .max()
                .unwrap_or(start),
            _ => start,
        };
        Some(Self::new(source, start, last))
    }

    pub(crate) fn of_expression(source: &SourceFile, expression: &Expression) -> Option<Self> {
        start_in(source, expression.span()).map(|start| Self::new(source, start, start))
    }

    pub(crate) fn of_clause(
        source: &SourceFile,
        clause: &meta_lisp_kernel::Clause,
    ) -> Option<Self> {
        start_in(source, clause.span.as_ref()).map(|start| Self::new(source, start, start))
    }
}

/// Where a comment goes among the items of one block.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
enum Destination {
    /// Before the item, on lines of its own
    Leading(usize),
    /// Inside the item
    Inner(usize),
    /// After the last item
    Trailing,
}

/// Comments placed among the items of one block or module.
#[derive(Clone, Debug, Default)]
pub(crate) struct Placed {
    pub(crate) leading: Vec<Vec<Comment>>,
    pub(crate) inner: Vec<Vec<Comment>>,
    pub(crate) trailing: Vec<Comment>,
}

fn destination(comment: &Comment, items: &[Option<Origin>]) -> Destination {
    let known = || {
        items
            .iter()
            .enumerate()
            .filter_map(|(index, origin)| origin.map(|origin| (index, origin)))
    };
    let previous = known().rfind(|(_, origin)| origin.start <= comment.start);
    match previous {
        Some((index, origin))
            if comment.start < origin.last
                || !comment.own_line
                || comment.column > origin.column =>
        {
            Destination::Inner(index)
        }
        _ => known()
            .find(|(_, origin)| origin.start > comment.start)
            .map_or(Destination::Trailing, |(index, _)| {
                Destination::Leading(index)
            }),
    }
}

/// Comments placed among items, each given by where it is in the source when it is known.
pub(crate) fn place(comments: &[Comment], items: &[Option<Origin>]) -> Placed {
    let destinations = comments
        .iter()
        .map(|comment| (destination(comment, items), comment))
        .collect::<Vec<_>>();
    let gathered = |wanted: Destination| {
        destinations
            .iter()
            .filter(|(destination, _)| *destination == wanted)
            .map(|(_, comment)| (*comment).clone())
            .collect::<Vec<_>>()
    };
    Placed {
        leading: (0..items.len())
            .map(|index| gathered(Destination::Leading(index)))
            .collect(),
        inner: (0..items.len())
            .map(|index| gathered(Destination::Inner(index)))
            .collect(),
        trailing: gathered(Destination::Trailing),
    }
}

/// The comments of a module, each read with the token rules in effect where it is: the
/// rules the module starts with, and after each top-level step, the rules that step leaves.
pub(crate) fn module_comments(
    module: &ExpandedModule,
    fragments: &[Fragment],
) -> Outcome<Vec<Comment>> {
    let length = module.source.text().len();
    let segments = std::iter::once((0, module.notation.tokens.clone()))
        .chain(fragments.iter().filter_map(|fragment| match fragment {
            Fragment::Step {
                notation,
                span: Some(span),
                ..
            } if std::ptr::eq(span.source().as_ref(), &*module.source) => {
                Some((span.end(), notation.tokens.clone()))
            }
            _ => None,
        }))
        .collect::<Vec<_>>();
    let found = segments
        .iter()
        .enumerate()
        .map(|(index, (start, rules))| {
            let end = segments.get(index + 1).map_or(length, |(end, _)| *end);
            comments(&module.source, *start, end, rules)
        })
        .collect::<Outcome<Vec<_>>>()?;
    Ok(found.into_iter().flatten().collect())
}

/// A comment as a surface writes it, one line comment for each line of its text.
pub(crate) fn rendered(comment: &Comment, marker: &str) -> Vec<String> {
    let lines = comment
        .body
        .lines()
        .map(|line| format!("{marker}{}", line.trim_end()))
        .collect::<Vec<_>>();
    if lines.is_empty() {
        vec![marker.to_owned()]
    } else {
        lines
    }
}

/// Whether the physical line before the one that holds `offset` is blank.
pub(crate) fn blank_line_before(source: &SourceFile, offset: usize) -> bool {
    let text = source.text();
    let line_start = text[..offset].rfind('\n').map_or(0, |newline| newline + 1);
    let before = text[..line_start.saturating_sub(1)]
        .rfind('\n')
        .map_or(0, |newline| newline + 1);
    line_start > 0 && text[before..line_start - 1].trim().is_empty()
}

/// Whether the source has a blank line between two offsets.
pub(crate) fn blank_between(source: &SourceFile, start: usize, end: usize) -> bool {
    start < end && source.text()[start..end].matches('\n').count() >= 2
}

/// The lines of the comments before an item that starts at `start`, with a blank line after a
/// comment where the source has one.  Lines are not indented; an empty string is a blank
/// line.
pub(crate) fn leading_lines(
    source: &SourceFile,
    comments: &[Comment],
    start: usize,
    marker: &str,
) -> Vec<String> {
    comments
        .iter()
        .enumerate()
        .flat_map(|(index, comment)| {
            let following = comments.get(index + 1).map_or(start, |next| next.start);
            let blank = blank_between(source, comment.end, following);
            rendered(comment, marker)
                .into_iter()
                .chain(blank.then(String::new))
        })
        .collect()
}

/// Lines indented by `indent`, leaving blank lines empty.
pub(crate) fn indented(lines: &[String], indent: usize) -> Vec<String> {
    lines
        .iter()
        .map(|line| {
            if line.is_empty() {
                String::new()
            } else {
                format!("{}{line}", " ".repeat(indent))
            }
        })
        .collect()
}

/// An item's text, whose first line is not indented, with comments the printer could not
/// place inside it: a single comment at the end of a line stays at the end of the text, and
/// the others go on lines of their own before it.
pub(crate) fn with_unplaced(
    text: String,
    unplaced: &[Comment],
    indent: usize,
    marker: &str,
) -> String {
    match unplaced {
        [] => text,
        [single] if !single.own_line && !single.body.contains('\n') => {
            format!("{text} {marker}{}", single.body.trim_end())
        }
        others => {
            let lines = others
                .iter()
                .flat_map(|comment| rendered(comment, marker))
                .collect::<Vec<_>>();
            let before = indented(&lines, indent).join("\n");
            format!("{}\n{}{text}", before.trim_start(), " ".repeat(indent))
        }
    }
}

/// An item's text, whose first line is not indented, after its leading comments.
pub(crate) fn after_leading(
    source: &SourceFile,
    leading: &[Comment],
    start: usize,
    text: String,
    indent: usize,
    marker: &str,
) -> String {
    if leading.is_empty() {
        return text;
    }
    let lines = indented(&leading_lines(source, leading, start, marker), indent);
    format!(
        "{}\n{}{text}",
        lines.join("\n").trim_start(),
        " ".repeat(indent)
    )
}
