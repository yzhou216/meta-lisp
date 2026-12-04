// SPDX-FileCopyrightText: 2026 Yiyu Zhou <yiyu@yiyuzhou.io>
//
// SPDX-License-Identifier: GPL-3.0-or-later

//! Places in a text as the compiler and the protocol count them.  The compiler counts bytes
//! from the start of a file, and the protocol counts lines from 0 and, within a line, UTF-16
//! code units, which is the one position encoding every client understands.  Symbols such as
//! `→` and `▷` take three bytes but one code unit, and a character outside the Basic
//! Multilingual Plane takes four bytes and two code units, so the two counts differ on most
//! lines of a Meta Lisp program.  The server answers every request from places it computed
//! when it checked a document, so it converts in one direction only.

use std::path::{Path, PathBuf};

use lsp_types::{Position, Range, Uri};

/// A text with the offset where each of its lines starts, so that finding the position of an
/// offset takes a search rather than a walk through the text.
pub(crate) struct Lines<'text> {
    text: &'text str,
    starts: Vec<usize>,
}

impl<'text> Lines<'text> {
    pub(crate) fn new(text: &'text str) -> Self {
        let starts = std::iter::once(0)
            .chain(text.match_indices('\n').map(|(index, _)| index + 1))
            .collect();
        Self { text, starts }
    }

    /// The position of a byte offset.  An offset inside a character counts as the start of
    /// that character, and an offset past the end as the end of the text.
    pub(crate) fn position(&self, offset: usize) -> Position {
        let offset = (0..=offset.min(self.text.len()))
            .rev()
            .find(|offset| self.text.is_char_boundary(*offset))
            .unwrap_or(0);
        let line = self
            .starts
            .partition_point(|start| *start <= offset)
            .saturating_sub(1);
        let start = self.starts.get(line).copied().unwrap_or(0);
        Position::new(clamped(line), code_units(&self.text[start..offset]))
    }

    /// The byte offset of a position, the reverse of [`Lines::position`].  A position past the
    /// end of its line is the end of the line, and a position past the last line is the end
    /// of the text.
    pub(crate) fn offset(&self, position: Position) -> usize {
        let Some(start) = usize::try_from(position.line)
            .ok()
            .and_then(|line| self.starts.get(line).copied())
        else {
            return self.text.len();
        };
        let rest = &self.text[start..];
        let line = &rest[..rest.find('\n').unwrap_or(rest.len())];
        let wanted = usize::try_from(position.character).unwrap_or(usize::MAX);
        line.char_indices()
            .scan(0, |units, (index, character)| {
                let before = *units;
                *units += character.len_utf16();
                Some((index, before))
            })
            .find(|(_, before)| *before >= wanted)
            .map_or(start + line.len(), |(index, _)| start + index)
    }

    /// The range between two byte offsets.
    pub(crate) fn range(&self, start: usize, end: usize) -> Range {
        Range::new(self.position(start), self.position(end))
    }

    /// The range that covers the whole text, which an edit replacing all of it uses.
    pub(crate) fn whole(&self) -> Range {
        self.range(0, self.text.len())
    }
}

/// The number of UTF-16 code units that a piece of text takes.
fn code_units(text: &str) -> u32 {
    clamped(text.chars().map(char::len_utf16).sum())
}

fn clamped(number: usize) -> u32 {
    number.try_into().unwrap_or(u32::MAX)
}

/// The path of a file that a `file:` URI names, or `None` for any other kind of URI, such as
/// that of an editor buffer that was never saved.
pub(crate) fn path_of(uri: &Uri) -> Option<PathBuf> {
    url::Url::parse(uri.as_str()).ok()?.to_file_path().ok()
}

/// The `file:` URI of a path, which must be absolute.
pub(crate) fn uri_of(path: &Path) -> Option<Uri> {
    url::Url::from_file_path(path).ok()?.as_str().parse().ok()
}

#[cfg(test)]
mod tests {
    use super::*;

    const TEXT: &str = "id x = x\nf → g ▷ h\n𝔸 = 1\r\nlast";

    #[test]
    fn columns_count_code_units() {
        let lines = Lines::new(TEXT);
        // `→` and `▷` take three bytes each and one code unit
        let h = TEXT.find('h').expect("the text has an h");
        assert_eq!(lines.position(h), Position::new(1, 8));
        // `𝔸` takes four bytes and two code units
        let equals = TEXT.find("= 1").expect("the text has a definition");
        assert_eq!(lines.position(equals), Position::new(2, 3));
        assert_eq!(lines.position(TEXT.len()), Position::new(3, 4));
    }

    #[test]
    fn positions_give_back_their_offsets() {
        let lines = Lines::new(TEXT);
        let h = TEXT.find('h').expect("the text has an h");
        assert_eq!(lines.offset(Position::new(1, 8)), h);
        let equals = TEXT.find("= 1").expect("the text has a definition");
        assert_eq!(lines.offset(Position::new(2, 3)), equals);
        // Past the end of a line, and past the last line
        let carriage_return = TEXT.find('\r').expect("the text has a carriage return");
        assert_eq!(lines.offset(Position::new(2, 40)), carriage_return + 1);
        assert_eq!(lines.offset(Position::new(9, 0)), TEXT.len());
    }

    #[test]
    fn offsets_inside_a_character_count_from_its_start() {
        let lines = Lines::new(TEXT);
        let second_line = TEXT.find('f').expect("the text has a second line");
        // Inside the bytes of `→`
        assert_eq!(lines.position(second_line + 3), Position::new(1, 2));
        assert_eq!(lines.position(TEXT.len() + 10), Position::new(3, 4));
    }

    #[test]
    fn line_breaks_end_lines() {
        let lines = Lines::new(TEXT);
        let carriage_return = TEXT.find('\r').expect("the text has a carriage return");
        assert_eq!(lines.position(carriage_return), Position::new(2, 6));
        assert_eq!(lines.position(carriage_return + 2), Position::new(3, 0));
        assert_eq!(
            Lines::new("one\ntwo ▷\n").whole(),
            Range::new(Position::new(0, 0), Position::new(2, 0))
        );
        assert_eq!(
            Lines::new("").whole(),
            Range::new(Position::new(0, 0), Position::new(0, 0))
        );
    }

    #[test]
    fn paths_and_uris_convert_both_ways() {
        // An absolute path as each platform writes one, with a space that the URI escapes
        let (path, written) = if cfg!(windows) {
            (
                Path::new(r"C:\Users\user\a program\main.mlisp"),
                "file:///C:/Users/user/a%20program/main.mlisp",
            )
        } else {
            (
                Path::new("/home/user/a program/main.mlisp"),
                "file:///home/user/a%20program/main.mlisp",
            )
        };
        let uri = uri_of(path).expect("an absolute path has a URI");
        assert_eq!(uri.as_str(), written);
        assert_eq!(path_of(&uri).as_deref(), Some(path));
        let untitled = "untitled:Untitled-1".parse().expect("the URI parses");
        assert_eq!(path_of(&untitled), None);
    }
}
