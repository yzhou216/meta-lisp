// SPDX-FileCopyrightText: 2026 Yiyu Zhou <yiyu@yiyuzhou.io>
//
// SPDX-License-Identifier: GPL-3.0-or-later

//! How the places of one version of a document move in the next.  When a version does not
//! check, the server keeps what it can of the analysis before: whatever lies in the lines
//! before the first difference stays where it was, whatever lies in the lines after the last
//! difference moves by the change in length, and whatever lies between is gone.  Whole lines
//! are kept, so a token that the edit touched, even at its end, is never kept.

/// Where two versions of a text differ, in whole lines.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub(crate) struct Change {
    /// Offset where the first line that differs starts, which is the same in both versions
    cut: usize,
    /// Offset in the old version where the lines after the last difference start
    old_rest: usize,
    /// The same place in the new version
    new_rest: usize,
}

impl Change {
    pub(crate) fn between(old: &str, new: &str) -> Self {
        let (old, new) = (old.as_bytes(), new.as_bytes());
        let prefix = old
            .iter()
            .zip(new)
            .take_while(|(old, new)| old == new)
            .count();
        if prefix == old.len() && prefix == new.len() {
            return Self {
                cut: old.len(),
                old_rest: old.len(),
                new_rest: new.len(),
            };
        }
        // The common suffix may not reach into the common prefix
        let room = old.len().min(new.len()) - prefix;
        let suffix = old
            .iter()
            .rev()
            .zip(new.iter().rev())
            .take(room)
            .take_while(|(old, new)| old == new)
            .count();
        let cut = old[..prefix]
            .iter()
            .rposition(|byte| *byte == b'\n')
            .map_or(0, |newline| newline + 1);
        let suffix_start = old.len() - suffix;
        let old_rest = old[suffix_start..]
            .iter()
            .position(|byte| *byte == b'\n')
            .map_or(old.len(), |newline| suffix_start + newline + 1);
        Self {
            cut,
            old_rest,
            new_rest: new.len() - (old.len() - old_rest),
        }
    }

    /// Where a stretch of the old version is in the new one, or `None` when the change
    /// touched the lines it lies on.
    pub(crate) fn kept(&self, start: usize, end: usize) -> Option<(usize, usize)> {
        if end <= self.cut {
            Some((start, end))
        } else if start >= self.old_rest {
            Some((self.moved(start), self.moved(end)))
        } else {
            None
        }
    }

    /// Where a stretch that encloses other places, such as the scope of a name, is in the new
    /// version.  An end in the changed lines moves to the end of what changed, and a start to
    /// its beginning, so that the stretch still holds everything that changed within it.
    pub(crate) fn enclosing(&self, start: usize, end: usize) -> (usize, usize) {
        let start = if start < self.old_rest {
            start.min(self.cut)
        } else {
            self.moved(start)
        };
        let end = if end <= self.cut {
            end
        } else if end >= self.old_rest {
            self.moved(end)
        } else {
            self.new_rest
        };
        (start, end)
    }

    /// The place in the new version of a place in the old version that a whole line starts
    /// at or follows, such as where some notation starts to apply, or `None` for a place in
    /// the changed lines.
    pub(crate) fn line_start(&self, offset: usize) -> Option<usize> {
        if offset <= self.cut {
            Some(offset)
        } else if offset >= self.old_rest {
            Some(self.moved(offset))
        } else {
            None
        }
    }

    /// Where the lines after the last difference start, in the old version and in the new.
    pub(crate) fn rest(&self) -> (usize, usize) {
        (self.old_rest, self.new_rest)
    }

    fn moved(&self, offset: usize) -> usize {
        offset - self.old_rest + self.new_rest
    }
}

#[cfg(test)]
mod tests {
    use super::*;

    #[test]
    fn whole_lines_around_the_change_are_kept() {
        let old = "first line\nsecond → line\nthird line\n";
        let new = "first line\nsecond → changed line\nthird line\n";
        let change = Change::between(old, new);
        // The first line is kept in place, the second is gone, and the third moves
        assert_eq!(change.kept(0, 5), Some((0, 5)));
        let second = old.find("second").expect("the text has a second line");
        assert_eq!(change.kept(second, second + 6), None);
        let third = old.find("third").expect("the text has a third line");
        let moved = new.find("third").expect("the new text has a third line");
        assert_eq!(change.kept(third, third + 5), Some((moved, moved + 5)));
        assert_eq!(change.rest(), (third, moved));
    }

    #[test]
    fn a_token_that_the_edit_extends_is_not_kept() {
        let change = Change::between("name = 1\n", "names = 1\n");
        assert_eq!(change.kept(0, 4), None);
        // The edit's own line is the whole text, so nothing moves either
        assert_eq!(change.kept(7, 8), None);
    }

    #[test]
    fn enclosing_stretches_grow_over_the_change() {
        let old = "f x =\n  x + 1\n\ng = 2\n";
        let new = "f x =\n  x + y.\n\ng = 2\n";
        let change = Change::between(old, new);
        let body_end = old.find("\n\n").expect("the text has a blank line");
        let (start, end) = change.enclosing(0, body_end);
        assert_eq!(start, 0);
        assert_eq!(
            end,
            new.find("\n\n").expect("the new text has a blank line") + 1
        );
    }

    #[test]
    fn equal_texts_keep_everything() {
        let text = "a = 1\nb = 2";
        let change = Change::between(text, text);
        assert_eq!(change.kept(6, 11), Some((6, 11)));
        assert_eq!(change.line_start(6), Some(6));
    }

    #[test]
    fn characters_of_several_bytes_are_never_split() {
        // `→` and `⇒` share their first two bytes, so the common prefix ends inside a
        // character, and the cut must still fall on a line start
        let change = Change::between("a\nx → y\nb\n", "a\nx ⇒ y\nb\n");
        assert_eq!(change.kept(0, 1), Some((0, 1)));
        assert_eq!(change.kept(2, 3), None);
        assert_eq!(change.line_start(10), Some(10));
    }
}
