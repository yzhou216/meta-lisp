// SPDX-FileCopyrightText: 2026 Yiyu Zhou <yiyu@yiyuzhou.io>
//
// SPDX-License-Identifier: GPL-3.0-or-later

//! The reader: a lexer whose rules come from the notation in scope, and the layout rule that
//! groups logical lines into indented blocks.  The reader is sequential and lazy, so the
//! expander can change the token rules between one line and the next.

mod layout;
mod lexer;
mod lossless;

pub use layout::{
    BlockShape, Item, Line, LineStart, NestedGroup, block_lines, next_block_line, peek_line,
    read_continuation, read_group, read_line,
};
pub use lexer::{Comment, Token, TokenKind, comments, tokens};
pub use lossless::check_lossless;

#[cfg(test)]
mod tests {
    use meta_lisp_diagnostics::SourceFile;
    use meta_lisp_tree::{TokenRule, TokenRules};

    use super::*;

    fn rules(declarations: &[TokenRule]) -> TokenRules {
        declarations
            .iter()
            .fold(TokenRules::default(), |rules, rule| rules.with(rule))
    }

    fn standard_rules() -> TokenRules {
        rules(&[
            TokenRule::Comment("--".into()),
            TokenRule::Delimiter(",".into()),
            TokenRule::Delimiter(".".into()),
            TokenRule::Bracket("[".into(), "]".into()),
            TokenRule::Bracket("{".into(), "}".into()),
        ])
    }

    fn show_item(item: &Item, rules: &TokenRules, depth: usize) -> String {
        match item {
            Item::Token(token) => match &token.kind {
                TokenKind::Integer(value) => format!("int:{value}"),
                TokenKind::Float(value) => format!("float:{value}"),
                TokenKind::Text(value) => format!("text:{value:?}"),
                TokenKind::Delimiter => format!("delim:{}", token.text),
                _ => token.text.to_string(),
            },
            Item::Parenthesized { items, .. } => format!("({})", show_items(items, rules, depth)),
            Item::Bracketed {
                open, items, close, ..
            } => {
                format!(
                    "{}{}{}",
                    open.text,
                    show_items(items, rules, depth),
                    close.text
                )
            }
            Item::Nested(nested) => {
                let lines =
                    block_lines(&nested.source, nested.start, BlockShape::of(nested), rules)
                        .expect("nested lines read");
                show_lines(&lines, rules, depth + 1)
            }
        }
    }

    fn show_items(items: &[Item], rules: &TokenRules, depth: usize) -> String {
        items
            .iter()
            .map(|item| show_item(item, rules, depth))
            .collect::<Vec<_>>()
            .join(" ")
    }

    fn show_lines(lines: &[Line], rules: &TokenRules, depth: usize) -> String {
        lines
            .iter()
            .map(|line| {
                format!(
                    "\n{}line {}",
                    "  ".repeat(depth),
                    show_items(&line.items, rules, depth)
                )
            })
            .collect()
    }

    fn read(text: &str, rules: &TokenRules) -> String {
        let source = SourceFile::new("test.mlisp", text);
        let lines = block_lines(&source, 0, BlockShape::file(&source), rules).expect("text reads");
        show_lines(&lines, rules, 0)
    }

    /// Reads a block and every block nested in it, as the expander eventually does.
    fn read_all(
        source: &std::sync::Arc<SourceFile>,
        offset: usize,
        block: BlockShape,
        rules: &TokenRules,
    ) -> meta_lisp_diagnostics::Outcome<()> {
        block_lines(source, offset, block, rules)?
            .iter()
            .flat_map(|line| line.items.iter())
            .filter_map(|item| match item {
                Item::Nested(nested) => Some(nested),
                _ => None,
            })
            .try_for_each(|nested| read_all(source, nested.start, BlockShape::of(nested), rules))
    }

    fn error(text: &str, rules: &TokenRules) -> &'static str {
        let source = SourceFile::new("test.mlisp", text);
        read_all(&source, 0, BlockShape::file(&source), rules)
            .expect_err("text fails to read")
            .code
    }

    #[test]
    fn names_run_to_whitespace_parentheses_and_quotes() {
        let none = TokenRules::default();
        assert_eq!(
            read("x+1 -> _+_ f(x) x--y", &none),
            "\nline x+1 -> _+_ f (x) x--y"
        );
        assert_eq!(
            read("f\"text\" %integer.add", &none),
            "\nline f text:\"text\" %integer.add"
        );
    }

    #[test]
    fn delimiters_split_names_except_between_holes() {
        let standard = standard_rules();
        assert_eq!(
            read("person.name f(a,b) _,_ (_, _)", &standard),
            "\nline person delim:. name f (a delim:, b) _,_ (_ delim:, _)"
        );
    }

    #[test]
    fn numbers_lex_before_delimiters() {
        let standard = standard_rules();
        assert_eq!(
            read("42 007 3.14 6.02e23 1.5E-3 3.14.x 1.x", &standard),
            "\nline int:42 int:7 float:3.14 float:602000000000000000000000 float:0.0015 float:3.14 delim:. x int:1 delim:. x"
        );
        assert_eq!(error("1e10", &standard), "malformed-number");
        assert_eq!(error("3x", &standard), "malformed-number");
        assert_eq!(error("1_000", &standard), "malformed-number");
    }

    /// Found by the reader fuzz targets: the check for an exponent looked at the byte after a
    /// fraction as if it started a character.
    #[test]
    fn a_character_of_several_bytes_after_a_fraction_is_not_split() {
        let none = TokenRules::default();
        assert_eq!(error("0.0≥", &none), "malformed-number");
        assert_eq!(error("1.5é2", &none), "malformed-number");
        assert_eq!(read("1.5 ≥", &none), "\nline float:1.5 ≥");
    }

    #[test]
    fn strings_decode_escapes() {
        let none = TokenRules::default();
        assert_eq!(
            read(r#""a\"b\\c\n\u{41}""#, &none),
            "\nline text:\"a\\\"b\\\\c\\nA\""
        );
        assert_eq!(error("\"open", &none), "unterminated-string");
        assert_eq!(error("\"a\nb\"", &none), "newline-in-string");
        assert_eq!(error(r#""\q""#, &none), "invalid-escape");
        assert_eq!(error(r#""\u{d800}""#, &none), "invalid-escape");
    }

    #[test]
    fn comments_start_only_at_token_starts() {
        let standard = standard_rules();
        assert_eq!(
            read("a -- comment (with parens\nb--c", &standard),
            "\nline a\nline b--c"
        );
        let block = rules(&[TokenRule::BlockComment("{-".into(), "-}".into())]);
        assert_eq!(
            read("a {- outer {- inner -} still -} b", &block),
            "\nline a b"
        );
    }

    #[test]
    fn longest_spelling_wins() {
        let both = rules(&[
            TokenRule::Delimiter(".".into()),
            TokenRule::Delimiter("..".into()),
        ]);
        assert_eq!(read("a..b", &both), "\nline a delim:.. b");
    }

    #[test]
    fn aliases_replace_whole_tokens() {
        let alias = rules(&[TokenRule::Alias("≤".into(), "<=".into())]);
        assert_eq!(read("a ≤ b a≤b", &alias), "\nline a <= b a≤b");
    }

    #[test]
    fn indented_lines_nest_under_the_line_above() {
        let standard = standard_rules();
        let text = "greet person =\n  title = 1\n  title\nnext = 2\n";
        assert_eq!(
            read(text, &standard),
            "\nline greet person = \n  line title = int:1\n  line title\nline next = int:2"
        );
    }

    #[test]
    fn parentheses_and_brackets_suspend_layout() {
        let standard = standard_rules();
        let text = "numbers = [ 1,\n      2, 3 ]\npair = (first,\n  second)\n";
        assert_eq!(
            read(text, &standard),
            "\nline numbers = [int:1 delim:, int:2 delim:, int:3]\nline pair = (first delim:, second)"
        );
    }

    #[test]
    fn comment_lines_take_no_part_in_layout() {
        let standard = standard_rules();
        let text = "next x =\n  -- Comment\n        -- like this one\n  y = x\n    + 1\n  y\n";
        assert_eq!(
            read(text, &standard),
            "\nline next x = \n  line y = x \n    line + int:1\n  line y"
        );
    }

    #[test]
    fn a_dedent_must_land_on_an_enclosing_column() {
        let none = TokenRules::default();
        assert_eq!(
            error("result =\n    a = 1\n  a\n", &none),
            "unmatched-indentation"
        );
        assert_eq!(
            error("  indented first line\n", &none),
            "unmatched-indentation"
        );
        assert_eq!(error("x =\n\ty\n", &none), "tab-indentation");
    }

    #[test]
    fn groups_must_balance() {
        let standard = standard_rules();
        assert_eq!(error("(a", &standard), "unclosed-group");
        assert_eq!(error("a)", &standard), "unmatched-close");
        assert_eq!(error("[a)", &standard), "mismatched-close");
    }

    #[test]
    fn comments_are_found_between_offsets() {
        let rules = rules(&[
            TokenRule::Comment("--".into()),
            TokenRule::BlockComment("{-".into(), "-}".into()),
        ]);
        let text = "-- heading\nx = \"-- not a comment\" -- after\n  {- outer {- inner -} -} y\n";
        let source = SourceFile::new("comments.mlisp", text);
        let found = comments(&source, 0, text.len(), &rules).expect("the text lexes");
        let summary: Vec<(String, bool, usize)> = found
            .iter()
            .map(|comment| (comment.body.clone(), comment.own_line, comment.column))
            .collect();
        assert_eq!(
            summary,
            [
                (" heading".to_owned(), true, 0),
                (" after".to_owned(), false, 23),
                (" outer {- inner -} ".to_owned(), true, 2),
            ]
        );
        let after_first_line = comments(&source, 11, text.len(), &rules).expect("the text lexes");
        assert_eq!(after_first_line.len(), 2);
        let first_line_only = comments(&source, 0, 11, &rules).expect("the text lexes");
        assert_eq!(first_line_only.len(), 1);
    }
}
