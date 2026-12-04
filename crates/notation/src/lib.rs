// SPDX-FileCopyrightText: 2026 Yiyu Zhou <yiyu@yiyuzhou.io>
//
// SPDX-License-Identifier: GPL-3.0-or-later

//! The notation parser.  It reads the items of a line with the notation in scope (syntax rules
//! and fixity declarations) and produces `Syntax`, instantiating rule templates with hygiene
//! scopes on the way.

mod cursor;
mod lookup;
mod parser;
mod pieces;
mod template;

use std::sync::Arc;

use meta_lisp_diagnostics::Outcome;
use meta_lisp_reader::Item;
use meta_lisp_tree::Syntax;

pub use parser::{Context, Macros};
pub use pieces::parse_pieces;
pub use template::{Bindings, Matched, instantiate};

/// Reads a line of a block, which is a binding when a binding rule reads all of it and an
/// expression otherwise.  `end` is the source offset just after the line.
pub fn parse_line(items: Arc<[Item]>, end: usize, context: &Context) -> Outcome<Syntax> {
    parser::Parser::new(context)
        .line(items, end)
        .map_err(|failure| failure.diagnostic)
}

/// Reads items as one expression that uses all of them.
pub fn parse_expression(items: Arc<[Item]>, end: usize, context: &Context) -> Outcome<Syntax> {
    parser::Parser::new(context)
        .whole_expression(items, end)
        .map_err(|failure| failure.diagnostic)
}

#[cfg(test)]
mod tests {
    use std::sync::Arc;

    use meta_lisp_diagnostics::SourceFile;
    use meta_lisp_reader::{BlockShape, block_lines};
    use meta_lisp_tree::{
        Associativity, Fixity, Level, NotationBinding, NotationScope, Piece, Repeat, ScopeSet,
        Symbol, SyntaxRule, TokenRule, mixfix_elements,
    };

    use super::*;

    fn fixity(spelling: &str, associativity: Associativity, level: u32) -> NotationBinding {
        NotationBinding::Fixity(Fixity {
            spelling: Symbol::from(spelling),
            associativity,
            level,
            elements: mixfix_elements(spelling).expect("a mixfix name"),
            origin: None,
        })
    }

    fn standard() -> NotationScope {
        NotationScope::starting().apply_all(&[
            NotationBinding::Token(TokenRule::Delimiter(",".into())),
            NotationBinding::Token(TokenRule::Bracket("[".into(), "]".into())),
            fixity("_,_", Associativity::Right, 0),
            fixity("_|>_", Associativity::Left, 1),
            fixity("_==_", Associativity::None, 4),
            fixity("_::_", Associativity::Right, 5),
            fixity("_<>_", Associativity::Right, 6),
            fixity("_+_", Associativity::Left, 6),
            fixity("_-_", Associativity::Left, 6),
            fixity("_*_", Associativity::Left, 7),
            fixity("-_", Associativity::Prefix, 10),
            fixity("if_then_else_", Associativity::Prefix, 0),
        ])
    }

    fn hole(name: &str, category: &str, repeat: Repeat) -> Piece {
        Piece::Hole {
            name: name.into(),
            category: category.into(),
            repeat,
        }
    }

    fn literal(text: &str) -> Piece {
        Piece::Literal(text.into())
    }

    /// A rule whose template is read in the given scope, as a `syntax` line reads it.
    fn rule(
        scope: &NotationScope,
        category: &str,
        pieces: Vec<Piece>,
        template: &str,
    ) -> NotationBinding {
        let source = SourceFile::new("template.mlisp", template);
        let context = Context {
            scope: Arc::new(scope.clone()),
            scopes: ScopeSet::empty(),
            source: source.clone(),
            macros: None,
        };
        let lines = block_lines(&source, 0, BlockShape::file(&source), &scope.tokens)
            .expect("template reads");
        let template = parse_expression(lines[0].items.clone(), lines[0].end, &context)
            .expect("template parses");
        NotationBinding::Rule(Arc::new(SyntaxRule {
            category: category.into(),
            level: Level::Number(0),
            pieces: pieces.into(),
            template,
            definition_scopes: ScopeSet::empty(),
            origin: None,
        }))
    }

    fn with_rules(scope: NotationScope) -> NotationScope {
        let lambda = rule(
            &scope,
            "expression",
            vec![
                hole("patterns", "pattern", Repeat::OneOrMore),
                literal("=>"),
                hole("body", "block", Repeat::One),
            ],
            "(%lambda (%clause (patterns) body))",
        );
        let scope = scope.apply(&lambda);
        let list = rule(
            &scope,
            "expression",
            vec![
                literal("["),
                Piece::Separated {
                    name: "elements".into(),
                    category: "expression".into(),
                    separator: ",".into(),
                },
                literal("]"),
            ],
            "(%list elements)",
        );
        let scope = scope.apply(&list);
        let definition = rule(
            &scope,
            "binding",
            vec![
                hole("left", "pattern", Repeat::OneOrMore),
                Piece::Group {
                    name: Some("guard".into()),
                    alternatives: Arc::from([Arc::from([
                        literal("when"),
                        hole("condition", "expression", Repeat::One),
                    ])]),
                    repeat: Repeat::Optional,
                },
                literal("="),
                hole("body", "block", Repeat::One),
            ],
            "(%define (left) (%each guard (%when condition True)) body)",
        );
        let scope = scope.apply(&definition);
        let clauses = rule(
            &scope,
            "expression",
            vec![Piece::Group {
                name: Some("clauses".into()),
                alternatives: Arc::from([Arc::from([
                    literal("|"),
                    hole("patterns", "pattern", Repeat::OneOrMore),
                    literal("=>"),
                    hole("body", "block", Repeat::One),
                ])]),
                repeat: Repeat::OneOrMore,
            }],
            "(%lambda (%each clauses (%clause (patterns) body)))",
        );
        scope.apply(&clauses)
    }

    fn parse(scope: &NotationScope, text: &str) -> Outcome<String> {
        let source = SourceFile::new("test.mlisp", text);
        let context = Context {
            scope: Arc::new(scope.clone()),
            scopes: ScopeSet::empty(),
            source: source.clone(),
            macros: None,
        };
        let lines = block_lines(&source, 0, BlockShape::file(&source), &scope.tokens)?;
        parse_line(lines[0].items.clone(), lines[0].end, &context).map(|syntax| syntax.to_string())
    }

    fn shows(scope: &NotationScope, text: &str) -> String {
        parse(scope, text).unwrap_or_else(|error| panic!("{text}: {}", error.render()))
    }

    #[test]
    fn precedence_and_associativity() {
        let scope = standard();
        assert_eq!(shows(&scope, "1 + 2 * 3"), "(_+_ 1 (_*_ 2 3))");
        assert_eq!(shows(&scope, "a - b - c"), "(_-_ (_-_ a b) c)");
        assert_eq!(shows(&scope, "a :: b :: c"), "(_::_ a (_::_ b c))");
        assert_eq!(shows(&scope, "f x + g y"), "(_+_ (f x) (g y))");
        assert_eq!(shows(&scope, "- f x"), "(-_ (f x))");
        assert_eq!(shows(&scope, "f - x"), "(_-_ f x)");
        assert_eq!(shows(&scope, "- 1 + 2"), "(_+_ (-_ 1) 2)");
        assert_eq!(shows(&scope, "x |> f |> g"), "(_|>_ (_|>_ x f) g)");
        assert_eq!(shows(&scope, "(a, b, c)"), "(_,_ a (_,_ b c))");
        assert_eq!(shows(&scope, "(f x)"), "(f x)");
    }

    #[test]
    fn prefix_mixfix_operators_nest_to_the_right() {
        let scope = standard();
        assert_eq!(
            shows(&scope, "if a then b else if c then d else e + 1"),
            "(if_then_else_ a b (if_then_else_ c d (_+_ e 1)))"
        );
        assert_eq!(
            shows(&scope, "f if a then b else c"),
            "(f (if_then_else_ a b c))"
        );
    }

    #[test]
    fn same_level_conflicts_need_parentheses() {
        let scope = standard();
        assert!(parse(&scope, "a == b == c").is_err());
        assert!(parse(&scope, "a <> b + c").is_err());
        assert!(parse(&scope, "a + b <> c").is_err());
        assert_eq!(shows(&scope, "(a + b) <> c"), "(_<>_ (_+_ a b) c)");
        assert!(parse(&scope, "if a then b").is_err());
    }

    #[test]
    fn rules_and_the_cover_grammar() {
        let scope = with_rules(standard());
        assert_eq!(
            shows(&scope, "x y => x + y"),
            "(%lambda (%clause (x y) (_+_ x y)))"
        );
        assert_eq!(
            shows(&scope, "map (x => x * 2) xs"),
            "(map (%lambda (%clause (x) (_*_ x 2))) xs)"
        );
        assert_eq!(
            shows(&scope, "head :: tail => head"),
            "(%lambda (%clause (_::_ head tail) head))"
        );
        assert_eq!(
            shows(&scope, "[1, 2 + 3, f x]"),
            "(%list 1 (_+_ 2 3) (f x))"
        );
        assert_eq!(shows(&scope, "[]"), "(%list)");
        assert_eq!(
            shows(&scope, "[[1], [2, 3]]"),
            "(%list (%list 1) (%list 2 3))"
        );
    }

    #[test]
    fn definition_lines_reinterpret_their_left_side() {
        let scope = with_rules(standard());
        assert_eq!(shows(&scope, "size = 3"), "(%define (size) 3)");
        assert_eq!(
            shows(&scope, "insert x Leaf = x"),
            "(%define (insert x Leaf) x)"
        );
        assert_eq!(shows(&scope, "x |> f = f x"), "(%define (_|>_ x f) (f x))");
        assert_eq!(
            shows(&scope, "insert x y when x == y = y"),
            "(%define (insert x y) (%when (_==_ x y) True) y)"
        );
        assert_eq!(shows(&scope, "f x"), "(f x)");
    }

    #[test]
    fn multi_clause_lambdas_end_at_the_next_bar() {
        let scope = with_rules(standard());
        assert_eq!(
            shows(&scope, "describe = | 0 => \"none\" | n => f n"),
            "(%define (describe) (%lambda (%clause (0) \"none\") (%clause (n) (f n))))"
        );
        assert_eq!(
            shows(
                &scope,
                "area s = match s | Circle r => r * r | Square w => w"
            ),
            "(%define (area s) (match s (%lambda (%clause (Circle r) (_*_ r r)) (%clause (Square w) w))))"
        );
    }

    #[test]
    fn an_ellipsis_repeats_the_item_before_it() {
        let scope = standard().apply(&NotationBinding::Token(TokenRule::Delimiter("...".into())));
        let cases = rule(
            &scope,
            "expression",
            vec![
                literal("cases"),
                Piece::Group {
                    name: Some("clauses".into()),
                    alternatives: Arc::from([Arc::from([
                        literal("|"),
                        hole("patterns", "pattern", Repeat::OneOrMore),
                        Piece::Group {
                            name: None,
                            alternatives: Arc::from([Arc::from([
                                literal("when"),
                                hole("guard", "expression", Repeat::One),
                            ])]),
                            repeat: Repeat::Optional,
                        },
                        literal("=>"),
                        hole("body", "block", Repeat::One),
                    ])]),
                    repeat: Repeat::OneOrMore,
                },
            ],
            "%lambda (%clause (patterns ...) guard body) ...",
        );
        let scope = scope.apply(&cases);
        assert_eq!(
            shows(&scope, "cases | x y => x | 0 n when n == 0 => n"),
            "(%lambda (%clause (x y) x) (%clause (0 n) (_==_ n 0) n))"
        );
        let nothing_repeated = rule(
            &scope,
            "expression",
            vec![
                literal("both"),
                hole("items", "expression", Repeat::OneOrMore),
            ],
            "f ... items",
        );
        assert!(parse(&scope.apply(&nothing_repeated), "both 1").is_err());
    }

    /// Found while fuzzing: a rule that reads a whole group and then fails, as an annotation
    /// rule does on a group without `:`, left the plain reading to read every group inside it
    /// again, so each level of nesting doubled the time.  Forty levels would take hours.
    #[test]
    fn nested_groups_are_read_once() {
        let annotation = |scope: &NotationScope, open: &str, close: &str| {
            rule(
                scope,
                "expression",
                vec![
                    literal(open),
                    hole("subject", "expression", Repeat::One),
                    literal(":"),
                    hole("annotation", "type", Repeat::One),
                    literal(close),
                ],
                "(%annotate subject annotation)",
            )
        };
        let scope = with_rules(standard());
        let scope = scope
            .apply(&annotation(&scope, "(", ")"))
            .apply(&annotation(&scope, "[", "]"));
        let depth = 40;
        let parenthesized = format!("{}1{}", "(".repeat(depth), ")".repeat(depth));
        assert_eq!(shows(&scope, &parenthesized), "(1)");
        let bracketed = format!("{}1{}", "[".repeat(depth), "]".repeat(depth));
        assert!(shows(&scope, &bracketed).starts_with("(%list (%list"));
    }
}
