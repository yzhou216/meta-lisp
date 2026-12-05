// SPDX-FileCopyrightText: 2026 Yiyu Zhou <yiyu@yiyuzhou.io>
//
// SPDX-License-Identifier: GPL-3.0-or-later

//! Property tests of surface conversion, one for each syntax rule of the standard layer,
//! `library/standard/notation.mlisp`, and of the Lisp layer, `library/lisp/notation.mlisp` with
//! the variadic operators that it opens.  A program is a random well-typed program built around
//! the rule under test and written in the layer under test: the Lisp surface, where every
//! application is explicit, or the standard surface, with parentheses around every operator
//! application, which conversion leaves out where the fixities allow.  Its `main` is an
//! expression of type `Integer` whose outermost form is the rule's, and the top-level items before
//! it hold what a rule of bindings defines: a function by clauses, a signature, a data type, a
//! type alias, an operator with its fixity, a macro, a syntax rule, or an `alias`, `hide` or
//! `open` line.  A rule
//! that only one layer has is written in the other layer as the forms it means, such as an `if`
//! chain for the Lisp layer's `cond`.  The program is converted to the other surface, back, and
//! to the other surface again: every version must compute the same value, the third conversion
//! must give the text of the first, and formatting what conversion wrote must change nothing.
//!
//! The rules whose forms the other surface cannot write, which the status page lists under
//! surface conversion, are checked to be refused with the `unconvertible` error instead: token
//! rules; syntax rules with a level, annotated patterns, record types, anonymous functions of
//! several clauses and several parameters, and a quoted binding line, whose tree holds a kernel
//! form, for the Lisp surface; and as-patterns and a quoted part of an operator for the standard
//! surface.
//!
//! `PROPTEST_CASES` sets the number of programs for each rule and layer.  The default, 16,
//! keeps the test suite quick.  Milestone M4 asks for 10,000, which an optimized build runs
//! with `PROPTEST_CASES=10000 cargo test --release -p meta-lisp-driver --lib properties`.

use std::{
    cell::RefCell,
    collections::hash_map::DefaultHasher,
    hash::{Hash, Hasher},
};

use proptest::{
    prelude::*,
    sample::select,
    test_runner::{Config, TestCaseError, TestRunner},
};

use super::*;

mod programs;
mod strategies;

use programs::*;
use strategies::*;

/// A syntax rule of the layers that the generated programs use, by the form it writes.
#[derive(Clone, Copy, Debug)]
enum Rule {
    Add,
    Subtract,
    Multiply,
    Divide,
    Negate,
    If,
    Cond,
    Let,
    LetMany,
    Lambda,
    LambdaMany,
    Pair,
    List,
    Cons,
    Variadic,
    Record,
    Update,
    Punning,
    Guard,
    Match,
    PairPattern,
    ListPattern,
    OptionPattern,
    Pipe,
    Compose,
    Sequence,
    Annotation,
    Float,
    String,
    Append,
    Quotation,
    Less,
    Equal,
    NotEqual,
    LessOrEqual,
    Greater,
    GreaterOrEqual,
    And,
    Or,
    Not,
    Definition,
    Signature,
    DataType,
    TypeAlias,
    InfixLeft,
    InfixRight,
    Infix,
    Prefix,
    Postfix,
    Macro,
    Syntax,
    Alias,
    Hide,
    Open,
}

const RULES: [Rule; 54] = [
    Rule::Add,
    Rule::Subtract,
    Rule::Multiply,
    Rule::Divide,
    Rule::Negate,
    Rule::If,
    Rule::Cond,
    Rule::Let,
    Rule::LetMany,
    Rule::Lambda,
    Rule::LambdaMany,
    Rule::Pair,
    Rule::List,
    Rule::Cons,
    Rule::Variadic,
    Rule::Record,
    Rule::Update,
    Rule::Punning,
    Rule::Guard,
    Rule::Match,
    Rule::PairPattern,
    Rule::ListPattern,
    Rule::OptionPattern,
    Rule::Pipe,
    Rule::Compose,
    Rule::Sequence,
    Rule::Annotation,
    Rule::Float,
    Rule::String,
    Rule::Append,
    Rule::Quotation,
    Rule::Less,
    Rule::Equal,
    Rule::NotEqual,
    Rule::LessOrEqual,
    Rule::Greater,
    Rule::GreaterOrEqual,
    Rule::And,
    Rule::Or,
    Rule::Not,
    Rule::Definition,
    Rule::Signature,
    Rule::DataType,
    Rule::TypeAlias,
    Rule::InfixLeft,
    Rule::InfixRight,
    Rule::Infix,
    Rule::Prefix,
    Rule::Postfix,
    Rule::Macro,
    Rule::Syntax,
    Rule::Alias,
    Rule::Hide,
    Rule::Open,
];

/// A program whose `main` is the expression of a rule, or that defines what a rule of bindings
/// defines and uses it.  A rule of truth values is the condition of an `if`.
fn rooted(rule: Rule) -> BoxedStrategy<Program> {
    let inner = number();
    let boxed = |number: Number| Box::new(number);
    let name = || select(VARIABLES);
    let pair = || (inner.clone(), inner.clone());
    let truth = || truth(inner.clone());
    let condition = move |strategy: BoxedStrategy<Truth>| {
        expression(
            (strategy, pair())
                .prop_map(move |(condition, (x, y))| {
                    Number::If(Box::new(condition), boxed(x), boxed(y))
                })
                .boxed(),
        )
    };
    let compared = move |make: fn(Box<Number>, Box<Number>) -> Truth| {
        condition(
            pair()
                .prop_map(move |(x, y)| make(Box::new(x), Box::new(y)))
                .boxed(),
        )
    };
    let distinct_names =
        |count: usize| proptest::sample::subsequence(VARIABLES.to_vec(), count).prop_shuffle();
    let matched = |strategy: BoxedStrategy<Match>| {
        expression(
            strategy
                .prop_map(|matched| Number::Match(Box::new(matched)))
                .boxed(),
        )
    };
    match rule {
        Rule::Add => expression(
            pair()
                .prop_map(move |(x, y)| Number::Add(boxed(x), boxed(y)))
                .boxed(),
        ),
        Rule::Subtract => expression(
            pair()
                .prop_map(move |(x, y)| Number::Subtract(boxed(x), boxed(y)))
                .boxed(),
        ),
        Rule::Multiply => expression(
            pair()
                .prop_map(move |(x, y)| Number::Multiply(boxed(x), boxed(y)))
                .boxed(),
        ),
        Rule::Divide => expression(
            pair()
                .prop_map(move |(x, y)| Number::Divide(boxed(x), boxed(y)))
                .boxed(),
        ),
        Rule::Negate => expression(
            inner
                .clone()
                .prop_map(move |x| Number::Negate(boxed(x)))
                .boxed(),
        ),
        Rule::If => condition(truth()),
        Rule::Cond => expression(
            (
                proptest::collection::vec((truth(), inner.clone()), 1..4),
                inner.clone(),
            )
                .prop_map(move |(clauses, otherwise)| Number::Cond(clauses, boxed(otherwise)))
                .boxed(),
        ),
        Rule::Let => expression(
            (name(), pair())
                .prop_map(move |(name, (value, body))| Number::Let(name, boxed(value), boxed(body)))
                .boxed(),
        ),
        Rule::LetMany => expression(
            (
                (2usize..4).prop_flat_map(distinct_names),
                proptest::collection::vec(inner.clone(), 3),
                inner.clone(),
            )
                .prop_map(move |(names, values, body)| {
                    let bound = names.clone();
                    Number::LetMany(
                        names
                            .into_iter()
                            .zip(values)
                            .map(|(name, value)| {
                                (
                                    name,
                                    value.without_variables(&|variable| bound.contains(&variable)),
                                )
                            })
                            .collect(),
                        boxed(body),
                    )
                })
                .boxed(),
        ),
        Rule::Lambda => expression(
            (name(), pair())
                .prop_map(move |(name, (body, argument))| {
                    Number::Apply(name, boxed(body), boxed(argument))
                })
                .boxed(),
        ),
        Rule::LambdaMany => expression(
            (distinct_names(2), inner.clone(), pair())
                .prop_map(move |(names, body, (x, y))| {
                    Number::ApplyTwo(names[0], names[1], boxed(body), boxed(x), boxed(y))
                })
                .boxed(),
        ),
        Rule::Pair => expression(
            pair()
                .prop_map(move |(x, y)| Number::First(boxed(x), boxed(y)))
                .boxed(),
        ),
        Rule::List => expression(
            proptest::collection::vec(inner.clone(), 0..4)
                .prop_map(Number::Sum)
                .boxed(),
        ),
        Rule::Cons => expression(
            (
                any::<bool>(),
                inner.clone(),
                proptest::collection::vec(inner.clone(), 0..3),
            )
                .prop_map(move |(alias, head, tail)| Number::Cons(alias, boxed(head), tail))
                .boxed(),
        ),
        Rule::Variadic => {
            let arithmetic = prop_oneof![Just(Arithmetic::Add), Just(Arithmetic::Multiply)];
            prop_oneof![
                expression(
                    (arithmetic, proptest::collection::vec(inner.clone(), 0..5))
                        .prop_map(|(operator, operands)| Number::Chain(operator, operands))
                        .boxed()
                ),
                condition(
                    (any::<bool>(), proptest::collection::vec(truth(), 0..5))
                        .prop_map(|(conjunction, operands)| Truth::Chain(conjunction, operands))
                        .boxed()
                ),
            ]
            .boxed()
        }
        Rule::Record => expression(
            pair()
                .prop_map(move |(x, y)| Number::Field(boxed(x), boxed(y)))
                .boxed(),
        ),
        Rule::Update => expression(
            (
                pair(),
                proptest::sample::subsequence(vec!["a", "m"], 1..=2),
                proptest::collection::vec(proptest::option::weighted(0.7, inner.clone()), 2),
                select(vec!["a", "m"]),
            )
                .prop_map(
                    move |((first, second), labels, values, projected)| Number::Update {
                        first: boxed(first),
                        second: boxed(second),
                        changes: labels
                            .into_iter()
                            .zip(values)
                            .map(|(label, value)| match (label, value) {
                                // Only `a` is a variable, which a punned change names
                                ("m", None) => ("m", Some(Number::Literal(0))),
                                other => other,
                            })
                            .collect(),
                        projected,
                    },
                )
                .boxed(),
        ),
        Rule::Punning => expression(
            (name(), inner.clone())
                .prop_map(move |(name, x)| Number::Punned(name, boxed(x)))
                .boxed(),
        ),
        Rule::Guard => expression(
            (pair(), pair())
                .prop_map(move |((limit, small), (large, subject))| Number::Guarded {
                    limit: boxed(limit),
                    small: boxed(small),
                    large: boxed(large),
                    subject: boxed(subject),
                })
                .boxed(),
        ),
        Rule::Match => matched(integer_match(inner.clone())),
        Rule::PairPattern => matched(pair_match(inner.clone())),
        Rule::ListPattern => matched(list_match(inner.clone())),
        Rule::OptionPattern => matched(option_match(inner.clone())),
        Rule::Pipe => expression(
            (name(), pair())
                .prop_map(move |(name, (x, body))| Number::Pipe(boxed(x), name, boxed(body)))
                .boxed(),
        ),
        Rule::Compose | Rule::Sequence => {
            let forward = matches!(rule, Rule::Sequence);
            expression(
                (
                    (name(), inner.clone()),
                    (name(), inner.clone()),
                    inner.clone(),
                )
                    .prop_map(move |(first, second, argument)| Number::Compose {
                        forward,
                        first: (first.0, boxed(first.1)),
                        second: (second.0, boxed(second.1)),
                        argument: boxed(argument),
                    })
                    .boxed(),
            )
        }
        Rule::Annotation => expression(annotated(None)),
        Rule::Float => expression(
            real()
                .prop_map(|real| Number::Truncate(Box::new(real), Opening::Local))
                .boxed(),
        ),
        Rule::String => condition(
            (text(inner.clone()), text(inner.clone()))
                .prop_map(|(x, y)| Truth::SameText(Box::new(x), Box::new(y)))
                .boxed(),
        ),
        Rule::Append => condition(
            (
                proptest::collection::vec(text(inner.clone()), 2..5),
                text(inner.clone()),
            )
                .prop_map(|(parts, other)| {
                    Truth::SameText(Box::new(Text::Append(parts)), Box::new(other))
                })
                .boxed(),
        ),
        Rule::Quotation => condition(same_trees()),
        Rule::Less => compared(Truth::Less),
        Rule::Equal => compared(Truth::Equal),
        Rule::NotEqual => compared(Truth::NotEqual),
        Rule::LessOrEqual => compared(Truth::LessOrEqual),
        Rule::Greater => compared(Truth::Greater),
        Rule::GreaterOrEqual => compared(Truth::GreaterOrEqual),
        Rule::And => condition(
            (truth(), truth())
                .prop_map(|(p, q)| Truth::And(Box::new(p), Box::new(q)))
                .boxed(),
        ),
        Rule::Or => condition(
            (truth(), truth())
                .prop_map(|(p, q)| Truth::Or(Box::new(p), Box::new(q)))
                .boxed(),
        ),
        Rule::Not => condition(truth().prop_map(|p| Truth::Not(Box::new(p))).boxed()),
        Rule::Definition => prop_oneof![
            with_item(function("helper", false), calls),
            with_item(
                inner
                    .clone()
                    .prop_map(|value| Item::Value("limit", value.closed(&[])))
                    .boxed(),
                |_| Just(Number::Call("limit", Vec::new())).boxed()
            ),
        ]
        .boxed(),
        Rule::Signature => with_item(function("helper", true), calls),
        Rule::DataType => with_item(data_type(), data_match),
        Rule::TypeAlias => aliased(),
        Rule::InfixLeft => operator(Fixity::Left),
        Rule::InfixRight => operator(Fixity::Right),
        Rule::Infix => operator(Fixity::None),
        Rule::Prefix => operator(Fixity::Prefix),
        Rule::Postfix => operator(Fixity::Postfix),
        Rule::Macro => macro_program(),
        Rule::Syntax => syntax_rule(),
        Rule::Alias => (
            select(vec!["maximum", "minimum", "_+_", "_-_", "_*_"]),
            pair(),
        )
            .prop_map(|(existing, (x, y))| Program {
                items: vec![Item::Alias("combine", existing)],
                main: Number::Call("combine", vec![x, y]),
            })
            .boxed(),
        Rule::Hide => (select(vec!["maximum", "minimum"]), pair())
            .prop_map(|(existing, (x, y))| Program {
                items: vec![Item::Alias("combine", existing), Item::Hide(existing)],
                main: Number::Call("combine", vec![x, y]),
            })
            .boxed(),
        Rule::Open => real()
            .prop_map(|real| Program {
                items: vec![Item::Open("Float")],
                main: Number::Truncate(Box::new(real), Opening::Module),
            })
            .boxed(),
    }
}

/// A module name of its own for each text, so that the programs of one session never share
/// the variable ids that positions in a module name.
fn module_name(text: &str) -> String {
    let mut hasher = DefaultHasher::new();
    text.hash(&mut hasher);
    format!("case-{:016x}.mlisp", hasher.finish())
}

fn compiled_text(session: &Session, text: &str) -> Result<Arc<CompiledModule>, TestCaseError> {
    session
        .compile_text(&module_name(text), text)
        .map_err(|diagnostic| TestCaseError::fail(format!("{}\n{text}", diagnostic.render())))
}

/// A text formatted in a surface, as a file of the session's project.
fn formatted_text(
    session: &Session,
    text: &str,
    surface: Surface,
) -> Result<String, TestCaseError> {
    let name = module_name(text);
    let id = Symbol::from(name.as_str());
    let origin = Origin::File(PathBuf::from("/project").join(&name));
    session
        .formatted_source(&id, &origin, SourceFile::new(name.as_str(), text), surface)
        .map_err(|diagnostic| TestCaseError::fail(format!("{}\n{text}", diagnostic.render())))
}

fn printed(module: &CompiledModule, surface: Surface) -> Result<String, TestCaseError> {
    convert(&module.expanded, surface)
        .map_err(|diagnostic| TestCaseError::fail(diagnostic.render()))
}

/// Programs that one pair of sessions compiles before the next pair starts, so that the
/// modules that a session keeps stay few
const CASES_PER_SESSION: usize = 200;

/// A session for the standard surface and one for the Lisp surface, made again after every
/// `CASES_PER_SESSION` programs.
struct Sessions<'memory> {
    memory: &'memory Memory,
    /// How many programs the current sessions compiled, and the sessions
    current: RefCell<(usize, Arc<Session<'memory>>, Arc<Session<'memory>>)>,
}

impl<'memory> Sessions<'memory> {
    fn new(memory: &'memory Memory) -> Self {
        Self {
            memory,
            current: RefCell::new(Self::made(memory)),
        }
    }

    fn made(memory: &'memory Memory) -> (usize, Arc<Session<'memory>>, Arc<Session<'memory>>) {
        let session = |prelude| {
            Arc::new(Session::new(
                "/project",
                Manifest {
                    prelude,
                    ..Manifest::default()
                },
                memory,
            ))
        };
        (
            0,
            session(PreludeChoice::Standard),
            session(PreludeChoice::Lisp),
        )
    }

    /// The session for a surface that the next program uses.
    fn next(&self) -> impl Fn(Surface) -> Arc<Session<'memory>> {
        // The cell's API changes its contents in place
        let mut current = self.current.borrow_mut();
        if current.0 == CASES_PER_SESSION {
            *current = Self::made(self.memory);
        }
        current.0 += 1;
        let (standard, lisp) = (current.1.clone(), current.2.clone());
        move |surface| match surface {
            Surface::Standard => standard.clone(),
            Surface::Lisp => lisp.clone(),
        }
    }
}

fn other(surface: Surface) -> Surface {
    match surface {
        Surface::Standard => Surface::Lisp,
        Surface::Lisp => Surface::Standard,
    }
}

/// Converts a program written in a surface to the other surface, back, and to the other surface
/// again.  Every version computes the value of the original, the third conversion gives the
/// text of the first, and formatting what conversion wrote changes nothing.
fn converts_both_ways(
    sessions: &Sessions,
    surface: Surface,
    program: &Program,
) -> Result<(), TestCaseError> {
    let session = sessions.next();
    let other = other(surface);
    let text = program.written(surface);
    let original = compiled_text(&session(surface), &text)?;
    let expected = main_value(&original.value).to_string();
    let there_text = printed(&original, other)?;
    let there = compiled_text(&session(other), &there_text)?;
    prop_assert_eq!(
        main_value(&there.value).to_string(),
        expected.clone(),
        "{}\n{}",
        text,
        there_text
    );
    let back_text = printed(&there, surface)?;
    let back = compiled_text(&session(surface), &back_text)?;
    prop_assert_eq!(
        main_value(&back.value).to_string(),
        expected,
        "{}\n{}",
        there_text,
        back_text
    );
    prop_assert_eq!(printed(&back, other)?, there_text.clone(), "{}", text);
    // What conversion writes is already formatted
    prop_assert_eq!(
        formatted_text(&session(other), &there_text, other)?,
        there_text.clone(),
        "{}",
        text
    );
    prop_assert_eq!(
        formatted_text(&session(surface), &back_text, surface)?,
        back_text,
        "{}",
        text
    );
    Ok(())
}

/// The number of programs for each rule and layer.
fn cases() -> u32 {
    std::env::var("PROPTEST_CASES")
        .ok()
        .and_then(|cases| cases.parse().ok())
        .unwrap_or(16)
}

/// Converts programs of every rule written in a surface, the rules in parallel.
fn every_rule_converts(surface: Surface) {
    let memory = Memory::default();
    let failures = RULES
        .par_iter()
        .filter_map(|rule| {
            let sessions = Sessions::new(&memory);
            // The runner keeps the state of its random source, so its API takes it mutably
            let mut runner = TestRunner::new(Config::with_cases(cases()));
            runner
                .run(&rooted(*rule), |program| {
                    converts_both_ways(&sessions, surface, &program)
                })
                .err()
                .map(|failure| format!("{rule:?}: {failure}"))
        })
        .collect::<Vec<_>>();
    assert!(failures.is_empty(), "{}", failures.join("\n\n"));
}

/// A rule whose forms the other surface has no way to write, as the status page records under
/// surface conversion.
#[derive(Clone, Copy, Debug)]
enum Refused {
    /// A syntax rule of the program with a level, which the Lisp layer's rule for syntax rules
    /// has no place for
    SyntaxRuleWithLevel,
    /// A token rule other than one of comments
    TokenRule,
    /// An annotated pattern, which the Lisp layer has no rule for
    AnnotatedPattern,
    /// A record type, which the Lisp layer has no rule for
    RecordType,
    /// An anonymous function of several clauses and several parameters, which the Lisp layer's
    /// `match-lambda` cannot write
    ClausesOfSeveralParameters,
    /// An as-pattern, which the standard layer has no rule for
    AsPattern,
    /// A quoted binding line, whose tree holds the kernel's `%define`
    QuotedBinding,
    /// A quoted tree with a part of an operator, which the standard surface reads as part of
    /// a rule
    QuotedOperator,
}

const REFUSED: [Refused; 8] = [
    Refused::SyntaxRuleWithLevel,
    Refused::TokenRule,
    Refused::AnnotatedPattern,
    Refused::RecordType,
    Refused::ClausesOfSeveralParameters,
    Refused::AsPattern,
    Refused::QuotedBinding,
    Refused::QuotedOperator,
];

/// A program of a refused rule, with the surface it is written in: the rule's items and a
/// `main` that uses them on random expressions.
fn refused(rule: Refused) -> BoxedStrategy<(Surface, String)> {
    let with = |surface: Surface, items: &'static str, main: fn(&Number, &Number) -> Number| {
        (number(), number())
            .prop_map(move |(x, y)| {
                let program = Program {
                    items: Vec::new(),
                    main: main(&x, &y),
                };
                (surface, format!("{items}\n\n{}", program.written(surface)))
            })
            .boxed()
    };
    match rule {
        Refused::SyntaxRuleWithLevel => with(
            Surface::Standard,
            "syntax expression level application operand:expression \"twice\" = operand + operand",
            |x, _| Number::Postfix("twice", Box::new(x.clone())),
        ),
        Refused::TokenRule => with(Surface::Standard, "token delimiter \"@\"", |x, _| x.clone()),
        Refused::AnnotatedPattern => with(
            Surface::Standard,
            "increment (n : Integer) = n + 1",
            |x, _| Number::Call("increment", vec![x.clone()]),
        ),
        Refused::RecordType => with(
            Surface::Standard,
            "horizontal : { x : Integer } → Integer\nhorizontal point = point.x\n\norigin n = { x = n }",
            |x, _| Number::Call("horizontal", vec![Number::Call("origin", vec![x.clone()])]),
        ),
        Refused::ClausesOfSeveralParameters => with(
            Surface::Standard,
            "choose = identity (| 0 y ⇒ y | x y ⇒ x + y)",
            |x, y| Number::Call("choose", vec![x.clone(), y.clone()]),
        ),
        Refused::AsPattern => with(
            Surface::Lisp,
            "(define (couple x y) (pair x y))\n\n(define (total whole) (match whole ((as both (pair x y)) (+ x y (first both)))))",
            |x, y| {
                Number::Call(
                    "total",
                    vec![Number::Call("couple", vec![x.clone(), y.clone()])],
                )
            },
        ),
        Refused::QuotedBinding => with(Surface::Standard, "line = quote (f x = 1)", |x, _| {
            x.clone()
        }),
        Refused::QuotedOperator => with(Surface::Lisp, "(define tree '(+ x 1))", |x, _| x.clone()),
    }
}

/// Programs of every refused rule compile in their own surface, and converting them to the
/// other surface is refused with the `unconvertible` error.
#[test]
fn refused_rules_are_reported_as_unconvertible() {
    let memory = Memory::default();
    let failures = REFUSED
        .par_iter()
        .filter_map(|rule| {
            let sessions = Sessions::new(&memory);
            let mut runner = TestRunner::new(Config::with_cases(cases()));
            runner
                .run(&refused(*rule), |(surface, text)| {
                    let session = sessions.next();
                    let module = compiled_text(&session(surface), &text)?;
                    match convert(&module.expanded, other(surface)) {
                        Ok(converted) => Err(TestCaseError::fail(format!(
                            "converts to\n{converted}\nfrom\n{text}"
                        ))),
                        Err(diagnostic) if diagnostic.code == "unconvertible" => Ok(()),
                        Err(diagnostic) => Err(TestCaseError::fail(diagnostic.render())),
                    }
                })
                .err()
                .map(|failure| format!("{rule:?}: {failure}"))
        })
        .collect::<Vec<_>>();
    assert!(failures.is_empty(), "{}", failures.join("\n\n"));
}

#[test]
fn generated_lisp_programs_keep_their_value_across_surfaces() {
    every_rule_converts(Surface::Lisp);
}

#[test]
fn generated_standard_programs_keep_their_value_across_surfaces() {
    every_rule_converts(Surface::Standard);
}
