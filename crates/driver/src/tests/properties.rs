// SPDX-FileCopyrightText: 2026 Yiyu Zhou <yiyu@yiyuzhou.io>
//
// SPDX-License-Identifier: GPL-3.0-or-later

//! Property tests of surface conversion, one for each syntax rule that the generated programs
//! use, in each of the two syntax layers.  A program is a random well-typed expression of type
//! `Integer` whose outermost form is the rule under test, written in the layer under test: the
//! Lisp surface, where every application is explicit, or the standard surface, with parentheses
//! around every operator application, which conversion leaves out where the fixities allow.
//! The program is converted to the other surface, back, and to the other surface again: every
//! version must compute the same value, the third conversion must give the text of the first,
//! and formatting what conversion wrote must change nothing.
//!
//! `PROPTEST_CASES` sets the number of programs for each rule and layer.  The default, 32,
//! keeps the test suite quick.  Milestone M4 asks for 10,000, which an optimized build runs
//! with `PROPTEST_CASES=10000 cargo test --release -p meta-lisp-driver --lib properties`.

use std::{
    cell::RefCell,
    collections::hash_map::DefaultHasher,
    hash::{Hash, Hasher},
};

use proptest::{
    prelude::*,
    test_runner::{Config, TestCaseError, TestRunner},
};

use super::*;

/// Variables that every generated program binds at its start.
const VARIABLES: &[&str] = &["a", "b", "c", "d"];

/// An expression of type `Integer`.
#[derive(Clone, Debug)]
enum Number {
    Literal(u8),
    Variable(&'static str),
    Add(Box<Number>, Box<Number>),
    Subtract(Box<Number>, Box<Number>),
    Multiply(Box<Number>, Box<Number>),
    Negate(Box<Number>),
    If(Box<Truth>, Box<Number>, Box<Number>),
    /// `(let ((name bound)) body)`, where `bound` does not refer to `name`
    Let(&'static str, Box<Number>, Box<Number>),
    /// `((lambda (name) body) argument)`
    Apply(&'static str, Box<Number>, Box<Number>),
    /// `(first (pair x y))`
    First(Box<Number>, Box<Number>),
    /// `(sum (list ...))`
    Sum(Vec<Number>),
    /// `(record (l x) (m y)).m`
    Field(Box<Number>, Box<Number>),
    /// `((match-lambda (n (when (< n limit)) small) (_ large)) subject)`
    Guarded {
        limit: Box<Number>,
        small: Box<Number>,
        large: Box<Number>,
        subject: Box<Number>,
    },
}

/// An expression of type `Boolean`.
#[derive(Clone, Debug)]
enum Truth {
    Constant(bool),
    Less(Box<Number>, Box<Number>),
    Equal(Box<Number>, Box<Number>),
    And(Box<Truth>, Box<Truth>),
    Or(Box<Truth>, Box<Truth>),
    Not(Box<Truth>),
}

impl Number {
    /// The expression with every use of `name` replaced by a literal, so that a binding of
    /// `name` can hold it without referring to itself.  A variable would not do, since an
    /// enclosing binding may be defining it.
    fn without(&self, name: &str) -> Number {
        let boxed = |number: &Number| Box::new(number.without(name));
        match self {
            Number::Variable(variable) if *variable == name => Number::Literal(1),
            Number::Literal(_) | Number::Variable(_) => self.clone(),
            Number::Add(x, y) => Number::Add(boxed(x), boxed(y)),
            Number::Subtract(x, y) => Number::Subtract(boxed(x), boxed(y)),
            Number::Multiply(x, y) => Number::Multiply(boxed(x), boxed(y)),
            Number::Negate(x) => Number::Negate(boxed(x)),
            Number::If(condition, x, y) => {
                Number::If(Box::new(condition.without(name)), boxed(x), boxed(y))
            }
            Number::Let(bound, value, body) => Number::Let(bound, boxed(value), boxed(body)),
            Number::Apply(parameter, body, argument) => {
                Number::Apply(parameter, boxed(body), boxed(argument))
            }
            Number::First(x, y) => Number::First(boxed(x), boxed(y)),
            Number::Sum(items) => {
                Number::Sum(items.iter().map(|item| item.without(name)).collect())
            }
            Number::Field(x, y) => Number::Field(boxed(x), boxed(y)),
            Number::Guarded {
                limit,
                small,
                large,
                subject,
            } => Number::Guarded {
                limit: boxed(limit),
                small: boxed(small),
                large: boxed(large),
                subject: boxed(subject),
            },
        }
    }

    fn lisp(&self) -> String {
        match self {
            Number::Literal(value) => value.to_string(),
            Number::Variable(name) => (*name).to_owned(),
            Number::Add(x, y) => format!("(+ {} {})", x.lisp(), y.lisp()),
            Number::Subtract(x, y) => format!("(- {} {})", x.lisp(), y.lisp()),
            Number::Multiply(x, y) => format!("(* {} {})", x.lisp(), y.lisp()),
            Number::Negate(x) => format!("(negate {})", x.lisp()),
            Number::If(condition, x, y) => {
                format!("(if {} {} {})", condition.lisp(), x.lisp(), y.lisp())
            }
            Number::Let(name, value, body) => format!(
                "(let (({name} {})) {})",
                value.without(name).lisp(),
                body.lisp()
            ),
            Number::Apply(name, body, argument) => {
                format!("((lambda ({name}) {}) {})", body.lisp(), argument.lisp())
            }
            Number::First(x, y) => format!("(first (pair {} {}))", x.lisp(), y.lisp()),
            Number::Sum(items) => format!(
                "(sum (list{}))",
                items
                    .iter()
                    .map(|item| format!(" {}", item.lisp()))
                    .collect::<String>()
            ),
            Number::Field(x, y) => format!("(record (l {}) (m {})).m", x.lisp(), y.lisp()),
            Number::Guarded {
                limit,
                small,
                large,
                subject,
            } => format!(
                "((match-lambda (n (when (< n {})) {}) (_ {})) {})",
                limit.lisp(),
                small.lisp(),
                large.lisp(),
                subject.lisp()
            ),
        }
    }
}

impl Number {
    /// The expression in the standard surface, with every operator application in parentheses.
    fn standard(&self) -> String {
        match self {
            Number::Literal(value) => value.to_string(),
            Number::Variable(name) => (*name).to_owned(),
            Number::Add(x, y) => format!("({} + {})", x.standard(), y.standard()),
            Number::Subtract(x, y) => format!("({} - {})", x.standard(), y.standard()),
            Number::Multiply(x, y) => format!("({} * {})", x.standard(), y.standard()),
            Number::Negate(x) => format!("(- {})", x.standard()),
            Number::If(condition, x, y) => format!(
                "(if {} then {} else {})",
                condition.standard(),
                x.standard(),
                y.standard()
            ),
            Number::Let(name, value, body) => format!(
                "({} where {name} = {})",
                body.standard(),
                value.without(name).standard()
            ),
            Number::Apply(name, body, argument) => {
                format!("(({name} ⇒ {}) {})", body.standard(), argument.standard())
            }
            Number::First(x, y) => format!("(first ({}, {}))", x.standard(), y.standard()),
            Number::Sum(items) => format!(
                "(sum [{}])",
                items
                    .iter()
                    .map(Number::standard)
                    .collect::<Vec<_>>()
                    .join(", ")
            ),
            Number::Field(x, y) => format!("({{ l = {}, m = {} }}.m)", x.standard(), y.standard()),
            Number::Guarded {
                limit,
                small,
                large,
                subject,
            } => format!(
                "((| n when n < {} ⇒ {} | _ ⇒ {}) {})",
                limit.standard(),
                small.standard(),
                large.standard(),
                subject.standard()
            ),
        }
    }
}

impl Truth {
    fn without(&self, name: &str) -> Truth {
        let number = |number: &Number| Box::new(number.without(name));
        let truth = |truth: &Truth| Box::new(truth.without(name));
        match self {
            Truth::Constant(_) => self.clone(),
            Truth::Less(x, y) => Truth::Less(number(x), number(y)),
            Truth::Equal(x, y) => Truth::Equal(number(x), number(y)),
            Truth::And(p, q) => Truth::And(truth(p), truth(q)),
            Truth::Or(p, q) => Truth::Or(truth(p), truth(q)),
            Truth::Not(p) => Truth::Not(truth(p)),
        }
    }

    fn lisp(&self) -> String {
        match self {
            Truth::Constant(true) => "True".to_owned(),
            Truth::Constant(false) => "False".to_owned(),
            Truth::Less(x, y) => format!("(< {} {})", x.lisp(), y.lisp()),
            Truth::Equal(x, y) => format!("(== {} {})", x.lisp(), y.lisp()),
            Truth::And(p, q) => format!("(&& {} {})", p.lisp(), q.lisp()),
            Truth::Or(p, q) => format!("(|| {} {})", p.lisp(), q.lisp()),
            Truth::Not(p) => format!("(not {})", p.lisp()),
        }
    }

    fn standard(&self) -> String {
        match self {
            Truth::Constant(true) => "True".to_owned(),
            Truth::Constant(false) => "False".to_owned(),
            Truth::Less(x, y) => format!("({} < {})", x.standard(), y.standard()),
            Truth::Equal(x, y) => format!("({} == {})", x.standard(), y.standard()),
            Truth::And(p, q) => format!("({} ∧ {})", p.standard(), q.standard()),
            Truth::Or(p, q) => format!("({} ∨ {})", p.standard(), q.standard()),
            Truth::Not(p) => format!("(not {})", p.standard()),
        }
    }
}

fn truth(number: BoxedStrategy<Number>) -> BoxedStrategy<Truth> {
    let pair = || (number.clone(), number.clone());
    let leaf = prop_oneof![
        any::<bool>().prop_map(Truth::Constant),
        pair().prop_map(|(x, y)| Truth::Less(Box::new(x), Box::new(y))),
        pair().prop_map(|(x, y)| Truth::Equal(Box::new(x), Box::new(y))),
    ];
    leaf.prop_recursive(2, 8, 2, |inner| {
        prop_oneof![
            (inner.clone(), inner.clone()).prop_map(|(p, q)| Truth::And(Box::new(p), Box::new(q))),
            (inner.clone(), inner.clone()).prop_map(|(p, q)| Truth::Or(Box::new(p), Box::new(q))),
            inner.prop_map(|p| Truth::Not(Box::new(p))),
        ]
    })
    .boxed()
}

fn number() -> impl Strategy<Value = Number> {
    let name = || proptest::sample::select(VARIABLES);
    let leaf = prop_oneof![
        (0u8..20).prop_map(Number::Literal),
        name().prop_map(Number::Variable),
    ];
    leaf.prop_recursive(4, 40, 4, move |inner| {
        let boxed = |number: Number| Box::new(number);
        let pair = || (inner.clone(), inner.clone());
        prop_oneof![
            pair().prop_map(move |(x, y)| Number::Add(boxed(x), boxed(y))),
            pair().prop_map(move |(x, y)| Number::Subtract(boxed(x), boxed(y))),
            pair().prop_map(move |(x, y)| Number::Multiply(boxed(x), boxed(y))),
            inner.clone().prop_map(move |x| Number::Negate(boxed(x))),
            (truth(inner.clone()), inner.clone(), inner.clone())
                .prop_map(move |(p, x, y)| Number::If(Box::new(p), boxed(x), boxed(y))),
            (name(), inner.clone(), inner.clone())
                .prop_map(move |(name, value, body)| Number::Let(name, boxed(value), boxed(body))),
            (name(), inner.clone(), inner.clone()).prop_map(move |(name, body, argument)| {
                Number::Apply(name, boxed(body), boxed(argument))
            }),
            pair().prop_map(move |(x, y)| Number::First(boxed(x), boxed(y))),
            proptest::collection::vec(inner.clone(), 0..4).prop_map(Number::Sum),
            pair().prop_map(move |(x, y)| Number::Field(boxed(x), boxed(y))),
            (inner.clone(), inner.clone(), inner.clone(), inner.clone()).prop_map(
                move |(limit, small, large, subject)| Number::Guarded {
                    limit: boxed(limit),
                    small: boxed(small),
                    large: boxed(large),
                    subject: boxed(subject),
                }
            ),
        ]
    })
}

/// A syntax rule of the layers that the generated programs use, by the form it writes.
#[derive(Clone, Copy, Debug)]
enum Rule {
    Add,
    Subtract,
    Multiply,
    Negate,
    If,
    Let,
    Lambda,
    Pair,
    List,
    Record,
    Guard,
    Less,
    Equal,
    And,
    Or,
    Not,
}

const RULES: [Rule; 16] = [
    Rule::Add,
    Rule::Subtract,
    Rule::Multiply,
    Rule::Negate,
    Rule::If,
    Rule::Let,
    Rule::Lambda,
    Rule::Pair,
    Rule::List,
    Rule::Record,
    Rule::Guard,
    Rule::Less,
    Rule::Equal,
    Rule::And,
    Rule::Or,
    Rule::Not,
];

/// Expressions whose outermost form is a rule's, with random parts.  A rule of truth values is
/// the condition of an `if`.
fn rooted(rule: Rule) -> BoxedStrategy<Number> {
    let inner = number().boxed();
    let boxed = |number: Number| Box::new(number);
    let pair = || (inner.clone(), inner.clone());
    let truth = || truth(inner.clone());
    let condition = move |strategy: BoxedStrategy<Truth>| {
        (strategy, pair())
            .prop_map(move |(condition, (x, y))| {
                Number::If(Box::new(condition), boxed(x), boxed(y))
            })
            .boxed()
    };
    match rule {
        Rule::Add => pair()
            .prop_map(move |(x, y)| Number::Add(boxed(x), boxed(y)))
            .boxed(),
        Rule::Subtract => pair()
            .prop_map(move |(x, y)| Number::Subtract(boxed(x), boxed(y)))
            .boxed(),
        Rule::Multiply => pair()
            .prop_map(move |(x, y)| Number::Multiply(boxed(x), boxed(y)))
            .boxed(),
        Rule::Negate => inner
            .clone()
            .prop_map(move |x| Number::Negate(boxed(x)))
            .boxed(),
        Rule::If => condition(truth()),
        Rule::Let => (proptest::sample::select(VARIABLES), pair())
            .prop_map(move |(name, (value, body))| Number::Let(name, boxed(value), boxed(body)))
            .boxed(),
        Rule::Lambda => (proptest::sample::select(VARIABLES), pair())
            .prop_map(move |(name, (body, argument))| {
                Number::Apply(name, boxed(body), boxed(argument))
            })
            .boxed(),
        Rule::Pair => pair()
            .prop_map(move |(x, y)| Number::First(boxed(x), boxed(y)))
            .boxed(),
        Rule::List => proptest::collection::vec(inner.clone(), 0..4)
            .prop_map(Number::Sum)
            .boxed(),
        Rule::Record => pair()
            .prop_map(move |(x, y)| Number::Field(boxed(x), boxed(y)))
            .boxed(),
        Rule::Guard => (pair(), pair())
            .prop_map(move |((limit, small), (large, subject))| Number::Guarded {
                limit: boxed(limit),
                small: boxed(small),
                large: boxed(large),
                subject: boxed(subject),
            })
            .boxed(),
        Rule::Less => condition(
            pair()
                .prop_map(|(x, y)| Truth::Less(Box::new(x), Box::new(y)))
                .boxed(),
        ),
        Rule::Equal => condition(
            pair()
                .prop_map(|(x, y)| Truth::Equal(Box::new(x), Box::new(y)))
                .boxed(),
        ),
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
    }
}

/// A program in a surface whose `main` is the expression, with every variable bound.
fn program(expression: &Number, surface: Surface) -> String {
    match surface {
        Surface::Lisp => format!(
            "(define main (let ((a 3) (b 5) (c 7) (d 11)) {}))\n",
            expression.lisp()
        ),
        Surface::Standard => format!(
            "main =\n  a = 3\n  b = 5\n  c = 7\n  d = 11\n  {}\n",
            expression.standard()
        ),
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
    expression: &Number,
) -> Result<(), TestCaseError> {
    let session = sessions.next();
    let other = other(surface);
    let text = program(expression, surface);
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
    prop_assert_eq!(printed(&back, other)?, there_text.clone());
    // What conversion writes is already formatted
    prop_assert_eq!(
        formatted_text(&session(other), &there_text, other)?,
        there_text
    );
    prop_assert_eq!(
        formatted_text(&session(surface), &back_text, surface)?,
        back_text
    );
    Ok(())
}

/// The number of programs for each rule and layer.
fn cases() -> u32 {
    std::env::var("PROPTEST_CASES")
        .ok()
        .and_then(|cases| cases.parse().ok())
        .unwrap_or(32)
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
                .run(&rooted(*rule), |expression| {
                    converts_both_ways(&sessions, surface, &expression)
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
