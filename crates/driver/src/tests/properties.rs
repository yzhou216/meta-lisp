// SPDX-FileCopyrightText: 2026 Yiyu Zhou <yiyu@yiyuzhou.io>
//
// SPDX-License-Identifier: GPL-3.0-or-later

//! Property tests of surface conversion.  Random well-typed programs are written in the Lisp
//! surface, where every application is explicit, and converted to the standard surface, where
//! the printer has to choose parentheses from the fixities.  Every version must compute the
//! same value, converting back and forth again must give the same text, and formatting what
//! conversion wrote must change nothing.
//!
//! `PROPTEST_CASES` sets the number of programs; the default keeps the test suite quick.

use std::{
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

/// A Lisp-surface program whose `main` is the expression, with every variable bound.
fn program(expression: &Number) -> String {
    format!(
        "(define main (let ((a 3) (b 5) (c 7) (d 11)) {}))\n",
        expression.lisp()
    )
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

#[test]
fn generated_programs_keep_their_value_across_surfaces() {
    let memory = Memory::default();
    let session_for = |prelude| {
        Session::new(
            "/project",
            Manifest {
                prelude,
                ..Manifest::default()
            },
            &memory,
        )
    };
    let lisp = session_for(PreludeChoice::Lisp);
    let standard = session_for(PreludeChoice::Standard);
    let cases = std::env::var("PROPTEST_CASES")
        .ok()
        .and_then(|cases| cases.parse().ok())
        .unwrap_or(64);
    // The runner keeps the state of its random source, so its API takes it mutably
    let mut runner = TestRunner::new(Config::with_cases(cases));
    let outcome = runner.run(&number(), |expression| {
        let text = program(&expression);
        let original = compiled_text(&lisp, &text)?;
        let expected = main_value(&original.value).to_string();
        let standard_text = printed(&original, Surface::Standard)?;
        let in_standard = compiled_text(&standard, &standard_text)?;
        prop_assert_eq!(
            main_value(&in_standard.value).to_string(),
            expected.clone(),
            "{}\n{}",
            text,
            standard_text
        );
        let lisp_text = printed(&in_standard, Surface::Lisp)?;
        let back = compiled_text(&lisp, &lisp_text)?;
        prop_assert_eq!(
            main_value(&back.value).to_string(),
            expected,
            "{}\n{}",
            standard_text,
            lisp_text
        );
        prop_assert_eq!(printed(&back, Surface::Standard)?, standard_text.clone());
        // What conversion writes is already formatted
        prop_assert_eq!(
            formatted_text(&standard, &standard_text, Surface::Standard)?,
            standard_text
        );
        prop_assert_eq!(formatted_text(&lisp, &lisp_text, Surface::Lisp)?, lisp_text);
        Ok(())
    });
    if let Err(failure) = outcome {
        panic!("{failure}");
    }
}
