// SPDX-FileCopyrightText: 2026 Yiyu Zhou <yiyu@yiyuzhou.io>
//
// SPDX-License-Identifier: GPL-3.0-or-later

//! The generated programs: their expressions, patterns and top-level items, and how each surface
//! writes them.

use meta_lisp_printer::Surface;

/// Variables that every generated program binds at its start.
pub(super) const VARIABLES: &[&str] = &["a", "b", "c", "d"];

/// A name of the generated programs: a variable, a label, a constructor, an operator or a name
/// of a quoted tree, each one of a few that the test fixes.
pub(super) type Name = &'static str;

/// Characters of the generated string literals: quotes, backslashes and control characters,
/// which a literal writes as escapes, and characters outside ASCII, one of them outside the
/// Basic Multilingual Plane.
pub(super) const CHARACTERS: &[char] = &[
    'a', 'b', ' ', '"', '\\', '\n', '\t', '\u{7}', 'é', 'λ', '→', '𝔸',
];

/// An expression of type `Integer`.
#[derive(Clone, Debug)]
pub(super) enum Number {
    Literal(u8),
    Variable(Name),
    Add(Box<Number>, Box<Number>),
    Subtract(Box<Number>, Box<Number>),
    Multiply(Box<Number>, Box<Number>),
    /// `x / (y * y + 1)`, whose divisor is never zero
    Divide(Box<Number>, Box<Number>),
    Negate(Box<Number>),
    If(Box<Truth>, Box<Number>, Box<Number>),
    /// An `if` chain, which the Lisp layer writes as a `cond` ending in `otherwise`
    Cond(Vec<(Truth, Number)>, Box<Number>),
    /// `(let ((name bound)) body)`, where `bound` does not refer to `name`
    Let(Name, Box<Number>, Box<Number>),
    /// A `let` of several distinct names, where no bound value refers to one of them
    LetMany(Vec<(Name, Number)>, Box<Number>),
    /// `((lambda (name) body) argument)`
    Apply(Name, Box<Number>, Box<Number>),
    /// `((lambda (first second) body) x y)`, with two distinct parameters
    ApplyTwo(Name, Name, Box<Number>, Box<Number>, Box<Number>),
    /// `(first (pair x y))`
    First(Box<Number>, Box<Number>),
    /// `(sum (list ...))`
    Sum(Vec<Number>),
    /// `(sum (Cons x (list ...)))`, which the Lisp layer writes with its alias `Cons` when the
    /// flag is set and with the operator's first part `∷` otherwise
    Cons(bool, Box<Number>, Vec<Number>),
    /// The Lisp layer's variadic `+` or `*` with any number of operands, and a chain of the
    /// operator in the standard surface
    Chain(Arithmetic, Vec<Number>),
    /// `(record (l x) (m y)).m`
    Field(Box<Number>, Box<Number>),
    /// `{ { a = x, m = y } with ... }.label`, where a change without a value is the punned
    /// variable `a`
    Update {
        first: Box<Number>,
        second: Box<Number>,
        changes: Vec<(Name, Option<Number>)>,
        projected: Name,
    },
    /// `{ name, m = x }.name`, whose first field is punned
    Punned(Name, Box<Number>),
    /// `((match-lambda (n (when (< n limit)) small) (_ large)) subject)`
    Guarded {
        limit: Box<Number>,
        small: Box<Number>,
        large: Box<Number>,
        subject: Box<Number>,
    },
    Match(Box<Match>),
    /// `x ▷ (name ⇒ body)`
    Pipe(Box<Number>, Name, Box<Number>),
    /// `((first ∘ second) argument)` of two lambdas, or `⨾` when it applies the first one first
    Compose {
        forward: bool,
        first: (Name, Box<Number>),
        second: (Name, Box<Number>),
        argument: Box<Number>,
    },
    Annotated(Box<Annotated>),
    /// `Float.(truncate real)`, or `truncate real` in a module that opens `Float`
    Truncate(Box<Real>, Opening),
    /// A call of a top-level function, or its name when it has no arguments
    Call(Name, Vec<Number>),
    /// A program's infix operator, by its name such as `⊕`
    Infix(Name, Box<Number>, Box<Number>),
    Prefix(Name, Box<Number>),
    Postfix(Name, Box<Number>),
    /// A use of the program's syntax rule, the same in both surfaces: `(twice x)` for a rule of
    /// one hole and `(join x to y)` for a rule of two
    RuleUse(Vec<Number>),
}

/// An operator that the Lisp layer's variadic rules take any number of operands of.
#[derive(Clone, Copy, Debug)]
pub(super) enum Arithmetic {
    Add,
    Multiply,
}

/// How a `truncate` of a float finds the names of `Float`.
#[derive(Clone, Copy, Debug)]
pub(super) enum Opening {
    /// A local open, `Float.( ... )`
    Local,
    /// An `open Float` at the top of the module
    Module,
}

/// An expression of type `Boolean`.
#[derive(Clone, Debug)]
pub(super) enum Truth {
    Constant(bool),
    Less(Box<Number>, Box<Number>),
    Equal(Box<Number>, Box<Number>),
    NotEqual(Box<Number>, Box<Number>),
    LessOrEqual(Box<Number>, Box<Number>),
    Greater(Box<Number>, Box<Number>),
    GreaterOrEqual(Box<Number>, Box<Number>),
    And(Box<Truth>, Box<Truth>),
    Or(Box<Truth>, Box<Truth>),
    Not(Box<Truth>),
    /// The Lisp layer's variadic `and` or `or`, with `true` for `and`, and a chain of `∧` or
    /// `∨` in the standard surface
    Chain(bool, Vec<Truth>),
    /// Two strings compared
    SameText(Box<Text>, Box<Text>),
    /// Two quoted syntax trees compared, which the Lisp surface writes with the long spellings
    /// `(quote ...)`, `(unquote ...)` and `(unquoteSplice ...)` when `long`, and with `'`, `,`
    /// and `,@` otherwise
    SameTree(Box<Tree>, Box<Tree>, bool),
}

/// An expression of type `String`.
#[derive(Clone, Debug)]
pub(super) enum Text {
    /// A literal, each character with whether it is written as a `\u{...}` escape
    Literal(Vec<(char, bool)>),
    /// The Lisp layer's variadic `⧺` of two or more strings, and a chain of `⧺` in the standard
    /// surface
    Append(Vec<Text>),
    Show(Box<Number>),
}

/// An expression of type `Float`, inside a scope where `Float`'s names are open.
#[derive(Clone, Debug)]
pub(super) enum Real {
    /// The literal of `digits × 10^exponent`, written with a fraction and, when `scientific`,
    /// an exponent
    Literal {
        digits: u32,
        exponent: i8,
        scientific: bool,
    },
    /// `fromInteger` of a literal or a variable
    FromInteger(Box<Number>),
    Pi,
    Add(Box<Real>, Box<Real>),
    Subtract(Box<Real>, Box<Real>),
    Multiply(Box<Real>, Box<Real>),
    Negate(Box<Real>),
}

/// A quoted syntax tree of names, integers and groups, which both surfaces write as the same
/// tree.
#[derive(Clone, Debug, PartialEq)]
pub(super) enum Tree {
    Name(Name),
    Integer(u8),
    /// A group of a name and further items
    Group(Name, Vec<Tree>),
    /// A placeholder for the tree that a quotation of its own gives
    Unquote(Box<Tree>),
    /// A placeholder for the items of a list of quoted trees
    Splice(Vec<Tree>),
}

/// The names that quoted trees and macros are made of, none of which a rule of either layer
/// reads.
pub(super) const TREE_NAMES: &[&str] = &["f", "g", "x", "y"];

/// A type, as an annotation, a signature or a type declaration writes it.
#[derive(Clone, Debug)]
pub(super) enum TypeExpression {
    Integer,
    Variable(Name),
    Arrow(Box<TypeExpression>, Box<TypeExpression>),
    Pair(Box<TypeExpression>, Box<TypeExpression>),
    List(Box<TypeExpression>),
    /// A type alias of the program, applied to its arguments
    Named(Name, Vec<TypeExpression>),
}

/// An annotated expression whose type the annotation states.
#[derive(Clone, Debug)]
pub(super) enum Annotated {
    /// `(x : Integer)`
    Integer(Number, TypeExpression),
    /// `(((name ⇒ body) : Integer → Integer) argument)`
    Lambda(Name, Number, Number, TypeExpression),
    /// `first ((x, y) : (Integer, Integer))`
    Pair(Number, Number, TypeExpression),
    /// `sum ([...] : List Integer)`
    List(Vec<Number>, TypeExpression),
}

/// A `match` whose clauses cover every value of the subject, with no clause that the clauses
/// before it make unreachable.
#[derive(Clone, Debug)]
pub(super) struct Match {
    pub(super) subject: Subject,
    pub(super) clauses: Vec<Clause>,
}

/// What a `match` takes apart.
#[derive(Clone, Debug)]
pub(super) enum Subject {
    Integer(Number),
    Pair(Number, Number),
    List(Vec<Number>),
    Option(Option<Number>),
    /// A constructor of the program's data type, with its fields
    Data(Name, Vec<Number>),
}

/// A clause of a `match`: a pattern, an optional guard and a body.
#[derive(Clone, Debug)]
pub(super) struct Clause {
    pub(super) pattern: Pattern,
    pub(super) guard: Option<Truth>,
    pub(super) body: Number,
}

/// A pattern of a clause or a parameter.
#[derive(Clone, Debug)]
pub(super) enum Pattern {
    Wildcard,
    Variable(Name),
    Literal(u8),
    Pair(Box<Pattern>, Box<Pattern>),
    List(Vec<Pattern>),
    Cons(Box<Pattern>, Box<Pattern>),
    Constructor(Name, Vec<Pattern>),
    /// Alternatives that bind no names, which the Lisp layer writes as an or-pattern and the
    /// standard surface as a clause for each
    Or(Vec<Pattern>),
}

/// A top-level item before `main`.
#[derive(Clone, Debug)]
pub(super) enum Item {
    /// A function by clauses of `Integer` parameters, with its signature when `signature`
    Function {
        name: Name,
        signature: bool,
        clauses: Vec<FunctionClause>,
    },
    /// A value without parameters
    Value(Name, Number),
    /// An operator with its fixity and its definition, whose parameters are `a`, and `b` for an
    /// infix operator
    Operator {
        fixity: Fixity,
        level: u8,
        name: Name,
        body: Number,
    },
    /// A data type, with the type parameter `a` when `parameter`, and its constructors with the
    /// types of their fields
    Data {
        name: Name,
        parameter: bool,
        constructors: Vec<(Name, Vec<TypeExpression>)>,
    },
    /// A type alias, with its parameters
    TypeAlias(Name, Vec<Name>, TypeExpression),
    /// A procedural macro whose parameters are trees, with a context first when `context` and
    /// the list of the remaining arguments last when `rest`
    Macro {
        name: Name,
        context: bool,
        parameters: Vec<Name>,
        rest: Option<Name>,
        body: Tree,
    },
    /// `alias new existing`
    Alias(Name, Name),
    Hide(Name),
    Open(Name),
    /// A syntax rule of one or two holes, `a` and `b`, which `Number::RuleUse` uses, with its
    /// template
    Syntax(usize, Template),
}

/// A clause of a top-level function: its parameters, an optional guard and a body.
#[derive(Clone, Debug)]
pub(super) struct FunctionClause {
    pub(super) parameters: Vec<Pattern>,
    pub(super) guard: Option<Truth>,
    pub(super) body: Number,
}

/// The fixity of a program's operator, as each of the five fixity declarations states it.
#[derive(Clone, Copy, Debug, PartialEq)]
pub(super) enum Fixity {
    Left,
    Right,
    None,
    Prefix,
    Postfix,
}

/// A program: the top-level items, and the expression of `main`.
#[derive(Clone, Debug)]
pub(super) struct Program {
    pub(super) items: Vec<Item>,
    pub(super) main: Number,
}

/// Words of the standard surface's fixity declarations.
pub(super) fn fixity_words(fixity: Fixity) -> &'static str {
    match fixity {
        Fixity::Left => "infix left",
        Fixity::Right => "infix right",
        Fixity::None => "infix",
        Fixity::Prefix => "prefix",
        Fixity::Postfix => "postfix",
    }
}

/// The mixfix name of an operator, such as `_⊕_`.
pub(super) fn mixfix(fixity: Fixity, name: &str) -> String {
    match fixity {
        Fixity::Prefix => format!("{name}_"),
        Fixity::Postfix => format!("_{name}"),
        _ => format!("_{name}_"),
    }
}

/// The template of a syntax rule, which a conversion writes as a tree that the other surface
/// reads the same, so it is made of applications of names: the integer operators by their
/// mixfix names in the Lisp surface, since the Lisp layer's `+`, `-` and `negate` are names
/// that the standard surface cannot write in a tree, and functions of the prelude.
#[derive(Clone, Debug)]
pub(super) enum Template {
    Hole(Name),
    Literal(u8),
    /// An integer operator of two operands, by its mixfix name, such as `_+_`
    Operator(Name, Box<Template>, Box<Template>),
    Negate(Box<Template>),
    /// A function of the prelude of two integers, such as `maximum`
    Call(Name, Box<Template>, Box<Template>),
}

impl Template {
    pub(super) fn lisp(&self) -> String {
        match self {
            Template::Hole(name) => (*name).to_owned(),
            Template::Literal(value) => value.to_string(),
            Template::Operator(name, x, y) | Template::Call(name, x, y) => {
                format!("({name} {} {})", x.lisp(), y.lisp())
            }
            Template::Negate(x) => format!("(-_ {})", x.lisp()),
        }
    }

    /// Whether the template names a hole.
    pub(super) fn names(&self, hole: Name) -> bool {
        match self {
            Template::Hole(name) => *name == hole,
            Template::Literal(_) => false,
            Template::Operator(_, x, y) | Template::Call(_, x, y) => x.names(hole) || y.names(hole),
            Template::Negate(x) => x.names(hole),
        }
    }

    pub(super) fn standard(&self) -> String {
        match self {
            Template::Hole(name) => (*name).to_owned(),
            Template::Literal(value) => value.to_string(),
            Template::Operator(name, x, y) => format!(
                "({} {} {})",
                x.standard(),
                name.trim_matches('_'),
                y.standard()
            ),
            Template::Negate(x) => format!("(- {})", x.standard()),
            Template::Call(name, x, y) => format!("({name} {} {})", x.standard(), y.standard()),
        }
    }
}

/// The pieces of the program's syntax rule, the same in both surfaces.
fn rule_pieces(holes: usize) -> &'static str {
    match holes {
        1 => "\"twice\" a:expression",
        _ => "\"join\" a:expression \"to\" b:expression",
    }
}

/// A use of the program's syntax rule, with its operands written in a surface.
fn rule_use(operands: &[Number], write: fn(&Number) -> String) -> String {
    match operands {
        [x] => format!("(twice {})", write(x)),
        [x, y] => format!("(join {} to {})", write(x), write(y)),
        _ => String::new(),
    }
}

/// Items written with a separator between them.
pub(super) fn joined<T>(items: &[T], write: impl Fn(&T) -> String, separator: &str) -> String {
    items.iter().map(write).collect::<Vec<_>>().join(separator)
}

/// Items each written with a space before it.
pub(super) fn spaced<T>(items: &[T], write: impl Fn(&T) -> String) -> String {
    items
        .iter()
        .map(|item| format!(" {}", write(item)))
        .collect()
}

impl Number {
    /// The expression with every use of a variable that `removed` holds replaced by a literal.
    /// A binding of `name` holds an expression without `name`, so that it does not refer to
    /// itself; a variable would not do, since an enclosing binding may be defining it.
    pub(super) fn without_variables(&self, removed: &dyn Fn(Name) -> bool) -> Number {
        let boxed = |number: &Number| Box::new(number.without_variables(removed));
        let all = |numbers: &[Number]| {
            numbers
                .iter()
                .map(|number| number.without_variables(removed))
                .collect::<Vec<_>>()
        };
        match self {
            Number::Variable(variable) if removed(variable) => Number::Literal(1),
            Number::Literal(_) | Number::Variable(_) => self.clone(),
            Number::Add(x, y) => Number::Add(boxed(x), boxed(y)),
            Number::Subtract(x, y) => Number::Subtract(boxed(x), boxed(y)),
            Number::Multiply(x, y) => Number::Multiply(boxed(x), boxed(y)),
            Number::Divide(x, y) => Number::Divide(boxed(x), boxed(y)),
            Number::Negate(x) => Number::Negate(boxed(x)),
            Number::If(condition, x, y) => Number::If(
                Box::new(condition.without_variables(removed)),
                boxed(x),
                boxed(y),
            ),
            Number::Cond(clauses, otherwise) => Number::Cond(
                clauses
                    .iter()
                    .map(|(condition, result)| {
                        (
                            condition.without_variables(removed),
                            result.without_variables(removed),
                        )
                    })
                    .collect(),
                boxed(otherwise),
            ),
            Number::Let(bound, value, body) => Number::Let(bound, boxed(value), boxed(body)),
            Number::LetMany(bindings, body) => Number::LetMany(
                bindings
                    .iter()
                    .map(|(name, value)| (*name, value.without_variables(removed)))
                    .collect(),
                boxed(body),
            ),
            Number::Apply(parameter, body, argument) => {
                Number::Apply(parameter, boxed(body), boxed(argument))
            }
            Number::ApplyTwo(first, second, body, x, y) => {
                Number::ApplyTwo(first, second, boxed(body), boxed(x), boxed(y))
            }
            Number::First(x, y) => Number::First(boxed(x), boxed(y)),
            Number::Sum(items) => Number::Sum(all(items)),
            Number::Cons(alias, head, tail) => Number::Cons(*alias, boxed(head), all(tail)),
            Number::Chain(operator, operands) => Number::Chain(*operator, all(operands)),
            Number::Field(x, y) => Number::Field(boxed(x), boxed(y)),
            Number::Update {
                first,
                second,
                changes,
                projected,
            } => Number::Update {
                first: boxed(first),
                second: boxed(second),
                changes: changes
                    .iter()
                    .map(|(label, value)| {
                        (
                            *label,
                            value
                                .as_ref()
                                .map(|value| value.without_variables(removed))
                                .or_else(|| removed(label).then_some(Number::Literal(1))),
                        )
                    })
                    .collect(),
                projected,
            },
            Number::Punned(name, x) if removed(name) => Number::Field(
                Box::new(Number::Literal(1)),
                Box::new(x.without_variables(removed)),
            ),
            Number::Punned(name, x) => Number::Punned(name, boxed(x)),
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
            Number::Match(matched) => Number::Match(Box::new(matched.without_variables(removed))),
            Number::Pipe(x, name, body) => Number::Pipe(boxed(x), name, boxed(body)),
            Number::Compose {
                forward,
                first,
                second,
                argument,
            } => Number::Compose {
                forward: *forward,
                first: (first.0, boxed(&first.1)),
                second: (second.0, boxed(&second.1)),
                argument: boxed(argument),
            },
            Number::Annotated(annotated) => {
                Number::Annotated(Box::new(annotated.without_variables(removed)))
            }
            Number::Truncate(real, opening) => {
                Number::Truncate(Box::new(real.without_variables(removed)), *opening)
            }
            Number::Call(name, arguments) => Number::Call(name, all(arguments)),
            Number::Infix(name, x, y) => Number::Infix(name, boxed(x), boxed(y)),
            Number::Prefix(name, x) => Number::Prefix(name, boxed(x)),
            Number::Postfix(name, x) => Number::Postfix(name, boxed(x)),
            Number::RuleUse(operands) => Number::RuleUse(all(operands)),
        }
    }

    pub(super) fn without(&self, name: &str) -> Number {
        self.without_variables(&|variable| variable == name)
    }

    /// The expression with every variable but those of `bound` replaced by a literal, for a
    /// top-level body that only its parameters are in scope in.
    pub(super) fn closed(&self, bound: &[Name]) -> Number {
        self.without_variables(&|variable| !bound.contains(&variable))
    }

    pub(super) fn lisp(&self) -> String {
        match self {
            Number::Literal(value) => value.to_string(),
            Number::Variable(name) => (*name).to_owned(),
            Number::Add(x, y) => format!("(+ {} {})", x.lisp(), y.lisp()),
            Number::Subtract(x, y) => format!("(- {} {})", x.lisp(), y.lisp()),
            Number::Multiply(x, y) => format!("(* {} {})", x.lisp(), y.lisp()),
            Number::Divide(x, y) => format!("(/ {} (+ (* {} {}) 1))", x.lisp(), y.lisp(), y.lisp()),
            Number::Negate(x) => format!("(negate {})", x.lisp()),
            Number::If(condition, x, y) => {
                format!("(if {} {} {})", condition.lisp(), x.lisp(), y.lisp())
            }
            Number::Cond(clauses, otherwise) => format!(
                "(cond{} (otherwise {}))",
                spaced(clauses, |(condition, result)| format!(
                    "({} {})",
                    condition.lisp(),
                    result.lisp()
                )),
                otherwise.lisp()
            ),
            Number::Let(name, value, body) => format!(
                "(let (({name} {})) {})",
                value.without(name).lisp(),
                body.lisp()
            ),
            Number::LetMany(bindings, body) => format!(
                "(let ({}) {})",
                joined(
                    bindings,
                    |(name, value)| format!("({name} {})", value.lisp()),
                    " "
                ),
                body.lisp()
            ),
            Number::Apply(name, body, argument) => {
                format!("((lambda ({name}) {}) {})", body.lisp(), argument.lisp())
            }
            Number::ApplyTwo(first, second, body, x, y) => format!(
                "((lambda ({first} {second}) {}) {} {})",
                body.lisp(),
                x.lisp(),
                y.lisp()
            ),
            Number::First(x, y) => format!("(first (pair {} {}))", x.lisp(), y.lisp()),
            Number::Sum(items) => format!("(sum (list{}))", spaced(items, Number::lisp)),
            Number::Cons(alias, head, tail) => format!(
                "(sum ({} {} (list{})))",
                if *alias { "Cons" } else { "∷" },
                head.lisp(),
                spaced(tail, Number::lisp)
            ),
            Number::Chain(operator, operands) => format!(
                "({}{})",
                match operator {
                    Arithmetic::Add => "+",
                    Arithmetic::Multiply => "*",
                },
                spaced(operands, Number::lisp)
            ),
            Number::Field(x, y) => format!("(record (l {}) (m {})).m", x.lisp(), y.lisp()),
            Number::Update {
                first,
                second,
                changes,
                projected,
            } => format!(
                "(update (record (a {}) (m {})){}).{projected}",
                first.lisp(),
                second.lisp(),
                spaced(changes, |(label, value)| match value {
                    Some(value) => format!("({label} {})", value.lisp()),
                    None => format!("({label} {label})"),
                })
            ),
            Number::Punned(name, x) => format!("(record ({name} {name}) (m {})).{name}", x.lisp()),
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
            Number::Match(matched) => matched.lisp(),
            Number::Pipe(x, name, body) => {
                format!("(▷ {} (lambda ({name}) {}))", x.lisp(), body.lisp())
            }
            Number::Compose {
                forward,
                first,
                second,
                argument,
            } => format!(
                "(({} (lambda ({}) {}) (lambda ({}) {})) {})",
                if *forward { "⨾" } else { "∘" },
                first.0,
                first.1.lisp(),
                second.0,
                second.1.lisp(),
                argument.lisp()
            ),
            Number::Annotated(annotated) => annotated.lisp(),
            Number::Truncate(real, Opening::Local) => format!("Float.(truncate {})", real.lisp()),
            Number::Truncate(real, Opening::Module) => format!("(truncate {})", real.lisp()),
            Number::Call(name, arguments) if arguments.is_empty() => (*name).to_owned(),
            Number::Call(name, arguments) => {
                format!("({name}{})", spaced(arguments, Number::lisp))
            }
            Number::Infix(name, x, y) => format!("({name} {} {})", x.lisp(), y.lisp()),
            Number::Prefix(name, x) | Number::Postfix(name, x) => {
                format!("({name} {})", x.lisp())
            }
            Number::RuleUse(operands) => rule_use(operands, Number::lisp),
        }
    }

    /// The expression in the standard surface, with every operator application in parentheses.
    pub(super) fn standard(&self) -> String {
        match self {
            Number::Literal(value) => value.to_string(),
            Number::Variable(name) => (*name).to_owned(),
            Number::Add(x, y) => format!("({} + {})", x.standard(), y.standard()),
            Number::Subtract(x, y) => format!("({} - {})", x.standard(), y.standard()),
            Number::Multiply(x, y) => format!("({} * {})", x.standard(), y.standard()),
            Number::Divide(x, y) => format!(
                "({} / (({} * {}) + 1))",
                x.standard(),
                y.standard(),
                y.standard()
            ),
            Number::Negate(x) => format!("(- {})", x.standard()),
            Number::If(condition, x, y) => format!(
                "(if {} then {} else {})",
                condition.standard(),
                x.standard(),
                y.standard()
            ),
            Number::Cond(clauses, otherwise) => format!(
                "({}{})",
                clauses
                    .iter()
                    .map(|(condition, result)| format!(
                        "if {} then {} else ",
                        condition.standard(),
                        result.standard()
                    ))
                    .collect::<String>(),
                otherwise.standard()
            ),
            Number::Let(name, value, body) => format!(
                "({} where {name} = {})",
                body.standard(),
                value.without(name).standard()
            ),
            Number::LetMany(bindings, body) => bindings
                .iter()
                .rev()
                .fold(body.standard(), |body, (name, value)| {
                    format!("({body} where {name} = {})", value.standard())
                }),
            Number::Apply(name, body, argument) => {
                format!("(({name} ⇒ {}) {})", body.standard(), argument.standard())
            }
            Number::ApplyTwo(first, second, body, x, y) => format!(
                "(({first} {second} ⇒ {}) {} {})",
                body.standard(),
                x.standard(),
                y.standard()
            ),
            Number::First(x, y) => format!("(first ({}, {}))", x.standard(), y.standard()),
            Number::Sum(items) => format!("(sum [{}])", joined(items, Number::standard, ", ")),
            Number::Cons(_, head, tail) => format!(
                "(sum ({} ∷ [{}]))",
                head.standard(),
                joined(tail, Number::standard, ", ")
            ),
            Number::Chain(operator, operands) => {
                let (spelling, unit) = match operator {
                    Arithmetic::Add => ("+", "0"),
                    Arithmetic::Multiply => ("*", "1"),
                };
                match operands.split_first() {
                    None => unit.to_owned(),
                    Some((first, rest)) => rest.iter().fold(first.standard(), |sofar, operand| {
                        format!("({sofar} {spelling} {})", operand.standard())
                    }),
                }
            }
            Number::Field(x, y) => format!("({{ l = {}, m = {} }}.m)", x.standard(), y.standard()),
            Number::Update {
                first,
                second,
                changes,
                projected,
            } => format!(
                "({{ {{ a = {}, m = {} }} with {} }}.{projected})",
                first.standard(),
                second.standard(),
                joined(
                    changes,
                    |(label, value)| match value {
                        Some(value) => format!("{label} = {}", value.standard()),
                        None => (*label).to_owned(),
                    },
                    ", "
                )
            ),
            Number::Punned(name, x) => format!("({{ {name}, m = {} }}.{name})", x.standard()),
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
            Number::Match(matched) => matched.standard(),
            Number::Pipe(x, name, body) => {
                format!("({} ▷ ({name} ⇒ {}))", x.standard(), body.standard())
            }
            Number::Compose {
                forward,
                first,
                second,
                argument,
            } => format!(
                "((({} ⇒ {}) {} ({} ⇒ {})) {})",
                first.0,
                first.1.standard(),
                if *forward { "⨾" } else { "∘" },
                second.0,
                second.1.standard(),
                argument.standard()
            ),
            Number::Annotated(annotated) => annotated.standard(),
            Number::Truncate(real, Opening::Local) => {
                format!("Float.(truncate {})", real.standard())
            }
            Number::Truncate(real, Opening::Module) => format!("(truncate {})", real.standard()),
            Number::Call(name, arguments) if arguments.is_empty() => (*name).to_owned(),
            Number::Call(name, arguments) => {
                format!("({name}{})", spaced(arguments, Number::standard))
            }
            Number::Infix(name, x, y) => format!("({} {name} {})", x.standard(), y.standard()),
            Number::Prefix(name, x) => format!("({name} {})", x.standard()),
            Number::Postfix(name, x) => format!("({} {name})", x.standard()),
            Number::RuleUse(operands) => rule_use(operands, Number::standard),
        }
    }
}

impl Truth {
    pub(super) fn without_variables(&self, removed: &dyn Fn(Name) -> bool) -> Truth {
        let number = |number: &Number| Box::new(number.without_variables(removed));
        let truth = |truth: &Truth| Box::new(truth.without_variables(removed));
        let text = |text: &Text| Box::new(text.without_variables(removed));
        match self {
            Truth::Constant(_) | Truth::SameTree(..) => self.clone(),
            Truth::Less(x, y) => Truth::Less(number(x), number(y)),
            Truth::Equal(x, y) => Truth::Equal(number(x), number(y)),
            Truth::NotEqual(x, y) => Truth::NotEqual(number(x), number(y)),
            Truth::LessOrEqual(x, y) => Truth::LessOrEqual(number(x), number(y)),
            Truth::Greater(x, y) => Truth::Greater(number(x), number(y)),
            Truth::GreaterOrEqual(x, y) => Truth::GreaterOrEqual(number(x), number(y)),
            Truth::And(p, q) => Truth::And(truth(p), truth(q)),
            Truth::Or(p, q) => Truth::Or(truth(p), truth(q)),
            Truth::Not(p) => Truth::Not(truth(p)),
            Truth::Chain(conjunction, operands) => Truth::Chain(
                *conjunction,
                operands
                    .iter()
                    .map(|operand| operand.without_variables(removed))
                    .collect(),
            ),
            Truth::SameText(x, y) => Truth::SameText(text(x), text(y)),
        }
    }

    pub(super) fn lisp(&self) -> String {
        match self {
            Truth::Constant(true) => "True".to_owned(),
            Truth::Constant(false) => "False".to_owned(),
            Truth::Less(x, y) => format!("(< {} {})", x.lisp(), y.lisp()),
            Truth::Equal(x, y) => format!("(== {} {})", x.lisp(), y.lisp()),
            Truth::NotEqual(x, y) => format!("(≠ {} {})", x.lisp(), y.lisp()),
            Truth::LessOrEqual(x, y) => format!("(≤ {} {})", x.lisp(), y.lisp()),
            Truth::Greater(x, y) => format!("(> {} {})", x.lisp(), y.lisp()),
            Truth::GreaterOrEqual(x, y) => format!("(≥ {} {})", x.lisp(), y.lisp()),
            Truth::And(p, q) => format!("(&& {} {})", p.lisp(), q.lisp()),
            Truth::Or(p, q) => format!("(|| {} {})", p.lisp(), q.lisp()),
            Truth::Not(p) => format!("(not {})", p.lisp()),
            Truth::Chain(conjunction, operands) => format!(
                "({}{})",
                if *conjunction { "and" } else { "or" },
                spaced(operands, Truth::lisp)
            ),
            Truth::SameText(x, y) => format!("(== {} {})", x.lisp(), y.lisp()),
            Truth::SameTree(x, y, long) => {
                format!("(== {} {})", x.quoted_lisp(*long), y.quoted_lisp(*long))
            }
        }
    }

    pub(super) fn standard(&self) -> String {
        match self {
            Truth::Constant(true) => "True".to_owned(),
            Truth::Constant(false) => "False".to_owned(),
            Truth::Less(x, y) => format!("({} < {})", x.standard(), y.standard()),
            Truth::Equal(x, y) => format!("({} == {})", x.standard(), y.standard()),
            Truth::NotEqual(x, y) => format!("({} ≠ {})", x.standard(), y.standard()),
            Truth::LessOrEqual(x, y) => format!("({} ≤ {})", x.standard(), y.standard()),
            Truth::Greater(x, y) => format!("({} > {})", x.standard(), y.standard()),
            Truth::GreaterOrEqual(x, y) => format!("({} ≥ {})", x.standard(), y.standard()),
            Truth::And(p, q) => format!("({} ∧ {})", p.standard(), q.standard()),
            Truth::Or(p, q) => format!("({} ∨ {})", p.standard(), q.standard()),
            Truth::Not(p) => format!("(not {})", p.standard()),
            Truth::Chain(conjunction, operands) => {
                let (spelling, unit) = if *conjunction {
                    ("∧", "True")
                } else {
                    ("∨", "False")
                };
                match operands.split_first() {
                    None => unit.to_owned(),
                    Some((first, rest)) => rest.iter().fold(first.standard(), |sofar, operand| {
                        format!("({sofar} {spelling} {})", operand.standard())
                    }),
                }
            }
            Truth::SameText(x, y) => format!("({} == {})", x.standard(), y.standard()),
            Truth::SameTree(x, y, _) => {
                format!("((quote {}) == (quote {}))", x.standard(), y.standard())
            }
        }
    }
}

impl Text {
    pub(super) fn without_variables(&self, removed: &dyn Fn(Name) -> bool) -> Text {
        match self {
            Text::Literal(_) => self.clone(),
            Text::Append(parts) => Text::Append(
                parts
                    .iter()
                    .map(|part| part.without_variables(removed))
                    .collect(),
            ),
            Text::Show(x) => Text::Show(Box::new(x.without_variables(removed))),
        }
    }

    /// A string literal, the same in both surfaces.
    pub(super) fn literal(characters: &[(char, bool)]) -> String {
        let contents = characters
            .iter()
            .map(|(character, escaped)| match (character, escaped) {
                (_, true) => format!("\\u{{{:x}}}", u32::from(*character)),
                ('"', false) => "\\\"".to_owned(),
                ('\\', false) => "\\\\".to_owned(),
                ('\n', false) => "\\n".to_owned(),
                ('\t', false) => "\\t".to_owned(),
                (character, false) if character.is_control() => {
                    format!("\\u{{{:x}}}", u32::from(*character))
                }
                (character, false) => character.to_string(),
            })
            .collect::<String>();
        format!("\"{contents}\"")
    }

    pub(super) fn lisp(&self) -> String {
        match self {
            Text::Literal(characters) => Text::literal(characters),
            Text::Append(parts) => format!("(⧺{})", spaced(parts, Text::lisp)),
            Text::Show(x) => format!("(show {})", x.lisp()),
        }
    }

    pub(super) fn standard(&self) -> String {
        match self {
            Text::Literal(characters) => Text::literal(characters),
            Text::Append(parts) => match parts.split_first() {
                None => "\"\"".to_owned(),
                Some((first, rest)) => rest.iter().fold(first.standard(), |sofar, part| {
                    format!("({sofar} ⧺ {})", part.standard())
                }),
            },
            Text::Show(x) => format!("(show {})", x.standard()),
        }
    }
}

impl Real {
    pub(super) fn without_variables(&self, removed: &dyn Fn(Name) -> bool) -> Real {
        let boxed = |real: &Real| Box::new(real.without_variables(removed));
        match self {
            Real::Literal { .. } | Real::Pi => self.clone(),
            Real::FromInteger(x) => Real::FromInteger(Box::new(x.without_variables(removed))),
            Real::Add(x, y) => Real::Add(boxed(x), boxed(y)),
            Real::Subtract(x, y) => Real::Subtract(boxed(x), boxed(y)),
            Real::Multiply(x, y) => Real::Multiply(boxed(x), boxed(y)),
            Real::Negate(x) => Real::Negate(boxed(x)),
        }
    }

    /// A float literal, the same in both surfaces: the digits with a point after the first, or
    /// after the last when the literal is not scientific, and the exponent that makes up for
    /// where the point is.
    pub(super) fn literal(digits: u32, exponent: i8, scientific: bool) -> String {
        let written = digits.to_string();
        let places = i32::try_from(written.len()).unwrap_or(0) - 1;
        let (whole, fraction) = written.split_at(1);
        match (scientific, exponent) {
            (true, _) => format!(
                "{whole}.{}e{}",
                if fraction.is_empty() { "0" } else { fraction },
                i32::from(exponent) + places
            ),
            (false, 0) => format!("{written}.0"),
            (false, _) => format!("{written}.0e{exponent}"),
        }
    }

    /// The expression in the Lisp surface.  The Lisp layer's `-` names the integers' `_-_`
    /// wherever it is used, so subtraction and negation name `Float`'s by their mixfix names.
    pub(super) fn lisp(&self) -> String {
        match self {
            Real::Literal {
                digits,
                exponent,
                scientific,
            } => Real::literal(*digits, *exponent, *scientific),
            Real::FromInteger(x) => format!("(fromInteger {})", x.lisp()),
            Real::Pi => "pi".to_owned(),
            Real::Add(x, y) => format!("(+ {} {})", x.lisp(), y.lisp()),
            Real::Subtract(x, y) => format!("(_-_ {} {})", x.lisp(), y.lisp()),
            Real::Multiply(x, y) => format!("(* {} {})", x.lisp(), y.lisp()),
            Real::Negate(x) => format!("(-_ {})", x.lisp()),
        }
    }

    pub(super) fn standard(&self) -> String {
        match self {
            Real::Literal {
                digits,
                exponent,
                scientific,
            } => Real::literal(*digits, *exponent, *scientific),
            Real::FromInteger(x) => format!("(fromInteger {})", x.standard()),
            Real::Pi => "pi".to_owned(),
            Real::Add(x, y) => format!("({} + {})", x.standard(), y.standard()),
            Real::Subtract(x, y) => format!("({} - {})", x.standard(), y.standard()),
            Real::Multiply(x, y) => format!("({} * {})", x.standard(), y.standard()),
            Real::Negate(x) => format!("(- {})", x.standard()),
        }
    }
}

impl Tree {
    /// The tree as a quotation writes it in the Lisp surface, with the long spellings or the
    /// short ones.
    pub(super) fn quoted_lisp(&self, long: bool) -> String {
        if long {
            format!("(quote {})", self.lisp(long))
        } else {
            format!("'{}", self.lisp(long))
        }
    }

    pub(super) fn lisp(&self, long: bool) -> String {
        match self {
            Tree::Name(name) => (*name).to_owned(),
            Tree::Integer(value) => value.to_string(),
            Tree::Group(head, items) => {
                format!("({head}{})", spaced(items, |item| item.lisp(long)))
            }
            Tree::Unquote(tree) if long => format!("(unquote {})", tree.quoted_lisp(long)),
            Tree::Unquote(tree) => format!(",{}", tree.quoted_lisp(long)),
            Tree::Splice(trees) => format!(
                "{}(list{}){}",
                if long { "(unquoteSplice " } else { ",@" },
                spaced(trees, |tree| tree.quoted_lisp(long)),
                if long { ")" } else { "" }
            ),
        }
    }

    /// The tree as the operand of `quote` writes it in the standard surface, where a group is an
    /// application.
    pub(super) fn standard(&self) -> String {
        match self {
            Tree::Name(name) => (*name).to_owned(),
            Tree::Integer(value) => value.to_string(),
            Tree::Group(head, items) => format!("({head}{})", spaced(items, Tree::standard)),
            Tree::Unquote(tree) => format!("(unquote (quote {}))", tree.standard()),
            Tree::Splice(trees) => format!(
                "(unquoteSplice [{}])",
                joined(trees, |tree| format!("quote {}", tree.standard()), ", ")
            ),
        }
    }

    /// The body of a macro in the standard surface, where its parameters are unquoted and the
    /// list of its remaining arguments is spliced.
    pub(super) fn template_standard(&self, parameters: &[Name], rest: Option<Name>) -> String {
        match self {
            Tree::Name(name) if parameters.contains(name) => format!("(unquote {name})"),
            Tree::Name(name) if rest == Some(*name) => format!("(unquoteSplice {name})"),
            Tree::Group(head, items) => format!(
                "({head}{})",
                spaced(items, |item| item.template_standard(parameters, rest))
            ),
            _ => self.standard(),
        }
    }

    pub(super) fn template_lisp(&self, parameters: &[Name], rest: Option<Name>) -> String {
        match self {
            Tree::Name(name) if parameters.contains(name) => format!(",{name}"),
            Tree::Name(name) if rest == Some(*name) => format!(",@{name}"),
            Tree::Group(head, items) => format!(
                "({head}{})",
                spaced(items, |item| item.template_lisp(parameters, rest))
            ),
            _ => self.lisp(false),
        }
    }
}

impl TypeExpression {
    pub(super) fn lisp(&self) -> String {
        match self {
            TypeExpression::Integer => "Integer".to_owned(),
            TypeExpression::Variable(name) => (*name).to_owned(),
            TypeExpression::Arrow(..) => {
                let (parameters, result) = self.arrows();
                format!(
                    "(→{} {})",
                    spaced(&parameters, TypeExpression::lisp),
                    result.lisp()
                )
            }
            TypeExpression::Pair(x, y) => format!("(Pair {} {})", x.lisp(), y.lisp()),
            TypeExpression::List(element) => format!("(List {})", element.lisp()),
            TypeExpression::Named(name, arguments) if arguments.is_empty() => (*name).to_owned(),
            TypeExpression::Named(name, arguments) => {
                format!("({name}{})", spaced(arguments, TypeExpression::lisp))
            }
        }
    }

    /// The parameters of a curried function type and its result.
    pub(super) fn arrows(&self) -> (Vec<TypeExpression>, TypeExpression) {
        match self {
            TypeExpression::Arrow(parameter, result) => {
                let (parameters, result) = result.arrows();
                (
                    std::iter::once((**parameter).clone())
                        .chain(parameters)
                        .collect(),
                    result,
                )
            }
            _ => (Vec::new(), self.clone()),
        }
    }

    /// The type in the standard surface, in parentheses when `nested` and it is not one word.
    pub(super) fn standard(&self, nested: bool) -> String {
        let wrap = |text: String| if nested { format!("({text})") } else { text };
        match self {
            TypeExpression::Integer => "Integer".to_owned(),
            TypeExpression::Variable(name) => (*name).to_owned(),
            TypeExpression::Arrow(parameter, result) => wrap(format!(
                "{} → {}",
                parameter.standard(matches!(**parameter, TypeExpression::Arrow(..))),
                result.standard(false)
            )),
            TypeExpression::Pair(x, y) => format!("({}, {})", x.standard(false), y.standard(false)),
            TypeExpression::List(element) => wrap(format!("List {}", element.standard(true))),
            TypeExpression::Named(name, arguments) if arguments.is_empty() => (*name).to_owned(),
            TypeExpression::Named(name, arguments) => wrap(format!(
                "{name}{}",
                spaced(arguments, |argument| argument.standard(true))
            )),
        }
    }
}

impl Annotated {
    pub(super) fn without_variables(&self, removed: &dyn Fn(Name) -> bool) -> Annotated {
        let number = |number: &Number| number.without_variables(removed);
        match self {
            Annotated::Integer(x, annotation) => Annotated::Integer(number(x), annotation.clone()),
            Annotated::Lambda(name, body, argument, annotation) => {
                Annotated::Lambda(name, number(body), number(argument), annotation.clone())
            }
            Annotated::Pair(x, y, annotation) => {
                Annotated::Pair(number(x), number(y), annotation.clone())
            }
            Annotated::List(items, annotation) => {
                Annotated::List(items.iter().map(number).collect(), annotation.clone())
            }
        }
    }

    pub(super) fn lisp(&self) -> String {
        match self {
            Annotated::Integer(x, annotation) => {
                format!("(annotate {} {})", x.lisp(), annotation.lisp())
            }
            Annotated::Lambda(name, body, argument, annotation) => format!(
                "((annotate (lambda ({name}) {}) {}) {})",
                body.lisp(),
                annotation.lisp(),
                argument.lisp()
            ),
            Annotated::Pair(x, y, annotation) => format!(
                "(first (annotate (pair {} {}) {}))",
                x.lisp(),
                y.lisp(),
                annotation.lisp()
            ),
            Annotated::List(items, annotation) => format!(
                "(sum (annotate (list{}) {}))",
                spaced(items, Number::lisp),
                annotation.lisp()
            ),
        }
    }

    pub(super) fn standard(&self) -> String {
        match self {
            Annotated::Integer(x, annotation) => {
                format!("({} : {})", x.standard(), annotation.standard(false))
            }
            Annotated::Lambda(name, body, argument, annotation) => format!(
                "((({name} ⇒ {}) : {}) {})",
                body.standard(),
                annotation.standard(false),
                argument.standard()
            ),
            Annotated::Pair(x, y, annotation) => format!(
                "(first (({}, {}) : {}))",
                x.standard(),
                y.standard(),
                annotation.standard(false)
            ),
            Annotated::List(items, annotation) => format!(
                "(sum ([{}] : {}))",
                joined(items, Number::standard, ", "),
                annotation.standard(false)
            ),
        }
    }
}

impl Match {
    pub(super) fn without_variables(&self, removed: &dyn Fn(Name) -> bool) -> Match {
        let number = |number: &Number| number.without_variables(removed);
        Match {
            subject: match &self.subject {
                Subject::Integer(x) => Subject::Integer(number(x)),
                Subject::Pair(x, y) => Subject::Pair(number(x), number(y)),
                Subject::List(items) => Subject::List(items.iter().map(number).collect()),
                Subject::Option(item) => Subject::Option(item.as_ref().map(number)),
                Subject::Data(name, fields) => {
                    Subject::Data(name, fields.iter().map(number).collect())
                }
            },
            clauses: self
                .clauses
                .iter()
                .map(|clause| Clause {
                    pattern: clause.pattern.clone(),
                    guard: clause
                        .guard
                        .as_ref()
                        .map(|guard| guard.without_variables(removed)),
                    body: number(&clause.body),
                })
                .collect(),
        }
    }

    pub(super) fn lisp(&self) -> String {
        let subject = match &self.subject {
            Subject::Integer(x) => x.lisp(),
            Subject::Pair(x, y) => format!("(pair {} {})", x.lisp(), y.lisp()),
            Subject::List(items) => format!("(list{})", spaced(items, Number::lisp)),
            Subject::Option(None) => "None".to_owned(),
            Subject::Option(Some(x)) => format!("(Some {})", x.lisp()),
            Subject::Data(name, fields) if fields.is_empty() => (*name).to_owned(),
            Subject::Data(name, fields) => format!("({name}{})", spaced(fields, Number::lisp)),
        };
        format!(
            "(match {subject}{})",
            spaced(&self.clauses, |clause| match &clause.guard {
                Some(guard) => format!(
                    "({} (when {}) {})",
                    clause.pattern.lisp(),
                    guard.lisp(),
                    clause.body.lisp()
                ),
                None => format!("({} {})", clause.pattern.lisp(), clause.body.lisp()),
            })
        )
    }

    pub(super) fn standard(&self) -> String {
        let subject = match &self.subject {
            Subject::Integer(x) => x.standard(),
            Subject::Pair(x, y) => format!("({}, {})", x.standard(), y.standard()),
            Subject::List(items) => format!("[{}]", joined(items, Number::standard, ", ")),
            Subject::Option(None) => "None".to_owned(),
            Subject::Option(Some(x)) => format!("(Some {})", x.standard()),
            Subject::Data(name, fields) if fields.is_empty() => (*name).to_owned(),
            Subject::Data(name, fields) => {
                format!("({name}{})", spaced(fields, Number::standard))
            }
        };
        let guard = |clause: &Clause| match &clause.guard {
            Some(guard) => format!(" when {}", guard.standard()),
            None => String::new(),
        };
        format!(
            "(match {subject}{})",
            self.clauses
                .iter()
                .flat_map(|clause| clause.pattern.alternatives().into_iter().map(
                    move |pattern| format!(
                        " | {}{} ⇒ {}",
                        pattern.standard(false),
                        guard(clause),
                        clause.body.standard()
                    )
                ))
                .collect::<String>()
        )
    }
}

impl Pattern {
    /// The variables the pattern binds, in order.
    pub(super) fn variables(&self) -> Vec<Name> {
        match self {
            Pattern::Variable(name) => vec![name],
            Pattern::Wildcard | Pattern::Literal(_) | Pattern::Or(_) => Vec::new(),
            Pattern::Pair(x, y) | Pattern::Cons(x, y) => {
                x.variables().into_iter().chain(y.variables()).collect()
            }
            Pattern::List(items) | Pattern::Constructor(_, items) => {
                items.iter().flat_map(Pattern::variables).collect()
            }
        }
    }

    /// The pattern with every variable after the first of its name replaced by a wildcard, so
    /// that it binds each name once, and the names it binds.
    pub(super) fn deduplicated(&self, seen: Vec<Name>) -> (Pattern, Vec<Name>) {
        let all = |items: &[Pattern], seen: Vec<Name>| {
            items.iter().fold((Vec::new(), seen), |(done, seen), item| {
                let (item, seen) = item.deduplicated(seen);
                (done.into_iter().chain([item]).collect(), seen)
            })
        };
        match self {
            Pattern::Variable(name) if seen.contains(name) => (Pattern::Wildcard, seen),
            Pattern::Variable(name) => (self.clone(), seen.into_iter().chain([*name]).collect()),
            Pattern::Wildcard | Pattern::Literal(_) | Pattern::Or(_) => (self.clone(), seen),
            Pattern::Pair(x, y) => {
                let (x, seen) = x.deduplicated(seen);
                let (y, seen) = y.deduplicated(seen);
                (Pattern::Pair(Box::new(x), Box::new(y)), seen)
            }
            Pattern::Cons(x, y) => {
                let (x, seen) = x.deduplicated(seen);
                let (y, seen) = y.deduplicated(seen);
                (Pattern::Cons(Box::new(x), Box::new(y)), seen)
            }
            Pattern::List(items) => {
                let (items, seen) = all(items, seen);
                (Pattern::List(items), seen)
            }
            Pattern::Constructor(name, items) => {
                let (items, seen) = all(items, seen);
                (Pattern::Constructor(name, items), seen)
            }
        }
    }

    /// The patterns that the standard surface writes a clause for each of.
    pub(super) fn alternatives(&self) -> Vec<Pattern> {
        match self {
            Pattern::Or(alternatives) => alternatives.clone(),
            _ => vec![self.clone()],
        }
    }

    pub(super) fn lisp(&self) -> String {
        match self {
            Pattern::Wildcard => "_".to_owned(),
            Pattern::Variable(name) => (*name).to_owned(),
            Pattern::Literal(value) => value.to_string(),
            Pattern::Pair(x, y) => format!("(pair {} {})", x.lisp(), y.lisp()),
            Pattern::List(items) => format!("(list{})", spaced(items, Pattern::lisp)),
            Pattern::Cons(x, y) => format!("(Cons {} {})", x.lisp(), y.lisp()),
            Pattern::Constructor(name, items) if items.is_empty() => (*name).to_owned(),
            Pattern::Constructor(name, items) => {
                format!("({name}{})", spaced(items, Pattern::lisp))
            }
            Pattern::Or(alternatives) => format!("(or{})", spaced(alternatives, Pattern::lisp)),
        }
    }

    /// The pattern in the standard surface, in parentheses when `nested` and it is an
    /// application.
    pub(super) fn standard(&self, nested: bool) -> String {
        let wrap = |text: String| if nested { format!("({text})") } else { text };
        match self {
            Pattern::Wildcard => "_".to_owned(),
            Pattern::Variable(name) => (*name).to_owned(),
            Pattern::Literal(value) => value.to_string(),
            Pattern::Pair(x, y) => format!("({}, {})", x.standard(false), y.standard(false)),
            Pattern::List(items) => {
                format!("[{}]", joined(items, |item| item.standard(false), ", "))
            }
            Pattern::Cons(x, y) => wrap(format!("{} ∷ {}", x.standard(true), y.standard(true))),
            Pattern::Constructor(name, items) if items.is_empty() => (*name).to_owned(),
            Pattern::Constructor(name, items) => wrap(format!(
                "{name}{}",
                spaced(items, |item| item.standard(true))
            )),
            Pattern::Or(alternatives) => joined(
                alternatives,
                |alternative| alternative.standard(nested),
                " | ",
            ),
        }
    }
}

impl Item {
    pub(super) fn lisp(&self) -> String {
        match self {
            Item::Function {
                name,
                signature,
                clauses,
            } => {
                let arity = clauses.first().map_or(0, |clause| clause.parameters.len());
                let signature = if *signature {
                    format!(
                        "(signature {name} (→{} Integer))\n",
                        " Integer".repeat(arity)
                    )
                } else {
                    String::new()
                };
                let definition = match clauses.as_slice() {
                    [clause] if clause.guard.is_none() => format!(
                        "(define ({name}{}) {})",
                        spaced(&clause.parameters, Pattern::lisp),
                        clause.body.lisp()
                    ),
                    _ => format!(
                        "(define {name}{})",
                        spaced(clauses, |clause| format!(
                            "([{}]{} {})",
                            joined(&clause.parameters, Pattern::lisp, " "),
                            match &clause.guard {
                                Some(guard) => format!(" (when {})", guard.lisp()),
                                None => String::new(),
                            },
                            clause.body.lisp()
                        ))
                    ),
                };
                format!("{signature}{definition}")
            }
            Item::Value(name, value) => format!("(define {name} {})", value.lisp()),
            Item::Operator {
                fixity,
                level,
                name,
                body,
            } => {
                let parameters = match fixity {
                    Fixity::Prefix | Fixity::Postfix => " a",
                    _ => " a b",
                };
                format!(
                    "({} {level} {})\n(define ({}{parameters}) {})",
                    fixity_words(*fixity),
                    mixfix(*fixity, name),
                    mixfix(*fixity, name),
                    body.lisp()
                )
            }
            Item::Data {
                name,
                parameter,
                constructors,
            } => format!(
                "(type {}{})",
                if *parameter {
                    format!("({name} a)")
                } else {
                    (*name).to_owned()
                },
                spaced(constructors, |(constructor, fields)| if fields.is_empty() {
                    (*constructor).to_owned()
                } else {
                    format!("({constructor}{})", spaced(fields, TypeExpression::lisp))
                })
            ),
            Item::TypeAlias(name, parameters, aliased) => format!(
                "(type-alias ({name}{}) {})",
                spaced(parameters, |parameter| (*parameter).to_owned()),
                aliased.lisp()
            ),
            Item::Macro {
                name,
                context,
                parameters,
                rest,
                body,
            } => format!(
                "(macro ({name}{}{}{}) '{})",
                if *context { " (context here)" } else { "" },
                spaced(parameters, |parameter| (*parameter).to_owned()),
                rest.map(|rest| format!(" (rest {rest})"))
                    .unwrap_or_default(),
                body.template_lisp(parameters, *rest)
            ),
            Item::Alias(new, existing) => format!("(alias {new} {existing})"),
            Item::Hide(name) => format!("(hide {name})"),
            Item::Open(module) => format!("(open {module})"),
            Item::Syntax(holes, template) => format!(
                "(syntax expression ({}) {})",
                rule_pieces(*holes),
                template.lisp()
            ),
        }
    }

    pub(super) fn standard(&self) -> String {
        match self {
            Item::Function {
                name,
                signature,
                clauses,
            } => {
                let arity = clauses.first().map_or(0, |clause| clause.parameters.len());
                let signature = if *signature {
                    format!("{name} : {}Integer\n", "Integer → ".repeat(arity))
                } else {
                    String::new()
                };
                format!(
                    "{signature}{}",
                    joined(
                        clauses,
                        |clause| format!(
                            "{name}{}{} = {}",
                            spaced(&clause.parameters, |parameter| parameter.standard(true)),
                            match &clause.guard {
                                Some(guard) => format!(" when {}", guard.standard()),
                                None => String::new(),
                            },
                            clause.body.standard()
                        ),
                        "\n"
                    )
                )
            }
            Item::Value(name, value) => format!("{name} = {}", value.standard()),
            Item::Operator {
                fixity,
                level,
                name,
                body,
            } => {
                let left = match fixity {
                    Fixity::Prefix => format!("{name} a"),
                    Fixity::Postfix => format!("a {name}"),
                    _ => format!("a {name} b"),
                };
                format!(
                    "{} {level} {}\n{left} = {}",
                    fixity_words(*fixity),
                    mixfix(*fixity, name),
                    body.standard()
                )
            }
            Item::Data {
                name,
                parameter,
                constructors,
            } => format!(
                "type {name}{} ={}",
                if *parameter { " a" } else { "" },
                constructors
                    .iter()
                    .map(|(constructor, fields)| format!(
                        " | {constructor}{}",
                        spaced(fields, |field| field.standard(true))
                    ))
                    .collect::<String>()
            ),
            Item::TypeAlias(name, parameters, aliased) => format!(
                "type {name}{} = {}",
                spaced(parameters, |parameter| (*parameter).to_owned()),
                aliased.standard(false)
            ),
            Item::Macro {
                name,
                context,
                parameters,
                rest,
                body,
            } => format!(
                "macro {name}{}{}{} : Syntax = quote {}",
                if *context { " (here : Context)" } else { "" },
                spaced(parameters, |parameter| format!("({parameter} : Syntax)")),
                rest.map(|rest| format!(" ({rest} : List Syntax)"))
                    .unwrap_or_default(),
                body.template_standard(parameters, *rest)
            ),
            Item::Alias(new, existing) => format!("alias {new} {existing}"),
            Item::Hide(name) => format!("hide {name}"),
            Item::Open(module) => format!("open {module}"),
            Item::Syntax(holes, template) => format!(
                "syntax expression {} = {}",
                rule_pieces(*holes),
                template.standard()
            ),
        }
    }
}

impl Program {
    /// The program in a surface, with every variable of `main` bound.
    pub(super) fn written(&self, surface: Surface) -> String {
        let items = self
            .items
            .iter()
            .map(|item| match surface {
                Surface::Lisp => item.lisp(),
                Surface::Standard => item.standard(),
            })
            .map(|item| format!("{item}\n\n"))
            .collect::<String>();
        match surface {
            Surface::Lisp => format!(
                "{items}(define main (let ((a 3) (b 5) (c 7) (d 11)) {}))\n",
                self.main.lisp()
            ),
            Surface::Standard => format!(
                "{items}main =\n  a = 3\n  b = 5\n  c = 7\n  d = 11\n  {}\n",
                self.main.standard()
            ),
        }
    }
}
