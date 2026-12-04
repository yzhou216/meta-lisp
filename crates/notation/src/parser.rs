// SPDX-FileCopyrightText: 2026 Yiyu Zhou <yiyu@yiyuzhou.io>
//
// SPDX-License-Identifier: GPL-3.0-or-later

//! The notation parser: a Pratt parser extended for mixfix operators, after Danielsson and
//! Norell, "Parsing Mixfix Operators" (2008), with `syntax` rules from the scope.  Rules that
//! start with a literal are indexed by it; rules that start with a hole are indexed by the
//! literal after the hole and continue an expression already read.  A rule whose first piece
//! is a `pattern` hole reads its left side as an expression and reinterprets it, which is how
//! `x y => body` and definition lines work.
//!
//! Every function takes a cursor and returns a new one, so trying a rule and falling back to
//! another is a matter of keeping the old cursor.

use std::{cell::RefCell, cmp::Reverse, collections::HashMap, fmt, ops::ControlFlow, sync::Arc};

use imbl::HashSet;
use meta_lisp_diagnostics::{Diagnostic, Outcome, SourceFile, Span};
use meta_lisp_reader::{Item, NestedGroup, Token, TokenKind};
use meta_lisp_tree::{
    Associativity, BlockReference, Fixity, Level, MixfixElement, NotationScope, Piece, Repeat,
    ScopeSet, Symbol, Syntax, SyntaxKind, SyntaxRule,
};

use crate::{
    cursor::Cursor,
    lookup::Lookup,
    template::{Bindings, Matched, instantiate},
};

/// What the parser needs from the place it reads: the notation in scope, the scopes that names
/// read from tokens get, the source file, and which names are macros there.
#[derive(Clone, Debug)]
pub struct Context {
    pub scope: Arc<NotationScope>,
    pub scopes: ScopeSet,
    pub source: Arc<SourceFile>,
    pub macros: Option<Arc<dyn Macros>>,
}

/// Which names are bound to procedural macros where a line is read.  An indented group after
/// a call of a macro is one argument, read as a block, rather than more of the line, which is
/// how a macro call on a binding line takes a declaration.
pub trait Macros: fmt::Debug {
    fn is_macro(&self, name: &Syntax) -> bool;
}

/// How tightly an expression binds.  Atoms and applications bind tighter than every level.
type Strength = u32;
const ATOM: Strength = Strength::MAX;

#[derive(Clone, Debug)]
struct Term {
    syntax: Syntax,
    strength: Strength,
    /// Whether the term is an application by juxtaposition, which a pattern list splits
    application: bool,
}

impl Term {
    fn atom(syntax: Syntax) -> Self {
        Self {
            syntax,
            strength: ATOM,
            application: false,
        }
    }
}

/// Literal tokens that end the expression being read, because a rule in progress expects them.
type Stops = HashSet<Symbol>;

/// A parse that did not match, with the source offset it reached.  When alternatives all fail,
/// the one that got furthest explains the problem best.
#[derive(Clone, Debug)]
pub(crate) struct Failure {
    pub(crate) diagnostic: Box<Diagnostic>,
    pub(crate) offset: usize,
}

type Parsed<T> = Result<(T, Cursor), Failure>;

fn furthest(first: Failure, second: Failure) -> Failure {
    if second.offset > first.offset {
        second
    } else {
        first
    }
}

#[derive(Clone, Copy, Debug, PartialEq, Eq, Hash)]
enum Mode {
    Expression,
    Pattern,
    Type,
}

impl Mode {
    fn includes(self, category: &str) -> bool {
        match self {
            Mode::Expression => category == "expression",
            Mode::Pattern => category == "pattern" || category == "expression",
            Mode::Type => category == "type",
        }
    }

    fn of(category: &str) -> Option<Mode> {
        match category {
            "expression" | "block" => Some(Mode::Expression),
            "pattern" => Some(Mode::Pattern),
            "type" => Some(Mode::Type),
            _ => None,
        }
    }
}

fn token_matches(token: &Token, literal: &str) -> bool {
    matches!(token.kind, TokenKind::Name | TokenKind::Delimiter) && &*token.text == literal
}

fn leading_literal(rule: &SyntaxRule) -> Option<&Symbol> {
    match rule.pieces.first() {
        Some(Piece::Literal(literal)) => Some(literal),
        _ => None,
    }
}

/// The literals a rule can start with, or `None` for a rule that starts with a hole.
pub(crate) fn starting_literals(rule: &SyntaxRule) -> Option<Stops> {
    match rule.pieces.first() {
        Some(Piece::Literal(_) | Piece::Group { .. }) => {
            let (literals, _) = first_literals(&rule.pieces);
            (!literals.is_empty()).then_some(literals)
        }
        _ => None,
    }
}

fn is_cover_rule(rule: &SyntaxRule) -> bool {
    matches!(rule.pieces.first(), Some(Piece::Hole { category, .. }) if &**category == "pattern")
}

fn rule_strength(rule: &SyntaxRule) -> Strength {
    match (rule.level, rule.pieces.last()) {
        (_, Some(Piece::Literal(_))) if starting_literals(rule).is_some() => ATOM,
        (Level::Number(level), _) => level,
        (Level::Application, _) => ATOM,
    }
}

fn rule_level(rule: &SyntaxRule) -> Strength {
    match rule.level {
        Level::Number(level) => level,
        Level::Application => ATOM,
    }
}

/// Literals that can start a sequence of pieces, and whether the sequence can match nothing.
fn first_literals(pieces: &[Piece]) -> (Stops, bool) {
    pieces
        .iter()
        .try_fold(Stops::new(), |literals, piece| {
            let (first, nullable) = piece_first(piece);
            let literals = literals.union(first);
            if nullable {
                Ok(literals)
            } else {
                Err(literals)
            }
        })
        .map_or_else(|literals| (literals, false), |literals| (literals, true))
}

fn piece_first(piece: &Piece) -> (Stops, bool) {
    match piece {
        Piece::Literal(literal) => (Stops::unit(literal.clone()), false),
        Piece::Hole { repeat, .. } => (
            Stops::new(),
            matches!(repeat, Repeat::Optional | Repeat::ZeroOrMore),
        ),
        Piece::Separated { .. } => (Stops::new(), true),
        Piece::Group {
            alternatives,
            repeat,
            ..
        } => alternatives.iter().fold(
            (
                Stops::new(),
                matches!(repeat, Repeat::Optional | Repeat::ZeroOrMore),
            ),
            |(literals, nullable), alternative| {
                let (first, alternative_nullable) = first_literals(alternative);
                (literals.union(first), nullable || alternative_nullable)
            },
        ),
    }
}

/// Literals that can follow the piece at `index`, given what can follow the whole sequence.
fn follow(pieces: &[Piece], index: usize, after: &Stops) -> Stops {
    let (literals, nullable) = first_literals(&pieces[index + 1..]);
    if nullable {
        literals.union(after.clone())
    } else {
        literals
    }
}

/// Hole names in pieces, which an unmatched optional group binds to nothing.
fn hole_names(pieces: &[Piece]) -> Vec<Symbol> {
    pieces
        .iter()
        .flat_map(|piece| match piece {
            Piece::Literal(_) => Vec::new(),
            Piece::Hole { name, .. } | Piece::Separated { name, .. } => vec![name.clone()],
            Piece::Group {
                name: Some(name), ..
            } => vec![name.clone()],
            Piece::Group {
                name: None,
                alternatives,
                ..
            } => alternatives
                .iter()
                .flat_map(|alternative| hole_names(alternative))
                .collect(),
        })
        .collect()
}

/// A group of a line, named by its file, its span and the mode it is read in.
type GroupKey = (usize, usize, usize, Mode);

fn group_key(span: &Span, mode: Mode) -> GroupKey {
    (
        Arc::as_ptr(span.source()) as usize,
        span.start(),
        span.end(),
        mode,
    )
}

pub(crate) struct Parser<'context> {
    context: &'context Context,
    /// The scope's rules and operators by spelling
    lookup: Lookup,
    /// Groups already read.  A group reads the same wherever it appears, since it starts a new
    /// expression with no stops from outside.  A rule that fails after reading the group it
    /// starts with leaves the next rule to read that group again, so without this record the
    /// time to read nested groups grows exponentially with their depth.
    groups: RefCell<HashMap<GroupKey, Result<Term, Failure>>>,
}

impl<'context> Parser<'context> {
    pub(crate) fn new(context: &'context Context) -> Self {
        Self {
            context,
            lookup: Lookup::of(&context.scope),
            groups: RefCell::new(HashMap::new()),
        }
    }

    /// A group read once, and taken from the record of groups after that.
    fn remembered(
        &self,
        span: &Span,
        mode: Mode,
        read: impl FnOnce() -> Result<Term, Failure>,
    ) -> Result<Term, Failure> {
        let key = group_key(span, mode);
        let known = self.groups.borrow().get(&key).cloned();
        known.unwrap_or_else(|| {
            let term = read();
            self.groups.borrow_mut().insert(key, term.clone());
            term
        })
    }

    /// Reads the parenthesized groups that a group holds alone, each inside the one before,
    /// innermost first, so that reading each finds the group inside it already read.  Reading
    /// them outermost first would recurse once for each level, and the parser's frames take
    /// kilobytes of stack for each, so 50,000 nested parentheses took 400 MB.
    fn read_nested_first(&self, items: &Arc<[Item]>, mode: Mode) {
        let alone = |items: &Arc<[Item]>| match items.as_ref() {
            [Item::Parenthesized { items, span }] => Some((items.clone(), span.clone())),
            _ => None,
        };
        let unread: Vec<(Arc<[Item]>, Span)> =
            std::iter::successors(alone(items), |(items, _)| alone(items))
                .take_while(|(_, span)| !self.groups.borrow().contains_key(&group_key(span, mode)))
                .collect();
        unread.iter().rev().for_each(|(items, span)| {
            let _ = self.remembered(span, mode, || self.parenthesized(items, span, mode));
        });
    }

    fn scope(&self) -> &NotationScope {
        &self.context.scope
    }

    fn fail<T>(&self, cursor: &Cursor, message: impl Into<String>) -> Result<T, Failure> {
        let offset = cursor.offset();
        Err(Failure {
            diagnostic: Box::new(Diagnostic::error("parse", message).at(Span::new(
                self.context.source.clone(),
                offset,
                offset,
            ))),
            offset,
        })
    }

    fn lift(&self, cursor: &Cursor, outcome: Outcome<Cursor>) -> Result<Cursor, Failure> {
        outcome.map_err(|diagnostic| Failure {
            diagnostic,
            offset: cursor.offset(),
        })
    }

    fn span_between(&self, start: &Cursor, end: &Cursor) -> Span {
        let from = start.offset();
        Span::new(
            self.context.source.clone(),
            from,
            end.previous_end().max(from),
        )
    }

    fn name_syntax(&self, token: &Token) -> Syntax {
        Syntax::name(
            token.text.clone(),
            Some(token.span.clone()),
            self.context.scopes.clone(),
        )
    }

    /// The cursor with an indented group at its position read as continuation lines.
    fn continued(&self, cursor: &Cursor) -> Result<Cursor, Failure> {
        self.lift(cursor, cursor.continue_into_nested(&self.scope().tokens))
    }

    /// The cursor itself, or with continuation lines when it is at an indented group.
    fn without_nested(&self, cursor: Cursor) -> Result<Cursor, Failure> {
        if cursor.peek_nested().is_some() {
            self.without_nested(self.continued(&cursor)?)
        } else {
            Ok(cursor)
        }
    }

    // Classification of tokens

    fn prefix_fixities(&self, spelling: &str) -> &[Fixity] {
        if self.scope().mixfix {
            self.lookup.prefix_operators(spelling)
        } else {
            &[]
        }
    }

    fn continuation_fixities(&self, spelling: &str) -> &[Fixity] {
        if self.scope().mixfix {
            self.lookup.continuation_operators(spelling)
        } else {
            &[]
        }
    }

    /// Rules of a mode that start with a literal, most specific and most recent first.
    fn literal_rules(&self, mode: Mode, spelling: &str) -> Vec<Arc<SyntaxRule>> {
        self.ordered(
            self.lookup
                .starting_with(spelling)
                .iter()
                .filter(|rule| mode.includes(&rule.category)),
        )
    }

    /// Rules of a mode that start with a hole and are indexed by a literal.
    fn continuation_rules(&self, mode: Mode, spelling: &str) -> Vec<Arc<SyntaxRule>> {
        self.ordered(
            self.lookup
                .continued_by(spelling)
                .iter()
                .filter(|rule| mode.includes(&rule.category)),
        )
    }

    /// Rules in order of preference: rules with a `group` hole last, since a more specific
    /// hole should win, and later rules before earlier ones.
    fn ordered<'rule>(
        &self,
        rules: impl Iterator<Item = &'rule Arc<SyntaxRule>>,
    ) -> Vec<Arc<SyntaxRule>> {
        let has_group_hole = |rule: &SyntaxRule| {
            rule.pieces.iter().any(
                |piece| matches!(piece, Piece::Hole { category, .. } if &**category == "group"),
            )
        };
        let mut ordered: Vec<(usize, Arc<SyntaxRule>)> = rules.cloned().enumerate().collect();
        ordered.sort_by_key(|(index, rule)| (has_group_hole(rule), Reverse(*index)));
        ordered.into_iter().map(|(_, rule)| rule).collect()
    }

    fn is_stop(&self, token: &Token, stops: &Stops) -> bool {
        matches!(token.kind, TokenKind::Name | TokenKind::Delimiter) && stops.contains(&token.text)
    }

    /// Whether a token continues an expression already read rather than starting a new one.
    fn continues_expression(&self, token: &Token, mode: Mode) -> bool {
        matches!(token.kind, TokenKind::Name | TokenKind::Delimiter)
            && (!self.continuation_fixities(&token.text).is_empty()
                || !self.continuation_rules(mode, &token.text).is_empty())
    }

    /// Whether a token starts a rule or a prefix operator.
    fn starts_rule(&self, token: &Token, mode: Mode) -> bool {
        matches!(token.kind, TokenKind::Name | TokenKind::Delimiter)
            && (!self.prefix_fixities(&token.text).is_empty()
                || !self.literal_rules(mode, &token.text).is_empty())
    }

    fn can_start_atom(&self, item: &Item, stops: &Stops, mode: Mode) -> bool {
        match item {
            Item::Token(token) => match token.kind {
                TokenKind::Name | TokenKind::Delimiter => {
                    !self.is_stop(token, stops)
                        && !self.continues_expression(token, mode)
                        && !self.starts_rule(token, mode)
                }
                _ => true,
            },
            Item::Parenthesized { .. } | Item::Bracketed { .. } => true,
            Item::Nested(_) => false,
        }
    }

    // Expressions

    /// An expression of at least `min` strength.  `cover` is set when the expression starts
    /// where a hole or group starts, which is where a rule such as `=>` may reinterpret it.  At
    /// the strength of an atom, as the last hole of a prefix rule at `level application` reads,
    /// the expression is one argument of an application: an atom and the rules at `level
    /// application` after it, such as projection.
    fn expression(
        &self,
        cursor: Cursor,
        min: Strength,
        stops: &Stops,
        cover: bool,
        mode: Mode,
    ) -> Parsed<Term> {
        let cursor = self.without_nested(cursor)?;
        let (left, cursor) = self.prefix(cursor, stops, mode)?;
        let (left, cursor) = if left.strength == ATOM {
            let (left, cursor) = self.postfix_application(left, cursor, mode)?;
            // With mixfix off, as in the Lisp surface, juxtaposition applies only to the
            // contents of a group, so an expression is one item
            if self.scope().mixfix && min != ATOM {
                self.application(left, cursor, stops, mode)?
            } else {
                (left, cursor)
            }
        } else {
            (left, cursor)
        };
        self.continuation(left, cursor, min, stops, cover, mode, None)
    }

    /// A term that starts an expression: an atom, a rule that starts with a literal, or a
    /// prefix operator.
    fn prefix(&self, cursor: Cursor, stops: &Stops, mode: Mode) -> Parsed<Term> {
        match cursor.peek() {
            None => self.fail(&cursor, "expected an expression, but the line ended"),
            Some(Item::Nested(_)) => self.prefix(self.continued(&cursor)?, stops, mode),
            Some(Item::Token(token)) if self.is_stop(token, stops) => self.fail(
                &cursor,
                format!("expected an expression before `{}`", token.text),
            ),
            Some(Item::Token(token)) if self.starts_rule(token, mode) => {
                self.rule_or_prefix_operator(token, cursor.clone(), stops, mode)
            }
            Some(Item::Token(token)) if self.continues_expression(token, mode) => self.fail(
                &cursor,
                format!("expected an expression, but `{}` continues one", token.text),
            ),
            Some(_) => self.atom(cursor, mode),
        }
    }

    fn rule_or_prefix_operator(
        &self,
        token: &Token,
        cursor: Cursor,
        stops: &Stops,
        mode: Mode,
    ) -> Parsed<Term> {
        let rules = self.literal_rules(mode, &token.text);
        let operators = self.prefix_fixities(&token.text);
        let from_rules = rules.iter().map(|rule| {
            self.rule(
                rule,
                cursor.clone(),
                Bindings::new(),
                stops,
                rule_level(rule),
            )
            .map(|(syntax, after)| {
                (
                    Term {
                        syntax,
                        strength: rule_strength(rule),
                        application: false,
                    },
                    after,
                )
            })
        });
        let from_operators = operators
            .iter()
            .map(|fixity| self.operator(fixity, None, cursor.advance(), token, stops, mode));
        first_success(from_rules.chain(from_operators)).unwrap_or_else(|| {
            self.fail(&cursor, format!("nothing in scope reads `{}`", token.text))
        })
    }

    fn atom(&self, cursor: Cursor, mode: Mode) -> Parsed<Term> {
        match cursor.peek() {
            Some(Item::Token(token)) => {
                let syntax = match &token.kind {
                    TokenKind::Integer(value) => Syntax::new(
                        SyntaxKind::Integer(value.clone()),
                        Some(token.span.clone()),
                        ScopeSet::empty(),
                    ),
                    TokenKind::Float(value) => Syntax::new(
                        SyntaxKind::Float(*value),
                        Some(token.span.clone()),
                        ScopeSet::empty(),
                    ),
                    TokenKind::Text(value) => Syntax::new(
                        SyntaxKind::Text(value.clone()),
                        Some(token.span.clone()),
                        ScopeSet::empty(),
                    ),
                    _ => self.name_syntax(token),
                };
                Ok((Term::atom(syntax), cursor.advance()))
            }
            Some(Item::Parenthesized { items, span }) => {
                self.read_nested_first(items, mode);
                self.remembered(span, mode, || self.parenthesized(items, span, mode))
                    .map(|term| (term, cursor.advance()))
            }
            Some(Item::Bracketed {
                open,
                items,
                close,
                span,
            }) => self
                .remembered(span, mode, || {
                    self.bracketed(open, items, close, span, mode)
                })
                .map(|term| (term, cursor.advance())),
            Some(Item::Nested(_)) | None => self.fail(&cursor, "expected an expression"),
        }
    }

    /// A parenthesized group: a rule that reads parentheses, such as an annotation, or a new
    /// expression with no stops from outside.
    fn parenthesized(&self, items: &Arc<[Item]>, span: &Span, mode: Mode) -> Result<Term, Failure> {
        let inner = Cursor::new(items.clone(), span.end().saturating_sub(1));
        let rules = self.ordered(self.lookup.starting_with("(").iter().filter(|rule| {
            mode.includes(&rule.category)
                && leading_literal(rule).is_some_and(|literal| &**literal == "(")
                && matches!(rule.pieces.last(), Some(Piece::Literal(literal)) if &**literal == ")")
        }));
        let from_rules = rules.iter().map(|rule| {
            let inner_pieces = &rule.pieces[1..rule.pieces.len() - 1];
            self.complete(self.pieces(
                inner_pieces,
                inner.clone(),
                Bindings::new(),
                &Stops::new(),
                0,
            ))
            .and_then(|(bindings, after)| self.instantiated(rule, &bindings, &inner, &after))
            .map(|syntax| (Term::atom(syntax), after_end(&inner)))
        });
        let plain = || -> Parsed<Term> {
            if inner.is_at_end() {
                return Ok((
                    Term::atom(Syntax::group([], Some(span.clone()))),
                    inner.clone(),
                ));
            }
            let (term, after) = if self.scope().mixfix {
                self.complete(self.expression(inner.clone(), 0, &Stops::new(), true, mode))?
            } else {
                self.complete(self.sequence(inner.clone(), mode))?
            };
            // A lone name or literal stays a group of one, which kernel forms such as
            // `(%clause (x) body)` rely on; the kernel reads a group of one expression as it
            let syntax = match term.syntax.kind {
                SyntaxKind::Group(_) => term.syntax,
                _ => Syntax::group([term.syntax], Some(span.clone())),
            };
            Ok((
                Term {
                    syntax,
                    strength: ATOM,
                    application: false,
                },
                after,
            ))
        };
        first_success(from_rules.chain(std::iter::once_with(plain)))
            .expect("the plain reading is always tried")
            .map(|(term, _)| term)
    }

    /// The items of a group read one expression each and applied, as the Lisp surface reads
    /// `(f x y)`.  A single item stays a group of one.
    fn sequence(&self, cursor: Cursor, mode: Mode) -> Parsed<Term> {
        let mut position = self.without_nested(cursor)?;
        let mut items: Vec<Syntax> = Vec::new();
        while !position.is_at_end() {
            let (term, after) = self.expression(position, 0, &Stops::new(), false, mode)?;
            items.push(term.syntax);
            position = self.without_nested_end(after)?;
        }
        let application = items.len() > 1;
        Ok((
            Term {
                syntax: Syntax::group(items, None),
                strength: ATOM,
                application,
            },
            position,
        ))
    }

    fn bracketed(
        &self,
        open: &Token,
        items: &Arc<[Item]>,
        close: &Token,
        span: &Span,
        mode: Mode,
    ) -> Result<Term, Failure> {
        let inner = Cursor::new(items.clone(), close.span.start());
        let rules = self.ordered(self.lookup.starting_with(&open.text).iter().filter(|rule| {
            mode.includes(&rule.category)
                && leading_literal(rule).is_some_and(|literal| *literal == open.text)
                && matches!(rule.pieces.last(), Some(Piece::Literal(literal)) if *literal == close.text)
        }));
        let attempts = rules.iter().map(|rule| {
            let inner_pieces = &rule.pieces[1..rule.pieces.len() - 1];
            self.complete(self.pieces(
                inner_pieces,
                inner.clone(),
                Bindings::new(),
                &Stops::new(),
                0,
            ))
            .and_then(|(bindings, after)| {
                let syntax = self.instantiated_at(rule, &bindings, span.clone())?;
                Ok((Term::atom(syntax), after))
            })
        });
        first_success(attempts)
            .unwrap_or_else(|| {
                self.fail(
                    &inner,
                    format!(
                        "no syntax rule in scope reads `{} ... {}`",
                        open.text, close.text
                    ),
                )
            })
            .map(|(term, _)| term)
    }

    /// Rules at `level application` after an atom, such as projection.
    fn postfix_application(&self, left: Term, cursor: Cursor, mode: Mode) -> Parsed<Term> {
        let candidates: Vec<Arc<SyntaxRule>> = match cursor.peek_token() {
            Some(token) => self
                .continuation_rules(mode, &token.text)
                .into_iter()
                .filter(|rule| rule.level == Level::Application)
                .collect(),
            None => Vec::new(),
        };
        let attempts = candidates
            .iter()
            .map(|rule| self.continue_rule(rule, &left, cursor.clone(), &Stops::new()));
        match first_success(attempts) {
            Some(Ok((term, after))) => {
                self.postfix_application(Term::atom(term.syntax), after, mode)
            }
            _ => Ok((left, cursor)),
        }
    }

    /// Arguments applied to a term by juxtaposition.  A rule that starts with a literal may be
    /// the last argument, since its last hole takes everything to its right, unless it binds
    /// as tightly as an atom, as a closed rule or a prefix rule at `level application` does.
    fn application(
        &self,
        function: Term,
        cursor: Cursor,
        stops: &Stops,
        mode: Mode,
    ) -> Parsed<Term> {
        let mut position = cursor;
        let mut arguments: Vec<Syntax> = Vec::new();
        let calls_macro = self
            .context
            .macros
            .as_ref()
            .is_some_and(|macros| macros.is_macro(&function.syntax));
        loop {
            match position.peek() {
                Some(Item::Nested(nested)) if calls_macro => {
                    arguments.push(self.block(nested, false));
                    position = position.advance();
                    break;
                }
                Some(Item::Nested(_)) => position = self.continued(&position)?,
                Some(item) if self.can_start_atom(item, stops, mode) => {
                    let (argument, after) = self.atom(position.clone(), mode)?;
                    let (argument, after) = self.postfix_application(argument, after, mode)?;
                    arguments.push(argument.syntax);
                    position = after;
                }
                Some(Item::Token(token))
                    if !self.is_stop(token, stops)
                        && self.starts_rule(token, mode)
                        && !self.continues_expression(token, mode) =>
                {
                    let (argument, after) = self.prefix(position.clone(), stops, mode)?;
                    let (argument, after) = if argument.strength == ATOM {
                        self.postfix_application(argument, after, mode)?
                    } else {
                        (argument, after)
                    };
                    let last = argument.strength != ATOM;
                    arguments.push(argument.syntax);
                    position = after;
                    if last {
                        break;
                    }
                }
                _ => break,
            }
        }
        if arguments.is_empty() {
            Ok((function, position))
        } else {
            let syntax = Syntax::group(std::iter::once(function.syntax).chain(arguments), None);
            Ok((
                Term {
                    syntax,
                    strength: ATOM,
                    application: true,
                },
                position,
            ))
        }
    }

    /// Operators and rules that continue an expression, while their level allows them.
    #[allow(clippy::too_many_arguments)]
    fn continuation(
        &self,
        left: Term,
        cursor: Cursor,
        min: Strength,
        stops: &Stops,
        cover: bool,
        mode: Mode,
        parent: Option<(Strength, Associativity)>,
    ) -> Parsed<Term> {
        let cursor = match cursor.peek() {
            Some(Item::Nested(_)) => self.continued(&cursor)?,
            _ => cursor,
        };
        let Some(token) = cursor.peek_token().cloned() else {
            return Ok((left, cursor));
        };
        if self.is_stop(&token, stops) {
            return Ok((left, cursor));
        }
        let fixities = self.continuation_fixities(&token.text);
        let rules: Vec<Arc<SyntaxRule>> = self
            .continuation_rules(mode, &token.text)
            .into_iter()
            .filter(|rule| rule.level != Level::Application && (cover || !is_cover_rule(rule)))
            .collect();
        if fixities.is_empty() && rules.is_empty() {
            return Ok((left, cursor));
        }
        let applicable_fixities: Vec<&Fixity> = fixities
            .iter()
            .filter(|fixity| fixity.level >= min)
            .collect();
        let applicable_rules: Vec<&Arc<SyntaxRule>> = rules
            .iter()
            .filter(|rule| is_cover_rule(rule) || rule_level(rule) >= min)
            .collect();
        if applicable_fixities.is_empty() && applicable_rules.is_empty() {
            return Ok((left, cursor));
        }
        // Same-level conflicts, which parentheses resolve
        if let Some(conflict) = applicable_fixities
            .iter()
            .find_map(|fixity| self.conflict(fixity, &left, parent))
        {
            return self.fail(&cursor, conflict);
        }
        let from_fixities = applicable_fixities.iter().map(|fixity| {
            self.operator(
                fixity,
                Some(left.clone()),
                cursor.advance(),
                &token,
                stops,
                mode,
            )
        });
        let from_rules = applicable_rules
            .iter()
            .filter(|rule| is_cover_rule(rule) || left.strength >= rule_level(rule))
            .map(|rule| self.continue_rule(rule, &left, cursor.clone(), stops));
        match first_success(from_fixities.chain(from_rules)) {
            Some(Ok((term, after))) => {
                self.continuation(term, after, min, stops, cover, mode, parent)
            }
            Some(Err(failure)) => Err(failure),
            None => Ok((left, cursor)),
        }
    }

    /// Why an operator cannot continue the expression to its left, if it cannot.
    fn conflict(
        &self,
        fixity: &Fixity,
        left: &Term,
        parent: Option<(Strength, Associativity)>,
    ) -> Option<String> {
        let level = fixity.level;
        let mixed_with_parent = parent.is_some_and(|(parent_level, parent_associativity)| {
            parent_level == level && parent_associativity != fixity.associativity
        });
        let blocked_by_left = left.strength == level
            && matches!(
                fixity.associativity,
                Associativity::Right | Associativity::None
            );
        let spelling = fixity.index();
        match (mixed_with_parent, blocked_by_left, fixity.associativity) {
            (_, true, Associativity::None) => Some(format!(
                "`{spelling}` cannot be chained, since `{}` is non-associative at level {level}; add parentheses",
                fixity.spelling
            )),
            (true, _, _) | (_, true, _) => Some(format!(
                "`{spelling}` cannot be mixed with another operator of level {level} without parentheses"
            )),
            _ => None,
        }
    }

    /// The rest of a mixfix operator.  `left` is the operand before an infix or postfix one.
    fn operator(
        &self,
        fixity: &Fixity,
        left: Option<Term>,
        cursor: Cursor,
        index: &Token,
        stops: &Stops,
        mode: Mode,
    ) -> Parsed<Term> {
        let level = fixity.level;
        let elements: Vec<&MixfixElement> = fixity
            .elements
            .iter()
            .skip(if left.is_some() { 2 } else { 1 })
            .collect();
        let last_minimum = match fixity.associativity {
            Associativity::Left | Associativity::None => level + 1,
            Associativity::Right | Associativity::Prefix | Associativity::Postfix => level,
        };
        let parts_after = |position: usize| -> Stops {
            elements[position + 1..]
                .iter()
                .find_map(|element| match element {
                    MixfixElement::Part(part) => Some(Stops::unit(part.clone())),
                    MixfixElement::Hole => None,
                })
                .unwrap_or_else(|| stops.clone())
        };
        let folded = elements.iter().enumerate().try_fold(
            (Vec::new(), cursor),
            |(operands, cursor), (position, element)| -> Result<(Vec<Syntax>, Cursor), Failure> {
                match element {
                    MixfixElement::Part(part) => {
                        let cursor = self.without_nested(cursor)?;
                        match cursor.peek_token() {
                            Some(token) if token_matches(token, part) => {
                                Ok((operands, cursor.advance()))
                            }
                            _ => self.fail(
                                &cursor,
                                format!(
                                    "the operator `{}` expected `{part}` here",
                                    fixity.spelling
                                ),
                            ),
                        }
                    }
                    MixfixElement::Hole => {
                        let is_last = position + 1 == elements.len();
                        let (minimum, hole_stops) = if is_last {
                            (last_minimum, stops.clone())
                        } else {
                            (0, parts_after(position))
                        };
                        let parent = is_last.then_some((level, fixity.associativity));
                        let (operand, after) =
                            self.operand(cursor, minimum, &hole_stops, mode, parent)?;
                        Ok((pushed(operands, operand.syntax), after))
                    }
                }
            },
        )?;
        let (operands, after) = folded;
        let operator_name = Syntax::name(
            fixity.spelling.clone(),
            Some(index.span.clone()),
            self.context.scopes.clone(),
        );
        let all_operands = left.map(|left| left.syntax).into_iter().chain(operands);
        Ok((
            Term {
                syntax: Syntax::group(std::iter::once(operator_name).chain(all_operands), None),
                strength: level,
                application: true,
            },
            after,
        ))
    }

    /// An operand of an operator, which may itself continue with operators of a level the
    /// parent allows.
    fn operand(
        &self,
        cursor: Cursor,
        min: Strength,
        stops: &Stops,
        mode: Mode,
        parent: Option<(Strength, Associativity)>,
    ) -> Parsed<Term> {
        let cursor = self.without_nested(cursor)?;
        let (left, cursor) = self.prefix(cursor, stops, mode)?;
        let (left, cursor) = if left.strength == ATOM {
            let (left, cursor) = self.postfix_application(left, cursor, mode)?;
            self.application(left, cursor, stops, mode)?
        } else {
            (left, cursor)
        };
        self.continuation(left, cursor, min, stops, false, mode, parent)
    }

    /// The rest of a rule that starts with a hole, with `left` as what that hole matched.
    fn continue_rule(
        &self,
        rule: &Arc<SyntaxRule>,
        left: &Term,
        cursor: Cursor,
        stops: &Stops,
    ) -> Parsed<Term> {
        let first = rule
            .pieces
            .first()
            .expect("a rule that starts with a hole has pieces");
        let bindings = match first {
            Piece::Hole {
                name,
                category,
                repeat,
            } => {
                let matched = if &**category == "pattern"
                    && matches!(repeat, Repeat::OneOrMore | Repeat::ZeroOrMore)
                {
                    Matched::Sequence(pattern_list(left))
                } else {
                    Matched::Single(left.syntax.clone())
                };
                Bindings::unit(name.clone(), matched)
            }
            _ => Bindings::new(),
        };
        let start_offset = left
            .syntax
            .span
            .as_ref()
            .map_or(cursor.offset(), Span::start);
        let (bindings, after) =
            self.pieces(&rule.pieces[1..], cursor, bindings, stops, rule_level(rule))?;
        let use_span = Span::new(
            self.context.source.clone(),
            start_offset,
            after.previous_end().max(start_offset),
        );
        let syntax = self.instantiated_at(rule, &bindings, use_span)?;
        Ok((
            Term {
                syntax,
                strength: rule_strength(rule),
                application: false,
            },
            after,
        ))
    }

    /// A rule that starts with a literal, read from the cursor at that literal.
    fn rule(
        &self,
        rule: &Arc<SyntaxRule>,
        cursor: Cursor,
        bindings: Bindings,
        stops: &Stops,
        last_min: Strength,
    ) -> Parsed<Syntax> {
        let start = cursor.clone();
        let (bindings, after) = self.pieces(&rule.pieces, cursor, bindings, stops, last_min)?;
        let syntax = self.instantiated(rule, &bindings, &start, &after)?;
        Ok((syntax, after))
    }

    fn instantiated(
        &self,
        rule: &SyntaxRule,
        bindings: &Bindings,
        start: &Cursor,
        end: &Cursor,
    ) -> Result<Syntax, Failure> {
        self.instantiated_at(rule, bindings, self.span_between(start, end))
    }

    fn instantiated_at(
        &self,
        rule: &SyntaxRule,
        bindings: &Bindings,
        use_span: Span,
    ) -> Result<Syntax, Failure> {
        let introduction = rule.introduction(&use_span);
        let offset = use_span.start();
        instantiate(rule, bindings, introduction, Some(use_span))
            .map_err(|diagnostic| Failure { diagnostic, offset })
    }

    /// A parse that must consume the whole sequence.
    fn complete<T>(&self, parsed: Parsed<T>) -> Parsed<T> {
        let (value, after) = parsed?;
        let after = self.without_nested_end(after)?;
        if after.is_at_end() {
            Ok((value, after))
        } else {
            let message = match after.peek() {
                Some(Item::Token(token)) => format!("unexpected `{}`", token.text),
                _ => "unexpected text after a complete expression".to_owned(),
            };
            self.fail(&after, message)
        }
    }

    /// A trailing indented group that holds nothing left to read counts as the end.
    fn without_nested_end(&self, cursor: Cursor) -> Result<Cursor, Failure> {
        match cursor.peek() {
            Some(Item::Nested(_)) => {
                let continued = self.continued(&cursor)?;
                self.without_nested_end(continued)
            }
            _ => Ok(cursor),
        }
    }

    // Pieces

    /// Matches a sequence of pieces.  `after` holds the literals that may follow the sequence,
    /// and `last_min` the strength the last hole of the rule needs.
    fn pieces(
        &self,
        pieces: &[Piece],
        cursor: Cursor,
        bindings: Bindings,
        after: &Stops,
        last_min: Strength,
    ) -> Parsed<Bindings> {
        let Some((first, rest)) = pieces.split_first() else {
            return Ok((bindings, cursor));
        };
        let minimum = if rest.is_empty() { last_min } else { 0 };
        match self.nested_group(pieces) {
            // A literal "(" or an opening bracket with its closing literal further on matches
            // one parenthesized or bracketed group, whose contents the pieces between them read
            Some((opening, close)) => {
                let cursor = self.without_nested(cursor)?;
                let inner = &pieces[1..close];
                let contents = match (cursor.peek(), &*opening) {
                    (Some(Item::Parenthesized { items, span }), "(") => {
                        Some(Cursor::new(items.clone(), span.end().saturating_sub(1)))
                    }
                    (
                        Some(Item::Bracketed {
                            open, items, close, ..
                        }),
                        _,
                    ) if open.text == opening => {
                        Some(Cursor::new(items.clone(), close.span.start()))
                    }
                    _ => None,
                };
                match contents {
                    Some(contents) => {
                        let (bindings, _) = self.complete(self.pieces(
                            inner,
                            contents,
                            bindings,
                            &Stops::new(),
                            0,
                        ))?;
                        self.pieces(
                            &pieces[close + 1..],
                            cursor.advance(),
                            bindings,
                            after,
                            last_min,
                        )
                    }
                    None => self.fail(
                        &cursor,
                        format!("expected a group that starts with `{opening}`"),
                    ),
                }
            }
            None => {
                let following = follow(pieces, 0, after);
                let (bindings, cursor) =
                    self.piece(first, cursor, bindings, &following, minimum)?;
                self.pieces(rest, cursor, bindings, after, last_min)
            }
        }
    }

    /// When pieces start with "(" or an opening bracket that a matching closing literal
    /// follows, the opening spelling and the index of its closing literal.
    fn nested_group(&self, pieces: &[Piece]) -> Option<(Symbol, usize)> {
        let opening = match pieces.first() {
            Some(Piece::Literal(literal)) => literal.clone(),
            _ => return None,
        };
        let closing: Symbol = match &*opening {
            "(" => Symbol::from(")"),
            other => self.scope().tokens.closing_bracket(other)?.clone(),
        };
        pieces
            .iter()
            .enumerate()
            .skip(1)
            .try_fold(1_usize, |depth, (index, piece)| match piece {
                Piece::Literal(literal) if *literal == opening => Ok(depth + 1),
                Piece::Literal(literal) if *literal == closing && depth == 1 => Err(index),
                Piece::Literal(literal) if *literal == closing => Ok(depth - 1),
                _ => Ok(depth),
            })
            .err()
            .map(|close| (opening, close))
    }

    fn piece(
        &self,
        piece: &Piece,
        cursor: Cursor,
        bindings: Bindings,
        following: &Stops,
        min: Strength,
    ) -> Parsed<Bindings> {
        match piece {
            Piece::Literal(literal) => {
                let cursor = self.without_nested(cursor)?;
                match cursor.peek_token() {
                    Some(token) if token_matches(token, literal) => {
                        Ok((bindings, cursor.advance()))
                    }
                    Some(token) => self.fail(
                        &cursor,
                        format!("expected `{literal}`, but found `{}`", token.text),
                    ),
                    None => self.fail(&cursor, format!("expected `{literal}`, but the line ended")),
                }
            }
            Piece::Hole {
                name,
                category,
                repeat,
            } => {
                let (matched, after) = self.hole(category, *repeat, cursor, following, min)?;
                Ok((bindings.update(name.clone(), matched), after))
            }
            Piece::Separated {
                name,
                category,
                separator,
            } => {
                let (items, after) = self.separated(category, separator, cursor, following)?;
                Ok((
                    bindings.update(name.clone(), Matched::Sequence(items)),
                    after,
                ))
            }
            Piece::Group {
                name,
                alternatives,
                repeat,
            } => self.group(
                name.as_ref(),
                alternatives,
                *repeat,
                cursor,
                bindings,
                following,
            ),
        }
    }

    fn group(
        &self,
        name: Option<&Symbol>,
        alternatives: &[Arc<[Piece]>],
        repeat: Repeat,
        cursor: Cursor,
        bindings: Bindings,
        following: &Stops,
    ) -> Parsed<Bindings> {
        let (group_first, _) = alternatives.iter().fold(
            (Stops::new(), false),
            |(literals, nullable), alternative| {
                let (first, alternative_nullable) = first_literals(alternative);
                (literals.union(first), nullable || alternative_nullable)
            },
        );
        // Inside a repetition, another repetition may follow each match
        let inner_after = match repeat {
            Repeat::OneOrMore | Repeat::ZeroOrMore => group_first.clone().union(following.clone()),
            Repeat::One | Repeat::Optional => following.clone(),
        };
        let one = |cursor: Cursor| -> Parsed<Bindings> {
            first_success(alternatives.iter().map(|alternative| {
                self.pieces(
                    alternative,
                    cursor.clone(),
                    Bindings::new(),
                    &inner_after,
                    0,
                )
            }))
            .unwrap_or_else(|| self.fail(&cursor, "expected one of a rule's alternatives"))
        };
        let (matches, after) = self.repeated(repeat, cursor, &one)?;
        let names: Vec<Symbol> = alternatives
            .iter()
            .flat_map(|alternative| hole_names(alternative))
            .collect();
        let bindings = match name {
            Some(name) => bindings.update(name.clone(), Matched::Groups(matches)),
            None => merge_unnamed(bindings, &names, matches, repeat),
        };
        Ok((bindings, after))
    }

    /// Matches `one` as often as `repeat` allows.  Repetition is greedy and stops at the first
    /// position where `one` fails without consuming anything.
    fn repeated<T>(
        &self,
        repeat: Repeat,
        cursor: Cursor,
        one: &dyn Fn(Cursor) -> Parsed<T>,
    ) -> Parsed<Vec<T>> {
        let first = one(cursor.clone());
        match (repeat, first) {
            (Repeat::One, Ok((value, after))) => Ok((vec![value], after)),
            (Repeat::One | Repeat::OneOrMore, Err(failure)) => Err(failure),
            (Repeat::Optional | Repeat::ZeroOrMore, Err(_)) => Ok((Vec::new(), cursor)),
            (Repeat::Optional, Ok((value, after))) => Ok((vec![value], after)),
            (Repeat::OneOrMore | Repeat::ZeroOrMore, Ok((value, after))) => {
                let mut values = vec![value];
                let mut position = after;
                loop {
                    let before = position.offset();
                    match one(position.clone()) {
                        Ok((value, next))
                            if next.offset() > before
                                || next.is_at_end() && !position.is_at_end() =>
                        {
                            values.push(value);
                            position = next;
                        }
                        _ => break,
                    }
                }
                Ok((values, position))
            }
        }
    }

    fn separated(
        &self,
        category: &Symbol,
        separator: &Symbol,
        cursor: Cursor,
        following: &Stops,
    ) -> Parsed<Vec<Syntax>> {
        let item_stops = following.update(separator.clone());
        let cursor = self.without_nested(cursor)?;
        let at_stop = |cursor: &Cursor| match cursor.peek() {
            None => true,
            Some(Item::Token(token)) => self.is_stop(token, following),
            _ => false,
        };
        if at_stop(&cursor) {
            return Ok((Vec::new(), cursor));
        }
        let mut items = Vec::new();
        let mut position = cursor;
        loop {
            let (item, after) = self.hole_one(category, position, &item_stops, 0)?;
            items.push(item);
            let after = self.without_nested(after)?;
            match after.peek_token() {
                Some(token) if token_matches(token, separator) => {
                    let next = self.without_nested(after.advance())?;
                    if at_stop(&next) {
                        return Ok((items, next));
                    }
                    position = next;
                }
                _ => return Ok((items, after)),
            }
        }
    }

    // Holes

    fn hole(
        &self,
        category: &Symbol,
        repeat: Repeat,
        cursor: Cursor,
        stops: &Stops,
        min: Strength,
    ) -> Parsed<Matched> {
        match (&**category, repeat) {
            ("pattern", Repeat::OneOrMore | Repeat::ZeroOrMore) if self.scope().mixfix => {
                let can_start = self
                    .without_nested(cursor.clone())
                    .ok()
                    .and_then(|cursor| cursor.peek().map(|item| self.can_start_atom(item, stops, Mode::Pattern) || matches!(item, Item::Token(token) if self.starts_rule(token, Mode::Pattern))))
                    .unwrap_or(false);
                if !can_start && repeat == Repeat::ZeroOrMore {
                    return Ok((Matched::Sequence(Vec::new()), cursor));
                }
                let (term, after) = self.expression(cursor, min, stops, true, Mode::Pattern)?;
                Ok((Matched::Sequence(pattern_list(&term)), after))
            }
            (_, Repeat::One) => self
                .hole_one(category, cursor, stops, min)
                .map(|(syntax, after)| (Matched::Single(syntax), after)),
            (_, Repeat::Optional) => match self.hole_one(category, cursor.clone(), stops, min) {
                Ok((syntax, after)) => Ok((Matched::Single(syntax), after)),
                Err(_) => Ok((Matched::Absent, cursor)),
            },
            (_, Repeat::OneOrMore | Repeat::ZeroOrMore) => {
                let one = |cursor: Cursor| -> Parsed<Syntax> {
                    let cursor = self.without_nested(cursor)?;
                    match cursor.peek() {
                        Some(Item::Token(token)) if self.is_stop(token, stops) => {
                            self.fail(&cursor, "stop")
                        }
                        None => self.fail(&cursor, "end"),
                        _ => self.hole_one(category, cursor, stops, 0),
                    }
                };
                self.repeated(repeat, cursor, &one)
                    .map(|(items, after)| (Matched::Sequence(items), after))
            }
        }
    }

    /// An indented group as a block that the expander reads when it reaches it, with the
    /// notation in scope here.
    fn block(&self, nested: &NestedGroup, bindings_only: bool) -> Syntax {
        let block = BlockReference {
            source: nested.source.clone(),
            start: nested.start,
            end: nested.end,
            column: nested.column,
            notation: self.context.scope.clone(),
            bindings_only,
            group: false,
        };
        let span = Span::new(nested.source.clone(), nested.start, nested.end);
        Syntax::new(
            SyntaxKind::Block(Arc::new(block)),
            Some(span),
            self.context.scopes.clone(),
        )
    }

    /// One match of a hole of a category.
    fn hole_one(
        &self,
        category: &Symbol,
        cursor: Cursor,
        stops: &Stops,
        min: Strength,
    ) -> Parsed<Syntax> {
        match &**category {
            "block" | "bindings" if cursor.peek_nested().is_some() => {
                let nested = cursor.peek_nested().expect("checked above");
                let block = self.block(nested, &**category == "bindings");
                Ok((block, cursor.advance()))
            }
            "bindings" | "binding" => self.binding(cursor, stops),
            "name" => {
                let cursor = self.without_nested(cursor)?;
                match cursor.peek_token() {
                    Some(token) if token.kind == TokenKind::Name && !self.is_stop(token, stops) => {
                        Ok((self.name_syntax(token), cursor.advance()))
                    }
                    _ => self.fail(&cursor, "expected a name"),
                }
            }
            "integer" => {
                let cursor = self.without_nested(cursor)?;
                match cursor.peek_token() {
                    Some(Token {
                        kind: TokenKind::Integer(value),
                        span,
                        ..
                    }) => Ok((
                        Syntax::new(
                            SyntaxKind::Integer(value.clone()),
                            Some(span.clone()),
                            ScopeSet::empty(),
                        ),
                        cursor.advance(),
                    )),
                    _ => self.fail(&cursor, "expected an integer literal"),
                }
            }
            "group" => {
                let cursor = self.without_nested(cursor)?;
                match cursor.peek() {
                    Some(item) => Ok((self.raw(item)?, cursor.advance())),
                    None => self.fail(&cursor, "expected an item"),
                }
            }
            "deferred" => {
                let cursor = self.without_nested(cursor)?;
                match cursor.peek() {
                    Some(Item::Parenthesized { span, .. }) => {
                        let text = span.source().text();
                        let line_start = text[..span.start()].rfind('\n').map_or(0, |at| at + 1);
                        let group = BlockReference {
                            source: span.source().clone(),
                            start: span.start(),
                            end: span.end(),
                            column: text[line_start..span.start()].chars().count(),
                            notation: self.context.scope.clone(),
                            bindings_only: false,
                            group: true,
                        };
                        Ok((
                            Syntax::new(
                                SyntaxKind::Block(Arc::new(group)),
                                Some(span.clone()),
                                self.context.scopes.clone(),
                            ),
                            cursor.advance(),
                        ))
                    }
                    _ => self.fail(&cursor, "expected a parenthesized group"),
                }
            }
            // One argument, which no rule such as `=>` reinterprets
            other => match Mode::of(other) {
                Some(mode) => self
                    .expression(cursor, min, stops, min != ATOM, mode)
                    .map(|(term, after)| (term.syntax, after)),
                None => self.created(category, cursor, stops),
            },
        }
    }

    /// A hole of a category that rules create, such as `field`.
    fn created(&self, category: &Symbol, cursor: Cursor, stops: &Stops) -> Parsed<Syntax> {
        let cursor = self.without_nested(cursor)?;
        let rules = self.ordered(
            self.scope()
                .rules
                .iter()
                .filter(|rule| rule.category == *category),
        );
        // The alternative that reads the most wins, so `name = value` beats a punned `name`
        let (successes, failures): (Vec<_>, Vec<_>) = rules
            .iter()
            .map(|rule| {
                self.rule(
                    rule,
                    cursor.clone(),
                    Bindings::new(),
                    stops,
                    rule_level(rule),
                )
            })
            .partition(Result::is_ok);
        let longest = successes.into_iter().flatten().reduce(|best, next| {
            if next.1.offset() > best.1.offset() {
                next
            } else {
                best
            }
        });
        match longest {
            Some(found) => Ok(found),
            None => first_success(failures.into_iter()).unwrap_or_else(|| {
                self.fail(
                    &cursor,
                    format!("no rule of category `{category}` matches here"),
                )
            }),
        }
    }

    /// One binding: a rule of category `binding`, read to the end of the sequence.
    fn binding(&self, cursor: Cursor, stops: &Stops) -> Parsed<Syntax> {
        let rules = self.binding_rules(&cursor);
        first_success(rules.iter().map(|rule| {
            self.complete(self.rule(
                rule,
                cursor.clone(),
                Bindings::new(),
                stops,
                rule_level(rule),
            ))
        }))
        .unwrap_or_else(|| self.fail(&cursor, "expected a binding"))
    }

    /// Binding rules that could read a line: those indexed by its first token, then those that
    /// start with a hole.
    fn binding_rules(&self, cursor: &Cursor) -> Vec<Arc<SyntaxRule>> {
        let is_binding = |rule: &&Arc<SyntaxRule>| &*rule.category == "binding";
        let first_literal = cursor
            .peek_token()
            .filter(|token| matches!(token.kind, TokenKind::Name | TokenKind::Delimiter))
            .map(|token| &token.text);
        let literal_led = self.ordered(
            first_literal
                .map_or(&[][..], |spelling| self.lookup.starting_with(spelling))
                .iter()
                .filter(is_binding),
        );
        let opening = match cursor.peek() {
            Some(Item::Parenthesized { .. }) => Some("("),
            Some(Item::Bracketed { open, .. }) => Some(&*open.text),
            _ => None,
        };
        let group_led = self.ordered(
            opening
                .map_or(&[][..], |spelling| self.lookup.starting_with(spelling))
                .iter()
                .filter(is_binding)
                .filter(|rule| {
                    leading_literal(rule).is_some_and(|literal| Some(&**literal) == opening)
                }),
        );
        let hole_led = self.ordered(self.lookup.hole_led().iter().filter(is_binding));
        literal_led
            .into_iter()
            .chain(group_led)
            .chain(hole_led)
            .collect()
    }

    /// The tree of an item as written, without reading it with any rule.
    fn raw(&self, item: &Item) -> Result<Syntax, Failure> {
        match item {
            Item::Token(token) => {
                let (syntax, _) = self.atom(
                    Cursor::new(Arc::from([item.clone()]), token.span.end()),
                    Mode::Expression,
                )?;
                Ok(syntax.syntax)
            }
            Item::Parenthesized { items, span } => Ok(Syntax::group(
                items
                    .iter()
                    .map(|item| self.raw(item))
                    .collect::<Result<Vec<_>, _>>()?,
                Some(span.clone()),
            )),
            Item::Bracketed {
                open,
                items,
                close,
                span,
            } => {
                let inner = items
                    .iter()
                    .map(|item| self.raw(item))
                    .collect::<Result<Vec<_>, _>>()?;
                Ok(Syntax::group(
                    std::iter::once(self.name_syntax(open))
                        .chain(inner)
                        .chain([self.name_syntax(close)]),
                    Some(span.clone()),
                ))
            }
            Item::Nested(nested) => {
                let items = meta_lisp_reader::read_continuation(nested, &self.scope().tokens)
                    .map_err(|diagnostic| Failure {
                        diagnostic,
                        offset: nested.start,
                    })?;
                Ok(Syntax::group(
                    items
                        .iter()
                        .map(|item| self.raw(item))
                        .collect::<Result<Vec<_>, _>>()?,
                    Some(Span::new(nested.source.clone(), nested.start, nested.end)),
                ))
            }
        }
    }

    // Lines

    /// A line of a block: a binding when a binding rule reads all of it, otherwise an
    /// expression.
    pub(crate) fn line(&self, items: Arc<[Item]>, end: usize) -> Result<Syntax, Failure> {
        let cursor = Cursor::new(items, end);
        let rules = self.binding_rules(&cursor);
        let bindings = rules.iter().map(|rule| {
            self.complete(self.rule(
                rule,
                cursor.clone(),
                Bindings::new(),
                &Stops::new(),
                rule_level(rule),
            ))
        });
        let expression = std::iter::once_with(|| {
            let read = if self.scope().mixfix {
                self.expression(cursor.clone(), 0, &Stops::new(), true, Mode::Expression)
            } else {
                self.sequence(cursor.clone(), Mode::Expression)
                    .map(|(term, after)| match term.syntax.as_group() {
                        // A line of one item is that item, not a group of one
                        Some([single]) => (Term::atom(single.clone()), after),
                        _ => (term, after),
                    })
            };
            self.complete(read)
                .map(|(term, after)| (term.syntax, after))
        });
        first_success(bindings.chain(expression))
            .expect("the expression reading is always tried")
            .map(|(syntax, _)| syntax)
    }

    /// Items read as one expression, which must use all of them.
    pub(crate) fn whole_expression(
        &self,
        items: Arc<[Item]>,
        end: usize,
    ) -> Result<Syntax, Failure> {
        let cursor = Cursor::new(items, end);
        self.complete(self.expression(cursor, 0, &Stops::new(), true, Mode::Expression))
            .map(|(term, _)| term.syntax)
    }
}

/// The first attempt that succeeds, or the failure that got furthest, or `None` when there were
/// no attempts.  The attempts after one that succeeds are not made, since nothing they find
/// could change the result.
fn first_success<T>(
    mut attempts: impl Iterator<Item = Result<T, Failure>>,
) -> Option<Result<T, Failure>> {
    let outcome = attempts.try_fold(None, |best: Option<Failure>, attempt| match attempt {
        Ok(found) => ControlFlow::Break(found),
        Err(failure) => ControlFlow::Continue(Some(match best {
            Some(best) => furthest(best, failure),
            None => failure,
        })),
    });
    match outcome {
        ControlFlow::Break(found) => Some(Ok(found)),
        ControlFlow::Continue(best) => best.map(Err),
    }
}

fn pushed<T>(items: Vec<T>, item: T) -> Vec<T> {
    let mut items = items;
    items.push(item);
    items
}

/// The cursor at the end of a sequence.
fn after_end(cursor: &Cursor) -> Cursor {
    if cursor.is_at_end() {
        cursor.clone()
    } else {
        after_end(&cursor.advance())
    }
}

/// A term read as a list of patterns: an application splits into its items, which the resolver
/// then groups by constructor arity.
fn pattern_list(term: &Term) -> Vec<Syntax> {
    match (&term.syntax.kind, term.application) {
        (SyntaxKind::Group(items), true) => items.to_vec(),
        _ => vec![term.syntax.clone()],
    }
}

/// Binds the holes of an unnamed group in the enclosing bindings.  An unmatched optional group
/// binds its holes to nothing, and a repeated one binds each hole to the sequence of its matches.
fn merge_unnamed(
    bindings: Bindings,
    names: &[Symbol],
    matches: Vec<Bindings>,
    repeat: Repeat,
) -> Bindings {
    match repeat {
        Repeat::One | Repeat::Optional => match matches.into_iter().next() {
            Some(matched) => matched.union(bindings),
            None => names.iter().fold(bindings, |bindings, name| {
                bindings.update(name.clone(), Matched::Absent)
            }),
        },
        Repeat::OneOrMore | Repeat::ZeroOrMore => names.iter().fold(bindings, |bindings, name| {
            let items: Vec<Syntax> = matches
                .iter()
                .flat_map(|matched| match matched.get(name) {
                    Some(Matched::Single(syntax)) => vec![syntax.clone()],
                    Some(Matched::Sequence(items)) => items.clone(),
                    _ => Vec::new(),
                })
                .collect();
            bindings.update(name.clone(), Matched::Sequence(items))
        }),
    }
}
