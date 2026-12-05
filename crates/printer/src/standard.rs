// SPDX-FileCopyrightText: 2026 Yiyu Zhou <yiyu@yiyuzhou.io>
//
// SPDX-License-Identifier: GPL-3.0-or-later

//! The standard surface printer.  Definitions are written clause by clause, operators in their
//! mixfix form, and blocks as indented lines.
//!
//! Operators are parenthesized as the parser needs: the printer knows the fixities in effect
//! at each point, from the notation the module starts in and the notation after each of its
//! steps, and leaves out parentheses only where the parser would read the same tree without
//! them.  An operator without a fixity is written as a function, as in `_<=>_ a b`.

use std::{
    collections::{HashMap, HashSet},
    sync::Arc,
};

use meta_lisp_diagnostics::{Diagnostic, Outcome, SourceFile, Span};
use meta_lisp_expander::{ExpandedModule, Expansion};
use meta_lisp_kernel::{
    BindingTable, Clause, ConstructorId, DataDeclaration, Expression, Fragment, Guard, Identifier,
    KernelConstructor, ModuleId, Pattern, Resolution, Target, TypeSyntax,
};
use meta_lisp_tree::{
    Associativity, Fixity, MixfixElement, NotationScope, ScopeSet, Symbol, Syntax, SyntaxKind,
    text_literal,
};

use crate::{
    LISP_LAYER_ALIASES, MacroParameter, Mode, Surface, Unit, WIDTH, binds_own_boolean,
    comments::{
        Comment, Origin, after_leading, blank_line_before, leading_lines, place, rendered,
        start_in, with_unplaced,
    },
    cond, defined_rule, grouped, guard_condition, hole_count, is_arrow, is_bindings_record,
    is_comment_rule, local_open, macro_clause, macro_functions, macro_parameter,
    opaque::{
        Opaque, UsePiece, Written, fallback_text, notation_module, opaque_nodes, placeholder,
        replaced, use_pieces, within_rule_use,
    },
    operator, print_module, spelling, splice_index, starting_target, surface_step, target,
    type_spelling, unconvertible, unquoted, without_empty_blocks, written_as_local_open,
    written_as_value, written_as_where,
};

/// Marker of the standard surface's line comments
const MARKER: &str = "--";

/// The prelude's conditional, whose last hole an `else if` chain continues
const IF: &str = "if_then_else_";

/// How strongly an operator holds its operands, as the parser compares operators.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
struct Strength {
    level: u32,
    associativity: Associativity,
}

impl Strength {
    fn of(fixity: &Fixity) -> Self {
        Self {
            level: fixity.level,
            associativity: fixity.associativity,
        }
    }

    /// The weakest level that the operator's last hole reads: an operator of at least this
    /// level after the hole continues inside it.
    fn minimum(self) -> u32 {
        match self.associativity {
            Associativity::Left | Associativity::None => self.level + 1,
            Associativity::Right | Associativity::Prefix | Associativity::Postfix => self.level,
        }
    }
}

/// What `where` is to the expression before it: a rule of level 0 that continues any
/// expression, and so the last hole of an operator whose minimum is 0 reads it.
const WHERE: Strength = Strength {
    level: 0,
    associativity: Associativity::Left,
};

/// The operators next to an operand that could read part of it as their own.
#[derive(Clone, Copy, Debug, Default, PartialEq, Eq)]
struct Neighbors {
    /// Operator whose last hole the operand starts in
    before: Option<Strength>,
    /// Operator or rule that follows the operand
    after: Option<Strength>,
    /// Whether the operand is the last hole of `_,_`, where a pair continues a tuple
    in_tuple: bool,
}

/// Where a printed term stands, which decides whether it needs parentheses.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
enum Position {
    /// On a line of its own: a right side or the last line of a block
    Line,
    /// Delimited on both sides, as inside brackets or between two parts of an operator
    Delimited,
    /// Body of a clause of a multi-clause lambda, which ends at the next `|`
    Clause,
    /// Operand of an operator, next to the operators that could read part of it
    Operand(Neighbors),
    /// Argument of an application, or the function applied
    Argument,
}

/// Whether an operator application can stand without parentheses between its neighbors.
fn fits(elements: &[MixfixElement], strength: Strength, neighbors: Neighbors) -> bool {
    let hole_led = matches!(elements.first(), Some(MixfixElement::Hole));
    let hole_ended = matches!(elements.last(), Some(MixfixElement::Hole));
    // An operator that starts with a hole continues the operator before it only when that
    // operator's last hole reads it, and same-level operators must agree on associativity
    let before = !hole_led
        || neighbors.before.is_none_or(|before| {
            strength.level >= before.minimum()
                && !(strength.level == before.level
                    && strength.associativity != before.associativity)
        });
    // The operator after the application must not be read by its last hole, and must be able
    // to take the application as its left operand
    let after = neighbors.after.is_none_or(|after| {
        if hole_ended {
            after.level < strength.minimum()
                && !(after.level == strength.level && after.associativity != Associativity::Left)
        } else {
            !(after.level == strength.level
                && matches!(
                    after.associativity,
                    Associativity::Right | Associativity::None
                ))
        }
    });
    before && after
}

/// The position of each hole of an operator application printed between `neighbors`.
fn hole_positions(
    elements: &[MixfixElement],
    strength: Strength,
    spelling: &str,
    neighbors: Neighbors,
) -> Vec<Position> {
    let last = elements.len().saturating_sub(1);
    elements
        .iter()
        .enumerate()
        .filter(|(_, element)| matches!(element, MixfixElement::Hole))
        .map(|(index, _)| match index {
            0 => Position::Operand(Neighbors {
                before: neighbors.before,
                after: Some(strength),
                in_tuple: false,
            }),
            index if index == last => Position::Operand(Neighbors {
                before: Some(strength),
                after: neighbors.after,
                in_tuple: spelling == "_,_",
            }),
            _ => Position::Delimited,
        })
        .collect()
}

/// An operator applied in its mixfix form, such as `a + b` or `if c then a else b`, from
/// operands already printed for their holes.  A comma follows its operand directly.
fn mixfix(elements: &[MixfixElement], operands: Vec<String>) -> String {
    elements
        .iter()
        .scan(operands.into_iter(), |operands, element| {
            Some(match element {
                MixfixElement::Hole => (false, operands.next().unwrap_or_default()),
                MixfixElement::Part(part) => (&**part == ",", part.to_string()),
            })
        })
        .enumerate()
        .fold(String::new(), |text, (index, (attached, word))| {
            match (index, attached) {
                (0, _) | (_, true) => text + &word,
                _ => text + " " + &word,
            }
        })
}

fn wrapped(text: String, needs: bool) -> String {
    if needs { format!("({text})") } else { text }
}

fn spaced(words: impl IntoIterator<Item = String>) -> String {
    words.into_iter().collect::<Vec<_>>().join(" ")
}

fn indentation(indent: usize) -> String {
    " ".repeat(indent)
}

/// Whether an expression can refer to a name, judged by spelling alone and so erring towards
/// yes.  A quotation refers to names only through the expressions it unquotes, since the
/// names of its tree are data.
fn mentions(expression: &Expression, name: &Symbol) -> bool {
    match expression {
        Expression::Name(identifier) => &identifier.name == name,
        Expression::Literal(..) | Expression::Import { .. } | Expression::Constructor(..) => false,
        Expression::Apply {
            function,
            arguments,
            ..
        } => mentions(function, name) || arguments.iter().any(|argument| mentions(argument, name)),
        Expression::Lambda { clauses, .. } => clauses.iter().any(|clause| {
            mentions(&clause.body, name)
                || clause
                    .guard
                    .as_ref()
                    .is_some_and(|guard| mentions(&guard.expression, name))
        }),
        Expression::Let {
            fragments, body, ..
        } => {
            mentions(body, name)
                || fragments.iter().any(|fragment| match fragment {
                    Fragment::Define { value, .. } => mentions(value, name),
                    _ => false,
                })
        }
        Expression::Record { fields, .. } => fields.iter().any(|(_, value)| mentions(value, name)),
        Expression::Field { record, .. } => mentions(record, name),
        Expression::Update { record, fields, .. } => {
            mentions(record, name) || fields.iter().any(|(_, value)| mentions(value, name))
        }
        Expression::Annotate { expression, .. } => mentions(expression, name),
        Expression::Quote { splices, .. } => splices.iter().any(|splice| mentions(splice, name)),
    }
}

/// The elements of a list that a chain of `%cons` ending in `%nil` builds.
fn list_elements(expression: &Expression) -> Option<Vec<&Expression>> {
    match without_empty_blocks(expression) {
        Expression::Constructor(info, _)
            if info.id == ConstructorId::Kernel(KernelConstructor::Nil) =>
        {
            Some(Vec::new())
        }
        Expression::Apply {
            function,
            arguments,
            ..
        } => match (&**function, &arguments[..]) {
            (Expression::Constructor(info, _), [head, tail])
                if info.id == ConstructorId::Kernel(KernelConstructor::Cons) =>
            {
                list_elements(tail).map(|rest| std::iter::once(head).chain(rest).collect())
            }
            _ => None,
        },
        _ => None,
    }
}

/// The elements of a list pattern that a chain of `%cons` ending in `%nil` matches.
fn list_patterns(pattern: &Pattern) -> Option<Vec<&Pattern>> {
    match pattern {
        Pattern::Constructor(info, _, _)
            if info.id == ConstructorId::Kernel(KernelConstructor::Nil) =>
        {
            Some(Vec::new())
        }
        Pattern::Constructor(info, arguments, _)
            if info.id == ConstructorId::Kernel(KernelConstructor::Cons) =>
        {
            match &arguments[..] {
                [head, tail] => {
                    list_patterns(tail).map(|rest| std::iter::once(head).chain(rest).collect())
                }
                _ => None,
            }
        }
        _ => None,
    }
}

/// The patterns that a pattern stands for once each or-pattern inside it is replaced by one of
/// its alternatives, in the order that matching tries them.
fn alternatives(pattern: &Pattern) -> Vec<Pattern> {
    match pattern {
        Pattern::Or(choices, _) => choices.iter().flat_map(alternatives).collect(),
        Pattern::Group(items, span) => combinations(items)
            .into_iter()
            .map(|items| Pattern::Group(items.into(), span.clone()))
            .collect(),
        Pattern::Constructor(info, items, span) => combinations(items)
            .into_iter()
            .map(|items| Pattern::Constructor(info.clone(), items.into(), span.clone()))
            .collect(),
        Pattern::As(name, inner) => alternatives(inner)
            .into_iter()
            .map(|inner| Pattern::As(name.clone(), Arc::new(inner)))
            .collect(),
        Pattern::Annotated(inner, annotation) => alternatives(inner)
            .into_iter()
            .map(|inner| Pattern::Annotated(Arc::new(inner), annotation.clone()))
            .collect(),
        Pattern::Name(_) | Pattern::Wildcard(_) | Pattern::Literal(..) => vec![pattern.clone()],
    }
}

/// Every choice of an alternative for each of several patterns, in the order that matching
/// tries them, the first pattern's alternatives varying slowest.
fn combinations(patterns: &[Pattern]) -> Vec<Vec<Pattern>> {
    patterns.iter().fold(vec![Vec::new()], |chosen, pattern| {
        let choices = alternatives(pattern);
        chosen
            .iter()
            .flat_map(|before| {
                choices
                    .iter()
                    .map(|choice| before.iter().cloned().chain([choice.clone()]).collect())
            })
            .collect()
    })
}

/// A clause as clauses without or-patterns, which match what it matches in the same order.
/// Each has the clause's guard and body; the first keeps its place in the source, for the
/// comments around it.
fn without_or_patterns(clause: &Clause) -> Vec<Clause> {
    combinations(&clause.patterns)
        .into_iter()
        .enumerate()
        .map(|(index, patterns)| Clause {
            patterns: patterns.into(),
            span: if index == 0 {
                clause.span.clone()
            } else {
                None
            },
            ..clause.clone()
        })
        .collect()
}

/// Whether a lambda is written with `|` clauses, which can end a line without parentheses.
fn has_clauses(expression: &Expression) -> bool {
    matches!(
        without_empty_blocks(expression),
        Expression::Lambda { clauses, .. }
            if clauses.len() > 1 || clauses.iter().any(|clause| clause.guard.is_some())
    )
}

/// Literals of the standard prelude's rules that a name with the same spelling would be read
/// as, where the rule can start or go on.
const KEYWORDS: &[&str] = &[
    "where", "with", "when", "⇒", "|", "=", ":", "quote", "unquote", "type", "open", "hide",
    "alias", "infix", "prefix", "postfix", "syntax", "token", "macro",
];

#[derive(Clone)]
struct Printer<'module> {
    bindings: &'module BindingTable,
    /// Spellings that a name must be parenthesized to be read as: the keywords, and every part
    /// of an operator the module can see
    reserved: &'module HashSet<Symbol>,
    /// Notation in effect where the printer is, for its fixities
    notation: Arc<NotationScope>,
    /// Source of the module, where its comments are
    source: &'module SourceFile,
    /// Whether the module stays in its own surface, where the source's line breaks are kept
    mode: Mode,
    /// The function of each macro that the module defines, by its hidden name
    macros: &'module HashMap<Symbol, Expression>,
    /// Whether the program binds `True` or `False` itself
    own_boolean: bool,
    /// Whether a conversion prints a module that starts in the kernel's scope, where a function
    /// can only be written as a name bound to a lambda, so that each is written clause by
    /// clause
    in_kernel: bool,
    /// The module printed, whose text a fallback writes as it is
    module: &'module ExpandedModule,
    /// The calls of the program's macros and the uses of its syntax rules, which a conversion
    /// writes as calls and uses
    opaque: &'module [Opaque<'module>],
}

pub(crate) fn module(module: &ExpandedModule, mode: Mode) -> Outcome<String> {
    let bindings = &module.exports.bindings;
    let parts_of_operators = bindings
        .value_names()
        .filter_map(|name| operator(name))
        .flatten()
        .filter_map(|element| match element {
            MixfixElement::Part(part) => Some(part),
            MixfixElement::Hole => None,
        });
    let reserved = KEYWORDS
        .iter()
        .map(|keyword| Symbol::from(*keyword))
        .chain(parts_of_operators)
        .collect::<HashSet<_>>();
    // Formatting keeps the program's calls and rule uses as written
    let opaque = match mode {
        Mode::Convert => opaque_nodes(module),
        Mode::Format => Vec::new(),
    };
    let macros = macro_functions(module, &opaque);
    let printer = Printer {
        bindings,
        reserved: &reserved,
        macros: &macros,
        notation: module.notation.clone(),
        source: &module.source,
        mode,
        own_boolean: binds_own_boolean(module),
        in_kernel: mode == Mode::Convert && module.starts_in_kernel(),
        module,
        opaque: &opaque,
    };
    print_module(
        module,
        Surface::Standard,
        mode,
        &opaque,
        printer,
        Printer::after,
        |printer, unit, comments| printer.unit(unit, comments),
    )
}

/// Lines of comments on their own, one string each, as a block holds them.
fn comment_lines(comments: &[Comment]) -> Vec<String> {
    comments
        .iter()
        .flat_map(|comment| rendered(comment, MARKER))
        .collect()
}

impl Printer<'_> {
    /// The printer for what follows a fragment, which a step's notation changes.
    fn after(&self, fragment: &Fragment) -> Self {
        match fragment {
            Fragment::Step { notation, .. } => Self {
                notation: notation.clone(),
                ..self.clone()
            },
            _ => self.clone(),
        }
    }

    fn spelling(&self, identifier: &Identifier) -> Symbol {
        spelling(self.bindings, identifier, self.mode)
    }

    fn type_spelling(&self, identifier: &Identifier) -> Symbol {
        type_spelling(self.bindings, identifier, self.mode)
    }

    /// A name as an expression or a pattern, in parentheses when its spelling is also a
    /// literal, as `(then)` is.
    fn name(&self, identifier: &Identifier) -> Outcome<String> {
        let spelling = self.written_spelling(identifier)?;
        Ok(wrapped(
            spelling.to_string(),
            self.reserved.contains(&spelling),
        ))
    }

    /// How a conversion spells a name, or the error for one of the Lisp layer's aliases, such
    /// as `-` for the prelude's `_-_`, that keeps its own spelling because what it stands for
    /// is not visible under that name, as inside `Float.( ... )`.  The standard surface binds
    /// none of those aliases, so it has no way to write the name there.
    fn written_spelling(&self, identifier: &Identifier) -> Outcome<Symbol> {
        let spelling = self.spelling(identifier);
        let layer_alias = self.mode == Mode::Convert
            && LISP_LAYER_ALIASES.contains(&&*spelling)
            && match self.bindings.resolve(identifier) {
                Resolution::Found(binding) => {
                    starting_target(self.bindings, identifier).as_ref() == Some(&binding.target)
                }
                _ => false,
            };
        if layer_alias {
            Err(unconvertible(
                &format!(
                    "the Lisp layer's `{spelling}` where what it stands for has another meaning"
                ),
                identifier.span.as_ref(),
            ))
        } else {
            Ok(spelling)
        }
    }

    /// The fixity an operator name has here, with its elements, when it can be written in
    /// mixfix form with this many operands.
    fn fixity(&self, spelling: &str, operands: usize) -> Option<(&Fixity, Vec<MixfixElement>)> {
        let elements = operator(spelling).filter(|elements| hole_count(elements) == operands)?;
        self.notation
            .fixities
            .get(spelling)
            .map(|fixity| (fixity, elements))
    }

    /// One top-level item, with the comments inside it.  A conversion prints each Lisp
    /// `cond` in it as an `if` chain.
    fn unit(&self, unit: Unit, comments: &[Comment]) -> Outcome<Option<String>> {
        match (unit, self.mode) {
            (Unit::Fragment(fragment), Mode::Format) => self.fragment(fragment, 0, comments),
            (Unit::Fragment(fragment), Mode::Convert) => {
                self.fragment(&self.fragment_in_standard_forms(fragment), 0, comments)
            }
            (Unit::Body(body), mode) => {
                let body = match mode {
                    Mode::Format => body.clone(),
                    Mode::Convert => self.in_standard_forms(body),
                };
                let (lines, unplaced) = self.lines(&body, 0, comments)?;
                Ok(Some(with_unplaced(lines.join("\n"), &unplaced, 0, MARKER)))
            }
            (Unit::Call(expansion), _) => Ok(Some(with_unplaced(
                self.call_line(expansion, 0)?,
                comments,
                0,
                MARKER,
            ))),
        }
    }

    /// A call of one of the program's macros on a line of its own, which the macro expanded to
    /// bindings: its head and its arguments, with a last argument that is a binding, such as a
    /// type declaration, on an indented line of its own, as the call was written.
    fn call_line(&self, expansion: &Expansion, indent: usize) -> Outcome<String> {
        let span = Some(&expansion.call);
        let head = self.tree(&expansion.head, &[], span, Position::Argument, indent)?;
        let inline = |arguments: &[Syntax]| {
            arguments
                .iter()
                .map(|argument| self.tree(argument, &[], span, Position::Argument, indent))
                .collect::<Outcome<Vec<_>>>()
        };
        match inline(&expansion.arguments) {
            Ok(arguments) if !arguments.is_empty() => {
                Ok(spaced(std::iter::once(head).chain(arguments)))
            }
            Ok(_) => Err(unconvertible("a call of a macro without arguments", span)),
            Err(refusal) => match expansion.arguments.split_last() {
                Some((last, before)) => {
                    let line = self.binding_line(last, span).map_err(|_| refusal)?;
                    Ok(format!(
                        "{}\n{}{line}",
                        spaced(std::iter::once(head).chain(inline(before)?)),
                        indentation(indent + 2)
                    ))
                }
                None => Err(refusal),
            },
        }
    }

    /// A tree that a binding line of the standard surface reads, written as that line: a data
    /// type `(type (Name parameter ...) constructor ...)` as its declaration.
    fn binding_line(&self, tree: &Syntax, span: Option<&Span>) -> Outcome<String> {
        let refused = || unconvertible("this binding as the argument of a macro call", span);
        let names = |items: &[Syntax]| {
            items
                .iter()
                .map(|item| item.as_name().map(|name| name.to_string()))
                .collect::<Option<Vec<_>>>()
        };
        fn field(tree: &Syntax, nested: bool) -> Option<String> {
            match (&tree.kind, tree.as_group()) {
                (SyntaxKind::Name(name), _) if !name.starts_with('%') => Some(name.to_string()),
                (_, Some(items @ [_, _, ..])) => {
                    let text = items
                        .iter()
                        .map(|item| field(item, true))
                        .collect::<Option<Vec<_>>>()?
                        .join(" ");
                    Some(wrapped(text, nested))
                }
                _ => None,
            }
        }
        match tree.as_group() {
            Some([head, header, constructors @ ..])
                if head.is_name("type") && !constructors.is_empty() =>
            {
                let header = header.as_group().and_then(names).ok_or_else(refused)?;
                let constructors = constructors
                    .iter()
                    .map(|constructor| match constructor.as_group() {
                        Some([name, fields @ ..]) if !fields.is_empty() => {
                            std::iter::once(name.as_name().map(|name| name.to_string()))
                                .chain(fields.iter().map(|tree| field(tree, true)))
                                .collect::<Option<Vec<_>>>()
                                .map(spaced)
                        }
                        _ => field(constructor, false).filter(|_| constructor.as_name().is_some()),
                    })
                    .collect::<Option<Vec<_>>>()
                    .ok_or_else(refused)?;
                Ok(format!(
                    "type {} = | {}",
                    header.join(" "),
                    constructors.join(" | ")
                ))
            }
            _ => Err(refused()),
        }
    }

    /// A call or a use that a placeholder stands for, as the standard surface writes it.  A call
    /// is its head and its arguments, each a tree, and a use is its rule's pieces, each hole
    /// the term the template put it in.  What the standard surface cannot write that way stays
    /// as the source surface wrote it, in a local open of that surface's notation.
    fn written(&self, node: &Opaque, position: Position, indent: usize) -> Outcome<String> {
        let span = Some(node.span());
        let printed = match node.written {
            Written::Call(_) if within_rule_use(self.module, node.span()) => Err(unconvertible(
                "a macro call whose arguments use a syntax rule of the program",
                span,
            )),
            Written::Call(expansion) => {
                let words = std::iter::once(&expansion.head)
                    .chain(&expansion.arguments)
                    .map(|tree| self.tree(tree, &[], span, Position::Argument, indent))
                    .collect::<Outcome<Vec<_>>>();
                match words {
                    Ok(words) if words.len() > 1 => {
                        Ok(wrapped(spaced(words), position == Position::Argument))
                    }
                    Ok(_) => Err(unconvertible("a call of a macro without arguments", span)),
                    Err(refusal) => Err(refusal),
                }
            }
            // The other surface's notation hides the program's syntax rules, so a use has no
            // fallback
            Written::Rule(used) => {
                return match node
                    .term
                    .as_ref()
                    .and_then(|term| use_pieces(&used.rule, term))
                {
                    Some(pieces) => pieces
                        .into_iter()
                        .map(|piece| match piece {
                            UsePiece::Literal(text) => Ok(text.to_string()),
                            UsePiece::Hole(term) => self.expression(
                                &self.in_standard_forms(&replaced(&term, self.opaque)),
                                Position::Argument,
                                indent,
                            ),
                        })
                        .collect::<Outcome<Vec<_>>>()
                        .map(|words| wrapped(spaced(words), position != Position::Line)),
                    None => Err(unconvertible(
                        "a use of a syntax rule whose template the printer cannot read backward",
                        span,
                    )),
                };
            }
        };
        printed.or_else(|refusal| self.fallback(span, refusal, position))
    }

    /// A call that the standard surface cannot write as a head and trees, as the source surface
    /// wrote it, inside a local open of that surface's notation, as the fallback of the surfaces
    /// document keeps conversion total, or as it is when the standard surface read it, as it
    /// does inside such a local open.  The text must be one line without comments, or else the
    /// refusal stands.
    fn fallback(
        &self,
        span: Option<&Span>,
        refusal: Box<Diagnostic>,
        position: Position,
    ) -> Outcome<String> {
        match span.and_then(|span| fallback_text(self.module, span)) {
            Some((Surface::Standard, text)) => Ok(wrapped(text, position != Position::Line)),
            Some((surface, text)) => Ok(format!("{}.({text})", notation_module(surface))),
            None => Err(refusal),
        }
    }

    /// A binding with its value in the forms that the standard surface writes, as
    /// `in_standard_forms` gives them.
    fn fragment_in_standard_forms(&self, fragment: &Fragment) -> Fragment {
        match fragment {
            Fragment::Define { name, value, span } => Fragment::Define {
                name: name.clone(),
                value: self.in_standard_forms(value),
                span: span.clone(),
            },
            other => other.clone(),
        }
    }

    /// An expression with each Lisp `cond` inside it written as the `if` chain it means: a
    /// branch for each condition in order, and after them the result of a last condition
    /// that always holds, as `otherwise` does, or else the `abort` that the `cond` falls
    /// through to.  A clause with or-patterns, which the standard surface does not have,
    /// becomes a clause for each choice of their alternatives, in the order that matching
    /// tries them.  Each rewritten form is made of different kernel terms of the same meaning,
    /// so only a conversion prints one for the other.
    fn in_standard_forms(&self, expression: &Expression) -> Expression {
        let each = |expressions: &[Expression]| {
            expressions
                .iter()
                .map(|expression| self.in_standard_forms(expression))
                .collect::<Arc<[_]>>()
        };
        let fields = |fields: &[(Identifier, Expression)]| {
            fields
                .iter()
                .map(|(label, value)| (label.clone(), self.in_standard_forms(value)))
                .collect::<Arc<[_]>>()
        };
        match expression {
            Expression::Apply {
                function,
                arguments,
                span,
            } => self
                .if_chain_of_cond(function, arguments, span.as_ref())
                .unwrap_or_else(|| Expression::Apply {
                    function: Arc::new(self.in_standard_forms(function)),
                    arguments: each(arguments),
                    span: span.clone(),
                }),
            Expression::Lambda { clauses, span } => Expression::Lambda {
                clauses: clauses
                    .iter()
                    .flat_map(without_or_patterns)
                    .map(|clause| Clause {
                        guard: clause.guard.as_ref().map(|guard| Guard {
                            expression: self.in_standard_forms(&guard.expression),
                            pattern: guard.pattern.clone(),
                        }),
                        body: self.in_standard_forms(&clause.body),
                        ..clause.clone()
                    })
                    .collect(),
                span: span.clone(),
            },
            Expression::Let {
                fragments,
                body,
                span,
            } => Expression::Let {
                fragments: fragments
                    .iter()
                    .map(|fragment| self.fragment_in_standard_forms(fragment))
                    .collect(),
                body: Arc::new(self.in_standard_forms(body)),
                span: span.clone(),
            },
            Expression::Record {
                fields: record_fields,
                span,
            } => Expression::Record {
                fields: fields(record_fields),
                span: span.clone(),
            },
            Expression::Update {
                record,
                fields: updated,
                span,
            } => Expression::Update {
                record: Arc::new(self.in_standard_forms(record)),
                fields: fields(updated),
                span: span.clone(),
            },
            Expression::Field {
                record,
                label,
                span,
            } => Expression::Field {
                record: Arc::new(self.in_standard_forms(record)),
                label: label.clone(),
                span: span.clone(),
            },
            Expression::Annotate {
                expression: inner,
                annotation,
                span,
            } => Expression::Annotate {
                expression: Arc::new(self.in_standard_forms(inner)),
                annotation: annotation.clone(),
                span: span.clone(),
            },
            Expression::Name(_)
            | Expression::Literal(..)
            | Expression::Quote { .. }
            | Expression::Import { .. }
            | Expression::Constructor(..) => expression.clone(),
        }
    }

    /// The `if` chain that a Lisp `cond` means, when an application is one and `if` has its
    /// fixity here.
    fn if_chain_of_cond(
        &self,
        function: &Expression,
        arguments: &[Expression],
        span: Option<&Span>,
    ) -> Option<Expression> {
        let cond = cond(self.source, function, arguments, span)?;
        self.fixity(IF, 3)?;
        let always = |condition: &Expression| {
            matches!(condition, Expression::Name(name)
                if matches!(target(self.bindings, name),
                    Some(Target::Constructor(info)) if &*info.name == "True"))
        };
        let (branches, otherwise) = match cond.clauses.split_last() {
            Some(((condition, result), before)) if always(condition) && !before.is_empty() => {
                (before, self.in_standard_forms(result))
            }
            _ => (&cond.clauses[..], self.in_standard_forms(cond.fallthrough)),
        };
        let head = Arc::new(Expression::Name(Identifier::new(
            IF,
            ScopeSet::empty(),
            None,
        )));
        Some(
            branches
                .iter()
                .rev()
                .fold(otherwise, |rest, (condition, result)| Expression::Apply {
                    function: head.clone(),
                    arguments: Arc::from([
                        self.in_standard_forms(condition),
                        self.in_standard_forms(result),
                        rest,
                    ]),
                    span: span.cloned(),
                }),
        )
    }

    /// One binding of a block or a module, with the comments inside it, on as many lines as it
    /// needs, the first of them without its indentation.  A step that only the source surface
    /// needs is left out, apart from its comments.
    fn fragment(
        &self,
        fragment: &Fragment,
        indent: usize,
        comments: &[Comment],
    ) -> Outcome<Option<String>> {
        let printed = match fragment {
            Fragment::Define { name, value, span } => {
                return self
                    .definition(
                        name,
                        value,
                        start_in(self.source, span.as_ref()),
                        indent,
                        comments,
                    )
                    .map(Some);
            }
            Fragment::Signature {
                name, annotation, ..
            } => Some(format!(
                "{} : {}",
                name.name,
                self.type_syntax(annotation, Position::Line)?
            )),
            Fragment::Data(data) => Some(self.data(data, indent)?),
            Fragment::Module { name, path, .. } => {
                Some(format!("{} = import {}", name.name, text_literal(path)))
            }
            Fragment::Step {
                form, syntax, span, ..
            } if &**form == "%macro" && self.mode == Mode::Convert => {
                return self
                    .macro_definition(syntax, span.as_ref(), indent, comments)
                    .map(Some);
            }
            Fragment::Step {
                form,
                syntax,
                notation,
                ..
            } if &**form == "%syntax" && self.mode == Mode::Convert => {
                Some(self.syntax_rule(syntax, notation)?)
            }
            Fragment::Step {
                form,
                syntax,
                module,
                span,
                ..
            } => step(form, syntax, module.as_ref(), span.as_ref(), self.mode)?,
        };
        Ok(match printed {
            Some(text) => Some(with_unplaced(text, comments, indent, MARKER)),
            None if comments.is_empty() => None,
            None => Some(comment_lines(comments).join(&format!("\n{}", indentation(indent)))),
        })
    }

    /// A syntax rule of the program, `syntax category piece ... = template`, with each piece as
    /// written, since the kernel reads pieces by their spelling in every surface, and the
    /// template as a tree that the standard surface reads the same.
    fn syntax_rule(&self, syntax: &Syntax, notation: &NotationScope) -> Outcome<String> {
        let span = syntax.span.as_ref();
        let (category, level, pieces) = match syntax.as_group().unwrap_or_default() {
            [_, category, pieces, _] => (category, None, pieces),
            [_, category, level, pieces, _] => (category, Some(level), pieces),
            _ => return Err(unconvertible("this syntax rule", span)),
        };
        let template = defined_rule(notation, span)
            .map(|rule| rule.template.clone())
            .ok_or_else(|| unconvertible("this syntax rule", span))?;
        Ok(format!(
            "syntax {}{} {} = {}",
            raw(category),
            level
                .map(|level| format!(" level {}", raw(level)))
                .unwrap_or_default(),
            spaced(pieces.as_group().unwrap_or_default().iter().map(raw)),
            self.tree(&template, &[], span, Position::Line, 0)?
        ))
    }

    /// A macro definition, `macro name (tree : Syntax) : Syntax = body`, from the function that
    /// the expander binds to a hidden name.
    fn macro_definition(
        &self,
        syntax: &Syntax,
        span: Option<&Span>,
        indent: usize,
        comments: &[Comment],
    ) -> Outcome<String> {
        let (name, clause) = macro_clause(self.macros, syntax, span)?;
        let parameters = clause
            .patterns
            .iter()
            .map(|pattern| match macro_parameter(pattern) {
                Some(MacroParameter::Tree(parameter)) => {
                    Ok(format!("({} : Syntax)", parameter.name))
                }
                Some(MacroParameter::Context(parameter)) => {
                    Ok(format!("({} : Context)", parameter.name))
                }
                Some(MacroParameter::Rest(parameter)) => {
                    Ok(format!("({} : List Syntax)", parameter.name))
                }
                None => Err(unconvertible("a macro parameter that is not a name", span)),
            })
            .collect::<Outcome<Vec<_>>>()?;
        if parameters.is_empty() {
            return Err(unconvertible("a macro without parameters", span));
        }
        let header = format!("macro {name} {} : Syntax =", parameters.join(" "));
        let body = self.in_standard_forms(&clause.body);
        let (right, unplaced) = self.right_side(&body, indent, header.len(), comments)?;
        Ok(with_unplaced(
            format!("{header}{right}"),
            &unplaced,
            indent,
            MARKER,
        ))
    }

    /// A tree written so that the standard surface reads the same tree, as a quotation and the
    /// arguments of a macro call need it: a name or a literal as it is, a list in brackets, a
    /// projection with `.`, an operator that has a fixity here in its mixfix form, any other
    /// group of several items as an application, and a placeholder of a quotation as `unquote`
    /// or `unquoteSplice` of the expression whose value fills it.  The operands of an operator
    /// and the items of an application are atoms or in parentheses, so the parser groups them as
    /// the tree does.  A tree that the standard surface reads otherwise, such as a group of one
    /// item or a part of an operator, is refused.  So is a kernel form that a rule of the source
    /// surface built, which the target's scope does not bind.
    fn tree(
        &self,
        tree: &Syntax,
        splices: &[Expression],
        span: Option<&Span>,
        position: Position,
        indent: usize,
    ) -> Outcome<String> {
        if let Some(spliced) = splice_index(tree).and_then(|index| splices.get(index)) {
            let (expression, list) = unquoted(spliced);
            return Ok(format!(
                "({} {})",
                if list { "unquoteSplice" } else { "unquote" },
                self.expression(expression, Position::Argument, indent)?
            ));
        }
        let refused = |what: &str| Err(unconvertible(what, span));
        let item =
            |tree: &Syntax, position: Position| self.tree(tree, splices, span, position, indent);
        match &tree.kind {
            SyntaxKind::Name(name) if name.starts_with('%') => {
                refused("a kernel form in a tree, which a rule of the source surface wrote")
            }
            SyntaxKind::Name(name) if self.reserved.contains(name) => refused(&format!(
                "the name `{name}` in a tree, which the standard surface reads as part of a rule"
            )),
            SyntaxKind::Name(name) => Ok(name.to_string()),
            SyntaxKind::Integer(_) | SyntaxKind::Float(_) | SyntaxKind::Text(_) => {
                let literal = tree.to_string();
                if literal.starts_with('-') {
                    refused(
                        "a negative number in a tree, which the standard surface reads as a negation",
                    )
                } else {
                    Ok(literal)
                }
            }
            SyntaxKind::Group(_) => match tree.as_group().unwrap_or_default() {
                [head, elements @ ..] if head.is_name("%list") => Ok(format!(
                    "[{}]",
                    elements
                        .iter()
                        .map(|element| item(element, Position::Delimited))
                        .collect::<Outcome<Vec<_>>>()?
                        .join(", ")
                )),
                [head, record, label] if head.is_name("%field") && label.as_name().is_some() => {
                    Ok(format!(
                        "{}.{}",
                        item(record, Position::Argument)?,
                        label
                            .as_name()
                            .map(|name| name.to_string())
                            .unwrap_or_default()
                    ))
                }
                [head, operands @ ..]
                    if !operands.is_empty()
                        && head
                            .as_name()
                            .is_some_and(|name| self.fixity(name, operands.len()).is_some()) =>
                {
                    let elements = head
                        .as_name()
                        .and_then(|name| self.fixity(name, operands.len()))
                        .map(|(_, elements)| elements)
                        .unwrap_or_default();
                    let operands = operands
                        .iter()
                        .map(|operand| item(operand, Position::Argument))
                        .collect::<Outcome<Vec<_>>>()?;
                    Ok(wrapped(
                        mixfix(&elements, operands),
                        position != Position::Line,
                    ))
                }
                items @ [_, _, ..] => Ok(wrapped(
                    spaced(
                        items
                            .iter()
                            .map(|element| item(element, Position::Argument))
                            .collect::<Outcome<Vec<_>>>()?,
                    ),
                    position != Position::Line,
                )),
                _ => refused(
                    "a group of fewer than two items in a tree, which the standard surface reads \
                     as its item",
                ),
            },
            SyntaxKind::Block(_) => refused("a block in a tree"),
        }
    }

    /// The start of an item in the source, for the blank lines around its comments.
    fn start_of(origin: Option<Origin>) -> usize {
        origin.map_or(0, |origin| origin.start)
    }

    fn definition(
        &self,
        name: &Identifier,
        value: &Expression,
        start: Option<usize>,
        indent: usize,
        comments: &[Comment],
    ) -> Outcome<String> {
        let value = without_empty_blocks(value);
        match value {
            Expression::Lambda { clauses, .. }
                if self.in_kernel || !written_as_value(self.source, start, value) =>
            {
                let origins = clauses
                    .iter()
                    .map(|clause| Origin::of_clause(self.source, clause))
                    .collect::<Vec<_>>();
                let placed = place(comments, &origins);
                let printed = clauses
                    .iter()
                    .enumerate()
                    .map(|(index, clause)| {
                        let text =
                            self.clause_definition(name, clause, indent, &placed.inner[index])?;
                        Ok(after_leading(
                            self.source,
                            &placed.leading[index],
                            Self::start_of(origins[index]),
                            text,
                            indent,
                            MARKER,
                        ))
                    })
                    .collect::<Outcome<Vec<_>>>()?;
                Ok(with_unplaced(
                    printed.join(&format!("\n{}", indentation(indent))),
                    &placed.trailing,
                    indent,
                    MARKER,
                ))
            }
            other => {
                let header = format!("{} =", name.name);
                let (right, unplaced) = self.right_side(other, indent, header.len(), comments)?;
                Ok(with_unplaced(
                    format!("{header}{right}"),
                    &unplaced,
                    indent,
                    MARKER,
                ))
            }
        }
    }

    /// One clause of a definition: in mixfix form for an operator, as in `x |> f = f x`, and
    /// otherwise the name followed by its patterns.
    fn clause_definition(
        &self,
        name: &Identifier,
        clause: &Clause,
        indent: usize,
        comments: &[Comment],
    ) -> Outcome<String> {
        // A conversion groups each constructor with the patterns of its fields, as in
        // `area (Circle radius)`, which reads as the same clause
        let patterns = (self.mode == Mode::Convert)
            .then(|| grouped(self.bindings, &clause.patterns))
            .flatten()
            .unwrap_or_else(|| clause.patterns.to_vec());
        let left = match self.fixity(&name.name, patterns.len()) {
            Some((fixity, elements)) => {
                let operands = patterns
                    .iter()
                    .zip(hole_positions(
                        &elements,
                        Strength::of(fixity),
                        &name.name,
                        Neighbors::default(),
                    ))
                    .map(|(pattern, position)| self.pattern(pattern, position))
                    .collect::<Outcome<Vec<_>>>()?;
                mixfix(&elements, operands)
            }
            None => spaced(
                std::iter::once(Ok(name.name.to_string()))
                    .chain(
                        patterns
                            .iter()
                            .map(|pattern| self.pattern(pattern, Position::Argument)),
                    )
                    .collect::<Outcome<Vec<_>>>()?,
            ),
        };
        let header = format!("{left}{} =", self.guard(clause, indent)?);
        let (right, unplaced) = self.right_side(&clause.body, indent, header.len(), comments)?;
        Ok(with_unplaced(
            format!("{header}{right}"),
            &unplaced,
            indent,
            MARKER,
        ))
    }

    fn guard(&self, clause: &Clause, indent: usize) -> Outcome<String> {
        match &clause.guard {
            None => Ok(String::new()),
            Some(guard) if matches!(&guard.pattern, Pattern::Name(name) if &*name.name == "True") => {
                Ok(format!(
                    " when {}",
                    self.expression(&guard.expression, Position::Delimited, indent)?
                ))
            }
            Some(guard) => match guard_condition(self.bindings, self.own_boolean, guard) {
                Some(condition) => Ok(format!(
                    " when {}",
                    self.expression(&condition, Position::Delimited, indent)?
                )),
                None => Err(unconvertible(
                    "a guard that matches a pattern which binds a name",
                    clause.span.as_ref(),
                )),
            },
        }
    }

    /// A definition's right side: on the line of its left side when it fits, and otherwise as
    /// lines of their own under it.  An application that ends in `|` clauses keeps its head
    /// on the line of the left side, with a clause on each line under it.  A block places the
    /// comments inside it among its lines; any other right side gives them back.
    fn right_side(
        &self,
        value: &Expression,
        indent: usize,
        header: usize,
        comments: &[Comment],
    ) -> Outcome<(String, Vec<Comment>)> {
        let inner = indent + 2;
        let under = |lines: Vec<String>, at: usize| {
            lines
                .iter()
                .map(|line| {
                    if line.is_empty() {
                        "\n".to_owned()
                    } else {
                        format!("\n{}{line}", indentation(at))
                    }
                })
                .collect::<String>()
        };
        match without_empty_blocks(value) {
            // A local open stays one, and is printed as an expression
            Expression::Let {
                fragments, body, ..
            } if !written_as_local_open(self.source, fragments, body) => {
                let written = written_as_where(self.source, fragments, body)
                    .then(|| self.where_lines(fragments, body, indent, header, comments))
                    .transpose()?
                    .flatten();
                match written {
                    Some(written) => Ok(written),
                    None => Ok((
                        under(self.block(fragments, body, inner, comments)?, inner),
                        Vec::new(),
                    )),
                }
            }
            other => {
                let flat = self.expression(other, Position::Line, inner)?;
                if indent + header + 1 + flat.len() <= WIDTH && !self.broken_in_source(other) {
                    return Ok((format!(" {flat}"), comments.to_vec()));
                }
                if self.trailing_clauses(other) {
                    let (lines, unplaced) = self.lines(other, indent + header + 1, comments)?;
                    if let Some((head, clauses)) = lines.split_first() {
                        return Ok((
                            format!(" {head}{}", under(clauses.to_vec(), indent)),
                            unplaced,
                        ));
                    }
                }
                let (lines, unplaced) = self.lines(other, inner, comments)?;
                Ok((under(lines, inner), unplaced))
            }
        }
    }

    /// A definition's right side written as a `where`: the expression, on the line of the left
    /// side when it fits and otherwise on a line of its own, then its bindings after `where`.
    /// When formatting, a `where` that the source puts on the line of the expression stays
    /// there if it fits, as one that fits does in a conversion.  Otherwise `where` starts the
    /// next line, further in than the expression's own line, followed by its binding when
    /// there is one that fits there, or by each binding on a line of its own further in.  The
    /// comments inside go among the bindings, and a single comment at the end of the
    /// expression's line stays there.  There is no such layout, and so nothing, when the
    /// expression does not fit on a line or the source breaks it across lines.
    fn where_lines(
        &self,
        fragments: &[Fragment],
        body: &Expression,
        indent: usize,
        header: usize,
        comments: &[Comment],
    ) -> Outcome<Option<(String, Vec<Comment>)>> {
        let inner = indent + 2;
        let expression = self.expression(
            body,
            Position::Operand(Neighbors {
                after: Some(WHERE),
                ..Neighbors::default()
            }),
            inner,
        )?;
        let on_left_line = indent + header + 1 + expression.len() <= WIDTH;
        if !(on_left_line || inner + expression.len() <= WIDTH) || self.broken_in_source(body) {
            return Ok(None);
        }
        // Where the expression starts, and the indentation of `where` under it
        let (opening, at) = if on_left_line {
            (" ".to_owned(), inner)
        } else {
            (format!("\n{}", indentation(inner)), inner + 2)
        };
        let origins = std::iter::once(Origin::of_expression(self.source, body))
            .chain(
                fragments
                    .iter()
                    .map(|fragment| Origin::of_fragment(self.source, fragment)),
            )
            .collect::<Vec<_>>();
        let placed = place(comments, &origins);
        let body_comments = placed.leading[0]
            .iter()
            .chain(&placed.inner[0])
            .cloned()
            .collect::<Vec<_>>();
        // A single binding without comments on lines of their own, on one line
        let single = match (fragments, &placed.leading[1..]) {
            ([fragment], [leading]) if leading.is_empty() && placed.trailing.is_empty() => self
                .fragment(fragment, at + "where ".len(), &placed.inner[1])?
                .filter(|text| !text.contains('\n')),
            _ => None,
        };
        let line =
            |origin: Option<Origin>| origin.map(|origin| self.source.location(origin.start).line);
        let written_on_one_line = self.mode == Mode::Convert
            || line(origins[0]).is_some_and(|body| line(origins[1]) == Some(body));
        let one_line = single.as_ref().filter(|text| {
            on_left_line
                && written_on_one_line
                && body_comments.is_empty()
                && indent + header + 1 + expression.len() + " where ".len() + text.len() <= WIDTH
        });
        if let Some(text) = one_line {
            return Ok(Some((format!(" {expression} where {text}"), Vec::new())));
        }
        // A single comment at the end of the expression's line stays there
        let (ending, unplaced) = match &body_comments[..] {
            [comment] if !comment.own_line && !comment.body.contains('\n') => {
                (format!(" {MARKER}{}", comment.body.trim_end()), Vec::new())
            }
            _ => (String::new(), body_comments),
        };
        let first = format!("{opening}{expression}{ending}\n{}where", indentation(at));
        match single.filter(|text| at + "where ".len() + text.len() <= WIDTH) {
            Some(text) => Ok(Some((format!("{first} {text}"), unplaced))),
            None => {
                let further = at + 2;
                let (_, lines) = self.binding_lines(
                    fragments,
                    &origins[1..],
                    &placed.leading[1..],
                    &placed.inner[1..],
                    further,
                )?;
                let lines = lines
                    .into_iter()
                    .chain(comment_lines(&placed.trailing))
                    .map(|line| {
                        if line.is_empty() {
                            "\n".to_owned()
                        } else {
                            format!("\n{}{line}", indentation(further))
                        }
                    })
                    .collect::<String>();
                Ok(Some((format!("{first}{lines}"), unplaced)))
            }
        }
    }

    /// A blank line where the source has one before a line of a block, or before its
    /// comments, unless the line starts on the line where the one before it starts, as the
    /// bindings and the expression of a Lisp `let` can.
    fn blank_line(
        &self,
        leading: &[Comment],
        origin: Option<Origin>,
        previous: Option<Origin>,
    ) -> Option<String> {
        let line = |offset: usize| self.source.location(offset).line;
        leading
            .first()
            .map(|comment| comment.start)
            .or(origin.map(|origin| origin.start))
            .filter(|first| previous.is_none_or(|previous| line(*first) > line(previous.start)))
            .is_some_and(|first| blank_line_before(self.source, first))
            .then(String::new)
    }

    /// The lines of the bindings of a block, each after the comments before it and after a
    /// blank line where the source has one between two bindings, and the printer for what
    /// follows them, since a step changes the notation for the lines after it.  `origins`,
    /// `leading` and `inner` give each binding's place in the source and its comments.
    fn binding_lines(
        &self,
        fragments: &[Fragment],
        origins: &[Option<Origin>],
        leading: &[Vec<Comment>],
        inner: &[Vec<Comment>],
        indent: usize,
    ) -> Outcome<(Self, Vec<String>)> {
        fragments.iter().enumerate().try_fold(
            (self.clone(), Vec::new()),
            |(printer, lines), (index, fragment)| -> Outcome<_> {
                let printed = printer
                    .fragment(fragment, indent, &inner[index])?
                    .map(|text| {
                        after_leading(
                            self.source,
                            &leading[index],
                            Self::start_of(origins[index]),
                            text,
                            indent,
                            MARKER,
                        )
                    });
                let blank = printed
                    .as_ref()
                    .and(index.checked_sub(1))
                    .and_then(|previous| {
                        self.blank_line(&leading[index], origins[index], origins[previous])
                    });
                Ok((
                    printer.after(fragment),
                    lines
                        .into_iter()
                        .chain(blank)
                        .chain(printed)
                        .collect::<Vec<_>>(),
                ))
            },
        )
    }

    /// The lines of a block, with the comments inside it: its bindings, then the expression it
    /// ends with.  A step changes the notation for the lines after it.  Each string is one
    /// line, or one binding whose later lines carry their own indentation; an empty string is
    /// a blank line.
    fn block(
        &self,
        fragments: &[Fragment],
        body: &Expression,
        indent: usize,
        comments: &[Comment],
    ) -> Outcome<Vec<String>> {
        // A block that ends in a binding is a nested module, whose record no line wrote
        if is_bindings_record(body) {
            let origins = fragments
                .iter()
                .map(|fragment| Origin::of_fragment(self.source, fragment))
                .collect::<Vec<_>>();
            let placed = place(comments, &origins);
            let (_, lines) =
                self.binding_lines(fragments, &origins, &placed.leading, &placed.inner, indent)?;
            return Ok(lines
                .into_iter()
                .chain(comment_lines(&placed.trailing))
                .collect());
        }
        let origins = fragments
            .iter()
            .map(|fragment| Origin::of_fragment(self.source, fragment))
            .chain(std::iter::once(Origin::of_expression(self.source, body)))
            .collect::<Vec<_>>();
        let placed = place(comments, &origins);
        let last = fragments.len();
        let (printer, lines) = self.binding_lines(
            fragments,
            &origins[..last],
            &placed.leading[..last],
            &placed.inner[..last],
            indent,
        )?;
        let (body_lines, unplaced) = printer.lines(body, indent, &placed.inner[last])?;
        let body_lines = match &unplaced[..] {
            [single] if !single.own_line && !single.body.contains('\n') => {
                let count = body_lines.len();
                body_lines
                    .into_iter()
                    .enumerate()
                    .map(|(index, line)| {
                        if index + 1 == count {
                            format!("{line} {MARKER}{}", single.body.trim_end())
                        } else {
                            line
                        }
                    })
                    .collect()
            }
            unplaced => comment_lines(unplaced)
                .into_iter()
                .chain(body_lines)
                .collect::<Vec<_>>(),
        };
        // A blank line in the source before the last line, or before its comments, stays
        let blank = last.checked_sub(1).and_then(|previous| {
            self.blank_line(&placed.leading[last], origins[last], origins[previous])
        });
        Ok(lines
            .into_iter()
            .chain(blank)
            .chain(leading_lines(
                self.source,
                &placed.leading[last],
                Self::start_of(origins[last]),
                MARKER,
            ))
            .chain(body_lines)
            .chain(comment_lines(&placed.trailing))
            .collect())
    }

    /// An expression that stands on lines of its own, the first without indentation and the
    /// others indented relative to it.  One too long for a line is broken where the parser
    /// reads a line as continuing the one above it: an `if` chain puts each `else` at the
    /// start of a line, and an application that ends in `|` clauses puts each clause on a
    /// line further in.
    fn lines(
        &self,
        expression: &Expression,
        indent: usize,
        comments: &[Comment],
    ) -> Outcome<(Vec<String>, Vec<Comment>)> {
        let flat = self.expression(expression, Position::Line, indent)?;
        if indent + flat.len() <= WIDTH && !self.broken_in_source(expression) {
            return Ok((vec![flat], comments.to_vec()));
        }
        if let Some((branches, otherwise, strength)) = self.if_chain(expression) {
            let lines = branches
                .iter()
                .enumerate()
                .map(|(index, (condition, result))| {
                    Ok(format!(
                        "{}if {} then {}",
                        if index == 0 { "" } else { "else " },
                        self.expression(condition, Position::Delimited, indent)?,
                        self.expression(result, Position::Delimited, indent)?
                    ))
                })
                .chain(std::iter::once(
                    self.expression(
                        otherwise,
                        Position::Operand(Neighbors {
                            before: Some(strength),
                            ..Neighbors::default()
                        }),
                        indent,
                    )
                    .map(|text| format!("else {text}")),
                ))
                .collect::<Outcome<Vec<_>>>()?;
            return Ok((lines, comments.to_vec()));
        }
        match without_empty_blocks(expression) {
            Expression::Apply {
                function,
                arguments,
                ..
            } if self.trailing_clauses(expression) => {
                let (lambda, leading) = arguments
                    .split_last()
                    .expect("an application has arguments");
                let head = self.plain_application(function, leading, Position::Line, indent)?;
                let (clauses, unplaced) = match without_empty_blocks(lambda) {
                    Expression::Lambda { clauses, span } => {
                        self.clause_lines(clauses, span.as_ref(), indent, comments)?
                    }
                    _ => (Vec::new(), comments.to_vec()),
                };
                Ok((
                    std::iter::once(head)
                        .chain(clauses.into_iter().map(|clause| format!("  {clause}")))
                        .collect(),
                    unplaced,
                ))
            }
            lambda @ Expression::Lambda { clauses, span } if has_clauses(lambda) => {
                self.clause_lines(clauses, span.as_ref(), indent, comments)
            }
            _ => Ok((vec![flat], comments.to_vec())),
        }
    }

    /// The `|` clauses of a lambda, one line each, with the comments among them: a comment
    /// before a clause goes on a line of its own before it, and a comment at the end of a
    /// clause's line stays there.  The comments after the last clause are given back.
    fn clause_lines(
        &self,
        clauses: &[Clause],
        span: Option<&Span>,
        indent: usize,
        comments: &[Comment],
    ) -> Outcome<(Vec<String>, Vec<Comment>)> {
        let origins = clauses
            .iter()
            .map(|clause| Origin::of_clause(self.source, clause))
            .collect::<Vec<_>>();
        let placed = place(comments, &origins);
        let lines = self
            .clauses(clauses, span, indent)?
            .into_iter()
            .enumerate()
            .flat_map(|(index, text)| {
                let (ending, before) = match &placed.inner[index][..] {
                    [single] if !single.own_line && !single.body.contains('\n') => {
                        (Some(single), &[][..])
                    }
                    others => (None, others),
                };
                let line = match ending {
                    Some(comment) => format!("{text} {MARKER}{}", comment.body.trim_end()),
                    None => text,
                };
                comment_lines(&placed.leading[index])
                    .into_iter()
                    .chain(comment_lines(before))
                    .chain(std::iter::once(line))
            })
            .collect();
        Ok((lines, placed.trailing))
    }

    /// Whether the source put part of an expression on a later line than its start: the last
    /// `else` of an `if` chain, or the `|` clauses of a lambda.  When formatting, such an
    /// expression stays broken across lines.  A conversion breaks lines by width alone, since
    /// the other surface breaks its lines by rules of its own.
    fn broken_in_source(&self, expression: &Expression) -> bool {
        if self.mode != Mode::Format {
            return false;
        }
        let line = |span: Option<&Span>| {
            start_in(self.source, span).map(|start| self.source.location(start).line)
        };
        let clause_lines = |clauses: &[Clause]| {
            clauses
                .iter()
                .filter_map(|clause| line(clause.span.as_ref()))
                .collect::<Vec<_>>()
        };
        let Some(start) = line(expression.span()) else {
            return false;
        };
        if let Some((_, otherwise, _)) = self.if_chain(expression) {
            return line(otherwise.span()).is_some_and(|otherwise| otherwise > start);
        }
        match without_empty_blocks(expression) {
            Expression::Apply { arguments, .. } if self.trailing_clauses(expression) => {
                match arguments.last().map(without_empty_blocks) {
                    Some(Expression::Lambda { clauses, .. }) => {
                        clause_lines(clauses).iter().any(|clause| *clause > start)
                    }
                    _ => false,
                }
            }
            Expression::Lambda { clauses, .. } if has_clauses(expression) => {
                let lines = clause_lines(clauses);
                lines.windows(2).any(|pair| pair[1] > pair[0])
            }
            _ => false,
        }
    }

    /// Whether an expression is an application, not in operator form, whose last argument is
    /// a lambda with `|` clauses, as `match shape | Circle r => ...` is.
    fn trailing_clauses(&self, expression: &Expression) -> bool {
        match without_empty_blocks(expression) {
            Expression::Apply {
                function,
                arguments,
                ..
            } => {
                arguments.last().is_some_and(has_clauses)
                    && self.operator_head(function, arguments.len()).is_none()
            }
            _ => false,
        }
    }

    /// The conditions and results of an `if` chain, its last `else`, and the strength of
    /// `if_then_else_`.
    #[allow(clippy::type_complexity)]
    fn if_chain<'term>(
        &self,
        expression: &'term Expression,
    ) -> Option<(
        Vec<(&'term Expression, &'term Expression)>,
        &'term Expression,
        Strength,
    )> {
        match without_empty_blocks(expression) {
            Expression::Apply {
                function,
                arguments,
                ..
            } => match (&**function, &arguments[..]) {
                (Expression::Name(name), [condition, result, otherwise])
                    if &*self.spelling(name) == IF =>
                {
                    let (fixity, _) = self.fixity(IF, 3)?;
                    let (rest, last) = self
                        .if_chain(otherwise)
                        .map(|(rest, last, _)| (rest, last))
                        .unwrap_or_else(|| (Vec::new(), otherwise));
                    Some((
                        std::iter::once((condition, result)).chain(rest).collect(),
                        last,
                        Strength::of(fixity),
                    ))
                }
                _ => None,
            },
            _ => None,
        }
    }

    fn data(&self, data: &DataDeclaration, indent: usize) -> Outcome<String> {
        let header = spaced(
            std::iter::once(data.name.name.to_string()).chain(
                data.parameters
                    .iter()
                    .map(|parameter| parameter.name.to_string()),
            ),
        );
        let constructors = data
            .constructors
            .iter()
            .map(|constructor| {
                Ok(spaced(
                    std::iter::once(Ok(format!("| {}", constructor.name.name)))
                        .chain(
                            constructor
                                .fields
                                .iter()
                                .map(|field| self.type_syntax(field, Position::Argument)),
                        )
                        .collect::<Outcome<Vec<_>>>()?,
                ))
            })
            .collect::<Outcome<Vec<_>>>()?;
        let flat = format!("type {header} = {}", constructors.join(" "));
        // When formatting, constructors written on lines of their own stay there
        let line = |span: Option<&Span>| {
            start_in(self.source, span).map(|start| self.source.location(start).line)
        };
        let broken = self.mode == Mode::Format
            && line(data.span.as_ref()).is_some_and(|start| {
                data.constructors.iter().any(|constructor| {
                    line(constructor.name.span.as_ref()).is_some_and(|at| at > start)
                })
            });
        Ok(if indent + flat.len() <= WIDTH && !broken {
            flat
        } else {
            let inner = indentation(indent + 2);
            format!(
                "type {header} ={}",
                constructors
                    .iter()
                    .map(|constructor| format!("\n{inner}{constructor}"))
                    .collect::<String>()
            )
        })
    }

    fn expression(
        &self,
        expression: &Expression,
        position: Position,
        indent: usize,
    ) -> Outcome<String> {
        if let Some(elements) = list_elements(expression) {
            let elements = elements
                .into_iter()
                .map(|element| self.expression(element, Position::Delimited, indent))
                .collect::<Outcome<Vec<_>>>()?;
            return Ok(format!("[{}]", elements.join(", ")));
        }
        match without_empty_blocks(expression) {
            Expression::Name(name) => match placeholder(name, self.opaque) {
                Some(node) => self.written(node, position, indent),
                None => self.name(name),
            },
            Expression::Literal(literal, _) => Ok(literal.to_string()),
            Expression::Apply {
                function,
                arguments,
                ..
            } => self.application(function, arguments, position, indent),
            Expression::Lambda { clauses, span } => {
                let text = match &clauses[..] {
                    [clause] if clause.guard.is_none() => format!(
                        "{} ⇒ {}",
                        self.parameters(clause, span.as_ref())?,
                        self.expression(&clause.body, Position::Line, indent)?
                    ),
                    clauses => self.clauses(clauses, span.as_ref(), indent)?.join(" "),
                };
                // A lambda's body runs as far right as it can, so only a line of its own
                // leaves it bare
                Ok(wrapped(text, position != Position::Line))
            }
            // A conversion leaves out a switch of surfaces, as it does at the top level, since
            // the whole output is in one surface
            Expression::Let {
                fragments,
                body,
                span,
            } if self.mode == Mode::Convert && fragments.iter().any(is_surface_switch) => {
                let kept = fragments
                    .iter()
                    .filter(|fragment| !is_surface_switch(fragment))
                    .cloned()
                    .collect::<Arc<[_]>>();
                if kept.is_empty() {
                    self.expression(body, position, indent)
                } else {
                    self.expression(
                        &Expression::Let {
                            fragments: kept,
                            body: body.clone(),
                            span: span.clone(),
                        },
                        position,
                        indent,
                    )
                }
            }
            Expression::Let {
                fragments, body, ..
            } if local_open(fragments).is_some() => Ok(format!(
                "{}.({})",
                local_open(fragments)
                    .map(module_expression)
                    .unwrap_or_default(),
                self.expression(body, Position::Delimited, indent)?
            )),
            Expression::Let {
                fragments,
                body,
                span,
            } => self.where_form(fragments, body, span.as_ref(), indent),
            Expression::Record { fields, .. } if fields.is_empty() => Ok("{}".to_owned()),
            Expression::Record { fields, .. } => {
                Ok(format!("{{ {} }}", self.fields(fields, indent)?))
            }
            Expression::Field { record, label, .. } => Ok(format!(
                "{}.{}",
                self.expression(record, Position::Argument, indent)?,
                label.name
            )),
            Expression::Update { record, fields, .. } => Ok(format!(
                "{{ {} with {} }}",
                self.expression(record, Position::Delimited, indent)?,
                self.fields(fields, indent)?
            )),
            Expression::Annotate {
                expression: inner,
                annotation,
                ..
            } => Ok(format!(
                "({} : {})",
                self.expression(inner, Position::Delimited, indent)?,
                self.type_syntax(annotation, Position::Line)?
            )),
            Expression::Import { path, .. } => Ok(wrapped(
                format!("import {}", text_literal(path)),
                position == Position::Argument,
            )),
            Expression::Constructor(info, _) => Ok(match info.id {
                ConstructorId::Kernel(KernelConstructor::Nil) => "Nil".to_owned(),
                ConstructorId::Kernel(KernelConstructor::Cons) => "_∷_".to_owned(),
                _ => info.name.to_string(),
            }),
            Expression::Quote {
                template,
                splices,
                span,
            } if self.mode == Mode::Convert => Ok(wrapped(
                format!(
                    "quote {}",
                    self.tree(template, splices, span.as_ref(), Position::Argument, indent)?
                ),
                position == Position::Argument,
            )),
            Expression::Quote { span, .. } => Err(unconvertible("a quotation", span.as_ref())),
        }
    }

    /// Record fields, with `label` for `label = label`.
    fn fields(&self, fields: &[(Identifier, Expression)], indent: usize) -> Outcome<String> {
        Ok(fields
            .iter()
            .map(|(label, value)| match value {
                Expression::Name(name) if self.spelling(name) == label.name => {
                    Ok(label.name.to_string())
                }
                _ => Ok(format!(
                    "{} = {}",
                    label.name,
                    self.expression(value, Position::Delimited, indent)?
                )),
            })
            .collect::<Outcome<Vec<_>>>()?
            .join(", "))
    }

    /// The operator an application's head names, when the application can be written in
    /// mixfix form.
    fn operator_head(
        &self,
        function: &Expression,
        operands: usize,
    ) -> Option<(Symbol, &Fixity, Vec<MixfixElement>)> {
        let spelling = match function {
            Expression::Name(name) => self.spelling(name),
            Expression::Constructor(info, _)
                if info.id == ConstructorId::Kernel(KernelConstructor::Cons) =>
            {
                Symbol::from("_∷_")
            }
            _ => return None,
        };
        let (fixity, elements) = self.fixity(&spelling, operands)?;
        Some((spelling.clone(), fixity, elements))
    }

    fn application(
        &self,
        function: &Expression,
        arguments: &[Expression],
        position: Position,
        indent: usize,
    ) -> Outcome<String> {
        match self.operator_head(function, arguments.len()) {
            Some((spelling, fixity, elements)) => {
                let strength = Strength::of(fixity);
                let neighbors = match position {
                    Position::Operand(neighbors) => neighbors,
                    _ => Neighbors::default(),
                };
                let needs = match position {
                    Position::Line | Position::Delimited | Position::Clause => &*spelling == "_,_",
                    Position::Argument => true,
                    Position::Operand(neighbors) => {
                        (&*spelling == "_,_" && !neighbors.in_tuple)
                            || !fits(&elements, strength, neighbors)
                    }
                };
                let inside = if needs {
                    Neighbors::default()
                } else {
                    neighbors
                };
                let operands = arguments
                    .iter()
                    .zip(hole_positions(&elements, strength, &spelling, inside))
                    .map(|(argument, position)| self.expression(argument, position, indent))
                    .collect::<Outcome<Vec<_>>>()?;
                Ok(wrapped(mixfix(&elements, operands), needs))
            }
            None => self.plain_application(function, arguments, position, indent),
        }
    }

    /// A function followed by its arguments.  On a line of its own, a last argument with `|`
    /// clauses needs no parentheses.
    fn plain_application(
        &self,
        function: &Expression,
        arguments: &[Expression],
        position: Position,
        indent: usize,
    ) -> Outcome<String> {
        let last = arguments.len().saturating_sub(1);
        let words = std::iter::once(self.expression(function, Position::Argument, indent))
            .chain(arguments.iter().enumerate().map(|(index, argument)| {
                let bare = position == Position::Line && index == last && has_clauses(argument);
                self.expression(
                    argument,
                    if bare {
                        Position::Line
                    } else {
                        Position::Argument
                    },
                    indent,
                )
            }))
            .collect::<Outcome<Vec<_>>>()?;
        Ok(wrapped(spaced(words), position == Position::Argument))
    }

    /// The parameters of one clause of a lambda.  A clause of one constructor pattern is
    /// written without parentheses, as in `| Circle radius =>` or `| first :: rest =>`, since
    /// the patterns of a clause are grouped by constructor arity.  When formatting, a pattern
    /// the source put in parentheses keeps them, so that the kernel terms stay the same.
    fn parameters(&self, clause: &Clause, span: Option<&Span>) -> Outcome<String> {
        let patterns = &clause.patterns[..];
        if patterns.is_empty() {
            return Err(unconvertible("a function of no parameters", span));
        }
        // A clause written with its patterns in a row, as `| Circle radius ⇒` and
        // `| x ∷ y ∷ rest ⇒` are, holds them in a row until they are grouped, while one written
        // in parentheses, as `| (Circle radius) ⇒` is, holds a group, which formatting keeps
        let in_a_row = !matches!(patterns.first(), Some(Pattern::Group(..)));
        match grouped(self.bindings, patterns).as_deref() {
            Some([single @ Pattern::Group(..)]) if in_a_row || self.mode == Mode::Convert => {
                self.pattern(single, Position::Delimited)
            }
            _ => Ok(spaced(
                patterns
                    .iter()
                    .map(|pattern| self.pattern(pattern, Position::Argument))
                    .collect::<Outcome<Vec<_>>>()?,
            )),
        }
    }

    /// The `|` clauses of a lambda, one string each.
    fn clauses(
        &self,
        clauses: &[Clause],
        span: Option<&Span>,
        indent: usize,
    ) -> Outcome<Vec<String>> {
        clauses
            .iter()
            .map(|clause| {
                Ok(format!(
                    "| {}{} ⇒ {}",
                    self.parameters(clause, span)?,
                    self.guard(clause, indent)?,
                    self.expression(&clause.body, Position::Clause, indent)?
                ))
            })
            .collect()
    }

    /// A block inside an expression, as one `where` for each binding.  Each binding sees the
    /// ones before it, so the first binding is the outermost `where`.  A binding that refers to
    /// a later one cannot be written this way.
    fn where_form(
        &self,
        fragments: &[Fragment],
        body: &Expression,
        span: Option<&Span>,
        indent: usize,
    ) -> Outcome<String> {
        let definitions = fragments
            .iter()
            .map(|fragment| match fragment {
                Fragment::Define { name, value, .. } => Ok((name, value)),
                _ => Err(unconvertible(
                    "a binding other than a definition inside an expression",
                    span,
                )),
            })
            .collect::<Outcome<Vec<_>>>()?;
        let forward = definitions.iter().enumerate().any(|(index, (_, value))| {
            definitions[index + 1..]
                .iter()
                .any(|(later, _)| mentions(value, &later.name))
        });
        if forward {
            return Err(unconvertible(
                "a block inside an expression whose bindings refer to later ones",
                span,
            ));
        }
        let body_position = Position::Operand(Neighbors {
            after: Some(WHERE),
            ..Neighbors::default()
        });
        definitions.iter().rev().try_fold(
            self.expression(body, body_position, indent)?,
            |inner, (name, value)| {
                Ok(format!(
                    "({inner} where {})",
                    self.inline_definition(name, value, indent)?
                ))
            },
        )
    }

    /// A definition on one line, as a `where` holds it.
    fn inline_definition(
        &self,
        name: &Identifier,
        value: &Expression,
        indent: usize,
    ) -> Outcome<String> {
        match without_empty_blocks(value) {
            Expression::Lambda { clauses, .. }
                if clauses.len() == 1 && clauses[0].guard.is_none() =>
            {
                let clause = &clauses[0];
                let left = spaced(
                    std::iter::once(Ok(name.name.to_string()))
                        .chain(
                            clause
                                .patterns
                                .iter()
                                .map(|pattern| self.pattern(pattern, Position::Argument)),
                        )
                        .collect::<Outcome<Vec<_>>>()?,
                );
                Ok(format!(
                    "{left} = {}",
                    self.expression(&clause.body, Position::Delimited, indent)?
                ))
            }
            other => Ok(format!(
                "{} = {}",
                name.name,
                self.expression(other, Position::Delimited, indent)?
            )),
        }
    }

    fn pattern(&self, pattern: &Pattern, position: Position) -> Outcome<String> {
        if let Some(elements) = list_patterns(pattern) {
            let elements = elements
                .into_iter()
                .map(|element| self.pattern(element, Position::Delimited))
                .collect::<Outcome<Vec<_>>>()?;
            return Ok(format!("[{}]", elements.join(", ")));
        }
        match pattern {
            Pattern::Name(name) => self.name(name),
            Pattern::Wildcard(_) => Ok("_".to_owned()),
            Pattern::Literal(literal, _) => Ok(literal.to_string()),
            Pattern::Group(items, span) => match items.split_first() {
                Some((Pattern::Name(head), [])) => self.name(head),
                Some((Pattern::Name(head), arguments)) => {
                    self.constructor_pattern(&self.written_spelling(head)?, arguments, position)
                }
                Some((single, [])) => self.pattern(single, position),
                _ => Err(unconvertible("this pattern group", span.as_ref())),
            },
            Pattern::Constructor(info, arguments, _) => {
                let head = match info.id {
                    ConstructorId::Kernel(KernelConstructor::Cons) => Symbol::from("_∷_"),
                    ConstructorId::Kernel(KernelConstructor::Nil) => Symbol::from("Nil"),
                    _ => info.name.clone(),
                };
                self.constructor_pattern(&head, arguments, position)
            }
            Pattern::Annotated(inner, annotation) => Ok(format!(
                "({} : {})",
                self.pattern(inner, Position::Delimited)?,
                self.type_syntax(annotation, Position::Line)?
            )),
            Pattern::As(name, _) => Err(unconvertible("an as-pattern", name.span.as_ref())),
            Pattern::Or(_, span) => Err(unconvertible("an or-pattern", span.as_ref())),
        }
    }

    /// A constructor applied to patterns, in mixfix form for an operator such as `_::_`.
    fn constructor_pattern(
        &self,
        head: &str,
        arguments: &[Pattern],
        position: Position,
    ) -> Outcome<String> {
        if arguments.is_empty() {
            return Ok(head.to_owned());
        }
        match self.fixity(head, arguments.len()) {
            Some((fixity, elements)) => {
                let strength = Strength::of(fixity);
                let neighbors = match position {
                    Position::Operand(neighbors) => neighbors,
                    _ => Neighbors::default(),
                };
                let needs = match position {
                    Position::Line | Position::Delimited | Position::Clause => head == "_,_",
                    Position::Argument => true,
                    Position::Operand(neighbors) => {
                        (head == "_,_" && !neighbors.in_tuple)
                            || !fits(&elements, strength, neighbors)
                    }
                };
                let inside = if needs {
                    Neighbors::default()
                } else {
                    neighbors
                };
                let operands = arguments
                    .iter()
                    .zip(hole_positions(&elements, strength, head, inside))
                    .map(|(argument, position)| self.pattern(argument, position))
                    .collect::<Outcome<Vec<_>>>()?;
                Ok(wrapped(mixfix(&elements, operands), needs))
            }
            None => {
                let arguments = arguments
                    .iter()
                    .map(|argument| self.pattern(argument, Position::Argument))
                    .collect::<Outcome<Vec<_>>>()?;
                Ok(wrapped(
                    spaced(std::iter::once(head.to_owned()).chain(arguments)),
                    position != Position::Line && position != Position::Delimited,
                ))
            }
        }
    }

    fn type_syntax(&self, syntax: &TypeSyntax, position: Position) -> Outcome<String> {
        match syntax {
            TypeSyntax::Name(name) => Ok(self.type_spelling(name).to_string()),
            TypeSyntax::Apply(head, arguments, _) => match &arguments[..] {
                [parameter, result] if is_arrow(head) => Ok(wrapped(
                    format!(
                        "{} → {}",
                        self.type_syntax(parameter, Position::Operand(Neighbors::default()))?,
                        self.type_syntax(result, Position::Line)?
                    ),
                    position != Position::Line,
                )),
                _ if self.type_operator(head, arguments.len()).is_some() => {
                    self.operator_type(head, arguments, position)
                }
                _ => {
                    let words = std::iter::once(self.type_syntax(head, Position::Argument))
                        .chain(
                            arguments
                                .iter()
                                .map(|argument| self.type_syntax(argument, Position::Argument)),
                        )
                        .collect::<Outcome<Vec<_>>>()?;
                    Ok(wrapped(spaced(words), position == Position::Argument))
                }
            },
            TypeSyntax::Record {
                fields, rest: None, ..
            } if fields.is_empty() => Ok("{}".to_owned()),
            TypeSyntax::Record {
                fields, rest: None, ..
            } => {
                let fields = fields
                    .iter()
                    .map(|(label, field)| {
                        Ok(format!(
                            "{} : {}",
                            label.name,
                            self.type_syntax(field, Position::Line)?
                        ))
                    })
                    .collect::<Outcome<Vec<_>>>()?;
                Ok(format!("{{ {} }}", fields.join(", ")))
            }
            TypeSyntax::Record { span, .. } => {
                Err(unconvertible("an open record type", span.as_ref()))
            }
        }
    }

    /// The spelling and fixity of a type operator applied to as many types as it has holes,
    /// such as the pair type `_,_`.
    fn type_operator(
        &self,
        head: &TypeSyntax,
        operands: usize,
    ) -> Option<(Symbol, &Fixity, Vec<MixfixElement>)> {
        match head {
            TypeSyntax::Name(name) => {
                let spelling = self.type_spelling(name);
                self.fixity(&spelling, operands)
                    .map(|(fixity, elements)| (spelling.clone(), fixity, elements))
            }
            _ => None,
        }
    }

    /// A type operator applied in its mixfix form, as `(a, List a)` is, with parentheses
    /// where its neighbors need them and always around a pair.
    fn operator_type(
        &self,
        head: &TypeSyntax,
        arguments: &[TypeSyntax],
        position: Position,
    ) -> Outcome<String> {
        let (spelling, fixity, elements) = self
            .type_operator(head, arguments.len())
            .ok_or_else(|| unconvertible("this type", None))?;
        let is_pair = &*spelling == "_,_";
        let strength = Strength::of(fixity);
        let neighbors = match position {
            Position::Operand(neighbors) => neighbors,
            _ => Neighbors::default(),
        };
        let needs = match position {
            Position::Line | Position::Delimited | Position::Clause => is_pair,
            Position::Argument => true,
            Position::Operand(neighbors) => {
                (is_pair && !neighbors.in_tuple) || !fits(&elements, strength, neighbors)
            }
        };
        let inside = if needs {
            Neighbors::default()
        } else {
            neighbors
        };
        let operands = arguments
            .iter()
            .zip(hole_positions(&elements, strength, &spelling, inside))
            .map(|(argument, position)| self.type_syntax(argument, position))
            .collect::<Outcome<Vec<_>>>()?;
        Ok(wrapped(mixfix(&elements, operands), needs))
    }
}

/// Whether a fragment opens the notation of one of the bundled surfaces, which a conversion
/// leaves out.
fn is_surface_switch(fragment: &Fragment) -> bool {
    matches!(fragment, Fragment::Step { form, module, span, .. }
        if &**form == "%open"
            && surface_step(Surface::Standard, module.as_ref(), Mode::Convert, span.as_ref())
                .is_some_and(|outcome| outcome.is_ok()))
}

/// A step in the standard surface's spelling.  Opening the Lisp notation is left out, since
/// the rest of the file is now written in this surface.
fn step(
    form: &str,
    syntax: &Syntax,
    opened: Option<&ModuleId>,
    span: Option<&Span>,
    mode: Mode,
) -> Outcome<Option<String>> {
    if form == "%open"
        && let Some(outcome) = surface_step(Surface::Standard, opened, mode, span)
    {
        return outcome.map(|()| None);
    }
    if mode == Mode::Convert && is_comment_rule(form, syntax) {
        return Ok(None);
    }
    let items = syntax.as_group().unwrap_or_default();
    match (form, items) {
        ("%open", [_, module]) => Ok(Some(format!("open {}", module_expression(module)))),
        ("%hide", [_, names @ ..])
            if !names.is_empty() && names.iter().all(|name| name.as_name().is_some()) =>
        {
            Ok(Some(spaced(
                std::iter::once("hide".to_owned()).chain(names.iter().map(raw)),
            )))
        }
        ("%fixity", [_, associativity, level, names @ ..]) => {
            let declaration = match associativity.as_name().map(|name| &**name) {
                Some("left") => "infix left",
                Some("right") => "infix right",
                Some("none") => "infix",
                Some("prefix") => "prefix",
                Some("postfix") => "postfix",
                _ => return Err(unconvertible("this fixity", span)),
            };
            Ok(Some(spaced(
                std::iter::once(format!("{declaration} {level}")).chain(names.iter().map(raw)),
            )))
        }
        ("%alias", [_, new, existing])
            if new.as_name().is_some() && existing.as_name().is_some() =>
        {
            Ok(Some(format!("alias {} {}", raw(new), raw(existing))))
        }
        ("%alias", [_, new, existing]) => {
            let header = match new.as_group() {
                Some(items) => spaced(items.iter().map(raw)),
                None => raw(new),
            };
            Ok(Some(format!(
                "type {header} = {}",
                raw_type(existing, Position::Line, mode)
            )))
        }
        _ => Err(unconvertible(&format!("the `{form}` line"), span)),
    }
}

/// A raw tree as the standard surface writes a module expression or a spelling.
fn raw(syntax: &Syntax) -> String {
    match &syntax.kind {
        SyntaxKind::Name(name) => name.to_string(),
        SyntaxKind::Group(items) => format!("({})", spaced(items.iter().map(raw))),
        _ => syntax.to_string(),
    }
}

/// The module an `open` names, with the kernel's `%import` spelled `import`, as the standard
/// prelude binds it.
fn module_expression(module: &Syntax) -> String {
    match module.as_group() {
        Some([head, path]) if head.is_name("%import") => format!("(import {})", raw(path)),
        Some([head, record, label]) if head.is_name("%field") => {
            format!("{}.{}", module_expression(record), raw(label))
        }
        _ => raw(module),
    }
}

/// The parts of a raw pair type, `(a, b)`, with a pair in its last part taken apart too, as
/// `,` is right associative.
fn raw_pair_parts(syntax: &Syntax) -> Vec<&Syntax> {
    match syntax.as_group() {
        Some([head, first, rest]) if head.is_name("_,_") => {
            std::iter::once(first).chain(raw_pair_parts(rest)).collect()
        }
        _ => vec![syntax],
    }
}

/// A raw tree read as a type, as the right side of a type alias holds it.  A conversion writes
/// the kernel's arrow, which the Lisp surface's `→` expands to, as `→` too, while formatting
/// keeps a `%arrow` written as such, as the prelude's definition of `_→_` is.
fn raw_type(syntax: &Syntax, position: Position, mode: Mode) -> String {
    match syntax.as_group() {
        // The kernel's arrow takes any number of types and nests to the right
        Some([head, types @ .., result])
            if (head.is_name("_→_") || head.is_name("→")) && types.len() == 1
                || head.is_name("%arrow") && !types.is_empty() && mode == Mode::Convert =>
        {
            wrapped(
                types
                    .iter()
                    .map(|parameter| {
                        raw_type(parameter, Position::Operand(Neighbors::default()), mode)
                    })
                    .chain([raw_type(result, Position::Line, mode)])
                    .collect::<Vec<_>>()
                    .join(" → "),
                position != Position::Line,
            )
        }
        Some([head, _, _]) if head.is_name("_,_") => format!(
            "({})",
            raw_pair_parts(syntax)
                .into_iter()
                .map(|part| raw_type(part, Position::Delimited, mode))
                .collect::<Vec<_>>()
                .join(", ")
        ),
        Some([head, fields @ ..]) if head.is_name("%record") => {
            let fields = fields
                .iter()
                .map(|field| match field.as_group() {
                    Some([label, annotation]) => {
                        format!(
                            "{} : {}",
                            raw(label),
                            raw_type(annotation, Position::Line, mode)
                        )
                    }
                    _ => raw(field),
                })
                .collect::<Vec<_>>();
            if fields.is_empty() {
                "{}".to_owned()
            } else {
                format!("{{ {} }}", fields.join(", "))
            }
        }
        Some([single]) if single.as_name().is_some_and(|name| !name.starts_with('%')) => {
            raw(single)
        }
        Some(items) if !items.is_empty() => wrapped(
            spaced(items.iter().enumerate().map(|(index, item)| {
                raw_type(
                    item,
                    if index == 0 {
                        Position::Line
                    } else {
                        Position::Argument
                    },
                    mode,
                )
            })),
            position == Position::Argument,
        ),
        _ => raw(syntax),
    }
}
