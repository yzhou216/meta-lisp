// SPDX-FileCopyrightText: 2026 Yiyu Zhou <yiyu@yiyuzhou.io>
//
// SPDX-License-Identifier: GPL-3.0-or-later

//! The Lisp surface printer.  Kernel terms become s-expressions in the forms of
//! `library/lisp/notation.mlisp`, laid out on one line when they fit.

use std::{collections::HashMap, sync::Arc};

use meta_lisp_diagnostics::{Diagnostic, Outcome, SourceFile, Span};
use meta_lisp_expander::{ExpandedModule, Expansion};
use meta_lisp_kernel::{
    BindingTable, Clause, ConstructorId, DataDeclaration, Expression, Fragment, Guard, Identifier,
    KernelConstructor, Literal, ModuleId, Pattern, Resolution, Target, TypeSyntax,
};
use meta_lisp_tree::{MixfixElement, NotationScope, Symbol, Syntax, SyntaxKind, text_literal};

use crate::{
    MacroParameter, Mode, Surface, Unit, WIDTH, binds_own_boolean, canonical,
    comments::{Comment, rendered, start_in, with_unplaced},
    cond, defined_rule, grouped, guard_condition, is_arrow, is_comment_rule, is_cond_fallthrough,
    list_patterns, local_open, macro_clause, macro_functions, macro_parameter,
    opaque::{
        Opaque, UsePiece, Written, fallback_text, notation_module, opaque_nodes, placeholder,
        replaced, use_pieces, within_rule_use,
    },
    operator, print_module, splice_index, starting_target, surface_step, target, unconvertible,
    unquoted, with_children, without_empty_blocks, written_as_value,
};

/// S-expression to lay out
#[derive(Clone)]
enum Sexp {
    Atom(String),
    List(Vec<Sexp>),
    Bracket(Vec<Sexp>),
    /// An item that starts at this offset of the module's source
    Located(usize, Box<Sexp>),
    /// An item followed by a comment at the end of its line
    Commented(Box<Sexp>, String),
}

fn atom(text: impl Into<String>) -> Sexp {
    Sexp::Atom(text.into())
}

fn list(items: impl IntoIterator<Item = Sexp>) -> Sexp {
    Sexp::List(items.into_iter().collect())
}

impl Sexp {
    /// The item without its place in the source and its comment.
    fn inner(&self) -> &Sexp {
        match self {
            Sexp::Located(_, inner) | Sexp::Commented(inner, _) => inner.inner(),
            other => other,
        }
    }

    fn atom_text(&self) -> Option<&str> {
        match self.inner() {
            Sexp::Atom(text) => Some(text),
            _ => None,
        }
    }

    /// Where the item starts in the source, when that is known.
    fn start(&self) -> Option<usize> {
        match self {
            Sexp::Located(start, _) => Some(*start),
            Sexp::Commented(inner, _) => inner.start(),
            _ => None,
        }
    }

    fn has_comment(&self) -> bool {
        match self {
            Sexp::Atom(_) => false,
            Sexp::List(items) | Sexp::Bracket(items) => items.iter().any(Sexp::has_comment),
            Sexp::Located(_, inner) => inner.has_comment(),
            Sexp::Commented(..) => true,
        }
    }

    fn flat(&self) -> String {
        let joined = |items: &[Sexp]| items.iter().map(Sexp::flat).collect::<Vec<_>>().join(" ");
        match self {
            Sexp::Atom(text) => text.clone(),
            Sexp::List(items) => format!("({})", joined(items)),
            Sexp::Bracket(items) => format!("[{}]", joined(items)),
            Sexp::Located(_, inner) => inner.flat(),
            Sexp::Commented(inner, comment) => format!("{} {MARKER}{comment}", inner.flat()),
        }
    }

    /// The expression on one line when it fits and holds no comment.  Otherwise its head
    /// stays on the first line, with the item after it when the head is a name and that item
    /// fits, and each further item goes on a line of its own, indented under the head.  The
    /// clauses of a form that holds nothing else each go on a line of their own.  A comment at
    /// the end of an item's line follows the item, and the next item starts a new line.
    fn layout(&self, indent: usize) -> String {
        match self {
            Sexp::Located(_, inner) => inner.layout(indent),
            Sexp::Commented(inner, comment) => {
                format!("{} {MARKER}{comment}", inner.layout(indent))
            }
            Sexp::List(items)
                if items.len() > 1
                    && (self.has_comment() || indent + self.flat().len() > WIDTH) =>
            {
                let inner = indent + 2;
                let fitting = match (items[0].atom_text(), &items[1..]) {
                    (Some(head), _) if CLAUSE_FORMS.contains(&head) => 1,
                    (Some(head), [second, _, ..])
                        if indent + head.len() + 2 + second.flat().len() <= WIDTH
                            && !second.inner().has_comment() =>
                    {
                        2
                    }
                    _ => 1,
                };
                // A comment ends the first line at the item it follows
                let leading = items
                    .iter()
                    .position(|item| matches!(item, Sexp::Commented(..)))
                    .map_or(fitting, |commented| fitting.min(commented + 1));
                let head = items[..leading]
                    .iter()
                    .map(|item| item.layout(indent + 1))
                    .collect::<Vec<_>>()
                    .join(" ");
                let rest = items[leading..]
                    .iter()
                    .map(|item| format!("\n{}{}", " ".repeat(inner), item.layout(inner)))
                    .collect::<String>();
                format!("({head}{rest})")
            }
            _ => self.flat(),
        }
    }

    /// The item with a comment at the end of a line placed after the item inside it that the
    /// comment follows, when another item comes after that one, or `None` when the comment
    /// comes after everything inside it.  A comment inside brackets, which hold patterns on one
    /// line, is not placed there.
    fn with_comment(&self, offset: usize, comment: &str) -> Option<Sexp> {
        match self {
            Sexp::Atom(_) | Sexp::Bracket(_) => None,
            Sexp::Located(start, inner) => inner
                .with_comment(offset, comment)
                .map(|placed| Sexp::Located(*start, Box::new(placed))),
            Sexp::Commented(inner, existing) => inner
                .with_comment(offset, comment)
                .map(|placed| Sexp::Commented(Box::new(placed), existing.clone())),
            Sexp::List(items) => {
                let before = items
                    .iter()
                    .rposition(|item| item.start().is_some_and(|start| start < offset))?;
                let replaced = |item: Sexp| {
                    Sexp::List(
                        items[..before]
                            .iter()
                            .cloned()
                            .chain([item])
                            .chain(items[before + 1..].iter().cloned())
                            .collect(),
                    )
                };
                match items[before].with_comment(offset, comment) {
                    Some(placed) => Some(replaced(placed)),
                    None if before + 1 < items.len()
                        && !matches!(items[before], Sexp::Commented(..)) =>
                    {
                        Some(replaced(Sexp::Commented(
                            Box::new(items[before].clone()),
                            comment.to_owned(),
                        )))
                    }
                    None => None,
                }
            }
        }
    }
}

/// An item with the comments at the ends of lines inside it placed after the items they
/// follow, and the comments that it could not place.
fn with_comments(sexp: Sexp, comments: &[Comment]) -> (Sexp, Vec<Comment>) {
    comments
        .iter()
        .fold((sexp, Vec::new()), |(sexp, unplaced), comment| {
            let placed = (!comment.own_line && !comment.body.contains('\n'))
                .then(|| sexp.with_comment(comment.start, comment.body.trim_end()))
                .flatten();
            match placed {
                Some(placed) => (placed, unplaced),
                None => (
                    sexp,
                    unplaced.into_iter().chain([comment.clone()]).collect(),
                ),
            }
        })
}

/// Spellings that the Lisp layer gives constructors with aliases, so that a pattern variable
/// spelled so would read as the constructor
const CONSTRUCTOR_ALIASES: &[&str] = &["otherwise", "pair", "Cons"];

/// The variables that a pattern binds: each name in it that is not a constructor.
fn variables(bindings: &BindingTable, pattern: &Pattern) -> Vec<Identifier> {
    match pattern {
        Pattern::Name(name) => match target(bindings, name) {
            Some(Target::Constructor(_)) => Vec::new(),
            _ => vec![name.clone()],
        },
        Pattern::Group(items, _) | Pattern::Or(items, _) | Pattern::Constructor(_, items, _) => {
            items
                .iter()
                .flat_map(|item| variables(bindings, item))
                .collect()
        }
        Pattern::As(name, inner) => std::iter::once(name.clone())
            .chain(variables(bindings, inner))
            .collect(),
        Pattern::Annotated(inner, _) => variables(bindings, inner),
        Pattern::Wildcard(_) | Pattern::Literal(..) => Vec::new(),
    }
}

/// Whether a pattern has a name of this spelling, as a variable or a constructor.
fn has_name(pattern: &Pattern, spelling: &Symbol) -> bool {
    match pattern {
        Pattern::Name(name) => &name.name == spelling,
        Pattern::Group(items, _) | Pattern::Or(items, _) | Pattern::Constructor(_, items, _) => {
            items.iter().any(|item| has_name(item, spelling))
        }
        Pattern::As(name, inner) => &name.name == spelling || has_name(inner, spelling),
        Pattern::Annotated(inner, _) => has_name(inner, spelling),
        Pattern::Wildcard(_) | Pattern::Literal(..) => false,
    }
}

/// A pattern with a variable spelled anew.
fn renamed_pattern(pattern: &Pattern, variable: &Identifier, fresh: &Symbol) -> Pattern {
    let each = |items: &[Pattern]| {
        items
            .iter()
            .map(|item| renamed_pattern(item, variable, fresh))
            .collect::<Arc<[_]>>()
    };
    let renamed = |name: &Identifier| {
        if name.name == variable.name && name.scopes == variable.scopes {
            Identifier {
                name: fresh.clone(),
                ..name.clone()
            }
        } else {
            name.clone()
        }
    };
    match pattern {
        Pattern::Name(name) => Pattern::Name(renamed(name)),
        Pattern::Group(items, span) => Pattern::Group(each(items), span.clone()),
        Pattern::Or(items, span) => Pattern::Or(each(items), span.clone()),
        Pattern::Constructor(info, items, span) => {
            Pattern::Constructor(info.clone(), each(items), span.clone())
        }
        Pattern::As(name, inner) => Pattern::As(
            renamed(name),
            Arc::new(renamed_pattern(inner, variable, fresh)),
        ),
        Pattern::Annotated(inner, annotation) => Pattern::Annotated(
            Arc::new(renamed_pattern(inner, variable, fresh)),
            annotation.clone(),
        ),
        Pattern::Wildcard(_) | Pattern::Literal(..) => pattern.clone(),
    }
}

/// An expression with each use of a variable spelled anew: each name of its spelling whose
/// scopes include the variable's, up to a clause or a block that binds the spelling again.
fn substituted(expression: &Expression, variable: &Identifier, fresh: &Symbol) -> Expression {
    let rebinds = |fragments: &[Fragment]| {
        fragments.iter().any(|fragment| {
            matches!(fragment, Fragment::Define { name, .. } if name.name == variable.name)
        })
    };
    match expression {
        Expression::Name(name)
            if name.name == variable.name && variable.scopes.is_subset_of(&name.scopes) =>
        {
            Expression::Name(Identifier {
                name: fresh.clone(),
                ..name.clone()
            })
        }
        Expression::Lambda { clauses, span } => Expression::Lambda {
            clauses: clauses
                .iter()
                .map(|clause| {
                    if clause
                        .patterns
                        .iter()
                        .any(|pattern| has_name(pattern, &variable.name))
                    {
                        clause.clone()
                    } else {
                        Clause {
                            guard: clause.guard.as_ref().map(|guard| Guard {
                                expression: substituted(&guard.expression, variable, fresh),
                                pattern: guard.pattern.clone(),
                            }),
                            body: substituted(&clause.body, variable, fresh),
                            ..clause.clone()
                        }
                    }
                })
                .collect(),
            span: span.clone(),
        },
        Expression::Let { fragments, .. } if rebinds(fragments) => expression.clone(),
        other => with_children(other, &|child| substituted(child, variable, fresh)),
    }
}

/// Atoms that start an expression form of the Lisp layer, which a group in a tree cannot start
/// with, since a tree stands where an expression does
const EXPRESSION_FORMS: &[&str] = &[
    "lambda",
    "match-lambda",
    "match",
    "cond",
    "let",
    "list",
    "record",
    "update",
    "annotate",
    "quote",
    "unquote",
    "unquoteSplice",
];

/// Names that the Lisp layer reads as a quotation of the item after them, wherever they are
const QUOTATIONS: &[&str] = &["quote", "unquote", "unquoteSplice"];

/// Forms of the Lisp layer that hold only clauses after their head
const CLAUSE_FORMS: &[&str] = &["cond", "match-lambda"];

/// Names that the Lisp layer binds with an alias, because its first-part rule cannot settle
/// the operators and constructors they stand for
const LAYER_ALIASES: &[&str] = &["-", "negate", "pair", "Cons"];

/// The operators the Lisp layer writes as variadic macros, and the macros' names.  A call of
/// one folds left, so `(+ a b c)` is `(_+_ (_+_ a b) c)`.
const VARIADIC: &[(&str, &str)] = &[
    ("_+_", "+"),
    ("_*_", "*"),
    ("_⧺_", "⧺"),
    ("_∧_", "and"),
    ("_∨_", "or"),
];

/// Atoms that start a form of the Lisp layer
const FORMS: &[&str] = &[
    "define",
    "signature",
    "lambda",
    "match-lambda",
    "match",
    "cond",
    "let",
    "list",
    "record",
    "update",
    "annotate",
    "as",
    "or",
    "when",
    "type",
    "type-alias",
    "infix",
    "prefix",
    "postfix",
    "open",
    "alias",
];

/// Whether the Lisp layer's alias of a mixfix name means what the name means at an identifier.
/// The layer binds the alias to what the name means in the scope that a module starts in, so
/// it means the same wherever the name has kept that meaning.  `Cons` is the kernel's list
/// constructor even in a module that starts without the prelude, which the conversion of a
/// kernel program writes it for.
fn layer_alias_means(
    bindings: &BindingTable,
    spelling: &Symbol,
    identifier: &Identifier,
    meaning: &Target,
) -> bool {
    let at = Identifier::new(spelling.clone(), identifier.scopes.clone(), None);
    starting_target(bindings, &at).as_ref() == Some(meaning)
        || matches!(
            meaning,
            Target::Constructor(info) if info.id == ConstructorId::Kernel(KernelConstructor::Cons)
        )
}

/// How the Lisp surface spells a mixfix name: by its first part, as the Lisp layer's
/// first-part rule reads it, except the names the layer settles with an alias.
fn lisp_spelling(spelling: &str) -> String {
    match spelling {
        "-_" => "negate".to_owned(),
        "_-_" => "-".to_owned(),
        "_,_" => "pair".to_owned(),
        "_∷_" => "Cons".to_owned(),
        _ => operator(spelling)
            .and_then(|elements| {
                elements.iter().find_map(|element| match element {
                    MixfixElement::Part(part) => Some(part.to_string()),
                    MixfixElement::Hole => None,
                })
            })
            .unwrap_or_else(|| spelling.to_owned()),
    }
}

fn literal(literal: &Literal) -> Sexp {
    atom(literal.to_string())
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

/// Marker of the Lisp surface's line comments
const MARKER: &str = ";";

#[derive(Clone)]
struct Printer<'module> {
    bindings: &'module BindingTable,
    /// Source of the module, where its spans point
    source: &'module SourceFile,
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

/// Prints a module.  A comment at the end of a line inside a top-level item stays after the item
/// it follows.  The other comments inside the item go just before it, except a single comment
/// at the end of its last line, which stays at the end of the item.
pub(crate) fn module(module: &ExpandedModule, mode: Mode) -> Outcome<String> {
    // Formatting keeps the program's calls and rule uses as written
    let opaque = match mode {
        Mode::Convert => opaque_nodes(module),
        Mode::Format => Vec::new(),
    };
    let macros = macro_functions(module, &opaque);
    let printer = Printer {
        macros: &macros,
        bindings: &module.exports.bindings,
        source: &module.source,
        mode,
        own_boolean: binds_own_boolean(module),
        in_kernel: mode == Mode::Convert && module.starts_in_kernel(),
        module,
        opaque: &opaque,
    };
    print_module(
        module,
        Surface::Lisp,
        mode,
        &opaque,
        printer,
        |printer, _| printer.clone(),
        |printer, unit, comments| {
            let sexp = match (unit, printer.mode) {
                (Unit::Call(expansion), _) => Some(printer.call(expansion)?),
                (Unit::Fragment(fragment), Mode::Format) => printer.fragment(fragment)?,
                (Unit::Fragment(fragment), Mode::Convert) => {
                    printer.fragment(&printer.fragment_with_free_variables(fragment))?
                }
                (Unit::Body(body), Mode::Format) => Some(printer.expression(body)?),
                (Unit::Body(body), Mode::Convert) => {
                    Some(printer.expression(&printer.with_free_variables(body))?)
                }
            };
            Ok(match sexp {
                Some(sexp) => {
                    let (sexp, unplaced) = with_comments(sexp, comments);
                    Some(with_unplaced(sexp.layout(0), &unplaced, 0, MARKER))
                }
                None if comments.is_empty() => None,
                None => Some(
                    comments
                        .iter()
                        .flat_map(|comment| rendered(comment, MARKER))
                        .collect::<Vec<_>>()
                        .join("\n"),
                ),
            })
        },
    )
}

impl Printer<'_> {
    /// A name in the Lisp spelling of what it refers to.  The short spelling of an operator,
    /// such as `+` for `_+_`, is kept only where it cannot mean anything else: where it is
    /// bound to the operator itself, or unbound and settled by the first-part rule or by one of
    /// the Lisp layer's aliases.  Elsewhere, as where a program defines its own `pair`, or
    /// `Float`'s `_-_` is open where the layer's `-` names the integers' one, the operator keeps
    /// its mixfix name.  Formatting keeps each name as written, since the aliases of the
    /// surface it was written in, such as `otherwise`, are in scope there.
    fn name(&self, identifier: &Identifier) -> Sexp {
        if self.mode == Mode::Format {
            return atom(&*identifier.name);
        }
        let spelling = canonical(self.bindings, identifier);
        let short = lisp_spelling(&spelling);
        // Outside the head of a call, a macro's name has no value
        let macro_name = VARIADIC.iter().any(|(_, name)| *name == short);
        if *short == *spelling || macro_name {
            return atom(if macro_name {
                spelling.to_string()
            } else {
                short
            });
        }
        let meaning = target(
            self.bindings,
            &Identifier::new(spelling.clone(), identifier.scopes.clone(), None),
        );
        let at = Identifier::new(short.as_str(), identifier.scopes.clone(), None);
        let settled = match self.bindings.resolve(&at) {
            Resolution::Found(binding) => Some(&binding.target) == meaning.as_ref(),
            Resolution::Ambiguous(_) => false,
            Resolution::Unbound => {
                (LAYER_ALIASES.contains(&short.as_str())
                    && meaning.as_ref().is_some_and(|meaning| {
                        layer_alias_means(self.bindings, &spelling, identifier, meaning)
                    }))
                    || matches!(
                        self.bindings.resolve_by_first_part(&at),
                        Resolution::Found(binding) if Some(&binding.target) == meaning.as_ref()
                    )
            }
        };
        atom(if settled { short } else { spelling.to_string() })
    }

    /// The variadic macro and its operands for an operator the layer writes as one, applied to
    /// two operands: `(+ a b c)` for `(a + b) + c`, folding the operator's left operands in.
    /// When formatting, only an operator written by its whole mixfix name, as the macros write
    /// it, becomes the macro; one written by its first part, as `(∨ a b)` is in the Lisp
    /// surface, stays as written, since the macro would expand to another term.  A conversion
    /// spells every name by what it means, so an alias of the operator, such as one that
    /// `alias plus _+_` binds, becomes the macro too, as the conversion back writes it.
    fn variadic<'term>(
        &self,
        function: &Expression,
        arguments: &'term [Expression],
    ) -> Option<(&'static str, Vec<&'term Expression>)> {
        let Expression::Name(name) = function else {
            return None;
        };
        let spelling = canonical(self.bindings, name);
        if name.name != spelling && self.mode == Mode::Format {
            return None;
        }
        let (_, macro_name) = VARIADIC.iter().find(|(full, _)| **full == *spelling)?;
        let [first, second] = arguments else {
            return None;
        };
        Some((
            macro_name,
            self.left_operands(&spelling, first)
                .into_iter()
                .chain([second])
                .collect(),
        ))
    }

    /// The operands of a chain of one operator nested to the left, as `(a + b) + c` is.
    fn left_operands<'term>(
        &self,
        spelling: &str,
        operand: &'term Expression,
    ) -> Vec<&'term Expression> {
        match without_empty_blocks(operand) {
            Expression::Apply {
                function,
                arguments,
                ..
            } => match (&**function, &arguments[..]) {
                (Expression::Name(name), [first, second])
                    if *canonical(self.bindings, name) == *spelling =>
                {
                    self.left_operands(spelling, first)
                        .into_iter()
                        .chain([second])
                        .collect()
                }
                _ => vec![operand],
            },
            _ => vec![operand],
        }
    }

    /// A group led by an atom, which must not be one of the Lisp layer's forms, since the layer
    /// would read the group as that form.
    fn led_by(&self, head: Sexp, rest: Vec<Sexp>, span: Option<&Span>) -> Outcome<Sexp> {
        match head.atom_text() {
            Some(text) if FORMS.contains(&text) => Err(unconvertible(
                &format!(
                    "an application of a value named `{text}`, which the Lisp surface reads as its own form"
                ),
                span,
            )),
            _ => Ok(list(std::iter::once(head).chain(rest))),
        }
    }

    fn guard(&self, clause: &Clause) -> Outcome<Option<Sexp>> {
        match &clause.guard {
            None => Ok(None),
            Some(guard) if matches!(&guard.pattern, Pattern::Name(name) if &*name.name == "True") => {
                Ok(Some(list([
                    atom("when"),
                    self.expression(&guard.expression)?,
                ])))
            }
            Some(guard) => match guard_condition(self.bindings, self.own_boolean, guard) {
                Some(condition) => Ok(Some(list([atom("when"), self.expression(&condition)?]))),
                None => Err(unconvertible(
                    "a guard that matches a pattern which binds a name",
                    clause.span.as_ref(),
                )),
            },
        }
    }

    /// The patterns of a clause.  A conversion groups each constructor with the patterns of
    /// its fields, as in `(Circle radius)`, which reads as the same clause.
    fn patterns(&self, clause: &Clause) -> Outcome<Vec<Sexp>> {
        let grouped = (self.mode == Mode::Convert)
            .then(|| grouped(self.bindings, &clause.patterns))
            .flatten()
            .unwrap_or_else(|| clause.patterns.to_vec());
        grouped
            .iter()
            .map(|pattern| self.pattern(pattern))
            .collect()
    }

    /// A binding with each pattern variable that the Lisp surface would read as a constructor
    /// renamed, as `with_free_variables` does for an expression.
    fn fragment_with_free_variables(&self, fragment: &Fragment) -> Fragment {
        match fragment {
            Fragment::Define { name, value, span } => Fragment::Define {
                name: name.clone(),
                value: self.with_free_variables(value),
                span: span.clone(),
            },
            other => other.clone(),
        }
    }

    /// An expression with each pattern variable spelled as one of the Lisp layer's aliases of
    /// a constructor, such as `otherwise`, renamed together with its uses, since the Lisp
    /// surface would read it as the constructor.  The new name adds the smallest number that
    /// no name of the module has, as in `otherwise1`, which is how the surfaces document
    /// renames clashing locals.
    fn with_free_variables(&self, expression: &Expression) -> Expression {
        let renamed = match expression {
            Expression::Lambda { clauses, span } => Expression::Lambda {
                clauses: clauses
                    .iter()
                    .map(|clause| self.clause_with_free_variables(clause))
                    .collect(),
                span: span.clone(),
            },
            other => other.clone(),
        };
        with_children(&renamed, &|child| self.with_free_variables(child))
    }

    fn clause_with_free_variables(&self, clause: &Clause) -> Clause {
        let clashing = clause
            .patterns
            .iter()
            .flat_map(|pattern| variables(self.bindings, pattern))
            .filter(|variable| CONSTRUCTOR_ALIASES.contains(&&*variable.name))
            .collect::<Vec<_>>();
        clashing
            .into_iter()
            .fold(clause.clone(), |clause, variable| {
                let fresh = self.fresh(&variable.name);
                Clause {
                    patterns: clause
                        .patterns
                        .iter()
                        .map(|pattern| renamed_pattern(pattern, &variable, &fresh))
                        .collect(),
                    guard: clause.guard.as_ref().map(|guard| Guard {
                        expression: substituted(&guard.expression, &variable, &fresh),
                        pattern: guard.pattern.clone(),
                    }),
                    body: substituted(&clause.body, &variable, &fresh),
                    ..clause
                }
            })
    }

    /// A spelling followed by the smallest number that gives a name the module does not use.
    fn fresh(&self, spelling: &str) -> Symbol {
        let used = |candidate: &str| {
            self.source.text().contains(candidate)
                || self.bindings.value_names().any(|name| &**name == candidate)
        };
        (1..)
            .map(|number| format!("{spelling}{number}"))
            .find(|candidate| !used(candidate))
            .map(Symbol::from)
            .expect("some number gives a free name")
    }

    /// A top-level binding, or nothing for a step that only the source surface needs.
    fn fragment(&self, fragment: &Fragment) -> Outcome<Option<Sexp>> {
        match fragment {
            Fragment::Define { name, value, span } => self
                .definition(name, value, start_in(self.source, span.as_ref()))
                .map(Some),
            Fragment::Signature {
                name, annotation, ..
            } => Ok(Some(list([
                atom("signature"),
                atom(&*name.name),
                self.type_syntax(annotation)?,
            ]))),
            Fragment::Data(data) => self.data(data).map(Some),
            Fragment::Module { name, path, .. } => Ok(Some(list([
                atom("define"),
                atom(&*name.name),
                list([atom("import"), atom(text_literal(path))]),
            ]))),
            Fragment::Step {
                form, syntax, span, ..
            } if &**form == "%macro" && self.mode == Mode::Convert => {
                self.macro_definition(syntax, span.as_ref()).map(Some)
            }
            Fragment::Step {
                form,
                syntax,
                notation,
                ..
            } if &**form == "%syntax" && self.mode == Mode::Convert => {
                self.syntax_rule(syntax, notation).map(Some)
            }
            Fragment::Step {
                form,
                syntax,
                module,
                span,
                ..
            } => step(form, syntax, module.as_ref(), span.as_ref(), self.mode),
        }
    }

    /// A macro definition, `(macro (name tree (context site) (rest trees)) body)`, from the
    /// function that the expander binds to a hidden name.
    fn macro_definition(&self, syntax: &Syntax, span: Option<&Span>) -> Outcome<Sexp> {
        let (name, clause) = macro_clause(self.macros, syntax, span)?;
        let parameters = clause
            .patterns
            .iter()
            .map(|pattern| match macro_parameter(pattern) {
                Some(MacroParameter::Tree(parameter)) => Ok(atom(&*parameter.name)),
                Some(MacroParameter::Context(parameter)) => {
                    Ok(list([atom("context"), atom(&*parameter.name)]))
                }
                Some(MacroParameter::Rest(parameter)) => {
                    Ok(list([atom("rest"), atom(&*parameter.name)]))
                }
                None => Err(unconvertible("a macro parameter that is not a name", span)),
            })
            .collect::<Outcome<Vec<_>>>()?;
        Ok(list([
            atom("macro"),
            list(std::iter::once(atom(&*name)).chain(parameters)),
            self.expression(&self.with_free_variables(&clause.body))?,
        ]))
    }

    /// A tree written so that the Lisp surface reads the same tree, as a quotation and the
    /// arguments of a macro call need it: a name or a literal as it is, a list as `list`, a
    /// projection with `.`, any other group in parentheses, and a placeholder of a quotation as
    /// `unquote` or `unquoteSplice` of the expression whose value fills it.  A name that the
    /// Lisp surface reads as several tokens or as a quotation, a group that it reads as one of
    /// its expression forms, and a kernel form that a rule of the source surface built, which
    /// the target's scope does not bind, are refused.
    fn tree(&self, tree: &Syntax, splices: &[Expression], span: Option<&Span>) -> Outcome<Sexp> {
        if let Some(spliced) = splice_index(tree).and_then(|index| splices.get(index)) {
            let (expression, spliced_list) = unquoted(spliced);
            return Ok(list([
                atom(if spliced_list {
                    "unquoteSplice"
                } else {
                    "unquote"
                }),
                self.expression(expression)?,
            ]));
        }
        let refused = |what: &str| Err(unconvertible(what, span));
        let item = |tree: &Syntax| self.tree(tree, splices, span);
        match &tree.kind {
            SyntaxKind::Name(name) if name.starts_with('%') => {
                refused("a kernel form in a tree, which a rule of the source surface wrote")
            }
            SyntaxKind::Name(name)
                if name.chars().any(|character| {
                    character.is_whitespace() || "'\",.;()[]".contains(character)
                }) =>
            {
                refused(&format!(
                    "the name `{name}` in a tree, which the Lisp surface reads as several tokens"
                ))
            }
            SyntaxKind::Name(name) if QUOTATIONS.contains(&&**name) => refused(&format!(
                "the name `{name}` in a tree, which the Lisp surface reads as a quotation"
            )),
            SyntaxKind::Name(name) => Ok(atom(&**name)),
            SyntaxKind::Integer(_) | SyntaxKind::Float(_) | SyntaxKind::Text(_) => {
                Ok(atom(tree.to_string()))
            }
            SyntaxKind::Group(_) => match tree.as_group().unwrap_or_default() {
                [head, elements @ ..] if head.is_name("%list") => Ok(list(
                    std::iter::once(Ok(atom("list")))
                        .chain(elements.iter().map(item))
                        .collect::<Outcome<Vec<_>>>()?,
                )),
                [head, record, label] if head.is_name("%field") && label.as_name().is_some() => {
                    Ok(atom(format!(
                        "{}.{}",
                        item(record)?.flat(),
                        label
                            .as_name()
                            .map(|name| name.to_string())
                            .unwrap_or_default()
                    )))
                }
                [head, ..]
                    if head
                        .as_name()
                        .is_some_and(|head| EXPRESSION_FORMS.contains(&&**head)) =>
                {
                    refused(&format!(
                        "a group led by `{}` in a tree, which the Lisp surface reads as its form",
                        head.as_name()
                            .map(|name| name.to_string())
                            .unwrap_or_default()
                    ))
                }
                items => Ok(list(items.iter().map(item).collect::<Outcome<Vec<_>>>()?)),
            },
            SyntaxKind::Block(_) => refused("a block in a tree"),
        }
    }

    /// A call of one of the program's macros, `(head argument ...)`, each part a tree.
    fn call(&self, expansion: &Expansion) -> Outcome<Sexp> {
        let span = Some(&expansion.call);
        Ok(list(
            std::iter::once(&expansion.head)
                .chain(&expansion.arguments)
                .map(|tree| self.tree(tree, &[], span))
                .collect::<Outcome<Vec<_>>>()?,
        ))
    }

    /// A call or a use that a placeholder stands for, as the Lisp surface writes it: a call as
    /// its head and its arguments, each a tree, and a use as its rule's pieces in parentheses,
    /// each hole the term the template put it in.  What the Lisp surface cannot write that way
    /// stays as the source surface wrote it, in a local open of that surface's notation.
    fn written(&self, node: &Opaque) -> Outcome<Sexp> {
        let span = Some(node.span());
        let printed = match node.written {
            Written::Call(_) if within_rule_use(self.module, node.span()) => Err(unconvertible(
                "a macro call whose arguments use a syntax rule of the program",
                span,
            )),
            Written::Call(expansion) => self.call(expansion),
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
                            UsePiece::Literal(text) => Ok(atom(&*text)),
                            UsePiece::Hole(term) => self.expression(
                                &self.with_free_variables(&replaced(&term, self.opaque)),
                            ),
                        })
                        .collect::<Outcome<Vec<_>>>()
                        .map(list),
                    None => Err(unconvertible(
                        "a use of a syntax rule whose template the printer cannot read backward",
                        span,
                    )),
                };
            }
        };
        printed.or_else(|refusal| self.fallback(span, refusal))
    }

    /// A call that the Lisp surface cannot write as a head and trees, as the source surface
    /// wrote it, inside a local open of that surface's notation, as the fallback of the surfaces
    /// document keeps conversion total, or as it is when the Lisp surface read it, as it does
    /// inside such a local open, in the parentheses that the span of a group leaves out.  The
    /// text must be one line without comments, or else the refusal stands.
    fn fallback(&self, span: Option<&Span>, refusal: Box<Diagnostic>) -> Outcome<Sexp> {
        match span.and_then(|span| fallback_text(self.module, span)) {
            Some((Surface::Lisp, text)) => Ok(atom(format!("({text})"))),
            Some((surface, text)) => Ok(atom(format!("{}.({text})", notation_module(surface)))),
            None => Err(refusal),
        }
    }

    /// A syntax rule of the program, `(syntax category (piece ...) template)`, with each piece as
    /// written, since the kernel reads pieces by their spelling in every surface, and the
    /// template as a tree that the Lisp surface reads the same.  The Lisp layer's rule takes no
    /// level.
    fn syntax_rule(&self, syntax: &Syntax, notation: &NotationScope) -> Outcome<Sexp> {
        let span = syntax.span.as_ref();
        let (category, pieces) = match syntax.as_group().unwrap_or_default() {
            [_, category, pieces, _] => (category, pieces),
            [_, _, _, _, _] => return Err(unconvertible("a syntax rule with a level", span)),
            _ => return Err(unconvertible("this syntax rule", span)),
        };
        let template = defined_rule(notation, span)
            .map(|rule| rule.template.clone())
            .ok_or_else(|| unconvertible("this syntax rule", span))?;
        Ok(list([
            atom("syntax"),
            raw(category),
            raw(pieces),
            self.tree(&template, &[], span)?,
        ]))
    }

    fn definition(
        &self,
        name: &Identifier,
        value: &Expression,
        start: Option<usize>,
    ) -> Outcome<Sexp> {
        let spelled = self.located(name.span.as_ref(), atom(&*name.name));
        let value = without_empty_blocks(value);
        let as_value = matches!(value, Expression::Lambda { .. })
            && !self.in_kernel
            && written_as_value(self.source, start, value);
        match value {
            // A lambda without an expression form, as one of several clauses and several
            // parameters is, is written by clauses instead
            Expression::Lambda { .. } if as_value && self.expression(value).is_ok() => {
                Ok(list([atom("define"), spelled, self.expression(value)?]))
            }
            Expression::Lambda { clauses, .. }
                if clauses.len() == 1 && clauses[0].guard.is_none() =>
            {
                let clause = &clauses[0];
                let header = self.located(
                    name.span.as_ref(),
                    list(std::iter::once(spelled).chain(self.patterns(clause)?)),
                );
                Ok(list([
                    atom("define"),
                    header,
                    self.expression(&clause.body)?,
                ]))
            }
            Expression::Lambda { clauses, .. } => {
                let clauses = clauses
                    .iter()
                    .map(|clause| {
                        Ok(self.located(
                            clause.span.as_ref(),
                            list(
                                std::iter::once(Sexp::Bracket(self.patterns(clause)?))
                                    .chain(self.guard(clause)?)
                                    .chain([self.expression(&clause.body)?]),
                            ),
                        ))
                    })
                    .collect::<Outcome<Vec<_>>>()?;
                Ok(list([atom("define"), spelled].into_iter().chain(clauses)))
            }
            other => Ok(list([atom("define"), spelled, self.expression(other)?])),
        }
    }

    fn data(&self, data: &DataDeclaration) -> Outcome<Sexp> {
        let header = if data.parameters.is_empty() {
            self.located(data.name.span.as_ref(), atom(&*data.name.name))
        } else {
            list(
                std::iter::once(atom(&*data.name.name)).chain(
                    data.parameters
                        .iter()
                        .map(|parameter| atom(&*parameter.name)),
                ),
            )
        };
        let constructors = data
            .constructors
            .iter()
            .map(|constructor| {
                let located = |sexp| self.located(constructor.name.span.as_ref(), sexp);
                if constructor.fields.is_empty() {
                    Ok(located(atom(&*constructor.name.name)))
                } else {
                    Ok(located(list(
                        std::iter::once(Ok(atom(&*constructor.name.name)))
                            .chain(
                                constructor
                                    .fields
                                    .iter()
                                    .map(|field| self.type_syntax(field)),
                            )
                            .collect::<Outcome<Vec<_>>>()?,
                    )))
                }
            })
            .collect::<Outcome<Vec<_>>>()?;
        Ok(list([atom("type"), header].into_iter().chain(constructors)))
    }

    /// An item with the place in the source where it starts, when that place is in this file.
    fn located(&self, span: Option<&Span>, sexp: Sexp) -> Sexp {
        match start_in(self.source, span) {
            Some(start) => Sexp::Located(start, Box::new(sexp)),
            None => sexp,
        }
    }

    fn expression(&self, expression: &Expression) -> Outcome<Sexp> {
        self.unlocated_expression(expression)
            .map(|sexp| self.located(expression.span(), sexp))
    }

    fn unlocated_expression(&self, expression: &Expression) -> Outcome<Sexp> {
        if let Some(elements) = list_elements(expression) {
            return Ok(list(
                std::iter::once(Ok(atom("list")))
                    .chain(elements.into_iter().map(|element| self.expression(element)))
                    .collect::<Outcome<Vec<_>>>()?,
            ));
        }
        match without_empty_blocks(expression) {
            Expression::Name(name) => match placeholder(name, self.opaque) {
                Some(node) => self.written(node),
                None => Ok(self.name(name)),
            },
            Expression::Literal(value, _) => Ok(literal(value)),
            Expression::Apply {
                function,
                arguments,
                span,
            } => match (
                cond(self.source, function, arguments, span.as_ref()),
                // A conversion writes an `if` chain of several conditions as a `cond`, while
                // formatting keeps each `if`, since a `cond` expands to other kernel terms
                (self.mode == Mode::Convert)
                    .then(|| self.if_chain(expression))
                    .flatten()
                    .filter(|(branches, _)| branches.len() > 1),
            ) {
                (Some(cond), _) => self.cond_form(&cond.clauses, None),
                (None, Some((branches, otherwise))) => self.cond_form(
                    &branches,
                    Some(otherwise)
                        .filter(|otherwise| !is_cond_fallthrough(without_empty_blocks(otherwise))),
                ),
                (None, None) => self.application(function, arguments, span.as_ref()),
            },
            Expression::Lambda { clauses, span } => self.lambda(clauses, span.as_ref()),
            Expression::Let {
                fragments, body, ..
            } if local_open(fragments).is_some() => Ok(atom(format!(
                "{}.{}",
                local_open(fragments)
                    .map(|module| module_expression(module).flat())
                    .unwrap_or_default(),
                match self.expression(body)? {
                    sexp if matches!(sexp.inner(), Sexp::List(_)) => sexp.flat(),
                    other => format!("({})", other.flat()),
                }
            ))),
            Expression::Let {
                fragments,
                body,
                span,
            } => {
                // A switch of surfaces is left out, as it is at the top level
                let printed = fragments.iter().filter(|fragment| {
                    !matches!(fragment, Fragment::Step { form, module, span, .. }
                        if &**form == "%open"
                            && surface_step(Surface::Lisp, module.as_ref(), self.mode, span.as_ref())
                                .is_some_and(|outcome| outcome.is_ok()))
                });
                let bindings = printed
                    .map(|fragment| match fragment {
                        Fragment::Define { name, value, .. } => {
                            Ok(list([atom(&*name.name), self.expression(value)?]))
                        }
                        _ => Err(unconvertible(
                            "a local binding other than a definition",
                            span.as_ref(),
                        )),
                    })
                    .collect::<Outcome<Vec<_>>>()?;
                if bindings.is_empty() {
                    self.expression(body)
                } else {
                    Ok(list([atom("let"), list(bindings), self.expression(body)?]))
                }
            }
            Expression::Record { fields, .. } => Ok(list(
                std::iter::once(Ok(atom("record")))
                    .chain(self.fields(fields))
                    .collect::<Outcome<Vec<_>>>()?,
            )),
            Expression::Field { record, label, .. } => Ok(atom(format!(
                "{}.{}",
                self.expression(record)?.flat(),
                label.name
            ))),
            Expression::Update { record, fields, .. } => Ok(list(
                [Ok(atom("update")), self.expression(record)]
                    .into_iter()
                    .chain(self.fields(fields))
                    .collect::<Outcome<Vec<_>>>()?,
            )),
            Expression::Annotate {
                expression: inner,
                annotation,
                ..
            } => Ok(list([
                atom("annotate"),
                self.expression(inner)?,
                self.type_syntax(annotation)?,
            ])),
            Expression::Import { path, .. } => Ok(list([atom("import"), atom(text_literal(path))])),
            Expression::Constructor(info, _) => Ok(atom(match info.id {
                ConstructorId::Kernel(KernelConstructor::Nil) => "Nil".to_owned(),
                ConstructorId::Kernel(KernelConstructor::Cons) => "Cons".to_owned(),
                _ => info.name.to_string(),
            })),
            Expression::Quote {
                template,
                splices,
                span,
            } if self.mode == Mode::Convert => Ok(list([
                atom("quote"),
                self.tree(template, splices, span.as_ref())?,
            ])),
            Expression::Quote { span, .. } => Err(unconvertible("a quotation", span.as_ref())),
        }
    }

    /// A `cond` with a clause for each condition, and a last clause for the result when none
    /// of them holds, if there is one.  The last clause's condition is `otherwise`, unless the
    /// program binds that name to something other than `True`.
    fn cond_form(
        &self,
        clauses: &[(&Expression, &Expression)],
        otherwise: Option<&Expression>,
    ) -> Outcome<Sexp> {
        let always = if self
            .bindings
            .value_bindings(&Symbol::from("otherwise"))
            .all(|binding| {
                matches!(&binding.target, Target::Constructor(info) if &*info.name == "True")
            }) {
            "otherwise"
        } else {
            "True"
        };
        let last = otherwise
            .map(|result| {
                self.expression(result)
                    .map(|result| list([atom(always), result]))
            })
            .transpose()?;
        Ok(list(
            std::iter::once(Ok(atom("cond")))
                .chain(clauses.iter().map(|(condition, result)| {
                    Ok(list([
                        self.expression(condition)?,
                        self.expression(result)?,
                    ]))
                }))
                .chain(last.map(Ok))
                .collect::<Outcome<Vec<_>>>()?,
        ))
    }

    /// The conditions and results of an `if` chain, and its last `else`.
    #[allow(clippy::type_complexity)]
    fn if_chain<'term>(
        &self,
        expression: &'term Expression,
    ) -> Option<(
        Vec<(&'term Expression, &'term Expression)>,
        &'term Expression,
    )> {
        match without_empty_blocks(expression) {
            Expression::Apply {
                function,
                arguments,
                ..
            } => match (&**function, &arguments[..]) {
                (Expression::Name(name), [condition, result, otherwise])
                    if &*canonical(self.bindings, name) == "if_then_else_" =>
                {
                    let (rest, last) = self
                        .if_chain(otherwise)
                        .unwrap_or_else(|| (Vec::new(), otherwise));
                    Some((
                        std::iter::once((condition, result)).chain(rest).collect(),
                        last,
                    ))
                }
                _ => None,
            },
            _ => None,
        }
    }

    /// An application: of the prelude's `match` to a lambda, as the `match` form, of an
    /// operator the layer writes as a variadic macro, as that macro, and otherwise as a group.
    fn application(
        &self,
        function: &Expression,
        arguments: &[Expression],
        span: Option<&Span>,
    ) -> Outcome<Sexp> {
        match (self.match_function(function), arguments) {
            (true, [subject, Expression::Lambda { clauses, span }]) => Ok(list(
                [Ok(atom("match")), self.expression(subject)]
                    .into_iter()
                    .chain(self.single_pattern_clauses(clauses, span.as_ref())?)
                    .collect::<Outcome<Vec<_>>>()?,
            )),
            _ => match self.variadic(function, arguments) {
                Some((name, operands)) => Ok(list(
                    std::iter::once(Ok(atom(name)))
                        .chain(operands.into_iter().map(|operand| self.expression(operand)))
                        .collect::<Outcome<Vec<_>>>()?,
                )),
                None => self.led_by(
                    self.expression(function)?,
                    arguments
                        .iter()
                        .map(|argument| self.expression(argument))
                        .collect::<Outcome<Vec<_>>>()?,
                    span,
                ),
            },
        }
    }

    fn fields<'term>(
        &'term self,
        fields: &'term [(Identifier, Expression)],
    ) -> impl Iterator<Item = Outcome<Sexp>> + 'term {
        fields
            .iter()
            .map(|(label, value)| Ok(list([atom(&*label.name), self.expression(value)?])))
    }

    fn lambda(&self, clauses: &[Clause], span: Option<&Span>) -> Outcome<Sexp> {
        match clauses {
            [clause] if clause.guard.is_none() => Ok(list([
                atom("lambda"),
                list(self.patterns(clause)?),
                self.expression(&clause.body)?,
            ])),
            clauses => Ok(list(
                std::iter::once(Ok(atom("match-lambda")))
                    .chain(self.single_pattern_clauses(clauses, span)?)
                    .collect::<Outcome<Vec<_>>>()?,
            )),
        }
    }

    /// The clauses of a function of one parameter, as `match` and `match-lambda` hold them.
    fn single_pattern_clauses(
        &self,
        clauses: &[Clause],
        span: Option<&Span>,
    ) -> Outcome<Vec<Outcome<Sexp>>> {
        clauses
            .iter()
            .map(
                |clause| match grouped(self.bindings, &clause.patterns).as_deref() {
                    Some([pattern]) => Ok(Ok(list(
                        std::iter::once(self.pattern(pattern)?)
                            .chain(self.guard(clause)?)
                            .chain([self.expression(&clause.body)?]),
                    ))),
                    _ => Err(unconvertible(
                        "an anonymous function of several clauses and several parameters",
                        span,
                    )),
                },
            )
            .collect()
    }

    /// Whether an expression names the prelude's `match`, which the Lisp layer's `match` form
    /// applies.  It is taken to be so when every binding of `match` in the program, the
    /// prelude's and its imports into each module, refers to the same thing.
    fn match_function(&self, function: &Expression) -> bool {
        let spelling = Symbol::from("match");
        let mut targets = self
            .bindings
            .value_bindings(&spelling)
            .map(|binding| &binding.target);
        matches!(function, Expression::Name(name) if name.name == spelling)
            && targets
                .next()
                .is_some_and(|first| targets.all(|target| target == first))
    }

    fn pattern(&self, pattern: &Pattern) -> Outcome<Sexp> {
        self.unlocated_pattern(pattern)
            .map(|sexp| self.located(pattern.span(), sexp))
    }

    fn unlocated_pattern(&self, pattern: &Pattern) -> Outcome<Sexp> {
        if let Some(elements) = list_patterns(pattern) {
            return Ok(list(
                std::iter::once(Ok(atom("list")))
                    .chain(elements.into_iter().map(|element| self.pattern(element)))
                    .collect::<Outcome<Vec<_>>>()?,
            ));
        }
        match pattern {
            Pattern::Name(name) => Ok(self.name(name)),
            Pattern::Wildcard(_) => Ok(atom("_")),
            Pattern::Literal(value, _) => Ok(literal(value)),
            Pattern::Group(items, span) => match items.split_first() {
                // Parentheses around one pattern only group it, as the standard surface's
                // `(then)` does, though formatting keeps them, since the kernel terms do
                Some((single, [])) if self.mode == Mode::Convert => self.pattern(single),
                Some((head, rest)) => self.led_by(
                    self.pattern(head)?,
                    rest.iter()
                        .map(|item| self.pattern(item))
                        .collect::<Outcome<Vec<_>>>()?,
                    span.as_ref(),
                ),
                None => Ok(list([])),
            },
            Pattern::As(name, inner) => {
                Ok(list([atom("as"), atom(&*name.name), self.pattern(inner)?]))
            }
            Pattern::Or(alternatives, _) => Ok(list(
                std::iter::once(Ok(atom("or")))
                    .chain(
                        alternatives
                            .iter()
                            .map(|alternative| self.pattern(alternative)),
                    )
                    .collect::<Outcome<Vec<_>>>()?,
            )),
            Pattern::Annotated(_, annotation) => {
                Err(unconvertible("an annotated pattern", annotation.span()))
            }
            Pattern::Constructor(info, arguments, _) => match (info.id, &arguments[..]) {
                (ConstructorId::Kernel(KernelConstructor::Nil), _) => Ok(atom("Nil")),
                (ConstructorId::Kernel(KernelConstructor::Cons), [head, tail]) => Ok(list([
                    atom("Cons"),
                    self.pattern(head)?,
                    self.pattern(tail)?,
                ])),
                _ => Ok(list(
                    std::iter::once(Ok(atom(&*info.name)))
                        .chain(arguments.iter().map(|argument| self.pattern(argument)))
                        .collect::<Outcome<Vec<_>>>()?,
                )),
            },
        }
    }

    fn type_syntax(&self, syntax: &TypeSyntax) -> Outcome<Sexp> {
        match syntax {
            TypeSyntax::Name(name) => Ok(atom(lisp_spelling(&name.name))),
            // A function type is written with every parameter, as in (-> a b c)
            TypeSyntax::Apply(head, arguments, _) if is_arrow(head) && arguments.len() == 2 => {
                Ok(list(
                    std::iter::once(Ok(atom("→")))
                        .chain(
                            arrow_parts(syntax)
                                .into_iter()
                                .map(|part| self.type_syntax(part)),
                        )
                        .collect::<Outcome<Vec<_>>>()?,
                ))
            }
            TypeSyntax::Apply(head, arguments, _) => Ok(list(
                std::iter::once(self.type_syntax(head))
                    .chain(arguments.iter().map(|argument| self.type_syntax(argument)))
                    .collect::<Outcome<Vec<_>>>()?,
            )),
            TypeSyntax::Record { span, .. } => Err(unconvertible("a record type", span.as_ref())),
        }
    }
}

/// The parameters and the result of a function type, with a result that is itself a function
/// type taken apart too.
fn arrow_parts(syntax: &TypeSyntax) -> Vec<&TypeSyntax> {
    match syntax {
        TypeSyntax::Apply(head, arguments, _) if is_arrow(head) => match &arguments[..] {
            [parameter, result] => std::iter::once(parameter)
                .chain(arrow_parts(result))
                .collect(),
            _ => vec![syntax],
        },
        _ => vec![syntax],
    }
}

/// A step in the Lisp surface's spelling.  Opening the Lisp notation is left out, since the
/// whole file is now written in it.
fn step(
    form: &str,
    syntax: &Syntax,
    opened: Option<&ModuleId>,
    span: Option<&Span>,
    mode: Mode,
) -> Outcome<Option<Sexp>> {
    if form == "%open"
        && let Some(outcome) = surface_step(Surface::Lisp, opened, mode, span)
    {
        return outcome.map(|()| None);
    }
    if mode == Mode::Convert && is_comment_rule(form, syntax) {
        return Ok(None);
    }
    let items = syntax.as_group().unwrap_or_default();
    match (form, items) {
        ("%open", [_, module]) => Ok(Some(list([atom("open"), module_expression(module)]))),
        ("%hide", [_, names @ ..])
            if !names.is_empty() && names.iter().all(|name| name.as_name().is_some()) =>
        {
            Ok(Some(list(
                std::iter::once(atom("hide")).chain(names.iter().map(raw)),
            )))
        }
        ("%fixity", [_, associativity, level, names @ ..]) => {
            let words = match associativity.as_name().map(|name| &**name) {
                Some("left") => vec!["infix", "left"],
                Some("right") => vec!["infix", "right"],
                Some("none") => vec!["infix"],
                Some("prefix") => vec!["prefix"],
                Some("postfix") => vec!["postfix"],
                _ => return Err(unconvertible("this fixity", span)),
            };
            Ok(Some(list(
                words
                    .into_iter()
                    .map(atom)
                    .chain([raw(level)])
                    .chain(names.iter().map(raw)),
            )))
        }
        ("%alias", [_, new, existing])
            if new.as_name().is_some() && existing.as_name().is_some() =>
        {
            Ok(Some(list([atom("alias"), raw(new), raw(existing)])))
        }
        ("%alias", [_, new, existing]) => Ok(Some(list([
            atom("type-alias"),
            raw(new),
            raw_type(existing, mode),
        ]))),
        _ => Err(unconvertible(&format!("the `{form}` line"), span)),
    }
}

/// The module an `open` names, with the kernel's `%import` spelled `import`.
fn module_expression(module: &Syntax) -> Sexp {
    match module.as_group() {
        Some([head, path]) if head.is_name("%import") => list([atom("import"), raw(path)]),
        Some([head, record, label]) if head.is_name("%field") => atom(format!(
            "{}.{}",
            module_expression(record).flat(),
            raw(label).flat()
        )),
        _ => raw(module),
    }
}

/// A raw tree read as a type, as the right side of a type alias holds it, with the kernel's
/// arrow written as the Lisp surface's `→`, which expands to it with the same types.  A
/// conversion writes the standard surface's `_→_` with `→` too, taking in a function type to
/// its right, as `(→ a b c)` does.
fn raw_type(syntax: &Syntax, mode: Mode) -> Sexp {
    let each = |items: &[Syntax]| {
        items
            .iter()
            .map(|item| raw_type(item, mode))
            .collect::<Vec<_>>()
    };
    match syntax.as_group() {
        Some([head, types @ ..]) if head.is_name("%arrow") => {
            list(std::iter::once(atom("→")).chain(each(types)))
        }
        Some([head, _, _])
            if (head.is_name("_→_") || head.is_name("→")) && mode == Mode::Convert =>
        {
            list(
                std::iter::once(atom("→")).chain(
                    raw_arrow_parts(syntax)
                        .into_iter()
                        .map(|part| raw_type(part, mode)),
                ),
            )
        }
        Some(items) => list(each(items)),
        None => raw(syntax),
    }
}

/// The parameters and the result of a raw function type of the standard surface, with a
/// result that is itself a function type taken apart too.
fn raw_arrow_parts(syntax: &Syntax) -> Vec<&Syntax> {
    match syntax.as_group() {
        Some([head, parameter, result]) if head.is_name("_→_") || head.is_name("→") => {
            std::iter::once(parameter)
                .chain(raw_arrow_parts(result))
                .collect()
        }
        _ => vec![syntax],
    }
}

/// A tree as written in raw form, as the kernel reads module names and spellings.
fn raw(syntax: &Syntax) -> Sexp {
    match &syntax.kind {
        SyntaxKind::Name(spelling) => atom(&**spelling),
        SyntaxKind::Group(items) => list(items.iter().map(raw)),
        _ => atom(syntax.to_string()),
    }
}
