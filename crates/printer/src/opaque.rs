// SPDX-FileCopyrightText: 2026 Yiyu Zhou <yiyu@yiyuzhou.io>
//
// SPDX-License-Identifier: GPL-3.0-or-later

//! The program's own macro calls and uses of its own syntax rules, which a conversion prints
//! as calls and uses rather than as the kernel terms they expand to.  An expansion's names mean
//! what they meant where the macro or the rule was defined, so printing them elsewhere would
//! change what they mean, as printing a hidden helper that a template calls would.
//!
//! The expander locates the expansion of each call of a program's macro at the call, and a
//! template gives what it builds the span of the whole use, so the outermost term with the
//! span of a call or a use is what it expanded to.  Before an item is printed, each such term
//! is replaced by a placeholder, a name that no program can spell, which each printer writes
//! as the call or the use in its own surface.  A call is written from the trees its macro
//! received, and a use from its rule: each literal piece as written, and each hole as the
//! term the template put it in, which the printer writes as any other term.

use std::{collections::HashMap, sync::Arc};

use meta_lisp_diagnostics::Span;
use meta_lisp_expander::{ExpandedModule, Expansion, RuleUse};
use meta_lisp_kernel::{ConstructorId, Expression, Identifier, KernelConstructor, Literal};
use meta_lisp_reader::TokenKind;
use meta_lisp_tree::{
    NotationScope, Piece, Repeat, ScopeSet, Symbol, Syntax, SyntaxKind, SyntaxRule,
};

use crate::{Surface, descendants, parts, with_children};

/// Prefix of the name that stands for a call or a use while an item is printed.  No program
/// can define or spell a `%` name that the kernel does not bind.
const PLACEHOLDER: &str = "%written:";

/// What a placeholder stands for.
#[derive(Clone, Copy, Debug)]
pub(crate) enum Written<'module> {
    /// A call of one of the program's macros
    Call(&'module Expansion),
    /// A use of one of the program's syntax rules
    Rule(&'module RuleUse),
}

/// A call or a use, and the term it expanded to.
#[derive(Clone, Debug)]
pub(crate) struct Opaque<'module> {
    pub(crate) written: Written<'module>,
    /// The kernel term that the call or use expanded to, the outermost with its span, when the
    /// module's terms hold one
    pub(crate) term: Option<Expression>,
}

impl Opaque<'_> {
    pub(crate) fn span(&self) -> &Span {
        match self.written {
            Written::Call(expansion) => &expansion.call,
            Written::Rule(used) => &used.span,
        }
    }
}

/// Whether two spans are the same place in the same file.
pub(crate) fn same_place(first: &Span, second: &Span) -> bool {
    first.start() == second.start()
        && first.end() == second.end()
        && (Arc::ptr_eq(first.source(), second.source())
            || first.source().path() == second.source().path())
}

/// Whether a span is in a module's own source file.
fn in_module(module: &ExpandedModule, span: &Span) -> bool {
    span.source().path() == module.source.path()
}

/// The calls of the module's own macros that its text writes, with their heads inside them, and
/// the uses of its own syntax rules, each with the term it expanded to.  A call that a template
/// wrote has the span of the whole use for its head too, and is part of that use.
pub(crate) fn opaque_nodes(module: &ExpandedModule) -> Vec<Opaque<'_>> {
    let calls = module
        .program_calls()
        .filter(|expansion| {
            let call = &expansion.call;
            in_module(module, call)
                && expansion.head.span.as_ref().is_some_and(|head| {
                    in_module(module, head)
                        && call.start() <= head.start()
                        && head.end() <= call.end()
                        && (call.start(), call.end()) != (head.start(), head.end())
                })
        })
        .map(Written::Call);
    let uses = module
        .rule_uses
        .iter()
        .filter(|used| in_module(module, &used.span))
        .map(Written::Rule);
    let (fragments, body) = parts(module);
    let terms = fragments
        .iter()
        .filter_map(|fragment| match fragment {
            meta_lisp_kernel::Fragment::Define { value, .. } => Some(value),
            _ => None,
        })
        .chain(body.iter())
        .flat_map(descendants)
        .collect::<Vec<_>>();
    calls
        .chain(uses)
        .fold(Vec::new(), |found: Vec<Opaque>, written| {
            let span = match written {
                Written::Call(expansion) => &expansion.call,
                Written::Rule(used) => &used.span,
            };
            if found.iter().any(|earlier| same_place(earlier.span(), span)) {
                return found;
            }
            let term = terms
                .iter()
                .find(|term| term.span().is_some_and(|place| same_place(place, span)))
                .map(|term| (*term).clone());
            found
                .into_iter()
                .chain([Opaque { written, term }])
                .collect()
        })
}

/// The expression with each term that a call or a use expanded to replaced by a placeholder
/// for it, the outermost first, so that a call inside the argument of another is part of the
/// outer one.
pub(crate) fn replaced(expression: &Expression, opaque: &[Opaque]) -> Expression {
    let index = expression.span().and_then(|place| {
        opaque
            .iter()
            .position(|node| node.term.is_some() && same_place(node.span(), place))
    });
    match index {
        Some(index) => Expression::Name(Identifier::new(
            format!("{PLACEHOLDER}{index}"),
            ScopeSet::empty(),
            expression.span().cloned(),
        )),
        None => with_children(expression, &|child| replaced(child, opaque)),
    }
}

/// The call or use that a name stands for, when it is a placeholder.
pub(crate) fn placeholder<'list, 'module>(
    name: &Identifier,
    opaque: &'list [Opaque<'module>],
) -> Option<&'list Opaque<'module>> {
    name.name
        .strip_prefix(PLACEHOLDER)
        .and_then(|index| index.parse::<usize>().ok())
        .and_then(|index| opaque.get(index))
}

/// One piece of a rule use as a printer writes it.
pub(crate) enum UsePiece {
    /// A literal token, written as it is spelled
    Literal(Symbol),
    /// What an expression hole matched, as the term the template put it in
    Hole(Expression),
}

/// The pieces of a use of a rule, each hole with the term that the template put what it
/// matched in, or `None` when the rule has pieces other than literals and expression holes,
/// or when the term is not what the template builds.  Each name of the template that spells a
/// hole name with the rule's definition scopes is that hole, and every other name, literal and
/// application of the template must be in the term as it is.
pub(crate) fn use_pieces(rule: &SyntaxRule, term: &Expression) -> Option<Vec<UsePiece>> {
    let holes = rule
        .pieces
        .iter()
        .map(|piece| match piece {
            Piece::Literal(_) => Some(None),
            Piece::Hole {
                name,
                category,
                repeat: Repeat::One,
            } if &**category == "expression" => Some(Some(name.clone())),
            _ => None,
        })
        .collect::<Option<Vec<_>>>()?;
    let names = holes.iter().flatten().cloned().collect::<Vec<_>>();
    let matched = matched(rule, &names, &rule.template, term, HashMap::new())?;
    rule.pieces
        .iter()
        .zip(holes)
        .map(|(piece, hole)| match (piece, hole) {
            (Piece::Literal(text), _) => Some(UsePiece::Literal(text.clone())),
            (_, Some(name)) => matched.get(&name).cloned().map(UsePiece::Hole),
            _ => None,
        })
        .collect()
}

/// What each hole of a template matched in a term, added to what earlier parts matched.
fn matched(
    rule: &SyntaxRule,
    holes: &[Symbol],
    template: &Syntax,
    term: &Expression,
    found: HashMap<Symbol, Expression>,
) -> Option<HashMap<Symbol, Expression>> {
    let literal = |expected: &Syntax| match (&expected.kind, term) {
        (SyntaxKind::Integer(value), Expression::Literal(Literal::Integer(found), _)) => {
            value == found
        }
        (SyntaxKind::Float(value), Expression::Literal(Literal::Float(found), _)) => {
            value.to_bits() == found.to_bits()
        }
        (SyntaxKind::Text(value), Expression::Literal(Literal::Text(found), _)) => value == found,
        _ => false,
    };
    match &template.kind {
        SyntaxKind::Name(name)
            if holes.contains(name) && template.scopes == rule.definition_scopes =>
        {
            match found.get(name) {
                Some(_) => Some(found),
                None => Some(
                    found
                        .into_iter()
                        .chain([(name.clone(), term.clone())])
                        .collect(),
                ),
            }
        }
        SyntaxKind::Name(name) => match term {
            Expression::Name(identifier) if identifier.name == *name => Some(found),
            Expression::Constructor(info, _) if info.name == *name => Some(found),
            _ => None,
        },
        SyntaxKind::Integer(_) | SyntaxKind::Float(_) | SyntaxKind::Text(_) => {
            literal(template).then_some(found)
        }
        SyntaxKind::Group(_) => match (template.as_group().unwrap_or_default(), term) {
            ([single], _) if !single.as_name().is_some_and(|name| name.starts_with('%')) => {
                matched(rule, holes, single, term, found)
            }
            // A list of so many elements, which the kernel builds of `%cons` and `%nil`
            ([head, elements @ ..], _) if head.is_name("%list") => {
                let items = list_items(term)?;
                (items.len() == elements.len())
                    .then_some(())
                    .and_then(|()| {
                        elements
                            .iter()
                            .zip(items)
                            .try_fold(found, |found, (element, item)| {
                                matched(rule, holes, element, item, found)
                            })
                    })
            }
            ([head, ..], _) if head.as_name().is_some_and(|name| name.starts_with('%')) => None,
            (
                [head, arguments @ ..],
                Expression::Apply {
                    function,
                    arguments: terms,
                    ..
                },
            ) if arguments.len() == terms.len() => arguments.iter().zip(terms.iter()).try_fold(
                matched(rule, holes, head, function, found)?,
                |found, (argument, term)| matched(rule, holes, argument, term, found),
            ),
            _ => None,
        },
        SyntaxKind::Block(_) => None,
    }
}

/// The items of a list that a chain of `%cons` ending in `%nil` builds.
fn list_items(term: &Expression) -> Option<Vec<&Expression>> {
    match term {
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
                list_items(tail).map(|rest| std::iter::once(head).chain(rest).collect())
            }
            _ => None,
        },
        _ => None,
    }
}

/// Whether a span holds a use of one of the program's syntax rules, which a tree cannot show,
/// since the names its template wrote mean what they meant where the rule was defined.
pub(crate) fn within_rule_use(module: &ExpandedModule, span: &Span) -> bool {
    module.rule_uses.iter().any(|used| {
        used.span.source().path() == span.source().path()
            && span.start() <= used.span.start()
            && used.span.end() <= span.end()
    })
}

/// The surface whose notation a scope is, by the bundled module that its syntax rules come
/// from.
fn notation_surface(notation: &NotationScope) -> Option<Surface> {
    notation.rules.iter().rev().find_map(|rule| {
        let path = rule.origin.as_ref()?.source().path();
        if path.starts_with("<library>/lisp/") {
            Some(Surface::Lisp)
        } else if path.starts_with("<library>/standard/") {
            Some(Surface::Standard)
        } else {
            None
        }
    })
}

/// The text of a call as written, and the surface it was read in, when the text is one line
/// without comments, so that it can stand inside a local open of that surface's notation, which
/// is the fallback of a conversion for what the target surface cannot write, or as it is where
/// the target is that surface.  The text was read with the notation of the smallest stretch around it.  The
/// span of a group that the Lisp surface reads leaves out its parentheses, so the text runs on
/// to the parentheses that close those it opens.
pub(crate) fn fallback_text(module: &ExpandedModule, span: &Span) -> Option<(Surface, String)> {
    let source = &module.source;
    if !in_module(module, span) {
        return None;
    }
    let stretch = module
        .readings
        .iter()
        .filter(|reading| {
            in_module(module, &reading.span)
                && reading.span.start() <= span.start()
                && span.end() <= reading.span.end()
        })
        .min_by_key(|reading| reading.span.end() - reading.span.start());
    let notation = stretch.map_or(&module.notation, |reading| &reading.notation);
    let limit = stretch.map_or(source.text().len(), |reading| reading.span.end());
    let tokens = meta_lisp_reader::tokens(source, span.start(), limit, &notation.tokens).ok()?;
    let end = tokens
        .iter()
        .scan(0_i64, |depth, token| {
            *depth += match token.kind {
                TokenKind::OpenParenthesis | TokenKind::OpenBracket => 1,
                TokenKind::CloseParenthesis | TokenKind::CloseBracket => -1,
                _ => 0,
            };
            Some((*depth, token.span.end()))
        })
        .find(|(depth, end)| *depth <= 0 && *end >= span.end())
        .map(|(_, end)| end)?;
    let text = &source.text()[span.start()..end];
    let commented = meta_lisp_reader::comments(source, span.start(), end, &notation.tokens)
        .map_or(true, |comments| !comments.is_empty());
    let surface = notation_surface(notation)?;
    (!text.contains('\n') && !commented).then(|| (surface, text.to_owned()))
}

/// The notation module of a surface, as a local open in either surface names it.
pub(crate) fn notation_module(surface: Surface) -> &'static str {
    match surface {
        Surface::Standard => "Standard.Notation",
        Surface::Lisp => "Lisp.Notation",
    }
}
