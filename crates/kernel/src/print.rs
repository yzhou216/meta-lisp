// SPDX-FileCopyrightText: 2026 Yiyu Zhou <yiyu@yiyuzhou.io>
//
// SPDX-License-Identifier: GPL-3.0-or-later

//! Kernel terms printed as raw kernel s-expressions, the way `mlisp expand` shows them.

use std::fmt;

use meta_lisp_tree::{Syntax, SyntaxKind, float_literal, text_literal};

use crate::{
    KernelForm,
    terms::{Clause, Expression, Fragment, Literal, Pattern, TypeSyntax, macro_of_function},
};

fn joined<T: fmt::Display>(items: impl IntoIterator<Item = T>) -> String {
    items
        .into_iter()
        .map(|item| item.to_string())
        .collect::<Vec<_>>()
        .join(" ")
}

/// A quoted template with each placeholder `(%splice n)` printed as the unquote it replaced, the
/// splice at position `n` in `(%unquote ...)`, so that the text reads back to the same quote.
fn unquoted(template: &Syntax, splices: &[Expression]) -> String {
    match template.as_group() {
        Some(
            [
                head,
                Syntax {
                    kind: SyntaxKind::Integer(index),
                    ..
                },
            ],
        ) if head.is_name("%splice") => usize::try_from(&**index)
            .ok()
            .and_then(|index| splices.get(index))
            .map_or_else(
                || template.to_string(),
                |splice| format!("(%unquote {splice})"),
            ),
        Some(items) => format!(
            "({})",
            joined(items.iter().map(|item| unquoted(item, splices)))
        ),
        None => template.to_string(),
    }
}

impl fmt::Display for Literal {
    fn fmt(&self, formatter: &mut fmt::Formatter<'_>) -> fmt::Result {
        match self {
            Literal::Integer(value) => write!(formatter, "{value}"),
            Literal::Float(value) => formatter.write_str(&float_literal(*value)),
            Literal::Text(value) => formatter.write_str(&text_literal(value)),
        }
    }
}

impl fmt::Display for Expression {
    fn fmt(&self, formatter: &mut fmt::Formatter<'_>) -> fmt::Result {
        match self {
            Expression::Name(name) => formatter.write_str(&name.name),
            Expression::Literal(literal, _) => write!(formatter, "{literal}"),
            Expression::Apply {
                function,
                arguments,
                ..
            } => {
                write!(formatter, "({function} {})", joined(arguments.iter()))
            }
            Expression::Lambda { clauses, .. } => {
                write!(formatter, "(%lambda {})", joined(clauses.iter()))
            }
            // A macro definition prints as its hidden function, so a step can print as nothing
            Expression::Let {
                fragments, body, ..
            } => write!(
                formatter,
                "(%let ({}) {body})",
                joined(
                    fragments
                        .iter()
                        .map(Fragment::to_string)
                        .filter(|printed| !printed.is_empty())
                )
            ),
            Expression::Record { fields, .. } => write!(
                formatter,
                "(%record{})",
                fields
                    .iter()
                    .map(|(label, value)| format!(" ({} {value})", label.name))
                    .collect::<String>()
            ),
            Expression::Field { record, label, .. } => {
                write!(formatter, "(%field {record} {})", label.name)
            }
            Expression::Update { record, fields, .. } => write!(
                formatter,
                "(%update {record}{})",
                fields
                    .iter()
                    .map(|(label, value)| format!(" ({} {value})", label.name))
                    .collect::<String>()
            ),
            Expression::Annotate {
                expression,
                annotation,
                ..
            } => write!(formatter, "(%annotate {expression} {annotation})"),
            Expression::Quote {
                template, splices, ..
            } => write!(formatter, "(%quote {})", unquoted(template, splices)),
            Expression::Import { path, .. } => {
                write!(formatter, "(%import {})", text_literal(path))
            }
            Expression::Constructor(info, _) => formatter.write_str(&info.name),
        }
    }
}

impl fmt::Display for Clause {
    fn fmt(&self, formatter: &mut fmt::Formatter<'_>) -> fmt::Result {
        let guard = self
            .guard
            .as_ref()
            .map(|guard| format!(" (%when {} {})", guard.expression, guard.pattern))
            .unwrap_or_default();
        // The reader takes parentheses around one item to group it, so `((Some x))` reads as
        // `(Some x)`.  A clause whose one pattern is a group therefore prints the group as its
        // list of patterns, which the resolver splits by arity as it splits the group.
        let patterns = match &*self.patterns {
            [pattern @ Pattern::Group(..)] => pattern.to_string(),
            [pattern @ Pattern::Constructor(_, arguments, _)] if !arguments.is_empty() => {
                pattern.to_string()
            }
            patterns => format!("({})", joined(patterns.iter())),
        };
        write!(formatter, "(%clause {patterns}{guard} {})", self.body)
    }
}

impl fmt::Display for Pattern {
    fn fmt(&self, formatter: &mut fmt::Formatter<'_>) -> fmt::Result {
        match self {
            Pattern::Name(name) => formatter.write_str(&name.name),
            Pattern::Wildcard(_) => formatter.write_str("_"),
            Pattern::Literal(literal, _) => write!(formatter, "{literal}"),
            Pattern::Group(items, _) => write!(formatter, "({})", joined(items.iter())),
            Pattern::As(name, pattern) => write!(formatter, "(%as {} {pattern})", name.name),
            Pattern::Or(alternatives, _) => {
                write!(formatter, "(%or {})", joined(alternatives.iter()))
            }
            Pattern::Annotated(pattern, annotation) => {
                write!(formatter, "(%annotate {pattern} {annotation})")
            }
            Pattern::Constructor(info, arguments, _) if arguments.is_empty() => {
                formatter.write_str(&info.name)
            }
            Pattern::Constructor(info, arguments, _) => {
                write!(formatter, "({} {})", info.name, joined(arguments.iter()))
            }
        }
    }
}

impl fmt::Display for TypeSyntax {
    fn fmt(&self, formatter: &mut fmt::Formatter<'_>) -> fmt::Result {
        match self {
            TypeSyntax::Name(name) => formatter.write_str(&name.name),
            TypeSyntax::Apply(head, arguments, _) => {
                write!(formatter, "({head} {})", joined(arguments.iter()))
            }
            TypeSyntax::Record { fields, rest, .. } => write!(
                formatter,
                "(%record{}{})",
                fields
                    .iter()
                    .map(|(label, field)| format!(" ({} {field})", label.name))
                    .collect::<String>(),
                rest.as_ref()
                    .map(|rest| format!(" {}", rest.name))
                    .unwrap_or_default()
            ),
        }
    }
}

/// A fragment as the kernel form that reads back as it in the kernel's starting scope.  A macro
/// definition is a step and the hidden function that the expander binds after it, which reads
/// back as one `(%macro name function)` with the function in kernel terms, so the step prints
/// as nothing and the function as that form.
impl fmt::Display for Fragment {
    fn fmt(&self, formatter: &mut fmt::Formatter<'_>) -> fmt::Result {
        match self {
            Fragment::Define { name, value, .. } => match macro_of_function(&name.name) {
                Some(macro_name) => write!(formatter, "(%macro {macro_name} {value})"),
                None => write!(formatter, "(%define {} {value})", name.name),
            },
            Fragment::Signature {
                name, annotation, ..
            } => write!(formatter, "(%signature {} {annotation})", name.name),
            Fragment::Data(data) => write!(
                formatter,
                "(%data {} ({}) {})",
                data.name.name,
                joined(
                    data.parameters
                        .iter()
                        .map(|parameter| parameter.name.clone())
                ),
                joined(data.constructors.iter().map(|constructor| {
                    if constructor.fields.is_empty() {
                        constructor.name.name.to_string()
                    } else {
                        format!(
                            "({} {})",
                            constructor.name.name,
                            joined(constructor.fields.iter())
                        )
                    }
                }))
            ),
            Fragment::Step { form, .. } if &**form == KernelForm::Macro.name() => Ok(()),
            Fragment::Step { syntax, kernel, .. } => {
                write!(formatter, "{}", kernel.as_ref().unwrap_or(syntax))
            }
            Fragment::Module { name, path, .. } => {
                write!(
                    formatter,
                    "(%define {} (%import {}))",
                    name.name,
                    text_literal(path)
                )
            }
        }
    }
}
