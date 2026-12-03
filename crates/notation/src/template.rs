// SPDX-FileCopyrightText: 2026 Yiyu Zhou <yiyu@yiyuzhou.io>
//
// SPDX-License-Identifier: GPL-3.0-or-later

//! Template instantiation.  A hole name in a template stands for what the hole matched; every
//! other name in the template gets the expansion's introduction scope, so names the template
//! introduces resolve where the rule was written and never capture names from the use site.
//! Everything the template introduces is placed at the use, so an expansion points into the
//! file that uses the rule and never into the file that defines it.

use imbl::HashMap;
use meta_lisp_diagnostics::{Diagnostic, Outcome, Span};
use meta_lisp_tree::{Scope, Symbol, Syntax, SyntaxKind, SyntaxRule};

/// What one hole matched.
#[derive(Clone, Debug)]
pub enum Matched {
    Single(Syntax),
    /// A repeated category, such as `pattern+`, which splices its items in sequence
    Sequence(Vec<Syntax>),
    /// A named repeated or optional group, one set of inner holes per match
    Groups(Vec<Bindings>),
    /// An optional hole or group that did not match, which splices nothing
    Absent,
}

pub type Bindings = HashMap<Symbol, Matched>;

struct Instantiation<'rule> {
    rule: &'rule SyntaxRule,
    introduction: Scope,
    use_span: Option<Span>,
}

/// The source a match covers: the smallest span around everything its holes matched.
fn matched_span(bindings: &Bindings) -> Option<Span> {
    bindings
        .values()
        .flat_map(|matched| match matched {
            Matched::Single(syntax) => syntax.span.iter().cloned().collect::<Vec<_>>(),
            Matched::Sequence(items) => items.iter().filter_map(|item| item.span.clone()).collect(),
            Matched::Groups(groups) => groups.iter().filter_map(matched_span).collect(),
            Matched::Absent => Vec::new(),
        })
        .reduce(|covered, span| covered.join(&span))
}

/// The rule's template with its holes filled in.
pub fn instantiate(
    rule: &SyntaxRule,
    bindings: &Bindings,
    introduction: Scope,
    use_span: Option<Span>,
) -> Outcome<Syntax> {
    let instantiation = Instantiation {
        rule,
        introduction,
        use_span: use_span.clone(),
    };
    let items = instantiation.items(&rule.template, bindings)?;
    match <[Syntax; 1]>::try_from(items) {
        Ok([single]) => Ok(single),
        Err(items) if items.is_empty() => Err(Box::new(
            Diagnostic::error("empty-template", "this rule's template produced nothing")
                .at_optional(use_span),
        )),
        Err(items) => Ok(Syntax::group(items, use_span)),
    }
}

impl Instantiation<'_> {
    fn is_hole_reference(&self, syntax: &Syntax) -> bool {
        syntax.scopes == self.rule.definition_scopes
    }

    fn introduced(&self, syntax: &Syntax) -> Syntax {
        Syntax {
            span: self.use_span.clone().or_else(|| syntax.span.clone()),
            ..syntax.with_scope(self.introduction)
        }
    }

    /// The items a template node stands for, which a group splices into its own items.
    fn items(&self, syntax: &Syntax, bindings: &Bindings) -> Outcome<Vec<Syntax>> {
        match &syntax.kind {
            SyntaxKind::Name(name)
                if self.is_hole_reference(syntax) && bindings.contains_key(name) =>
            {
                match &bindings[name] {
                    Matched::Single(matched) => Ok(vec![matched.clone()]),
                    Matched::Sequence(matched) => Ok(matched.clone()),
                    Matched::Absent => Ok(Vec::new()),
                    Matched::Groups(_) => Err(Box::new(
                        Diagnostic::error(
                            "group-hole-in-template",
                            format!(
                                "`{name}` is a repeated group; write `(%each {name} ...)` to use it"
                            ),
                        )
                        .at_optional(syntax.span.clone()),
                    )),
                }
            }
            SyntaxKind::Name(_) | SyntaxKind::Block(_) => Ok(vec![self.introduced(syntax)]),
            SyntaxKind::Group(items)
                if syntax.head_name().is_some_and(|head| &**head == "%each") =>
            {
                self.each(syntax, items, bindings)
            }
            SyntaxKind::Group(items) => {
                let expanded = items
                    .iter()
                    .map(|item| self.items(item, bindings))
                    .collect::<Outcome<Vec<_>>>()?;
                Ok(vec![Syntax::group(
                    expanded.into_iter().flatten(),
                    self.use_span.clone().or_else(|| syntax.span.clone()),
                )])
            }
            // A literal is placed at the use as well, so an expansion holds no place in the
            // rule's own file and stays right when that file's text moves
            SyntaxKind::Integer(_) | SyntaxKind::Float(_) | SyntaxKind::Text(_) => {
                Ok(vec![Syntax {
                    span: self.use_span.clone().or_else(|| syntax.span.clone()),
                    ..syntax.clone()
                }])
            }
        }
    }

    /// `(%each name template)`: the template once for each match of a repeated or optional
    /// group, with that match's holes in scope.  What the template builds for one match is
    /// located at that match, so each clause of a `|` lambda has a span of its own.
    fn each(&self, syntax: &Syntax, items: &[Syntax], bindings: &Bindings) -> Outcome<Vec<Syntax>> {
        let malformed = || {
            Box::new(
                Diagnostic::error(
                    "malformed-each",
                    "`%each` takes a group name and one template",
                )
                .at_optional(syntax.span.clone()),
            )
        };
        let [_, name, template] = items else {
            return Err(malformed());
        };
        let name = name.as_name().ok_or_else(malformed)?;
        match bindings.get(name) {
            Some(Matched::Groups(matches)) => Ok(matches
                .iter()
                .map(|group| {
                    let located = Instantiation {
                        rule: self.rule,
                        introduction: self.introduction,
                        use_span: matched_span(group).or_else(|| self.use_span.clone()),
                    };
                    located.items(template, &group.clone().union(bindings.clone()))
                })
                .collect::<Outcome<Vec<_>>>()?
                .into_iter()
                .flatten()
                .collect()),
            Some(Matched::Absent) | None => Ok(Vec::new()),
            Some(_) => Err(Box::new(
                Diagnostic::error(
                    "malformed-each",
                    format!("`{name}` is not a repeated or optional group of pieces"),
                )
                .at_optional(syntax.span.clone()),
            )),
        }
    }
}
