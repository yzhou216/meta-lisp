// SPDX-FileCopyrightText: 2026 Yiyu Zhou <yiyu@yiyuzhou.io>
//
// SPDX-License-Identifier: GPL-3.0-or-later

//! Template instantiation.  A hole name in a template stands for what the hole matched; every
//! other name in the template gets the expansion's introduction scope, so names the template
//! introduces resolve where the rule was written and never capture names from the use site.
//! Everything the template introduces is placed at the use, so an expansion points into the
//! file that uses the rule and never into the file that defines it.
//!
//! An item of a group followed by `...` is repeated once per match of the repetition whose
//! holes it uses, in the style of Scheme's `syntax-rules`, as the kernel's `%each` repeats a
//! template once per match of a named group.

use imbl::HashMap;
use meta_lisp_diagnostics::{Diagnostic, Outcome, Span};
use meta_lisp_tree::{Piece, Scope, Symbol, Syntax, SyntaxKind, SyntaxRule};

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
                    .enumerate()
                    .filter(|(_, item)| !is_ellipsis(item))
                    .map(|(index, item)| match items.get(index + 1) {
                        Some(next) if is_ellipsis(next) => self.repeated(item, next, bindings),
                        _ => self.items(item, bindings),
                    })
                    .collect::<Outcome<Vec<_>>>()?;
                match items
                    .windows(2)
                    .find(|pair| is_ellipsis(&pair[1]) && is_ellipsis(&pair[0]))
                {
                    Some(pair) => Err(malformed_repetition(
                        "`...` repeats the item before it, which here is another `...`",
                        &pair[1],
                    )),
                    None if items.first().is_some_and(is_ellipsis) => Err(malformed_repetition(
                        "`...` repeats the item before it, but it starts the group",
                        &items[0],
                    )),
                    None => Ok(vec![Syntax::group(
                        expanded.into_iter().flatten(),
                        self.use_span.clone().or_else(|| syntax.span.clone()),
                    )]),
                }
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

    /// `template ...`: the template once for each match of the repetition whose holes it uses.
    /// The holes that a repeated hole or an unnamed repeated group bound to sequences here are
    /// repeated together, the template taking one item of each every time.  Otherwise the
    /// repetition is the innermost named repeated or optional group of the rule that holds
    /// every hole of a group that the template uses, and each match binds its own holes.
    fn repeated(
        &self,
        template: &Syntax,
        ellipsis: &Syntax,
        bindings: &Bindings,
    ) -> Outcome<Vec<Syntax>> {
        let used = self.hole_references(template);
        let sequences: Vec<(&Symbol, &Vec<Syntax>)> = used
            .iter()
            .filter_map(|name| match bindings.get(name) {
                Some(Matched::Sequence(items)) => Some((name, items)),
                _ => None,
            })
            .collect();
        let groups = named_groups(&self.rule.pieces);
        let grouped: Vec<&Symbol> = used
            .iter()
            .filter(|name| groups.iter().any(|(_, holes)| holes.contains(name)))
            .collect();
        let group = groups
            .iter()
            .filter(|(_, holes)| {
                !grouped.is_empty() && grouped.iter().all(|name| holes.contains(name))
            })
            .min_by_key(|(_, holes)| holes.len())
            .map(|(name, _)| name);
        match (sequences.first(), group.map(|name| bindings.get(name))) {
            (Some((_, first)), _) => {
                let count = first.len();
                if sequences.iter().any(|(_, items)| items.len() != count) {
                    return Err(malformed_repetition(
                        "the repeated holes that one `...` repeats matched different numbers of times",
                        ellipsis,
                    ));
                }
                Ok((0..count)
                    .map(|index| {
                        let each =
                            sequences
                                .iter()
                                .fold(bindings.clone(), |each, (name, items)| {
                                    each.update(
                                        (*name).clone(),
                                        Matched::Single(items[index].clone()),
                                    )
                                });
                        self.items(template, &each)
                    })
                    .collect::<Outcome<Vec<_>>>()?
                    .into_iter()
                    .flatten()
                    .collect())
            }
            (None, Some(Some(Matched::Groups(matches)))) => {
                self.each_match(template, matches, bindings)
            }
            (None, Some(Some(Matched::Absent) | None)) => Ok(Vec::new()),
            (None, _) => Err(malformed_repetition(
                "`...` follows a template that uses no repeated hole",
                ellipsis,
            )),
        }
    }

    /// The hole names that a template refers to.
    fn hole_references(&self, syntax: &Syntax) -> Vec<Symbol> {
        match &syntax.kind {
            SyntaxKind::Name(name) if self.is_hole_reference(syntax) => vec![name.clone()],
            SyntaxKind::Group(items) => items
                .iter()
                .flat_map(|item| self.hole_references(item))
                .collect(),
            _ => Vec::new(),
        }
    }

    /// A template once for each match of a group, with that match's holes in scope, located at
    /// the match.
    fn each_match(
        &self,
        template: &Syntax,
        matches: &[Bindings],
        bindings: &Bindings,
    ) -> Outcome<Vec<Syntax>> {
        Ok(matches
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
            .collect())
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
            Some(Matched::Groups(matches)) => self.each_match(template, matches, bindings),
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

/// Whether a template item is `...`, which repeats the item before it.
fn is_ellipsis(syntax: &Syntax) -> bool {
    syntax.is_name("...")
}

fn malformed_repetition(message: &str, at: &Syntax) -> Box<Diagnostic> {
    Box::new(Diagnostic::error("malformed-repetition", message).at_optional(at.span.clone()))
}

/// The named groups of a rule's pieces, at any depth, each with the names of the holes inside
/// it.
fn named_groups(pieces: &[Piece]) -> Vec<(Symbol, Vec<Symbol>)> {
    pieces
        .iter()
        .flat_map(|piece| match piece {
            Piece::Group {
                name, alternatives, ..
            } => {
                let inner = alternatives
                    .iter()
                    .flat_map(|alternative| named_groups(alternative))
                    .collect::<Vec<_>>();
                let holes = alternatives
                    .iter()
                    .flat_map(|alternative| hole_names(alternative))
                    .collect::<Vec<_>>();
                name.iter()
                    .map(|name| (name.clone(), holes.clone()))
                    .chain(inner)
                    .collect::<Vec<_>>()
            }
            _ => Vec::new(),
        })
        .collect()
}

/// The names of the holes in pieces, inside their groups too.
fn hole_names(pieces: &[Piece]) -> Vec<Symbol> {
    pieces
        .iter()
        .flat_map(|piece| match piece {
            Piece::Hole { name, .. } | Piece::Separated { name, .. } => vec![name.clone()],
            Piece::Group {
                name, alternatives, ..
            } => name
                .iter()
                .cloned()
                .chain(
                    alternatives
                        .iter()
                        .flat_map(|alternative| hole_names(alternative)),
                )
                .collect(),
            Piece::Literal(_) => Vec::new(),
        })
        .collect()
}
