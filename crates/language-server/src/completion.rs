// SPDX-FileCopyrightText: 2026 Yiyu Zhou <yiyu@yiyuzhou.io>
//
// SPDX-License-Identifier: GPL-3.0-or-later

//! Completion: the names in scope at the cursor, and after a name and a `.`, the fields of the
//! module or record that the name refers to.  The names come from the latest analysis: those
//! bound at the top level or imported, which the binding table holds with the scopes at the
//! end of the module, offered when they are bound before the cursor or outside the document,
//! and the local names whose scope holds the cursor.  Each name has a kind and, where the
//! checker knows it, its type scheme.

use std::{
    collections::{HashMap, HashSet},
    sync::Arc,
};

use imbl::OrdMap;
use lsp_types::{CompletionItem, CompletionItemKind};
use meta_lisp_diagnostics::{SourceFile, Span};
use meta_lisp_driver::CheckedModule;
use meta_lisp_kernel::{
    Expression, Fragment, Identifier, Pattern, Resolution, Target, TypeTarget, VariableId,
};
use meta_lisp_tree::{Symbol, TokenRules, mixfix_elements};
use meta_lisp_types::{Environment, Row, Scheme, Type};

use crate::{
    changes::Change,
    names::{Occurrence, is_function, record_fields},
    tokens::{Classified, Kind, Region},
};

/// The spelling that separates a qualified name's parts, as in `List.map`.  The protocol needs
/// it before the server reads any notation, to know when to ask for completion, and the server
/// takes it as a separator only where the notation in scope reads it as a delimiter.
pub(crate) const SEPARATOR: &str = ".";

/// What a name followed by the separator reaches.
#[derive(Clone, Debug, Default)]
enum Members {
    #[default]
    None,
    /// The fields of a module's record, with their schemes
    Module(OrdMap<Symbol, Scheme>),
    /// The fields of a record type
    Record(Arc<Row>),
}

impl Members {
    fn of_type(body: &Type) -> Self {
        record_fields(body).map_or(Members::None, |row| Members::Record(row.clone()))
    }

    fn candidates(&self) -> Vec<Candidate> {
        let member = |name: &Symbol, body: &Type, detail: String| Candidate {
            name: name.clone(),
            kind: if is_function(body) {
                CompletionItemKind::FUNCTION
            } else {
                CompletionItemKind::FIELD
            },
            detail: Some(detail),
            members: Members::of_type(body),
            is_type: false,
        };
        match self {
            Members::None => Vec::new(),
            Members::Module(fields) => fields
                .iter()
                .map(|(name, scheme)| member(name, &scheme.body, scheme.to_string()))
                .collect(),
            Members::Record(row) => row
                .fields
                .iter()
                .map(|(name, field)| member(name, field, field.to_string()))
                .collect(),
        }
    }
}

/// A name that completion can offer.
#[derive(Clone, Debug)]
struct Candidate {
    name: Symbol,
    kind: CompletionItemKind,
    detail: Option<String>,
    members: Members,
    /// Whether the name is in the type namespace, where it does not hide a value of its name
    is_type: bool,
}

impl Candidate {
    fn item(&self) -> CompletionItem {
        CompletionItem {
            label: self.name.to_string(),
            kind: Some(self.kind),
            detail: self.detail.clone(),
            ..CompletionItem::default()
        }
    }
}

/// The names that completion offers among some names, in order.
fn sorted<'name>(names: impl Iterator<Item = &'name Symbol>) -> Vec<&'name Symbol> {
    let mut sorted = names.filter(|name| offered(name)).collect::<Vec<_>>();
    sorted.sort();
    sorted
}

/// Whether completion offers a name: the kernel's names, which start with `%`, the hidden
/// functions of macros among them, and the names of mixfix operators, which are written in
/// parts, are left out.
fn offered(name: &Symbol) -> bool {
    !name.starts_with('%') && &**name != "_" && mixfix_elements(name).is_none()
}

/// The candidate for a value that a name refers to.
fn value(
    name: &Symbol,
    target: &Target,
    environment: &Environment,
    schemes: &HashMap<VariableId, Scheme>,
) -> Option<Candidate> {
    let candidate = |kind, detail, members| Candidate {
        name: name.clone(),
        kind,
        detail,
        members,
        is_type: false,
    };
    match target {
        Target::Variable(id) => Some(variable(name, schemes.get(id))),
        Target::Constructor(info) => Some(candidate(
            CompletionItemKind::ENUM_MEMBER,
            environment
                .constructors
                .get(&info.id)
                .map(ToString::to_string),
            Members::None,
        )),
        Target::Module(module) => Some(candidate(
            CompletionItemKind::MODULE,
            None,
            environment
                .modules
                .get(module)
                .cloned()
                .map_or(Members::None, Members::Module),
        )),
        Target::Macro { function, .. } => Some(candidate(
            CompletionItemKind::FUNCTION,
            schemes
                .get(function)
                .map(|scheme| format!("macro {scheme}")),
            Members::None,
        )),
        Target::Primitive(_)
        | Target::PrimitiveRecord(_)
        | Target::Form(_)
        | Target::ModuleField(..)
        | Target::Hidden => None,
    }
}

/// The candidate for a variable, a function or another value by its type.
fn variable(name: &Symbol, scheme: Option<&Scheme>) -> Candidate {
    let is_function = scheme.is_some_and(|scheme| is_function(&scheme.body));
    Candidate {
        name: name.clone(),
        kind: if is_function {
            CompletionItemKind::FUNCTION
        } else {
            CompletionItemKind::VARIABLE
        },
        detail: scheme.map(ToString::to_string),
        members: scheme.map_or(Members::None, |scheme| Members::of_type(&scheme.body)),
        is_type: false,
    }
}

/// The candidate for a type that a name refers to.
fn type_name(name: &Symbol, target: &TypeTarget) -> Option<Candidate> {
    let kind = match target {
        TypeTarget::Data(_) => CompletionItemKind::ENUM,
        TypeTarget::Kernel(_) | TypeTarget::Alias(_) => CompletionItemKind::STRUCT,
        TypeTarget::Parameter(_) | TypeTarget::Hidden => return None,
    };
    Some(Candidate {
        name: name.clone(),
        kind,
        detail: None,
        members: Members::None,
        is_type: true,
    })
}

/// What completion knows of a document, by byte offsets in the text that was analysed.
#[derive(Clone, Debug, Default)]
pub(crate) struct Completion {
    /// The names bound at the top level or imported, each with where it is bound when that is
    /// in the document
    names: Vec<(Option<usize>, Candidate)>,
    /// The local names, each with the stretch where it is in scope
    locals: Vec<((usize, usize), Candidate)>,
}

/// What finding the local names of a module needs.
struct Locals<'module> {
    checked: &'module CheckedModule,
    source: &'module Arc<SourceFile>,
    schemes: &'module HashMap<VariableId, Scheme>,
    /// The variable that a pattern binds at each place
    binders: HashMap<(usize, usize), VariableId>,
}

/// The expressions directly inside an expression.
fn children(expression: &Expression) -> Vec<&Expression> {
    match expression {
        Expression::Name(_)
        | Expression::Literal(..)
        | Expression::Import { .. }
        | Expression::Constructor(..) => Vec::new(),
        Expression::Apply {
            function,
            arguments,
            ..
        } => std::iter::once(function.as_ref())
            .chain(arguments.iter())
            .collect(),
        Expression::Lambda { clauses, .. } => clauses
            .iter()
            .flat_map(|clause| {
                clause
                    .guard
                    .iter()
                    .map(|guard| &guard.expression)
                    .chain([&clause.body])
            })
            .collect(),
        Expression::Let {
            fragments, body, ..
        } => fragments
            .iter()
            .filter_map(|fragment| match fragment {
                Fragment::Define { value, .. } => Some(value),
                _ => None,
            })
            .chain([body.as_ref()])
            .collect(),
        Expression::Record { fields, .. } => fields.iter().map(|(_, value)| value).collect(),
        Expression::Update { record, fields, .. } => std::iter::once(record.as_ref())
            .chain(fields.iter().map(|(_, value)| value))
            .collect(),
        Expression::Field { record: inner, .. }
        | Expression::Annotate {
            expression: inner, ..
        } => vec![inner.as_ref()],
        Expression::Quote { splices, .. } => splices.iter().collect(),
    }
}

impl Locals<'_> {
    fn place(&self, span: Option<&Span>) -> Option<(usize, usize)> {
        span.filter(|span| Arc::ptr_eq(span.source(), self.source))
            .map(|span| (span.start(), span.end()))
    }

    /// The local names of an expression and of the expressions inside it, each with the
    /// stretch where it is in scope: a clause's parameters in the clause, and a block's
    /// definitions from their names to the end of the block.
    fn of(&self, expression: &Expression) -> Vec<((usize, usize), Candidate)> {
        let here = match expression {
            Expression::Lambda { clauses, .. } => clauses
                .iter()
                .filter_map(|clause| Some((self.place(clause.span.as_ref())?, clause)))
                .flat_map(|(scope, clause)| {
                    clause
                        .patterns
                        .iter()
                        .chain(clause.guard.iter().map(|guard| &guard.pattern))
                        .flat_map(|pattern| self.bound(pattern))
                        .map(move |candidate| (scope, candidate))
                })
                .collect(),
            Expression::Let {
                fragments, span, ..
            } => self
                .place(span.as_ref())
                .map(|(_, end)| {
                    fragments
                        .iter()
                        .filter_map(|fragment| match fragment {
                            Fragment::Define { name, .. } => {
                                let (start, _) = self.place(name.span.as_ref())?;
                                Some(((start, end), self.defined(name)?))
                            }
                            _ => None,
                        })
                        .collect::<Vec<_>>()
                })
                .unwrap_or_default(),
            _ => Vec::new(),
        };
        here.into_iter()
            .chain(
                children(expression)
                    .into_iter()
                    .flat_map(|inner| self.of(inner)),
            )
            .collect()
    }

    /// The variables a pattern binds.
    fn bound(&self, pattern: &Pattern) -> Vec<Candidate> {
        let binder = |name: &Identifier| {
            let place = self.place(name.span.as_ref())?;
            let id = self.binders.get(&place)?;
            Some(variable(&name.name, self.schemes.get(id)))
        };
        match pattern {
            Pattern::Name(name) => binder(name).into_iter().collect(),
            Pattern::As(name, inner) => binder(name).into_iter().chain(self.bound(inner)).collect(),
            Pattern::Group(patterns, _)
            | Pattern::Or(patterns, _)
            | Pattern::Constructor(_, patterns, _) => patterns
                .iter()
                .flat_map(|pattern| self.bound(pattern))
                .collect(),
            Pattern::Annotated(inner, _) => self.bound(inner),
            Pattern::Wildcard(_) | Pattern::Literal(..) => Vec::new(),
        }
    }

    /// The candidate for a block's definition, which the binding table holds.
    fn defined(&self, name: &Identifier) -> Option<Candidate> {
        match self.checked.expanded.exports.bindings.resolve(name) {
            Resolution::Found(binding) => match &binding.target {
                Target::Variable(id) => Some(variable(&name.name, self.schemes.get(id))),
                _ => None,
            },
            _ => None,
        }
    }
}

impl Completion {
    /// What completion knows of a checked module.
    pub(crate) fn of(
        checked: &CheckedModule,
        schemes: &HashMap<VariableId, Scheme>,
        occurrences: &[Occurrence],
    ) -> Self {
        let source = &checked.expanded.source;
        let exports = &checked.expanded.exports;
        let table = &exports.bindings;
        let environment = &checked.types.environment;
        let at_end =
            |name: &Symbol| Identifier::new(name.clone(), exports.final_scopes.clone(), None);
        let bound_at = |span: Option<&Span>| {
            span.filter(|span| Arc::ptr_eq(span.source(), source))
                .map(Span::start)
        };
        let values = sorted(table.value_names()).into_iter().filter_map(|name| {
            match table.resolve(&at_end(name)) {
                Resolution::Found(binding) => Some((
                    bound_at(binding.span.as_ref()),
                    value(name, &binding.target, environment, schemes)?,
                )),
                _ => None,
            }
        });
        let types = sorted(table.type_names()).into_iter().filter_map(|name| {
            match table.resolve_type(&at_end(name)) {
                Resolution::Found(binding) => Some((
                    bound_at(binding.span.as_ref()),
                    type_name(name, &binding.target)?,
                )),
                _ => None,
            }
        });
        let locals = Locals {
            checked,
            source,
            schemes,
            binders: occurrences
                .iter()
                .filter_map(|occurrence| match occurrence {
                    Occurrence::Binder { id, span, .. } => Some(((span.start(), span.end()), *id)),
                    Occurrence::Use { .. } => None,
                })
                .collect(),
        };
        Self {
            names: values.chain(types).collect(),
            locals: locals.of(&checked.expanded.body),
        }
    }

    /// What completion knows in the next version of the text: each place moves with the
    /// change, and a scope that the change touched grows over it.
    pub(crate) fn moved(&self, change: &Change) -> Self {
        Self {
            names: self
                .names
                .iter()
                .map(|(bound_at, candidate)| {
                    let moved = bound_at.map(|offset| change.enclosing(offset, offset).0);
                    (moved, candidate.clone())
                })
                .collect(),
            locals: self
                .locals
                .iter()
                .map(|((start, end), candidate)| {
                    (change.enclosing(*start, *end), candidate.clone())
                })
                .collect(),
        }
    }

    /// What completion offers at an offset of the analysed text: nothing inside a comment or a
    /// string, the members of what a qualified name's parts reach after a separator, and the
    /// names in scope otherwise, the innermost local first.
    pub(crate) fn items(
        &self,
        text: &str,
        at: usize,
        regions: &[Region],
        tokens: &[Classified],
    ) -> Vec<CompletionItem> {
        let inside = tokens.iter().any(|token| match token.kind {
            Kind::Comment => token.start < at && at <= token.end,
            Kind::String => token.start < at && at < token.end,
            _ => false,
        });
        if inside {
            return Vec::new();
        }
        let rules = regions
            .iter()
            .take_while(|region| region.start <= at)
            .last()
            .map(|region| &region.notation.tokens);
        let parts = rules.map_or_else(Vec::new, |rules| qualifiers(text, at, rules));
        let in_scope = self.in_scope(at);
        let candidates = match parts.split_first() {
            None => in_scope,
            Some((first, rest)) => {
                let reached = in_scope
                    .into_iter()
                    .find(|candidate| !candidate.is_type && &*candidate.name == *first)
                    .map(|candidate| candidate.members);
                rest.iter()
                    .try_fold(reached.unwrap_or_default(), |members, part| {
                        members
                            .candidates()
                            .into_iter()
                            .find(|candidate| &*candidate.name == *part)
                            .map(|candidate| candidate.members)
                    })
                    .map_or_else(Vec::new, |members| members.candidates())
            }
        };
        candidates.iter().map(Candidate::item).collect()
    }

    /// The names in scope at an offset, each name once, the innermost local first and then the
    /// names bound at the top level or imported.
    fn in_scope(&self, at: usize) -> Vec<Candidate> {
        let locals = {
            let mut locals = self
                .locals
                .iter()
                .filter(|((start, end), _)| *start <= at && at <= *end)
                .collect::<Vec<_>>();
            // The local whose scope starts last is the innermost
            locals.sort_by_key(|((start, _), _)| std::cmp::Reverse(*start));
            locals.into_iter().map(|(_, candidate)| candidate)
        };
        let names = self
            .names
            .iter()
            .filter(|(bound_at, _)| bound_at.is_none_or(|offset| offset < at))
            .map(|(_, candidate)| candidate);
        let (kept, _) = locals.chain(names).fold(
            (Vec::new(), HashSet::new()),
            |(kept, seen): (Vec<Candidate>, HashSet<(Symbol, bool)>), candidate| {
                let key = (candidate.name.clone(), candidate.is_type);
                if seen.contains(&key) {
                    (kept, seen)
                } else {
                    (
                        kept.into_iter().chain([candidate.clone()]).collect(),
                        seen.into_iter().chain([key]).collect(),
                    )
                }
            },
        );
        kept
    }
}

/// The parts of the qualified name before an offset, outermost first, without the part being
/// written: for `Lisp.Notation.fo` they are `Lisp` and `Notation`, and a name without a
/// separator before it has none.
fn qualifiers<'text>(text: &'text str, at: usize, rules: &TokenRules) -> Vec<&'text str> {
    let separates = rules
        .delimiters
        .iter()
        .any(|delimiter| &**delimiter == SEPARATOR);
    let starts = std::iter::successors(Some(name_start(text, at, rules)), |start| {
        let before = &text[..*start];
        let qualified = separates
            && before.ends_with(SEPARATOR)
            && !before[..before.len() - SEPARATOR.len()].ends_with(SEPARATOR);
        qualified
            .then(|| name_start(text, start - SEPARATOR.len(), rules))
            .filter(|previous| *previous < start - SEPARATOR.len())
    })
    .collect::<Vec<_>>();
    let parts = starts
        .windows(2)
        .map(|pair| &text[pair[1]..pair[0] - SEPARATOR.len()])
        .collect::<Vec<_>>();
    parts.into_iter().rev().collect()
}

/// Where the name that ends at an offset starts: names run back to whitespace, a parenthesis,
/// a quote, or a delimiter or bracket of the token rules.
fn name_start(text: &str, end: usize, rules: &TokenRules) -> usize {
    let separators = rules
        .delimiters
        .iter()
        .chain(
            rules
                .brackets
                .iter()
                .flat_map(|(open, close)| [open, close]),
        )
        .collect::<Vec<_>>();
    text[..end]
        .char_indices()
        .rev()
        .take_while(|(index, character)| {
            let through = &text[..index + character.len_utf8()];
            !character.is_whitespace()
                && !matches!(character, '(' | ')' | '"')
                && !separators
                    .iter()
                    .any(|separator| through.ends_with(&***separator))
        })
        .last()
        .map_or(end, |(index, _)| index)
}

#[cfg(test)]
mod tests {
    use meta_lisp_tree::{NotationScope, TokenRule};

    use super::*;

    fn rules() -> TokenRules {
        NotationScope::starting()
            .tokens
            .with(&TokenRule::Delimiter(".".into()))
            .with(&TokenRule::Delimiter(",".into()))
    }

    #[test]
    fn qualified_names_are_split_at_separators() {
        let rules = rules();
        let text = "x = (Lisp.Notation.fo";
        assert_eq!(qualifiers(text, text.len(), &rules), ["Lisp", "Notation"]);
        let text = "x = Größe.";
        assert_eq!(qualifiers(text, text.len(), &rules), ["Größe"]);
        let text = "x = map";
        assert_eq!(qualifiers(text, text.len(), &rules), Vec::<&str>::new());
        // A separator with nothing before it qualifies nothing
        let text = "x = .fo";
        assert_eq!(qualifiers(text, text.len(), &rules), Vec::<&str>::new());
    }

    #[test]
    fn without_the_delimiter_a_point_is_part_of_a_name() {
        let text = "x = Lisp.Notation";
        let rules = NotationScope::starting().tokens;
        assert_eq!(qualifiers(text, text.len(), &rules), Vec::<&str>::new());
        assert_eq!(name_start(text, text.len(), &rules), 4);
    }
}
