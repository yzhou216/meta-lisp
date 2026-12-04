// SPDX-FileCopyrightText: 2026 Yiyu Zhou <yiyu@yiyuzhou.io>
//
// SPDX-License-Identifier: GPL-3.0-or-later

//! The outline of a document: its top-level definitions, data types with their constructors,
//! aliases, macros, syntax rules and the names it binds to imported modules, each with the
//! stretch it covers, the stretch of its name, and its type scheme where one is known.

use std::{collections::HashMap, sync::Arc};

use lsp_types::{DocumentSymbol, SymbolKind};
use meta_lisp_diagnostics::{SourceFile, Span};
use meta_lisp_driver::CheckedModule;
use meta_lisp_expander::{is_macro_function, macro_function_name};
use meta_lisp_kernel::{
    Binding, Expression, Fragment, Identifier, KernelForm, Resolution, Target, TypeSyntax,
    TypeTarget, VariableId,
};
use meta_lisp_tree::{Piece, Repeat, Syntax, SyntaxKind};
use meta_lisp_types::Scheme;

use crate::{changes::Change, names::is_function, positions::Lines};

/// One entry of a document's outline, by byte offsets in the text that was analysed.
#[derive(Clone, Debug, PartialEq, Eq)]
pub(crate) struct Declaration {
    name: String,
    detail: Option<String>,
    kind: SymbolKind,
    /// What the entry covers, which holds its name
    range: (usize, usize),
    /// Where its name is
    selection: (usize, usize),
    children: Vec<Declaration>,
}

impl Declaration {
    /// The entry in the next version of the text, or `None` when the change touched its name.
    /// An entry whose lines the change touched elsewhere grows to cover the change.
    pub(crate) fn moved(&self, change: &Change) -> Option<Self> {
        let selection = change.kept(self.selection.0, self.selection.1)?;
        let (start, end) = change.enclosing(self.range.0, self.range.1);
        Some(Self {
            name: self.name.clone(),
            detail: self.detail.clone(),
            kind: self.kind,
            range: (start.min(selection.0), end.max(selection.1)),
            selection,
            children: self
                .children
                .iter()
                .filter_map(|child| child.moved(change))
                .collect(),
        })
    }

    /// The entry as the protocol carries it.
    // The protocol's `deprecated` field is itself deprecated, but the type still has it
    #[allow(deprecated)]
    pub(crate) fn symbol(&self, lines: &Lines) -> DocumentSymbol {
        DocumentSymbol {
            name: self.name.clone(),
            detail: self.detail.clone(),
            kind: self.kind,
            tags: None,
            deprecated: None,
            range: lines.range(self.range.0, self.range.1),
            selection_range: lines.range(self.selection.0, self.selection.1),
            children: (!self.children.is_empty()).then(|| {
                self.children
                    .iter()
                    .map(|child| child.symbol(lines))
                    .collect()
            }),
        }
    }
}

/// What the outline of a checked module needs.
pub(crate) struct Outliner<'module> {
    checked: &'module CheckedModule,
    source: &'module Arc<SourceFile>,
    schemes: &'module HashMap<VariableId, Scheme>,
}

/// The offsets that cover every span given.
fn covering<'span>(spans: impl IntoIterator<Item = &'span Span>) -> Option<(usize, usize)> {
    spans
        .into_iter()
        .map(|span| (span.start(), span.end()))
        .reduce(|(start, end), (other_start, other_end)| {
            (start.min(other_start), end.max(other_end))
        })
}

impl<'module> Outliner<'module> {
    pub(crate) fn new(
        checked: &'module CheckedModule,
        schemes: &'module HashMap<VariableId, Scheme>,
    ) -> Self {
        Self {
            checked,
            source: &checked.expanded.source,
            schemes,
        }
    }

    fn in_document(&self, span: &Span) -> bool {
        Arc::ptr_eq(span.source(), self.source)
    }

    /// A stretch without the blank lines and spaces at its end, which the place of a
    /// definition with an indented block holds.
    fn trimmed(&self, (start, end): (usize, usize)) -> (usize, usize) {
        let text = self.source.text();
        (start, start + text[start..end].trim_end().len())
    }

    /// The outline of the module, in the order of its lines.
    pub(crate) fn outline(&self) -> Vec<Declaration> {
        let fragments = match &self.checked.expanded.body {
            Expression::Let { fragments, .. } => fragments.to_vec(),
            _ => Vec::new(),
        };
        // A signature belongs to the outline entry of its definition
        let signatures = fragments
            .iter()
            .filter_map(|fragment| match fragment {
                Fragment::Signature {
                    name,
                    span: Some(span),
                    ..
                } => Some((self.variable(name)?, span)),
                _ => None,
            })
            .collect::<HashMap<_, _>>();
        fragments
            .iter()
            .filter_map(|fragment| self.declaration(fragment, &signatures))
            .collect()
    }

    /// The variable a name in the value namespace refers to.
    fn variable(&self, name: &Identifier) -> Option<VariableId> {
        match self.checked.expanded.exports.bindings.resolve(name) {
            Resolution::Found(Binding {
                target: Target::Variable(id),
                ..
            }) => Some(*id),
            _ => None,
        }
    }

    fn scheme(&self, name: &Identifier) -> Option<&Scheme> {
        self.variable(name).and_then(|id| self.schemes.get(&id))
    }

    /// The offsets of a name's place in the document.
    fn place(&self, name: &Identifier) -> Option<(usize, usize)> {
        name.span
            .as_ref()
            .filter(|span| self.in_document(span))
            .map(|span| (span.start(), span.end()))
    }

    fn declaration(
        &self,
        fragment: &Fragment,
        signatures: &HashMap<VariableId, &Span>,
    ) -> Option<Declaration> {
        match fragment {
            Fragment::Define { name, value, span } => {
                let selection = self.place(name)?;
                let clauses = match value {
                    Expression::Lambda { clauses, .. } => clauses
                        .iter()
                        .filter_map(|clause| clause.span.as_ref())
                        .collect(),
                    _ => Vec::new(),
                };
                let signature = self
                    .variable(name)
                    .and_then(|id| signatures.get(&id).copied());
                let range = covering(
                    span.iter()
                        .chain(clauses)
                        .chain(signature)
                        .filter(|span| self.in_document(span)),
                )
                .unwrap_or(selection);
                let scheme = self.scheme(name);
                let hidden = macro_function_name("");
                let (name, kind, detail) = match name.name.strip_prefix(hidden.as_str()) {
                    Some(macro_name) if is_macro_function(&name.name) => (
                        macro_name.to_owned(),
                        SymbolKind::FUNCTION,
                        Some(scheme.map_or_else(
                            || "macro".to_owned(),
                            |scheme| format!("macro {scheme}"),
                        )),
                    ),
                    _ => {
                        let kind = if scheme.is_some_and(|scheme| is_function(&scheme.body))
                            || matches!(value, Expression::Lambda { .. })
                        {
                            SymbolKind::FUNCTION
                        } else {
                            SymbolKind::VARIABLE
                        };
                        (name.name.to_string(), kind, scheme.map(ToString::to_string))
                    }
                };
                Some(entry(
                    name,
                    detail,
                    kind,
                    self.trimmed(range),
                    selection,
                    Vec::new(),
                ))
            }
            Fragment::Data(data) => {
                let selection = self.place(&data.name)?;
                let constructors = data
                    .constructors
                    .iter()
                    .filter_map(|constructor| {
                        let selection = self.place(&constructor.name)?;
                        let fields = constructor.fields.iter().filter_map(TypeSyntax::span);
                        let range = covering(
                            constructor
                                .name
                                .span
                                .iter()
                                .chain(fields)
                                .filter(|span| self.in_document(span)),
                        )
                        .unwrap_or(selection);
                        let detail = self
                            .checked
                            .types
                            .environment
                            .constructors
                            .get(&constructor.info.id)
                            .map(ToString::to_string);
                        Some(entry(
                            constructor.name.name.to_string(),
                            detail,
                            SymbolKind::ENUM_MEMBER,
                            range,
                            selection,
                            Vec::new(),
                        ))
                    })
                    .collect();
                let range = data
                    .span
                    .as_ref()
                    .filter(|span| self.in_document(span))
                    .map_or(selection, |span| self.trimmed((span.start(), span.end())));
                Some(entry(
                    data.name.name.to_string(),
                    None,
                    SymbolKind::ENUM,
                    range,
                    selection,
                    constructors,
                ))
            }
            Fragment::Module { name, path, span } => {
                let selection = self.place(name)?;
                let range = span
                    .as_ref()
                    .filter(|span| self.in_document(span))
                    .map_or(selection, |span| (span.start(), span.end()));
                Some(entry(
                    name.name.to_string(),
                    Some(path.to_string()),
                    SymbolKind::MODULE,
                    range,
                    selection,
                    Vec::new(),
                ))
            }
            Fragment::Step {
                form,
                syntax,
                notation,
                span: Some(span),
                ..
            } if self.in_document(span) => {
                let range = self.trimmed((span.start(), span.end()));
                let form = KernelForm::ALL
                    .into_iter()
                    .find(|kernel| kernel.name() == &**form);
                match (form, syntax.as_group()) {
                    (Some(KernelForm::Alias), Some([_, new, existing])) => {
                        self.alias(new, existing, range)
                    }
                    (Some(KernelForm::Syntax), _) => {
                        let rule = notation
                            .rules
                            .iter()
                            .find(|rule| rule.origin.as_ref() == Some(span))?;
                        Some(entry(
                            pieces(&rule.pieces),
                            Some(rule.category.to_string()),
                            SymbolKind::OPERATOR,
                            range,
                            range,
                            Vec::new(),
                        ))
                    }
                    _ => None,
                }
            }
            Fragment::Signature { .. } | Fragment::Step { .. } => None,
        }
    }

    /// An alias: of a type, with its name and parameters in a group, whose detail is the type
    /// it stands for as written, or of another name, whose detail is that name's scheme.
    fn alias(&self, new: &Syntax, existing: &Syntax, range: (usize, usize)) -> Option<Declaration> {
        let named = first_name(new)?;
        let selection = self.place(&named)?;
        if new.as_group().is_some() {
            let aliased = existing
                .span
                .as_ref()
                .filter(|span| self.in_document(span))
                .map(|span| span.text().to_owned());
            return Some(entry(
                named.name.to_string(),
                aliased,
                SymbolKind::STRUCT,
                range,
                selection,
                Vec::new(),
            ));
        }
        let existing = first_name(existing)?;
        let bindings = &self.checked.expanded.exports.bindings;
        let (kind, detail) = match bindings.resolve(&existing) {
            Resolution::Found(binding) => match &binding.target {
                Target::Variable(id) => {
                    let scheme = self.schemes.get(id);
                    let kind = if scheme.is_some_and(|scheme| is_function(&scheme.body)) {
                        SymbolKind::FUNCTION
                    } else {
                        SymbolKind::VARIABLE
                    };
                    (kind, scheme.map(ToString::to_string))
                }
                Target::Constructor(info) => (
                    SymbolKind::ENUM_MEMBER,
                    self.checked
                        .types
                        .environment
                        .constructors
                        .get(&info.id)
                        .map(ToString::to_string),
                ),
                Target::Module(_) => (SymbolKind::MODULE, None),
                _ => (SymbolKind::VARIABLE, None),
            },
            Resolution::Unbound | Resolution::Ambiguous(_) => {
                match bindings.resolve_type(&existing) {
                    Resolution::Found(Binding {
                        target: TypeTarget::Kernel(_) | TypeTarget::Data(_) | TypeTarget::Alias(_),
                        ..
                    }) => (SymbolKind::STRUCT, None),
                    _ => (SymbolKind::VARIABLE, None),
                }
            }
        };
        Some(entry(
            named.name.to_string(),
            detail,
            kind,
            range,
            selection,
            Vec::new(),
        ))
    }
}

fn entry(
    name: String,
    detail: Option<String>,
    kind: SymbolKind,
    range: (usize, usize),
    selection: (usize, usize),
    children: Vec<Declaration>,
) -> Declaration {
    Declaration {
        name,
        detail,
        kind,
        // The protocol wants the name inside what the entry covers
        range: (range.0.min(selection.0), range.1.max(selection.1)),
        selection,
        children,
    }
}

/// The first name in a tree, as an identifier with its scopes and place.
fn first_name(syntax: &Syntax) -> Option<Identifier> {
    match &syntax.kind {
        SyntaxKind::Name(name) => Some(Identifier::new(
            name.clone(),
            syntax.scopes.clone(),
            syntax.span.clone(),
        )),
        SyntaxKind::Group(items) => items.iter().find_map(first_name),
        _ => None,
    }
}

/// A syntax rule's pieces as its outline entry names it: its literals as they are spelled, and
/// its holes by their names, with the marks of their repetition.
fn pieces(pieces: &[Piece]) -> String {
    let repeated = |text: String, repeat: &Repeat| match repeat {
        Repeat::One => text,
        Repeat::Optional => format!("{text}?"),
        Repeat::ZeroOrMore => format!("{text}*"),
        Repeat::OneOrMore => format!("{text}+"),
    };
    pieces
        .iter()
        .map(|piece| match piece {
            Piece::Literal(text) => text.to_string(),
            Piece::Hole { name, repeat, .. } => repeated(name.to_string(), repeat),
            Piece::Separated { name, .. } => name.to_string(),
            Piece::Group {
                name: Some(name),
                repeat,
                ..
            } => repeated(name.to_string(), repeat),
            Piece::Group {
                name: None,
                alternatives,
                repeat,
            } => {
                let first = alternatives
                    .first()
                    .map(|alternative| self::pieces(alternative))
                    .unwrap_or_default();
                repeated(format!("({first})"), repeat)
            }
        })
        .collect::<Vec<_>>()
        .join(" ")
}
