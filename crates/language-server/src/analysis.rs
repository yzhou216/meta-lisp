// SPDX-FileCopyrightText: 2026 Yiyu Zhou <yiyu@yiyuzhou.io>
//
// SPDX-License-Identifier: GPL-3.0-or-later

//! What the server learns from checking one version of a document: its diagnostics in the
//! protocol's form, and an index of the places that hover, go to definition and semantic
//! tokens answer for.  Every place is a protocol range in the version that was checked, so
//! answering a request is a lookup.

use std::{collections::HashMap, path::PathBuf, sync::Arc};

use lsp_types::{
    DiagnosticRelatedInformation, DiagnosticSeverity, Location, NumberOrString, Position, Range,
    Uri,
};
use meta_lisp_diagnostics::{Diagnostic, Severity, SourceFile, Span};
use meta_lisp_driver::CheckedModule;
use meta_lisp_kernel::{Target, VariableId};
use meta_lisp_resolver::{Clause, Group, Pattern, Term};
use meta_lisp_tree::Symbol;

use crate::positions::{Lines, uri_of};

/// The name the protocol shows as the source of every diagnostic.
const SOURCE: &str = "mlisp";

/// A document as one check saw it.
pub(crate) struct Document<'check> {
    pub(crate) uri: &'check Uri,
    /// The name that the document's spans give its file
    pub(crate) name: &'check str,
    pub(crate) lines: &'check Lines<'check>,
    /// The path of the file that spans give a name, or `None` for a module of the bundled
    /// library, which has no file
    pub(crate) files: &'check dyn Fn(&str) -> Option<PathBuf>,
}

/// What one check of a document found.
#[derive(Clone, Debug, Default)]
pub(crate) struct Analysis {
    pub(crate) diagnostics: Vec<lsp_types::Diagnostic>,
    /// Markdown to show on hover, with the range each covers, macro calls first
    pub(crate) hovers: Vec<(Range, String)>,
    /// Where each name that refers to a binding with a place was bound
    pub(crate) definitions: Vec<(Range, Location)>,
    /// The heads of macro calls, which semantic tokens mark
    pub(crate) macro_heads: Vec<Range>,
}

impl Analysis {
    /// The analysis of a document that could not be checked, which has nothing but
    /// diagnostics.
    pub(crate) fn failed(diagnostics: Vec<lsp_types::Diagnostic>) -> Self {
        Self {
            diagnostics,
            ..Self::default()
        }
    }

    /// The hover text at a position: that of the smallest range around it.
    pub(crate) fn hover(&self, position: Position) -> Option<(Range, String)> {
        innermost(&self.hovers, position).cloned()
    }

    /// Where the name at a position was bound.
    pub(crate) fn definition(&self, position: Position) -> Option<Location> {
        innermost(&self.definitions, position).map(|(_, location)| location.clone())
    }
}

/// The entry whose range is the smallest that holds a position, or the first such entry when
/// several are equally small.  A range holds the position just after its end, where an editor
/// puts the cursor after typing a name.
fn innermost<T>(entries: &[(Range, T)], position: Position) -> Option<&(Range, T)> {
    entries
        .iter()
        .filter(|(range, _)| range.start <= position && position <= range.end)
        .min_by_key(|(range, _)| {
            (
                range.end.line - range.start.line,
                range.end.character.saturating_sub(range.start.character),
            )
        })
}

/// Where a span lies, for the protocol: in the document with the URI the client gave it, or in
/// another file of the project.  A span in the bundled library has no file, so it has no
/// location.
fn location(document: &Document, span: &Span) -> Option<Location> {
    let source = span.source();
    if source.path() == document.name {
        let place = document.lines.range(span.start(), span.end());
        Some(Location::new(document.uri.clone(), place))
    } else {
        let path = (document.files)(source.path())?;
        let place = Lines::new(source.text()).range(span.start(), span.end());
        Some(Location::new(uri_of(&path)?, place))
    }
}

/// A diagnostic as the protocol carries it.  The span gives the range when it lies in the
/// document, and the start of the document otherwise.  The notes explain what the span shows,
/// so they are the related information at the span, as they are the label of the span when
/// the command-line tool draws the diagnostic; a span in another file is related information
/// even without notes, so that the editor can show where the problem is, and the message names
/// the place as the command-line tool does.  When the span has no location, the notes follow
/// the message instead, and the hint always ends it.
pub(crate) fn diagnostic(document: &Document, diagnostic: &Diagnostic) -> lsp_types::Diagnostic {
    let place = diagnostic
        .span
        .as_ref()
        .and_then(|span| location(document, span));
    let in_document = place
        .as_ref()
        .filter(|place| place.uri == *document.uri)
        .map(|place| place.range);
    let related = place
        .filter(|place| !diagnostic.notes.is_empty() || place.uri != *document.uri)
        .map(|place| DiagnosticRelatedInformation {
            location: place,
            message: if diagnostic.notes.is_empty() {
                diagnostic.message.clone()
            } else {
                diagnostic.notes.join("\n")
            },
        });
    let notes = diagnostic
        .notes
        .iter()
        .filter(|_| related.is_none() && in_document.is_none());
    // Editors that show no related information still show where a problem elsewhere lies
    let elsewhere = diagnostic
        .span
        .as_ref()
        .filter(|_| in_document.is_none())
        .map(|span| {
            let location = span.location();
            let file = span.source().path();
            format!("at {file}:{}:{}", location.line, location.column)
        });
    let message = std::iter::once(diagnostic.message.clone())
        .chain(notes.cloned())
        .chain(elsewhere)
        .chain(diagnostic.hint.iter().map(|hint| format!("help: {hint}")))
        .collect::<Vec<_>>()
        .join("\n");
    lsp_types::Diagnostic {
        range: in_document.unwrap_or_default(),
        severity: Some(match diagnostic.severity {
            Severity::Error => DiagnosticSeverity::ERROR,
            Severity::Warning => DiagnosticSeverity::WARNING,
        }),
        code: Some(NumberOrString::String(diagnostic.code.to_owned())),
        source: Some(SOURCE.to_owned()),
        message,
        related_information: related.map(|related| vec![related]),
        ..lsp_types::Diagnostic::default()
    }
}

/// Where a name occurs in resolved terms: where it refers to a variable, or where it binds one.
enum Occurrence<'term> {
    Use {
        id: VariableId,
        name: &'term Symbol,
        span: &'term Span,
    },
    Binder {
        id: VariableId,
        name: &'term Symbol,
        span: &'term Span,
    },
}

impl Occurrence<'_> {
    fn parts(&self) -> (VariableId, &Symbol, &Span) {
        match self {
            Occurrence::Use { id, name, span } | Occurrence::Binder { id, name, span } => {
                (*id, name, span)
            }
        }
    }
}

fn term_occurrences(term: &Term) -> Vec<Occurrence<'_>> {
    match term {
        Term::Variable {
            id,
            name,
            span: Some(span),
        } => vec![Occurrence::Use {
            id: *id,
            name,
            span,
        }],
        Term::Variable { span: None, .. }
        | Term::Constructor(..)
        | Term::Primitive(..)
        | Term::PrimitiveRecord(_)
        | Term::Module(_)
        | Term::Literal(..) => Vec::new(),
        Term::Apply {
            function,
            arguments,
            ..
        } => std::iter::once(function.as_ref())
            .chain(arguments.iter())
            .flat_map(term_occurrences)
            .collect(),
        Term::Lambda(lambda) => lambda.clauses.iter().flat_map(clause_occurrences).collect(),
        Term::Let { groups, body } => groups
            .iter()
            .flat_map(group_occurrences)
            .chain(term_occurrences(body))
            .collect(),
        Term::Record { fields, .. } => fields
            .iter()
            .flat_map(|(_, field)| term_occurrences(field))
            .collect(),
        Term::Update { record, fields, .. } => term_occurrences(record)
            .into_iter()
            .chain(fields.iter().flat_map(|(_, field)| term_occurrences(field)))
            .collect(),
        Term::Field { record: inner, .. }
        | Term::Annotate { term: inner, .. }
        | Term::Delay(inner)
        | Term::Force(inner) => term_occurrences(inner),
        Term::Quote { splices, .. } => splices.iter().flat_map(term_occurrences).collect(),
    }
}

fn clause_occurrences(clause: &Clause) -> Vec<Occurrence<'_>> {
    let guard = clause.guard.iter().flat_map(|guard| {
        term_occurrences(&guard.expression)
            .into_iter()
            .chain(pattern_occurrences(&guard.pattern))
    });
    clause
        .patterns
        .iter()
        .flat_map(pattern_occurrences)
        .chain(guard)
        .chain(term_occurrences(&clause.body))
        .collect()
}

fn binding<'term>(
    id: VariableId,
    name: &'term meta_lisp_kernel::Identifier,
) -> Option<Occurrence<'term>> {
    name.span.as_ref().map(|span| Occurrence::Binder {
        id,
        name: &name.name,
        span,
    })
}

fn pattern_occurrences(pattern: &Pattern) -> Vec<Occurrence<'_>> {
    match pattern {
        Pattern::Variable { id, name } => binding(*id, name).into_iter().collect(),
        Pattern::As { id, name, pattern } => binding(*id, name)
            .into_iter()
            .chain(pattern_occurrences(pattern))
            .collect(),
        Pattern::Wildcard(_) | Pattern::Literal(..) => Vec::new(),
        Pattern::Constructor { arguments, .. } => {
            arguments.iter().flat_map(pattern_occurrences).collect()
        }
        Pattern::Or { alternatives, .. } => {
            alternatives.iter().flat_map(pattern_occurrences).collect()
        }
        Pattern::Annotated { pattern, .. } => pattern_occurrences(pattern),
    }
}

/// The occurrences in a recursive group's definitions.  A definition's own place is its whole
/// line, so the binding table gives the place of its name instead.
fn group_occurrences(group: &Group) -> Vec<Occurrence<'_>> {
    group
        .functions
        .iter()
        .chain(&group.values)
        .flat_map(|definition| term_occurrences(&definition.value))
        .collect()
}

/// Where each variable of a module was bound, by the places in the module's binding table that
/// bind a name to it.  The table also holds the names that `open` binds, at the place of the
/// `open`, so a place whose text is the name itself, as the place of a definition's name is,
/// comes first.
fn binding_places(checked: &CheckedModule) -> HashMap<VariableId, Vec<(Symbol, Span)>> {
    let table = &checked.expanded.exports.bindings;
    let places = table.value_names().flat_map(|name| {
        table.value_bindings(name).filter_map(move |binding| {
            match (&binding.target, &binding.span) {
                (Target::Variable(id), Some(span)) => Some((*id, (name.clone(), span.clone()))),
                _ => None,
            }
        })
    });
    places.fold(HashMap::new(), |places, (id, place)| {
        let mut places = places;
        places.entry(id).or_insert_with(Vec::new).push(place);
        places
    })
}

/// The place that a variable was defined at, among the places that bind it.
fn definition_place(places: &[(Symbol, Span)]) -> Option<&Span> {
    places
        .iter()
        .find(|(name, span)| span.text() == &**name)
        .or_else(|| {
            places
                .iter()
                .min_by_key(|(_, span)| span.end() - span.start())
        })
        .map(|(_, span)| span)
}

fn typed(name: &str, scheme: &impl std::fmt::Display) -> String {
    format!("```{SOURCE}\n{name} : {scheme}\n```")
}

/// The analysis of a document that checked: its warnings, the types of the names in it, where
/// those names were bound, and its macro calls with their expansions.
pub(crate) fn checked(
    document: &Document,
    checked: &CheckedModule,
    warnings: &[Diagnostic],
) -> Analysis {
    let source: &Arc<SourceFile> = &checked.expanded.source;
    let in_document = |span: &Span| Arc::ptr_eq(span.source(), source);
    let here = |span: &Span| document.lines.range(span.start(), span.end());
    // The environment holds the schemes of the module's definitions and of what it imports,
    // and the elaboration the types of its local variables
    let schemes = checked
        .types
        .environment
        .values
        .iter()
        .map(|(id, scheme)| (*id, scheme.clone()))
        .chain(checked.types.elaboration.bound_types())
        .collect::<HashMap<_, _>>();
    let places = binding_places(checked);
    let occurrences = checked
        .resolved
        .groups
        .iter()
        .flat_map(group_occurrences)
        .chain(term_occurrences(&checked.resolved.body))
        .collect::<Vec<_>>();
    // Definitions are not in the resolved terms with the places of their names, so those of
    // the document come from the binding table
    let defined = places.iter().filter_map(|(id, places)| {
        let span = definition_place(places)?;
        let (name, _) = places.iter().find(|(_, place)| place == span)?;
        in_document(span).then_some((*id, name, span))
    });
    let named = occurrences
        .iter()
        .map(Occurrence::parts)
        .chain(defined)
        .filter(|(_, _, span)| in_document(span))
        .collect::<Vec<_>>();
    let macro_calls = checked
        .expanded
        .expansions
        .iter()
        .filter_map(|expansion| {
            let head = expansion.head.as_ref().filter(|head| in_document(head))?;
            Some((here(head), expansion))
        })
        .collect::<Vec<_>>();
    let expansions = macro_calls.iter().map(|(head, expansion)| {
        (
            *head,
            format!(
                "Expands to\n\n```{SOURCE}\n{}\n```",
                meta_lisp_tree::render(&expansion.result)
            ),
        )
    });
    let types = named.iter().filter_map(|(id, name, span)| {
        schemes
            .get(id)
            .map(|scheme| (here(span), typed(name, scheme)))
    });
    // Patterns bind names that the binding table may not hold, at the places of the names
    let binders = occurrences
        .iter()
        .rev()
        .filter_map(|occurrence| match occurrence {
            Occurrence::Binder { id, span, .. } => Some((*id, *span)),
            Occurrence::Use { .. } => None,
        })
        .collect::<HashMap<_, _>>();
    let definitions = occurrences
        .iter()
        .filter_map(|occurrence| match occurrence {
            Occurrence::Use { id, span, .. } if in_document(span) => Some((*id, *span)),
            _ => None,
        })
        .filter_map(|(id, span)| {
            let bound = places
                .get(&id)
                .and_then(|places| definition_place(places))
                .or_else(|| binders.get(&id).copied())?;
            Some((here(span), location(document, bound)?))
        })
        .collect();
    Analysis {
        diagnostics: warnings
            .iter()
            .filter(|warning| warning.span.as_ref().is_some_and(in_document))
            .map(|warning| diagnostic(document, warning))
            .collect(),
        hovers: expansions.chain(types).collect(),
        definitions,
        macro_heads: macro_calls.iter().map(|(head, _)| *head).collect(),
    }
}
