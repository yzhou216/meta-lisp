// SPDX-FileCopyrightText: 2026 Yiyu Zhou <yiyu@yiyuzhou.io>
//
// SPDX-License-Identifier: GPL-3.0-or-later

//! What the server learns from checking one version of a document: its diagnostics in the
//! protocol's form, an index of the places that hover and go to definition answer for, and
//! what each token is.  Every place that hover and go to definition answer for is a protocol
//! range in the version that was checked, so answering is a lookup; tokens are kept by byte
//! offsets with the text they are in, so that the next version can keep those an edit leaves
//! alone when it does not check.

use std::{collections::HashMap, path::PathBuf, sync::Arc};

use lsp_types::{
    DiagnosticRelatedInformation, DiagnosticSeverity, Location, NumberOrString, Position, Range,
    Uri,
};
use meta_lisp_diagnostics::{Diagnostic, Severity, SourceFile, Span};
use meta_lisp_driver::CheckedModule;
use meta_lisp_tree::NotationScope;

use crate::{
    changes::Change,
    completion::Completion,
    names::{self, Classifier, Occurrence},
    positions::{Lines, uri_of},
    symbols::{Declaration, Outliner},
    tokens::{self, Classified, Names, Region},
};

/// The name the protocol shows as the source of every diagnostic.
const SOURCE: &str = "mlisp";

/// A document as one check saw it.
pub(crate) struct Document<'check> {
    pub(crate) uri: &'check Uri,
    /// The name that the document's spans give its file
    pub(crate) name: &'check str,
    pub(crate) text: &'check Arc<str>,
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
    /// The text that was checked, which the byte offsets below count in
    pub(crate) text: Arc<str>,
    /// What each token is, in order
    pub(crate) tokens: Vec<Classified>,
    /// The notation each part of the text was read with
    pub(crate) regions: Vec<Region>,
    /// The outline of the document
    pub(crate) symbols: Vec<Declaration>,
    /// The names that completion offers
    pub(crate) completion: Completion,
}

impl Analysis {
    /// The analysis of a document that could not be checked at all, which has nothing but
    /// diagnostics.
    pub(crate) fn failed(diagnostics: Vec<lsp_types::Diagnostic>) -> Self {
        Self {
            diagnostics,
            ..Self::default()
        }
    }

    /// The analysis of a version of a document that did not check, from its diagnostics and
    /// what can be kept of the analysis before.  Its comments, strings and numbers are read
    /// afresh, with the notation the analysis before had where the change keeps it, or with
    /// the notation the document starts in when there is no analysis before; its other tokens
    /// are those of the analysis before that the change leaves alone.  It has no hovers or
    /// definitions, since no types or bindings are known for the new text.  Its outline is that
    /// of the analysis before, without the entries whose names the change touched, and it
    /// completes the names that the analysis before knew, with their places moved.
    pub(crate) fn unchecked(
        diagnostics: Vec<lsp_types::Diagnostic>,
        name: &str,
        text: &Arc<str>,
        before: Option<&Analysis>,
        starting: impl FnOnce() -> Option<NotationScope>,
    ) -> Self {
        let change = before.map(|before| Change::between(&before.text, text));
        let regions = match (before, &change) {
            (Some(before), Some(change)) if !before.regions.is_empty() => {
                tokens::moved_regions(&before.regions, change)
            }
            _ => starting()
                .map(|notation| Region {
                    start: 0,
                    notation: Arc::new(notation),
                })
                .into_iter()
                .collect(),
        };
        let source = SourceFile::new(name, text.as_ref());
        let kept = before.zip(change.as_ref());
        Self {
            diagnostics,
            tokens: tokens::unchecked(
                &source,
                &regions,
                kept.map(|(before, change)| (before.tokens.as_slice(), change)),
            ),
            text: text.clone(),
            regions,
            symbols: kept
                .map(|(before, change)| {
                    before
                        .symbols
                        .iter()
                        .filter_map(|symbol| symbol.moved(change))
                        .collect()
                })
                .unwrap_or_default(),
            completion: kept
                .map(|(before, change)| before.completion.moved(change))
                .unwrap_or_default(),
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

fn typed(name: &str, scheme: &impl std::fmt::Display) -> String {
    format!("```{SOURCE}\n{name} : {scheme}\n```")
}

/// The analysis of a document that checked: its warnings, the types of the names in it, where
/// those names were bound, its macro calls with their expansions, and what each of its tokens
/// is.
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
    let places = names::binding_places(checked);
    let occurrences = names::module_occurrences(checked);
    // Definitions are not in the resolved terms with the places of their names, so those of
    // the document come from the binding table
    let defined = places.iter().filter_map(|(id, places)| {
        let span = names::definition_place(places)?;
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
            let head = expansion
                .head
                .span
                .as_ref()
                .filter(|head| in_document(head))?;
            Some((head, expansion))
        })
        .collect::<Vec<_>>();
    let expansions = macro_calls.iter().map(|(head, expansion)| {
        (
            here(head),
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
                .and_then(|places| names::definition_place(places))
                .or_else(|| binders.get(&id).copied())?;
            Some((here(span), location(document, bound)?))
        })
        .collect();
    let in_library = |span: &Span| (document.files)(span.source().path()).is_none();
    let classifier = Classifier::new(checked, &schemes, &places, &occurrences, &in_library);
    let names = Names {
        named: classifier.named(&occurrences),
        macro_heads: macro_calls
            .iter()
            .map(|(head, _)| (head.start(), head.end()))
            .collect(),
    };
    let stretches = checked
        .expanded
        .readings
        .iter()
        .filter(|reading| in_document(&reading.span))
        .map(|reading| {
            (
                reading.span.start(),
                reading.span.end(),
                reading.notation.clone(),
            )
        })
        .collect::<Vec<_>>();
    let regions = tokens::regions(&stretches, source.text().len(), &checked.expanded.notation);
    Analysis {
        diagnostics: warnings
            .iter()
            .filter(|warning| warning.span.as_ref().is_some_and(in_document))
            .map(|warning| diagnostic(document, warning))
            .collect(),
        hovers: expansions.chain(types).collect(),
        definitions,
        text: document.text.clone(),
        tokens: tokens::classified(source, &regions, &names),
        regions,
        symbols: Outliner::new(checked, &schemes).outline(),
        completion: Completion::of(checked, &schemes, &occurrences),
    }
}
