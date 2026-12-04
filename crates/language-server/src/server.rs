// SPDX-FileCopyrightText: 2026 Yiyu Zhou <yiyu@yiyuzhou.io>
//
// SPDX-License-Identifier: GPL-3.0-or-later

//! What the server knows between messages, and how each message changes it.  Handling an
//! event gives the next state and the effects it calls for, the messages to send and the jobs
//! to start, which the loop in the crate's root delivers.  Nothing here reads or writes.

use std::{path::PathBuf, sync::Arc};

use lsp_server::{ErrorCode, Message, Notification, Request, RequestId, Response};
use lsp_types::{
    CompletionResponse, DidChangeTextDocumentParams, DidCloseTextDocumentParams,
    DidOpenTextDocumentParams, DocumentSymbolResponse, GotoDefinitionResponse, Hover,
    HoverContents, MarkupContent, MarkupKind, PublishDiagnosticsParams, Range, SemanticTokens,
    SemanticTokensRangeParams, SemanticTokensRangeResult, SemanticTokensResult,
    TextDocumentIdentifier, TextDocumentPositionParams, Uri,
    notification::{
        Cancel, DidChangeTextDocument, DidCloseTextDocument, DidOpenTextDocument,
        Notification as _, PublishDiagnostics,
    },
    request::{
        Completion, DocumentSymbolRequest, Formatting, GotoDefinition, HoverRequest, Request as _,
        SemanticTokensFullRequest, SemanticTokensRangeRequest,
    },
};
use serde::{Deserialize, de::DeserializeOwned};

use crate::{
    analysis::Analysis,
    positions::{Lines, path_of},
    tokens,
    worker::{Finished, Job, OpenDocuments},
};

/// Something the server must respond to: a message from the editor, or a finished job.
pub(crate) enum Event {
    Client(Message),
    Finished(Finished),
}

/// What handling an event calls for.
#[derive(Default)]
pub(crate) struct Effects {
    pub(crate) messages: Vec<Message>,
    pub(crate) jobs: Vec<Job>,
}

impl Effects {
    fn message(message: impl Into<Message>) -> Self {
        Self {
            messages: vec![message.into()],
            jobs: Vec::new(),
        }
    }
}

/// An open document.
#[derive(Clone)]
struct Open {
    version: i32,
    /// The file the document holds, or `None` for a document that names no file
    path: Option<PathBuf>,
    text: Arc<str>,
}

/// The open documents and what the latest check of each found.
#[derive(Clone, Default)]
pub(crate) struct State {
    documents: imbl::HashMap<Uri, Open>,
    /// The latest analysis of each document, with the version it is of
    analyses: imbl::HashMap<Uri, (i32, Arc<Analysis>)>,
    /// Requests about documents whose latest version is still being checked, answered once
    /// it is
    waiting: imbl::Vector<Request>,
}

/// The document that a request or notification is about.
#[derive(Deserialize)]
#[serde(rename_all = "camelCase")]
struct About {
    text_document: TextDocumentIdentifier,
}

fn parameters<T: DeserializeOwned>(value: &serde_json::Value) -> Option<T> {
    serde_json::from_value(value.clone()).ok()
}

fn invalid(request: &Request) -> Response {
    Response::new_err(
        request.id.clone(),
        ErrorCode::InvalidParams as i32,
        format!("the parameters of `{}` do not read", request.method),
    )
}

/// The requests that the analysis of a document answers.
fn needs_analysis(method: &str) -> bool {
    [
        HoverRequest::METHOD,
        GotoDefinition::METHOD,
        SemanticTokensFullRequest::METHOD,
        SemanticTokensRangeRequest::METHOD,
        DocumentSymbolRequest::METHOD,
        Completion::METHOD,
    ]
    .contains(&method)
}

impl State {
    pub(crate) fn handle(self, event: Event) -> (Self, Effects) {
        match event {
            Event::Client(Message::Request(request)) => self.request(request),
            Event::Client(Message::Notification(notification)) => self.notification(notification),
            Event::Client(Message::Response(_)) => (self, Effects::default()),
            Event::Finished(Finished::Checked {
                uri,
                version,
                analysis,
            }) => self.checked(uri, version, analysis),
            Event::Finished(Finished::Formatted { request, edits }) => {
                (self, Effects::message(Response::new_ok(request, edits)))
            }
        }
    }

    fn request(self, request: Request) -> (Self, Effects) {
        let about = parameters::<About>(&request.params).map(|about| about.text_document.uri);
        match (request.method.as_str(), about) {
            (method, Some(uri)) if needs_analysis(method) => {
                // A document that holds no file is never checked, so nothing is worth waiting
                // for
                let current = self
                    .documents
                    .get(&uri)
                    .filter(|open| open.path.is_some())
                    .map(|open| open.version);
                let analysis = self
                    .analyses
                    .get(&uri)
                    .filter(|(version, _)| Some(*version) == current)
                    .map(|(_, analysis)| analysis.clone());
                match (current, analysis) {
                    (Some(_), None) => {
                        let waiting = self.waiting.clone() + imbl::Vector::unit(request);
                        (Self { waiting, ..self }, Effects::default())
                    }
                    (_, analysis) => {
                        let response = answer(&request, analysis.as_deref());
                        (self, Effects::message(response))
                    }
                }
            }
            (Formatting::METHOD, Some(uri)) => {
                let job = self
                    .documents
                    .get(&uri)
                    .and_then(|open| open.path.clone())
                    .map(|path| Job::Format {
                        request: request.id.clone(),
                        path,
                        documents: self.open_files(),
                    });
                let effects = match job {
                    Some(job) => Effects {
                        messages: Vec::new(),
                        jobs: vec![job],
                    },
                    None => Effects::message(Response::new_ok(
                        request.id,
                        Vec::<lsp_types::TextEdit>::new(),
                    )),
                };
                (self, effects)
            }
            (method, None) if needs_analysis(method) || method == Formatting::METHOD => {
                let response = invalid(&request);
                (self, Effects::message(response))
            }
            (method, _) => {
                let response = Response::new_err(
                    request.id.clone(),
                    ErrorCode::MethodNotFound as i32,
                    format!("the server does not handle `{method}`"),
                );
                (self, Effects::message(response))
            }
        }
    }

    fn notification(self, notification: Notification) -> (Self, Effects) {
        match notification.method.as_str() {
            DidOpenTextDocument::METHOD => {
                match parameters::<DidOpenTextDocumentParams>(&notification.params) {
                    Some(opened) => {
                        let document = opened.text_document;
                        self.edited(document.uri, document.version, document.text)
                    }
                    None => (self, Effects::default()),
                }
            }
            DidChangeTextDocument::METHOD => {
                // The server asks for whole documents, so the last change holds all the text
                let changed = parameters::<DidChangeTextDocumentParams>(&notification.params)
                    .and_then(|changed| {
                        let text = changed.content_changes.into_iter().last()?.text;
                        Some((changed.text_document, text))
                    });
                match changed {
                    Some((document, text)) => self.edited(document.uri, document.version, text),
                    None => (self, Effects::default()),
                }
            }
            DidCloseTextDocument::METHOD => {
                match parameters::<DidCloseTextDocumentParams>(&notification.params) {
                    Some(closed) => self.closed(closed.text_document.uri),
                    None => (self, Effects::default()),
                }
            }
            Cancel::METHOD => match parameters::<lsp_types::CancelParams>(&notification.params) {
                Some(cancelled) => self.cancelled(cancelled.id),
                None => (self, Effects::default()),
            },
            _ => (self, Effects::default()),
        }
    }

    /// The latest analysis of a document, of whichever version.
    fn analysis_of(&self, uri: &Uri) -> Option<Arc<Analysis>> {
        self.analyses.get(uri).map(|(_, analysis)| analysis.clone())
    }

    /// The text of every open document that holds a file, by path.
    fn open_files(&self) -> OpenDocuments {
        self.documents
            .values()
            .filter_map(|open| Some((open.path.clone()?, open.text.clone())))
            .collect()
    }

    /// A document opened or changed: every open document is checked again, this one first,
    /// since the others may import it.
    fn edited(self, uri: Uri, version: i32, text: String) -> (Self, Effects) {
        let open = Open {
            version,
            path: path_of(&uri),
            text: text.into(),
        };
        let state = Self {
            documents: self.documents.update(uri.clone(), open),
            ..self
        };
        let documents = state.open_files();
        let others = state.documents.iter().filter(|(other, _)| **other != uri);
        let jobs = state
            .documents
            .get(&uri)
            .map(|open| (&uri, open))
            .into_iter()
            .chain(others)
            .filter_map(|(uri, open)| {
                Some(Job::Check {
                    uri: uri.clone(),
                    path: open.path.clone()?,
                    version: open.version,
                    documents: documents.clone(),
                    before: state.analysis_of(uri),
                })
            })
            .collect();
        (
            state,
            Effects {
                messages: Vec::new(),
                jobs,
            },
        )
    }

    /// A document closed: its diagnostics are cleared, the requests waiting on it get no
    /// answer, and the open documents are checked again without it.
    fn closed(self, uri: Uri) -> (Self, Effects) {
        let (waiting, kept): (imbl::Vector<Request>, imbl::Vector<Request>) =
            self.waiting.iter().cloned().partition(|request| {
                parameters::<About>(&request.params)
                    .is_some_and(|about| about.text_document.uri == uri)
            });
        let state = Self {
            documents: self.documents.without(&uri),
            analyses: self.analyses.without(&uri),
            waiting: kept,
        };
        let cleared = Notification::new(
            PublishDiagnostics::METHOD.to_owned(),
            PublishDiagnosticsParams::new(uri, Vec::new(), None),
        );
        let unanswered = waiting.iter().map(|request| answer(request, None).into());
        let rechecks = state
            .documents
            .iter()
            .filter_map(|(uri, open)| {
                Some(Job::Check {
                    uri: uri.clone(),
                    path: open.path.clone()?,
                    version: open.version,
                    documents: state.open_files(),
                    before: state.analysis_of(uri),
                })
            })
            .collect();
        let effects = Effects {
            messages: std::iter::once(cleared.into()).chain(unanswered).collect(),
            jobs: rechecks,
        };
        (state, effects)
    }

    /// A request cancelled: if it is still waiting, it is answered that it was cancelled.
    fn cancelled(self, id: lsp_types::NumberOrString) -> (Self, Effects) {
        let id = match id {
            lsp_types::NumberOrString::Number(number) => RequestId::from(number),
            lsp_types::NumberOrString::String(text) => RequestId::from(text),
        };
        let (cancelled, kept): (imbl::Vector<Request>, imbl::Vector<Request>) = self
            .waiting
            .iter()
            .cloned()
            .partition(|request| request.id == id);
        let messages = cancelled
            .iter()
            .map(|request| {
                Response::new_err(
                    request.id.clone(),
                    ErrorCode::RequestCanceled as i32,
                    "the request was cancelled".to_owned(),
                )
                .into()
            })
            .collect();
        (
            Self {
                waiting: kept,
                ..self
            },
            Effects {
                messages,
                jobs: Vec::new(),
            },
        )
    }

    /// A check finished.  What it found is kept and its diagnostics published when it is of
    /// the document's current version, and the requests waiting on that version are answered;
    /// otherwise it is stale and dropped.
    fn checked(self, uri: Uri, version: i32, analysis: Box<Analysis>) -> (Self, Effects) {
        let current = self.documents.get(&uri).map(|open| open.version);
        if current != Some(version) {
            return (self, Effects::default());
        }
        let published = Notification::new(
            PublishDiagnostics::METHOD.to_owned(),
            PublishDiagnosticsParams::new(uri.clone(), analysis.diagnostics.clone(), Some(version)),
        );
        let analysis = Arc::<Analysis>::from(analysis);
        let (answered, kept): (imbl::Vector<Request>, imbl::Vector<Request>) =
            self.waiting.iter().cloned().partition(|request| {
                parameters::<About>(&request.params)
                    .is_some_and(|about| about.text_document.uri == uri)
            });
        let answers = answered
            .iter()
            .map(|request| answer(request, Some(&analysis)).into());
        let messages = std::iter::once(published.into()).chain(answers).collect();
        (
            Self {
                analyses: self.analyses.update(uri, (version, analysis)),
                waiting: kept,
                ..self
            },
            Effects {
                messages,
                jobs: Vec::new(),
            },
        )
    }
}

/// The answer to a request that the analysis of a document answers, from the analysis of its
/// current version, or an empty answer when there is none.
fn answer(request: &Request, analysis: Option<&Analysis>) -> Response {
    let id = request.id.clone();
    let at = || parameters::<TextDocumentPositionParams>(&request.params);
    match request.method.as_str() {
        HoverRequest::METHOD => match at() {
            Some(at) => Response::new_ok(id, analysis.and_then(|analysis| hover(analysis, at))),
            None => invalid(request),
        },
        GotoDefinition::METHOD => match at() {
            Some(at) => Response::new_ok(
                id,
                analysis
                    .and_then(|analysis| analysis.definition(at.position))
                    .map(GotoDefinitionResponse::Scalar),
            ),
            None => invalid(request),
        },
        SemanticTokensFullRequest::METHOD => Response::new_ok(
            id,
            SemanticTokensResult::Tokens(semantic_tokens(analysis, None)),
        ),
        SemanticTokensRangeRequest::METHOD => {
            match parameters::<SemanticTokensRangeParams>(&request.params) {
                Some(asked) => Response::new_ok(
                    id,
                    SemanticTokensRangeResult::Tokens(semantic_tokens(analysis, Some(asked.range))),
                ),
                None => invalid(request),
            }
        }
        Completion::METHOD => match at() {
            Some(at) => Response::new_ok(
                id,
                CompletionResponse::Array(analysis.map_or_else(Vec::new, |analysis| {
                    let offset = Lines::new(&analysis.text).offset(at.position);
                    analysis.completion.items(
                        &analysis.text,
                        offset,
                        &analysis.regions,
                        &analysis.tokens,
                    )
                })),
            ),
            None => invalid(request),
        },
        DocumentSymbolRequest::METHOD => Response::new_ok(
            id,
            DocumentSymbolResponse::Nested(analysis.map_or_else(Vec::new, |analysis| {
                let lines = Lines::new(&analysis.text);
                analysis
                    .symbols
                    .iter()
                    .map(|symbol| symbol.symbol(&lines))
                    .collect()
            })),
        ),
        _ => Response::new_ok(id, serde_json::Value::Null),
    }
}

fn hover(analysis: &Analysis, at: TextDocumentPositionParams) -> Option<Hover> {
    let (range, text) = analysis.hover(at.position)?;
    Some(Hover {
        contents: HoverContents::Markup(MarkupContent {
            kind: MarkupKind::Markdown,
            value: text,
        }),
        range: Some(range),
    })
}

/// The semantic tokens of a document, or of a range of it, from its latest analysis.
fn semantic_tokens(analysis: Option<&Analysis>, within: Option<Range>) -> SemanticTokens {
    SemanticTokens {
        result_id: None,
        data: analysis.map_or_else(Vec::new, |analysis| {
            tokens::encoded(&analysis.text, &analysis.tokens, within)
        }),
    }
}
