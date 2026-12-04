// SPDX-FileCopyrightText: 2026 Yiyu Zhou <yiyu@yiyuzhou.io>
//
// SPDX-License-Identifier: GPL-3.0-or-later

//! The language server: the Language Server Protocol over a pair of byte streams, which
//! `mlisp language-server` connects to its standard input and output.  It wraps what the driver
//! already does.  After each change to a document it checks every open document through a
//! session that reads open documents from memory and other files from disk, and publishes their
//! errors and warnings; it formats a document as `mlisp format` does; and from the latest check
//! it shows the type scheme of a name and the expansion of a macro call on hover, finds where a
//! name was bound, classifies every token for highlighting, as the notation in scope reads it
//! and by what each name refers to, lists the document's top-level declarations, and completes
//! the names in scope at the cursor and the fields of a module or record.
//!
//! Four threads share the work.  One reads messages and one writes them, so that neither waits
//! on the other.  The protocol thread keeps the open documents and answers requests, and the
//! compiling thread checks and formats documents, each job on a thread of its own with the
//! driver's large stack, so that deeply nested input cannot overflow the stack and a slow check
//! never holds up an answer.  The server reads source files and the cache from disk, and writes
//! nothing but its messages.

mod analysis;
mod changes;
mod completion;
mod names;
mod positions;
mod server;
mod symbols;
mod tokens;
mod worker;

use std::{
    io::{BufRead, Write},
    ops::ControlFlow,
    thread::JoinHandle,
};

use crossbeam_channel::{Receiver, Sender, select};
use lsp_server::{Connection, Message, ProtocolError};
use lsp_types::{
    CompletionOptions, InitializeResult, OneOf, SemanticTokensFullOptions, SemanticTokensOptions,
    SemanticTokensServerCapabilities, ServerCapabilities, ServerInfo, TextDocumentSyncCapability,
    TextDocumentSyncKind,
    notification::{Exit, Notification as _},
    request::{Request as _, Shutdown},
};

use crate::{
    server::{Effects, Event, State},
    worker::{Finished, Job},
};

/// What the server can do, which it tells the editor when it starts.  Documents are sent whole
/// on every change, and positions count UTF-16 code units, the protocol's default.
fn capabilities() -> ServerCapabilities {
    ServerCapabilities {
        text_document_sync: Some(TextDocumentSyncCapability::Kind(TextDocumentSyncKind::FULL)),
        hover_provider: Some(lsp_types::HoverProviderCapability::Simple(true)),
        definition_provider: Some(OneOf::Left(true)),
        document_formatting_provider: Some(OneOf::Left(true)),
        document_symbol_provider: Some(OneOf::Left(true)),
        completion_provider: Some(CompletionOptions {
            trigger_characters: Some(vec![completion::SEPARATOR.to_owned()]),
            ..CompletionOptions::default()
        }),
        semantic_tokens_provider: Some(SemanticTokensServerCapabilities::SemanticTokensOptions(
            SemanticTokensOptions {
                legend: tokens::legend(),
                full: Some(SemanticTokensFullOptions::Bool(true)),
                range: Some(true),
                ..SemanticTokensOptions::default()
            },
        )),
        ..ServerCapabilities::default()
    }
}

/// The threads that read and write the streams.
struct Streams {
    reader: JoinHandle<std::io::Result<()>>,
    writer: JoinHandle<std::io::Result<()>>,
}

fn joined(thread: JoinHandle<std::io::Result<()>>) -> std::io::Result<()> {
    thread
        .join()
        .unwrap_or_else(|panic| std::panic::resume_unwind(panic))
}

/// A connection whose messages are read from one stream and written to another, each on a
/// thread of its own.  Reading stops at the end of the input or after the exit notification,
/// and writing once every sender of the connection is gone.
fn connect(
    input: impl BufRead + Send + 'static,
    output: impl Write + Send + 'static,
) -> (Connection, Streams) {
    let (to_writer, from_server) = crossbeam_channel::unbounded::<Message>();
    let (to_server, from_reader) = crossbeam_channel::unbounded::<Message>();
    let writer = std::thread::spawn(move || {
        let mut output = output;
        from_server
            .into_iter()
            .try_for_each(|message| message.write(&mut output))
    });
    let reader = std::thread::spawn(move || {
        let mut input = input;
        // The exit notification ends the input that the server reads
        let read =
            std::iter::from_fn(|| Message::read(&mut input).transpose()).try_for_each(|message| {
                match message {
                    Err(error) => ControlFlow::Break(Err(error)),
                    Ok(message) => {
                        let is_exit = matches!(
                            &message,
                            Message::Notification(exit) if exit.method == Exit::METHOD
                        );
                        match to_server.send(message) {
                            Err(_) => ControlFlow::Break(Err(std::io::Error::other(
                                "the server stopped reading",
                            ))),
                            Ok(()) if is_exit => ControlFlow::Break(Ok(())),
                            Ok(()) => ControlFlow::Continue(()),
                        }
                    }
                }
            });
        read.break_value().unwrap_or(Ok(()))
    });
    let connection = Connection {
        sender: to_writer,
        receiver: from_reader,
    };
    (connection, Streams { reader, writer })
}

fn failure(error: ProtocolError) -> std::io::Error {
    std::io::Error::other(error.to_string())
}

/// Serves one editor that speaks the protocol on `input` and `output` until it asks the server
/// to exit, as `mlisp language-server` does on standard input and output.
///
/// # Errors
///
/// The error says why serving stopped early: a stream that could not be read or written, a
/// message that broke the protocol, or an editor that left without asking the server to shut
/// down first.
pub fn serve(
    input: impl BufRead + Send + 'static,
    output: impl Write + Send + 'static,
) -> std::io::Result<()> {
    let (connection, streams) = connect(input, output);
    let served = run(&connection);
    // Without its sender the writing thread finishes what it has and stops
    drop(connection);
    let written = joined(streams.writer);
    // The reading thread stops after the exit notification, but after a failure it may still
    // wait for input, and ends with the process instead
    let read = match served {
        Ok(()) => joined(streams.reader),
        Err(_) => Ok(()),
    };
    served.and(written).and(read)
}

/// Starts the server once the editor has initialized it, then handles events until the
/// editor asks the server to exit.
fn run(connection: &Connection) -> std::io::Result<()> {
    let (id, _) = connection.initialize_start().map_err(failure)?;
    let initialized = InitializeResult {
        capabilities: capabilities(),
        server_info: Some(ServerInfo {
            name: "mlisp".to_owned(),
            version: Some(env!("CARGO_PKG_VERSION").to_owned()),
        }),
    };
    connection
        .initialize_finish(
            id,
            serde_json::to_value(initialized).map_err(std::io::Error::other)?,
        )
        .map_err(failure)?;
    let (jobs, job_queue) = crossbeam_channel::unbounded::<Job>();
    let (finish, finished) = crossbeam_channel::unbounded::<Finished>();
    // The compiling thread is never joined: a check that does not end must not keep the server
    // from exiting, and the thread stops by itself once the jobs' sender is gone
    std::thread::spawn(move || worker::work(&job_queue, &finish));
    let ended =
        events(&connection.receiver, &finished).try_fold(State::default(), |state, event| {
            match event {
                Event::Client(Message::Request(request)) if request.method == Shutdown::METHOD => {
                    ControlFlow::Break(match connection.handle_shutdown(&request) {
                        Ok(_) => Ok(()),
                        Err(error) => Err(failure(error)),
                    })
                }
                Event::Client(Message::Notification(notification))
                    if notification.method == Exit::METHOD =>
                {
                    ControlFlow::Break(Err(std::io::Error::other(
                        "the editor asked the server to exit before shutting it down",
                    )))
                }
                event => {
                    let (state, effects) = state.handle(event);
                    match deliver(connection, &jobs, effects) {
                        Ok(()) => ControlFlow::Continue(state),
                        Err(error) => ControlFlow::Break(Err(error)),
                    }
                }
            }
        });
    match ended {
        ControlFlow::Break(result) => result,
        ControlFlow::Continue(_) => Err(std::io::Error::other(
            "the editor closed the connection without shutting the server down",
        )),
    }
}

/// The events to handle in the order they come: messages from the editor and finished jobs.
/// They end when the editor's side of the connection closes.
fn events<'channels>(
    messages: &'channels Receiver<Message>,
    finished: &'channels Receiver<Finished>,
) -> impl Iterator<Item = Event> + 'channels {
    std::iter::from_fn(move || {
        select! {
            recv(messages) -> message => message.ok().map(Event::Client),
            recv(finished) -> done => done.ok().map(Event::Finished),
        }
    })
}

/// Sends the messages that handling an event calls for and starts its jobs.
fn deliver(connection: &Connection, jobs: &Sender<Job>, effects: Effects) -> std::io::Result<()> {
    let sent = effects
        .messages
        .into_iter()
        .try_for_each(|message| connection.sender.send(message));
    let started = effects
        .jobs
        .into_iter()
        .try_for_each(|job| jobs.send(job).map_err(|_| ()));
    match (sent, started) {
        (Ok(()), Ok(())) => Ok(()),
        (Err(_), _) => Err(std::io::Error::other("the editor's connection closed")),
        (_, Err(())) => Err(std::io::Error::other("the compiling thread stopped")),
    }
}
