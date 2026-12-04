// SPDX-FileCopyrightText: 2026 Yiyu Zhou <yiyu@yiyuzhou.io>
//
// SPDX-License-Identifier: GPL-3.0-or-later

//! The thread that compiles.  It takes jobs from the thread that speaks the protocol, runs each
//! one on a thread with the driver's large stack, and sends back what it found, so the
//! protocol thread keeps answering while a document is checked.  When jobs queue up while it
//! works, only the latest check of each document runs, since the others would be stale before
//! they finished.
//!
//! Each job compiles through a session of its own, whose sources are the open documents' text
//! and the files on disk for everything else.  The modules a session compiles from source are
//! remembered in memory for the next session, behind which the cache under `build/` is read as
//! the command-line tool wrote it, so an edit recompiles what the cache rules say it must.  The
//! server never writes a file.

use std::{
    path::{Path, PathBuf},
    sync::Arc,
};

use crossbeam_channel::{Receiver, Sender};
use lsp_server::RequestId;
use lsp_types::{TextEdit, Uri};
use meta_lisp_diagnostics::{Diagnostic, Outcome};
use meta_lisp_driver::{Cache, CacheFile, Manifest, Session, Sources, with_large_stack};

use crate::{
    analysis::{self, Analysis, Document},
    positions::Lines,
};

/// The text of the open documents by path, which the compiler reads in place of their files.
pub(crate) type OpenDocuments = imbl::HashMap<PathBuf, Arc<str>>;

/// Work for the compiling thread.  Each job carries the open documents as they were when it was
/// made.
pub(crate) enum Job {
    Check {
        uri: Uri,
        path: PathBuf,
        version: i32,
        documents: OpenDocuments,
        /// The latest analysis of the document, of whichever version, which a version that
        /// does not check keeps what it can of
        before: Option<Arc<Analysis>>,
    },
    Format {
        request: RequestId,
        path: PathBuf,
        documents: OpenDocuments,
    },
}

/// What a job found.
pub(crate) enum Finished {
    Checked {
        uri: Uri,
        version: i32,
        analysis: Box<Analysis>,
    },
    /// The edits that format a document, which are none when the formatter refuses it
    Formatted {
        request: RequestId,
        edits: Vec<TextEdit>,
    },
}

/// Source text from the open documents, and from the file system for every other file.
struct Workspace<'documents>(&'documents OpenDocuments);

impl Sources for Workspace<'_> {
    fn read(&self, path: &Path) -> Option<String> {
        self.0
            .get(path)
            .map(|text| text.to_string())
            .or_else(|| std::fs::read_to_string(path).ok())
    }
}

/// The cache files that earlier sessions produced, in memory, before the files under `build/`.
#[derive(Clone, Default)]
struct Remembered(imbl::HashMap<PathBuf, Arc<[u8]>>);

impl Remembered {
    fn with(self, files: Vec<CacheFile>) -> Self {
        Self(files.into_iter().fold(self.0, |remembered, file| {
            remembered.update(file.path, file.bytes.into())
        }))
    }
}

impl Cache for Remembered {
    fn read(&self, path: &Path) -> Option<Vec<u8>> {
        self.0
            .get(path)
            .map(|bytes| bytes.to_vec())
            .or_else(|| std::fs::read(path).ok())
    }
}

/// Takes jobs until the protocol thread hangs up, and sends back what each one found.
pub(crate) fn work(jobs: &Receiver<Job>, finished: &Sender<Finished>) {
    let _ = jobs
        .iter()
        .map(|job| latest(std::iter::once(job).chain(jobs.try_iter()).collect()))
        .try_fold(Remembered::default(), |remembered, batch| {
            batch.iter().try_fold(remembered, |remembered, job| {
                let (result, files) = perform(job, &remembered);
                // The protocol thread has gone when it takes no more results
                finished
                    .send(result)
                    .map(|()| remembered.with(files))
                    .map_err(|_| ())
            })
        });
}

/// The jobs worth doing among those that queued up: every formatting, and the last check of
/// each document.
fn latest(jobs: Vec<Job>) -> Vec<Job> {
    let superseded = jobs
        .iter()
        .enumerate()
        .map(|(index, job)| match job {
            Job::Check { uri, .. } => jobs[index + 1..]
                .iter()
                .any(|later| matches!(later, Job::Check { uri: later, .. } if later == uri)),
            Job::Format { .. } => false,
        })
        .collect::<Vec<_>>();
    jobs.into_iter()
        .zip(superseded)
        .filter(|(_, superseded)| !superseded)
        .map(|(job, _)| job)
        .collect()
}

/// Does one job on a thread with the driver's large stack, or on this thread if no such thread
/// can start.  A fault of the compiler that panics becomes a diagnostic, so that one document
/// cannot stop the server.
fn perform(job: &Job, remembered: &Remembered) -> (Finished, Vec<CacheFile>) {
    let attempt =
        || std::panic::catch_unwind(std::panic::AssertUnwindSafe(|| outcome(job, remembered)));
    with_large_stack(attempt)
        .unwrap_or_else(|_| attempt())
        .unwrap_or_else(|panic| fault(job, panic.as_ref()))
}

fn outcome(job: &Job, remembered: &Remembered) -> (Finished, Vec<CacheFile>) {
    match job {
        Job::Check {
            uri,
            path,
            version,
            documents,
            before,
        } => {
            let (analysis, files) = check(uri, path, documents, before.as_deref(), remembered);
            let checked = Finished::Checked {
                uri: uri.clone(),
                version: *version,
                analysis: Box::new(analysis),
            };
            (checked, files)
        }
        Job::Format {
            request,
            path,
            documents,
        } => {
            let formatted = Finished::Formatted {
                request: request.clone(),
                edits: format(path, documents, remembered),
            };
            (formatted, Vec::new())
        }
    }
}

/// What a job that panicked found: a diagnostic that says so, or no edits.
fn fault(job: &Job, panic: &(dyn std::any::Any + Send)) -> (Finished, Vec<CacheFile>) {
    let finished = match job {
        Job::Check { uri, version, .. } => {
            let fault = Diagnostic::error(
                "internal",
                format!("the compiler failed: {}", panic_message(panic)),
            )
            .with_hint("this is a fault of the compiler; please report it with the file");
            let document = Document {
                uri,
                name: "",
                text: &Arc::from(""),
                lines: &Lines::new(""),
                files: &|_| None,
            };
            Finished::Checked {
                uri: uri.clone(),
                version: *version,
                analysis: Box::new(Analysis::failed(vec![analysis::diagnostic(
                    &document, &fault,
                )])),
            }
        }
        Job::Format { request, .. } => Finished::Formatted {
            request: request.clone(),
            edits: Vec::new(),
        },
    };
    (finished, Vec::new())
}

fn panic_message(panic: &(dyn std::any::Any + Send)) -> String {
    panic
        .downcast_ref::<&str>()
        .map(|message| (*message).to_owned())
        .or_else(|| panic.downcast_ref::<String>().cloned())
        .unwrap_or_else(|| "it panicked".to_owned())
}

/// The directory of the nearest `mlisp.toml` above a file and the manifest it holds, or the
/// file's directory and the default manifest when there is none, as the command-line tool
/// finds them.
fn project(sources: &dyn Sources, file: &Path) -> (PathBuf, Outcome<Manifest>) {
    let directory = file.parent().unwrap_or(file);
    directory
        .ancestors()
        .find_map(|candidate| {
            let text = sources.read(&candidate.join("mlisp.toml"))?;
            Some((candidate.to_path_buf(), Manifest::parse(&text)))
        })
        .unwrap_or_else(|| (directory.to_path_buf(), Ok(Manifest::default())))
}

/// Checks a document: its diagnostics, and when it checks, what hover, go to definition and
/// semantic tokens need, with the cache files its session produced.  When it does not check,
/// what the analysis before found is kept where the change allows.
fn check(
    uri: &Uri,
    path: &Path,
    documents: &OpenDocuments,
    before: Option<&Analysis>,
    remembered: &Remembered,
) -> (Analysis, Vec<CacheFile>) {
    let workspace = Workspace(documents);
    let text = documents.get(path).cloned().unwrap_or_default();
    let (root, manifest) = project(&workspace, path);
    match manifest {
        Err(problem) => {
            let in_root = |name: &str| Some(root.join(name));
            let document = Document {
                uri,
                name: "",
                text: &text,
                lines: &Lines::new(&text),
                files: &in_root,
            };
            let diagnostics = vec![analysis::diagnostic(&document, &problem)];
            let name = path.to_string_lossy();
            (
                Analysis::unchecked(diagnostics, &name, &text, before, || None),
                Vec::new(),
            )
        }
        Ok(manifest) => {
            let session = Session::new(root, manifest, &workspace).with_cache(remembered);
            let name = session.source_name(path);
            let files = |name: &str| session.source_path(name);
            let lines = Lines::new(&text);
            let document = Document {
                uri,
                name: &name,
                text: &text,
                lines: &lines,
                files: &files,
            };
            let checked = session.check_file(path);
            let warnings = session.warnings();
            let analysis = match &checked {
                Ok(checked) => analysis::checked(&document, checked, &warnings),
                Err(error) => Analysis::unchecked(
                    vec![analysis::diagnostic(&document, error)],
                    &name,
                    &text,
                    before,
                    || session.starting_notation(path).ok(),
                ),
            };
            (analysis, session.cache_files())
        }
    }
}

/// The edits that format a document as `mlisp format` writes it: one that replaces the whole
/// text when formatting changes it, and none when it does not or the formatter refuses the
/// document.
fn format(path: &Path, documents: &OpenDocuments, remembered: &Remembered) -> Vec<TextEdit> {
    let workspace = Workspace(documents);
    let text = documents.get(path).cloned().unwrap_or_default();
    let (root, manifest) = project(&workspace, path);
    let formatted = manifest.and_then(|manifest| {
        Session::new(root, manifest, &workspace)
            .with_cache(remembered)
            .format_file(path)
    });
    formatted
        .ok()
        .filter(|formatted| **formatted != *text)
        .map(|formatted| TextEdit::new(Lines::new(&text).whole(), formatted))
        .into_iter()
        .collect()
}
