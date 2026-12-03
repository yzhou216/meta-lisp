// SPDX-FileCopyrightText: 2026 Yiyu Zhou <yiyu@yiyuzhou.io>
//
// SPDX-License-Identifier: GPL-3.0-or-later

//! Serialization of spans and diagnostics, which the cache of compiled modules stores.  A span
//! refers to its whole source file, so an encoded span names the file by its position in a
//! table of files instead of holding the text.  A value is encoded inside
//! `encode_with_sources`, which collects the files that its spans refer to, and the caller
//! stores that table beside the value.  Decoding runs inside `decode_with_sources`, which
//! takes the table back as source files the caller has read again.  A span encoded or decoded
//! outside these is an error of the encoding, never a panic.
//!
//! A value can also be encoded inside `encode_without_positions`, where spans and source files
//! encode as nothing.  The bytes it gives depend only on what the value holds apart from where
//! its parts were written, and the cache hashes them to tell whether a module's importers could
//! see a change.

use std::{
    cell::{Cell, RefCell},
    collections::{BTreeSet, HashMap},
    sync::{Arc, Mutex, PoisonError},
};

use serde::{Deserialize, Deserializer, Serialize, Serializer, de, ser};

use crate::{Diagnostic, Severity, SourceFile, Span};

/// Source files met while a value is encoded, in the order they were first met.
#[derive(Default)]
struct Encoding {
    files: Vec<Arc<SourceFile>>,
    /// Position of each file in `files`, by the address of the shared file
    positions: HashMap<*const SourceFile, usize>,
}

impl Encoding {
    fn position(&mut self, file: &Arc<SourceFile>) -> usize {
        let next = self.files.len();
        let position = *self.positions.entry(Arc::as_ptr(file)).or_insert(next);
        if position == next {
            self.files.push(file.clone());
        }
        position
    }
}

thread_local! {
    static ENCODING: RefCell<Option<Encoding>> = const { RefCell::new(None) };
    static DECODING: RefCell<Option<Arc<[Arc<SourceFile>]>>> = const { RefCell::new(None) };
    static OMITTING: Cell<bool> = const { Cell::new(false) };
}

/// Runs `encode` with every span and source file encoded as nothing, so that its bytes stay the
/// same when the text around the value's parts moves.  What it encodes cannot be decoded.
pub fn encode_without_positions<T>(encode: impl FnOnce() -> T) -> T {
    let previous = OMITTING.with(|omitting| omitting.replace(true));
    let result = encode();
    OMITTING.with(|omitting| omitting.set(previous));
    result
}

/// Whether the value being encoded leaves its positions out, for a type that keeps a position
/// in a form other than a span.
pub fn positions_omitted() -> bool {
    OMITTING.with(Cell::get)
}

/// Runs `encode` and returns its result with the source files that the spans it serialized
/// refer to.  A serialized span holds the position of its file in that list.
pub fn encode_with_sources<T>(encode: impl FnOnce() -> T) -> (T, Vec<Arc<SourceFile>>) {
    let previous = ENCODING.with(|encoding| encoding.replace(Some(Encoding::default())));
    let result = encode();
    let collected = ENCODING.with(|encoding| encoding.replace(previous));
    (
        result,
        collected.map(|found| found.files).unwrap_or_default(),
    )
}

/// Runs `decode` with the source files that serialized spans name by position.
pub fn decode_with_sources<T>(sources: &[Arc<SourceFile>], decode: impl FnOnce() -> T) -> T {
    let previous = DECODING.with(|decoding| decoding.replace(Some(sources.into())));
    let result = decode();
    DECODING.with(|decoding| decoding.replace(previous));
    result
}

/// Serialization of a shared source file as its position in the table of the value being
/// encoded, for fields such as `#[serde(with = "meta_lisp_diagnostics::source_reference")]`.
pub mod source_reference {
    use super::*;

    pub fn serialize<S: Serializer>(
        file: &Arc<SourceFile>,
        serializer: S,
    ) -> Result<S::Ok, S::Error> {
        if positions_omitted() {
            return serializer.serialize_unit();
        }
        let position = ENCODING.with(|encoding| {
            encoding
                .borrow_mut()
                .as_mut()
                .map(|encoding| encoding.position(file))
        });
        match position {
            Some(position) => serializer.serialize_u64(position as u64),
            None => Err(ser::Error::custom(
                "a source file was encoded without a table of source files",
            )),
        }
    }

    pub fn deserialize<'de, D: Deserializer<'de>>(
        deserializer: D,
    ) -> Result<Arc<SourceFile>, D::Error> {
        let position = u64::deserialize(deserializer)?;
        DECODING
            .with(|decoding| {
                decoding.borrow().as_ref().map(|files| {
                    usize::try_from(position)
                        .ok()
                        .and_then(|position| files.get(position).cloned())
                })
            })
            .ok_or_else(|| {
                de::Error::custom("a source file was decoded without a table of source files")
            })?
            .ok_or_else(|| de::Error::custom("a source file is missing from the table"))
    }
}

/// A span as it is encoded: its file's position in the table, and its byte range.
#[derive(Serialize, Deserialize)]
struct EncodedSpan(
    #[serde(with = "source_reference")] Arc<SourceFile>,
    usize,
    usize,
);

impl Serialize for Span {
    fn serialize<S: Serializer>(&self, serializer: S) -> Result<S::Ok, S::Error> {
        if positions_omitted() {
            return serializer.serialize_unit();
        }
        EncodedSpan(self.source.clone(), self.start, self.end).serialize(serializer)
    }
}

impl<'de> Deserialize<'de> for Span {
    /// A span is accepted only when it lies within its file on character boundaries, so a
    /// damaged encoding cannot make a span that panics when its text is taken.
    fn deserialize<D: Deserializer<'de>>(deserializer: D) -> Result<Self, D::Error> {
        let EncodedSpan(source, start, end) = EncodedSpan::deserialize(deserializer)?;
        let text = source.text();
        if start <= end && text.is_char_boundary(start) && text.is_char_boundary(end) {
            Ok(Span::new(source, start, end))
        } else {
            Err(de::Error::custom("a span lies outside its source file"))
        }
    }
}

/// Diagnostic codes read back from an encoding.  A code is a `&'static str`, so each distinct
/// code is kept for the rest of the process, once.
static CODES: Mutex<BTreeSet<&'static str>> = Mutex::new(BTreeSet::new());

/// A diagnostic code read back as the one shared copy of its text.
fn interned_code(code: String) -> &'static str {
    let mut codes = CODES.lock().unwrap_or_else(PoisonError::into_inner);
    match codes.get(code.as_str()) {
        Some(existing) => existing,
        None => {
            let kept: &'static str = Box::leak(code.into_boxed_str());
            codes.insert(kept);
            kept
        }
    }
}

/// A diagnostic as it is decoded, with its code as owned text.
#[derive(Deserialize)]
struct EncodedDiagnostic {
    severity: Severity,
    code: String,
    message: String,
    span: Option<Span>,
    notes: Vec<String>,
    hint: Option<String>,
}

impl<'de> Deserialize<'de> for Diagnostic {
    fn deserialize<D: Deserializer<'de>>(deserializer: D) -> Result<Self, D::Error> {
        let encoded = EncodedDiagnostic::deserialize(deserializer)?;
        Ok(Self {
            severity: encoded.severity,
            code: interned_code(encoded.code),
            message: encoded.message,
            span: encoded.span,
            notes: encoded.notes,
            hint: encoded.hint,
        })
    }
}

#[cfg(test)]
mod tests {
    use super::*;

    #[test]
    fn spans_name_their_file_by_position() {
        let first = SourceFile::new("first.mlisp", "one two");
        let second = SourceFile::new("second.mlisp", "three");
        let spans = vec![
            Span::new(first.clone(), 4, 7),
            Span::new(second.clone(), 0, 5),
            Span::new(first.clone(), 0, 3),
        ];
        let (encoded, files) = encode_with_sources(|| postcard::to_allocvec(&spans));
        let encoded = encoded.expect("spans encode inside a table");
        assert_eq!(files.len(), 2);
        let decoded: Vec<Span> = decode_with_sources(&files, || postcard::from_bytes(&encoded))
            .expect("spans decode with their table");
        assert_eq!(decoded, spans);
    }

    #[test]
    fn spans_outside_a_table_or_their_file_are_errors() {
        let file = SourceFile::new("file.mlisp", "short");
        let span = Span::new(file.clone(), 0, 5);
        assert!(postcard::to_allocvec(&span).is_err());
        let (encoded, files) = encode_with_sources(|| postcard::to_allocvec(&span));
        let encoded = encoded.expect("a span encodes inside a table");
        assert!(postcard::from_bytes::<Span>(&encoded).is_err());
        let shorter = [SourceFile::new("file.mlisp", "sh")];
        assert!(decode_with_sources(&shorter, || postcard::from_bytes::<Span>(&encoded)).is_err());
        assert!(decode_with_sources(&files, || postcard::from_bytes::<Span>(&encoded)).is_ok());
    }

    #[test]
    fn spans_encode_as_nothing_without_positions() {
        let first = SourceFile::new("file.mlisp", "one two");
        let moved = SourceFile::new("file.mlisp", "  one two");
        let encoded = |span: Span| {
            encode_without_positions(|| postcard::to_allocvec(&(Some(span), 7_u8)))
                .expect("a span encodes without a table when positions are omitted")
        };
        assert_eq!(
            encoded(Span::new(first, 4, 7)),
            encoded(Span::new(moved, 6, 9))
        );
        assert!(!positions_omitted());
    }

    #[test]
    fn diagnostics_keep_their_code() {
        let file = SourceFile::new("file.mlisp", "x = 1");
        let warning = Diagnostic::warning("unused-binding", "`x` is never used")
            .at(Span::new(file, 0, 1))
            .with_note("a note");
        let (encoded, files) = encode_with_sources(|| postcard::to_allocvec(&warning));
        let encoded = encoded.expect("a diagnostic encodes");
        let decoded: Diagnostic = decode_with_sources(&files, || postcard::from_bytes(&encoded))
            .expect("a diagnostic decodes");
        assert_eq!(decoded, warning);
    }
}
