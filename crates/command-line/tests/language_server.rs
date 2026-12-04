// SPDX-FileCopyrightText: 2026 Yiyu Zhou <yiyu@yiyuzhou.io>
//
// SPDX-License-Identifier: GPL-3.0-or-later

//! `mlisp language-server` as an editor starts it: a child process that speaks the protocol on
//! its standard input and output.  The server's own tests cover what it does; these check that
//! the command starts it and ends with the status that the protocol asks for.

mod common;

use std::{
    io::Write,
    process::{Output, Stdio},
};

use common::{mlisp, shown};

/// Frames messages as the protocol does, each after a header that gives its length.
fn framed(messages: &[&str]) -> String {
    messages
        .iter()
        .map(|message| format!("Content-Length: {}\r\n\r\n{message}", message.len()))
        .collect()
}

/// Runs the server on the messages as its whole input.
fn serve(messages: &[&str]) -> Output {
    let mut server = mlisp()
        .arg("language-server")
        .stdin(Stdio::piped())
        .stdout(Stdio::piped())
        .stderr(Stdio::piped())
        .spawn()
        .expect("mlisp starts");
    server
        .stdin
        .take()
        .expect("the input is piped")
        .write_all(framed(messages).as_bytes())
        .expect("the server reads its input");
    server.wait_with_output().expect("the server ends")
}

const INITIALIZE: &str =
    r#"{"jsonrpc":"2.0","id":1,"method":"initialize","params":{"capabilities":{}}}"#;
const INITIALIZED: &str = r#"{"jsonrpc":"2.0","method":"initialized","params":{}}"#;
const SHUTDOWN: &str = r#"{"jsonrpc":"2.0","id":2,"method":"shutdown"}"#;
const EXIT: &str = r#"{"jsonrpc":"2.0","method":"exit"}"#;

#[test]
fn the_server_answers_and_exits_when_shut_down() {
    let output = serve(&[INITIALIZE, INITIALIZED, SHUTDOWN, EXIT]);
    assert_eq!(output.status.code(), Some(0), "{}", shown(&output));
    let answers = String::from_utf8_lossy(&output.stdout);
    assert!(answers.contains(r#""capabilities":"#), "{answers}");
    assert!(answers.contains(r#""id":2,"result":null"#), "{answers}");
    assert!(output.stderr.is_empty(), "{}", shown(&output));
}

#[test]
fn exiting_without_shutting_down_fails() {
    let output = serve(&[INITIALIZE, INITIALIZED, EXIT]);
    assert_eq!(output.status.code(), Some(3), "{}", shown(&output));
    let errors = String::from_utf8_lossy(&output.stderr);
    assert!(errors.contains("language-server-failure"), "{errors}");
}
