// SPDX-FileCopyrightText: 2026 Yiyu Zhou <yiyu@yiyuzhou.io>
//
// SPDX-License-Identifier: GPL-3.0-or-later

//! The server as an editor sees it.  Each test starts the server on a pair of pipes and
//! exchanges JSON-RPC messages with it, framed with their `Content-Length` headers as on
//! standard input and output.  The documents live only in the messages: their paths lie in a
//! directory that does not exist, so the server reads them from memory, and finds no manifest
//! and no cache.

use std::{
    io::{BufRead, BufReader, Write},
    path::PathBuf,
    sync::mpsc,
    thread::JoinHandle,
    time::Duration,
};

use serde_json::{Value, json};

/// How long a test waits for any one message before it fails.
const PATIENCE: Duration = Duration::from_secs(60);

/// An editor connected to a server that runs on a thread of the test.
struct Editor {
    to_server: std::io::PipeWriter,
    from_server: mpsc::Receiver<Value>,
    /// Notifications that arrived while the editor waited for something else
    early: Vec<Value>,
    server: JoinHandle<std::io::Result<()>>,
    next_id: u64,
}

/// Reads one message framed with its headers, or `None` at the end of the stream.
fn read_message(input: &mut impl BufRead) -> Option<Value> {
    let length = std::iter::from_fn(|| {
        let mut line = String::new();
        input.read_line(&mut line).ok().filter(|read| *read > 0)?;
        Some(line.trim_end().to_owned())
    })
    // The headers end at an empty line, and the one that gives the length may be any of them
    .take_while(|line| !line.is_empty())
    .collect::<Vec<_>>()
    .iter()
    .find_map(|line| {
        line.strip_prefix("Content-Length: ")
            .and_then(|length| length.parse::<usize>().ok())
    })?;
    let mut body = vec![0; length];
    input.read_exact(&mut body).ok()?;
    serde_json::from_slice(&body).ok()
}

impl Editor {
    fn start() -> Self {
        let (server_input, to_server) = std::io::pipe().expect("a pipe opens");
        let (from_server_pipe, server_output) = std::io::pipe().expect("a pipe opens");
        let server = std::thread::spawn(move || {
            meta_lisp_language_server::serve(BufReader::new(server_input), server_output)
        });
        let (sender, from_server) = mpsc::channel();
        std::thread::spawn(move || {
            let mut input = BufReader::new(from_server_pipe);
            std::iter::from_fn(|| read_message(&mut input))
                .try_for_each(|message| sender.send(message))
        });
        Self {
            to_server,
            from_server,
            early: Vec::new(),
            server,
            next_id: 1,
        }
    }

    fn send(&mut self, message: &Value) {
        let body = message.to_string();
        write!(
            self.to_server,
            "Content-Length: {}\r\n\r\n{body}",
            body.len()
        )
        .and_then(|()| self.to_server.flush())
        .expect("the server reads its input");
    }

    fn receive(&self) -> Value {
        self.from_server
            .recv_timeout(PATIENCE)
            .expect("the server answers in time")
    }

    fn notify(&mut self, method: &str, params: Value) {
        self.send(&json!({"jsonrpc": "2.0", "method": method, "params": params}));
    }

    /// Sends a request and waits for its response, keeping the notifications that come first.
    fn request(&mut self, method: &str, params: Value) -> Value {
        let id = self.next_id;
        self.next_id += 1;
        self.send(&json!({"jsonrpc": "2.0", "id": id, "method": method, "params": params}));
        loop {
            let message = self.receive();
            if message["id"] == json!(id) {
                assert_eq!(message["error"], Value::Null, "{method} failed: {message}");
                return message["result"].clone();
            }
            self.early.push(message);
        }
    }

    /// The next notification of a method, among those that came early first.
    fn notification(&mut self, method: &str) -> Value {
        match self
            .early
            .iter()
            .position(|message| message["method"] == method)
        {
            Some(index) => self.early.remove(index)["params"].clone(),
            None => loop {
                let message = self.receive();
                if message["method"] == method {
                    return message["params"].clone();
                }
                self.early.push(message);
            },
        }
    }

    /// The diagnostics published for a version of a document, skipping those of other
    /// documents and versions.
    fn diagnostics(&mut self, uri: &str, version: i64) -> Vec<Value> {
        loop {
            let published = self.notification("textDocument/publishDiagnostics");
            if published["uri"] == uri && published["version"] == version {
                return published["diagnostics"]
                    .as_array()
                    .cloned()
                    .unwrap_or_default();
            }
        }
    }

    fn initialize(&mut self) -> Value {
        let result = self.request(
            "initialize",
            json!({"processId": null, "rootUri": null, "capabilities": {}}),
        );
        self.notify("initialized", json!({}));
        result
    }

    fn open(&mut self, uri: &str, version: i64, text: &str) {
        self.notify(
            "textDocument/didOpen",
            json!({"textDocument": {
                "uri": uri, "languageId": "meta-lisp", "version": version, "text": text,
            }}),
        );
    }

    fn change(&mut self, uri: &str, version: i64, text: &str) {
        self.notify(
            "textDocument/didChange",
            json!({
                "textDocument": {"uri": uri, "version": version},
                "contentChanges": [{"text": text}],
            }),
        );
    }

    fn at(&mut self, method: &str, uri: &str, line: u32, character: u32) -> Value {
        self.request(
            method,
            json!({
                "textDocument": {"uri": uri},
                "position": {"line": line, "character": character},
            }),
        )
    }

    /// Shuts the server down and asks it to exit, and gives how serving ended.
    fn shut_down(mut self) -> std::io::Result<()> {
        assert_eq!(self.request("shutdown", Value::Null), Value::Null);
        self.notify("exit", Value::Null);
        self.server.join().expect("the server does not panic")
    }
}

/// The URI of a file in a directory of its own, which does not exist.
fn document(test: &str, file: &str) -> String {
    let path: PathBuf = std::env::temp_dir()
        .join(format!("meta-lisp-language-server-{test}"))
        .join(file);
    url::Url::from_file_path(&path)
        .expect("the temporary directory is absolute")
        .to_string()
}

/// The range of a diagnostic, as its start's line and character and its end's.
fn range(diagnostic: &Value) -> [Value; 4] {
    let range = &diagnostic["range"];
    [
        range["start"]["line"].clone(),
        range["start"]["character"].clone(),
        range["end"]["line"].clone(),
        range["end"]["character"].clone(),
    ]
}

#[test]
fn initialize_announces_what_the_server_does() {
    let mut editor = Editor::start();
    let result = editor.initialize();
    let capabilities = &result["capabilities"];
    assert_eq!(capabilities["textDocumentSync"], json!(1));
    assert_eq!(capabilities["hoverProvider"], json!(true));
    assert_eq!(capabilities["definitionProvider"], json!(true));
    assert_eq!(capabilities["documentFormattingProvider"], json!(true));
    assert_eq!(
        capabilities["semanticTokensProvider"]["legend"]["tokenTypes"],
        json!(["macro"])
    );
    assert_eq!(result["serverInfo"]["name"], json!("mlisp"));
    editor.shut_down().expect("the server exits cleanly");
}

#[test]
fn diagnostics_follow_edits_and_count_utf16_code_units() {
    let mut editor = Editor::start();
    editor.initialize();
    let uri = document("diagnostics", "main.mlisp");
    // `→` takes three bytes and one code unit, and `𝔸` four bytes and two code units, so
    // `missing` starts at byte 26, scalar value 19 and code unit 20 of its line
    editor.open(
        &uri,
        1,
        "double x = x * 2\n\ngreeting = \"→ 𝔸\" ⧺ missing\n",
    );
    let diagnostics = editor.diagnostics(&uri, 1);
    assert_eq!(diagnostics.len(), 1, "{diagnostics:#?}");
    let error = &diagnostics[0];
    assert_eq!(error["severity"], json!(1));
    assert_eq!(error["source"], json!("mlisp"));
    assert!(error["code"].as_str().is_some(), "{error}");
    assert!(
        error["message"]
            .as_str()
            .is_some_and(|message| message.contains("missing")),
        "{error}"
    );
    assert_eq!(range(error), [json!(2), json!(20), json!(2), json!(27)]);
    editor.change(&uri, 2, "double x = x * 2\n\ngreeting = \"→ 𝔸\" ⧺ \"!\"\n");
    assert_eq!(editor.diagnostics(&uri, 2), Vec::<Value>::new());
    editor.shut_down().expect("the server exits cleanly");
}

#[test]
fn notes_are_related_information_and_hints_end_the_message() {
    let mut editor = Editor::start();
    editor.initialize();
    let uri = document("notes", "main.mlisp");
    editor.open(
        &uri,
        1,
        "describe =\n  | Some x ⇒ x\n  | Nnoe ⇒ 0\n  | None ⇒ 1\n",
    );
    let diagnostics = editor.diagnostics(&uri, 1);
    assert_eq!(diagnostics.len(), 1, "{diagnostics:#?}");
    let error = &diagnostics[0];
    assert_eq!(error["code"], json!("unreachable-clause"));
    assert_eq!(range(error), [json!(3), json!(4), json!(3), json!(12)]);
    let message = error["message"].as_str().unwrap_or_default();
    assert!(
        message.starts_with("clause 3 can never be chosen\n"),
        "{error}"
    );
    assert!(
        message.contains("help: ") && message.contains("`None`"),
        "{error}"
    );
    let related = &error["relatedInformation"][0];
    assert_eq!(related["location"]["uri"], json!(uri));
    assert_eq!(
        related["message"],
        json!("the clauses before it already match every value it matches")
    );
    editor.shut_down().expect("the server exits cleanly");
}

#[test]
fn warnings_are_published_with_errors_of_imported_modules() {
    let mut editor = Editor::start();
    editor.initialize();
    let pretty = document("imports", "pretty.mlisp");
    let main = document("imports", "main.mlisp");
    editor.open(&pretty, 1, "infix left 6 _⧺_\n");
    editor.open(
        &main,
        1,
        "open (import \"./pretty\")\n\nmain = \"a\" ⧺ \"b\" ⧺ \"c\"\n",
    );
    let diagnostics = editor.diagnostics(&main, 1);
    assert_eq!(diagnostics.len(), 1, "{diagnostics:#?}");
    let warning = &diagnostics[0];
    assert_eq!(warning["severity"], json!(2));
    assert_eq!(warning["code"], json!("open-fixity"));
    assert_eq!(range(warning), [json!(0), json!(0), json!(0), json!(24)]);
    // An error in the imported module is reported in the module that imports it too, at its
    // start, with the place of the error as related information
    editor.change(&pretty, 2, "infix left 6 _⧺_\n\nbroken = 1 + \"two\"\n");
    let diagnostics = editor.diagnostics(&pretty, 2);
    assert_eq!(diagnostics.len(), 1, "{diagnostics:#?}");
    assert_eq!(
        range(&diagnostics[0]),
        [json!(2), json!(13), json!(2), json!(18)]
    );
    let diagnostics = editor.diagnostics(&main, 1);
    assert_eq!(diagnostics.len(), 1, "{diagnostics:#?}");
    let error = &diagnostics[0];
    assert_eq!(error["severity"], json!(1));
    assert_eq!(range(error), [json!(0), json!(0), json!(0), json!(0)]);
    assert!(
        error["message"]
            .as_str()
            .is_some_and(|message| message.ends_with("at pretty.mlisp:3:14")),
        "{error}"
    );
    let related = &error["relatedInformation"][0]["location"];
    assert_eq!(related["uri"], json!(pretty));
    assert_eq!(
        related["range"],
        json!({"start": {"line": 2, "character": 13}, "end": {"line": 2, "character": 18}})
    );
    editor.shut_down().expect("the server exits cleanly");
}

#[test]
fn hover_shows_the_type_of_a_definition() {
    let mut editor = Editor::start();
    editor.initialize();
    let uri = document("hover", "main.mlisp");
    editor.open(&uri, 1, "double x = x * 2\n\nmain = double 21\n");
    assert_eq!(editor.diagnostics(&uri, 1), Vec::<Value>::new());
    let on_definition = editor.at("textDocument/hover", &uri, 0, 3);
    let shown = on_definition["contents"]["value"]
        .as_str()
        .unwrap_or_default();
    assert!(
        shown.contains("double : Integer → Integer"),
        "{on_definition}"
    );
    let on_use = editor.at("textDocument/hover", &uri, 2, 9);
    let shown = on_use["contents"]["value"].as_str().unwrap_or_default();
    assert!(shown.contains("double : Integer → Integer"), "{on_use}");
    let definition = editor.at("textDocument/definition", &uri, 2, 9);
    assert_eq!(definition["uri"], json!(uri));
    assert_eq!(range(&definition), [json!(0), json!(0), json!(0), json!(6)]);
    editor.shut_down().expect("the server exits cleanly");
}

#[test]
fn formatting_rewrites_the_document_as_mlisp_format_does() {
    let mut editor = Editor::start();
    editor.initialize();
    let uri = document("formatting", "main.mlisp");
    editor.open(&uri, 1, "double   x =   x * 2\n");
    let edits = editor.request(
        "textDocument/formatting",
        json!({
            "textDocument": {"uri": uri},
            "options": {"tabSize": 2, "insertSpaces": true},
        }),
    );
    assert_eq!(
        edits,
        json!([{
            "range": {
                "start": {"line": 0, "character": 0},
                "end": {"line": 1, "character": 0},
            },
            "newText": "double x = x * 2\n",
        }])
    );
    // A document that does not read is left alone
    editor.change(&uri, 2, "double x = (x *\n");
    let edits = editor.request(
        "textDocument/formatting",
        json!({
            "textDocument": {"uri": uri},
            "options": {"tabSize": 2, "insertSpaces": true},
        }),
    );
    assert_eq!(edits, json!([]));
    editor.shut_down().expect("the server exits cleanly");
}

#[test]
fn macro_calls_show_their_expansion_and_are_marked() {
    let mut editor = Editor::start();
    editor.initialize();
    let macros = document("macros", "debugging.mlisp");
    let main = document("macros", "main.mlisp");
    editor.open(
        &macros,
        1,
        "macro debug (expression : Syntax) : Syntax =\n  quote (unquote (Syntax.render \
         expression |> Syntax.text) ++ \" = \" ++ show (unquote expression))\n",
    );
    editor.open(
        &main,
        1,
        "open (import \"./debugging\")\n\nmain = debug (1 + 2)\n",
    );
    assert_eq!(editor.diagnostics(&main, 1), Vec::<Value>::new());
    let hover = editor.at("textDocument/hover", &main, 2, 8);
    let shown = hover["contents"]["value"].as_str().unwrap_or_default();
    assert!(shown.contains("\"1 + 2\""), "{hover}");
    assert_eq!(
        hover["range"],
        json!({"start": {"line": 2, "character": 7}, "end": {"line": 2, "character": 12}})
    );
    let tokens = editor.request(
        "textDocument/semanticTokens/full",
        json!({"textDocument": {"uri": main}}),
    );
    assert_eq!(tokens["data"], json!([2, 7, 5, 0, 0]));
    editor.shut_down().expect("the server exits cleanly");
}

#[test]
fn deeply_nested_documents_check_and_format() {
    // Five times the nesting that a main thread's stack held
    let depth = 10_000;
    let mut editor = Editor::start();
    editor.initialize();
    let uri = document("nesting", "main.mlisp");
    let text = format!("main = {}1{}\n", "(".repeat(depth), ")".repeat(depth));
    editor.open(&uri, 1, &text);
    assert_eq!(editor.diagnostics(&uri, 1), Vec::<Value>::new());
    let hover = editor.at("textDocument/hover", &uri, 0, 2);
    let shown = hover["contents"]["value"].as_str().unwrap_or_default();
    assert!(shown.contains("main : Integer"), "{hover}");
    let edits = editor.request(
        "textDocument/formatting",
        json!({
            "textDocument": {"uri": uri},
            "options": {"tabSize": 2, "insertSpaces": true},
        }),
    );
    assert_eq!(edits[0]["newText"], json!("main = 1\n"));
    editor.shut_down().expect("the server exits cleanly");
}

#[test]
fn exiting_without_shutting_down_is_an_error() {
    let mut editor = Editor::start();
    editor.initialize();
    editor.notify("exit", Value::Null);
    let served = editor.server.join().expect("the server does not panic");
    assert!(served.is_err());
}
