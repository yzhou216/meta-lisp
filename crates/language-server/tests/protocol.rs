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

/// A directory of its own under the temporary directory, which exists and holds the files
/// given, for a test whose documents need a manifest on disk.
fn project(test: &str, files: &[(&str, &str)]) -> PathBuf {
    let directory = std::env::temp_dir().join(format!(
        "meta-lisp-language-server-{test}-{}",
        std::process::id()
    ));
    std::fs::create_dir_all(&directory).expect("the temporary directory takes a directory");
    files.iter().for_each(|(name, text)| {
        std::fs::write(directory.join(name), text).expect("the directory takes a file");
    });
    directory
}

/// The URI of a file in a directory.
fn uri_in(directory: &std::path::Path, file: &str) -> String {
    url::Url::from_file_path(directory.join(file))
        .expect("the directory is absolute")
        .to_string()
}

/// Semantic tokens as an editor shows them: the text each covers, found by its line and its
/// columns in UTF-16 code units, its type and its modifiers, by the legend's names.
fn decoded(text: &str, legend: &Value, data: &Value) -> Vec<(String, String, Vec<String>)> {
    let names = |list: &Value| -> Vec<String> {
        list.as_array()
            .into_iter()
            .flatten()
            .filter_map(|name| name.as_str().map(str::to_owned))
            .collect()
    };
    let (types, modifiers) = (
        names(&legend["tokenTypes"]),
        names(&legend["tokenModifiers"]),
    );
    let numbers = data
        .as_array()
        .into_iter()
        .flatten()
        .filter_map(Value::as_u64)
        .map(|number| usize::try_from(number).expect("a token's number fits"))
        .collect::<Vec<_>>();
    let lines = text.split('\n').collect::<Vec<_>>();
    numbers
        .chunks(5)
        .scan((0, 0), |(line, start), token| {
            let [delta_line, delta_start, length, kind, bits] = token else {
                return None;
            };
            *start = if *delta_line == 0 {
                *start + delta_start
            } else {
                *delta_start
            };
            *line += delta_line;
            let units = lines[*line].encode_utf16().collect::<Vec<_>>();
            let covered = String::from_utf16(&units[*start..*start + length])
                .expect("a token covers whole characters");
            let set = modifiers
                .iter()
                .enumerate()
                .filter(|(index, _)| bits & (1 << index) != 0)
                .map(|(_, name)| name.clone())
                .collect();
            Some((covered, types[*kind].clone(), set))
        })
        .collect()
}

/// Tokens as `decoded` gives them, written briefly: the text, the type, and the modifiers
/// joined with commas.
fn tokens(expected: &[(&str, &str, &str)]) -> Vec<(String, String, Vec<String>)> {
    expected
        .iter()
        .map(|(text, kind, modifiers)| {
            (
                (*text).to_owned(),
                (*kind).to_owned(),
                modifiers
                    .split(',')
                    .filter(|modifier| !modifier.is_empty())
                    .map(str::to_owned)
                    .collect(),
            )
        })
        .collect()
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
    let semantic = &capabilities["semanticTokensProvider"];
    assert_eq!(
        semantic["legend"]["tokenTypes"],
        json!([
            "namespace",
            "type",
            "typeParameter",
            "parameter",
            "variable",
            "property",
            "enumMember",
            "function",
            "macro",
            "keyword",
            "comment",
            "string",
            "number",
            "operator",
        ])
    );
    assert_eq!(
        semantic["legend"]["tokenModifiers"],
        json!(["declaration", "defaultLibrary"])
    );
    assert_eq!(semantic["full"], json!(true));
    assert_eq!(semantic["range"], json!(true));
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
fn hover_names_row_variables_apart_from_type_variables() {
    let mut editor = Editor::start();
    editor.initialize();
    let uri = document("rows", "main.mlisp");
    editor.open(
        &uri,
        1,
        "pick first second = (first.x, second.y)\n\nmain = pick { x = 1 } { y = True }\n",
    );
    assert_eq!(editor.diagnostics(&uri, 1), Vec::<Value>::new());
    let hover = editor.at("textDocument/hover", &uri, 0, 2);
    let shown = hover["contents"]["value"].as_str().unwrap_or_default();
    assert!(
        shown.contains("pick : { x : a | rest } → { y : b | rest2 } → (a, b)"),
        "{hover}"
    );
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
    let found = editor.request(
        "textDocument/semanticTokens/full",
        json!({"textDocument": {"uri": main}}),
    );
    let legend = tokens_legend();
    let text = "open (import \"./debugging\")\n\nmain = debug (1 + 2)\n";
    assert_eq!(
        decoded(text, &legend, &found["data"]),
        tokens(&[
            ("open", "keyword", ""),
            ("\"./debugging\"", "string", ""),
            ("main", "variable", "declaration"),
            ("=", "keyword", ""),
            ("debug", "macro", ""),
            ("1", "number", ""),
            ("+", "operator", "defaultLibrary"),
            ("2", "number", ""),
        ])
    );
    editor.shut_down().expect("the server exits cleanly");
}

/// The legend that the server announces, which a test reads its tokens with.
fn tokens_legend() -> Value {
    let mut editor = Editor::start();
    let legend = editor.initialize()["capabilities"]["semanticTokensProvider"]["legend"].clone();
    editor.shut_down().expect("the server exits cleanly");
    legend
}

const SHAPES: &str = "-- 𝔸 heading\n\
    double : Integer → Integer\n\
    double x = x * 2\n\
    \n\
    type Shape =\n  \
      | Circle Integer\n  \
      | Square Integer\n\
    \n\
    greeting = \"→ 𝔸\" ⧺ \"!\" -- after\n\
    area =\n  \
      | Circle r ⇒ r * r\n  \
      | Square s ⇒ s * s\n";

#[test]
fn semantic_tokens_classify_every_token() {
    let mut editor = Editor::start();
    let legend = editor.initialize()["capabilities"]["semanticTokensProvider"]["legend"].clone();
    let uri = document("classified", "main.mlisp");
    editor.open(&uri, 1, SHAPES);
    assert_eq!(editor.diagnostics(&uri, 1), Vec::<Value>::new());
    let found = editor.request(
        "textDocument/semanticTokens/full",
        json!({"textDocument": {"uri": uri}}),
    );
    assert_eq!(
        decoded(SHAPES, &legend, &found["data"]),
        tokens(&[
            ("-- 𝔸 heading", "comment", ""),
            ("double", "function", "declaration"),
            (":", "keyword", ""),
            ("Integer", "type", "defaultLibrary"),
            ("→", "operator", "defaultLibrary"),
            ("Integer", "type", "defaultLibrary"),
            ("double", "function", "declaration"),
            ("x", "parameter", "declaration"),
            ("=", "keyword", ""),
            ("x", "parameter", ""),
            ("*", "operator", "defaultLibrary"),
            ("2", "number", ""),
            ("type", "keyword", ""),
            ("Shape", "type", "declaration"),
            ("=", "keyword", ""),
            ("|", "keyword", ""),
            ("Circle", "enumMember", "declaration"),
            ("Integer", "type", "defaultLibrary"),
            ("|", "keyword", ""),
            ("Square", "enumMember", "declaration"),
            ("Integer", "type", "defaultLibrary"),
            ("greeting", "variable", "declaration"),
            ("=", "keyword", ""),
            ("\"→ 𝔸\"", "string", ""),
            ("⧺", "operator", "defaultLibrary"),
            ("\"!\"", "string", ""),
            ("-- after", "comment", ""),
            ("area", "function", "declaration"),
            ("=", "keyword", ""),
            ("|", "keyword", ""),
            ("Circle", "enumMember", ""),
            ("r", "parameter", "declaration"),
            ("⇒", "keyword", ""),
            ("r", "parameter", ""),
            ("*", "operator", "defaultLibrary"),
            ("r", "parameter", ""),
            ("|", "keyword", ""),
            ("Square", "enumMember", ""),
            ("s", "parameter", "declaration"),
            ("⇒", "keyword", ""),
            ("s", "parameter", ""),
            ("*", "operator", "defaultLibrary"),
            ("s", "parameter", ""),
        ])
    );
    // A range gives the tokens of the lines it covers, still counted from the document's start
    let line = editor.request(
        "textDocument/semanticTokens/range",
        json!({
            "textDocument": {"uri": uri},
            "range": {"start": {"line": 8, "character": 0}, "end": {"line": 9, "character": 0}},
        }),
    );
    assert_eq!(
        decoded(SHAPES, &legend, &line["data"]),
        tokens(&[
            ("greeting", "variable", "declaration"),
            ("=", "keyword", ""),
            ("\"→ 𝔸\"", "string", ""),
            ("⧺", "operator", "defaultLibrary"),
            ("\"!\"", "string", ""),
            ("-- after", "comment", ""),
        ])
    );
    editor.shut_down().expect("the server exits cleanly");
}

#[test]
fn semantic_tokens_follow_the_notation_of_each_line() {
    // The standard surface opens the Lisp notation for one group, and a block switches to it
    // for its last line, so comments start with `;` there and with `--` elsewhere
    let text = "-- standard\n\
        product = Lisp.Notation.(* 6 7) -- standard\n\
        sum x =\n  \
          open Lisp.Notation\n  \
          (+ x 1) ; Lisp\n\
        answer = 42 -- standard again\n";
    let mut editor = Editor::start();
    let legend = editor.initialize()["capabilities"]["semanticTokensProvider"]["legend"].clone();
    let uri = document("notation", "main.mlisp");
    editor.open(&uri, 1, text);
    assert_eq!(editor.diagnostics(&uri, 1), Vec::<Value>::new());
    let found = editor.request(
        "textDocument/semanticTokens/full",
        json!({"textDocument": {"uri": uri}}),
    );
    let comments = decoded(text, &legend, &found["data"])
        .into_iter()
        .filter(|(_, kind, _)| kind == "comment")
        .map(|(covered, _, _)| covered)
        .collect::<Vec<_>>();
    assert_eq!(
        comments,
        ["-- standard", "-- standard", "; Lisp", "-- standard again"]
    );
    editor.shut_down().expect("the server exits cleanly");
}

#[test]
fn semantic_tokens_of_the_lisp_surface() {
    let directory = project("lisp", &[("mlisp.toml", "prelude = \"lisp\"\n")]);
    let text = "; Größe\n\
        (signature double (-> Integer Integer))\n\
        (define (double x) (* x 2))\n\
        (define main (if (== (double 2) 4) \"ja → 𝔸\" \"nein\"))\n";
    let mut editor = Editor::start();
    let legend = editor.initialize()["capabilities"]["semanticTokensProvider"]["legend"].clone();
    let uri = uri_in(&directory, "main.mlisp");
    editor.open(&uri, 1, text);
    assert_eq!(editor.diagnostics(&uri, 1), Vec::<Value>::new());
    let found = editor.request(
        "textDocument/semanticTokens/full",
        json!({"textDocument": {"uri": uri}}),
    );
    assert_eq!(
        decoded(text, &legend, &found["data"]),
        tokens(&[
            ("; Größe", "comment", ""),
            ("signature", "keyword", ""),
            ("double", "function", "declaration"),
            ("->", "keyword", ""),
            ("Integer", "type", "defaultLibrary"),
            ("Integer", "type", "defaultLibrary"),
            ("define", "keyword", ""),
            ("double", "function", "declaration"),
            ("x", "parameter", "declaration"),
            ("*", "macro", ""),
            ("x", "parameter", ""),
            ("2", "number", ""),
            ("define", "keyword", ""),
            ("main", "variable", "declaration"),
            ("if", "function", "defaultLibrary"),
            ("==", "function", "defaultLibrary"),
            ("double", "function", ""),
            ("2", "number", ""),
            ("4", "number", ""),
            ("\"ja → 𝔸\"", "string", ""),
            ("\"nein\"", "string", ""),
        ])
    );
    editor.shut_down().expect("the server exits cleanly");
    std::fs::remove_dir_all(&directory).expect("the test's directory is removed");
}

#[test]
fn semantic_tokens_of_a_document_with_an_error() {
    let mut editor = Editor::start();
    let legend = editor.initialize()["capabilities"]["semanticTokensProvider"]["legend"].clone();
    let uri = document("errors", "main.mlisp");
    // A document that never checked has its comments, strings and numbers
    let broken = "-- 𝔸 note\ngreeting = \"→\" ⧺ missing 1\n";
    editor.open(&uri, 1, broken);
    assert_eq!(editor.diagnostics(&uri, 1).len(), 1);
    let found = editor.request(
        "textDocument/semanticTokens/full",
        json!({"textDocument": {"uri": uri}}),
    );
    assert_eq!(
        decoded(broken, &legend, &found["data"]),
        tokens(&[
            ("-- 𝔸 note", "comment", ""),
            ("\"→\"", "string", ""),
            ("1", "number", ""),
        ])
    );
    // Once it checks and then breaks again, the lines that the edit left alone keep their
    // tokens, and the changed line has only what the reader classifies
    editor.change(&uri, 2, SHAPES);
    assert_eq!(editor.diagnostics(&uri, 2), Vec::<Value>::new());
    let edited = SHAPES.replace("x = x * 2", "x = x * \"two\" ⧺ y");
    editor.change(&uri, 3, &edited);
    assert_eq!(editor.diagnostics(&uri, 3).len(), 1);
    let found = editor.request(
        "textDocument/semanticTokens/full",
        json!({"textDocument": {"uri": uri}}),
    );
    let decoded = decoded(&edited, &legend, &found["data"]);
    let expected = tokens(&[
        ("-- 𝔸 heading", "comment", ""),
        ("double", "function", "declaration"),
        (":", "keyword", ""),
        ("Integer", "type", "defaultLibrary"),
        ("→", "operator", "defaultLibrary"),
        ("Integer", "type", "defaultLibrary"),
        ("\"two\"", "string", ""),
        ("type", "keyword", ""),
        ("Shape", "type", "declaration"),
    ]);
    assert_eq!(decoded[..expected.len()], expected);
    assert!(
        decoded.contains(&(
            "greeting".to_owned(),
            "variable".to_owned(),
            vec!["declaration".to_owned()]
        )),
        "{decoded:?}"
    );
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

/// Document symbols written briefly: each symbol's name, kind, detail, the lines and columns of
/// its range and of its selection range, and its children.
fn outline(symbols: &Value) -> Vec<Value> {
    let place = |range: &Value| {
        json!([
            range["start"]["line"],
            range["start"]["character"],
            range["end"]["line"],
            range["end"]["character"],
        ])
    };
    symbols
        .as_array()
        .into_iter()
        .flatten()
        .map(|symbol| {
            json!({
                "name": symbol["name"],
                "kind": symbol["kind"],
                "detail": symbol["detail"],
                "range": place(&symbol["range"]),
                "selection": place(&symbol["selectionRange"]),
                "children": outline(&symbol["children"]),
            })
        })
        .collect()
}

const OUTLINED: &str = "double : Integer → Integer\n\
    double x = x * 2\n\
    \n\
    type Größe =\n  \
      | Klein\n  \
      | Groß Integer\n\
    \n\
    type Point = { x : Integer, y : Integer }\n\
    \n\
    area (Klein) = 0\n\
    area (Groß s) = s * s\n\
    \n\
    macro twice (expression : Syntax) : Syntax =\n  \
      quote (unquote expression)\n\
    \n\
    syntax expression \"doubled\" value:expression = double value\n\
    \n\
    alias again double\n\
    größe𝔸 = \"→\"\n";

#[test]
fn document_symbols_outline_the_top_level() {
    let mut editor = Editor::start();
    let capabilities = editor.initialize()["capabilities"].clone();
    assert_eq!(capabilities["documentSymbolProvider"], json!(true));
    let uri = document("symbols", "main.mlisp");
    editor.open(&uri, 1, OUTLINED);
    assert_eq!(editor.diagnostics(&uri, 1), Vec::<Value>::new());
    let symbols = editor.request(
        "textDocument/documentSymbol",
        json!({"textDocument": {"uri": uri}}),
    );
    // The kinds are the protocol's numbers: 10 an enum, 12 a function, 13 a variable, 22 an
    // enum member, 23 a structure and 25 an operator
    let entry = |name: &str, kind: u32, detail: Value, range: [u32; 4], selection: [u32; 4]| {
        json!({
            "name": name,
            "kind": kind,
            "detail": detail,
            "range": range,
            "selection": selection,
            "children": [],
        })
    };
    let shape = {
        let mut shape = entry("Größe", 10, Value::Null, [3, 0, 5, 16], [3, 5, 3, 10]);
        shape["children"] = json!([
            entry("Klein", 22, json!("Größe"), [4, 4, 4, 9], [4, 4, 4, 9]),
            entry(
                "Groß",
                22,
                json!("Integer → Größe"),
                [5, 4, 5, 16],
                [5, 4, 5, 8]
            ),
        ]);
        shape
    };
    assert_eq!(
        outline(&symbols),
        [
            entry(
                "double",
                12,
                json!("Integer → Integer"),
                [0, 0, 1, 16],
                [1, 0, 1, 6]
            ),
            shape,
            entry(
                "Point",
                23,
                json!("{ x : Integer, y : Integer }"),
                [7, 0, 7, 41],
                [7, 5, 7, 10]
            ),
            entry(
                "area",
                12,
                json!("Größe → Integer"),
                [9, 0, 10, 21],
                [9, 0, 9, 4]
            ),
            entry(
                "twice",
                12,
                json!("macro Syntax → Syntax"),
                [12, 0, 13, 28],
                [12, 6, 12, 11]
            ),
            entry(
                "doubled value",
                25,
                json!("expression"),
                [15, 0, 15, 59],
                [15, 0, 15, 59]
            ),
            entry(
                "again",
                12,
                json!("Integer → Integer"),
                [17, 0, 17, 18],
                [17, 6, 17, 11]
            ),
            entry(
                "größe𝔸",
                13,
                json!("String"),
                [18, 0, 18, 13],
                [18, 0, 18, 7]
            ),
        ]
    );
    // A version that does not check keeps the outline, with the entry around the change grown
    // over it, and each later version that does not check keeps what the one before kept,
    // without an entry whose name the change touched
    let broken = OUTLINED.replace("s * s", "s * missing");
    editor.change(&uri, 2, &broken);
    assert_eq!(editor.diagnostics(&uri, 2).len(), 1);
    let symbols = outline(&editor.request(
        "textDocument/documentSymbol",
        json!({"textDocument": {"uri": uri}}),
    ));
    assert_eq!(symbols.len(), 8);
    assert_eq!(symbols[3]["name"], json!("area"));
    assert_eq!(symbols[3]["range"], json!([9, 0, 11, 0]));
    assert_eq!(symbols[3]["selection"], json!([9, 0, 9, 4]));
    let renamed = broken.replace("again double", "agian double");
    editor.change(&uri, 3, &renamed);
    assert_eq!(editor.diagnostics(&uri, 3).len(), 1);
    let symbols = outline(&editor.request(
        "textDocument/documentSymbol",
        json!({"textDocument": {"uri": uri}}),
    ));
    let names = symbols
        .iter()
        .map(|symbol| symbol["name"].clone())
        .collect::<Vec<_>>();
    assert_eq!(
        names,
        [
            "double",
            "Größe",
            "Point",
            "area",
            "twice",
            "doubled value",
            "größe𝔸"
        ]
    );
    assert_eq!(symbols[1]["children"][1]["selection"], json!([5, 4, 5, 8]));
    assert_eq!(symbols[6]["selection"], json!([18, 0, 18, 7]));
    editor.shut_down().expect("the server exits cleanly");
}

#[test]
fn document_symbols_of_the_lisp_surface() {
    let directory = project("lisp-symbols", &[("mlisp.toml", "prelude = \"lisp\"\n")]);
    let text = "; Größe\n\
        (signature double (-> Integer Integer))\n\
        (define (double x) (* x 2))\n\
        (type (Tree a) (Leaf) (Node (Tree a) a (Tree a)))\n";
    let mut editor = Editor::start();
    editor.initialize();
    let uri = uri_in(&directory, "main.mlisp");
    editor.open(&uri, 1, text);
    assert_eq!(editor.diagnostics(&uri, 1), Vec::<Value>::new());
    let symbols = outline(&editor.request(
        "textDocument/documentSymbol",
        json!({"textDocument": {"uri": uri}}),
    ));
    let summary = symbols
        .iter()
        .map(|symbol| {
            (
                symbol["name"].clone(),
                symbol["detail"].clone(),
                symbol["range"].clone(),
                symbol["selection"].clone(),
            )
        })
        .collect::<Vec<_>>();
    assert_eq!(
        summary,
        [
            (
                json!("double"),
                json!("Integer → Integer"),
                json!([1, 0, 2, 27]),
                json!([2, 9, 2, 15])
            ),
            (
                json!("Tree"),
                Value::Null,
                json!([3, 0, 3, 49]),
                json!([3, 7, 3, 11])
            ),
        ]
    );
    let constructors = symbols[1]["children"]
        .as_array()
        .into_iter()
        .flatten()
        .map(|constructor| (constructor["name"].clone(), constructor["detail"].clone()))
        .collect::<Vec<_>>();
    assert_eq!(
        constructors,
        [
            (json!("Leaf"), json!("Tree a")),
            (json!("Node"), json!("Tree a → a → Tree a → Tree a")),
        ]
    );
    editor.shut_down().expect("the server exits cleanly");
    std::fs::remove_dir_all(&directory).expect("the test's directory is removed");
}

/// Completion items written briefly: each label with its kind and detail.
fn offered(items: &Value) -> Vec<(String, Value, Value)> {
    items
        .as_array()
        .into_iter()
        .flatten()
        .map(|item| {
            (
                item["label"].as_str().unwrap_or_default().to_owned(),
                item["kind"].clone(),
                item["detail"].clone(),
            )
        })
        .collect()
}

/// The item with a label among completion items, as `offered` writes it.
fn item<'items>(
    items: &'items [(String, Value, Value)],
    label: &str,
) -> Option<&'items (String, Value, Value)> {
    items.iter().find(|(found, _, _)| found == label)
}

const SCALED: &str = "Other = import \"./other\"\n\
    point = { größe = 1, y = 2 }\n\
    scale factor =\n  \
      doubled = factor * 2\n  \
      doubled + point.größe -- 𝔸 note\n\
    main = scale 2\n";

#[test]
fn completion_offers_the_names_in_scope() {
    let mut editor = Editor::start();
    let capabilities = editor.initialize()["capabilities"].clone();
    assert_eq!(
        capabilities["completionProvider"]["triggerCharacters"],
        json!(["."])
    );
    let other = document("completion", "other.mlisp");
    let main = document("completion", "main.mlisp");
    editor.open(&other, 1, "twice f x = f (f x)\nlimit = 3\n");
    editor.open(&main, 1, SCALED);
    assert_eq!(editor.diagnostics(&main, 1), Vec::<Value>::new());
    // The kinds are the protocol's numbers: 3 a function, 5 a field, 6 a variable, 9 a module,
    // 20 an enum member and 22 a structure.  The cursor is after `doubled + `
    let items = offered(&editor.at("textDocument/completion", &main, 4, 12));
    assert_eq!(
        item(&items, "factor"),
        Some(&("factor".to_owned(), json!(6), json!("Integer")))
    );
    assert_eq!(
        item(&items, "doubled"),
        Some(&("doubled".to_owned(), json!(6), json!("Integer")))
    );
    assert_eq!(
        item(&items, "scale"),
        Some(&("scale".to_owned(), json!(3), json!("Integer → Integer")))
    );
    assert_eq!(
        item(&items, "Other").map(|(_, kind, _)| kind),
        Some(&json!(9))
    );
    assert_eq!(
        item(&items, "map").map(|(_, kind, _)| kind),
        Some(&json!(3))
    );
    assert_eq!(
        item(&items, "True").map(|(_, kind, _)| kind),
        Some(&json!(20))
    );
    assert_eq!(
        item(&items, "Integer").map(|(_, kind, _)| kind),
        Some(&json!(22))
    );
    // Neither a name bound after the cursor, nor an operator, nor a kernel name
    assert_eq!(item(&items, "main"), None);
    assert_eq!(item(&items, "_+_"), None);
    assert!(items.iter().all(|(label, _, _)| !label.starts_with('%')));
    // Outside the block, its names are not in scope
    let outside = offered(&editor.at("textDocument/completion", &main, 5, 13));
    assert_eq!(item(&outside, "doubled"), None);
    assert!(item(&outside, "scale").is_some());
    // Nothing is offered inside a comment, whose column counts the code units of `𝔸`
    let in_comment = editor.at("textDocument/completion", &main, 4, 33);
    assert_eq!(in_comment, json!([]));
    editor.shut_down().expect("the server exits cleanly");
}

#[test]
fn completion_offers_the_fields_of_modules_and_records() {
    let mut editor = Editor::start();
    editor.initialize();
    let other = document("fields", "other.mlisp");
    let main = document("fields", "main.mlisp");
    editor.open(&other, 1, "twice f x = f (f x)\nlimit = 3\n");
    editor.open(&main, 1, SCALED);
    assert_eq!(editor.diagnostics(&main, 1), Vec::<Value>::new());
    // A name and a separator do not read, so the names come from the version that checked
    let module = SCALED.replace("main = scale 2", "main = \"→ 𝔸\" ⧺ Other.");
    editor.change(&main, 2, &module);
    assert_eq!(editor.diagnostics(&main, 2).len(), 1);
    // `"→ 𝔸"` takes six code units, so the separator ends at character 22
    let items = offered(&editor.at("textDocument/completion", &main, 5, 22));
    assert_eq!(
        items,
        [
            ("limit".to_owned(), json!(5), json!("Integer")),
            ("twice".to_owned(), json!(3), json!("(a → a) → a → a")),
        ]
    );
    let record = SCALED.replace("main = scale 2", "main = point.gr");
    editor.change(&main, 3, &record);
    assert_eq!(editor.diagnostics(&main, 3).len(), 1);
    let items = offered(&editor.at("textDocument/completion", &main, 5, 15));
    assert_eq!(
        items,
        [
            ("größe".to_owned(), json!(5), json!("Integer")),
            ("y".to_owned(), json!(5), json!("Integer")),
        ]
    );
    // A qualifier that names nothing with fields gets nothing
    let unknown = SCALED.replace("main = scale 2", "main = scale.");
    editor.change(&main, 4, &unknown);
    assert_eq!(editor.diagnostics(&main, 4).len(), 1);
    assert_eq!(
        editor.at("textDocument/completion", &main, 5, 13),
        json!([])
    );
    editor.shut_down().expect("the server exits cleanly");
}

#[test]
fn completion_in_the_lisp_surface() {
    let directory = project("lisp-completion", &[("mlisp.toml", "prelude = \"lisp\"\n")]);
    let text = "; Größe 𝔸\n\
        (define (double größe) (* größe 2))\n\
        (define main (double 21))\n";
    let mut editor = Editor::start();
    editor.initialize();
    let uri = uri_in(&directory, "main.mlisp");
    editor.open(&uri, 1, text);
    assert_eq!(editor.diagnostics(&uri, 1), Vec::<Value>::new());
    // Inside the body of `double`, after `(* `
    let items = offered(&editor.at("textDocument/completion", &uri, 1, 26));
    assert_eq!(
        item(&items, "größe"),
        Some(&("größe".to_owned(), json!(6), json!("Integer")))
    );
    assert_eq!(
        item(&items, "double"),
        Some(&("double".to_owned(), json!(3), json!("Integer → Integer")))
    );
    assert_eq!(item(&items, "main"), None);
    let after = offered(&editor.at("textDocument/completion", &uri, 2, 14));
    assert_eq!(item(&after, "größe"), None);
    assert!(item(&after, "double").is_some());
    editor.shut_down().expect("the server exits cleanly");
    std::fs::remove_dir_all(&directory).expect("the test's directory is removed");
}
