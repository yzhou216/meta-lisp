// SPDX-FileCopyrightText: 2026 Yiyu Zhou <yiyu@yiyuzhou.io>
//
// SPDX-License-Identifier: GPL-3.0-or-later

//! The nothing-reserved rule: the compiler knows no name that the library defines.
//!
//! The test expands every module of the bundled library and collects what it exports: the
//! names of its values and types, the spellings and parts of its operators, the literals of its
//! syntax rules and the spellings of its token rules.  It then parses the Rust sources of the
//! compiler crates with `syn` and fails when a string, character or byte literal equals one of
//! them, since such a literal would let the compiler treat a library name specially.  Test code
//! is left out: the `tests` modules and files, items marked `#[test]` or `#[cfg(test)]`, and
//! the generator of test programs.  The allow list below holds the exceptions, each with the
//! reason it is one.

use std::{
    collections::{BTreeMap, BTreeSet},
    fs,
    path::{Path, PathBuf},
};

use meta_lisp_driver::{Manifest, Session, Sources};
use meta_lisp_tree::{NotationBinding, Piece, TokenRule};
use proc_macro2::{TokenStream, TokenTree};
use syn::{
    Attribute, ImplItem, Item, Lit, Macro, TraitItem,
    visit::{self, Visit},
};

/// Literals that may equal a library name, where, and why.
struct Allowed {
    literals: &'static [&'static str],
    /// The crate whose sources may hold them, or `None` for every crate
    place: Option<&'static str>,
    reason: &'static str,
}

/// The exceptions to the rule.  An entry that no literal needs any more fails the test, so the
/// list stays as short as the sources allow.
const ALLOWED: &[Allowed] = &[
    // The kernel's own spellings, which hold before any token rule or syntax rule exists
    Allowed {
        literals: &["(", ")"],
        place: None,
        reason: "the kernel's parentheses, the only grouping before any bracket rule",
    },
    Allowed {
        literals: &[".", "+", "-"],
        place: Some("reader"),
        reason: "the point of a float literal and the sign of its exponent, which the kernel \
                 lexes before delimiters",
    },
    Allowed {
        literals: &["{", "}"],
        place: Some("reader"),
        reason: "the braces of a \\u{...} escape in a string literal",
    },
    Allowed {
        literals: &["+", "*", ":", ",", "|"],
        place: Some("notation"),
        reason: "the piece notation of %syntax, which the kernel reads with a fixed grammar",
    },
    Allowed {
        literals: &["type", "name", "integer", "group", "block"],
        place: Some("notation"),
        reason: "categories of the holes of %syntax, which the kernel defines",
    },
    Allowed {
        literals: &["..."],
        place: Some("notation"),
        reason: "the repetition of templates, which the kernel reads by position inside a \
                 template as it reads %each, and which the preludes make one token",
    },
    Allowed {
        literals: &["left", "right", "prefix", "postfix"],
        place: Some("expander"),
        reason: "the associativities that %fixity takes",
    },
    Allowed {
        literals: &[
            "alias",
            "clause",
            "constructor",
            "field",
            "let",
            "macro",
            "type",
        ],
        place: Some("expander"),
        reason: "the alias kind of %token, and labels of the paths that name scopes, which \
                 never meet a program's names",
    },
    Allowed {
        literals: &[
            "remainder",
            "toString",
            "squareRoot",
            "fromInteger",
            "truncate",
            "append",
            "length",
        ],
        place: Some("kernel"),
        reason: "fields of the kernel's primitive records, such as %string.length",
    },
    // Departures that doc/status.md describes
    Allowed {
        literals: &["Context", "List", "Syntax"],
        place: Some("expander"),
        reason: "a macro's parameter shapes are read from the names in its written \
                 annotations, where the design has the prelude's macro rule build them",
    },
    Allowed {
        literals: &[
            "*",
            "+",
            ",",
            "-",
            "--",
            "-_",
            ":",
            ";",
            "=",
            "_*_",
            "_+_",
            "_,_",
            "_-_",
            "_→_",
            "_∧_",
            "_∨_",
            "_∷_",
            "_⧺_",
            "|",
            "→",
            "⇒",
            "⧺",
            "abort",
            "alias",
            "and",
            "annotate",
            "as",
            "cond",
            "Cons",
            "context",
            "Context",
            "define",
            "False",
            "hide",
            "if_then_else_",
            "import",
            "infix",
            "lambda",
            "left",
            "let",
            "list",
            "macro",
            "match",
            "match-lambda",
            "negate",
            "Nil",
            "open",
            "or",
            "otherwise",
            "pair",
            "postfix",
            "prefix",
            "quote",
            "record",
            "rest",
            "right",
            "signature",
            "syntax",
            "Syntax",
            "token",
            "True",
            "type",
            "type-alias",
            "unquote",
            "unquoteSplice",
            "update",
            "when",
            "where",
            "with",
        ],
        place: Some("printer"),
        reason: "the printers recognize the shapes of the bundled surfaces' rules and write \
                 their spellings, where the design derives a printer from each rule",
    },
    // Output for people, which names no binding of the program
    Allowed {
        literals: &[
            "Integer", "Float", "String", "List", "Syntax", "Pair", "_,_",
        ],
        place: Some("types"),
        reason: "how mlisp types and type errors write the kernel's types and pair types, \
                 with the standard prelude's names",
    },
    Allowed {
        literals: &["rest"],
        place: Some("types"),
        reason: "how mlisp types and type errors name row variables, as doc/types.md names \
                 them in printed types",
    },
    Allowed {
        literals: &["Nil"],
        place: Some("patterns"),
        reason: "how a missing case writes the kernel's empty list",
    },
    Allowed {
        literals: &["_,_"],
        place: Some("evaluator"),
        reason: "show writes a value of the pair constructor as a tuple, as the standard \
                 surface does",
    },
    Allowed {
        literals: &["_,_", "."],
        place: Some("runtime"),
        reason: "show writes a pair as a tuple, and a float with a point",
    },
    Allowed {
        literals: &["_,_", ",", ".", "..."],
        place: Some("tree"),
        reason: "Syntax.render writes a pair as a tuple, a float with a point, and a block \
                 without source text as dots",
    },
    Allowed {
        literals: &["abort"],
        place: Some("command-line"),
        reason: "the code of the diagnostic for an abort, which sets the exit status",
    },
    Allowed {
        literals: &["[", "]", "|", ",", ".", "...", ";", ":", "--"],
        place: Some("command-line"),
        reason: "the brackets, bars and dots of a usage line, the punctuation that ends a word, \
                 the dashes of an option, and the point of a roff request or a page's section, in \
                 the manual pages",
    },
    Allowed {
        literals: &["abort", "+", ".", "/"],
        place: Some("driver"),
        reason: "the code of the abort diagnostic, the separator of the compiler's version \
                 and fingerprint, and paths",
    },
    Allowed {
        literals: &["."],
        place: Some("language-server"),
        reason: "the character that asks an editor for completion, which the server announces \
                 before it reads any notation, and which separates a qualified name only where \
                 the notation in scope makes it a delimiter",
    },
    // Names in generated code
    Allowed {
        literals: &[
            "pair",
            "integer",
            "float",
            "text",
            "record",
            "match",
            "constructor",
            "field",
        ],
        place: Some("code-generation"),
        reason: "names of LLVM values and labels",
    },
    Allowed {
        literals: &["lambda", "."],
        place: Some("lowering"),
        reason: "the name of a lifted closure, and the separator of a symbol's parts",
    },
];

/// Crates that are not part of the compiler.
const NOT_COMPILER: &[(&str, &str)] = &[(
    "generator",
    "it generates kernel programs for the tests, and the tool never runs it",
)];

/// No sources: the library comes from the copies bundled in the driver.
struct Nothing;

impl Sources for Nothing {
    fn read(&self, _: &Path) -> Option<String> {
        None
    }
}

fn workspace() -> PathBuf {
    Path::new(env!("CARGO_MANIFEST_DIR")).join("../..")
}

/// Every file under a directory with an extension, in sorted order.
fn files_under(directory: &Path, extension: &str) -> Vec<PathBuf> {
    let entries: BTreeSet<PathBuf> = fs::read_dir(directory)
        .unwrap_or_else(|error| panic!("cannot read {}: {error}", directory.display()))
        .filter_map(Result::ok)
        .map(|entry| entry.path())
        .collect();
    entries
        .into_iter()
        .flat_map(|path| {
            if path.is_dir() {
                files_under(&path, extension)
            } else if path.extension().is_some_and(|found| found == extension) {
                vec![path]
            } else {
                Vec::new()
            }
        })
        .collect()
}

/// The literal tokens of syntax rule pieces, in every alternative of every group.
fn literals(pieces: &[Piece]) -> Vec<String> {
    pieces
        .iter()
        .flat_map(|piece| match piece {
            Piece::Literal(text) => vec![text.to_string()],
            Piece::Separated { separator, .. } => vec![separator.to_string()],
            Piece::Group { alternatives, .. } => alternatives
                .iter()
                .flat_map(|alternative| literals(alternative))
                .collect(),
            Piece::Hole { .. } => Vec::new(),
        })
        .collect()
}

/// The spellings that a notation binding exports.
fn notation_names(binding: &NotationBinding) -> Vec<String> {
    match binding {
        NotationBinding::Token(rule) => match rule {
            TokenRule::Comment(marker) | TokenRule::Delimiter(marker) => vec![marker.to_string()],
            TokenRule::BlockComment(open, close)
            | TokenRule::Bracket(open, close)
            | TokenRule::Alias(open, close) => vec![open.to_string(), close.to_string()],
        },
        NotationBinding::Fixity(fixity) => [fixity.spelling.to_string()]
            .into_iter()
            .chain(fixity.parts().map(ToString::to_string))
            .collect(),
        NotationBinding::Rule(rule) => literals(&rule.pieces),
        NotationBinding::HideToken(_)
        | NotationBinding::HideFixity(_)
        | NotationBinding::HideRules { .. }
        | NotationBinding::Mixfix(_)
        | NotationBinding::HideAllRules
        | NotationBinding::HideAllTokens => Vec::new(),
    }
}

/// Every name and operator part that the bundled library exports, with the first module that
/// exports it.
fn library_names() -> BTreeMap<String, String> {
    let library = workspace().join("library");
    let session = Session::new("/project", Manifest::default(), &Nothing);
    files_under(&library, "mlisp")
        .iter()
        .flat_map(|path| {
            // Joined with slashes, as library module names are, whatever the platform writes
            let module = path
                .strip_prefix(&library)
                .unwrap_or(path)
                .with_extension("")
                .components()
                .map(|component| component.as_os_str().to_string_lossy().into_owned())
                .collect::<Vec<_>>()
                .join("/");
            let expanded = session
                .expand_library(&module)
                .unwrap_or_else(|diagnostic| panic!("{module}: {}", diagnostic.message));
            let exports = expanded.exports;
            exports
                .values
                .iter()
                .map(|(name, _)| name.to_string())
                .chain(exports.types.iter().map(|(name, _)| name.to_string()))
                .chain(exports.notation.iter().flat_map(notation_names))
                .map(|name| (name, module.clone()))
                .collect::<Vec<_>>()
        })
        .fold(BTreeMap::new(), |names, (name, module)| {
            names
                .into_iter()
                .chain((!name.is_empty()).then_some((name, module)))
                .collect()
        })
}

/// A literal in the source of a compiler crate.
#[derive(Debug)]
struct Found {
    value: String,
    line: usize,
}

/// Collects the literals of a file, outside attributes and test code.
#[derive(Default)]
struct Literals {
    found: Vec<Found>,
}

/// Whether an item is test code, by a `#[test]` or `#[cfg(test)]` attribute.
fn is_test(attributes: &[Attribute]) -> bool {
    attributes.iter().any(|attribute| {
        attribute.path().is_ident("test")
            || (attribute.path().is_ident("cfg")
                && attribute
                    .parse_args::<syn::Ident>()
                    .is_ok_and(|argument| argument == "test"))
    })
}

impl Literals {
    fn record(&mut self, literal: &Lit) {
        let value = match literal {
            Lit::Str(text) => Some(text.value()),
            Lit::Char(character) => Some(character.value().to_string()),
            Lit::ByteStr(bytes) => String::from_utf8(bytes.value()).ok(),
            Lit::Byte(byte) => Some(char::from(byte.value()).to_string()),
            _ => None,
        };
        if let Some(value) = value {
            self.found.push(Found {
                value,
                line: literal.span().start().line,
            });
        }
    }

    /// The literals inside a macro's tokens, which `syn` does not parse.
    fn record_tokens(&mut self, tokens: TokenStream) {
        tokens.into_iter().for_each(|token| match token {
            TokenTree::Literal(literal) => self.record(&Lit::new(literal)),
            TokenTree::Group(group) => self.record_tokens(group.stream()),
            TokenTree::Ident(_) | TokenTree::Punct(_) => {}
        });
    }
}

impl<'source> Visit<'source> for Literals {
    fn visit_attribute(&mut self, _: &'source Attribute) {
        // Doc comments and attribute arguments are not code
    }

    fn visit_item(&mut self, item: &'source Item) {
        let attributes = match item {
            Item::Fn(function) => &function.attrs,
            Item::Mod(module) => &module.attrs,
            Item::Impl(implementation) => &implementation.attrs,
            Item::Const(constant) => &constant.attrs,
            Item::Static(value) => &value.attrs,
            Item::Use(using) => &using.attrs,
            _ => return visit::visit_item(self, item),
        };
        if !is_test(attributes) {
            visit::visit_item(self, item);
        }
    }

    fn visit_impl_item(&mut self, item: &'source ImplItem) {
        if !matches!(item, ImplItem::Fn(function) if is_test(&function.attrs)) {
            visit::visit_impl_item(self, item);
        }
    }

    fn visit_trait_item(&mut self, item: &'source TraitItem) {
        if !matches!(item, TraitItem::Fn(function) if is_test(&function.attrs)) {
            visit::visit_trait_item(self, item);
        }
    }

    fn visit_lit(&mut self, literal: &'source Lit) {
        self.record(literal);
    }

    fn visit_macro(&mut self, invocation: &'source Macro) {
        self.record_tokens(invocation.tokens.clone());
    }
}

/// The Rust files of the compiler crates, without test files, by crate.
fn compiler_sources() -> Vec<(String, PathBuf)> {
    let crates = workspace().join("crates");
    files_under(&crates, "rs")
        .into_iter()
        .filter_map(|path| {
            let relative = path.strip_prefix(&crates).ok()?.to_path_buf();
            let mut components = relative
                .components()
                .map(|component| component.as_os_str().to_string_lossy().into_owned());
            let name = components.next()?;
            let directory = components.next()?;
            let rest: Vec<String> = components.collect();
            let is_test = rest
                .first()
                .is_some_and(|first| first == "tests" || first == "tests.rs");
            let is_compiler = directory == "src"
                && !is_test
                && NOT_COMPILER.iter().all(|(excluded, _)| *excluded != name);
            is_compiler.then_some((name, path))
        })
        .collect()
}

/// A literal of a compiler crate that equals a library name.
struct Clash {
    crate_name: String,
    path: PathBuf,
    found: Found,
    module: String,
}

/// The literals of the compiler crates that equal a library name.
fn clashes(names: &BTreeMap<String, String>) -> Vec<Clash> {
    compiler_sources()
        .into_iter()
        .flat_map(|(crate_name, path)| {
            let text = fs::read_to_string(&path)
                .unwrap_or_else(|error| panic!("cannot read {}: {error}", path.display()));
            let file = syn::parse_file(&text)
                .unwrap_or_else(|error| panic!("cannot parse {}: {error}", path.display()));
            let mut literals = Literals::default();
            literals.visit_file(&file);
            literals
                .found
                .into_iter()
                .filter_map(|found| {
                    names.get(&found.value).map(|module| Clash {
                        crate_name: crate_name.clone(),
                        path: path.clone(),
                        found,
                        module: module.clone(),
                    })
                })
                .collect::<Vec<_>>()
        })
        .collect()
}

/// The allowance that covers a clash, for its crate or for every crate.
fn allowance<'clash>(
    clash: &'clash Clash,
    allowances: &BTreeMap<(&str, Option<&str>), &str>,
) -> Option<(&'clash str, Option<&'clash str>)> {
    [Some(clash.crate_name.as_str()), None]
        .into_iter()
        .map(|place| (clash.found.value.as_str(), place))
        .find(|key| allowances.contains_key(key))
}

#[test]
fn the_compiler_reserves_no_name_of_the_library() {
    let allowances: BTreeMap<(&str, Option<&str>), &str> = ALLOWED
        .iter()
        .flat_map(|allowed| {
            allowed
                .literals
                .iter()
                .map(|literal| ((*literal, allowed.place), allowed.reason))
        })
        .collect();
    let clashes = clashes(&library_names());
    let used: BTreeSet<(&str, Option<&str>)> = clashes
        .iter()
        .filter_map(|clash| allowance(clash, &allowances))
        .collect();
    let found = clashes
        .iter()
        .filter(|clash| allowance(clash, &allowances).is_none())
        .map(|clash| {
            format!(
                "{}:{}: {:?} is exported by {}",
                clash
                    .path
                    .strip_prefix(workspace())
                    .unwrap_or(&clash.path)
                    .display(),
                clash.found.line,
                clash.found.value,
                clash.module
            )
        });
    let stale = allowances
        .iter()
        .filter(|(allowance, _)| !used.contains(allowance))
        .map(|((literal, place), reason)| {
            format!(
                "the allowed literal {literal:?}{} ({reason}) is no longer needed",
                place
                    .map(|place| format!(" in {place}"))
                    .unwrap_or_default()
            )
        });
    let errors: Vec<String> = found.chain(stale).collect();
    assert!(errors.is_empty(), "{}", errors.join("\n"));
}
