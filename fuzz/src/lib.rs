// SPDX-FileCopyrightText: 2026 Yiyu Zhou <yiyu@yiyuzhou.io>
//
// SPDX-License-Identifier: GPL-3.0-or-later

//! What the fuzz targets check.  The reader targets read a whole file with fixed token rules
//! and check that its tokens, its comments and the whitespace between them give the text back,
//! since the reader keeps no other concrete tree.  The parser and formatter targets expand the
//! input with a session that compiled the bundled library once, when the target started.  Every
//! target checks that each span a diagnostic or a kernel term carries lies inside its file and
//! on character boundaries, and draws each diagnostic as `mlisp` would.  Each check runs on a
//! thread with the stack that `mlisp` gives the compiler, so that the targets reach the nesting
//! the tool handles instead of overflowing the smaller stack of libFuzzer's thread.

use std::{
    iter,
    path::Path,
    sync::{LazyLock, Mutex, PoisonError},
};

use meta_lisp_diagnostics::{Diagnostic, Outcome, SourceFile, Span};
use meta_lisp_driver::{Manifest, PreludeChoice, Session, Sources, kernel_terms, with_large_stack};
use meta_lisp_expander::ExpandedModule;
use meta_lisp_kernel::{Clause, Expression, Fragment, Identifier, Pattern, TypeSyntax};
use meta_lisp_reader::{BlockShape, Item, Line, Token, TokenKind, block_lines, comments, tokens};
use meta_lisp_tree::{Syntax, SyntaxKind, TokenRules};
use miette::{GraphicalReportHandler, GraphicalTheme, NarratableReportHandler};

/// Runs a check on a thread with the compiler's stack.
fn on_compiler_stack(check: impl FnOnce() + Send) {
    with_large_stack(check).expect("a thread with a large stack starts");
}

/// Path of the input in a session.  An import path always gets the `.mlisp` extension, so no
/// import can name the input, and no state that one input leaves in a session reaches another.
const INPUT_FILE: &str = "input.fuzz";

/// Source text of the input that a session reads next.
struct Input(Mutex<String>);

impl Sources for Input {
    fn read(&self, path: &Path) -> Option<String> {
        (path == Path::new("/project").join(INPUT_FILE)).then(|| {
            self.0
                .lock()
                .unwrap_or_else(PoisonError::into_inner)
                .clone()
        })
    }
}

static INPUT: Input = Input(Mutex::new(String::new()));

fn session(prelude: PreludeChoice) -> Session<'static> {
    let manifest = Manifest {
        prelude,
        ..Manifest::default()
    };
    let session = Session::new("/project", manifest, &INPUT);
    // Compiles the bundled library before the first input
    let _ = expand_in(&session, "");
    session
}

/// Session of a project whose prelude is the standard one.
pub static STANDARD: LazyLock<Session<'static>> =
    LazyLock::new(|| session(PreludeChoice::Standard));

/// Session of a project whose prelude reads the Lisp surface.
pub static LISP: LazyLock<Session<'static>> = LazyLock::new(|| session(PreludeChoice::Lisp));

/// The token rules that a module of the standard surface starts with.
pub static STANDARD_TOKENS: LazyLock<TokenRules> = LazyLock::new(|| {
    expand_in(&STANDARD, "")
        .map(|module| module.notation.tokens.clone())
        .unwrap_or_else(|diagnostic| {
            panic!("the standard prelude expands: {}", diagnostic.render())
        })
});

fn expand_in(session: &Session, text: &str) -> Outcome<ExpandedModule> {
    *INPUT.0.lock().unwrap_or_else(PoisonError::into_inner) = text.to_owned();
    session.expand_file(Path::new(INPUT_FILE))
}

fn format_in(session: &Session, text: &str) -> Outcome<String> {
    *INPUT.0.lock().unwrap_or_else(PoisonError::into_inner) = text.to_owned();
    session.format_file(Path::new(INPUT_FILE))
}

/// Checks that a span lies inside its file and starts and ends on character boundaries.
pub fn check_span(span: &Span) {
    let text = span.source().text();
    assert!(
        span.start() <= span.end() && span.end() <= text.len(),
        "the span {}..{} of {} lies outside its {} bytes",
        span.start(),
        span.end(),
        span.source().path(),
        text.len()
    );
    assert!(
        text.is_char_boundary(span.start()) && text.is_char_boundary(span.end()),
        "the span {}..{} of {} splits a character",
        span.start(),
        span.end(),
        span.source().path()
    );
}

/// Checks a diagnostic's span and draws it in both of the styles that `mlisp` draws.
pub fn check_diagnostic(diagnostic: &Diagnostic) {
    diagnostic.span.iter().for_each(check_span);
    let mut graphical = String::new();
    let mut narrated = String::new();
    let drawn = GraphicalReportHandler::new_themed(GraphicalTheme::unicode_nocolor())
        .render_report(&mut graphical, diagnostic)
        .and_then(|()| NarratableReportHandler::new().render_report(&mut narrated, diagnostic));
    assert!(
        drawn.is_ok(),
        "the diagnostic `{}` cannot be drawn",
        diagnostic.code
    );
}

/// Checks the outcome of a stage: the spans of its error, or nothing.
fn check_outcome<T>(outcome: &Outcome<T>) {
    if let Err(diagnostic) = outcome {
        check_diagnostic(diagnostic);
    }
}

/// Reads a whole file with fixed token rules, and checks the lines that layout makes of it and
/// the tokens and comments that the lexer finds in it.
pub fn check_reading(text: &str, rules: &TokenRules) {
    on_compiler_stack(|| {
        let source = SourceFile::new("input.mlisp", text);
        let end = text.len();
        let lexed = tokens(&source, 0, end, rules);
        let found = comments(&source, 0, end, rules);
        let laid_out = lines_of_block(&source, 0, BlockShape::file(&source), rules);
        check_outcome(&lexed);
        check_outcome(&found);
        check_outcome(&laid_out);
        if let (Ok(lexed), Ok(found), Ok(laid_out)) = (lexed, found, laid_out) {
            laid_out.iter().for_each(|line| check_line(line, end));
            let tokens_laid_out = laid_out
                .iter()
                .flat_map(|line| line.items.iter())
                .flat_map(item_tokens)
                .collect::<Vec<_>>();
            let starts = |tokens: &[Token]| {
                tokens
                    .iter()
                    .map(|token| (token.span.start(), token.span.end()))
                    .collect::<Vec<_>>()
            };
            assert_eq!(
                starts(&tokens_laid_out),
                starts(&lexed),
                "layout and the lexer find different tokens"
            );
            check_lossless(text, rules, &lexed, &found);
        }
    });
}

/// Every line of a block, and of every block nested in it, in the order of the text.
fn lines_of_block(
    source: &std::sync::Arc<SourceFile>,
    offset: usize,
    block: BlockShape,
    rules: &TokenRules,
) -> Outcome<Vec<Line>> {
    block_lines(source, offset, block, rules)?
        .into_iter()
        .try_fold(Vec::new(), |lines, line| {
            let nested = line
                .items
                .iter()
                .filter_map(|item| match item {
                    Item::Nested(nested) => Some(nested.clone()),
                    _ => None,
                })
                .collect::<Vec<_>>();
            let inner = nested.iter().try_fold(Vec::new(), |inner, group| {
                lines_of_block(source, group.start, BlockShape::of(group), rules)
                    .map(|lines| inner.into_iter().chain(lines).collect::<Vec<_>>())
            })?;
            Ok(lines
                .into_iter()
                .chain(iter::once(line))
                .chain(inner)
                .collect())
        })
}

fn check_line(line: &Line, end: usize) {
    assert!(
        line.start <= line.end && line.end <= end,
        "the line {}..{} lies outside the text",
        line.start,
        line.end
    );
    line.items.iter().for_each(|item| check_span(&item.span()));
}

/// The tokens of an item in the order of the text, with the parentheses of a parenthesized
/// group, which the item keeps only as its span.  A nested group's tokens belong to its lines.
fn item_tokens(item: &Item) -> Vec<Token> {
    match item {
        Item::Token(token) => vec![token.clone()],
        Item::Parenthesized { items, span } => {
            let parenthesis = |kind: TokenKind, start: usize| Token {
                kind,
                text: "(".into(),
                span: Span::new(span.source().clone(), start, start + 1),
            };
            iter::once(parenthesis(TokenKind::OpenParenthesis, span.start()))
                .chain(items.iter().flat_map(item_tokens))
                .chain(iter::once(parenthesis(
                    TokenKind::CloseParenthesis,
                    span.end().saturating_sub(1),
                )))
                .collect()
        }
        Item::Bracketed {
            open, items, close, ..
        } => iter::once(open.clone())
            .chain(items.iter().flat_map(item_tokens))
            .chain(iter::once(close.clone()))
            .collect(),
        Item::Nested(_) => Vec::new(),
    }
}

/// Checks that the tokens and comments of a text, with only whitespace between them, give the
/// text back, and that each token's text is what its span holds, or the main spelling of an
/// alias that its span holds.
fn check_lossless(
    text: &str,
    rules: &TokenRules,
    tokens: &[Token],
    comments: &[meta_lisp_reader::Comment],
) {
    tokens.iter().for_each(|token| {
        check_span(&token.span);
        let written = token.span.text();
        let aliased = matches!(token.kind, TokenKind::Name | TokenKind::Delimiter)
            && rules
                .aliases
                .get(written)
                .is_some_and(|target| *target == token.text);
        assert!(
            *token.text == *written || aliased,
            "the token `{}` was read from `{written}`",
            token.text
        );
    });
    let mut pieces = tokens
        .iter()
        .map(|token| (token.span.start(), token.span.end()))
        .chain(comments.iter().map(|comment| (comment.start, comment.end)))
        .collect::<Vec<_>>();
    pieces.sort_unstable();
    let rebuilt = pieces.iter().fold(0, |position, &(start, end)| {
        assert!(
            position <= start && start <= end && end <= text.len(),
            "the piece {start}..{end} overlaps the one before it, which ends at {position}"
        );
        let gap = &text[position..start];
        assert!(
            gap.chars()
                .all(|character| matches!(character, ' ' | '\t' | '\n' | '\r')),
            "the text {gap:?} at {position} is neither a token, a comment nor whitespace"
        );
        end
    });
    let rest = &text[rebuilt..];
    assert!(
        rest.chars()
            .all(|character| matches!(character, ' ' | '\t' | '\n' | '\r')),
        "the text {rest:?} at the end is neither a token, a comment nor whitespace"
    );
}

/// Expands a module of the standard surface and checks every span its kernel terms and
/// diagnostics carry.
pub fn check_parsing(text: &str) {
    on_compiler_stack(|| {
        let expanded = expand_in(&STANDARD, text);
        check_outcome(&expanded);
        if let Ok(module) = expanded {
            check_module(&module);
        }
    });
}

fn check_module(module: &ExpandedModule) {
    expression_spans(&module.body).iter().for_each(check_span);
    module.macro_calls.iter().for_each(check_span);
    module.warnings.iter().for_each(check_diagnostic);
    let _ = kernel_terms(module);
}

/// Formats a module in each surface, and checks that formatting the result changes nothing.
/// A module that does not read, or that the formatter refuses because the result would expand
/// differently, is left alone, as `mlisp format` leaves it.
pub fn check_formatting(text: &str) {
    on_compiler_stack(|| {
        [&*STANDARD, &*LISP].into_iter().for_each(|session| {
            let formatted = format_in(session, text);
            check_outcome(&formatted);
            if let Ok(once) = formatted {
                match format_in(session, &once) {
                    Ok(twice) => assert_eq!(once, twice, "formatting again changes the text"),
                    Err(diagnostic) => panic!(
                        "the formatted text cannot be formatted again: {}",
                        diagnostic.render()
                    ),
                }
            }
        });
    });
}

fn identifier_span(identifier: &Identifier) -> Vec<Span> {
    identifier.span.iter().cloned().collect()
}

fn expression_spans(expression: &Expression) -> Vec<Span> {
    let inner = match expression {
        Expression::Name(_)
        | Expression::Literal(..)
        | Expression::Import { .. }
        | Expression::Constructor(..) => Vec::new(),
        Expression::Apply {
            function,
            arguments,
            ..
        } => iter::once(&**function)
            .chain(arguments.iter())
            .flat_map(expression_spans)
            .collect(),
        Expression::Lambda { clauses, .. } => clauses.iter().flat_map(clause_spans).collect(),
        Expression::Let {
            fragments, body, ..
        } => fragments
            .iter()
            .flat_map(fragment_spans)
            .chain(expression_spans(body))
            .collect(),
        Expression::Record { fields, .. } => field_spans(fields),
        Expression::Field { record, label, .. } => expression_spans(record)
            .into_iter()
            .chain(identifier_span(label))
            .collect(),
        Expression::Update { record, fields, .. } => expression_spans(record)
            .into_iter()
            .chain(field_spans(fields))
            .collect(),
        Expression::Annotate {
            expression,
            annotation,
            ..
        } => expression_spans(expression)
            .into_iter()
            .chain(type_spans(annotation))
            .collect(),
        Expression::Quote {
            template, splices, ..
        } => syntax_spans(template)
            .into_iter()
            .chain(splices.iter().flat_map(expression_spans))
            .collect(),
    };
    expression
        .span()
        .cloned()
        .into_iter()
        .chain(inner)
        .collect()
}

fn field_spans(fields: &[(Identifier, Expression)]) -> Vec<Span> {
    fields
        .iter()
        .flat_map(|(label, value)| {
            identifier_span(label)
                .into_iter()
                .chain(expression_spans(value))
        })
        .collect()
}

fn clause_spans(clause: &Clause) -> Vec<Span> {
    let guard = clause.guard.iter().flat_map(|guard| {
        expression_spans(&guard.expression)
            .into_iter()
            .chain(pattern_spans(&guard.pattern))
    });
    clause
        .span
        .iter()
        .cloned()
        .chain(clause.patterns.iter().flat_map(pattern_spans))
        .chain(guard)
        .chain(expression_spans(&clause.body))
        .collect()
}

fn pattern_spans(pattern: &Pattern) -> Vec<Span> {
    let inner = match pattern {
        Pattern::Name(_) | Pattern::Wildcard(_) | Pattern::Literal(..) => Vec::new(),
        Pattern::Group(patterns, _)
        | Pattern::Or(patterns, _)
        | Pattern::Constructor(_, patterns, _) => patterns.iter().flat_map(pattern_spans).collect(),
        Pattern::As(_, inner) => pattern_spans(inner),
        Pattern::Annotated(inner, annotation) => pattern_spans(inner)
            .into_iter()
            .chain(type_spans(annotation))
            .collect(),
    };
    pattern.span().cloned().into_iter().chain(inner).collect()
}

fn type_spans(annotation: &TypeSyntax) -> Vec<Span> {
    let inner = match annotation {
        TypeSyntax::Name(_) => Vec::new(),
        TypeSyntax::Apply(function, arguments, _) => iter::once(&**function)
            .chain(arguments.iter())
            .flat_map(type_spans)
            .collect(),
        TypeSyntax::Record { fields, rest, .. } => fields
            .iter()
            .flat_map(|(label, field)| identifier_span(label).into_iter().chain(type_spans(field)))
            .chain(rest.iter().flat_map(identifier_span))
            .collect(),
    };
    annotation
        .span()
        .cloned()
        .into_iter()
        .chain(inner)
        .collect()
}

fn fragment_spans(fragment: &Fragment) -> Vec<Span> {
    let inner = match fragment {
        Fragment::Define { name, value, .. } => identifier_span(name)
            .into_iter()
            .chain(expression_spans(value))
            .collect(),
        Fragment::Signature {
            name, annotation, ..
        } => identifier_span(name)
            .into_iter()
            .chain(type_spans(annotation))
            .collect(),
        Fragment::Data(data) => identifier_span(&data.name)
            .into_iter()
            .chain(data.parameters.iter().flat_map(identifier_span))
            .chain(data.constructors.iter().flat_map(|constructor| {
                identifier_span(&constructor.name)
                    .into_iter()
                    .chain(constructor.fields.iter().flat_map(type_spans))
            }))
            .collect(),
        Fragment::Step { syntax, .. } => syntax_spans(syntax),
        Fragment::Module { name, .. } => identifier_span(name),
    };
    fragment.span().cloned().into_iter().chain(inner).collect()
}

fn syntax_spans(syntax: &Syntax) -> Vec<Span> {
    let inner = match &syntax.kind {
        SyntaxKind::Group(items) => items.iter().flat_map(syntax_spans).collect(),
        SyntaxKind::Block(block) => {
            assert!(
                block.start <= block.end && block.end <= block.source.text().len(),
                "the block {}..{} lies outside its file",
                block.start,
                block.end
            );
            Vec::new()
        }
        _ => Vec::new(),
    };
    syntax.span.iter().cloned().chain(inner).collect()
}
