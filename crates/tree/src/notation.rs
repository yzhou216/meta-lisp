// SPDX-FileCopyrightText: 2026 Yiyu Zhou <yiyu@yiyuzhou.io>
//
// SPDX-License-Identifier: GPL-3.0-or-later

//! Notation tables: token rules, fixity declarations and `syntax` rules.  A table is a
//! persistent value, so each binding line makes a new table cheaply and the old one stays valid
//! for the text before the line.

use std::sync::Arc;

use imbl::{HashMap, Vector};
use meta_lisp_diagnostics::{SourceFile, Span};
use serde::{Deserialize, Serialize};

use crate::{Scope, ScopeSet, Symbol, Syntax};

/// One token rule, as `%token` declares it.  `%token delimiter "," "."` declares two.
#[derive(Clone, Debug, PartialEq, Eq, Hash, Serialize, Deserialize)]
pub enum TokenRule {
    Comment(Symbol),
    BlockComment(Symbol, Symbol),
    Delimiter(Symbol),
    Bracket(Symbol, Symbol),
    Alias(Symbol, Symbol),
}

/// The token rules in scope.
#[derive(Clone, Debug, Default, PartialEq, Eq, Serialize, Deserialize)]
pub struct TokenRules {
    pub line_comments: Vector<Symbol>,
    pub block_comments: Vector<(Symbol, Symbol)>,
    pub delimiters: Vector<Symbol>,
    pub brackets: Vector<(Symbol, Symbol)>,
    #[serde(with = "crate::serialization::sorted_map")]
    pub aliases: HashMap<Symbol, Symbol>,
}

impl TokenRules {
    pub fn with(&self, rule: &TokenRule) -> Self {
        let added = self.without(rule);
        match rule {
            TokenRule::Comment(marker) => Self {
                line_comments: added.line_comments.clone() + Vector::unit(marker.clone()),
                ..added
            },
            TokenRule::BlockComment(open, close) => Self {
                block_comments: added.block_comments.clone()
                    + Vector::unit((open.clone(), close.clone())),
                ..added
            },
            TokenRule::Delimiter(spelling) => Self {
                delimiters: added.delimiters.clone() + Vector::unit(spelling.clone()),
                ..added
            },
            TokenRule::Bracket(open, close) => Self {
                brackets: added.brackets.clone() + Vector::unit((open.clone(), close.clone())),
                ..added
            },
            TokenRule::Alias(from, to) => Self {
                aliases: added.aliases.update(from.clone(), to.clone()),
                ..added
            },
        }
    }

    pub fn without(&self, rule: &TokenRule) -> Self {
        match rule {
            TokenRule::Comment(marker) => Self {
                line_comments: self
                    .line_comments
                    .iter()
                    .filter(|existing| *existing != marker)
                    .cloned()
                    .collect(),
                ..self.clone()
            },
            TokenRule::BlockComment(open, close) => Self {
                block_comments: self
                    .block_comments
                    .iter()
                    .filter(|existing| **existing != (open.clone(), close.clone()))
                    .cloned()
                    .collect(),
                ..self.clone()
            },
            TokenRule::Delimiter(spelling) => Self {
                delimiters: self
                    .delimiters
                    .iter()
                    .filter(|existing| *existing != spelling)
                    .cloned()
                    .collect(),
                ..self.clone()
            },
            TokenRule::Bracket(open, close) => Self {
                brackets: self
                    .brackets
                    .iter()
                    .filter(|existing| **existing != (open.clone(), close.clone()))
                    .cloned()
                    .collect(),
                ..self.clone()
            },
            TokenRule::Alias(from, _) => Self {
                aliases: self.aliases.without(from),
                ..self.clone()
            },
        }
    }

    pub fn closing_bracket(&self, open: &str) -> Option<&Symbol> {
        self.brackets
            .iter()
            .find(|(candidate, _)| &**candidate == open)
            .map(|(_, close)| close)
    }

    pub fn is_closing_bracket(&self, spelling: &str) -> bool {
        self.brackets.iter().any(|(_, close)| &**close == spelling)
    }
}

#[derive(Clone, Copy, Debug, PartialEq, Eq, Hash, Serialize, Deserialize)]
pub enum Associativity {
    Left,
    Right,
    None,
    Prefix,
    Postfix,
}

/// One element of a mixfix name: a hole written `_`, or a part between holes.
#[derive(Clone, Debug, PartialEq, Eq, Hash, Serialize, Deserialize)]
pub enum MixfixElement {
    Hole,
    Part(Symbol),
}

/// The elements of a mixfix name, or `None` for a name without both a hole and a part, with
/// two adjacent holes, or with an empty part.
pub fn mixfix_elements(spelling: &str) -> Option<Arc<[MixfixElement]>> {
    let pieces: Vec<&str> = spelling.split('_').collect();
    let has_hole = pieces.len() > 1;
    // Pieces between underscores; an empty piece in the middle means two adjacent holes
    let inner_empty = pieces.len() > 2 && pieces[1..pieces.len() - 1].iter().any(|p| p.is_empty());
    let elements: Vec<MixfixElement> = pieces
        .iter()
        .enumerate()
        .flat_map(|(index, piece)| {
            let hole = (index > 0).then_some(MixfixElement::Hole);
            let part = (!piece.is_empty()).then(|| MixfixElement::Part(Symbol::from(*piece)));
            hole.into_iter().chain(part)
        })
        .collect();
    let has_part = elements
        .iter()
        .any(|element| matches!(element, MixfixElement::Part(_)));
    (has_hole && has_part && !inner_empty).then(|| elements.into())
}

/// A fixity declaration for one mixfix spelling.
#[derive(Clone, Debug, PartialEq, Serialize, Deserialize)]
pub struct Fixity {
    pub spelling: Symbol,
    pub associativity: Associativity,
    pub level: u32,
    pub elements: Arc<[MixfixElement]>,
    pub origin: Option<Span>,
}

impl Fixity {
    /// The part that indexes the operator: the first part of a prefix operator, and the part
    /// after the first hole of an infix or postfix one.
    pub fn index(&self) -> &Symbol {
        self.parts()
            .next()
            .expect("a fixity always has at least one part")
    }

    pub fn parts(&self) -> impl Iterator<Item = &Symbol> {
        self.elements.iter().filter_map(|element| match element {
            MixfixElement::Part(part) => Some(part),
            MixfixElement::Hole => None,
        })
    }

    pub fn starts_with_hole(&self) -> bool {
        matches!(self.elements.first(), Some(MixfixElement::Hole))
    }
}

/// Precedence of a syntax rule.
#[derive(Clone, Copy, Debug, PartialEq, Eq, Hash, Serialize, Deserialize)]
pub enum Level {
    Number(u32),
    /// Above application, for postfix rules such as projection
    Application,
}

/// How often a piece may match.
#[derive(Clone, Copy, Debug, PartialEq, Eq, Hash, Serialize, Deserialize)]
pub enum Repeat {
    One,
    Optional,
    ZeroOrMore,
    OneOrMore,
}

/// One piece of a syntax rule.
#[derive(Clone, Debug, PartialEq, Eq, Hash, Serialize, Deserialize)]
pub enum Piece {
    Literal(Symbol),
    Hole {
        name: Symbol,
        category: Symbol,
        repeat: Repeat,
    },
    Separated {
        name: Symbol,
        category: Symbol,
        separator: Symbol,
    },
    Group {
        name: Option<Symbol>,
        alternatives: Arc<[Arc<[Piece]>]>,
        repeat: Repeat,
    },
}

/// A `syntax` rule.  Its template was parsed where the rule was declared, and names in it that
/// carry exactly `definition_scopes` and spell a hole name stand for what the hole matched.
#[derive(Clone, Debug, Serialize, Deserialize)]
pub struct SyntaxRule {
    pub category: Symbol,
    pub level: Level,
    pub pieces: Arc<[Piece]>,
    pub template: Syntax,
    pub definition_scopes: ScopeSet,
    pub origin: Option<Span>,
}

impl SyntaxRule {
    /// The scope that names this rule's expansion at `use_span`, which every name its
    /// template introduces there carries.  Introduced names are placed at the use, so a
    /// printer can tell from a name's scopes and span whether this rule introduced it.
    ///
    /// The scope is named by what the rule is, never by where its text lies, and by the
    /// use's place within its line, with the line named by its text.  An edit to other lines,
    /// such as a comment, a blank line or a changed function body, therefore leaves the scopes
    /// of an expansion alone, so the interface of a module whose templates or definitions hold
    /// them stays the same.
    pub fn introduction(&self, use_span: &Span) -> Scope {
        let (line, column) = use_span.source().anchor(use_span.start());
        Scope::named((
            "introduction",
            self.origin
                .as_ref()
                .map(|origin| origin.source().path().to_owned()),
            &self.category,
            self.literals(),
            &self.definition_scopes,
            use_span.source().path().to_owned(),
            line,
            column,
            use_span.end() - use_span.start(),
        ))
    }

    /// Whether the rule comes from the library that ships with the compiler.
    pub fn is_bundled(&self) -> bool {
        self.origin
            .as_ref()
            .is_none_or(|origin| origin.source().path().starts_with("<library>/"))
    }

    /// The literal tokens of the rule in order, which name it for `hide`.
    pub fn literals(&self) -> Vec<Symbol> {
        fn collect(pieces: &[Piece]) -> Vec<Symbol> {
            pieces
                .iter()
                .flat_map(|piece| match piece {
                    Piece::Literal(text) => vec![text.clone()],
                    Piece::Separated { separator, .. } => vec![separator.clone()],
                    Piece::Group { alternatives, .. } => alternatives
                        .first()
                        .map(|first| collect(first))
                        .unwrap_or_default(),
                    Piece::Hole { .. } => Vec::new(),
                })
                .collect()
        }
        collect(&self.pieces)
    }
}

/// A piece of notation that a module exports and `open` brings into a scope.
#[derive(Clone, Debug, Serialize, Deserialize)]
pub enum NotationBinding {
    Token(TokenRule),
    HideToken(TokenRule),
    Fixity(Fixity),
    HideFixity(Symbol),
    Rule(Arc<SyntaxRule>),
    HideRules {
        category: Symbol,
        literals: Vec<Symbol>,
    },
    Mixfix(bool),
    /// Removes every syntax rule, as opening another surface's notation does
    HideAllRules,
    /// Removes every token rule
    HideAllTokens,
}

/// Everything that decides how text is read at one point of a program.
#[derive(Clone, Debug, Serialize, Deserialize)]
pub struct NotationScope {
    pub tokens: TokenRules,
    #[serde(with = "crate::serialization::sorted_map")]
    pub fixities: HashMap<Symbol, Fixity>,
    pub rules: Vector<Arc<SyntaxRule>>,
    pub mixfix: bool,
}

impl Default for NotationScope {
    fn default() -> Self {
        Self::starting()
    }
}

impl NotationScope {
    /// The prelude's starting scope: no token rules, no fixity, no syntax rules, mixfix on.
    pub fn starting() -> Self {
        Self {
            tokens: TokenRules::default(),
            fixities: HashMap::new(),
            rules: Vector::new(),
            mixfix: true,
        }
    }

    pub fn apply(&self, binding: &NotationBinding) -> Self {
        match binding {
            NotationBinding::Token(rule) => Self {
                tokens: self.tokens.with(rule),
                ..self.clone()
            },
            NotationBinding::HideToken(rule) => Self {
                tokens: self.tokens.without(rule),
                ..self.clone()
            },
            NotationBinding::Fixity(fixity) => Self {
                fixities: self
                    .fixities
                    .update(fixity.spelling.clone(), fixity.clone()),
                ..self.clone()
            },
            NotationBinding::HideFixity(spelling) => Self {
                fixities: self.fixities.without(spelling),
                ..self.clone()
            },
            NotationBinding::Rule(rule) => Self {
                rules: self.rules.clone() + Vector::unit(rule.clone()),
                ..self.clone()
            },
            NotationBinding::HideRules { category, literals } => Self {
                rules: self
                    .rules
                    .iter()
                    .filter(|rule| !(&rule.category == category && &rule.literals() == literals))
                    .cloned()
                    .collect(),
                ..self.clone()
            },
            NotationBinding::Mixfix(on) => Self {
                mixfix: *on,
                ..self.clone()
            },
            NotationBinding::HideAllRules => Self {
                rules: Vector::new(),
                ..self.clone()
            },
            NotationBinding::HideAllTokens => Self {
                tokens: TokenRules::default(),
                ..self.clone()
            },
        }
    }

    pub fn apply_all<'binding>(
        &self,
        bindings: impl IntoIterator<Item = &'binding NotationBinding>,
    ) -> Self {
        bindings
            .into_iter()
            .fold(self.clone(), |scope, binding| scope.apply(binding))
    }

    /// Fixity declarations whose operator form is indexed by a spelling.
    pub fn fixities_indexed_by<'scope>(
        &'scope self,
        spelling: &'scope str,
    ) -> impl Iterator<Item = &'scope Fixity> {
        self.fixities
            .values()
            .filter(move |fixity| &**fixity.index() == spelling)
    }

    /// Whether a spelling is any part of a mixfix operator in scope.
    pub fn is_operator_part(&self, spelling: &str) -> bool {
        self.mixfix
            && self
                .fixities
                .values()
                .any(|fixity| fixity.parts().any(|part| &**part == spelling))
    }

    /// Whether a line that starts with this spelling continues the line before it: the
    /// spelling is a literal that some rule or operator expects after something it has already
    /// read, such as `else`, a repeated `|`, or an infix operator.
    pub fn continues_line(&self, spelling: &str) -> bool {
        let in_rules = self
            .rules
            .iter()
            .any(|rule| literal_after_start(&rule.pieces, spelling, true));
        let in_operators = self.mixfix
            && self.fixities.values().any(|fixity| {
                fixity.elements.iter().skip(1).any(
                    |element| matches!(element, MixfixElement::Part(part) if &**part == spelling),
                )
            });
        in_rules || in_operators
    }

    /// Whether a spelling indexes an operator or a rule that continues an expression already
    /// read, so that it cannot start an argument.
    pub fn indexes_continuation(&self, spelling: &str) -> bool {
        (self.mixfix
            && self
                .fixities_indexed_by(spelling)
                .any(Fixity::starts_with_hole))
            || self
                .rules
                .iter()
                .any(|rule| rule_continuation_index(rule) == Some(spelling))
    }
}

/// Whether a literal appears in pieces anywhere except as the very first piece of a rule.  A
/// repeated group's own first literal counts, since it follows the group's previous match.
fn literal_after_start(pieces: &[Piece], spelling: &str, at_start: bool) -> bool {
    pieces.iter().enumerate().any(|(index, piece)| {
        let first = at_start && index == 0;
        match piece {
            Piece::Literal(literal) => !first && &**literal == spelling,
            Piece::Separated { separator, .. } => &**separator == spelling,
            Piece::Group {
                alternatives,
                repeat,
                ..
            } => {
                let repeats = matches!(repeat, Repeat::OneOrMore | Repeat::ZeroOrMore);
                alternatives.iter().any(|alternative| {
                    literal_after_start(alternative, spelling, first && !repeats)
                })
            }
            Piece::Hole { .. } => false,
        }
    })
}

/// The literal that follows the leading holes of a rule that starts with a hole.
pub fn rule_continuation_index(rule: &SyntaxRule) -> Option<&str> {
    match rule.pieces.first() {
        Some(Piece::Hole { .. }) => rule.pieces.iter().find_map(|piece| match piece {
            Piece::Literal(text) => Some(&**text),
            _ => None,
        }),
        _ => None,
    }
}

/// An indented block that has not been read yet.  The expander reads it with the notation
/// that was in scope where the block starts, which is where its owner line starts.
#[derive(Debug, Deserialize)]
pub struct BlockReference {
    #[serde(with = "meta_lisp_diagnostics::source_reference")]
    pub source: Arc<SourceFile>,
    pub start: usize,
    pub end: usize,
    pub column: usize,
    pub notation: Arc<NotationScope>,
    /// A block of bindings with no final expression, as a `bindings` hole reads it
    pub bindings_only: bool,
    /// A parenthesized group from `start` to `end` rather than indented lines, as a `deferred`
    /// hole reads the body of a local open.  The expander reads it as one expression, with
    /// the notation in scope where it reaches the group rather than where the group starts,
    /// so that the module a local open opens can change how its group reads.
    pub group: bool,
}

/// A block as it is encoded, in the same layout that `BlockReference` decodes from.
#[derive(Serialize)]
struct EncodedBlock<'block> {
    #[serde(with = "meta_lisp_diagnostics::source_reference")]
    source: Arc<SourceFile>,
    start: usize,
    end: usize,
    column: usize,
    notation: &'block Arc<NotationScope>,
    bindings_only: bool,
    group: bool,
}

/// A block is encoded by its place in its file, or by its text when positions are left out, so
/// that a block that only moved encodes the same.
impl Serialize for BlockReference {
    fn serialize<S: serde::Serializer>(&self, serializer: S) -> Result<S::Ok, S::Error> {
        if meta_lisp_diagnostics::positions_omitted() {
            (
                self.source.text().get(self.start..self.end),
                self.column,
                &self.notation,
                self.bindings_only,
                self.group,
            )
                .serialize(serializer)
        } else {
            EncodedBlock {
                source: self.source.clone(),
                start: self.start,
                end: self.end,
                column: self.column,
                notation: &self.notation,
                bindings_only: self.bindings_only,
                group: self.group,
            }
            .serialize(serializer)
        }
    }
}

#[cfg(test)]
mod tests {
    use super::*;

    fn parts(spelling: &str) -> Option<Vec<String>> {
        mixfix_elements(spelling).map(|elements| {
            elements
                .iter()
                .map(|element| match element {
                    MixfixElement::Hole => "_".to_owned(),
                    MixfixElement::Part(part) => part.to_string(),
                })
                .collect()
        })
    }

    #[test]
    fn mixfix_names_split_at_holes() {
        assert_eq!(parts("_+_").unwrap(), ["_", "+", "_"]);
        assert_eq!(
            parts("if_then_else_").unwrap(),
            ["if", "_", "then", "_", "else", "_"]
        );
        assert_eq!(parts("-_").unwrap(), ["-", "_"]);
        assert_eq!(parts("_!").unwrap(), ["_", "!"]);
        assert_eq!(parts("_?_:_").unwrap(), ["_", "?", "_", ":", "_"]);
        assert_eq!(parts("max_value").unwrap(), ["max", "_", "value"]);
        assert_eq!(parts("plain"), None);
        assert_eq!(parts("_"), None);
        assert_eq!(parts("a__b"), None);
    }
}
