// SPDX-FileCopyrightText: 2026 Yiyu Zhou <yiyu@yiyuzhou.io>
//
// SPDX-License-Identifier: GPL-3.0-or-later

//! Semantic tokens: what each token of a document is.  Notation comes from libraries and a
//! program can change it from one line to the next, so the server reads the document again
//! with the token rules that the expander read each stretch with, and classifies each token by
//! what the reader and the checker made of it: comments, strings and numbers by how they read,
//! names by the binding they refer to, and the literals of syntax rules and the parts of mixfix
//! operators by the notation in scope.

use std::{
    collections::{BTreeSet, HashMap, HashSet},
    sync::Arc,
};

use lsp_types::{
    Position, Range, SemanticToken, SemanticTokenModifier, SemanticTokenType, SemanticTokensLegend,
};
use meta_lisp_diagnostics::{SourceFile, Span};
use meta_lisp_reader::{Comment, Token, TokenKind, comments, tokens};
use meta_lisp_tree::{MixfixElement, NotationScope, Piece, Symbol, TokenRules, mixfix_elements};

use crate::{changes::Change, positions::Lines};

/// What a token is, in the order of the legend that the server announces.
#[derive(Clone, Copy, Debug, PartialEq, Eq, Hash)]
pub(crate) enum Kind {
    Namespace,
    Type,
    TypeParameter,
    Parameter,
    Variable,
    Property,
    EnumMember,
    Function,
    Macro,
    Keyword,
    Comment,
    String,
    Number,
    Operator,
}

impl Kind {
    const ALL: [Kind; 14] = [
        Kind::Namespace,
        Kind::Type,
        Kind::TypeParameter,
        Kind::Parameter,
        Kind::Variable,
        Kind::Property,
        Kind::EnumMember,
        Kind::Function,
        Kind::Macro,
        Kind::Keyword,
        Kind::Comment,
        Kind::String,
        Kind::Number,
        Kind::Operator,
    ];

    fn token_type(self) -> SemanticTokenType {
        match self {
            Kind::Namespace => SemanticTokenType::NAMESPACE,
            Kind::Type => SemanticTokenType::TYPE,
            Kind::TypeParameter => SemanticTokenType::TYPE_PARAMETER,
            Kind::Parameter => SemanticTokenType::PARAMETER,
            Kind::Variable => SemanticTokenType::VARIABLE,
            Kind::Property => SemanticTokenType::PROPERTY,
            Kind::EnumMember => SemanticTokenType::ENUM_MEMBER,
            Kind::Function => SemanticTokenType::FUNCTION,
            Kind::Macro => SemanticTokenType::MACRO,
            Kind::Keyword => SemanticTokenType::KEYWORD,
            Kind::Comment => SemanticTokenType::COMMENT,
            Kind::String => SemanticTokenType::STRING,
            Kind::Number => SemanticTokenType::NUMBER,
            Kind::Operator => SemanticTokenType::OPERATOR,
        }
    }

    fn index(self) -> u32 {
        Kind::ALL
            .iter()
            .position(|kind| *kind == self)
            .and_then(|index| index.try_into().ok())
            .unwrap_or(0)
    }

    /// Whether the reader alone tells that a token is of this kind.
    fn is_lexical(self) -> bool {
        matches!(self, Kind::Comment | Kind::String | Kind::Number)
    }
}

/// The modifiers of a token, which the legend lists in the order of the fields.
#[derive(Clone, Copy, Debug, Default, PartialEq, Eq, Hash)]
pub(crate) struct Modifiers {
    /// The token is the name that a binding introduces
    declaration: bool,
    /// The token refers to something of the library that ships with the compiler
    default_library: bool,
}

impl Modifiers {
    pub(crate) const NONE: Self = Self {
        declaration: false,
        default_library: false,
    };

    pub(crate) fn declared(self) -> Self {
        Self {
            declaration: true,
            ..self
        }
    }

    pub(crate) fn in_library(self, in_library: bool) -> Self {
        Self {
            default_library: self.default_library || in_library,
            ..self
        }
    }

    fn bits(self) -> u32 {
        u32::from(self.declaration) | (u32::from(self.default_library) << 1)
    }
}

/// The token types and modifiers, which every semantic token refers to by index.
pub(crate) fn legend() -> SemanticTokensLegend {
    SemanticTokensLegend {
        token_types: Kind::ALL.iter().map(|kind| kind.token_type()).collect(),
        token_modifiers: vec![
            SemanticTokenModifier::DECLARATION,
            SemanticTokenModifier::DEFAULT_LIBRARY,
        ],
    }
}

/// A classified token, by the byte offsets of the text that was analysed.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub(crate) struct Classified {
    pub(crate) start: usize,
    pub(crate) end: usize,
    pub(crate) kind: Kind,
    pub(crate) modifiers: Modifiers,
}

/// What a name in the checked module refers to, with the spelling of the name, which the token
/// at its place must have for the name to classify it.
#[derive(Clone, Debug)]
pub(crate) struct Named {
    pub(crate) spelling: Symbol,
    pub(crate) kind: Kind,
    pub(crate) modifiers: Modifiers,
}

/// The notation that the text from an offset on is read with, up to the next region.
#[derive(Clone, Debug)]
pub(crate) struct Region {
    pub(crate) start: usize,
    pub(crate) notation: Arc<NotationScope>,
}

/// The regions of a text from the stretches the expander read, each given by its offsets and
/// its notation.  Stretches nest, as a group inside its line does, and the innermost stretch
/// around an offset gives its notation.  Text that no stretch holds, such as a line of nothing
/// but a comment, is read with the notation of the next stretch, as the reader skips it while
/// it looks for the next line, and text after the last stretch with the notation of the last.
/// A text with no stretch at all is read with the notation it starts in.
pub(crate) fn regions(
    stretches: &[(usize, usize, Arc<NotationScope>)],
    length: usize,
    starting: &Arc<NotationScope>,
) -> Vec<Region> {
    let sorted = {
        let mut sorted = stretches.to_vec();
        // Of two stretches that start together, the longer holds the shorter
        sorted.sort_by_key(|(start, end, _)| (*start, std::cmp::Reverse(*end)));
        sorted
    };
    let boundaries = std::iter::once(0)
        .chain(sorted.iter().flat_map(|(start, end, _)| [*start, *end]))
        .filter(|offset| *offset < length || *offset == 0)
        .collect::<BTreeSet<_>>();
    let notation_at =
        boundaries
            .iter()
            .scan((Vec::<usize>::new(), 0_usize), |(open, next), offset| {
                let ended = |open: &mut Vec<usize>| {
                    while open.last().is_some_and(|index| sorted[*index].1 <= *offset) {
                        open.pop();
                    }
                };
                ended(open);
                while sorted
                    .get(*next)
                    .is_some_and(|(start, _, _)| start <= offset)
                {
                    open.push(*next);
                    *next += 1;
                }
                ended(open);
                let notation = open
                    .last()
                    .copied()
                    .or_else(|| (*next < sorted.len()).then_some(*next))
                    .map(|index| sorted[index].2.clone())
                    .or_else(|| sorted.last().map(|(_, _, notation)| notation.clone()))
                    .unwrap_or_else(|| starting.clone());
                Some(Region {
                    start: *offset,
                    notation,
                })
            });
    notation_at.fold(Vec::new(), |mut regions: Vec<Region>, region| {
        if regions
            .last()
            .is_none_or(|last| !Arc::ptr_eq(&last.notation, &region.notation))
        {
            regions.push(region);
        }
        regions
    })
}

/// The regions of a new version of a text from those of the old version, as far as the change
/// between them keeps them.  The changed lines are read with the notation in effect where they
/// start, and the lines after them with the notation the old version had there.
pub(crate) fn moved_regions(regions: &[Region], change: &Change) -> Vec<Region> {
    let at = |offset: usize| {
        regions
            .iter()
            .take_while(|region| region.start <= offset)
            .last()
            .map(|region| region.notation.clone())
    };
    let (old_rest, new_rest) = change.rest();
    let before = regions.iter().filter_map(|region| {
        Some(Region {
            start: change
                .line_start(region.start)
                .filter(|_| region.start < old_rest)?,
            notation: region.notation.clone(),
        })
    });
    let rest = at(old_rest).map(|notation| Region {
        start: new_rest,
        notation,
    });
    let after = regions
        .iter()
        .filter(|region| region.start > old_rest)
        .filter_map(|region| {
            Some(Region {
                start: change.line_start(region.start)?,
                notation: region.notation.clone(),
            })
        });
    before
        .chain(rest)
        .chain(after)
        .fold(Vec::new(), |mut regions: Vec<Region>, region| {
            // Of regions that now start together, the later one applies
            while regions
                .last()
                .is_some_and(|last| last.start >= region.start)
            {
                regions.pop();
            }
            regions.push(region);
            regions
        })
}

/// The spellings that a notation reads as part of a form: the literals of its syntax rules,
/// and the parts of its mixfix operators.
struct Spellings {
    literals: HashSet<Symbol>,
    operator_parts: HashSet<Symbol>,
}

impl Spellings {
    fn of(notation: &NotationScope) -> Self {
        fn literals(pieces: &[Piece]) -> Vec<Symbol> {
            pieces
                .iter()
                .flat_map(|piece| match piece {
                    Piece::Literal(text) => vec![text.clone()],
                    Piece::Separated { separator, .. } => vec![separator.clone()],
                    Piece::Group { alternatives, .. } => alternatives
                        .iter()
                        .flat_map(|alternative| literals(alternative))
                        .collect(),
                    Piece::Hole { .. } => Vec::new(),
                })
                .collect()
        }
        let operator_parts = notation
            .fixities
            .values()
            .filter(|_| notation.mixfix)
            .flat_map(|fixity| fixity.parts().cloned())
            .collect();
        Self {
            literals: notation
                .rules
                .iter()
                .flat_map(|rule| literals(&rule.pieces))
                .collect(),
            operator_parts,
        }
    }

    /// What a name token is when no binding says, from the notation alone.
    fn kind(&self, spelling: &Symbol) -> Option<Kind> {
        if self.literals.contains(spelling) {
            Some(Kind::Keyword)
        } else if self.operator_parts.contains(spelling) {
            Some(operator_part(spelling))
        } else {
            None
        }
    }
}

/// A part of a mixfix operator: a keyword when it is a word, as `then` is, and an operator
/// when it is a symbol, as `+` is.
fn operator_part(spelling: &str) -> Kind {
    if spelling.chars().next().is_some_and(char::is_alphabetic) {
        Kind::Keyword
    } else {
        Kind::Operator
    }
}

/// The first part of a mixfix operator's name, which the token that starts the operator spells.
fn first_part(name: &str) -> Option<Symbol> {
    mixfix_elements(name)?
        .iter()
        .find_map(|element| match element {
            MixfixElement::Part(part) => Some(part.clone()),
            MixfixElement::Hole => None,
        })
}

/// What a name token is: what the name at its place refers to when the token spells that name,
/// or spells the first part of the mixfix operator it names, and otherwise what the notation
/// makes of its spelling.
fn name_kind(
    token: &Token,
    named: Option<&Named>,
    spellings: &Spellings,
) -> Option<(Kind, Modifiers)> {
    let from_binding = named.and_then(|named| {
        if named.spelling == token.text {
            Some((named.kind, named.modifiers))
        } else if first_part(&named.spelling).is_some_and(|part| part == token.text) {
            let in_library = named.modifiers.default_library;
            Some((
                operator_part(&token.text),
                Modifiers::NONE.in_library(in_library),
            ))
        } else {
            None
        }
    });
    from_binding.or_else(|| {
        spellings
            .kind(&token.text)
            .map(|kind| (kind, Modifiers::NONE))
    })
}

/// The tokens and comments of a stretch of text read with fixed token rules.  A stretch that
/// does not read is read up to the problem, and again from the line after it.
fn lexed(
    source: &Arc<SourceFile>,
    start: usize,
    end: usize,
    rules: &TokenRules,
) -> (Vec<Token>, Vec<Comment>) {
    let read = |from: usize, to: usize| {
        tokens(source, from, to, rules)
            .and_then(|found| Ok((found, comments(source, from, to, rules)?)))
    };
    let mut next = Some(start);
    let pieces = std::iter::from_fn(|| {
        let from = next.filter(|from| *from < end)?;
        let (found, restart) = match read(from, end) {
            Ok(found) => (found, None),
            Err(problem) => {
                let at = problem
                    .span
                    .as_ref()
                    .map_or(end, Span::start)
                    .clamp(from, end);
                let line_after = source.text()[at..]
                    .find('\n')
                    .map(|newline| at + newline + 1);
                (read(from, at).unwrap_or_default(), line_after)
            }
        };
        next = restart;
        Some(found)
    })
    .collect::<Vec<_>>();
    let (tokens, comments): (Vec<_>, Vec<_>) = pieces.into_iter().unzip();
    (
        tokens.into_iter().flatten().collect(),
        comments.into_iter().flatten().collect(),
    )
}

/// What classifies the tokens of a text: the names that the checked module binds and refers
/// to, by the offsets of their places, and the heads of its macro calls.  A text that did not
/// check has neither, and only its comments, strings and numbers are classified.
#[derive(Default)]
pub(crate) struct Names {
    pub(crate) named: HashMap<(usize, usize), Named>,
    pub(crate) macro_heads: HashSet<(usize, usize)>,
}

/// The classified tokens of a text, read region by region, in order and without overlaps.
pub(crate) fn classified(
    source: &Arc<SourceFile>,
    regions: &[Region],
    names: &Names,
) -> Vec<Classified> {
    let length = source.text().len();
    let spellings = regions
        .iter()
        .map(|region| (Arc::as_ptr(&region.notation), &region.notation))
        .collect::<HashMap<_, _>>()
        .into_iter()
        .map(|(key, notation)| (key, Spellings::of(notation)))
        .collect::<HashMap<_, _>>();
    let found = regions.iter().enumerate().flat_map(|(index, region)| {
        let end = regions.get(index + 1).map_or(length, |next| next.start);
        let (tokens, comments) = lexed(source, region.start, end, &region.notation.tokens);
        let spellings = &spellings[&Arc::as_ptr(&region.notation)];
        let comments = comments.into_iter().map(|comment| Classified {
            start: comment.start,
            end: comment.end,
            kind: Kind::Comment,
            modifiers: Modifiers::NONE,
        });
        let tokens = tokens
            .into_iter()
            .filter_map(|token| {
                let place = (token.span.start(), token.span.end());
                let (kind, modifiers) = match &token.kind {
                    TokenKind::Text(_) => Some((Kind::String, Modifiers::NONE)),
                    TokenKind::Integer(_) | TokenKind::Float(_) => {
                        Some((Kind::Number, Modifiers::NONE))
                    }
                    TokenKind::Name if names.macro_heads.contains(&place) => {
                        Some((Kind::Macro, Modifiers::NONE))
                    }
                    TokenKind::Name => name_kind(&token, names.named.get(&place), spellings),
                    _ => None,
                }?;
                Some(Classified {
                    start: place.0,
                    end: place.1,
                    kind,
                    modifiers,
                })
            })
            .collect::<Vec<_>>();
        comments.chain(tokens).collect::<Vec<_>>()
    });
    without_overlaps(found.collect())
}

/// Tokens in order of their starts, without any token that overlaps the one before it.
fn without_overlaps(tokens: Vec<Classified>) -> Vec<Classified> {
    let sorted = {
        let mut sorted = tokens;
        sorted.sort_by_key(|token| (token.start, token.end));
        sorted
    };
    sorted.into_iter().fold(Vec::new(), |mut kept, token| {
        if kept
            .last()
            .is_none_or(|last: &Classified| last.end <= token.start)
        {
            kept.push(token);
        }
        kept
    })
}

/// The tokens of a version that did not check: comments, strings and numbers read afresh with
/// the regions given, and the other tokens of the analysis before, where the change keeps them
/// and nothing read afresh covers them.
pub(crate) fn unchecked(
    source: &Arc<SourceFile>,
    regions: &[Region],
    before: Option<(&[Classified], &Change)>,
) -> Vec<Classified> {
    let fresh = classified(source, regions, &Names::default())
        .into_iter()
        .filter(|token| token.kind.is_lexical())
        .collect::<Vec<_>>();
    let kept = before
        .into_iter()
        .flat_map(|(tokens, change)| {
            tokens.iter().filter_map(|token| {
                let (start, end) = change.kept(token.start, token.end)?;
                (!token.kind.is_lexical()).then_some(Classified {
                    start,
                    end,
                    ..*token
                })
            })
        })
        .filter(|token| {
            // The fresh tokens are in order and do not overlap, so only the last one that
            // starts before this token ends can overlap it
            let before_end = fresh.partition_point(|other| other.start < token.end);
            !before_end
                .checked_sub(1)
                .is_some_and(|index| fresh[index].end > token.start)
        })
        .collect::<Vec<_>>();
    without_overlaps(fresh.into_iter().chain(kept).collect())
}

/// The tokens as the protocol encodes them, each relative to the one before, with a token
/// that spans lines, as a block comment can, split into one token for each line.  With a
/// range, only the tokens that overlap it are encoded.
pub(crate) fn encoded(
    text: &str,
    tokens: &[Classified],
    within: Option<Range>,
) -> Vec<SemanticToken> {
    let lines = Lines::new(text);
    let pieces = tokens.iter().flat_map(|token| {
        let covered = &text[token.start..token.end];
        covered
            .split('\n')
            .scan(token.start, |offset, piece| {
                let start = *offset;
                *offset += piece.len() + 1;
                Some((start, start + piece.trim_end_matches('\r').len()))
            })
            .filter(|(start, end)| start < end)
            .map(|(start, end)| (lines.range(start, end), *token))
            .collect::<Vec<_>>()
    });
    let wanted = pieces
        .filter(|(range, _)| {
            within.is_none_or(|within| range.start < within.end && within.start < range.end)
        })
        .collect::<Vec<_>>();
    wanted
        .iter()
        .scan(Position::new(0, 0), |previous, (range, token)| {
            let delta_line = range.start.line - previous.line;
            let delta_start = if delta_line == 0 {
                range.start.character - previous.character
            } else {
                range.start.character
            };
            *previous = range.start;
            Some(SemanticToken {
                delta_line,
                delta_start,
                length: range.end.character - range.start.character,
                token_type: token.kind.index(),
                token_modifiers_bitset: token.modifiers.bits(),
            })
        })
        .collect()
}

#[cfg(test)]
mod tests {
    use super::*;

    fn notation(comment: &str) -> Arc<NotationScope> {
        Arc::new(
            NotationScope::starting().apply(&meta_lisp_tree::NotationBinding::Token(
                meta_lisp_tree::TokenRule::Comment(comment.into()),
            )),
        )
    }

    fn comments_of(region: &Region) -> &str {
        &region.notation.tokens.line_comments[0]
    }

    #[test]
    fn the_innermost_stretch_gives_the_notation() {
        let (dashes, semicolon) = (notation("--"), notation(";"));
        // A line from 10 to 40 holds a group from 20 to 30, and the line after it starts at 50
        let stretches = [
            (10, 40, dashes.clone()),
            (20, 30, semicolon.clone()),
            (50, 60, semicolon.clone()),
        ];
        let regions = regions(&stretches, 70, &dashes);
        let summary = regions
            .iter()
            .map(|region| (region.start, comments_of(region)))
            .collect::<Vec<_>>();
        assert_eq!(
            summary,
            [(0, "--"), (20, ";"), (30, "--"), (40, ";")],
            "the text before a stretch and between stretches takes the next one's notation"
        );
    }

    #[test]
    fn a_text_without_stretches_reads_with_its_starting_notation() {
        let dashes = notation("--");
        let regions = regions(&[], 10, &dashes);
        assert_eq!(regions.len(), 1);
        assert!(Arc::ptr_eq(&regions[0].notation, &dashes));
    }

    #[test]
    fn tokens_that_span_lines_are_split() {
        let text = "a {- one\ntwo -} b";
        let tokens = [Classified {
            start: 2,
            end: 15,
            kind: Kind::Comment,
            modifiers: Modifiers::NONE,
        }];
        let encoded = encoded(text, &tokens, None);
        let summary = encoded
            .iter()
            .map(|token| (token.delta_line, token.delta_start, token.length))
            .collect::<Vec<_>>();
        assert_eq!(summary, [(0, 2, 6), (1, 0, 6)]);
    }
}
