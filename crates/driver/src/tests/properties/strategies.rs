// SPDX-FileCopyrightText: 2026 Yiyu Zhou <yiyu@yiyuzhou.io>
//
// SPDX-License-Identifier: GPL-3.0-or-later

//! The strategies that generate programs, each well typed and with no clause that the clauses
//! before it make unreachable.

use proptest::{prelude::*, sample::select};

use super::programs::*;

/// Literals and variables, which every expression is built from.
pub(super) fn leaf() -> BoxedStrategy<Number> {
    prop_oneof![
        (0u8..20).prop_map(Number::Literal),
        select(VARIABLES).prop_map(Number::Variable),
    ]
    .boxed()
}

/// Expressions of type `Boolean` whose comparisons compare the given expressions.
pub(super) fn truth(number: BoxedStrategy<Number>) -> BoxedStrategy<Truth> {
    let pair = || (number.clone(), number.clone());
    let compared = |make: fn(Box<Number>, Box<Number>) -> Truth| {
        pair().prop_map(move |(x, y)| make(Box::new(x), Box::new(y)))
    };
    let leaf = prop_oneof![
        any::<bool>().prop_map(Truth::Constant),
        compared(Truth::Less),
        compared(Truth::Equal),
        compared(Truth::NotEqual),
        compared(Truth::LessOrEqual),
        compared(Truth::Greater),
        compared(Truth::GreaterOrEqual),
        (text(number.clone()), text(number.clone()))
            .prop_map(|(x, y)| Truth::SameText(Box::new(x), Box::new(y))),
        same_trees(),
    ];
    leaf.prop_recursive(2, 8, 2, |inner| {
        prop_oneof![
            (inner.clone(), inner.clone()).prop_map(|(p, q)| Truth::And(Box::new(p), Box::new(q))),
            (inner.clone(), inner.clone()).prop_map(|(p, q)| Truth::Or(Box::new(p), Box::new(q))),
            inner.clone().prop_map(|p| Truth::Not(Box::new(p))),
            (any::<bool>(), proptest::collection::vec(inner, 0..4))
                .prop_map(|(conjunction, operands)| Truth::Chain(conjunction, operands)),
        ]
    })
    .boxed()
}

/// Two quoted trees, the same tree half of the time.
pub(super) fn same_trees() -> BoxedStrategy<Truth> {
    (tree(), tree(), any::<bool>(), any::<bool>())
        .prop_map(|(x, y, same, long)| {
            let y = if same { x.clone() } else { y };
            Truth::SameTree(Box::new(x), Box::new(y), long)
        })
        .boxed()
}

/// Trees that both surfaces write as the same tree.  A group has a name and at least one item
/// after it, since a group of one item is a different tree in the standard surface.
pub(super) fn tree() -> BoxedStrategy<Tree> {
    let leaf = prop_oneof![
        select(TREE_NAMES).prop_map(Tree::Name),
        (0u8..20).prop_map(Tree::Integer),
    ];
    leaf.prop_recursive(3, 12, 3, |inner| {
        let group = (
            select(TREE_NAMES),
            proptest::collection::vec(inner.clone(), 1..3),
        )
            .prop_map(|(head, items)| Tree::Group(head, items));
        prop_oneof![
            3 => group.clone(),
            1 => (select(TREE_NAMES), inner.clone(), group.clone())
                .prop_map(|(head, item, placeholder)| {
                    Tree::Group(head, vec![item, Tree::Unquote(Box::new(placeholder))])
                }),
            1 => (select(TREE_NAMES), proptest::collection::vec(group, 0..3))
                .prop_map(|(head, items)| Tree::Group(head, vec![Tree::Splice(items)])),
        ]
    })
    .boxed()
}

/// Expressions of type `String`: literals, `show` of the given expressions, and appends.
pub(super) fn text(number: BoxedStrategy<Number>) -> BoxedStrategy<Text> {
    let literal =
        proptest::collection::vec((select(CHARACTERS), proptest::bool::weighted(0.1)), 0..6)
            .prop_map(Text::Literal);
    let leaf = prop_oneof![
        3 => literal,
        1 => number.prop_map(|x| Text::Show(Box::new(x))),
    ];
    leaf.prop_recursive(2, 6, 3, |inner| {
        proptest::collection::vec(inner, 2..4).prop_map(Text::Append)
    })
    .boxed()
}

/// Expressions of type `Float` without division, whose values stay finite.
pub(super) fn real() -> BoxedStrategy<Real> {
    let leaf = prop_oneof![
        (0u32..100_000, -3i8..4, any::<bool>()).prop_map(|(digits, exponent, scientific)| {
            Real::Literal {
                digits,
                exponent,
                scientific,
            }
        }),
        leaf().prop_map(|x| Real::FromInteger(Box::new(x))),
        Just(Real::Pi),
    ];
    leaf.prop_recursive(3, 12, 2, |inner| {
        let pair = || (inner.clone(), inner.clone());
        prop_oneof![
            pair().prop_map(|(x, y)| Real::Add(Box::new(x), Box::new(y))),
            pair().prop_map(|(x, y)| Real::Subtract(Box::new(x), Box::new(y))),
            pair().prop_map(|(x, y)| Real::Multiply(Box::new(x), Box::new(y))),
            inner.clone().prop_map(|x| Real::Negate(Box::new(x))),
        ]
    })
    .boxed()
}

/// Patterns of type `Integer`: literals, variables and wildcards.
pub(super) fn integer_pattern() -> BoxedStrategy<Pattern> {
    prop_oneof![
        (0u8..6).prop_map(Pattern::Literal),
        select(VARIABLES).prop_map(Pattern::Variable),
        Just(Pattern::Wildcard),
    ]
    .boxed()
}

/// Patterns of type `Integer` that match every integer.
pub(super) fn irrefutable() -> BoxedStrategy<Pattern> {
    prop_oneof![
        select(VARIABLES).prop_map(Pattern::Variable),
        Just(Pattern::Wildcard),
    ]
    .boxed()
}

/// Patterns of type `List Integer`, whose elements are integer patterns.
pub(super) fn list_pattern() -> BoxedStrategy<Pattern> {
    let leaf = prop_oneof![
        Just(Pattern::Wildcard),
        proptest::collection::vec(integer_pattern(), 0..3).prop_map(Pattern::List),
    ];
    leaf.prop_recursive(2, 4, 1, |tail| {
        (integer_pattern(), tail)
            .prop_map(|(head, tail)| Pattern::Cons(Box::new(head), Box::new(tail)))
    })
    .boxed()
}

/// The pattern binding each of its names once.
pub(super) fn distinct(pattern: Pattern) -> Pattern {
    pattern.deduplicated(Vec::new()).0
}

/// Guarded clauses, which never make a later clause unreachable, so they come first.
pub(super) fn guarded(
    number: &BoxedStrategy<Number>,
    pattern: BoxedStrategy<Pattern>,
) -> BoxedStrategy<Vec<Clause>> {
    proptest::collection::vec(
        (pattern, truth(number.clone()), number.clone()).prop_map(|(pattern, guard, body)| {
            Clause {
                pattern: distinct(pattern),
                guard: Some(guard),
                body,
            }
        }),
        0..3,
    )
    .boxed()
}

pub(super) fn unguarded(pattern: Pattern, body: Number) -> Clause {
    Clause {
        pattern: distinct(pattern),
        guard: None,
        body,
    }
}

/// A `match` of an integer: guarded clauses, then clauses of distinct literals, grouped in an
/// or-pattern when `grouped`, then a variable or a wildcard.
pub(super) fn integer_match(number: BoxedStrategy<Number>) -> BoxedStrategy<Match> {
    (
        number.clone(),
        guarded(&number, integer_pattern()),
        proptest::collection::btree_set(0u8..6, 0..4),
        any::<bool>(),
        proptest::collection::vec(number.clone(), 4),
        irrefutable(),
    )
        .prop_map(|(subject, guarded, literals, grouped, bodies, last)| {
            let literals = literals
                .into_iter()
                .map(Pattern::Literal)
                .collect::<Vec<_>>();
            let patterns = if grouped && literals.len() > 1 {
                vec![Pattern::Or(literals)]
            } else {
                literals
            };
            let clauses = patterns
                .into_iter()
                .chain([last])
                .zip(bodies.iter().cycle())
                .map(|(pattern, body)| unguarded(pattern, body.clone()));
            Match {
                subject: Subject::Integer(subject),
                clauses: guarded.into_iter().chain(clauses).collect(),
            }
        })
        .boxed()
}

/// A `match` of a pair: guarded clauses, then clauses whose first literals differ, then a pair
/// of irrefutable patterns or a wildcard.
pub(super) fn pair_match(number: BoxedStrategy<Number>) -> BoxedStrategy<Match> {
    let pair = || {
        (integer_pattern(), integer_pattern())
            .prop_map(|(x, y)| Pattern::Pair(Box::new(x), Box::new(y)))
            .boxed()
    };
    (
        (number.clone(), number.clone()),
        guarded(&number, pair()),
        proptest::collection::btree_set(0u8..6, 0..3),
        proptest::collection::vec(irrefutable(), 4),
        proptest::collection::vec(number.clone(), 4),
        prop_oneof![
            Just(Pattern::Wildcard),
            (irrefutable(), irrefutable())
                .prop_map(|(x, y)| Pattern::Pair(Box::new(x), Box::new(y))),
        ],
    )
        .prop_map(|((x, y), guarded, literals, seconds, bodies, last)| {
            let clauses = literals
                .into_iter()
                .zip(seconds)
                .map(|(literal, second)| {
                    Pattern::Pair(Box::new(Pattern::Literal(literal)), Box::new(second))
                })
                .chain([last])
                .zip(bodies.iter().cycle())
                .map(|(pattern, body)| unguarded(pattern, body.clone()));
            Match {
                subject: Subject::Pair(x, y),
                clauses: guarded.into_iter().chain(clauses).collect(),
            }
        })
        .boxed()
}

/// A `match` of a list: guarded clauses with list and cons patterns, then list patterns of
/// distinct lengths, then a wildcard.
pub(super) fn list_match(number: BoxedStrategy<Number>) -> BoxedStrategy<Match> {
    (
        proptest::collection::vec(number.clone(), 0..4),
        guarded(&number, list_pattern()),
        proptest::collection::btree_set(0usize..4, 0..3),
        proptest::collection::vec(integer_pattern(), 3),
        proptest::collection::vec(number.clone(), 4),
    )
        .prop_map(|(items, guarded, lengths, elements, bodies)| {
            let clauses = lengths
                .into_iter()
                .map(|length| Pattern::List(elements.iter().take(length).cloned().collect()))
                .chain([Pattern::Wildcard])
                .zip(bodies.iter().cycle())
                .map(|(pattern, body)| unguarded(pattern, body.clone()));
            Match {
                subject: Subject::List(items),
                clauses: guarded.into_iter().chain(clauses).collect(),
            }
        })
        .boxed()
}

/// A `match` of an option: guarded clauses, then `None` and `Some` of distinct literals, then a
/// wildcard.
pub(super) fn option_match(number: BoxedStrategy<Number>) -> BoxedStrategy<Match> {
    let option = prop_oneof![
        Just(Pattern::Constructor("None", Vec::new())),
        integer_pattern().prop_map(|x| Pattern::Constructor("Some", vec![x])),
    ]
    .boxed();
    (
        proptest::option::of(number.clone()),
        guarded(&number, option),
        any::<bool>(),
        proptest::collection::btree_set(0u8..6, 0..3),
        proptest::collection::vec(number.clone(), 5),
    )
        .prop_map(|(item, guarded, none, literals, bodies)| {
            let clauses =
                none.then(|| Pattern::Constructor("None", Vec::new()))
                    .into_iter()
                    .chain(literals.into_iter().map(|literal| {
                        Pattern::Constructor("Some", vec![Pattern::Literal(literal)])
                    }))
                    .chain([Pattern::Wildcard])
                    .zip(bodies.iter().cycle())
                    .map(|(pattern, body)| unguarded(pattern, body.clone()));
            Match {
                subject: Subject::Option(item),
                clauses: guarded.into_iter().chain(clauses).collect(),
            }
        })
        .boxed()
}

/// Expressions of type `Integer` of the rules that can stand anywhere, nested to a bounded
/// depth.
pub(super) fn number() -> BoxedStrategy<Number> {
    let name = || select(VARIABLES);
    leaf()
        .prop_recursive(4, 40, 4, move |inner| {
            let boxed = |number: Number| Box::new(number);
            let pair = || (inner.clone(), inner.clone());
            prop_oneof![
                pair().prop_map(move |(x, y)| Number::Add(boxed(x), boxed(y))),
                pair().prop_map(move |(x, y)| Number::Subtract(boxed(x), boxed(y))),
                pair().prop_map(move |(x, y)| Number::Multiply(boxed(x), boxed(y))),
                pair().prop_map(move |(x, y)| Number::Divide(boxed(x), boxed(y))),
                inner.clone().prop_map(move |x| Number::Negate(boxed(x))),
                (truth(inner.clone()), inner.clone(), inner.clone())
                    .prop_map(move |(p, x, y)| Number::If(Box::new(p), boxed(x), boxed(y))),
                (name(), inner.clone(), inner.clone()).prop_map(move |(name, value, body)| {
                    Number::Let(name, boxed(value), boxed(body))
                }),
                (name(), inner.clone(), inner.clone()).prop_map(move |(name, body, argument)| {
                    Number::Apply(name, boxed(body), boxed(argument))
                }),
                pair().prop_map(move |(x, y)| Number::First(boxed(x), boxed(y))),
                proptest::collection::vec(inner.clone(), 0..4).prop_map(Number::Sum),
                pair().prop_map(move |(x, y)| Number::Field(boxed(x), boxed(y))),
                (inner.clone(), inner.clone(), inner.clone(), inner.clone()).prop_map(
                    move |(limit, small, large, subject)| Number::Guarded {
                        limit: boxed(limit),
                        small: boxed(small),
                        large: boxed(large),
                        subject: boxed(subject),
                    }
                ),
                integer_match(inner.clone()).prop_map(|matched| Number::Match(Box::new(matched))),
                real().prop_map(|real| Number::Truncate(Box::new(real), Opening::Local)),
            ]
        })
        .boxed()
}

/// A program whose `main` is the expression, without items.
pub(super) fn expression(strategy: BoxedStrategy<Number>) -> BoxedStrategy<Program> {
    strategy
        .prop_map(|main| Program {
            items: Vec::new(),
            main,
        })
        .boxed()
}

/// A clause of a function of `arity` parameters, whose first parameter is `first` and whose
/// other parameters are integer patterns, guarded when `guarded`.  Its body and guard name only
/// its parameters.
pub(super) fn function_clause(
    first: BoxedStrategy<Pattern>,
    others: BoxedStrategy<Pattern>,
    arity: usize,
    guarded: bool,
) -> BoxedStrategy<FunctionClause> {
    let guard = if guarded {
        truth(number()).prop_map(Some).boxed()
    } else {
        Just(None).boxed()
    };
    (
        first,
        proptest::collection::vec(others, arity - 1),
        guard,
        number(),
    )
        .prop_map(|(first, others, guard, body)| {
            let parameters = std::iter::once(first)
                .chain(others)
                .fold((Vec::new(), Vec::new()), |(done, seen), pattern| {
                    let (pattern, seen) = pattern.deduplicated(seen);
                    (done.into_iter().chain([pattern]).collect::<Vec<_>>(), seen)
                })
                .0;
            let bound = parameters
                .iter()
                .flat_map(Pattern::variables)
                .collect::<Vec<_>>();
            FunctionClause {
                guard: guard
                    .map(|guard| guard.without_variables(&|variable| !bound.contains(&variable))),
                body: body.closed(&bound),
                parameters,
            }
        })
        .boxed()
}

/// A function of one to three parameters by clauses: guarded clauses, then clauses whose first
/// parameters are distinct literals, then a clause of irrefutable patterns.
pub(super) fn function(name: Name, signature: bool) -> BoxedStrategy<Item> {
    (1usize..4)
        .prop_flat_map(|arity| {
            (
                proptest::collection::vec(
                    function_clause(integer_pattern(), integer_pattern(), arity, true),
                    0..3,
                ),
                proptest::collection::btree_set(0u8..6, 0..3).prop_flat_map(move |literals| {
                    literals
                        .into_iter()
                        .map(|literal| {
                            function_clause(
                                Just(Pattern::Literal(literal)).boxed(),
                                integer_pattern(),
                                arity,
                                false,
                            )
                        })
                        .collect::<Vec<_>>()
                }),
                function_clause(irrefutable(), irrefutable(), arity, false),
            )
        })
        .prop_map(move |(guarded, literal, last)| Item::Function {
            name,
            signature,
            clauses: guarded.into_iter().chain(literal).chain([last]).collect(),
        })
        .boxed()
}

/// Calls of a function of the program with random arguments, its arity taken from its first
/// clause.
pub(super) fn calls(item: &Item) -> BoxedStrategy<Number> {
    match item {
        Item::Function { name, clauses, .. } => {
            let name = *name;
            let arity = clauses.first().map_or(0, |clause| clause.parameters.len());
            proptest::collection::vec(number(), arity)
                .prop_map(move |arguments| Number::Call(name, arguments))
                .boxed()
        }
        _ => number(),
    }
}

/// A program of one item and a `main` that the item's strategy makes from it.
pub(super) fn with_item(
    item: BoxedStrategy<Item>,
    main: impl Fn(&Item) -> BoxedStrategy<Number> + 'static,
) -> BoxedStrategy<Program> {
    item.prop_flat_map(move |item| {
        main(&item).prop_map(move |main| Program {
            items: vec![item.clone()],
            main,
        })
    })
    .boxed()
}

/// A data type of one to three constructors with up to two fields, with a type parameter half
/// of the time, which some fields have as their type.
pub(super) fn data_type() -> BoxedStrategy<Item> {
    (
        any::<bool>(),
        proptest::collection::vec(proptest::collection::vec(any::<bool>(), 0..3), 1..4),
    )
        .prop_map(|(parameter, constructors)| Item::Data {
            name: "Shape",
            parameter,
            constructors: ["Red", "Green", "Blue"]
                .into_iter()
                .zip(constructors)
                .map(|(constructor, fields)| {
                    (
                        constructor,
                        fields
                            .into_iter()
                            .map(|variable| {
                                if parameter && variable {
                                    TypeExpression::Variable("a")
                                } else {
                                    TypeExpression::Integer
                                }
                            })
                            .collect(),
                    )
                })
                .collect(),
        })
        .boxed()
}

/// A `match` of a value of the program's data type: guarded clauses, then one clause for each
/// constructor with irrefutable fields, in a random order.
pub(super) fn data_match(item: &Item) -> BoxedStrategy<Number> {
    let constructors = match item {
        Item::Data { constructors, .. } => constructors
            .iter()
            .map(|(name, fields)| (*name, fields.len()))
            .collect::<Vec<_>>(),
        _ => Vec::new(),
    };
    let number = number();
    let pattern = |constructors: Vec<(Name, usize)>, field: BoxedStrategy<Pattern>| {
        select(constructors)
            .prop_flat_map(move |(name, fields)| {
                proptest::collection::vec(field.clone(), fields)
                    .prop_map(move |fields| Pattern::Constructor(name, fields))
            })
            .boxed()
    };
    let covering = constructors
        .iter()
        .map(|(name, fields)| {
            let name = *name;
            (
                proptest::collection::vec(irrefutable(), *fields),
                number.clone(),
            )
                .prop_map(move |(fields, body)| unguarded(Pattern::Constructor(name, fields), body))
        })
        .collect::<Vec<_>>();
    (
        select(constructors.clone()).prop_flat_map({
            let number = number.clone();
            move |(name, fields)| {
                proptest::collection::vec(number.clone(), fields)
                    .prop_map(move |fields| Subject::Data(name, fields))
            }
        }),
        guarded(&number, pattern(constructors, integer_pattern())),
        covering.prop_shuffle(),
    )
        .prop_map(|(subject, guarded, covering)| {
            Number::Match(Box::new(Match {
                subject,
                clauses: guarded.into_iter().chain(covering).collect(),
            }))
        })
        .boxed()
}

/// A program that defines an operator with a fixity and uses it, beside the integer operators,
/// in a random tree of operator applications.
pub(super) fn operator(fixity: Fixity) -> BoxedStrategy<Program> {
    let name = match fixity {
        Fixity::Prefix => "~",
        Fixity::Postfix => "!",
        _ => "⊕",
    };
    let parameters: &[Name] = match fixity {
        Fixity::Prefix | Fixity::Postfix => &["a"],
        _ => &["a", "b"],
    };
    let body = number().prop_map(move |body| body.closed(parameters));
    let custom = move |inner: BoxedStrategy<Number>| {
        let boxed = |number: Number| Box::new(number);
        match fixity {
            Fixity::Prefix => inner
                .prop_map(move |x| Number::Prefix(name, boxed(x)))
                .boxed(),
            Fixity::Postfix => inner
                .prop_map(move |x| Number::Postfix(name, boxed(x)))
                .boxed(),
            _ => (inner.clone(), inner)
                .prop_map(move |(x, y)| Number::Infix(name, boxed(x), boxed(y)))
                .boxed(),
        }
    };
    let operands = number().prop_recursive(3, 12, 2, move |inner| {
        let boxed = |number: Number| Box::new(number);
        prop_oneof![
            3 => custom(inner.clone()),
            1 => (inner.clone(), inner.clone()).prop_map(move |(x, y)| Number::Add(boxed(x), boxed(y))),
            1 => (inner.clone(), inner.clone()).prop_map(move |(x, y)| Number::Multiply(boxed(x), boxed(y))),
            1 => inner.clone().prop_map(move |x| Number::Negate(boxed(x))),
        ]
    });
    (0u8..11, body, custom(operands.boxed()))
        .prop_map(move |(level, body, main)| Program {
            items: vec![Item::Operator {
                fixity,
                level,
                name,
                body,
            }],
            main,
        })
        .boxed()
}

/// Types of `Integer` and of the shapes that an annotation states, written with the program's
/// aliases when `aliases` gives them.
pub(super) fn annotated(aliases: Option<[TypeExpression; 4]>) -> BoxedStrategy<Number> {
    let types = aliases.unwrap_or_else(|| {
        [
            TypeExpression::Integer,
            TypeExpression::Arrow(
                Box::new(TypeExpression::Integer),
                Box::new(TypeExpression::Integer),
            ),
            TypeExpression::Pair(
                Box::new(TypeExpression::Integer),
                Box::new(TypeExpression::Integer),
            ),
            TypeExpression::List(Box::new(TypeExpression::Integer)),
        ]
    });
    let [integer, arrow, pair, list] = types;
    let number = number();
    prop_oneof![
        number
            .clone()
            .prop_map(move |x| Annotated::Integer(x, integer.clone())),
        (select(VARIABLES), number.clone(), number.clone()).prop_map(
            move |(name, body, argument)| Annotated::Lambda(name, body, argument, arrow.clone())
        ),
        (number.clone(), number.clone()).prop_map(move |(x, y)| Annotated::Pair(
            x,
            y,
            pair.clone()
        )),
        proptest::collection::vec(number, 0..4)
            .prop_map(move |items| Annotated::List(items, list.clone())),
    ]
    .prop_map(|annotated| Number::Annotated(Box::new(annotated)))
    .boxed()
}

/// A program with type aliases for the four annotated shapes, one of them with a parameter,
/// whose `main` states a type with one of them.
pub(super) fn aliased() -> BoxedStrategy<Program> {
    let integer = TypeExpression::Integer;
    let boxed = Box::new;
    let items = vec![
        Item::TypeAlias("Count", Vec::new(), integer.clone()),
        Item::TypeAlias(
            "Change",
            Vec::new(),
            TypeExpression::Arrow(boxed(integer.clone()), boxed(integer.clone())),
        ),
        Item::TypeAlias(
            "Twice",
            vec!["element"],
            TypeExpression::Pair(
                boxed(TypeExpression::Variable("element")),
                boxed(TypeExpression::Variable("element")),
            ),
        ),
        Item::TypeAlias(
            "Numbers",
            Vec::new(),
            TypeExpression::List(boxed(TypeExpression::Named("Count", Vec::new()))),
        ),
    ];
    annotated(Some([
        TypeExpression::Named("Count", Vec::new()),
        TypeExpression::Named("Change", Vec::new()),
        TypeExpression::Named("Twice", vec![TypeExpression::Named("Count", Vec::new())]),
        TypeExpression::Named("Numbers", Vec::new()),
    ]))
    .prop_map(move |main| Program {
        items: items.clone(),
        main,
    })
    .boxed()
}

/// A program that defines a macro, which only a module that imports it could call, with the
/// optional parameters of a context and of the remaining arguments.
pub(super) fn macro_program() -> BoxedStrategy<Program> {
    (
        any::<bool>(),
        proptest::collection::btree_set(select(TREE_NAMES), 1..3),
        any::<bool>(),
        tree(),
        number(),
    )
        .prop_map(|(context, parameters, rest, body, main)| {
            let parameters = parameters.into_iter().collect::<Vec<_>>();
            let rest = rest.then_some("others");
            // The body splices the remaining arguments after its tree
            let body = match rest {
                Some(rest) => Tree::Group("f", vec![body, Tree::Name(rest)]),
                None => body,
            };
            Program {
                items: vec![Item::Macro {
                    name: "twice",
                    context,
                    parameters,
                    rest,
                    body,
                }],
                main,
            }
        })
        .boxed()
}

/// Templates of a syntax rule that use each of its holes, `parameters`, since the printers
/// read a use of a rule backward from where its holes are in the template.
pub(super) fn template(parameters: &'static [Name]) -> BoxedStrategy<Template> {
    let leaf = prop_oneof![
        (0u8..20).prop_map(Template::Literal),
        select(parameters).prop_map(Template::Hole),
    ];
    let boxed = |template: Template| Box::new(template);
    leaf.prop_recursive(3, 12, 2, move |inner| {
        let pair = || (inner.clone(), inner.clone());
        prop_oneof![
            (select(vec!["_+_", "_-_", "_*_"]), pair())
                .prop_map(move |(name, (x, y))| Template::Operator(name, boxed(x), boxed(y))),
            inner.clone().prop_map(move |x| Template::Negate(boxed(x))),
            (select(vec!["maximum", "minimum"]), pair())
                .prop_map(move |(name, (x, y))| Template::Call(name, boxed(x), boxed(y))),
        ]
    })
    .prop_map(move |template| {
        parameters.iter().filter(|hole| !template.names(hole)).fold(
            template.clone(),
            |template, hole| {
                Template::Operator("_+_", boxed(template), boxed(Template::Hole(hole)))
            },
        )
    })
    .boxed()
}

/// A program that defines a syntax rule of one or two holes, with a random template of them,
/// and uses it, nested, in a random tree of operator applications.
pub(super) fn syntax_rule() -> BoxedStrategy<Program> {
    (1usize..3)
        .prop_flat_map(|holes| {
            let parameters: &'static [Name] = if holes == 1 { &["a"] } else { &["a", "b"] };
            let uses = move |inner: BoxedStrategy<Number>| {
                proptest::collection::vec(inner, holes)
                    .prop_map(Number::RuleUse)
                    .boxed()
            };
            let operands = number().prop_recursive(3, 12, 2, move |inner| {
                let boxed = |number: Number| Box::new(number);
                prop_oneof![
                    3 => uses(inner.clone()),
                    1 => (inner.clone(), inner.clone())
                        .prop_map(move |(x, y)| Number::Add(boxed(x), boxed(y))),
                    1 => inner.clone().prop_map(move |x| Number::Negate(boxed(x))),
                ]
            });
            (template(parameters), uses(operands.boxed())).prop_map(move |(template, main)| {
                Program {
                    items: vec![Item::Syntax(holes, template)],
                    main,
                }
            })
        })
        .boxed()
}
