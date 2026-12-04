// SPDX-FileCopyrightText: 2026 Yiyu Zhou <yiyu@yiyuzhou.io>
//
// SPDX-License-Identifier: GPL-3.0-or-later

//! Generation of a program by type.
//!
//! Every expression is generated for a type that is known beforehand, from the bindings in
//! scope whose types fit it, so the program type checks by construction.  Three rules keep it
//! terminating and quick:
//!
//! - Recursion only comes from templates that recurse structurally: on an integer counted down
//!   to zero and capped by a guard, on a list, on a tree, or on a forest and its roses.  Other
//!   definitions only refer to definitions before them.
//! - Every definition has a budget of work, an estimate of the calls and primitive steps of one
//!   use, and a call is generated only while the cost of the function called fits.  A function
//!   value, such as a lambda or a partial application, costs at most `VALUE_COST` per call.
//! - Values grow polynomially.  An application lets at most one argument that holds a list,
//!   tree or forest depend on local variables, the others being closed expressions whose value
//!   is the same at every step of a loop, and the same holds for constructors that hold two
//!   trees or forests.  `%integer.multiply` and `%string.append` take one closed operand, and
//!   `%show` of a value that can hold strings takes a closed one, since showing escapes quotes.
//!
//! A NaN never becomes a value that a program keeps.  The processor chooses a NaN's sign bit,
//! which is set on x86-64 and clear on AArch64, while the model has one NaN whose sign bit is
//! clear, so a NaN shows its sign when `%show` writes it as a constructor's field, in
//! parentheses when the bit is set, and when `%compare` orders it against another float.
//! Arithmetic on two expressions and the square root of an expression can give a NaN, so their
//! result passes through `numberOrZero`, which gives zero for a NaN.  Arithmetic with a finite
//! constant other than zero on one side, such as `x - 1.5` or `1.0 / x`, gives no NaN when the
//! other side is none, and stays as it is.  NaNs come only as an operand of `%float.toString`,
//! of `%float.truncate`, of `%show` of a list of floats or of `%equal`, whose results do not
//! depend on the sign.  Infinities are values like any other.

use crate::{
    Features,
    choices::Choices,
    types::{Constructor, DATA_TYPES, LAZY_DATA_TYPE, Type},
};

/// The most that a call of a function value may cost.
const VALUE_COST: u64 = 60;

/// The budget of a top-level function, which bounds the cost of one call.
const FUNCTION_BUDGET: u64 = 6000;

/// The budget of `main` and of each top-level constant.
const MAIN_BUDGET: u64 = 80000;

/// The steps that recursion on a list, a tree or a forest is assumed to take.
const STRUCTURE_STEPS: u64 = 12;

/// The labels of record fields.
const LABELS: [&str; 5] = ["alpha", "beta", "gamma", "delta", "omega"];

/// Integer literals that sit on the edges of the native representations, besides small ones.
const INTEGERS: [&str; 10] = [
    "0",
    "1",
    "7",
    "1000",
    "4611686018427387903",
    "4611686018427387904",
    "9223372036854775807",
    "9223372036854775808",
    "18446744073709551616",
    "100000000000000000000",
];

/// Positive float literals, besides small integral ones: integral values, fractions that
/// binary64 holds only approximately, the largest and smallest magnitudes, a subnormal, and
/// spellings that round to a neighbor, among them one above the largest float that still reads
/// as it.
const FLOATS: [&str; 16] = [
    "1.0",
    "0.5",
    "2.5",
    "0.1",
    "3.14",
    "100.0",
    "0.30000000000000004",
    "1.0e-5",
    "1.0e16",
    "1.0e20",
    "4.5035996273704955e15",
    "9007199254740993.0",
    "1.0e300",
    "1.7976931348623158e308",
    "2.2250738585072014e-308",
    "5.0e-324",
];

/// Spellings of zero: the literal, one that rounds to it, and negative zero, which is no
/// literal.
const ZEROS: [&str; 3] = [
    "0.0",
    "2.0e-324",
    "(%float.multiply 0.0 (%float.subtract 0.0 1.0))",
];

/// Expressions whose value is a NaN.
const NOT_NUMBERS: [&str; 3] = [
    "(%float.divide 0.0 0.0)",
    "(%float.squareRoot (%float.subtract 0.0 2.0))",
    "(%float.subtract (%float.divide 1.0 0.0) (%float.divide 1.0 0.0))",
];

/// A function that a program defines after its data types when it calls it.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
enum Helper {
    /// Its float, or zero for a NaN
    NumberOrZero,
    /// Its float, or zero for an infinity or a NaN, which `%float.subtract` of the float from
    /// itself turns into a NaN
    FiniteOrZero,
}

impl Helper {
    const ALL: [Helper; 2] = [Helper::NumberOrZero, Helper::FiniteOrZero];

    fn name(self) -> &'static str {
        match self {
            Helper::NumberOrZero => "numberOrZero",
            Helper::FiniteOrZero => "finiteOrZero",
        }
    }

    /// The definition, which tells a NaN by its text, the same in every implementation.
    fn definition(self) -> String {
        let tested = match self {
            Helper::NumberOrZero => "x",
            Helper::FiniteOrZero => "(%float.subtract x x)",
        };
        format!(
            "(%define {} (%lambda (%clause (x) (%when (%equal (%float.toString {tested}) \"NaN\") \
             1) 0.0) (%clause (x) x)))",
            self.name()
        )
    }
}

/// String literals in kernel spelling, with escapes and characters outside ASCII.
const STRINGS: [&str; 10] = [
    "",
    "a",
    "Ada",
    "na\u{ef}ve",
    "\\\"quoted\\\"",
    "back\\\\slash",
    "tab\\tthere",
    "line\\nbreak",
    "\\u{3bb}x",
    "\u{65e5}\u{672c}",
];

/// A name in scope and what the generator knows about it.
#[derive(Clone, Debug)]
struct Binding {
    name: String,
    /// The type, with each lazy parameter at the type that forcing it gives
    value_type: Type,
    /// Which parameters are lazy, empty when none is
    lazy: Vec<bool>,
    /// The estimated cost of one call with all arguments
    cost: u64,
    /// Whether the name is a lazy parameter, which the body forces where it uses it
    thunk: bool,
    /// Whether two of the arguments could end up in one value, so that at most one of them
    /// that holds a structure may depend on local variables
    combining: bool,
}

impl Binding {
    fn value(name: impl Into<String>, value_type: Type) -> Self {
        let cost = if matches!(value_type, Type::Function(_, _)) {
            VALUE_COST
        } else {
            1
        };
        Self {
            name: name.into(),
            value_type,
            lazy: Vec::new(),
            cost,
            thunk: false,
            combining: true,
        }
    }

    fn function(name: impl Into<String>, value_type: Type, cost: u64) -> Self {
        Self {
            cost,
            ..Self::value(name, value_type)
        }
    }

    fn primitive(name: &str, parameters: &[Type], result: Type) -> Self {
        Self::function(name, Type::curried(parameters, result), 1)
    }

    fn constructor(constructor: &Constructor, result: &Type) -> Self {
        Self {
            combining: constructor.combining,
            lazy: constructor.lazy.clone(),
            ..Self::function(
                constructor.name,
                Type::curried(&constructor.fields, result.clone()),
                1,
            )
        }
    }

    fn with_lazy(self, lazy: Vec<bool>) -> Self {
        Self { lazy, ..self }
    }

    fn into_thunk(self) -> Self {
        Self {
            thunk: true,
            ..self
        }
    }

    /// The fewest arguments that a use must give.  A function with lazy parameters is only
    /// called with every lazy argument present, since the generator's types cannot say that a
    /// function value takes a lazy parameter; a partial application that leaves one out is
    /// bound to a name instead, which knows its lazy parameters.
    fn minimum_arguments(&self) -> usize {
        self.lazy
            .iter()
            .rposition(|lazy| *lazy)
            .map_or(0, |index| index + 1)
    }
}

/// The bindings in scope: the top-level ones, and the local ones that make an expression open.
#[derive(Clone, Debug, Default)]
struct Scope {
    globals: Vec<Binding>,
    locals: Vec<Binding>,
}

impl Scope {
    fn with(&self, bindings: impl IntoIterator<Item = Binding>) -> Self {
        Self {
            globals: self.globals.clone(),
            locals: self.locals.iter().cloned().chain(bindings).collect(),
        }
    }

    fn with_globals(&self, bindings: impl IntoIterator<Item = Binding>) -> Self {
        Self {
            globals: self.globals.iter().cloned().chain(bindings).collect(),
            locals: self.locals.clone(),
        }
    }

    /// The scope of a closed expression, which sees only top-level bindings.
    fn closed(&self) -> Self {
        Self {
            globals: self.globals.clone(),
            locals: Vec::new(),
        }
    }

    fn all(&self) -> impl Iterator<Item = &Binding> {
        self.globals.iter().chain(&self.locals)
    }
}

/// A use of a binding with a number of arguments that gives the type wanted.
struct Candidate {
    binding: Binding,
    arguments: usize,
}

/// One clause's pattern for the column that a match tests, before its guard and body.
struct Plan {
    pattern: String,
    bindings: Vec<Binding>,
    guarded: bool,
}

impl Plan {
    fn new(pattern: impl Into<String>, bindings: Vec<Binding>) -> Self {
        Self {
            pattern: pattern.into(),
            bindings,
            guarded: false,
        }
    }

    fn guarded(self) -> Self {
        Self {
            guarded: true,
            ..self
        }
    }
}

/// What a clause's body is: an expression of a type, or a lambda that takes the parameters
/// left of a function with lazy parameters, since only a lambda checked against their type
/// takes them lazily.
#[derive(Clone, Copy)]
enum Body<'types> {
    Expression(&'types Type),
    Lambda {
        parameters: &'types [Type],
        lazy: &'types [bool],
        result: &'types Type,
    },
}

/// Definitions that a template made, as fragments of one recursive group, with the bindings
/// they add.
struct Definitions {
    fragments: Vec<String>,
    bindings: Vec<Binding>,
}

/// The guard of a clause of a recursive function.
enum Guard {
    Absent,
    Written(String),
    /// A guard generated in the scope of the clause's patterns
    Generated,
}

/// The kind of structure that a recursive template recurses on.
#[derive(Clone, Copy)]
enum Recursion {
    Count,
    List,
    Tree,
}

/// The state of generating one program.
pub struct Generator<'a> {
    choices: Choices<'a>,
    features: Features,
    /// The number of names made so far, which keeps every name unique
    names: usize,
    /// Work spent by the definition being generated, and the most it may spend
    spent: u64,
    budget: u64,
    /// The helpers that the program calls so far
    helpers: Vec<Helper>,
}

impl<'a> Generator<'a> {
    pub fn new(choices: &'a [u32], features: Features) -> Self {
        Self {
            choices: Choices::new(choices),
            features,
            names: 0,
            spent: 0,
            budget: MAIN_BUDGET,
            helpers: Vec::new(),
        }
    }

    /// The source of a whole program: the data types, the helpers it calls, a few top-level
    /// definitions and a `main` whose record calls each of them.
    pub fn program(mut self) -> String {
        let primitives = Scope::default().with_globals(self.primitives());
        let definition_count = 1 + self.choices.below(4);
        let (fragments, scope) =
            (0..definition_count).fold((Vec::new(), primitives), |(fragments, scope), _| {
                let definitions = self.top_level(&scope);
                (
                    fragments.into_iter().chain(definitions.fragments).collect(),
                    scope.with_globals(definitions.bindings),
                )
            });
        let main = self.main(&scope);
        let lazy_data = self
            .features
            .laziness
            .then(|| LAZY_DATA_TYPE.trim_end().to_owned());
        let helpers = Helper::ALL
            .into_iter()
            .filter(|helper| self.helpers.contains(helper))
            .map(Helper::definition);
        std::iter::once(DATA_TYPES.trim_end().to_owned())
            .chain(lazy_data)
            .chain(helpers)
            .chain(fragments)
            .chain(main)
            .collect::<Vec<_>>()
            .join("\n")
            + "\n"
    }

    /// The primitives that programs may use as values.  `%integer.multiply` and
    /// `%string.append` are left out, since their operands are restricted, and so are the float
    /// operations that can give a NaN and the primitives that abort when aborts are off.
    fn primitives(&self) -> Vec<Binding> {
        let integer = || Type::Integer;
        let float = || Type::Float;
        let string = || Type::String;
        let always = [
            Binding::primitive("%integer.add", &[integer(), integer()], integer()),
            Binding::primitive("%integer.subtract", &[integer(), integer()], integer()),
            Binding::primitive("%integer.toString", &[integer()], string()),
            Binding::primitive("%float.fromInteger", &[integer()], float()),
            Binding::primitive("%float.toString", &[float()], string()),
            Binding::primitive("%string.length", &[string()], integer()),
            Binding::primitive("%compare", &[integer(), integer()], integer()),
            Binding::primitive("%compare", &[float(), float()], integer()),
            Binding::primitive("%equal", &[string(), string()], integer()),
        ];
        let aborting = [
            Binding::primitive("%integer.divide", &[integer(), integer()], integer()),
            Binding::primitive("%integer.remainder", &[integer(), integer()], integer()),
            Binding::primitive("%float.truncate", &[float()], integer()),
        ];
        always
            .into_iter()
            .chain(aborting.into_iter().filter(|_| self.features.aborts))
            .collect()
    }

    fn fresh(&mut self, stem: &str) -> String {
        self.names += 1;
        format!("{stem}{}", self.names)
    }

    fn charge(&mut self, amount: u64) {
        self.spent = self.spent.saturating_add(amount);
    }

    fn affordable(&self, amount: u64) -> bool {
        self.spent.saturating_add(amount) <= self.budget
    }

    /// Runs a generation with a budget of its own, and returns what it made and what it spent.
    fn within<T>(&mut self, budget: u64, generate: impl FnOnce(&mut Self) -> T) -> (T, u64) {
        let saved = (self.spent, self.budget);
        self.spent = 0;
        self.budget = budget;
        let result = generate(self);
        let spent = self.spent;
        (self.spent, self.budget) = saved;
        (result, spent)
    }

    fn integer_literal(&mut self) -> String {
        if self.choices.chance(1, 3) {
            self.choices.pick(&INTEGERS).to_string()
        } else {
            self.choices.below(12).to_string()
        }
    }

    fn string_literal(&mut self) -> String {
        format!("\"{}\"", self.choices.pick(&STRINGS))
    }

    /// A positive float literal.
    fn positive_float(&mut self) -> String {
        if self.choices.chance(1, 2) {
            self.choices.pick(&FLOATS).to_string()
        } else {
            format!("{}.0", 1 + self.choices.below(11))
        }
    }

    /// A finite float constant other than zero: a positive literal, or one subtracted from
    /// zero, since the kernel has no negative literals.
    fn nonzero_float(&mut self) -> String {
        let positive = self.positive_float();
        if self.choices.chance(1, 3) {
            format!("(%float.subtract 0.0 {positive})")
        } else {
            positive
        }
    }

    /// A float constant: zero of either sign, a finite one, or now and then an infinity.
    fn float_constant(&mut self) -> String {
        match self.choices.weighted(&[2, 8, 1]) {
            0 => self.choices.pick(&ZEROS).to_string(),
            1 => self.nonzero_float(),
            _ => format!("(%float.divide {} 0.0)", self.nonzero_float()),
        }
    }

    /// A call of a helper, which the program then defines.
    fn helper(&mut self, helper: Helper, argument: String) -> String {
        if !self.helpers.contains(&helper) {
            self.helpers.push(helper);
        }
        format!("({} {argument})", helper.name())
    }

    /// Distinct literals made by `literal`, up to `count` of them.
    fn distinct_literals(&mut self, count: usize, literal: fn(&mut Self) -> String) -> Vec<String> {
        (0..count).fold(Vec::new(), |literals, _| {
            let candidate = literal(self);
            if literals.contains(&candidate) {
                literals
            } else {
                literals.into_iter().chain([candidate]).collect()
            }
        })
    }

    /// A type for a value, of nesting depth at most `depth`.  A showable type has no functions.
    fn random_type(&mut self, depth: usize, showable: bool) -> Type {
        let nested = if depth == 0 { 0 } else { 1 };
        let weights = [
            6,
            4,
            2 * nested,
            2 * nested,
            1,
            1,
            1,
            1,
            nested,
            if showable { 0 } else { nested },
            usize::from(!showable && self.features.laziness),
            3,
        ];
        match self.choices.weighted(&weights) {
            0 => Type::Integer,
            1 => Type::String,
            2 => Type::list(self.random_type(depth - 1, showable)),
            3 => Type::option(self.random_type(depth - 1, showable)),
            4 => Type::Shape,
            5 => Type::Tree,
            6 => Type::Forest,
            7 => Type::Rose,
            8 => {
                let count = self.choices.below(4);
                self.record_type(count, depth - 1, showable, Vec::new())
            }
            10 => Type::Delayed,
            11 => Type::Float,
            _ => Type::function(
                self.random_type(depth - 1, false),
                self.random_type(depth - 1, false),
            ),
        }
    }

    /// A record type with the fields given and up to `count` more.
    fn record_type(
        &mut self,
        count: usize,
        depth: usize,
        showable: bool,
        fields: Vec<(&'static str, Type)>,
    ) -> Type {
        let fields = (0..count).fold(fields, |fields, _| {
            let label = *self.choices.pick(&LABELS);
            if fields.iter().any(|(existing, _)| *existing == label) {
                fields
            } else {
                let field = self.random_type(depth, showable);
                fields.into_iter().chain([(label, field)]).collect()
            }
        });
        Type::record(fields)
    }

    /// The type of a function's result: mostly showable, sometimes a function.
    fn result_type(&mut self) -> Type {
        let showable = !self.choices.chance(1, 6);
        self.random_type(2, showable)
    }

    fn parameter_types(&mut self, count: usize) -> Vec<Type> {
        (0..count).map(|_| self.random_type(1, false)).collect()
    }

    /// An expression of the type.
    fn expression(&mut self, scope: &Scope, target: &Type, depth: usize) -> String {
        self.charge(1);
        if depth == 0 || !self.affordable(2) {
            return self.leaf(scope, target);
        }
        let candidates = self.candidates(scope, target);
        let scalar = matches!(target, Type::Integer | Type::Float | Type::String);
        // Aborts are rare, since one anywhere in `main` hides the rest of the program
        let weights = [
            12,
            if candidates.is_empty() { 0 } else { 24 },
            12,
            if scalar { 16 } else { 0 },
            8,
            8,
            4,
            usize::from(self.features.aborts),
            4,
        ];
        match self.choices.weighted(&weights) {
            0 => self.leaf(scope, target),
            1 => self.application(scope, depth, candidates),
            2 => self.construction(scope, target, depth),
            3 => self.primitive(scope, target, depth),
            4 => self.block(scope, target, depth),
            5 => self.matching(scope, target, depth),
            6 => self.projection(scope, target, depth),
            7 => self.abort(scope, depth),
            _ => format!(
                "(%annotate {} {})",
                self.expression(scope, target, depth - 1),
                target.spelling()
            ),
        }
    }

    /// An expression of the type without nested work: a variable or a small constant.
    fn leaf(&mut self, scope: &Scope, target: &Type) -> String {
        let variables = scope
            .all()
            .filter(|binding| binding.value_type == *target && binding.lazy.is_empty())
            .filter(|binding| binding.cost <= VALUE_COST)
            .map(|binding| binding.name.clone())
            .collect::<Vec<_>>();
        if !variables.is_empty() && self.choices.chance(1, 2) {
            return self.choices.pick(&variables).clone();
        }
        match target {
            Type::Integer => self.integer_literal(),
            Type::Float => self.float_constant(),
            Type::String => self.string_literal(),
            Type::List(element) => {
                if self.choices.chance(1, 3) {
                    format!("(%list {})", self.leaf(scope, element))
                } else {
                    "%nil".to_owned()
                }
            }
            Type::Option(element) => {
                if self.choices.chance(1, 2) {
                    format!("(Some {})", self.leaf(scope, element))
                } else {
                    "None".to_owned()
                }
            }
            Type::Shape => match self.choices.below(4) {
                0 => "Dot".to_owned(),
                1 => format!("(Circle {})", self.integer_literal()),
                2 => format!(
                    "(Labeled {} {})",
                    self.string_literal(),
                    self.integer_literal()
                ),
                _ => format!(
                    "(Point {} {})",
                    self.float_constant(),
                    self.float_constant()
                ),
            },
            Type::Tree => {
                if self.choices.chance(1, 3) {
                    format!("(Node Leaf {} Leaf)", self.integer_literal())
                } else {
                    "Leaf".to_owned()
                }
            }
            Type::Rose => format!("(Bloom {} Empty)", self.integer_literal()),
            Type::Forest => "Empty".to_owned(),
            Type::Delayed => {
                if self.choices.chance(1, 2) {
                    format!("(Ready {})", self.integer_literal())
                } else {
                    format!(
                        "(Waiting {} {})",
                        self.string_literal(),
                        self.integer_literal()
                    )
                }
            }
            Type::Record(fields) => format!(
                "(%record{})",
                fields
                    .iter()
                    .map(|(label, field)| format!(" ({label} {})", self.leaf(scope, field)))
                    .collect::<String>()
            ),
            Type::Function(_, _) => self.lambda(scope, target, 0),
        }
    }

    /// The uses of bindings in scope, and of the constructors of the type wanted, that give a
    /// value of that type.
    fn candidates(&self, scope: &Scope, target: &Type) -> Vec<Candidate> {
        let (_, result) = target.parameters();
        let constructors = result
            .constructors()
            .iter()
            .map(|constructor| Binding::constructor(constructor, &result))
            .collect::<Vec<_>>();
        scope
            .all()
            .chain(&constructors)
            .flat_map(|binding| {
                let (parameters, _) = binding.value_type.parameters();
                (binding.minimum_arguments()..=parameters.len())
                    .filter(|count| binding.value_type.after(*count) == Some(target))
                    .filter(|count| {
                        let complete = *count == parameters.len();
                        (complete || binding.cost <= VALUE_COST)
                            && self.affordable(if complete { binding.cost } else { 1 })
                    })
                    .map(|arguments| Candidate {
                        binding: binding.clone(),
                        arguments,
                    })
                    .collect::<Vec<_>>()
            })
            .collect()
    }

    /// A use of one of the candidates, with as many arguments as it takes.
    fn application(&mut self, scope: &Scope, depth: usize, candidates: Vec<Candidate>) -> String {
        let index = self.choices.below(candidates.len());
        let Candidate { binding, arguments } = candidates
            .into_iter()
            .nth(index)
            .expect("the index is in range");
        let (parameters, _) = binding.value_type.parameters();
        let complete = arguments == parameters.len();
        self.charge(if complete { binding.cost } else { 1 });
        if arguments == 0 {
            return binding.name;
        }
        let lazy = (0..arguments)
            .map(|index| binding.lazy.get(index).copied().unwrap_or(false))
            .collect::<Vec<_>>();
        let rendered = self.arguments(
            scope,
            &parameters[..arguments],
            &lazy,
            depth - 1,
            binding.combining,
            !complete,
        );
        format!("({} {})", binding.name, rendered.join(" "))
    }

    /// Arguments of the parameter types.  When the function combines its arguments, at most one
    /// argument that holds a structure is open, and none is for a partial application, whose
    /// remaining arguments could be open later.
    fn arguments(
        &mut self,
        scope: &Scope,
        parameters: &[Type],
        lazy: &[bool],
        depth: usize,
        combining: bool,
        partial: bool,
    ) -> Vec<String> {
        let structured = parameters
            .iter()
            .enumerate()
            .filter(|(_, parameter)| parameter.contains_structure())
            .map(|(index, _)| index)
            .collect::<Vec<_>>();
        let open = if structured.is_empty() || partial {
            None
        } else {
            Some(*self.choices.pick(&structured))
        };
        parameters
            .iter()
            .zip(lazy)
            .enumerate()
            .map(|(index, (parameter, lazy))| {
                let restricted = combining && structured.contains(&index) && open != Some(index);
                let argument_scope = if restricted {
                    scope.closed()
                } else {
                    scope.clone()
                };
                if *lazy {
                    self.lazy_argument(&argument_scope, parameter, depth)
                } else {
                    self.expression(&argument_scope, parameter, depth)
                }
            })
            .collect()
    }

    /// An argument for a lazy parameter: often one that would abort if it were forced, or a
    /// lazy parameter of the enclosing function, passed on as it is.
    fn lazy_argument(&mut self, scope: &Scope, target: &Type, depth: usize) -> String {
        let thunks = scope
            .locals
            .iter()
            .filter(|binding| binding.thunk && binding.value_type == *target)
            .map(|binding| binding.name.clone())
            .collect::<Vec<_>>();
        let weights = [
            3,
            if thunks.is_empty() { 0 } else { 1 },
            if self.features.aborts { 2 } else { 0 },
        ];
        match self.choices.weighted(&weights) {
            0 => self.expression(scope, target, depth),
            1 => self.choices.pick(&thunks).clone(),
            _ => self.abort(scope, depth),
        }
    }

    /// A value built directly: a constructor, a list, a record or a lambda.
    fn construction(&mut self, scope: &Scope, target: &Type, depth: usize) -> String {
        match target {
            Type::Integer => self.integer_literal(),
            Type::Float => self.float_constant(),
            Type::String => self.string_literal(),
            Type::List(element) => match self.choices.below(3) {
                0 => "%nil".to_owned(),
                1 => format!(
                    "(%cons {} {})",
                    self.expression(scope, element, depth - 1),
                    self.expression(scope, target, depth - 1)
                ),
                _ => {
                    let count = 1 + self.choices.below(3);
                    let elements = (0..count)
                        .map(|_| self.expression(scope, element, depth - 1))
                        .collect::<Vec<_>>();
                    format!("(%list {})", elements.join(" "))
                }
            },
            Type::Record(fields) => {
                if !fields.is_empty() && self.choices.chance(1, 3) {
                    let record = self.expression(scope, target, depth - 1);
                    let count = 1 + self.choices.below(fields.len());
                    let first = self.choices.below(fields.len());
                    let updates = (0..count)
                        .map(|offset| &fields[(first + offset) % fields.len()])
                        .map(|(label, field)| {
                            format!(" ({label} {})", self.expression(scope, field, depth - 1))
                        })
                        .collect::<String>();
                    format!("(%update {record}{updates})")
                } else {
                    let values = fields
                        .iter()
                        .map(|(label, field)| {
                            format!(" ({label} {})", self.expression(scope, field, depth - 1))
                        })
                        .collect::<String>();
                    format!("(%record{values})")
                }
            }
            Type::Function(_, _) => self.lambda(scope, target, depth - 1),
            _ => {
                let constructors = target.constructors();
                let constructor = self.choices.pick(&constructors).clone();
                if constructor.fields.is_empty() {
                    constructor.name.to_owned()
                } else {
                    let lazy = (0..constructor.fields.len())
                        .map(|index| constructor.is_lazy(index))
                        .collect::<Vec<_>>();
                    let fields = self.arguments(
                        scope,
                        &constructor.fields,
                        &lazy,
                        depth - 1,
                        constructor.combining,
                        false,
                    );
                    format!("({} {})", constructor.name, fields.join(" "))
                }
            }
        }
    }

    /// A lambda of the function type, taking some of its parameters and returning a function
    /// for the rest.  Its body costs at most `VALUE_COST`.
    fn lambda(&mut self, scope: &Scope, target: &Type, depth: usize) -> String {
        let (parameters, result) = target.parameters();
        let arity = 1 + self.choices.below(parameters.len());
        let body = Type::curried(&parameters[arity..], result);
        let lazy = vec![false; arity];
        let (clauses, _) = self.within(VALUE_COST, |generator| {
            generator.clauses(
                scope,
                &parameters[..arity],
                &lazy,
                Body::Expression(&body),
                depth,
            )
        });
        format!("(%lambda {clauses})")
    }

    /// A primitive operation that gives an integer, a float or a string.
    fn primitive(&mut self, scope: &Scope, target: &Type, depth: usize) -> String {
        let below = depth - 1;
        let integer = Type::Integer;
        let string = Type::String;
        if *target == Type::Float {
            return self.float_operation(scope, below, false);
        }
        if *target == Type::String {
            return match self.choices.weighted(&[3, 2, 2, 2, 2]) {
                0 => {
                    let open = self.expression(scope, &string, below);
                    let closed = self.expression(&scope.closed(), &string, below);
                    if self.choices.chance(1, 2) {
                        format!("(%string.append {open} {closed})")
                    } else {
                        format!("(%string.append {closed} {open})")
                    }
                }
                1 => format!(
                    "(%integer.toString {})",
                    self.expression(scope, &integer, below)
                ),
                2 => {
                    let shown = self.random_type(1, true);
                    let operand_scope = if shown.contains_string() {
                        scope.closed()
                    } else {
                        scope.clone()
                    };
                    format!(
                        "(%show (%annotate {} {}))",
                        self.expression(&operand_scope, &shown, below),
                        shown.spelling()
                    )
                }
                3 => self.slice(scope, below),
                _ => self.float_text(scope, below),
            };
        }
        match self.choices.weighted(&[3, 2, 2, 2, 1, 2, 2, 2]) {
            0 => format!(
                "(%integer.add {} {})",
                self.expression(scope, &integer, below),
                self.expression(scope, &integer, below)
            ),
            1 => format!(
                "(%integer.subtract {} {})",
                self.expression(scope, &integer, below),
                self.expression(scope, &integer, below)
            ),
            2 => format!(
                "(%integer.multiply {} {})",
                self.expression(scope, &integer, below),
                self.expression(&scope.closed(), &integer, below)
            ),
            3 => {
                let operation = if self.choices.chance(1, 2) {
                    "%integer.divide"
                } else {
                    "%integer.remainder"
                };
                let dividend = self.expression(scope, &integer, below);
                let divisor = if self.features.aborts {
                    self.expression(scope, &integer, below)
                } else {
                    (1 + self.choices.below(9)).to_string()
                };
                format!("({operation} {dividend} {divisor})")
            }
            4 => format!(
                "(%string.length {})",
                self.expression(scope, &string, below)
            ),
            5 => self.truncation(scope, below),
            _ => {
                let operation = if self.choices.chance(1, 2) {
                    "%compare"
                } else {
                    "%equal"
                };
                let compared = self.random_type(1, true);
                // Equality does not show a NaN's sign, so its floats may be NaNs
                let operand = |generator: &mut Self| {
                    if operation == "%equal" && compared == Type::Float {
                        generator.any_float(scope, below)
                    } else {
                        generator.expression(scope, &compared, below)
                    }
                };
                format!(
                    "({operation} (%annotate {} {}) {})",
                    operand(self),
                    compared.spelling(),
                    operand(self)
                )
            }
        }
    }

    /// A float operation whose operands are expressions of depth `depth`.  One that can give a
    /// NaN passes its result through `numberOrZero`, unless `raw` says that it may be a NaN,
    /// and then its operands may be NaNs too.  Arithmetic has an expression on both sides, or a
    /// finite constant other than zero on one, which keeps a NaN from arising.
    fn float_operation(&mut self, scope: &Scope, depth: usize, raw: bool) -> String {
        self.charge(1);
        let operand = |generator: &mut Self| {
            if raw {
                generator.any_float(scope, depth)
            } else {
                generator.expression(scope, &Type::Float, depth)
            }
        };
        let checked = |generator: &mut Self, operation: String| {
            if raw {
                operation
            } else {
                generator.charge(1);
                generator.helper(Helper::NumberOrZero, operation)
            }
        };
        let operations = [
            "%float.add",
            "%float.subtract",
            "%float.multiply",
            "%float.divide",
        ];
        match self.choices.weighted(&[2, 4, 4, 3, 3, 2]) {
            0 => format!(
                "(%float.fromInteger {})",
                self.expression(scope, &Type::Integer, depth)
            ),
            index @ 1..=4 => {
                let operation = operations[index - 1];
                match self.choices.below(3) {
                    0 => {
                        let left = operand(self);
                        let right = operand(self);
                        checked(self, format!("({operation} {left} {right})"))
                    }
                    1 => {
                        let constant = self.nonzero_float();
                        format!("({operation} {constant} {})", operand(self))
                    }
                    _ => {
                        let left = operand(self);
                        format!("({operation} {left} {})", self.nonzero_float())
                    }
                }
            }
            _ => {
                if self.choices.chance(1, 3) {
                    format!("(%float.squareRoot {})", self.positive_float())
                } else {
                    let root = format!("(%float.squareRoot {})", operand(self));
                    checked(self, root)
                }
            }
        }
    }

    /// A float that may be a NaN, for an operand of a primitive whose result does not show a
    /// NaN's sign.
    fn any_float(&mut self, scope: &Scope, depth: usize) -> String {
        // Operation needs depth left for its operands
        let operation_weight = if depth > 0 { 3 } else { 0 };
        match self.choices.weighted(&[4, operation_weight, 2]) {
            0 => self.expression(scope, &Type::Float, depth),
            1 => self.float_operation(scope, depth - 1, true),
            _ => self.choices.pick(&NOT_NUMBERS).to_string(),
        }
    }

    /// A float as text, by `%float.toString` or by `%show` of a list of floats, which shows no
    /// NaN's sign, so the floats may be NaNs.
    fn float_text(&mut self, scope: &Scope, depth: usize) -> String {
        if self.choices.chance(1, 3) {
            let count = 1 + self.choices.below(3);
            let elements = (0..count)
                .map(|_| self.any_float(scope, depth))
                .collect::<Vec<_>>();
            format!(
                "(%show (%annotate (%list {}) (%list %float)))",
                elements.join(" ")
            )
        } else {
            format!("(%float.toString {})", self.any_float(scope, depth))
        }
    }

    /// The integer part of a float.  With aborts on, the float may be an infinity or a NaN,
    /// which aborts with the same message in every implementation; otherwise, and mostly even
    /// then, `finiteOrZero` turns those into zero.
    fn truncation(&mut self, scope: &Scope, depth: usize) -> String {
        let float = self.any_float(scope, depth);
        let checked = if self.features.aborts && self.choices.chance(1, 3) {
            float
        } else {
            self.charge(1);
            self.helper(Helper::FiniteOrZero, float)
        };
        format!("(%float.truncate {checked})")
    }

    /// A slice of a string.  With aborts on, the bounds may lie outside it; otherwise the slice
    /// is the whole string.
    fn slice(&mut self, scope: &Scope, depth: usize) -> String {
        let text = self.expression(scope, &Type::String, depth);
        let name = self.fresh("text");
        let (start, end) = if self.features.aborts && self.choices.chance(1, 2) {
            let start = self.choices.below(4).to_string();
            let end = if self.choices.chance(1, 2) {
                format!("(%string.length {name})")
            } else {
                self.choices.below(6).to_string()
            };
            (start, end)
        } else {
            ("0".to_owned(), format!("(%string.length {name})"))
        };
        format!("(%let ((%define {name} {text})) (%string.slice {name} {start} {end}))")
    }

    /// An abort, with a message that is a literal or computed.
    fn abort(&mut self, scope: &Scope, depth: usize) -> String {
        let label = self.fresh("stop ");
        if depth > 1 && self.choices.chance(1, 3) {
            format!(
                "(%abort (%string.append \"{label} \" {}))",
                self.expression(&scope.closed(), &Type::String, depth - 1)
            )
        } else {
            format!("(%abort \"{label}\")")
        }
    }

    /// A field of a record, preferring records in local variables.
    fn projection(&mut self, scope: &Scope, target: &Type, depth: usize) -> String {
        let records = scope
            .locals
            .iter()
            .filter_map(|binding| match &binding.value_type {
                Type::Record(fields) => fields
                    .iter()
                    .find(|(_, field)| field == target)
                    .map(|(label, _)| (binding.name.clone(), *label)),
                _ => None,
            })
            .collect::<Vec<_>>();
        if !records.is_empty() && self.choices.chance(2, 3) {
            let (record, label) = self.choices.pick(&records).clone();
            return format!("(%field {record} {label})");
        }
        let label = *self.choices.pick(&LABELS);
        let count = self.choices.below(3);
        let record = self.record_type(count, 1, false, vec![(label, target.clone())]);
        format!(
            "(%field {} {label})",
            self.expression(scope, &record, depth - 1)
        )
    }

    /// A block of local definitions and a body.
    fn block(&mut self, scope: &Scope, target: &Type, depth: usize) -> String {
        let count = 1 + self.choices.below(2);
        let (fragments, inner) =
            (0..count).fold((Vec::new(), scope.clone()), |(fragments, inner), _| {
                let definitions = self.local(&inner, depth - 1);
                (
                    fragments.into_iter().chain(definitions.fragments).collect(),
                    inner.with(definitions.bindings),
                )
            });
        let body = self.expression(&inner, target, depth - 1);
        format!("(%let ({}) {body})", fragments.join(" "))
    }

    /// A local value, a local function, which may capture the variables in scope, or a partial
    /// application of a function with lazy parameters.
    fn local(&mut self, scope: &Scope, depth: usize) -> Definitions {
        let laziness = usize::from(self.features.laziness);
        let weights = [4, 2, 2, laziness, 2 * laziness];
        match self.choices.weighted(&weights) {
            0 => self.local_value(scope, depth),
            1 => self.simple_function(scope, "local", VALUE_COST, false, depth.min(2)),
            2 => {
                let recursion =
                    *self
                        .choices
                        .pick(&[Recursion::Count, Recursion::List, Recursion::Tree]);
                let size = if matches!(recursion, Recursion::Count) {
                    1 + self.choices.below(2)
                } else {
                    1
                };
                self.recursive(scope, "local", VALUE_COST, recursion, size, depth.min(2))
            }
            3 => self.simple_function(scope, "local", VALUE_COST, true, depth.min(2)),
            _ => self.lazy_partial(scope, depth),
        }
    }

    fn local_value(&mut self, scope: &Scope, depth: usize) -> Definitions {
        let name = self.fresh("value");
        let value_type = self.random_type(1, false);
        let value = self.expression(scope, &value_type, depth);
        Definitions {
            fragments: vec![format!("(%define {name} {value})")],
            bindings: vec![Binding::value(name, value_type)],
        }
    }

    /// A partial application of a function with lazy parameters, or of the constructor with a
    /// lazy field, that leaves out a lazy argument, bound to a name that keeps the lazy
    /// parameters left.  A call that names it later delays those arguments, as a call of the
    /// function would.
    fn lazy_partial(&mut self, scope: &Scope, depth: usize) -> Definitions {
        let partials_of = |binding: &Binding| {
            (1..binding.minimum_arguments())
                .map(|count| (binding.clone(), count))
                .collect::<Vec<_>>()
        };
        let functions = scope.all().flat_map(partials_of).collect::<Vec<_>>();
        // Constructor is always there, so it comes only now and then when a function is too
        let constructor = partials_of(&Binding::constructor(
            &Type::Delayed.constructors()[1],
            &Type::Delayed,
        ));
        let partials = if functions.is_empty() || self.choices.chance(1, 4) {
            functions.into_iter().chain(constructor).collect()
        } else {
            functions
        };
        let (binding, count) = self.choices.pick(&partials).clone();
        self.charge(1);
        let (parameters, _) = binding.value_type.parameters();
        let arguments = self.arguments(
            scope,
            &parameters[..count],
            &binding.lazy[..count],
            depth,
            binding.combining,
            true,
        );
        let name = self.fresh("partial");
        let value_type = binding
            .value_type
            .after(count)
            .expect("the function takes more arguments")
            .clone();
        Definitions {
            fragments: vec![format!(
                "(%define {name} ({} {}))",
                binding.name,
                arguments.join(" ")
            )],
            bindings: vec![Binding {
                name,
                value_type,
                lazy: binding.lazy[count..].to_vec(),
                cost: binding.cost,
                thunk: false,
                combining: binding.combining,
            }],
        }
    }

    /// A match: a lambda applied to the value it tests.
    fn matching(&mut self, scope: &Scope, target: &Type, depth: usize) -> String {
        let locals = scope
            .locals
            .iter()
            .filter(|binding| binding.lazy.is_empty())
            .map(|binding| binding.value_type.clone())
            .collect::<Vec<_>>();
        let subject_type = if !locals.is_empty() && self.choices.chance(1, 2) {
            self.choices.pick(&locals).clone()
        } else {
            self.random_type(1, false)
        };
        let subject = self.expression(scope, &subject_type, depth - 1);
        let clauses = self.clauses(
            scope,
            &[subject_type],
            &[false],
            Body::Expression(target),
            depth - 1,
        );
        format!("((%lambda {clauses}) {subject})")
    }

    /// The clauses of a lambda with parameters of the column types.  The first column is
    /// matched against patterns, unless it is lazy, and the others are variables.
    fn clauses(
        &mut self,
        scope: &Scope,
        columns: &[Type],
        lazy: &[bool],
        body: Body,
        depth: usize,
    ) -> String {
        let plans = if lazy[0] {
            let name = self.fresh("x");
            vec![Plan::new(
                name.clone(),
                vec![Binding::value(name, columns[0].clone()).into_thunk()],
            )]
        } else {
            self.patterns(&columns[0])
        };
        plans
            .into_iter()
            .map(|plan| self.clause(scope, plan, &columns[1..], &lazy[1..], body, depth))
            .collect::<Vec<_>>()
            .join(" ")
    }

    /// One clause: the planned pattern, variables for the other columns, a guard if planned,
    /// and a body.
    fn clause(
        &mut self,
        scope: &Scope,
        plan: Plan,
        columns: &[Type],
        lazy: &[bool],
        body: Body,
        depth: usize,
    ) -> String {
        let others = columns
            .iter()
            .zip(lazy)
            .map(|(column, lazy)| self.variable(column, *lazy))
            .collect::<Vec<_>>();
        let patterns = std::iter::once(plan.pattern.clone())
            .chain(others.iter().map(|(pattern, _)| pattern.clone()))
            .collect::<Vec<_>>()
            .join(" ");
        let clause_scope = scope.with(
            plan.bindings
                .into_iter()
                .chain(others.into_iter().filter_map(|(_, binding)| binding)),
        );
        let (guard, body_scope) = if plan.guarded {
            let (guard, bindings) = self.guard(&clause_scope, depth.min(2));
            (format!(" {guard}"), clause_scope.with(bindings))
        } else {
            (String::new(), clause_scope)
        };
        let body = match body {
            Body::Expression(body) => self.expression(&body_scope, body, depth),
            Body::Lambda {
                parameters,
                lazy,
                result,
            } => self.nested_lambda(&body_scope, parameters, lazy, result, depth),
        };
        format!("(%clause ({patterns}){guard} {body})")
    }

    /// A variable pattern, or sometimes a wildcard, with the binding it makes.
    fn variable(&mut self, column: &Type, lazy: bool) -> (String, Option<Binding>) {
        if self.choices.chance(1, 6) {
            ("_".to_owned(), None)
        } else {
            let name = self.fresh("x");
            let binding = Binding::value(name.clone(), column.clone());
            let binding = if lazy { binding.into_thunk() } else { binding };
            (name, Some(binding))
        }
    }

    /// A guard: an integer test against a literal, or an option matched against `Some`, which
    /// binds a variable for the body.
    fn guard(&mut self, scope: &Scope, depth: usize) -> (String, Vec<Binding>) {
        match self.choices.weighted(&[3, 2, 1]) {
            0 => {
                let left = self.expression(scope, &Type::Integer, depth);
                let right = self.expression(scope, &Type::Integer, depth);
                let expected = self.choices.pick(&["0", "1"]);
                (
                    format!("(%when (%compare {left} {right}) {expected})"),
                    Vec::new(),
                )
            }
            1 => {
                let element = self.random_type(1, false);
                let option = self.expression(scope, &Type::option(element.clone()), depth);
                let name = self.fresh("x");
                (
                    format!("(%when {option} (Some {name}))"),
                    vec![Binding::value(name, element)],
                )
            }
            _ => {
                let value = self.expression(scope, &Type::Integer, depth);
                let literal = self.integer_literal();
                (format!("(%when {value} {literal})"), Vec::new())
            }
        }
    }

    /// Patterns for the clauses of a match on a value of the type.  They cover every value, and
    /// none of them is redundant: refined patterns and guarded ones come before the general
    /// pattern of their constructor, literals are distinct, and a final catch-all comes only
    /// when some constructor has no general pattern.
    fn patterns(&mut self, subject: &Type) -> Vec<Plan> {
        let constructors = subject.constructors();
        let plans = if !constructors.is_empty() {
            self.constructor_patterns(subject, &constructors)
        } else {
            match subject {
                Type::Integer => self.literal_patterns(subject, Self::integer_literal),
                Type::String => self.literal_patterns(subject, Self::string_literal),
                _ => self.catch_all(subject),
            }
        };
        plans
            .into_iter()
            .map(|plan| self.maybe_as(subject, plan))
            .collect()
    }

    /// Wraps a pattern in `%as` now and then, binding the whole value.
    fn maybe_as(&mut self, subject: &Type, plan: Plan) -> Plan {
        if plan.pattern.starts_with('(') && self.choices.chance(1, 6) {
            let name = self.fresh("whole");
            Plan {
                pattern: format!("(%as {name} {})", plan.pattern),
                bindings: plan
                    .bindings
                    .into_iter()
                    .chain([Binding::value(name, subject.clone())])
                    .collect(),
                guarded: plan.guarded,
            }
        } else {
            plan
        }
    }

    /// Guarded variable patterns, then a variable or wildcard that catches every value.
    fn catch_all(&mut self, subject: &Type) -> Vec<Plan> {
        let guarded = self.choices.below(2);
        (0..=guarded)
            .map(|index| {
                let (pattern, binding) = self.variable(subject, false);
                let plan = Plan::new(pattern, binding.into_iter().collect());
                if index < guarded {
                    plan.guarded()
                } else {
                    plan
                }
            })
            .collect()
    }

    /// Distinct literals, sometimes two to an or-pattern and sometimes guarded, then the
    /// catch-all.
    fn literal_patterns(&mut self, subject: &Type, literal: fn(&mut Self) -> String) -> Vec<Plan> {
        let count = self.choices.below(4);
        let literals = self.distinct_literals(count, literal);
        let refined = literals
            .chunks(2)
            .flat_map(|chunk| {
                if chunk.len() == 2 && self.choices.chance(1, 3) {
                    vec![Plan::new(
                        format!("(%or {} {})", chunk[0], chunk[1]),
                        Vec::new(),
                    )]
                } else {
                    chunk
                        .iter()
                        .map(|literal| Plan::new(literal.clone(), Vec::new()))
                        .collect()
                }
            })
            .collect::<Vec<_>>()
            .into_iter()
            .map(|plan| {
                if self.choices.chance(1, 4) {
                    plan.guarded()
                } else {
                    plan
                }
            })
            .collect::<Vec<_>>();
        refined.into_iter().chain(self.catch_all(subject)).collect()
    }

    /// Patterns for a type with constructors.  Each constructor that is covered gets refined
    /// patterns, a guarded one, and its general pattern, or shares an or-pattern of wildcards
    /// with the next one.
    fn constructor_patterns(&mut self, subject: &Type, constructors: &[Constructor]) -> Vec<Plan> {
        let covered = constructors
            .iter()
            .map(|_| !self.choices.chance(1, 4))
            .collect::<Vec<_>>();
        let (plans, pending) = constructors.iter().zip(&covered).fold(
            (Vec::new(), None::<String>),
            |(plans, pending), (constructor, covered)| {
                if !covered {
                    let flushed = pending.map(|pattern| Plan::new(pattern, Vec::new()));
                    return (plans.into_iter().chain(flushed).collect(), None);
                }
                let wildcards = Self::constructor_pattern(
                    constructor.name,
                    constructor.fields.iter().map(|_| "_".to_owned()).collect(),
                );
                if let Some(previous) = pending {
                    let merged = Plan::new(format!("(%or {previous} {wildcards})"), Vec::new());
                    return (plans.into_iter().chain([merged]).collect(), None);
                }
                let refined = self.refined_patterns(constructor);
                let guarded = (!constructor.fields.is_empty() && self.choices.chance(1, 3))
                    .then(|| self.general_pattern(constructor).guarded());
                if self.choices.chance(1, 4) && refined.is_empty() && guarded.is_none() {
                    return (plans, Some(wildcards));
                }
                let general = self.general_pattern(constructor);
                (
                    plans
                        .into_iter()
                        .chain(refined)
                        .chain(guarded)
                        .chain([general])
                        .collect(),
                    None,
                )
            },
        );
        let plans = plans
            .into_iter()
            .chain(pending.map(|pattern| Plan::new(pattern, Vec::new())))
            .collect::<Vec<_>>();
        if covered.iter().all(|covered| *covered) {
            plans
        } else {
            plans.into_iter().chain(self.catch_all(subject)).collect()
        }
    }

    fn constructor_pattern(name: &str, fields: Vec<String>) -> String {
        if fields.is_empty() {
            name.to_owned()
        } else {
            format!("({name} {})", fields.join(" "))
        }
    }

    /// The constructor with a variable or a wildcard for each field.  A lazy field's variable
    /// holds a thunk.
    fn general_pattern(&mut self, constructor: &Constructor) -> Plan {
        let fields = constructor
            .fields
            .iter()
            .enumerate()
            .map(|(index, field)| self.variable(field, constructor.is_lazy(index)))
            .collect::<Vec<_>>();
        Plan::new(
            Self::constructor_pattern(
                constructor.name,
                fields.iter().map(|(pattern, _)| pattern.clone()).collect(),
            ),
            fields
                .into_iter()
                .filter_map(|(_, binding)| binding)
                .collect(),
        )
    }

    /// Patterns more specific than the general one, which all fix the same field: to distinct
    /// literals, or to constructors of the field's type, never all of them.  A lazy field is
    /// never fixed, since matching it would force it.
    fn refined_patterns(&mut self, constructor: &Constructor) -> Vec<Plan> {
        let count = self.choices.below(3);
        let Some(position) = constructor
            .fields
            .iter()
            .enumerate()
            .position(|(index, field)| {
                !constructor.is_lazy(index)
                    && (matches!(field, Type::Integer | Type::String)
                        || field.constructors().len() > 1)
            })
        else {
            return Vec::new();
        };
        let field = &constructor.fields[position];
        let fixed = match field {
            Type::Integer => self.distinct_literals(count, Self::integer_literal),
            Type::String => self.distinct_literals(count, Self::string_literal),
            _ => {
                let inner = field.constructors();
                let first = self.choices.below(inner.len());
                (0..count.min(inner.len() - 1))
                    .map(|offset| &inner[(first + offset) % inner.len()])
                    .map(|inner| {
                        Self::constructor_pattern(
                            inner.name,
                            inner.fields.iter().map(|_| "_".to_owned()).collect(),
                        )
                    })
                    .collect()
            }
        };
        fixed
            .into_iter()
            .map(|fixed| {
                let fields = constructor
                    .fields
                    .iter()
                    .enumerate()
                    .map(|(index, field)| {
                        if index == position {
                            (fixed.clone(), None)
                        } else {
                            self.variable(field, constructor.is_lazy(index))
                        }
                    })
                    .collect::<Vec<_>>();
                let plan = Plan::new(
                    Self::constructor_pattern(
                        constructor.name,
                        fields.iter().map(|(pattern, _)| pattern.clone()).collect(),
                    ),
                    fields
                        .into_iter()
                        .filter_map(|(_, binding)| binding)
                        .collect(),
                );
                if self.choices.chance(1, 4) {
                    plan.guarded()
                } else {
                    plan
                }
            })
            .collect()
    }

    /// A top-level definition: a function, a recursive group, a constant, or a partial
    /// application of a function with lazy parameters.
    fn top_level(&mut self, scope: &Scope) -> Definitions {
        let laziness = usize::from(self.features.laziness);
        let weights = [3, 3, 2, 2, 1, 1, 3 * laziness, 1, 2 * laziness];
        match self.choices.weighted(&weights) {
            0 => self.simple_function(scope, "function", FUNCTION_BUDGET, false, 3),
            1 => {
                let size = 1 + self.choices.below(3);
                self.recursive(scope, "count", FUNCTION_BUDGET, Recursion::Count, size, 3)
            }
            2 => self.recursive(scope, "walk", FUNCTION_BUDGET, Recursion::List, 1, 3),
            3 => self.recursive(scope, "climb", FUNCTION_BUDGET, Recursion::Tree, 1, 3),
            4 => self.forest(scope, FUNCTION_BUDGET, 3),
            5 => self.recursive(scope, "count", FUNCTION_BUDGET, Recursion::Count, 2, 3),
            6 => self.simple_function(scope, "lazy", FUNCTION_BUDGET, true, 3),
            8 => {
                self.within(MAIN_BUDGET / 4, |generator| {
                    generator.lazy_partial(scope, 3)
                })
                .0
            }
            _ => self.constant(scope),
        }
    }

    fn constant(&mut self, scope: &Scope) -> Definitions {
        let name = self.fresh("constant");
        let value_type = self.random_type(2, false);
        let (value, _) = self.within(MAIN_BUDGET / 4, |generator| {
            generator.expression(scope, &value_type, 3)
        });
        Definitions {
            fragments: vec![format!("(%define {name} {value})")],
            bindings: vec![Binding::value(name, value_type)],
        }
    }

    /// The kernel spelling of a function type whose lazy parameters are marked.
    fn signature(parameters: &[Type], lazy: &[bool], result: &Type) -> String {
        parameters
            .iter()
            .zip(lazy)
            .rev()
            .fold(result.spelling(), |result, (parameter, lazy)| {
                let parameter = if *lazy {
                    format!("(%lazy {})", parameter.spelling())
                } else {
                    parameter.spelling()
                };
                format!("(%arrow {parameter} {result})")
            })
    }

    /// A function that does not recurse, taking its parameters in one lambda or in nested
    /// ones.  A lazy function has a signature with at least one `%lazy` parameter.
    fn simple_function(
        &mut self,
        scope: &Scope,
        stem: &str,
        budget: u64,
        lazy: bool,
        depth: usize,
    ) -> Definitions {
        let name = self.fresh(stem);
        let count = 1 + self.choices.below(3);
        let parameters = self.parameter_types(count);
        let result = self.result_type();
        let laziness = if lazy {
            let marked = parameters
                .iter()
                .map(|_| self.choices.chance(1, 2))
                .collect::<Vec<_>>();
            let forced = self.choices.below(count);
            marked
                .into_iter()
                .enumerate()
                .map(|(index, marked)| marked || index == forced)
                .collect::<Vec<_>>()
        } else {
            vec![false; count]
        };
        let (lambda, spent) = self.within(budget, |generator| {
            generator.nested_lambda(scope, &parameters, &laziness, &result, depth)
        });
        let signature = (lazy || self.choices.chance(1, 4)).then(|| {
            format!(
                "(%signature {name} {})",
                Self::signature(&parameters, &laziness, &result)
            )
        });
        let binding =
            Binding::function(name.clone(), Type::curried(&parameters, result), spent + 1);
        let binding = if lazy {
            binding.with_lazy(laziness)
        } else {
            binding
        };
        Definitions {
            fragments: signature
                .into_iter()
                .chain([format!("(%define {name} {lambda})")])
                .collect(),
            bindings: vec![binding],
        }
    }

    /// A lambda that takes some of the parameters and returns a function for the rest.  When a
    /// parameter left is lazy, the function it returns is a nested lambda too, which takes the
    /// lazy parameters as the signature gives them.
    fn nested_lambda(
        &mut self,
        scope: &Scope,
        parameters: &[Type],
        lazy: &[bool],
        result: &Type,
        depth: usize,
    ) -> String {
        let arity = 1 + self.choices.below(parameters.len());
        let rest = Type::curried(&parameters[arity..], result.clone());
        let body = if lazy[arity..].iter().any(|lazy| *lazy) {
            Body::Lambda {
                parameters: &parameters[arity..],
                lazy: &lazy[arity..],
                result,
            }
        } else {
            Body::Expression(&rest)
        };
        let clauses = self.clauses(scope, &parameters[..arity], &lazy[..arity], body, depth);
        format!("(%lambda {clauses})")
    }

    /// A group of functions that recurse on their first parameter.  Counting functions call
    /// the next function of the group, so a group of more than one is mutually recursive.
    fn recursive(
        &mut self,
        scope: &Scope,
        stem: &str,
        budget: u64,
        recursion: Recursion,
        size: usize,
        depth: usize,
    ) -> Definitions {
        let names = (0..size).map(|_| self.fresh(stem)).collect::<Vec<_>>();
        let subject = match recursion {
            Recursion::Count => Type::Integer,
            Recursion::List => Type::list(self.random_type(1, false)),
            Recursion::Tree => Type::Tree,
        };
        let extra_count = self.choices.below(3);
        let extras = self.parameter_types(extra_count);
        let result = self.result_type();
        let bound = 1 + self.choices.below(6);
        let steps = match recursion {
            Recursion::Count => bound as u64 + 2,
            _ => STRUCTURE_STEPS,
        };
        let (lambdas, spent) = self.within(budget / steps / size as u64, |generator| {
            (0..size)
                .map(|index| {
                    let next = &names[(index + 1) % size];
                    generator.recursive_lambda(
                        scope, next, recursion, bound, &subject, &extras, &result, depth,
                    )
                })
                .collect::<Vec<_>>()
        });
        let value_type = Type::curried(
            &std::iter::once(subject).chain(extras).collect::<Vec<_>>(),
            result,
        );
        let signatures = self.choices.chance(1, 4);
        Definitions {
            fragments: names
                .iter()
                .zip(lambdas)
                .flat_map(|(name, lambda)| {
                    let signature = signatures
                        .then(|| format!("(%signature {name} {})", value_type.spelling()));
                    signature
                        .into_iter()
                        .chain([format!("(%define {name} {lambda})")])
                })
                .collect(),
            bindings: names
                .iter()
                .map(|name| {
                    Binding::function(name.clone(), value_type.clone(), (spent + 1) * steps)
                })
                .collect(),
        }
    }

    /// Fresh variables for the extra parameters of a recursive function.
    fn extra_variables(&mut self, extras: &[Type]) -> Vec<(String, Option<Binding>)> {
        extras
            .iter()
            .map(|extra| self.variable(extra, false))
            .collect()
    }

    /// One clause of a recursive function, whose first pattern is given.
    fn recursive_clause(
        &mut self,
        scope: &Scope,
        first: &str,
        bindings: Vec<Binding>,
        extras: &[Type],
        guard: Guard,
        body: impl FnOnce(&mut Self, &Scope) -> String,
    ) -> String {
        let variables = self.extra_variables(extras);
        let patterns = std::iter::once(first.to_owned())
            .chain(variables.iter().map(|(pattern, _)| pattern.clone()))
            .collect::<Vec<_>>()
            .join(" ");
        let clause_scope = scope.with(
            bindings
                .into_iter()
                .chain(variables.into_iter().filter_map(|(_, binding)| binding)),
        );
        let (guard, body_scope) = match guard {
            Guard::Absent => (String::new(), clause_scope),
            Guard::Written(guard) => (format!(" {guard}"), clause_scope),
            Guard::Generated => {
                let (guard, bindings) = self.guard(&clause_scope, 1);
                (format!(" {guard}"), clause_scope.with(bindings))
            }
        };
        let body = body(self, &body_scope);
        format!("(%clause ({patterns}){guard} {body})")
    }

    /// The recursive step: a tail call, or a call whose result a block binds and uses.
    fn step(
        &mut self,
        scope: &Scope,
        calls: &[(String, String)],
        extras: &[Type],
        result: &Type,
        depth: usize,
    ) -> String {
        let rendered = calls
            .iter()
            .map(|(function, subject)| {
                let lazy = vec![false; extras.len()];
                let arguments = self.arguments(scope, extras, &lazy, depth, false, false);
                std::iter::once(function.clone())
                    .chain([subject.clone()])
                    .chain(arguments)
                    .collect::<Vec<_>>()
                    .join(" ")
            })
            .collect::<Vec<_>>();
        if rendered.len() == 1 && self.choices.chance(1, 2) {
            return format!("({})", rendered[0]);
        }
        let names = rendered
            .iter()
            .map(|_| self.fresh("result"))
            .collect::<Vec<_>>();
        let fragments = names
            .iter()
            .zip(&rendered)
            .map(|(name, call)| format!("(%define {name} ({call}))"))
            .collect::<Vec<_>>()
            .join(" ");
        let inner = scope.with(
            names
                .iter()
                .map(|name| Binding::value(name.clone(), result.clone())),
        );
        let body = self.expression(&inner, result, depth);
        format!("(%let ({fragments}) {body})")
    }

    /// The lambda of one recursive function, which calls `next` on a smaller subject.
    #[allow(clippy::too_many_arguments)]
    fn recursive_lambda(
        &mut self,
        scope: &Scope,
        next: &str,
        recursion: Recursion,
        bound: usize,
        subject: &Type,
        extras: &[Type],
        result: &Type,
        depth: usize,
    ) -> String {
        let base = |generator: &mut Self, scope: &Scope| generator.expression(scope, result, depth);
        let clauses = match recursion {
            Recursion::Count => {
                let zero = self.choices.chance(1, 2).then(|| {
                    self.recursive_clause(scope, "0", Vec::new(), extras, Guard::Absent, base)
                });
                let low = self.fresh("n");
                let low_clause = self.recursive_clause(
                    scope,
                    &low.clone(),
                    vec![Binding::value(low.clone(), Type::Integer)],
                    extras,
                    Guard::Written(format!("(%when (%compare 1 {low}) 1)")),
                    base,
                );
                let high = self.fresh("n");
                let high_clause = self.recursive_clause(
                    scope,
                    &high.clone(),
                    vec![Binding::value(high.clone(), Type::Integer)],
                    extras,
                    Guard::Written(format!("(%when (%compare {high} {bound}) 1)")),
                    base,
                );
                let counter = self.fresh("n");
                let call = (next.to_owned(), format!("(%integer.subtract {counter} 1)"));
                let step_clause = self.recursive_clause(
                    scope,
                    &counter.clone(),
                    vec![Binding::value(counter.clone(), Type::Integer)],
                    extras,
                    Guard::Absent,
                    |generator, scope| generator.step(scope, &[call], extras, result, depth),
                );
                zero.into_iter()
                    .chain([low_clause, high_clause, step_clause])
                    .collect::<Vec<_>>()
            }
            Recursion::List => {
                let element = match subject {
                    Type::List(element) => element.as_ref().clone(),
                    _ => unreachable!("list recursion is on a list"),
                };
                let empty =
                    self.recursive_clause(scope, "%nil", Vec::new(), extras, Guard::Absent, base);
                let cons = |generator: &mut Self, guarded: bool| {
                    let head = generator.fresh("head");
                    let tail = generator.fresh("tail");
                    let bindings = vec![
                        Binding::value(head.clone(), element.clone()),
                        Binding::value(tail.clone(), subject.clone()),
                    ];
                    let guard = if guarded {
                        Guard::Generated
                    } else {
                        Guard::Absent
                    };
                    let call = (next.to_owned(), tail.clone());
                    generator.recursive_clause(
                        scope,
                        &format!("(%cons {head} {tail})"),
                        bindings,
                        extras,
                        guard,
                        |generator, scope| generator.step(scope, &[call], extras, result, depth),
                    )
                };
                let guarded = self.choices.chance(1, 3).then(|| cons(self, true));
                let general = cons(self, false);
                std::iter::once(empty)
                    .chain(guarded)
                    .chain([general])
                    .collect()
            }
            Recursion::Tree => {
                let leaf =
                    self.recursive_clause(scope, "Leaf", Vec::new(), extras, Guard::Absent, base);
                let left = self.fresh("left");
                let value = self.fresh("value");
                let right = self.fresh("right");
                let bindings = vec![
                    Binding::value(left.clone(), Type::Tree),
                    Binding::value(value.clone(), Type::Integer),
                    Binding::value(right.clone(), Type::Tree),
                ];
                let calls = match self.choices.below(3) {
                    0 => vec![(next.to_owned(), left.clone())],
                    1 => vec![(next.to_owned(), right.clone())],
                    _ => vec![
                        (next.to_owned(), left.clone()),
                        (next.to_owned(), right.clone()),
                    ],
                };
                let node = self.recursive_clause(
                    scope,
                    &format!("(Node {left} {value} {right})"),
                    bindings,
                    extras,
                    Guard::Absent,
                    |generator, scope| generator.step(scope, &calls, extras, result, depth),
                );
                vec![leaf, node]
            }
        };
        format!("(%lambda {})", clauses.join(" "))
    }

    /// Two mutually recursive functions over a forest and its roses.
    fn forest(&mut self, scope: &Scope, budget: u64, depth: usize) -> Definitions {
        let forest_name = self.fresh("forest");
        let rose_name = self.fresh("rose");
        let extra_count = self.choices.below(2);
        let extras = self.parameter_types(extra_count);
        let forest_result = self.result_type();
        let rose_result = self.result_type();
        let ((forest_lambda, rose_lambda), spent) =
            self.within(budget / STRUCTURE_STEPS / 2, |generator| {
                let base = |generator: &mut Self, scope: &Scope| {
                    generator.expression(scope, &forest_result, depth)
                };
                let empty = generator.recursive_clause(
                    scope,
                    "Empty",
                    Vec::new(),
                    &extras,
                    Guard::Absent,
                    base,
                );
                let rose = generator.fresh("rose");
                let forest = generator.fresh("forest");
                let grove = generator.recursive_clause(
                    scope,
                    &format!("(Grove {rose} {forest})"),
                    vec![
                        Binding::value(rose.clone(), Type::Rose),
                        Binding::value(forest.clone(), Type::Forest),
                    ],
                    &extras,
                    Guard::Absent,
                    |generator, scope| {
                        generator.mixed_step(
                            scope,
                            &[
                                (rose_name.clone(), rose.clone(), rose_result.clone()),
                                (forest_name.clone(), forest.clone(), forest_result.clone()),
                            ],
                            &extras,
                            &forest_result,
                            depth,
                        )
                    },
                );
                let label = generator.fresh("label");
                let children = generator.fresh("children");
                let bloom = generator.recursive_clause(
                    scope,
                    &format!("(Bloom {label} {children})"),
                    vec![
                        Binding::value(label.clone(), Type::Integer),
                        Binding::value(children.clone(), Type::Forest),
                    ],
                    &extras,
                    Guard::Absent,
                    |generator, scope| {
                        generator.mixed_step(
                            scope,
                            &[(forest_name.clone(), children.clone(), forest_result.clone())],
                            &extras,
                            &rose_result,
                            depth,
                        )
                    },
                );
                (
                    format!("(%lambda {empty} {grove})"),
                    format!("(%lambda {bloom})"),
                )
            });
        let parameters = |subject: Type| {
            std::iter::once(subject)
                .chain(extras.iter().cloned())
                .collect::<Vec<_>>()
        };
        let cost = (spent + 1) * STRUCTURE_STEPS;
        Definitions {
            fragments: vec![
                format!("(%define {forest_name} {forest_lambda})"),
                format!("(%define {rose_name} {rose_lambda})"),
            ],
            bindings: vec![
                Binding::function(
                    forest_name.clone(),
                    Type::curried(&parameters(Type::Forest), forest_result.clone()),
                    cost,
                ),
                Binding::function(
                    rose_name.clone(),
                    Type::curried(&parameters(Type::Rose), rose_result.clone()),
                    cost,
                ),
            ],
        }
    }

    /// A step that binds the results of calls of different types and uses them.
    fn mixed_step(
        &mut self,
        scope: &Scope,
        calls: &[(String, String, Type)],
        extras: &[Type],
        result: &Type,
        depth: usize,
    ) -> String {
        let lazy = vec![false; extras.len()];
        let bound = calls
            .iter()
            .map(|(function, subject, call_result)| {
                let arguments = self.arguments(scope, extras, &lazy, depth, false, false);
                let call = std::iter::once(function.clone())
                    .chain([subject.clone()])
                    .chain(arguments)
                    .collect::<Vec<_>>()
                    .join(" ");
                (self.fresh("result"), call, call_result.clone())
            })
            .collect::<Vec<_>>();
        let fragments = bound
            .iter()
            .map(|(name, call, _)| format!("(%define {name} ({call}))"))
            .collect::<Vec<_>>()
            .join(" ");
        let inner = scope.with(
            bound
                .iter()
                .map(|(name, _, call_result)| Binding::value(name.clone(), call_result.clone())),
        );
        let body = self.expression(&inner, result, depth);
        format!("(%let ({fragments}) {body})")
    }

    /// The definition of `main`: a record with a call of each top-level function whose result
    /// can be shown, and a few more fields.
    fn main(&mut self, scope: &Scope) -> Vec<String> {
        let functions = scope
            .globals
            .iter()
            .filter(|binding| !binding.name.starts_with('%'))
            .filter(|binding| binding.value_type.parameters().1.is_showable())
            .cloned()
            .collect::<Vec<_>>();
        let extra_count = 1 + self.choices.below(2);
        let (fields, _) = self.within(MAIN_BUDGET, |generator| {
            let calls = functions
                .iter()
                .take(LABELS.len())
                .zip(LABELS)
                .map(|(binding, label)| {
                    let (parameters, result) = binding.value_type.parameters();
                    let lazy = (0..parameters.len())
                        .map(|index| binding.lazy.get(index).copied().unwrap_or(false))
                        .collect::<Vec<_>>();
                    let arguments = generator.arguments(scope, &parameters, &lazy, 3, false, false);
                    let call = if arguments.is_empty() {
                        binding.name.clone()
                    } else {
                        format!("({} {})", binding.name, arguments.join(" "))
                    };
                    (label, result, call)
                })
                .collect::<Vec<_>>();
            let free = LABELS
                .iter()
                .skip(calls.len())
                .take(extra_count)
                .map(|label| {
                    let field_type = generator.random_type(2, true);
                    let value = generator.expression(scope, &field_type, 4);
                    (*label, field_type, value)
                })
                .collect::<Vec<_>>();
            calls.into_iter().chain(free).collect::<Vec<_>>()
        });
        let main_type = Type::record(
            fields
                .iter()
                .map(|(label, field_type, _)| (*label, field_type.clone()))
                .collect(),
        );
        let record = format!(
            "(%record{})",
            fields
                .iter()
                .map(|(label, _, value)| format!(" ({label} {value})"))
                .collect::<String>()
        );
        if self.choices.chance(1, 2) {
            vec![
                format!("(%signature main {})", main_type.spelling()),
                format!("(%define main {record})"),
            ]
        } else {
            vec![format!(
                "(%define main (%annotate {record} {}))",
                main_type.spelling()
            )]
        }
    }
}
