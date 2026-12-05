<!--
SPDX-FileCopyrightText: 2026 Yiyu Zhou <yiyu@yiyuzhou.io>

SPDX-License-Identifier: GPL-3.0-or-later
-->

# Types

Meta Lisp has static types inferred by Hindley-Milner inference.  The type
checker runs after notation and macros have been expanded, on kernel terms, so
it never sees surface syntax and has no special knowledge of any library name.
`if_then_else_`, `_∧_` and `match` are typed like any user function, and a
program in the Lisp surface gets exactly the types of its standard-surface
translation.

The type system is sound.  If a program type checks, evaluating it yields a
value of the program's type, aborts, or runs forever, and no primitive ever
receives a value it cannot handle.  [Goals](goals.md) makes this part of ML
semantics, and [why the design is sound](#why-the-design-is-sound) argues
informally that each feature keeps it.  The parts are:

- Hindley-Milner inference with let-polymorphism and no value restriction
- algebraic data types with parameters, mixfix constructors and aliases
- structural records with row polymorphism, using Leijen's scoped labels
- a built-in constraint for equality and ordering in the style of Standard ML
  equality types
- `Lazy` parameters, elaborated by bidirectional checking against known types
- exhaustiveness and redundancy checking for every match
- modules as records, with second-class type members in version 1

The checker's data structures and algorithms are in
[implementation](implementation.md).

## Writing types

Type notation comes from the prelude like all other notation.  The standard
prelude binds `_→_` in the type namespace to the kernel's `%arrow` and declares
`infix right 1 _→_`.  It binds `Integer`, `Float`, `String` and `Lazy` to
`%integer`, `%float`, `%string` and `%lazy`.  A scope can shadow or hide any of
these names, and code compiled with `prelude = "none"` writes the kernel names
directly.

| Construct | Standard surface | Lisp surface |
|---|---|---|
| Function | `Integer → Boolean` | `(→ Integer Boolean)` |
| Curried function | `a → b → c` | `(→ a b c)` |
| Applied type constructor | `Result String Integer` | `(Result String Integer)` |
| Pair | `(Integer, String)` | `(Pair Integer String)` |
| Closed record | `{ age : Integer, name : String }` | `(record (age Integer) (name String))` |
| Open record | `{ name : String \| rest }` | `(record (name String) \| rest)` |
| Unit | `{}` | `(record)` |
| Lazy parameter | `Lazy Boolean → Boolean` | `(→ (Lazy Boolean) Boolean)` |
| Constrained type | `Equatable a ⇒ a → List a → Boolean` | `(⇒ (Equatable a) (→ a (List a) Boolean))` |
| Type alias | `type Name = String` | `(type-alias Name String)` |
| Signature | `size : Tree a → Integer` | `(signature size (→ (Tree a) Integer))` |
| Annotation | `([] : List String)` | `(annotate (list) (List String))` |

Application binds tighter than `→`, and `→` is right associative, so
`a → b → c` is `a → (b → c)`: every function takes one argument, and a
function of several arguments is curried.  The Lisp form `(→ a b c)` lists the
parameter types in order with the result last.  `_,_` at level 0 builds pair
types as well as pairs.  The empty record type `{}` is the unit type, and its
only value is also written `{}`.

### Type variables

A name in a type refers to the type constructor or alias of that name if one is
in scope.  Any other name is a type variable.  This is the scope rule that
decides between constructors and variables in patterns, and capitalization plays
no part in either.  In a signature the type variables are universally quantified
over the whole signature, so `size : Tree a → Integer` promises that `size`
works for every type `a`.

A misspelled type name therefore becomes a type variable.  The mistake surfaces
as soon as the definition fails to work for every type, and the error suggests
type names in scope with a close spelling.  A misspelled name applied to
arguments, as in `Lsit a`, is reported directly, because version 1 has no type
variables of higher kind.

Printed types name type variables `a`, `b`, `c` and so on in order of first
appearance, reading left to right, and row variables `rest`, `rest2`, `rest3`.
Internal names such as `t17` never appear in messages.

### Kinds and namespaces

Every type has kind `Type` and every row has kind `Row`.  `List` has kind
`Type → Type` and `Result` has kind `Type → Type → Type`.  In version 1 every
type parameter and type variable has kind `Type` or `Row`, a type constructor is
always applied to all its arguments, and programs never write kinds.  Higher
kinds arrive with
[first-class modules](#later-first-class-modules).

Types live in their own namespace.  A type and a constructor can share a
spelling, as in `type Queue a = | Queue (List a) (List a)`, and the syntax
category of each position tells the resolver which namespace to search.
Constructors, variables and modules are all values and share the value
namespace.

## Inference

Inference is Damas-Milner inference over kernel terms, extended with rows,
equality constraints and the `Lazy` elaboration.  It handles a block one
recursive group at a time.

### Let-polymorphism

Consecutive definitions in a block form one recursive group.  The checker splits
each group into the strongly connected components of its reference graph and
checks the components in dependency order, so a definition that does not depend
on the others is generalized before they are checked.  A definition with a
signature is checked against it, and the rest of the group sees the signature's
type, which also breaks cycles.  The definitions without signatures in one
component are inferred together with monomorphic types and generalized together
when the component is done.

Generalization quantifies every type variable and row variable that is not free
in the enclosing environment.  It applies to every definition in every block, at
the top of a file or deep inside a function body, and a destructuring binding
generalizes each variable it binds.  Function parameters and the variables bound
by patterns in lambdas, clauses and `match` are monomorphic in their scope.

```haskell
identity x = x
-- identity : a → a

compose f g x = f (g x)
-- compose : (a → b) → (c → a) → c → b

map f list = match list
  | [] ⇒ []
  | first ∷ rest ⇒ f first ∷ map f rest
-- map : (a → b) → List a → List b

both =
  wrap x = [x]
  (wrap 1, wrap "one")
-- both : (List Integer, List String)
```

`wrap` is local to a block and still polymorphic.  A parameter is not:

```haskell
applyToBoth f = (f 1, f "one")
```

```text
type-mismatch

  error: f is used at two different types
   ╭─[source/example.mlisp:1:18]
 1 │ applyToBoth f = (f 1, f "one")
   ·                  ─┬─
   ·                   ╰─┤ f is a parameter of applyToBoth, so it has one type throughout the body.
   ·                     │ It is applied to an Integer at column 18 and to a String at column 23.
   ╰────
```

### No value restriction

ML languages restrict generalization because of mutable references.  In OCaml,
`let r = ref []` would be unsound if `r` had the type `'a list ref` for every
`'a`, since one part of the program could store integers in it and another could
read strings, so OCaml gives `r` a weak type variable.  It does the same to
partial applications such as `List.map Fun.id`.  Meta Lisp has no state a
program can observe, so every definition is generalized, whatever its right-hand
side:

```haskell
identities = map identity
-- identities : List a → List a
```

Equality constraints need no evidence at run time, so nothing like Haskell's
monomorphism restriction is needed either.  [Overloading](#overloading) may
reopen this question.

### Signatures and annotations

Signatures are optional.  A signature is a binding line, `name : type` in the
standard surface and `(signature name type)` in the Lisp surface (kernel
`%signature`).  It must be in the same recursive group as its definition,
normally on the line just before it.  A signature without a definition, or two
signatures for one name, is an error.  A signature may be less general than the
inferred type, and the definition then has the signature's type.  It may not be
more general:

```haskell
pick : Integer → String → Integer
pick x _ = x

broken : a → a
broken x = x + 1
```

```text
type-mismatch

  error: the definition of broken is less general than its signature
   ╭─[source/example.mlisp:5:12]
 4 │ broken : a → a
 5 │ broken x = x + 1
   ·            ──┬──
   ·              ╰─┤ The signature on line 4 says broken works for every type a.
   ·                │ The definition passes x to the operator _+_ (written x + 1), which needs an Integer.
   ╰────
  help: change the signature to broken : Integer → Integer.
```

Signatures are also how a program asks for what inference never produces: lazy
parameters, polymorphic recursion and sealed module types.

An annotation `(expression : type)` (kernel `%annotate`) checks one expression
against a type.  The type variables named in a definition's signature are in
scope in that definition's body, so an annotation can refer to them.  Any other
type variable in an annotation stands for some type that inference fills in.

```haskell
withEmpty : a → (a, List a)
withEmpty x = (x, ([] : List a))
```

## Algebraic data types

A `type` definition whose right-hand side starts with `|` declares a data type.
Each `|` introduces a constructor followed by its field types.

```haskell
type Shape =
  | Circle Float
  | Rectangle Float Float

type Tree a =
  | Leaf
  | Node (Tree a) a (Tree a)
```

```scheme
(type Shape (Circle Float) (Rectangle Float Float))
(type (Tree a) Leaf (Node (Tree a) a (Tree a)))
```

A type definition is a binding (kernel `%data`) and scopes over the rest of its
block.  Consecutive definitions form one recursive group whether they define
types or values, so data types can be mutually recursive.  The right-hand side
may mention only the definition's own parameters and types in scope.  A type
defined inside a block cannot escape it: if the type of the block's value
mentions the type, the checker reports that the type would leave its scope.  The
exception is a block that ends in bindings, whose value is a module record
containing the type as a member (see [module types](#module-types)).

### Constructors are curried functions

A constructor is a value whose type is the curried function from its fields to
its data type.  A constructor without fields is a value of the data type.

<!-- example: continues algebraic-data-types:1 -->
```haskell
-- Circle : Float → Shape
-- Rectangle : Float → Float → Shape
-- Leaf : Tree a
-- Node : Tree a → a → Tree a → Tree a

circles = map Circle [1.0, 2.5]
-- circles : List Shape
```

Constructors can be partially applied and passed to other functions.  In a
pattern a constructor must be applied to all its fields.

### Mixfix constructors

A constructor can have a mixfix name.  The declaration writes the name in prefix
position, and a fixity declaration lets code write it infix:

```haskell
type List a =
  | Nil
  | _∷_ a (List a)

infix right 5 _∷_

type Pair a b =
  | _,_ a b
```

The prelude's `List` behaves exactly as this declaration says, although the
kernel owns its actual definition so that `%quote` can build lists of trees
([kernel](kernel.md)).

`1 ∷ 2 ∷ Nil` builds a list and the pattern `first ∷ rest` takes one apart.
`_∷_` is also an ordinary curried function, as in `foldRight _∷_ Nil`.  The
Lisp surface has mixfix off and writes `(∷ 1 Nil)`, or uses its alias
`(Cons 1 Nil)`.

### Type aliases

A `type` definition whose right-hand side does not start with `|` is an alias,
such as `type Name = String` or `type Table value = List (String, value)`.  An
alias is transparent: `Table Integer` and `List (String, Integer)` are the same
type everywhere.  An alias must be applied to all its parameters and cannot
refer to itself, directly or through other aliases, because expansion would not
terminate; a recursive type needs a data type.  Messages print a type with the
alias it was written with whenever the checker still knows it.

## Records

Records are structural.  A record literal needs no declaration, and a function
that reads some fields accepts any record that has them.  The type
`{ name : String | rest }` describes every record with a `name` field of type
`String`, and the row variable `rest` stands for its other fields.

### Scoped labels

Meta Lisp's rows follow Leijen's "Extensible records with scoped labels" (2005).
The alternative was Rémy's rows (1989), which OCaml uses for objects and
polymorphic variants.

A row is a sequence of fields `label : type` that is either closed or ends in a
row variable.  Two rows are equal when they have the same labels with equal
types, in any order.  To unify `{ l : t | r }` with a row `s`, the checker
rewrites `s` into the form `{ l : t2 | s2 }`:

- if `s` contains `l`, it moves the first field labeled `l` to the front, and
  `s2` is the rest
- if `s` lacks `l` and ends in a row variable, it binds that variable to
  `{ l : t2 | s2 }` with fresh variables `t2` and `s2`
- if `s` lacks `l` and is closed, unification fails with a missing field error

It then unifies `t` with `t2` and `r` with `s2`.  The second case fails when the
variable it would bind is also the tail of `r`; this is Leijen's side condition,
and it keeps unification terminating.  The result is still a most general
unifier, so types stay principal and inference stays decidable.

Under scoped labels, row variables have one kind, `Row`, and carry no side
conditions.  Rémy's system tracks which labels a row variable lacks, through
presence and absence flags or kinds indexed by label sets.  With scoped labels
an inferred type lists exactly the fields a function uses and one row variable,
and error messages have nothing extra to explain.  Record extension, if a later
version adds it, would need no extra machinery, since extension is total under
scoped labels and needs evidence of absence under Rémy's rows.  The system also
has published soundness and principality results, and its algorithm is the
ordinary unifier plus the step above.

In return the theory allows a row that contains a label twice, such as
`{ x : Integer, x : String }`, where the first `x` shadows the second the way a
later binding shadows an earlier one.  Version 1 has no construct that produces
such a record: a literal or a written record type that repeats a label is an
error, and update keeps a record's labels and their types.  Programs never meet
duplicate labels, and their meaning is already defined if extension is added
later.

### Literals, projection and update

A record literal `{ name = "Ada", age = 36 }` has the closed type
`{ age : Integer, name : String }`.  Fields print in label order (by code
point), so equal types always print the same way.  Punning writes
`{ count, total }` for `{ count = count, total = total }`.

Projection `record.field` requires the record's type to unify with
`{ field : a | rest }` and has type `a`.  Update `{ record with field = value }`
requires every listed field to exist and keeps its type, as the kernel's
`%update` does: when `record` has type `{ field : a | rest }`, `value` must have
type `a`, and the update has the record's type.  One update may list several
fields, each once, and update fields can be punned.  Field names can be any
names, including mixfix names such as `_+_`, which is how modules export
operators (`Float._+_`).  The kernel has no record patterns, so programs take
records apart by projection.

```haskell
horizontal point = point.x
-- horizontal : { x : a | rest } → a

moveRight distance point = { point with x = point.x + distance }
-- moveRight : Integer → { x : Integer | rest } → { x : Integer | rest }

relabel label item = { item with label }
-- relabel : a → { label : a | rest } → { label : a | rest }

summary list =
  count = length list
  total = foldLeft _+_ 0 list
  { count, total }
-- summary : List Integer → { count : Integer, total : Integer }
```

The `greet` function from [goals](goals.md) shows the steps:

```haskell
greet person =
  title = if person.formal then "Dr. " else ""
  name = title ⧺ person.name
  "Hello, " ⧺ name ⧺ "!"
-- greet : { formal : Boolean, name : String | rest } → String
```

`person` starts with a fresh type `p`.  `person.formal` unifies `p` with
`{ formal : f | r1 }`, and checking it as the first argument of `if_then_else_`
makes `f` equal `Boolean`.  `person.name` finds no `name` in
`{ formal : Boolean | r1 }`, so it binds `r1` to `{ name : n | r2 }`, and `_⧺_`
makes `n` equal `String`.  Generalizing `r2` gives `rest`.  The call
`greet { formal = True, name = "Ada", born = 1815 }` instantiates `rest` to
`{ born : Integer }`, and `greet { name = "Grace" }` is an error that says the
record has no field `formal` and that `greet` needs one because it reads
`person.formal`.

A closed record type in a signature accepts exactly the listed fields.  With
`distance : { x : Integer, y : Integer } → Integer`, the call
`distance { x = 1, y = 2, z = 3 }` is an error, and the signature
`{ x : Integer, y : Integer | rest } → Integer` accepts it.  The Lisp surface
writes the same operations as `(record (name "Ada") (age 36))` and
`person.name`; [surfaces](surfaces.md) gives its update form.

## Equality and ordering

Until overloading is decided, equality and ordering use one built-in constraint
in the style of Standard ML equality types. `Equatable a` says values of type
`a` can be compared, both for equality and for order.

<!-- example: skip -->
```haskell
_==_ : Equatable a ⇒ a → a → Boolean
_≠_ : Equatable a ⇒ a → a → Boolean
_<_ : Equatable a ⇒ a → a → Boolean
```

`_≤_`, `_>_` and `_≥_` have the type of `_<_`.  The prelude defines them with
the kernel's structural `%equal` and `%compare` (see [kernel](kernel.md)), whose
types carry the constraint, and binds `Equatable` to the kernel's built-in
constraint.  These types admit it:

| Type | Admits `Equatable` |
|---|---|
| `Integer`, `Float`, `String`, `{}` | Always |
| Data type, such as `List a` or `Tree a` | When every constructor field does, given that its parameters do |
| Record type | When every field does; an open row passes the constraint to its row variable |
| Function type | Never |
| Constructor field of type `Lazy t` | Never, as for a function, since comparing it would run its code |
| Abstract type from a signature | Never |
| `Syntax` | Always; comparison ignores source spans and hygiene scopes |
| Type variable | When the constraint is part of its type scheme |

Admission for a recursive data type is a fixed point over its definition, so
`List (Integer → Integer)` does not admit equality and `List String` does.  A
phantom parameter does not matter: `type Tagged tag = | Tagged Integer` always
admits it.  An abstract type never admits the constraint, because
structural comparison would expose its representation: two sets built in
different orders could hold the same elements in trees of different shapes.  A
module that wants its abstract type compared exports a function such as `equal`.

Ordering is structural.  Integers compare numerically and strings by code point,
lexicographically.  Values of a data type compare first by the order in which
their constructors are declared and then field by field from left to right, so
`False < True` and `None < Some 0`.  Records compare field by field in label
order.  Floats follow the kernel's definition of `%compare`.

Constraints appear in inferred types before a `⇒`:

```haskell
member x list = match list
  | [] ⇒ False
  | first ∷ rest ⇒ first == x ∨ member x rest
-- member : Equatable a ⇒ a → List a → Boolean

largest first second = if first < second then second else first
-- largest : Equatable a ⇒ a → a → a
```

Ordering admits exactly the types that equality admits, so a variable whose
values are ordered carries the same constraint as one whose values are only
compared for equality.  A scheme with several constrained variables names them
after one `Equatable`, as in `Equatable a b ⇒ a → a → b → b → Boolean`.  A
constraint on a concrete type is checked as soon as the type is known.  A
constraint on a type variable stays with the variable, is generalized with it,
and is checked again at each instantiation.  A constraint on a row variable
means every field of that row admits it.  A constraint on a variable that occurs
nowhere else in the type is dropped: `[] == []` is `True` for every element
type, and the comparison needs no evidence at run time, so nothing depends on
which type it is.  A signature has to state the constraints its definition
needs; for `contains : a → List a → Boolean` defined as
`contains x list = member x list`, the error says that `contains` compares
values of type `a` and suggests
`contains : Equatable a ⇒ a → List a → Boolean`.

Comparing functions is a type error, never a run-time error:

```haskell
increment x = x + 1
successor x = 1 + x
same = increment == successor
```

```text
compare-functions

  error: values of type Integer → Integer cannot be compared
   ╭─[source/example.mlisp:3:8]
 2 │ successor x = 1 + x
 3 │ same = increment == successor
   ·        ───────────┬──────────
   ·                   ╰─┤ The operator _==_ (from Standard, written a == b) needs a type that admits equality.
   ·                     │ Integer → Integer is a function type, and function types never admit equality.
   ╰────
  help: compare their results, for example increment 0 == successor 0.
```

When the function is nested, the message names where it is, as in "the elements
of this `List (Integer → Integer)` are functions".

## Lazy

Evaluation is strict, with one exception that the type system controls.  When a
parameter's declared type is `Lazy t`, the call site wraps the argument in a
thunk, and when a `Lazy t` value is used where a `t` is expected, the thunk is
forced.  This is how `if_then_else_`, `_∧_` and `_∨_` are ordinary library
functions, and why the type checker needs no special case for any of them.

### Elaboration

Laziness is decided during bidirectional checking.  At an application the
checker first determines the type of the function and then checks each argument,
from left to right, against the corresponding parameter type.  The rules are:

1. An expression checked against an expected type `Lazy t` is delayed.  If the
   expression already has type `Lazy t2`, such as a lazy parameter of the
   enclosing function, the checker unifies `t` with `t2` and passes the existing
   thunk on unchanged.  Otherwise it checks the expression against `t` and wraps
   it in a new thunk.
2. An expression of type `Lazy t` in any other position is forced, and has type
   `t` there.
3. Inferred types never introduce `Lazy`.  `Lazy` enters a program only through
   written types: signatures, annotations and the field types of data type
   definitions.  Inference carries such a type on, as it does for a partial
   application of a function with lazy parameters (see
   [functions with lazy parameters as values](#functions-with-lazy-parameters-as-values)),
   but a lambda takes a lazy parameter only where rule 5 checks it against a
   type that has one.  A function therefore needs an explicit signature to take
   lazy parameters.
4. Whether an argument is delayed depends on the function's type as known when
   the call is checked.  A function whose type is still unknown there, such as a
   member of the current recursive group without a signature, has no lazy
   parameters at that call.  If its type later turns out to have one, the
   program is rejected with an error that asks for a signature.
5. A lambda checked against a function type takes each of its parameters at the
   corresponding parameter type, lazy ones included, and the bodies of its
   clauses are checked against the type that is left.  A lambda that a body
   returns therefore takes the lazy parameters that follow the outer lambda's
   own.  A definition is checked against its signature, an argument against its
   parameter's type and an annotated expression against the annotation, and a
   block passes the type expected of it on to its body.

`Lazy t` may be written in two places: as the type of a function parameter,
anywhere a function type is written, and as the type of a constructor field.  It
may not be the argument of a type constructor, a record field, the result of a
function, or the type of a definition, so `Lazy (Lazy t)` cannot arise, and a
written type that puts it anywhere else is an error.  A type variable never
stands for a `Lazy` type.  Polymorphic code therefore never receives a thunk
where it expects a value.

There is no explicit `delay` or `force` in the language.  Comments that show an
elaborated call write `delay (...)` for an inserted thunk, and `delay` is not a
name programs can use.

A pattern in a position of type `Lazy t` must be a variable or `_`.  To look
inside a lazy field, a program binds it to a name and matches on the name, which
forces it.  Because of this rule a decision tree never forces a thunk, and the
order of its tests stays unobservable.

A thunk is evaluated at most once, the first time it is forced, and later forces
return the stored value (call-by-need).  Purity makes this safe: the value
cannot depend on when it is computed, so memoization changes only running time.
In `twiceOf n = n + n` with the signature `twiceOf : Lazy Integer → Integer`,
both uses of `n` force the same thunk and the argument is evaluated once.

### Examples

The standard prelude defines `if_then_else_` and `_∧_` with lazy parameters:

```haskell
if_then_else_ : Boolean → Lazy a → Lazy a → a
if True then t else _ = t
if False then _ else e = e

_∧_ : Boolean → Lazy Boolean → Boolean
True ∧ b = b
False ∧ _ = False
```

In the first clause of `if_then_else_`, `t` has type `Lazy a` and the body is
expected to have type `a`, so rule 2 forces `t`.  At a call, rule 1 delays both
branches, and neither function below can abort with a division by zero:

```haskell
safeRatio x = if x == 0 then 0 else 100 / x
-- Elaborates to if_then_else_ (x == 0) (delay 0) (delay (100 / x))

positiveRatio x = x ≠ 0 ∧ 100 / x > 1
-- Elaborates to _∧_ (x ≠ 0) (delay (100 / x > 1))
```

A user-defined conditional shows why the signature is required.  With it,
`_?_:_` passes its lazy parameters straight through to `if_then_else_`, without
forcing them or creating new thunks (rule 1):

```haskell
infix right 1 _?_:_

_?_:_ : Boolean → Lazy a → Lazy a → a
condition ? yes : no = if condition then yes else no

ratio x = x == 0 ? 0 : 100 / x
-- ratio 0 is 0
```

```scheme
(signature _?_:_ (→ Boolean (Lazy a) (Lazy a) a))
(define (_?_:_ condition yes no) (if condition yes no))
```

Without the signature, inference gives `_?_:_` the type `Boolean → a → a → a`
(rule 3).  Every call then evaluates both branches first, and `ratio 0` aborts
with a division by zero.  Inside the definition, `yes` and `no` are then
ordinary values, and rule 1 wraps each in an already evaluated thunk when it is
passed to `if_then_else_`.

Rule 5 lets a definition take its lazy parameters one at a time, in nested
lambdas, as well as all at once:

```haskell
choose : Boolean → Lazy a → Lazy a → a
choose = condition ⇒ whenTrue ⇒ whenFalse ⇒ if condition then whenTrue else whenFalse
```

The outer lambda takes `condition` at `Boolean`, and its body is checked against
`Lazy a → Lazy a → a`, so the lambdas it returns take `whenTrue` and
`whenFalse` lazily.

### Lazy constructor fields

A constructor field of type `Lazy t` delays its argument, which gives lazy data
structures in a strict language:

```haskell
type Stream a =
  | End
  | More a (Lazy (Stream a))

countFrom n = More n (countFrom (n + 1))
-- countFrom : Integer → Stream Integer

take 0 _ = []
take _ End = []
take n (More first rest) = first ∷ take (n - 1) rest
-- take : Integer → Stream a → List a
```

`countFrom` needs no signature, because the laziness belongs to the known type
of `More`.  The recursive call is delayed, so `countFrom 1` returns at once.  In
`take`, `rest` has type `Lazy (Stream a)` and is forced when it is passed to
`take`, whose parameter is not lazy, and `take 3 (countFrom 1)` is `[1, 2, 3]`.
A self-referential value such as `ones = More 1 ones` is still rejected; see
[recursive values](#recursive-values).  A partial application of a constructor
keeps its lazy fields as a function keeps its lazy parameters, so `More 1` has
the type `Lazy (Stream Integer) → Stream Integer` and delays the argument it is
given later.

### Functions with lazy parameters as values

Lazy parameters are part of a function's type, and a partial application keeps
the ones it leaves, since its type is what is left of the function's type.  With
`pick : Boolean → Lazy a → Lazy a → a`, the definition
`pickFirst = pick True` has the type `Lazy a → Lazy a → a`, and
`pickFirst 1 (abort "never")` delays both arguments, as
`pick True 1 (abort "never")` does.  Dropping the laziness instead would put an
evaluated value where the type promises a thunk.  The same holds wherever the
function's type is known at the call: in a record field, or as a parameter whose
type has the same lazy parameters.

<!-- example: value ("first", "first") -->
```haskell
pick : Boolean → Lazy a → Lazy a → a
pick condition whenTrue whenFalse = if condition then whenTrue else whenFalse

firstOf : (Lazy String → Lazy String → String) → String
firstOf choice = choice "first" (abort "never runs")

main = (firstOf (pick True), firstOf (whenTrue _ ⇒ whenTrue))
-- ("first", "first")
```

A lambda passed there is checked against the parameter's type (rule 5), so it
takes its parameters lazily too.

A function with lazy parameters can be passed around, but not where a type
variable would have to stand for a `Lazy` type:

```haskell
all list = foldRight _∧_ True list
```

```text
lazy-type-variable

  error: a type variable cannot stand for the lazy type Lazy Boolean
   ╭─[source/example.mlisp:1:22]
 1 │ all list = foldRight _∧_ True list
   ·                      ─┬─
   ·                       ╰── a function with lazy parameters cannot stand for one without them, nor the other way around
   ╰────
  help: pass a lambda that calls the function, since a lambda takes its parameters as the type expected of it gives them; a function that its own recursive group calls before its type is known needs a signature to take lazy parameters
```

`foldRight` expects a function of type `a → b → b`, and `_∧_` has the type
`Boolean → Lazy Boolean → Boolean`, so `b` would have to stand for
`Lazy Boolean`.  No type variable may stand for a `Lazy` type
([elaboration](#elaboration)), since polymorphic code would then receive a thunk
where it expects a value.  A lambda passed instead, as in
`foldRight (left right ⇒ left ∧ right) True list`, receives both arguments
evaluated.

## Recursion

### Recursive groups

Functions in one recursive group may call each other in any order:

```haskell
isEven 0 = True
isEven n = isOdd (n - 1)
isOdd 0 = False
isOdd n = isEven (n - 1)
-- isEven : Integer → Boolean
-- isOdd : Integer → Boolean
```

When a group is evaluated, its functions are created first.  Its other
definitions are then evaluated in an order consistent with their dependencies,
and in text order where they are independent.

### Polymorphic recursion

A definition that calls itself at a different type than the one it is being
defined at uses polymorphic recursion.  Inference for it is undecidable
(Henglein 1993; Kfoury, Tiuryn and Urzyczyn 1993), so Meta Lisp follows Haskell:
polymorphic recursion is allowed when the definition has a signature, and the
checker uses the signature for the recursive calls.

```haskell
type Nested a =
  | Flat a
  | Nest (Nested (List a))

depth : Nested a → Integer
depth (Flat _) = 0
depth (Nest inner) = 1 + depth inner
```

Without the signature, the recursive call needs `Nested a` to equal
`Nested (List a)`, which fails the occurs check:

```text
infinite-type

  error: depth calls itself at a different type
   ╭─[source/example.mlisp:6:26]
 5 │ depth (Flat _) = 0
 6 │ depth (Nest inner) = 1 + depth inner
   ·                          ─────┬─────
   ·                               ╰─┤ Inside its own definition depth has type Nested a → Integer, but this call passes inner, of type Nested (List a).
   ·                                 │ A definition that calls itself at another type needs a signature.
   ╰────
  help: add this signature before the definition:
          depth : Nested a → Integer
```

### Recursive values

Evaluation is strict, so a definition that is not a function cannot refer to
itself: its value would be needed before it exists.  The rule is stated on the
strongly connected components of a recursive group.  In a component with a
cycle, which is more than one definition or one definition that refers to
itself, every definition must be a function, meaning its right-hand side expands
to a `%lambda`, possibly under an annotation.  Clause-style definitions are
functions.  A partial application such as `f = compose f g` is not.

```haskell
ones = 1 ∷ ones
```

```text
recursive-value

  error: `ones` needs its own value to be computed, so it has none
   ╭─[source/example.mlisp:1:1]
 1 │ ones = 1 ∷ ones
   · ───────┬───────
   ·        ╰── evaluation is strict, so only functions may refer to themselves or to each other in a cycle
   ╰────
```

A value that calls a function of its group is in a cycle when the function
refers back to it, and the note names the cycle:

```haskell
total = sum [1, 2]
sum list = match list
  | [] ⇒ total
  | first ∷ rest ⇒ first + sum rest
```

```text
recursive-value

  error: `total` needs its own value to be computed, so it has none
   ╭─[source/example.mlisp:1:1]
 1 │ total = sum [1, 2]
   · ─────────┬────────
   ·          ╰─┤ `total` refers to `sum`, which refers to `total`
   ·            │ evaluation is strict, so only functions may refer to themselves or to each other in a cycle
 2 │ sum list = match list
   ╰────
```

The rule applies to lazy constructor fields too, so `ones = More 1 ones` is
rejected even though the reference would sit in a thunk.  With this rule the
heap never contains a cycle, which lets the runtime use plain reference
counting; [implementation](implementation.md) explains the memory design.

## Pattern matching

Every `%lambda` with clauses is a match.  That covers `| ... ⇒ ...` clause
lambdas, `match` (which applies such a lambda to its subject), clause-style
definitions, lambdas with patterns, and destructuring bindings, which are
one-clause matches.  All are checked the same way.

### Constructors, variables and pattern types

A bare name in a pattern is a constructor pattern if a constructor of that name
is in scope in the value namespace at that point.  Otherwise it binds a new
variable.  A name applied to arguments, a mixfix pattern such as
`first ∷ rest`, and a qualified name such as `Shapes.Circle radius` must
resolve to a constructor applied to all its fields, or the pattern is an error
that suggests constructors with close spellings. `_` matches anything without
binding, `as` binds a name to the whole value a pattern matched, and an `or`
pattern matches if any alternative does.  Literal patterns are integer and
string literals.  Float literal patterns are rejected, because IEEE 754 equality
is not reflexive and has two zeros; a guard states the intended comparison.

A constructor pattern instantiates the constructor's type, unifies its result
with the type of the value being matched, and checks the field patterns against
the field types.  A literal pattern has its literal's type.  Every alternative
of an `or` pattern must bind the same names at the same types.  A name may be
bound only once in a pattern, including across the patterns of a multi-argument
clause, so `same x x = True` is an error and a guard such as `when x == y`
expresses the intent.  A guard must have type `Boolean`.

### Exhaustiveness and redundancy

Matches compile to decision trees with Maranget's algorithm ("Compiling pattern
matching to good decision trees", 2008).  The checks use his usefulness
algorithm ("Warnings for pattern matching", 2007) on the matrix of clause
patterns, with one row per clause and one column per argument:

- clause `i` is redundant if its row is not useful with respect to the unguarded
  rows above it
- the match is exhaustive if a row of wildcards is not useful with respect to
  all unguarded rows
- an alternative of an `or` pattern is redundant if it is not useful with
  respect to the rows above and the alternatives before it

A type's constructors form a complete set when all of them appear.  Integers and
strings have no complete set, so a match on literals also needs a variable or
`_`.  An abstract type has no visible constructors, so only variables and `_`
can match it.  A non-exhaustive match and a redundant clause are both errors.
For a non-exhaustive match the usefulness algorithm produces example values that
no clause covers, and the error prints them as patterns in the surface of the
file:

<!-- example: continues algebraic-data-types:1 -->
```haskell
size Leaf = 0
size (Node Leaf _ right) = 1 + size right
```

```text
non-exhaustive-match

  error: the clauses of size do not cover every Tree a
   ╭─[source/example.mlisp:1:1]
 1 │ size Leaf = 0
   · ──────┬──────
   ·       ╰─┤ This value is not matched by any clause:
   ·         │   Node (Node _ _ _) _ _
 2 │ size (Node Leaf _ right) = 1 + size right
   ╰────
```

A redundant clause usually means a misspelled constructor that became a
variable:

```haskell
value option = match option
  | Nnoe ⇒ 0
  | Some x ⇒ x
```

```text
unreachable-clause

  error: the second clause can never match
   ╭─[source/example.mlisp:3:5]
 2 │   | Nnoe ⇒ 0
 3 │   | Some x ⇒ x
   ·     ─────┬────
   ·          ╰─┤ The first clause's pattern Nnoe is a variable, so it matches every value.
   ·            │ No constructor named Nnoe is in scope.
   ╰────
  help: did you mean the constructor None?
```

### Guards

A guard is an arbitrary `Boolean` expression, and the checker does not reason
about it.  A clause with a guard may fail even when its patterns match, so it
counts for nothing when exhaustiveness is checked.  It can still be redundant
when unguarded clauses above it cover its patterns.

```haskell
sign n = match n
  | x when x > 0 ⇒ 1
  | x when x < 0 ⇒ - 1
  | 0 ⇒ 0
```

```text
non-exhaustive-match

  error: this match does not cover every Integer
   ╭─[source/example.mlisp:1:10]
 1 │ sign n = match n
   ·          ───┬───
   ·             ╰─┤ Clauses with a when guard do not count toward covering the cases, because the guard may be False.
   ·               │ The unguarded clauses cover only 0.
 2 │   | x when x > 0 ⇒ 1
   ╰────
  help: make the last clause cover the rest, for example:
          | _ ⇒ 0
```

## Syntax trees and macros

`Syntax` is an ordinary data type:

```haskell
type Syntax =
  | Name String
  | IntegerLiteral Integer
  | FloatLiteral Float
  | TextLiteral String
  | Group (List Syntax)
```

Each value also carries a source span and hygiene scopes, which patterns cannot
see.  Programs build and inspect syntax trees with the usual constructors and
matches, and the usual exhaustiveness rules apply.

`quote` has type `Syntax`.  Its contents are syntax and are not type checked,
and each `unquote` inside it must have type `Syntax`.  A procedural macro is a
binding `macro name (argument : Syntax) : Syntax = body`, and its function must
have exactly the type `Syntax → Syntax`, or `Context → Syntax → Syntax` when
it takes the read-only description of scope.  The checker verifies this when it
checks the module that defines the macro, before any other module uses it.  A
macro's name in an expression is a call to be expanded, so a macro is not a
value that can be passed around; a macro whose logic should be reusable calls an
ordinary function.

A syntax tree carries no type index.  The code a macro produces is type checked
after expansion, in the module that called the macro, exactly as if it had been
written by hand, so a macro cannot make an ill-typed program pass.  An error in
an expansion is reported at the call site and names the macro.
[Macros](macros.md) covers expansion, hygiene and phases.

## Module types

A module is a record, and [modules](modules.md) describes files, imports and
`open`.  On the type side, a module's type is a record type that can contain
type members as well as fields.

### Version 1

In version 1, type members are second class.  A record type may declare three
kinds of type member: an abstract type such as `type Queue a`, with no
definition; an alias such as `type Key = String`; and a data type with its
constructors, such as `type Color = | Red | Green | Blue`.  Type members are in
scope in every field of their record type.  In a record type that has type
members, each value field is quantified separately, as each value in an ML
signature is, so the `a` in `empty : Queue a` and the `a` in `push` are
independent.  A record type without type members is an ordinary Hindley-Milner
record type whose type variables are quantified by the signature around it.

A signature is a record type, usually named by an alias:

```haskell
type QueueSignature =
  {
    type Queue a,
    empty : Queue a,
    isEmpty : Queue a → Boolean,
    push : a → Queue a → Queue a,
    pop : Queue a → Option (a, Queue a)
  }
```

```scheme
(type-alias QueueSignature
  (record
    (type (Queue a))
    (empty (Queue a))
    (isEmpty (→ (Queue a) Boolean))
    (push (→ a (Queue a) (Queue a)))
    (pop (→ (Queue a) (Option (Pair a (Queue a)))))))
```

Abstract types come from sealing.  A signature line on a definition whose value
is a module, or an annotation `(module : Signature)`, seals the module:

<!-- example: continues version-1:1 -->
```haskell
Queue : QueueSignature
Queue =
  type Queue a = | Halves (List a) (List a)
  empty = Halves [] []
  isEmpty (Halves [] []) = True
  isEmpty _ = False
  push item (Halves front back) = Halves front (item ∷ back)
  pop (Halves [] []) = None
  pop (Halves [] back) = pop (Halves (reverse back) [])
  pop (Halves (first ∷ rest) back) = Some (first, Halves rest back)
```

Sealing checks the module against the signature and then hides what the
signature does not say:

1. For each type member of the signature, the module must define a type of that
   name with the same number of parameters.  An abstract member matches any
   definition.  An alias or data member must match the module's definition
   exactly, constructors and field types included.
2. For each value field `x : t` of the signature, the module must have a field
   `x` whose type scheme is at least as general as `t`, after the signature's
   type members are replaced by the module's definitions.
3. Fields and type members that the signature does not list are removed.
4. Each abstract member becomes a new type, known outside by the path of the
   sealed binding, such as `Queue.Queue`.  It is equal only to itself and admits
   no equality or ordering.

Outside the sealed binding, `Queue.push 1 Queue.empty` has type
`Queue.Queue Integer`, the constructor `Halves` is not a field, and no code can
see that a queue holds two lists.  Sealing leaves a module's notation alone;
[modules](modules.md#what-a-module-exports) says what travels with it.  Each
sealing site in the program text creates its own abstract types.  A sealing at
the top level of a file is evaluated once per program and imports are cached, so
every importer of that file sees the same types.  Sealing at each import site
would give each importer different types, so a library seals its own module.

A value whose type has type members is a module, and in version 1 it is second
class.  It may be bound by a definition, opened, used in a local open,
projected, sealed, and nested as a field of another module.  Its expression must
be static: a name bound to a module, `import` with a string literal, a block
that ends in bindings, a projection of a static module, or a sealing of one of
these.  It cannot be passed to a function, returned from one, stored in a data
structure, or chosen by `if` or `match`.  Because of this restriction the
checker always knows statically which definition or which abstract type a path
such as `Queue.Queue` names.  This is the phase-split approach of Harper and
Lillibridge's translucent sums and Leroy's manifest types, without functors.

A record without type members is an ordinary value and is first class.  A record
of functions can be passed, returned and chosen at run time, but, as with any
lambda-bound value, its fields are monomorphic inside the function that receives
it.

### Later: first-class modules

The later plan makes modules with type members first class through the
elaboration of 1ML (Rossberg, Russo and Dreyer, "1ML: core and modules united",
2015), which builds on their F-ing modules work.  Module types elaborate into
System F-omega: an abstract type member of a sealed module becomes an
existential quantifier, and a type member of a module parameter becomes a
universal one.  Functors become ordinary functions over modules, and this
program type checks:

<!-- example: skip -->
```haskell
Map : MapSignature
Map = if fast then FastMap else TreeMap
```

Two points need settling first, and [open questions](open-questions.md) lists
both.  1ML separates small types, which inference may substitute for type
variables, from large types such as module types, which need annotations.
`if_then_else_` is a library function with a type variable `a`, so `Map` above
needs `a` to stand for `MapSignature`, which requires a rule for instantiating
type variables with large types when a signature fixes them.  Higher kinds also
arrive at this point, so whether data type parameters may have higher kinds
needs a decision.  Notation stays second class in every version: the reader
needs a module's notation before it reads the code that uses it, so a module
that arrives as a function argument brings its values and types and none of its
notation.

## Overloading

Overloading is deferred, and two interim mechanisms cover the common cases.  The
`Equatable` constraint gives `_==_` and `_<_` one polymorphic type each over all
function-free types.  Arithmetic on floats uses separate operators from the
module `Float`, which a program brings in with `open Float` in a block or
`Float.(...)` for one expression.  That is shadowing in a scope, so `_+_` means
integer addition outside it and float addition inside.  Literals have fixed
types, `42` is an `Integer` and `3.14` is a `Float`, and programs convert
between them with explicit functions from `Float`.

Type classes, as in Haskell, would make equality and ordering classes with
instances derived for function-free types, and would let `_+_` have a type
like `Number a ⇒ a → a → a`.  Abstract types could provide their own
instances, so a set could be compared as a set.  The costs are global instances
in a language where every other binding is scoped and overridable, the coherence
and orphan-instance rules that global instances need, and dictionary passing,
which recomputes constrained non-function definitions unless something like the
monomorphism restriction returns.

Modular implicits (White, Bour and Yallop, 2014) would pass modules as implicit
arguments, as in `add : {N : Number} → N.Value → N.Value → N.Value`, where
the module argument is found by searching the implicit modules in lexical scope.
Resolution is scoped like everything else in Meta Lisp, a caller can always pass
the module explicitly, and `open Float` would correspond to bringing an implicit
module into scope.  Implicits need first-class modules with type members, so
they cannot come before them, and they have less implementation experience
behind them than type classes.

Either choice needs new kernel forms for declaring and resolving constraints,
and growing the kernel list counts as changing the [goals](goals.md).  Whatever
is chosen must keep every version 1 program meaning what it meant: code written
against `Equatable` keeps its types, and `open Float` keeps working because it
is only shadowing.

## Type error messages

Type errors follow these principles:

- Messages use whole words, as the language does: "expression", "argument",
  "parameter", "constructor", never "expr", "arg" or "ty".
- A message names each construct the way the program wrote it and says where its
  notation came from: "the operator `_+_` (written `x + 1`, fixity from
  Standard.Notation)", "the `if ... then ... else ...` notation, which calls
  `if_then_else_` from Standard", "the record update notation
  `{ ... with ... }`", "in the expansion of the macro `debug` from
  source/debugging.mlisp, called on line 7".  Checking happens on kernel terms,
  so the compiler keeps the origin of every term (syntax rule, module and source
  span) through expansion.
- Types print in the surface of the file being reported on,
  `(→ Integer Boolean)` in a Lisp-surface file, with the aliases the program
  used, type variables named `a`, `b` and so on, and row variables named `rest`.
- Kernel names such as `%lambda` appear only when the code was written with
  them.
- A message points at the user's source.  For an error inside a macro expansion
  it points at the call and offers the expansion, which `mlisp expand` also
  prints.
- A message states the rule that failed: parameters are monomorphic, function
  types never admit equality, a type variable cannot stand for a `Lazy` type,
  guards do not count toward exhaustiveness.
- Suggestions come from what is in scope: close spellings of constructors,
  fields, types and names, a signature for polymorphic recursion, a lambda for a
  function with lazy parameters, a catch-all clause.
- One cause gives one message.  After an error the checker suppresses errors
  that follow only from it.

[Implementation](implementation.md) defines the layout of diagnostics.

## Why the design is sound

Soundness here is the usual syntactic statement (Wright and Felleisen, 1994),
adjusted for partiality.  Progress says a well-typed closed term is a value, can
take a step, or is an abort.  Preservation says a step keeps the term's type.
Together they mean a well-typed program never gets stuck.  Each feature has to
keep both properties:

- The core is Hindley-Milner over the kernel calculus, which is sound.
  Unrestricted let-generalization is unsound only with mutable state a program
  can observe.  Meta Lisp has none, and thunk memoization stores a value that
  does not depend on any type instantiation.
- Notation, syntax rules and macros run before checking, and the checker sees
  only their output, so they cannot introduce untyped code.  The prelude is
  checked like user code.  The trusted base is the kernel: each primitive's
  declared type must match its behavior, and the partial primitives, such as
  integer division by zero, abort, which progress allows.
- Row types are Leijen's system, which is proven sound.  A projection always
  finds its field, because the record's type must contain the field for the
  program to check.
- `%equal` and `%compare` are defined on every value of every type that admits
  the constraint.  The constraint excludes function types and lazy fields, the
  only values on which structural comparison is undefined, and it excludes
  abstract types to protect abstraction.
- The `Lazy` elaboration keeps an invariant: at run time a value of type
  `Lazy t` is always a thunk of a `t`, and a value of any other type is never a
  thunk.  The checker inserts a delay exactly where a `Lazy` type is expected
  and a force exactly where a `Lazy` value meets any other type, and since a
  type variable never stands for a `Lazy` type, polymorphic code never receives
  a thunk where it expects a value.
- Exhaustiveness checking means some clause of every match applies.  Patterns
  cannot look inside lazy fields, so a decision tree is equivalent to trying the
  clauses in order.
- The recursive value rule means no definition is read before it is initialized.
  Polymorphic recursion is checked against a signature by ordinary
  instantiation; only inference needed the restriction.
- Second-class type members make every module path's types known statically, so
  module types reduce to the phase-split semantics of ML structures without
  functors.  The escape check keeps local types inside their blocks, and sealing
  changes types without changing the representation of any value.  The later 1ML
  design stays sound by elaborating, with types preserved, into System F-omega,
  which is sound.
- The import graph is acyclic, so every module's type is fixed before any
  importer is checked.  Separate compilation reads those types from interface
  files, and the build recompiles an importer whenever an interface it was
  checked against changes.
