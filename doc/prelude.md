<!--
SPDX-FileCopyrightText: 2026 Yiyu Zhou <yiyu@yiyuzhou.io>

SPDX-License-Identifier: GPL-3.0-or-later
-->

# Standard prelude

The standard prelude is the library that gives Meta Lisp its default look:
comments with `--`, definitions with `=`, lambdas with `⇒`, `match`, `type`,
`if`, records, lists and every operator.  It is ordinary Meta Lisp source in
`library/standard/`.  The compiler treats it like any other module, except that
its starting scope contains the kernel primitives listed in [kernel](kernel.md).
Every name it defines can be shadowed, re-ranked, hidden or replaced, as
described under [overriding the prelude](#overriding-the-prelude).

A project selects it in `mlisp.toml`.  `"standard"` is the default, so a
manifest without a `prelude` key gets it too.

```toml
name = "geometry"
prelude = "standard"
```

## Two layers

The prelude is two modules.

| Module | Contents | Used by |
|---|---|---|
| `Standard` | Types, constructors, functions and operators as values: `Boolean`, `List`, `_+_`, `map`, `if_then_else_`, `match` | Every surface |
| `Standard.Notation` | Comment and delimiter tokens, brackets, `syntax` rules, fixity declarations | The standard surface |

`prelude = "standard"` opens `Standard` and then `Standard.Notation` as the
outermost scope of every file. `prelude = "lisp"` opens the same `Standard` and
then `Lisp.Notation` instead (see
[surfaces](surfaces.md)).

The split exists so that surfaces can be mixed.  Switching from the standard
surface to the Lisp surface replaces how the reader turns text into a tree, and
nothing else.  A name such as `map` or `_+_` resolves to the same value in both,
because both syntax layers sit on top of one `Standard`.  If the value layer and
the syntax layer were one module, opening `Lisp.Notation` inside a
standard-surface file would bring a second copy of every value into scope, and a
program could end up with two different `List` types depending on which surface
built a list.

Types and values live in separate namespaces, as in ML. `Float` names both the
type of floating-point numbers and the module of floating-point operations, and
the type `Syntax` (the tree that macros work on) is unrelated to the module
`Standard.Notation`.

The value layer is spread over several files that
`library/standard/standard.mlisp` imports and re-exports: `boolean.mlisp`,
`integer.mlisp`, `float.mlisp`, `string.mlisp`, `list.mlisp`, `option.mlisp`,
`result.mlisp`, `pair.mlisp`.  The syntax layer is
`library/standard/syntax.mlisp`, and it starts with
`library/standard/bootstrap.mlisp`.

## Bootstrap

The prelude cannot use the standard surface to define the standard surface, so
its first lines are raw kernel forms.  They read like s-expressions, since
parentheses are the only grouping the kernel knows before any rule exists.

```scheme
(%token comment "--")
(%token delimiter "," ".")
(%token bracket "[" "]")
(%token bracket "{" "}")

-- From here on, comments work, and "," "." "[" "]" "{" "}" are single-character tokens.
-- The next form defines the rule that reads every later "syntax" line.
(%syntax binding
  ("syntax" category:name ("level" level:integer)? pieces:group+ "=" template:block)
  (%syntax category level (pieces) template))
```

The first line makes `--` start a comment for the rest of the file.  The reader
is sequential, so it applies the new token rule from the next line on, and the
comment on the sixth line is already a comment.  The delimiter line makes `,`
and `.` single-character tokens that never join a name, which is what lets
`person.name` and `[1, 2]` work without spaces.  Number literals are lexed
before delimiters, so `3.14` stays one token.

The `%syntax` form defines a rule of category `binding` that starts with the
literal `syntax`.  Its pieces are read with holes of category `group`, which
take one token or one parenthesized group without interpreting it.  The kernel's
`%syntax` form receives those pieces and parses the piece notation
(`name:category`, `+`, `*`, `?`, `separated(...)`, alternation) itself, so the
same notation works in raw kernel form and in the `syntax` lines that follow.
The raw form is `(%syntax category level (pieces) template)`, and the level may
be left out; in the template, an optional hole that did not match (here `level`)
splices nothing.  The template is a `block`, so long templates can continue on
indented lines.

The whole bootstrap file is about twenty lines.  Besides the token rules, it
holds the variants of the `syntax` rule (with and without `level`, with a
template on the same line or on indented lines), which the excerpt combines with
`?`, and a binding of `Form`, the module of shared form constructors that every
template targets.  Both syntax layers export `Form`, so user rules can build the
same forms.  [Kernel](kernel.md) gives the exact raw shape of `%syntax`, and
[notation](notation.md) explains the piece notation.

After the bootstrap, `syntax.mlisp` is written in the standard surface, one rule
at a time.  Each rule is available on the lines after its definition, because
notation scope is forward-only, so the file defines the rules it needs before it
uses them.  For example, the `=` definition rule comes before any definition
written with `=`.

## Syntax rules

Each rule below shows its definition, the shared form it produces and an
example.  Templates build shared forms with constructors from `Form`
(`Form.lambda`, `Form.define`, and so on).  Shared forms are the tree that both
surfaces produce, and each one has a fixed expansion into kernel terms;
[surfaces](surfaces.md#the-shared-form-tree) lists them, and
[implementation](implementation.md) describes the expansion pass.  A repeated
hole, such as `patterns` in `patterns:pattern+`, splices its items into the
template in sequence ([notation](notation.md#templates)).  A hole name that
belongs to a repeated group stands for the whole repetition, and `...` after a
sub-template repeats it once per match, in the style of Scheme's `syntax-rules`.

Literal tokens in these rules and the inner parts of mixfix names are
contextual. `where`, `with`, `when`, `type` and the `then` of `if_then_else_`
are special only while the rule or name that contains them is being parsed, so
`then = 3` is a legal definition and `when` is a legal variable name outside a
clause.

### Lambda

```haskell
syntax expression patterns:pattern+ "⇒" body:block =
  Form.lambda (Form.clause patterns body)
```

The parser does not know that it is reading a lambda until it reaches `⇒`.  It
reads the text before `⇒` as an expression, then reinterprets that expression
as a list of patterns, the same cover grammar that JavaScript uses for arrow
functions.  The pattern list starts at the beginning of the enclosing group or
hole, and the body extends as far right as an expression can, so a lambda used
as an argument needs parentheses.

```haskell
double = x ⇒ x * 2
add = x y ⇒ x + y
first = (a, _) ⇒ a
total items = foldLeft (sum item ⇒ sum + item.price) 0 items
```

`x ⇒ x * 2` becomes the shared form `(Form.lambda (Form.clause x (_*_ x 2)))`
and the kernel term `(%lambda (%clause (x) (_*_ x 2)))`.  `Form.clause` takes
the patterns in sequence and the body last, and the kernel's `%clause` holds the
patterns in one group.  A lambda with two patterns is one function of two
arguments, curried in the usual ML sense.

### Multi-clause lambda

```haskell
syntax expression
  clauses:("|" patterns:pattern+ guard:("when" condition:expression)? "⇒" body:block)+ =
  %lambda (%each clauses (%clause (patterns) (%each guard (%when condition True)) body))
```

A sequence of `|` clauses is one anonymous function with several clauses, like
OCaml's `function`.  Each clause may have a `when` guard.  `Form.clause` cannot
hold a guard, since it takes the patterns in sequence and could not tell a guard
from a pattern, so this rule builds the kernel's `%lambda`, `%clause` and
`%when`, which the prelude's starting scope binds, and repeats them with `%each`
([notation](notation.md#templates)).  A clause without `when` matched `guard`
zero times, so its `%each guard` produces nothing.  A clause body ends at
the next `|` that belongs to this rule, so a nested multi-clause lambda inside a
body needs parentheses.  As with Haskell's `BlockArguments` extension, a `|`
expression may be the last argument of an application without parentheses, which
is how `match shape | ...` reads.

```haskell
describe =
  | 0 ⇒ "none"
  | 1 ⇒ "one"
  | n when n < 0 ⇒ "negative"
  | _ ⇒ "many"
```

Its kernel term is:

<!-- example: skip -->
```scheme
(%lambda
  (%clause (0) "none")
  (%clause (1) "one")
  (%clause (n) (%when (_<_ n 0) True) "negative")
  (%clause (_) "many"))
```

Pattern matching compiles to a decision tree, and a multi-clause lambda that
misses a case is a compile error ([types](types.md)).

### Definitions

```haskell
syntax binding function:name patterns:pattern* guard:("when" condition:expression)? "=" body:block =
  Form.define function (%clause (patterns) (%each guard (%when condition True)) body)
```

A definition line names a function, lists one pattern per parameter, and gives a
body.  As in the multi-clause lambda, the clause is the kernel's `%clause`,
since it may have a guard.  With no patterns it defines a plain value.  The body
is a `block`, so it can be one expression on the same line or an indented block
of bindings that ends in an expression.

```haskell
type Shape = | Circle Float | Rectangle Float Float

limit = 100

area shape = match shape
  | Circle radius ⇒ Float.(pi * radius * radius)
  | Rectangle width height ⇒ Float.(width * height)

greet person =
  title = if person.formal then "Dr. " else ""
  "Hello, " ⧺ title ⧺ person.name
```

Consecutive lines that define the same name are clauses of one function.  The
kernel's block rule merges them into one `%lambda` with several clauses, in
source order.

```haskell
type Tree a = | Leaf | Node (Tree a) a (Tree a)

insert item Leaf = Node Leaf item Leaf
insert item (Node left value right) when item < value = Node (insert item left) value right
insert item (Node left value right) when item > value = Node left value (insert item right)
insert _ tree = tree
```

The left-hand side may be a mixfix application.  The parser reads the left side
as an expression with the current fixities, and when the head of that expression
is an operator whose name is not a constructor, the line defines that operator
with its operands as patterns.

```haskell
x ▷ f = f x
True ∧ b = b
False ∧ _ = False
f ⨾ g = x ⇒ g (f x)
```

`x ▷ f = f x` defines `_▷_` with the patterns `x` and `f`, and its kernel term
is `(%define _▷_ (%lambda (%clause (x f) (f x))))`.  A definition keeps
whatever fixity is in scope for the spelling, so redefining `_▷_` in a block
does not change how `▷` parses.

### Destructuring bindings

```haskell
syntax binding pattern:pattern "=" body:block =
  Form.destructure pattern body
```

When the left side of `=` is a pattern whose head is a constructor, a pair, a
record or a list, the line binds every variable in the pattern.

<!-- example: skip -->
```haskell
(low, high) = bounds measurements
{ name, age } = person
Point x y = origin
```

The pattern must be exhaustive for its type: `(low, high)` and `{ name, age }`
always match, so they are accepted, while `Some value = lookup key table` is a
compile error because `None` is not covered.  The kernel has no pattern binding
fragment, so the shared form `destructure` expands to plain definitions.
`(low, high) = bounds measurements` becomes a hidden definition of the pair (its
name comes from hygiene, so it cannot clash with user names) and one `%define`
per variable, each of which matches the hidden value and returns one component.

The rule that chooses between a definition and a destructuring line looks at the
head of the left side.  A name that is not a constructor in scope starts a
definition, and anything else starts a destructuring binding.
`a ∷ rest = items` destructures, because `_∷_` is a constructor, and it is
rejected as non-exhaustive because it misses `Nil`.

### Signatures

```haskell
syntax binding subject:name ":" annotation:type =
  Form.signature subject annotation
```

A signature gives a binding's type.  It is optional except where a function
takes `Lazy` parameters, which inference never introduces ([types](types.md)).

<!-- example: skip -->
```haskell
area : Shape → Float
foldLeft : (accumulator → a → accumulator) → accumulator → List a → accumulator
_∧_ : Boolean → Lazy Boolean → Boolean
```

The kernel term is `(%signature area (%arrow Shape Float))`.  Mixfix names
appear with their holes in a signature, since the signature is about the value.

### Type declarations

```haskell
syntax binding "type" typeName:name parameters:name* "="
  constructors:("|" constructor:name fields:type*)+ =
  Form.type typeName parameters (Form.constructor constructor fields) ...

syntax binding "type" typeName:name parameters:name* "=" aliased:type =
  Form.typeAlias typeName parameters aliased
```

A `type` line whose right side starts with `|` declares an algebraic data type.
Without a leading `|`, it declares an alias.  A type with one constructor still
writes the `|`.

```haskell
type Shape =
  | Circle Float
  | Rectangle Float Float

type Tree a =
  | Leaf
  | Node (Tree a) a (Tree a)

type Point = { x : Float, y : Float }
type Table key value = List (key, value)
```

`type Tree a = | Leaf | Node (Tree a) a (Tree a)` becomes the kernel binding
`(%data Tree (a) Leaf (Node (Tree a) a (Tree a)))`.  A mixfix constructor is
declared with its full mixfix name followed by its field types, as in
`| _∷_ a (List a)`, and from then on it parses with the fixity in scope for its
spelling.

### Records

```haskell
syntax expression "{" fields:separated(field, ",") "}" =
  Form.record fields

syntax expression "{" record:expression "with" fields:separated(field, ",") "}" =
  Form.update record fields
```

In both rules, `field` stands for `name:name ("=" value:expression)?`.  A field
without `= value` is punned: `{ name, age }` means `{ name = name, age = age }`.
The same rules work in patterns, where a punned field binds a variable of the
field's name.  The empty record `{}` is the unit value.

```haskell
ada = { name = "Ada", age = 36, formal = True }
summary values = { count = length values, total = sum values }
olderAda = { ada with age = 37 }
nothing = {}
```

`{ name = "Ada", age = 36 }` becomes `(%record (name "Ada") (age 36))`, and the
update becomes `(%update ada (age 37))`.  Records are structural, and an update
may only change fields the record already has ([types](types.md)).

### Projection and local open

```haskell
syntax expression record:expression "." field:name =
  Form.field record field

syntax expression module:expression "." body:deferred =
  Form.localOpen module body
```

Both rules bind tighter than application, so `f record.field` is
`f (record.field)`.  They are the only rules in the standard prelude placed
above application; [notation](notation.md) explains how a rule's level compares
with application.  Modules are records, so qualified names are projections:
`Stack.push` projects the field `push` from the record `Stack`.

When the part after `.` is a parenthesized group, the rule opens the module for
that group only.  The `deferred` hole leaves the group unread, and the group is
read after the module is open, with the module's notation in scope, which is
possible because the group begins at a point the reader has already reached
([notation](notation.md#categories)).

<!-- example: skip -->
```haskell
oldest = people ▷ List.sortBy (a b ⇒ compare b.age a.age) ▷ List.first
hypotenuse a b = Float.(squareRoot (a * a + b * b))
```

`Float.(a * b)` becomes `(%let ((%open Float)) (_*_ a b))`, where `_*_` now
resolves to `Float._*_`.  Kernel terms for projection use `%field`:
`person.name` is `(%field person name)`.

### Lists and pairs

```haskell
syntax expression "[" elements:separated(expression, ",") "]" =
  Form.list elements

syntax pattern "[" elements:separated(pattern, ",") "]" =
  Form.list elements
```

A list literal is a chain of `_∷_` ending in `Nil`, so `[1, 2, 3]` and
`1 ∷ 2 ∷ 3 ∷ Nil` are the same value. `[]` is `Nil`.  In a pattern, `[x, y]`
matches lists of exactly two elements, and `first ∷ rest` matches any non-empty
list.

```haskell
primes = [2, 3, 5, 7]
pairs = [(1, "one"), (2, "two")]

describe =
  | [] ⇒ "empty"
  | [only] ⇒ "one element: " ⧺ show only
  | first ∷ _ ⇒ "starts with " ⧺ show first
```

Inside the brackets, the literal `,` of the rule wins over the operator `_,_`,
so a pair inside a list needs its own parentheses, as in `pairs`.

Pairs need no syntax rule. `_,_` is the constructor of `Pair`, declared
`infix right 0`, so `(a, b)` is `_,_ a b` with grouping parentheses, and
`(a, b, c)` is `(a, (b, c))`.  At the type level, `(Integer, String)` is
`Pair Integer String`.  Although `,` is a delimiter, the name `_,_` still reads
as one name: when `_` holes and parts are written next to each other without
spaces, the reader joins them into one mixfix name.

### Where

```haskell
syntax expression body:expression "where" bindings:bindings =
  Form.where body bindings
```

`where` attaches bindings to the expression before it.  The bindings form one
recursive group, exactly as if they were the lines of a block that ends in
`body`.

```haskell
cost order = subtotal + shipping
  where
    subtotal = foldLeft _+_ 0 order.prices
    shipping = if subtotal > 100 then 0 else 10
```

The kernel term is
`(%let ((%define subtotal ...) (%define shipping ...)) (_+_ subtotal shipping))`.
Notation is forward-only, and the body comes before the bindings, so a `where`
group may not contain fixity declarations, `syntax` rules, token rules or
`open`.  The compiler reports such a line as an error at the binding.

### Annotation

```haskell
syntax expression "(" subject:expression ":" annotation:type ")" =
  Form.annotate subject annotation
```

A type annotation is written inside parentheses, so `:` never needs a precedence
of its own.

```haskell
empty = ([] : List Integer)
count items = (length items : Integer)
```

`([] : List Integer)` becomes `(%annotate Nil (List Integer))`.  The same rule
applies in patterns, so a parameter can carry its type, as in
`(expression : Syntax)`.

### Open, hide and alias

```haskell
syntax binding "open" module:expression = Form.open module
syntax binding "hide" names:(name | string)+ = Form.hide names
syntax binding "alias" newName:name existingName:name = Form.alias newName existingName
```

`open` brings a module's values, types and notation into scope for the rest of
the block.  `hide` removes names, and with a string argument it removes every
syntax rule in scope that contains that literal token, so `hide "where"` turns
off the `where` rule for the rest of the block. `alias` copies a value and its
fixity under a new name at that point, so a later redefinition of the old name
does not affect the alias.

```haskell
open Float
hide _⨾_ _∘_
hide "where"
alias andThen _▷_
```

The kernel terms are `(%open Float)`, `(%hide _⨾_ _∘_)` and
`(%alias andThen _▷_)`.  [Modules](modules.md) covers what `open` brings in and
how conflicts are reported, and [notation](notation.md) covers aliases and the
reader-level `%token alias`.

### Fixity declarations

```haskell
syntax binding "infix" "left" level:integer operators:name+ = Form.fixity left level operators
syntax binding "infix" "right" level:integer operators:name+ = Form.fixity right level operators
syntax binding "infix" level:integer operators:name+ = Form.fixity none level operators
syntax binding "prefix" level:integer operators:name+ = Form.fixity prefix level operators
syntax binding "postfix" level:integer operators:name+ = Form.fixity postfix level operators
```

A fixity declaration attaches a level and an associativity to a spelling for the
rest of the block.  Higher levels bind tighter. `infix` without `left` or
`right` is non-associative, so chaining it is a parse error.

```haskell
infix left 6 _<+>_
v <+> w = { x = Float.(v.x + w.x), y = Float.(v.y + w.y) }

postfix 11 _!
n ! = if n == 0 then 1 else n * (n - 1) !
```

`infix left 6 _<+>_` becomes `(%fixity left 6 _<+>_)`.  The general rules for
levels, mixed associativity and conflicting fixities are in
[notation](notation.md).

### Macros

```haskell
syntax binding "macro" macroName:name parameters:pattern+ ":" resultType:type "=" body:block =
  Form.macro macroName parameters resultType body
```

A `macro` line defines a procedural macro, a pure function from `Syntax` to
`Syntax` that runs at compile time.  It expands to the kernel's `%macro`.

```haskell
macro twice (expression : Syntax) : Syntax =
  quote (unquote expression, unquote expression)
```

[Macros](macros.md) covers quoting, hygiene, phases and the purity rules.

### Summary of rules

| Rule | Example | Shared form | Kernel term |
|---|---|---|---|
| Lambda | `x ⇒ x + 1` | `lambda` | `%lambda` |
| Multi-clause lambda | `\| None ⇒ 0 \| Some v ⇒ v` | `lambda` | `%lambda` with several `%clause` |
| Definition | `size Leaf = 0` | `define` | `%define` |
| Destructuring | `(a, b) = pair` | `destructure` | `%define` per variable |
| Signature | `size : Tree a → Integer` | `signature` | `%signature` |
| Data type | `type Option a = \| None \| Some a` | `type` | `%data` |
| Type alias | `type Point = { x : Float }` | `typeAlias` | None; uses are replaced by the aliased type |
| Record | `{ name = "Ada" }` | `record` | `%record` |
| Record update | `{ ada with age = 37 }` | `update` | `%update` |
| Projection | `ada.name` | `field` | `%field` |
| Local open | `Float.(a * b)` | `localOpen` | `%let` with `%open` |
| List | `[1, 2]` | `list` | `_∷_` applications ending in `Nil` |
| Where | `x where x = 1` | `where` | `%let` |
| Annotation | `(x : Integer)` | `annotate` | `%annotate` |
| Open | `open Float` | `open` | `%open` |
| Hide | `hide _⨾_` | `hide` | `%hide` |
| Alias | `alias andThen _▷_` | `alias` | `%alias` |
| Fixity | `infix left 6 _+_` | `fixity` | `%fixity` |
| Macro | `macro twice ... = ...` | `macro` | `%macro` |
| Syntax | `syntax expression ... = ...` | `syntax` | `%syntax` |

Application, literals, names and parentheses have no rule.  The notation parser
handles them directly, and mixfix operators are applications of their mixfix
names, so `a + b` is the application `_+_ a b` in every layer of the tree.

## `match` is a function

`match` is defined in `Standard` as an ordinary value:

```haskell
match : a → (a → b) → b
match subject clauses = clauses subject
```

`match shape | Circle radius ⇒ ... | Rectangle width height ⇒ ...` is the
application of `match` to `shape` and a multi-clause lambda.  Nothing in the
compiler knows the name `match`.  Exhaustiveness checking happens on the
multi-clause lambda, which is where the patterns are.  Since `match` is a value,
it can be passed around (`map (match point) handlers`) and shadowed like any
other name.

The standard surface has no `fn` or `lambda` keyword, because `⇒` already reads
as a function and every extra keyword is one more name a user cannot easily take
for a variable.  A program or library that prefers a leading keyword can add one
with a single rule:

```haskell
syntax expression "lambda" patterns:pattern+ "⇒" body:block =
  Form.lambda (Form.clause patterns body)

square = lambda x ⇒ x * x
```

The hole `patterns` splices its patterns, so `lambda x ⇒ x * x` builds
`(Form.lambda (Form.clause x (_*_ x x)))`, the same shared form as `x ⇒ x * x`,
and the two spellings are interchangeable and the surface converter prints
either one.  With the optional
`Unicode` module, `%token alias "λ" "lambda"` makes `λ x ⇒ x * x` read the same
way.

## Operators

Every operator is a mixfix name bound to a value in `Standard`, and its
precedence is a fixity declaration in `Standard.Notation`.  Higher levels bind
tighter, and application binds tighter than every level.

| Level | Associativity | Operators | Bound to | Note |
|---|---|---|---|---|
| 0 | right | `_,_` | Constructor of `Pair` | Lowest, so `(x + 1, y * 2)` needs no inner parentheses |
| 0 | prefix | `if_then_else_` | Function with two `Lazy` branches | The last hole is open at level 0, so `else if` chains and `else b + 1` takes the whole sum |
| 1 | left | `_▷_` | `x ▷ f = f x` | Pipelines sit below logic and comparison: `items ▷ map price ▷ sum` |
| 2 | right | `_∨_` | Function with a `Lazy` right operand | Evaluates the right side only when the left is `False` |
| 3 | right | `_∧_` | Function with a `Lazy` right operand | Binds tighter than `∨`, as in most languages |
| 4 | none | `_==_ _≠_ _<_ _≤_ _>_ _≥_` | Built on `%equal` and `%compare` | Non-associative, so `a == b == c` is a parse error |
| 5 | right | `_∷_` | Constructor of `List` | `x ∷ y ∷ rest` is `x ∷ (y ∷ rest)` |
| 5 | right | `_⧺_` | `%string.append` | String concatenation; lists use `List.append` |
| 6 | left | `_+_ _-_` | `%integer.add`, `%integer.subtract` | Integer only; floats use `Float` |
| 7 | left | `_*_ _/_` | `%integer.multiply`, `%integer.divide` | `_/_` aborts on a zero divisor |
| 9 | right | `_⨾_ _∘_` | `f ⨾ g = x ⇒ g (f x)`, `f ∘ g = x ⇒ f (g x)` | Composition: `map (show ∘ double) items` |
| 10 | prefix | `-_` | `negate` | Negation, tighter than every infix operator: `- x * y` is `(- x) * y` |

Level 8 is unused, which leaves room for a user's power operator between
multiplication and composition.  At the type level, `_→_` is `infix right 1`,
and `_,_` at level 0 builds pair types, so `(Integer, String) → Integer` is
`Pair Integer String → Integer`.

Each operator above has its main spelling, and the ones written with more than
one ASCII character in other languages have an ASCII shorthand: `->`, `=>`,
`<=`, `>=`, `!=`, `&&`, `||`, `::`, `++`, `|>`, `<<` and `>>`, as
[notation](notation.md#main-spellings-and-shorthands) lists.  The examples in
these documents use the main spellings, as `mlisp format` writes them, and a
program may write the shorthands instead.

`_⧺_` works on strings only, because there is no overloading yet and the most
common use of `⧺` in examples is building text.  Once overloading is settled
([open questions](open-questions.md)), `_⧺_` may cover lists as well.

## Core types

```haskell
type Boolean = | False | True
type Integer = %integer
type Float = %float
type String = %string
type List a = %list a -- Nil is %nil, _∷_ is %cons
type Option a = | None | Some a
type Result error value = | Failure error | Success value
type Pair a b = | _,_ a b
type Lazy a = %lazy a
type Ordering = | Less | Equal | Greater
type Unit = {}
```

`Integer` has arbitrary precision. `Float` is IEEE 754 binary64. `String` is
immutable UTF-8 text, and `String.length` counts Unicode code points. `List`,
`Option`, `Result`, `Pair` and `Ordering` are ordinary algebraic data types, so
they can be matched, and `_∷_` and `_,_` are mixfix constructors.  Unit is the
empty record `{}`, both as a type and as its only value, and `Unit` is an alias
for it.

`Syntax` is the type that `quote` produces and macros consume:

```haskell
type Syntax =
  | Name String
  | IntegerLiteral Integer
  | FloatLiteral Float
  | TextLiteral String
  | Group (List Syntax)
```

A `Syntax` value also carries a source span and hygiene scopes that programs
cannot build by hand, so the type comes from the kernel and the prelude only
names it and its constructors.  [Macros](macros.md) describes it.

### Conditionals and logic are functions

`if_then_else_`, `_∧_` and `_∨_` are library functions.  They can skip
evaluating a branch because their signatures declare `Lazy` parameters: the
caller wraps the argument in a memoized thunk, and the body forces it where a
plain value is needed ([types](types.md)).

```haskell
if_then_else_ : Boolean → Lazy a → Lazy a → a
if True then t else _ = t
if False then _ else e = e

_∧_ : Boolean → Lazy Boolean → Boolean
True ∧ b = b
False ∧ _ = False

_∨_ : Boolean → Lazy Boolean → Boolean
True ∨ _ = True
False ∨ b = b

not : Boolean → Boolean
not True = False
not False = True
```

The signatures are required.  Inference never introduces `Lazy`, so without them
both branches of every `if` would be evaluated. `else if` needs no rule of its
own:

```haskell
sign n =
  if n > 0 then 1
  else if n < 0 then - 1
  else 0
```

## Value layer

The value layer below is a sketch.  The names and argument orders are the
intended ones, and the final library may add functions.  List functions are
available unqualified and as `List.name`.  The other modules' functions are
qualified, because without overloading `length` can only have one type. `negate`
is also unqualified, since `-_` is bound to it.

<!-- example: skip -->
```haskell
-- General
identity : a → a
constant : a → b → a
flip : (a → b → c) → b → a → c
show : a → String                    -- Any type without functions
abort : String → a                   -- Ends the program with a message
compare : a → a → Ordering          -- Any type without functions
minimum : a → a → a
maximum : a → a → a

-- List
length : List a → Integer
isEmpty : List a → Boolean
reverse : List a → List a
append : List a → List a → List a
concatenate : List (List a) → List a
map : (a → b) → List a → List b
flatMap : (a → List b) → List a → List b
filter : (a → Boolean) → List a → List a
foldLeft : (accumulator → a → accumulator) → accumulator → List a → accumulator
foldRight : (a → accumulator → accumulator) → accumulator → List a → accumulator
first : List a → Option a
rest : List a → Option (List a)
last : List a → Option a
take : Integer → List a → List a
drop : Integer → List a → List a
find : (a → Boolean) → List a → Option a
any : (a → Boolean) → List a → Boolean
all : (a → Boolean) → List a → Boolean
contains : a → List a → Boolean
zip : List a → List b → List (a, b)
unzip : List (a, b) → (List a, List b)
range : Integer → Integer → List Integer   -- Lower bound included, upper bound excluded
sum : List Integer → Integer
product : List Integer → Integer
sort : List a → List a
sortBy : (a → a → Ordering) → List a → List a

-- Option
Option.map : (a → b) → Option a → Option b
Option.andThen : (a → Option b) → Option a → Option b
Option.withDefault : a → Option a → a
Option.isSome : Option a → Boolean
Option.isNone : Option a → Boolean
Option.toList : Option a → List a

-- Result
Result.map : (value → other) → Result error value → Result error other
Result.mapFailure : (error → other) → Result error value → Result other value
Result.andThen : (value → Result error other) → Result error value → Result error other
Result.withDefault : value → Result error value → value
Result.toOption : Result error value → Option value

-- String
String.length : String → Integer
String.append : String → String → String
String.concatenate : List String → String
String.join : String → List String → String
String.split : String → String → List String
String.slice : Integer → Integer → String → String
String.contains : String → String → Boolean
String.startsWith : String → String → Boolean
String.endsWith : String → String → Boolean
String.trim : String → String
String.toUpperCase : String → String
String.toLowerCase : String → String
String.toInteger : String → Option Integer
String.toFloat : String → Option Float

-- Integer
negate : Integer → Integer
Integer.remainder : Integer → Integer → Integer
Integer.absolute : Integer → Integer
Integer.power : Integer → Integer → Integer

-- Pair
Pair.first : (a, b) → a
Pair.second : (a, b) → b
Pair.swap : (a, b) → (b, a)

-- Float
Float._+_, Float._-_, Float._*_, Float._/_ : Float → Float → Float
Float.-_ : Float → Float
Float.squareRoot : Float → Float
Float.power : Float → Float → Float
Float.exponential : Float → Float
Float.logarithm : Float → Float
Float.sine : Float → Float
Float.cosine : Float → Float
Float.absolute : Float → Float
Float.fromInteger : Integer → Float
Float.floor : Float → Integer
Float.ceiling : Float → Integer
Float.round : Float → Integer
Float.truncate : Float → Integer
Float.pi : Float
Float.infinity : Float
Float.isNotANumber : Float → Boolean
```

`show`, `compare`, `minimum`, `maximum`, `contains`, `sort` and the comparison
operators use the same built-in constraint as equality: they accept any type
that contains no functions, and using them on a function type is a type error.
`show` prints a value in the standard surface's literal notation, so
`show [Some 1, None]` is `"[Some 1, None]"`.

## Numbers

### Float arithmetic

Number literals with a decimal point have type `Float`, and literals without one
have type `Integer`.  There are no implicit conversions, so `1 + 2.5` is a type
error.  The standard operators are integer operators. `Float` defines its own
operators under the same spellings, and a program opens it where it needs them:

```haskell
-- Whole block
distance a b =
  open Float
  dx = b.x - a.x
  dy = b.y - a.y
  squareRoot (dx * dx + dy * dy)

-- One expression
average values = Float.(total / fromInteger (List.length values))
  where total = foldLeft Float._+_ 0.0 values
```

`Float` declares its operators with the same fixities as the integer ones, so
opening it never triggers the fixity conflict warning.  Inside `open Float`, the
integer operators are shadowed; `Standard._+_` or `Standard.(...)` reaches them.

Float division by zero follows IEEE 754 and gives an infinity or NaN.  It does
not abort.

### Equality and ordering

`_==_` and `_≠_` compare any two values of the same type structurally. `_<_`,
`_≤_`, `_>_`, `_≥_` and `compare` order them structurally: numbers
numerically, strings by code point, and data types by constructor order and then
field by field, so `False < True` and `None < Some 0`.  Types that contain
functions are rejected at compile time.

<!-- example: skip -->
```haskell
x == y = match (%equal x y)
  | 1 ⇒ True
  | _ ⇒ False

compare x y = match (%compare x y)
  | 0 ⇒ Equal
  | 1 ⇒ Greater
  | _ ⇒ Less

x < y = compare x y == Less
```

The kernel primitives return integers (`%equal` gives `1` or `0`, `%compare`
gives `- 1`, `0` or `1`), so the kernel needs no `Boolean` type of its own.  On
floats, both primitives use the IEEE 754 total order, which keeps `_==_`
reflexive and the order total; `Float.isNotANumber` tests for NaN.

### Negative numbers and division

A number literal starts with a digit, so `-1` is a name, and an unbound one.
Negative numbers are written with the prefix operator: `- 1`.  The compiler's
message for an unbound name such as `-1` suggests `- 1`.  Whether the kernel
should lex `-1` as a literal is an [open question](open-questions.md).

`_/_` on integers is `%integer.divide`, and `Integer.remainder` is
`%integer.remainder`.  Dividing by zero aborts the program.  Aborts cannot be
caught, and a program that wants to avoid one checks the divisor first.

## Overriding the prelude

Every binding in the prelude is an ordinary binding in the outermost scope of a
file, so the usual scoping rules apply to it.

To shadow a name, define it again.  The new definition keeps the fixity of the
spelling, so operators still parse the same way.  Inside a block that redefines
`_+_`, the old operator is still reachable through `Standard`:

```haskell
-- Saturating byte arithmetic for this function only
mixColors a b =
  x + y = minimum 255 Standard.(x + y)
  { red = a.red + b.red, green = a.green + b.green, blue = a.blue + b.blue }
```

To re-rank an operator, declare its fixity again.  The value is unchanged, and
the new precedence applies to the rest of the block.  A module that uses
pipelines inside comparisons can lift `▷` above `==`:

```haskell
infix left 5 _▷_
hasThree items = items ▷ length == 3 -- (items ▷ length) == 3
```

To hide a name or a rule, use `hide`.  Hidden names are unbound for the rest of
the block, and a hidden rule no longer matches, so its literals become ordinary
names again:

```haskell
hide _⨾_ _∘_
hide "where"
where = "somewhere" -- Now an ordinary definition
```

To replace a piece of notation, hide the old rule and define a new one.
Templates are hygienic: names in a template resolve where the rule was defined,
so redefining `match`, `if_then_else_` or `_∷_` in user code never breaks a
prelude rule whose template uses them.

```haskell
-- Haskell-style lambda in this module
syntax expression "\\" patterns:pattern+ "→" body:expression =
  Form.lambda (Form.clause patterns body)

increment = \ x → x + 1
```

The rule's first literal is written `"\\"` because the string escape for a
backslash is `\\`.

### A custom prelude

The manifest's `prelude` key accepts a path.  That file starts with only the
kernel primitives in scope, exactly like `library/standard/`, and whatever it
binds becomes the starting scope of every file in the project.  A minimal
prelude for teaching integer arithmetic fits in a few lines of kernel forms:

<!-- example: file prelude/teaching.mlisp -->
```scheme
(%token comment ";")
; Teaching prelude: integers, Booleans, if, definitions and lambdas
(%data Boolean () False True)

(%define _+_ %integer.add)
(%define _-_ %integer.subtract)
(%define _*_ %integer.multiply)
(%define _==_
  (%lambda (%clause (x y) ((%lambda (%clause (1) True) (%clause (_) False)) (%equal x y)))))
(%signature if_then_else_ (%arrow Boolean (%arrow (%lazy a) (%arrow (%lazy a) a))))
(%define if_then_else_ (%lambda (%clause (True t _) t) (%clause (False _ e) e)))

(%fixity left 6 _+_ _-_)
(%fixity left 7 _*_)
(%fixity none 4 _==_)
(%fixity prefix 0 if_then_else_)

(%syntax binding (subject:name "=" body:block) (%define subject body))
(%syntax binding (function:name patterns:pattern+ "=" body:block)
  (%define function (%lambda (%clause patterns body))))
(%syntax expression (patterns:pattern+ "=>" body:block) (%lambda (%clause patterns body)))
```

```toml
[package]
name = "first-steps"
prelude = "prelude/teaching.mlisp"
```

With it, a student writes:

<!-- example: prelude prelude/teaching.mlisp -->
<!-- example: value 1 -->
```haskell
; Squares and a check
square x = x * x
main = if square 3 == 9 then 1 else 0
```

and nothing else is bound: no lists, no `match`, no `type`, no `syntax`.  The
prelude's rules produce kernel terms directly, without shared forms, so
`mlisp convert` cannot translate code written in it to another surface; it can
still format it and print its kernel terms with `mlisp expand`.  A project that
wants the standard library with a few changes is better served by
`prelude = "standard"` and an ordinary module of overrides that each file opens,
since that keeps conversion and every standard rule available.
`prelude = "none"` gives the kernel alone, which is what the compiler's
kernel-only test suite uses.
