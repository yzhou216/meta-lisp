<!--
SPDX-FileCopyrightText: 2026 Yiyu Zhou <yiyu@yiyuzhou.io>

SPDX-License-Identifier: GPL-3.0-or-later
-->

# Notation

Notation is the part of the grammar that libraries define: `syntax` rules,
mixfix names, fixity, token rules and aliases.  Each piece of notation is a
binding, built from the kernel forms `%syntax`, `%fixity`, `%token`, `%alias`,
`%hide` and `%mixfix` ([kernel](kernel.md)).  The spellings used here (`syntax`,
`infix`, `prefix`, `postfix`, `alias`, `hide`) are the standard prelude's, and
any scope can replace them.  [Prelude](prelude.md) lists the standard rules and
the full operator table.

## Syntax rules

### Form

```haskell
syntax <category> [level N] <pieces> = <template>
```

The kernel form is `(%syntax category N (pieces) template)`.  The standard
prelude has no `lambda` keyword, and anyone can add one with a single rule:

```haskell
syntax expression "lambda" patterns:pattern+ "⇒" body:block = patterns ⇒ body
```

The pieces describe what the rule reads, and the template says what it means.
The template here uses the prelude's `⇒` rule, so `lambda x y ⇒ x + y` means
`x y ⇒ x + y`.  A `syntax` line is a binding, and the rule exists from the next
line to the end of the block.

### Categories

A category names a kind of tree, and a hole of that category reads one of them.

| Category | A hole reads |
|---|---|
| `expression` | An expression; an indented group continues it, as if its lines were on the hole's line |
| `block` | An indented group as a block, when the hole starts at one; otherwise one expression |
| `bindings` | An indented group of bindings, or the rest of the line as one binding |
| `binding` | One binding |
| `pattern` | One pattern; a repeated `pattern` hole reads a pattern list (see [the cover grammar](#the-cover-grammar-for-)) |
| `type` | A type |
| `name` | One name token, including a mixfix name such as `_+_` |
| `integer` | One integer literal |
| `group` | One item, unread: a token, or a parenthesized or bracketed group |
| `deferred` | One parenthesized group, left as text until the expander reaches it, which reads it with the notation in scope there |
| Any other name | A category that rules create, such as the prelude's `field` |

A rule whose category is not in this list creates that category in its scope.  A
hole of a created category tries the rules of that category in scope and has no
other reading.  The standard prelude creates `field` for record literals, with
one rule for `name = expression` and one for a punned `name`.

`group` is a fallback.  When the same text matches a rule through a `group` hole
and another rule through a more specific hole, the more specific rule wins.

A `group` hole reads its item as a raw tree of tokens and groups, with the token
rules in scope where the rule is used.  A `deferred` hole leaves its group as
text instead, so the group can be read with other notation.  The prelude's local
open rule `module:expression "." body:deferred` uses it, so the expander reads
the group of `Float.(a * b)` after it opens `Float`, with the notation of
`Float` in scope.  The projection rule `record:expression "." field:name` reads
`Float.pi`, since `pi` is not a parenthesized group.

### Pieces

The kernel reads pieces with this grammar, whatever token rules are in scope.
Pieces are separated by whitespace.

```text
pieces       = piece { piece } ;
piece        = literal | hole | group [ suffix ] ;
literal      = string ;
hole         = holeName ":" kind | category [ suffix ] ;
kind         = category [ suffix ] | group [ suffix ] | separated ;
group        = "(" alternatives ")" ;
alternatives = pieces { "|" pieces } ;
separated    = "separated" "(" category "," string ")" ;
suffix       = "+" | "*" | "?" ;
```

| Piece | Meaning |
|---|---|
| `"then"` | A literal token: matches one token with this spelling |
| `body:expression` | A hole named `body` of category `expression` |
| `expression` | A hole named after its category |
| `patterns:pattern+` | One or more holes of category `pattern`, collected under `patterns` |
| `("when" guard:expression)?` | An optional group of pieces |
| `clauses:( ... )+` | A repeated group, with one set of inner holes per match |
| `( ... )*` | Zero or more repetitions |
| `elements:separated(expression, ",")` | Zero or more expressions separated by the literal `,`, with an optional trailing `,` |
| `("lambda" \| "λ")` | Alternation; every alternative must bind the same hole names |

A literal piece matches a name, delimiter or bracket token of the same spelling.
A parenthesis always forms a group, so a literal piece cannot match one on its
own; instead, a rule whose pieces begin with `"("` and end with `")"` matches
the contents of one parenthesized group, as in the prelude's annotation rule
`syntax expression "(" expression ":" type ")"`.  A bracketed group keeps its
brackets, so `"["` and `"]"` match them directly.

Repetition is greedy.  A repeated piece stops at the first item that cannot
start another repetition, and in particular at a literal token of the rule being
parsed, so `pattern+` in the `lambda` rule stops at `⇒`.

### Levels

The first and last pieces decide a rule's shape:

| Shape | First piece | Last piece | Example |
|---|---|---|---|
| Closed | Literal | Literal | `"[" elements:separated(expression, ",") "]"` |
| Prefix | Literal | Hole | `"lambda" patterns:pattern+ "⇒" body:block` |
| Postfix | Hole | Literal or non-expression hole | `body:expression "where" bindings:bindings` |
| Infix | Hole | Hole | `left:expression "orElse" right:expression` |

`level N` sets the rule's precedence on the same scale as fixity, with higher
levels binding tighter, and the default is 0.  The last hole of a prefix rule
accepts an operand at level `N` or higher, so prefix rules nest to the right.
The first hole of a postfix rule accepts an operand at level `N` or higher, so
postfix rules chain to the left.  Both outer operands of an infix rule need a
level above `N`; a rule that needs associativity should use a mixfix name and a
fixity declaration instead.  Holes between two literal pieces accept any
expression, as if they were in parentheses.  A rule whose first piece is a
`pattern` hole, such as the prelude's `patterns:pattern+ "⇒" body:block`, reads
that hole through [the cover grammar](#the-cover-grammar-for-), so its level
applies only to its last hole, as for a prefix rule.
`x ⇒ if ready then 1 else 2` is therefore a lambda whose body is the whole
`if`.

`level application` places a postfix rule above application.  Its first hole
then accepts only an atom or the result of another rule at that level.  The
prelude's projection rule uses it, so `f record.field` means `f (record.field)`
and `a.b.c` means `(a.b).c`.

A prefix rule at `level application` is one argument of an application.  Its
last hole reads one argument, an atom with the rules at `level application`
after it, and more arguments may follow the rule.  The prelude's `quote`,
`unquote` and `unquoteSplice` rules use it to take one operand each, so
`quote (unquote function unquote argument)` applies one unquoted tree to
another ([macros](macros.md#quote-and-unquote)).

### Templates

A template is written in the surface in scope at the rule's line and is parsed
there, with each hole name standing for whatever the hole matched.  At a use,
the parser reads each hole's contents in the use-site scope and puts the result
in place of the hole name.  A hole collected by a repeated category, such as
`patterns` in `patterns:pattern+`, splices its items in sequence.  A repeated or
optional group is expanded with `%each`, which the kernel recognizes inside
every template and which repeats a sub-template once per match.  The prelude's
multi-clause lambda, written where the kernel forms are in scope, shows both:

```haskell
syntax expression clauses:("|" patterns:pattern+ guard:("when" condition:expression)? "⇒" body:block)+
  = %lambda (%each clauses (%clause (patterns) (%each guard (%when condition True)) body))
```

A clause without `when` matched the optional group zero times, so its
`%each guard` produces nothing.  Templates produce shared forms or kernel terms,
and every rule can be read backwards, from the produced tree to text, which is
how each surface's printer is derived
([surfaces](surfaces.md)).

### Hygiene

Names written in a template resolve at the rule's definition site, and names in
hole contents resolve at the use site.  A rule keeps its meaning wherever it is
used:

```haskell
syntax expression "unless" condition:expression "then" body:expression "else" other:expression
  = if condition then other else body

check ready =
  if_then_else_ = 0
  unless ready then 1 else 2
```

Inside `check`, `if_then_else_` is shadowed, but the `unless` template still
calls the prelude's `if_then_else_`, because that is the binding in scope where
the rule was written.

Binders that a template introduces are fresh for each expansion, so they never
capture names from the use site:

<!-- example: value (1, 2) -->
```haskell
syntax expression "withDefault" option:expression "or" fallback:expression
  = match option
      | Some value ⇒ value
      | None ⇒ fallback

orElse option value = withDefault option or value

main = (orElse (Some 1) 0, orElse None 2)
```

The template's `value` and the parameter `value` in `orElse` are different
variables: the fallback is the parameter.  The kernel implements this with sets
of scopes
([macros](macros.md)).

### Rules are scoped bindings

A rule is visible from the line after its `syntax` line to the end of the
enclosing block, including nested blocks, and an inner block can add rules of
its own.  A file that ends in bindings exports its rules, `open` brings them
into a block, and a local open such as `Module.( ... )` brings them into one
group.  `hide` removes rules and other notation from the rest of a block:

```haskell
hide syntax expression "unless" "then" "else"
hide fixity _<+>_
hide token comment "--"
hide insert
```

A rule is named for `hide` by its category and its literal tokens in order; the
line hides every rule in scope that has exactly those. `hide name` hides a value
and leaves the fixity of its spelling alone.

## How parsing works

### One table of rules

The notation parser is a Pratt parser extended for mixfix operators, following
Danielsson and Norell, "Parsing Mixfix Operators" (Implementation and
Application of Functional Languages, 2008).  Each scope has one table. `syntax`
rules enter it directly, and each fixity declaration for a mixfix spelling
enters it as a rule whose template applies the name to the operands:
`infix left 6 _+_` acts as a left-associative infix rule indexed by `+` that
produces `_+_ a b`, and `prefix 0 if_then_else_` acts as a prefix rule indexed
by `if`.  Danielsson and Norell order precedences as a directed acyclic graph;
Meta Lisp uses integer levels, a total order, with application above every
level.  The relative declarations proposal would allow graph-shaped orders
([open questions](open-questions.md)).

### Rules that start with a literal and rules that start with a hole

Rules that start with a literal token (closed and prefix shapes) are indexed by
that literal.  Rules that start with a hole (postfix and infix shapes) are
indexed by the literal that follows the hole.  Rules that share leading literals
are merged into a tree, so the parser never backtracks over a literal.  Reading
an expression that must have level `m` or higher goes like this:

1. If the next item is a token that starts a rule in scope, parse that rule.
   Otherwise read an atom: a name, a literal, a parenthesized group (read as a
   new expression), or a bracketed group (read by the rule that matches its
   brackets).
2. While the next item is indexed by a rule at `level application`, apply it.
3. While the next item can start an atom, read one, apply step 2 to it, and
   apply the expression so far to it.  A prefix rule may appear here as the last
   argument, because its last hole takes everything to its right;
   `match shape | Circle radius ⇒ ...` applies `match` to `shape` and to the
   clause lambda.
4. While the next item is indexed by a rule whose level and associativity allow
   it at `m`, parse the rest of that rule with the expression so far as its
   first hole.

An item cannot start an atom when it is a literal token of a rule currently
being parsed, or an operator part.  A name is an operator part when a fixity
declaration in scope uses it as a part of a mixfix spelling, unless a nearer
binding of the plain name shadows that declaration.

### The cover grammar for `⇒`

The rule `patterns:pattern+ "⇒" body:block` starts with pattern holes, but
nothing before the `⇒` shows that a lambda has begun.  The parser therefore
reads the text as an expression, and when it reaches `⇒` it takes everything
read since the nearest of these points and reinterprets it as a pattern list:
the start of the enclosing group, the start of the enclosing hole, or the start
of the current continuation line.  This is a cover grammar, the technique
JavaScript uses for arrow functions.

Reinterpretation turns names into variable or constructor patterns, `_` into the
wildcard, literals into literal patterns, and operator applications of mixfix
constructors into constructor patterns, so `head ∷ tail ⇒ ...` has one
pattern.  Whether a name is a constructor is settled by scope after parsing, and
a pattern list is then split by constructor arity: a constructor with `n` fields
takes the next `n` patterns.

| Left of `⇒` | Patterns |
|---|---|
| `x y` | `x`, `y` |
| `Circle radius` | `(Circle radius)` |
| `Nil ys` | `Nil`, `ys` |
| `Some x None` | `(Some x)`, `None` |
| `(x, y) rest` | `(_,_ x y)`, `rest` |
| `head ∷ tail` | `(_∷_ head tail)` |

An expression with no pattern reading is an error, for example `x + 1 ⇒ x` when
`_+_` is a function.  Binding lines use the same mechanism: the left side of `=`
is read as an expression and reinterpreted.  If its head is a constructor, the
line destructures; otherwise it defines the head. `x ▷ f = f x` reads
`_▷_ x f` and defines `_▷_`, `(low, high) = bounds` binds `low` and `high`,
and `size = 3` defines `size` with no patterns.

## Mixfix names

A mixfix name consists of parts and holes, where each `_` is a hole: `_+_` has
one part and two holes, `if_then_else_` has three parts and three holes, `-_` is
prefix, `_!` is postfix, and `_?_:_` has two parts.  To the reader a mixfix name
is an ordinary name token.  It gets an operator form only from a fixity
declaration, and the declaration's kind must fit its shape: `infix` needs holes
at both ends, `prefix` needs a part first and a hole last, and `postfix` needs a
hole first and a part last.  Two adjacent holes are an error.  A name with parts
at both ends, such as `max_value`, can never be an operator and is an ordinary
name.

The name itself is the function value, curried in the order of its holes:

```haskell
numbers = [1, 2, 3]
ready = True

total = foldLeft _+_ 0 numbers
negated = map -_ numbers
choose = if_then_else_ ready
```

`_+_ 1` is the function `x ⇒ 1 + x`.  There are no operator sections as in
Haskell; a function that subtracts 1 is written `x ⇒ x - 1`.

Definitions may use the operator form on the left side, through the cover
grammar:

```haskell
x ▷ f = f x
True ∧ b = b
False ∧ _ = False
if True then t else _ = t
if False then _ else e = e
```

Constructors can be mixfix names, as the prelude's `_∷_` is.  A `type` line
declares them by name, and patterns and expressions use the operator form:

```haskell
type Stream a = | End | _:>_ a (Stream a)
infix right 5 _:>_

count stream = match stream
  | End ⇒ 0
  | _ :> rest ⇒ 1 + count rest

three = count (1 :> 2 :> 3 :> End)
```

A lone `_` is the wildcard pattern.  In an expression it is an error: "`_` is a
wildcard and has no value".

## Fixity

### Declarations

| Standard form | Kernel form | Meaning |
|---|---|---|
| `infix left N names` | `(%fixity left N names)` | `a op b op c` is `(a op b) op c` |
| `infix right N names` | `(%fixity right N names)` | `a op b op c` is `a op (b op c)` |
| `infix N names` | `(%fixity none N names)` | `a op b op c` is an error |
| `prefix N names` | `(%fixity prefix N names)` | Operand at level `N` or higher |
| `postfix N names` | `(%fixity postfix N names)` | Operand at level `N` or higher |

Levels are non-negative integers, and higher levels bind tighter.  For a
left-associative operator at level `N`, the left operand needs level `N` or
higher and the right operand a level above `N`; right associativity mirrors
this, and a non-associative operator needs levels above `N` on both sides.  An
atom or an application counts as higher than every level.  Holes between two
parts, such as the condition of `if_then_else_`, accept any expression.

Application binds tighter than every operator, and projection binds tighter than
application:

| Text | Meaning |
|---|---|
| `f x + g y` | `(f x) + (g y)` |
| `- f x` | `- (f x)` |
| `f record.field` | `f (record.field)` |
| `f - x` | `_-_ f x`; write `f (- x)` to negate the argument |
| `if a then b else if c then d else e` | The last hole of `if_then_else_` is open at level 0, so `else if` nests |

### Fixity belongs to the spelling

A fixity declaration is a scoped binding for a spelling, separate from the value
bound to the name.  Shadowing `_+_` with a new value keeps its precedence, and
redeclaring the fixity of `_+_` keeps its value.  Modules export fixity
declarations with their other bindings, and `open` brings them in.  One fixity
per spelling applies in expressions, patterns and types alike, so `_,_` at
`infix right 0` builds pairs, pair patterns and pair types.

When `open` brings in a fixity that differs from the one already in scope for
that spelling, the later declaration wins for the rest of the block, and the
compiler warns.  Whether this should be an error instead is an
[open question](open-questions.md).

### Errors

Chaining a non-associative operator is a parse error: with `infix 4 _==_`,
`a == b == c` is rejected.  Mixing a left-associative and a right-associative
operator at one level without parentheses is a parse error, and so is applying a
prefix and a postfix operator of the same level to one operand.  These errors
can only come from operators at the same level, so parentheses always fix them.

A fixity declaration is a binding line, so fixity cannot change in the middle of
an expression.  The one point where notation changes inside an expression is a
local open, `Module.( ... )`, and its notation covers the whole group.

### Examples

Shadowing an operator in one block keeps its precedence:

```haskell
dot (x1, y1) (x2, y2) =
  _+_ = Float._+_
  _*_ = Float._*_
  x1 * x2 + y1 * y2
```

The last line still reads as `(x1 * x2) + (y1 * y2)` because the fixity of `_*_`
and `_+_` did not change; only the values did.

Changing a precedence in one block keeps the meaning:

```haskell
leftToRight a b c =
  infix left 7 _+_
  a + b * c
```

`_+_` and `_*_` are now both left-associative at level 7, so the body is
`(a + b) * c`, still with integer addition.  Outside the block, `+` is back at
level 6.

A new mixfix operator needs a fixity, and here also a signature:

```haskell
infix right 1 _?_:_
_?_:_ : Boolean → Lazy a → Lazy a → a
True ? whenTrue : _ = whenTrue
False ? _ : whenFalse = whenFalse

safeDivide x y = y == 0 ? 0 : x / y
```

`==` is at level 4, so the condition is `y == 0`, and right associativity lets
`a ? b : c ? d : e` nest to the right.  The signature is required: `Lazy`
parameters are never inferred, so without it both branches would be evaluated
before the call, and `safeDivide 1 0` would abort on `1 / 0`
([types](types.md)).  Level 1 is shared with `infix left 1 _▷_`, so
`ready ? f : g ▷ h` is an error until parentheses are added.

A `where` rule puts bindings after the expression that uses them.  It takes one
line, with a template that builds the shared form `Form.where`, as the prelude's
own rule does, and the two definitions after it use it:

<!-- example: value (25, 2) -->
```haskell
syntax expression body:expression "where" definitions:bindings = Form.where body definitions

sumOfSquares a b = square a + square b
  where square x = x * x

average numbers = total / size
  where
    total = sum numbers
    size = length numbers

main = (sumOfSquares 3 4, average [1, 2, 3])
```

The rule is postfix at level 0, so its first hole takes the whole expression
`square a + square b`.  The `bindings` hole reads the rest of the line as one
binding, or an indented group as several.  The bindings form a recursive group
like any block.

## Forward-only notation scope

A `syntax` rule, fixity declaration, token rule or `open` affects only the text
after it.  Value bindings in a block are still mutually recursive, and only
notation is forward-only.  A file can therefore be read in one pass: when the
parser reaches a line, every notation that applies to it is already known.

Notation bindings are not allowed inside `where`, because the body they would
affect comes before them.  A block that needs local notation for its body puts
the declaration above the body:

<!-- example: error misplaced-form -->
```haskell
-- Rejected: the declaration would apply to text that was already read
weighted a b c = a + b * c
  where infix left 7 _+_
```

```haskell
-- Accepted
weighted a b c =
  infix left 7 _+_
  a + b * c
```

### The sequential reader

The reader lexes with the token rules of the current scope, and the scope
changes only at points it has already read: after a binding line, or at the
start of a `Module.( ... )` group, where the module is already compiled because
imports are acyclic.  The parser drives the reader one logical line at a time
and updates the token rules after each notation binding.  This is why comment
syntax can change in the middle of a file, and why comments may contain
parentheses: the reader recognizes a comment before it looks for grouping.

## Contextual literal tokens

A literal token is special only while its rule is being parsed. `then`, `else`,
`with` and `when` are ordinary names everywhere else, so `then = 3` is a legal
binding.  Inside the parse of `if_then_else_`, the literal part wins over a
same-spelled name, so `if ready then then else 0` is an error.  Parentheses
start a new expression, where the enclosing rule's literals do not apply:

```haskell
then = 3
value ready = if ready then (then) else 0
```

A literal that starts a rule follows ordinary shadowing.  If the nearest binding
of `if` in scope is a value, `if` reads as that value, and the compiler warns
that the binding hides the rule `if_then_else_` for the rest of the block.  An
indexing literal of a postfix or infix rule, such as `where`, applies only after
a complete operand.  Collisions between contextual literals of different rules
are an [open question](open-questions.md).

## Aliases

There are three ways to give notation a second spelling, and they differ in what
they follow when the original is redefined later.

`alias newName existingName` (kernel `%alias`) copies the value, and the fixity
when both names are mixfix names of the same shape, at that point.  If
`existingName` is shadowed later, the alias keeps the old meaning:

```haskell
alias _plus_ _+_
_+_ = Float._+_
three = 1 plus 2
```

`three` is 3, using integer addition, because `_plus_` copied the earlier `_+_`.

`%token alias "λ" "lambda"` works in the reader: every `λ` token in scope is
read as if `lambda` had been written, so it follows every later change to
`lambda`, whether value, fixity or rule.

Alternation inside one rule, `("lambda" | "λ")`, gives that rule two literal
spellings and affects nothing else.

| Later change to the original | `alias` | `%token alias` | Alternation |
|---|---|---|---|
| Value shadowed | Keeps the old value | Follows the new value | Not affected; literals are not values |
| Fixity redeclared | Keeps the old fixity | Follows the new fixity | Not affected |
| Rule hidden or replaced | Not affected; the alias is a value | Follows the new rule | Both spellings go with the rule |
| Scope | From the next line to the end of the block | From the next line to the end of the block | That rule only |

### Main spellings and shorthands

The language encourages Unicode symbols without requiring them.  Every symbol of
the standard library has one main spelling, which is Unicode, and may have ASCII
shorthands, which are token aliases of it: the reader reads `<=` as `≤`, so a
program written either way compiles to the same terms, and `_<=_` names `_≤_` as
well.  The prelude defines the operators under their main spellings, and both
bundled preludes start with the shorthands, which the bundled module
`standard/symbols` declares:

| Main spelling | Shorthand | Main spelling | Shorthand |
|---|---|---|---|
| `→` | `->` | `⇒` | `=>` |
| `≤` | `<=` | `≥` | `>=` |
| `≠` | `!=` | `∧` | `&&` |
| `∨` | `\|\|` | `∷` | `::` |
| `⧺` | `++` | `▷` | `\|>` |
| `∘` | `<<` | `⨾` | `>>` |

Symbols that ASCII already writes in one character, such as `+`, `<` and `=`,
have no other spelling, and neither does `==`.

The formatter writes the main spelling of every symbol, so `mlisp format` turns
`x <= y` into `x ≤ y`.  Setting `unicode-symbols = false` in the `[format]`
table of the manifest turns that off: the formatter then keeps each symbol as
the source spelled it, shorthand or not.  The printers, `mlisp types` and
diagnostics always use the main spellings.

## Token rules

Comment, delimiter, bracket and alias rules are bindings like the others
([kernel](kernel.md) gives their lexical effect).  A token rule takes effect at
the next logical line and lasts to the end of the enclosing block, nested blocks
included.  The standard prelude spells `%token` as `token`.  A module exports
its token rules, `open` adds them to a block, and `hide token` removes one:

<!-- example: unformatted -->
```haskell
token comment "#"
# From here on, "#" starts a comment as well as "--"
total = 1 + 2   # Like this
hide token comment "#"
```

`open` adds token rules to the ones in scope and does not remove any.
[Surfaces](surfaces.md) describes how a module that switches to the Lisp surface
replaces the standard surface's rules.

## Mixfix off

`%mixfix off` turns off operator parsing for the rest of a block.  Fixity
declarations still bind and export, but the parser reads operator parts as plain
names in prefix position, so `(< a b)` is an application of `<`.  `syntax` rules
still apply, so projection and qualified names keep working.

In a scope with mixfix off, a name that is not bound resolves to the unique
mixfix name in scope whose first part is that name: `*` to `_*_`, `if` to
`if_then_else_`, `∷` to `_∷_`.  Bound names come first, so a scope settles a
collision by binding the short name.  When two mixfix names share the first
part, as `_-_` and `-_` do, an unbound `-` is an error that names both; the Lisp
layer binds `-` to `_-_` and `negate` to `-_`.  The rule applies in patterns as
well, so `(∷ head tail)` is a pattern for `_∷_`.  The parser applies the rule
while it builds the shared tree, so `(- a b)` and `a - b` produce the same tree.
[Surfaces](surfaces.md) covers the Lisp surface.

## Diagnostics

Notation errors name the rule or operator involved, its fixity, and the scope it
came from.  They use whole words, like the rest of the language.

```text
parse

  error: `==` cannot be chained
   ╭─[statistics.mlisp:8:11]
 7 │
 8 │   valid = a == b == c
   ·           ─────┬─────
   ·                ╰── `_==_` is declared `infix 4` (non-associative) in Standard.Notation, opened by the prelude
   ╰────
  help: write `a == b ∧ b == c`, or add parentheses
```

```text
parse

  error: `+` and `<>` cannot be mixed without parentheses
    ╭─[main.mlisp:12:3]
 11 │
 12 │   a + b <> c
    ·   ─────┬────
    ·        ╰─┤ `_+_` is `infix left 6`, from Standard.Notation, opened by the prelude
    ·          │ `_<>_` is `infix right 6`, declared at main.mlisp:3
    ╰────
  help: write `(a + b) <> c` or `a + (b <> c)`
```

```text
parse

  error: the rule `if_then_else_` expected `else`, but the line ended
   ╭─[main.mlisp:5:3]
 4 │
 5 │   if ready then start
   ·   ─────────┬─────────
   ·            ╰── `if_then_else_` is `prefix 0`, from Standard.Notation, opened by the prelude
   ╰────
```

```text
ambiguous-syntax

  error: two syntax rules match `unless done then stop`
   ╭─[main.mlisp:9:3]
 8 │
 9 │   unless done then stop
   ·   ──────────┬──────────
   ·             ╰─┤ rule 1, syntax expression "unless" condition:expression "then" body:expression, from Control.Syntax, opened at main.mlisp:2
   ·               │ rule 2, the same pieces, from Loop.Syntax, opened at main.mlisp:3
   ╰────
  help: hide one with `hide syntax expression "unless" "then"` after the second open
```

```text
misplaced-form

  error: `infix` cannot appear in a `where` block
    ╭─[main.mlisp:10:9]
  9 │
 10 │         infix left 6 <+>
    ·         ────────┬───────
    ·                 ╰── notation applies only to text after it, and the body of `where` comes before it
    ╰────
  help: move the declaration above the expression
```

```text
not-a-pattern

  error: the left side of `⇒` is not a pattern
   ╭─[main.mlisp:4:8]
 3 │
 4 │   map (x + 1 ⇒ x) numbers
   ·        ──┬──
   ·          ╰── `_+_` is a function from Standard, and only constructors can appear in patterns
   ╰────
```

```text
open-fixity

  warning: `open Vector.Syntax` changes the fixity of `_*_`
   ╭─[main.mlisp:7:3]
 6 │
 7 │   open Vector.Syntax
   ·   ─────────┬────────
   ·            ╰─┤ before, `infix left 7 _*_`, from Standard.Notation
   ·              │ after, `infix right 8 _*_`, from Vector.Syntax, until the end of this block
   ╰────
```

```text
unbound-name

  error: `<+>` is not bound
   ╭─[main.mlisp:3:11]
 2 │
 3 │ total = a <+> b
   ·           ─┬─
   ·            ╰── no fixity declaration in scope has `<+>` as a part, so it was read as a plain name
   ╰────
```
