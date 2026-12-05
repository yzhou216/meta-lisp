<!--
SPDX-FileCopyrightText: 2026 Yiyu Zhou <yiyu@yiyuzhou.io>

SPDX-License-Identifier: GPL-3.0-or-later
-->

# Kernel

The kernel is the part of Meta Lisp that lives in the compiler.  It has two
pieces: a reader, which turns text into a tree using a fixed lexical grammar and
a layout rule, and a small core calculus of forms whose names start with `%`.
Every keyword, operator, comment marker and bracket that a programmer normally
sees comes from a library written on top of it.  [Goals](goals.md) explains why
the kernel is this small, [notation](notation.md) covers the `syntax` rules and
fixity built on the reader, and [prelude](prelude.md) shows the standard library
written in these forms.

The reader is sequential.  It lexes with the token rules in scope at the current
point of the file, and those rules change only at points it has already read.
The lexical grammar is therefore always relative to a scope: the parts the
kernel fixes, plus the comment, delimiter, bracket and alias rules that the
scope has declared.

## Lexical grammar

### Whitespace

Source files are UTF-8, and invalid UTF-8 is an error.  The space character and
the newline separate tokens.  A carriage return directly before a newline counts
as part of the newline.  A tab between tokens is whitespace.  A tab in the
indentation at the start of a line is an error, because indentation is measured
in spaces (see [layout](#layout)).  Any other control character outside a string
literal is an error.

### Parentheses

`(` and `)` are single tokens in every scope, and they always group.  No token
rule can change them, and no name, delimiter, bracket or comment marker can
contain them.  The reader checks that parentheses balance and that they nest
properly with declared brackets.  Comment text may contain parentheses, because
the reader skips a comment before it looks for grouping.

### String literals

A string literal starts with `"` and ends at the next `"` that is not escaped.
These escapes exist:

| Escape | Character |
|---|---|
| `\"` | Quotation mark |
| `\\` | Backslash |
| `\n` | Newline (U+000A) |
| `\t` | Tab (U+0009) |
| `\u{...}` | The Unicode scalar value given by one to six hexadecimal digits |

Any other backslash sequence is an error, and so is a `\u{...}` that names a
surrogate or a value above `10FFFF`.  A raw newline inside a string literal is
an error; write `\n` instead.  A raw tab is allowed.  A string literal is a
token of its own, so a name directly before it ends at the `"`: `f"text"` is the
name `f` followed by a string.  Other escapes and literal forms are listed in
[open questions](open-questions.md).

### Number literals

A token that starts with an ASCII digit is a number literal:

```text
number   = integer | float ;
integer  = digits ;
float    = digits "." digits [ exponent ] ;
exponent = ( "e" | "E" ) [ "+" | "-" ] digits ;
digits   = digit { digit } ;
digit    = "0" | "1" | "2" | "3" | "4" | "5" | "6" | "7" | "8" | "9" ;
```

The reader takes the longest prefix that matches `number`.  The character after
that prefix must end the token: whitespace, a parenthesis, `"`, the end of the
file, or the start of a declared delimiter, bracket or comment marker.  Anything
else is the error "malformed number literal".

| Text | Result |
|---|---|
| `42` | Integer 42 |
| `007` | Integer 7 (leading zeros are allowed and mean nothing) |
| `3.14` | Float |
| `6.02e23`, `1.5E-3` | Float |
| `3.14.x` with `.` a delimiter | Float `3.14`, delimiter `.`, name `x` |
| `1.x` with `.` a delimiter | Integer `1`, delimiter `.`, name `x` |
| `1e10` | Error: a float needs digits on both sides of the point |
| `3x`, `1_000`, `0x1F` | Error: malformed number literal |

An integer literal denotes an arbitrary precision `%integer`.  A float literal
denotes the nearest IEEE 754 binary64 value, rounding ties to even; a literal
whose value overflows to infinity is an error.  There is no negative literal:
`- 1` applies the prelude's prefix `-_` to `1`.  Whether the kernel should lex
`-1` as one literal is an [open question](open-questions.md), as are hexadecimal
literals and digit separators.  The error for `0x1F` and `1_000` keeps those
spellings free for a later decision.

### Names

Every other maximal run of characters is a name.  A run ends at whitespace, a
parenthesis, `"`, or the start of a declared delimiter or bracket.  A name
cannot start with a digit, because a digit starts a number.  Every other
character, including `_`, `%`, `.` and non-ASCII letters, can appear in a name.

| Text | Tokens (no delimiters declared) |
|---|---|
| `x+1` | One name, `x+1` (write `x + 1`) |
| `→`, `=`, `\|`, `∷`, `if` | One name each |
| `_+_`, `if_then_else_` | One name each |
| `%integer.add` | One name |
| `f(x)` | Name `f`, `(`, name `x`, `)` |
| `x--y` | One name, even when `--` is a comment marker |

The kernel gives no character a special meaning inside a name.  Mixfix names
such as `_+_` are names to the reader; the notation parser splits them at `_`
when a fixity declaration asks it to (see [notation](notation.md)).

### Token rules from the prelude

The prelude, or any scope, can declare four kinds of token rule with the kernel
form `%token`.  Each one changes how the reader lexes the text after it.

| Rule | Example | Effect on lexing |
|---|---|---|
| Comment | `(%token comment "--")` | At a token start, the marker begins a comment that runs to the end of the line |
| Block comment | `(%token comment "{-" "-}")` | At a token start, the first marker begins a comment that ends at the matching second marker; block comments nest |
| Delimiter | `(%token delimiter "," ".")` | Each spelling is always a token of its own and ends any name it touches |
| Bracket | `(%token bracket "[" "]")` | Both spellings are tokens of their own; the pair groups, and newlines inside it are whitespace |
| Alias | `(%token alias "λ" "lambda")` | A token spelled `λ` is read as if `lambda` had been written |

With `,` and `.` declared as delimiters, `person.name` lexes as `person`, `.`,
`name`, and `f(a,b)` lexes as `f`, `(`, `a`, `,`, `b`, `)`.  A delimiter that
has `_` directly on both sides stays inside the surrounding name, so `_,_` and
`_._` are single names.  Write `(_, _)` with a space to get two wildcards around
a delimiter.

A comment marker is recognized only where a token could start, so `x--y` stays
one name.  A comment is trivia: the reader keeps it attached to the neighboring
node for the formatter and the surface converter, and it takes no part in
layout.

A token alias replaces whole tokens only.  With `"<="` aliased to `"≤"`, the
token `<=` reads as `≤`, while `a<=b` is still the single name `a<=b` unless
`<=` is also a delimiter.

When several declared spellings could start at the same position, the longest
one wins.  With both `.` and `..` declared as delimiters, `a..b` lexes as `a`,
`..`, `b`.  A spelling must be non-empty, must not contain whitespace,
parentheses or `"`, and must not start with a digit.  The two spellings of a
bracket must differ, and a spelling cannot be both a delimiter and a bracket in
one scope.  Breaking any of these rules is an error at the `%token` line.

### Order of recognition

At each position where a token can start, the reader tries these in order:

1. Whitespace and newlines.
2. `(` and `)`.
3. `"`, which starts a string literal.
4. An ASCII digit, which starts a number literal.
5. A declared comment marker, longest first.
6. A declared delimiter or bracket spelling, longest first.
7. A name, which runs to the next whitespace, parenthesis, `"`, delimiter or
   bracket.
8. After a token is complete, a token alias in scope may replace its spelling.

Numbers come before delimiters so that the meaning of a numeric literal never
depends on the scope. `3.14` is one float token even where `.` is a delimiter,
and a library cannot make `3.14` lex as `3`, `.`, `14`.  The spelling
restriction on token rules (no leading digit) keeps the two from ever competing
for the first character.

## Layout

Layout turns lines into a tree.  It runs on the token stream as the reader
produces it, so the token rules in scope already decide what counts as a comment
or a bracket.

### Logical lines

A physical line that contains only whitespace and comments is skipped.  Its
indentation does not matter, and it does not end a nested group.

Inside parentheses and inside a declared bracket pair, newlines are whitespace.
A physical line that starts while a parenthesis or bracket is still open belongs
to the line on which that parenthesis or bracket opened, whatever its
indentation.

Every other physical line starts a new logical line.  Its indentation is the
number of spaces before its first token.  The first logical line of a file must
have indentation zero.

### Nested groups and siblings

The reader keeps a stack of open blocks, each with a column.  The file opens a
block at column zero.  For each new logical line with indentation `c`, the
reader compares `c` with the column `b` of the innermost open block:

1. If `c` equals `b`, the line is a sibling: a new line in that block.
2. If `c` is greater than `b`, the line opens a nested block at column `c`.  The
   nested block belongs to the previous logical line, which it continues.  A
   line owns at most one nested block, and it is the last item of that line.
3. If `c` is less than `b`, the reader closes blocks until it reaches one whose
   column is at most `c`.  That column must equal `c`, and the line is a sibling
   in that block.  If it is less than `c`, the line matches no enclosing
   indentation, which is an error.

The end of the file closes every open block.  The amount of extra indentation
for a nested block is free, but all siblings in one block must start at exactly
the same column.

### The tree

The reader produces four kinds of group:

| Group | Made by | Contents |
|---|---|---|
| Line | A logical line | Its items, and possibly one indented group as the last item |
| Indented | Lines indented under a line | The line groups of the nested block |
| Parenthesized | `(` ... `)` | The items between the parentheses |
| Bracketed | A declared bracket pair | The opening bracket, the items, the closing bracket |

A file is an indented group whose lines start at column zero.  In the `Syntax`
type each of these is a `Group`.  Which kind of group it is travels with the
hidden source span, and macros can ask for it (see [macros](macros.md)).  A
bracketed group keeps its bracket tokens as its first and last items, so a
`syntax` rule can match them as literal tokens.

### Examples

A definition whose body is a nested block:

```haskell
greet person =
  title = if person.formal then "Dr. " else ""
  "Hello, " ⧺ title ⧺ person.name
```

```text
file
  line  greet person =
    indented
      line  title = if person . formal then "Dr. " else ""
      line  "Hello, " ⧺ title ⧺ person . name
```

Continuation lines after a partial expression, followed by a sibling at column
zero:

<!-- example: skip -->
```haskell
area shape = match shape
  | Circle radius ⇒ pi * radius * radius
  | Rectangle width height ⇒ width * height
unit = area (Circle 1.0)
```

```text
file
  line  area shape = match shape
    indented
      line  | Circle radius ⇒ pi * radius * radius
      line  | Rectangle width height ⇒ width * height
  line  unit = area (Circle 1.0)
```

Parentheses and brackets suspend layout, so their contents join the line where
they opened:

<!-- example: unformatted -->
```haskell
numbers = [ 1,
      2, 3 ]
pair = (first,
  second)
```

```text
file
  line  numbers = [ 1 , 2 , 3 ]
  line  pair = (first , second)
```

Comment-only lines are ignored, and a deeper line continues the line above it:

<!-- example: unformatted -->
```haskell
next x =
  -- Comment lines can sit at any indentation
        -- like this one
  y = x
    + 1
  y
```

```text
file
  line  next x =
    indented
      line  y = x
        indented
          line  + 1
      line  y
```

A dedent must land on an enclosing column:

```haskell
result =
    a = 1
  a
```

```text
unmatched-indentation

  error: line 3 is indented by 2 spaces, which matches no enclosing block (0 or 4)
   ╭─[main.mlisp:3:3]
 2 │     a = 1
 3 │   a
   ·   ─
   ╰────
```

### How a nested group is read

Layout only builds the tree.  The `syntax` rule that consumes a line decides
what its indented group means, through the category of the hole that reaches it:

- A hole of category `block` that starts at an indented group reads it as a
  [block](#the-block-rule).  When the hole starts anywhere else, it reads one
  expression, which may continue into an indented group.
- A hole of category `bindings` that starts at an indented group reads it as a
  block of bindings with no final expression.
- A hole of category `expression` reads an indented group as continuation lines:
  the lines follow one another as if they were written on the line that owns the
  group.

In the second example, `= match shape` leaves the body hole partway through an
expression, so the two clause lines continue it and the body is
`match shape | Circle radius ⇒ ... | Rectangle width height ⇒ ...`.  In the
first example, the body hole starts at the indented group, so it is a block.
[Notation](notation.md) gives the details for the other categories and for `⇒`
inside continuation lines.

## The block rule

A block is a sequence of lines.  Every line except the last is a binding, and
the rest of the block is its body.  The last line is the block's value.  A block
of lines `L1` to `Ln` reads as the kernel term `(%let (L1 ... Ln-1) Ln)`, so a
block is a chain of nested lets, and there is no place in it for a statement.

The reader decides what each line is by parsing it.  A line is a binding when it
is a kernel binding fragment (a group headed by one of the forms in
[binding fragments](#binding-fragments)) or when a rule of category `binding` in
scope matches the whole line.  Every other line is an expression.  An expression
anywhere but the last line is an error:

```text
expression-before-end

  error: line 4 is an expression, but only the last line of a block can be an expression
   ╭─[main.mlisp:4:3]
 3 │   b = 2
 4 │   a + b
   ·   ──┬──
   ·     ╰── a block is a chain of bindings followed by one value; bind this value to a name or move it to the end of the block
 5 │   a * b
   ╰────
```

If the last line is a binding, the block's value is the record of its bindings,
as [the file rule](#the-file-rule) describes for a file.  A block of lines `L1`
to `Ln` then reads as `(%let (L1 ... Ln) (%record ...))`, so a nested block that
ends in a binding is a nested module ([modules](modules.md#files-are-modules)).

### Recursive groups

`%let` splits its fragments into steps.  A maximal run of consecutive value
fragments (`%define`, `%signature` and `%data`) is one recursive group: every
name the group defines is in scope in every fragment of the group and in
everything after it.  Each other fragment (`%open`, `%syntax`, `%fixity`,
`%token`, `%alias`, `%hide`, `%macro` and `%mixfix`) is a step of its own, and
its scope is the steps after it and the body.  Blank lines and comment lines do
not end a run.  A `%macro` step binds the macro's name in this way, but its
function is a value of the recursive group that starts right after the step, so
the function can call the functions defined on the lines below the macro, up to
the next step.

```haskell
isEven n = if n == 0 then True else isOdd (n - 1)
isOdd n = if n == 0 then False else isEven (n - 1)
infix left 6 _<+>_
x <+> y = x + y + 1
```

`isEven` and `isOdd` form one group and can call each other.  The fixity line is
its own step, and `_<+>_` forms a second group that can use both functions.
Data types belong to groups in the same way, so mutually recursive types go on
consecutive lines, and a function in the group can use constructors declared
after it.

Functions in a group may be mutually recursive, but a value that is not a
function may not need itself, directly or through other definitions.  The rule
is stated on the strongly connected components of the group's references,
counting references inside a `%lambda` too.  In a component with a cycle, which
is more than one definition or one definition that refers to itself, every
definition must be a function: a `%define` whose expression is a `%lambda`,
possibly inside `%annotate`.  So `ones = 1 ∷ ones` is rejected, and so is a
value that calls a function of its group that refers back to the value
([types](types.md#recursive-values)).  The functions of a group are created
first, and its other values are then evaluated in dependency order, and in text
order where they are independent.

### Clause merging

Consecutive `%define` fragments of the same name in one group, each of whose
expressions is a `%lambda` form, merge into a single `%define` whose `%lambda`
has all their clauses in order.  Clause-style definitions rely on this:

<!-- example: skip -->
```haskell
insert item Leaf = Node Leaf item Leaf
insert item (Node left value right) = ...
```

Each line expands to a fragment such as
`(%define insert (%lambda (%clause (item Leaf) ...)))`, and the two fragments
merge into one function with two clauses.  Every merged clause must have the
same number of patterns; otherwise the error names each clause and its pattern
count.  A `%signature` for the name may stand anywhere in the group except
between its clauses.

### Duplicate definitions and shadowing

Within one recursive group, each name is defined once.  Clause lines of one name
count as a single definition only when they are consecutive:

```haskell
size Leaf = 0
depth Leaf = 0
size (Node left _ right) = size left + 1 + size right
```

```text
duplicate-definition

  error: `size` is defined twice in one recursive group (lines 1 and 3)
   ╭─[main.mlisp:3:1]
 2 │ depth Leaf = 0
 3 │ size (Node left _ right) = size left + 1 + size right
   · ──────────────────────────┬──────────────────────────
   ·                           ╰── clauses of one function must be on consecutive lines; line 2 defines `depth` between them
   ╰────
```

Two adjacent value definitions such as `x = 1` and `x = 2` are also an error,
since neither expression is a `%lambda`.  The same rule covers the type and
constructor names of `%data`, and a name can have at most one `%signature` per
group.

A nested block may shadow any name from an enclosing scope; the inner definition
hides the outer one until the end of the nested block.  Two groups of the same
block may also define the same name, because the block is a chain of lets.  The
later definition hides the earlier one for the rest of the block, and the
compiler warns, because this is usually a mistake.

### The file rule

A file is a block.  If its last line is an expression, the file's value is that
expression's value.  If its last line is a binding, the file's value is a record
of its bindings, which is the module.  The record contains:

- every value, constructor, type and macro that the file defines and that is
  still visible at the end of the file, so a later definition replaces a
  shadowed earlier one
- every notation binding the file declares: fixity declarations, `syntax` rules,
  token rules, `%mixfix` settings and aliases

The record leaves out names removed with `%hide` and everything that came in
through `%open`; opening a module does not re-export it.  Values are fields that
projection reaches, as in `Stack.Push`.  Types and notations are reached by
opening the module, either for the rest of a block or for one group with a local
open.  [Modules](modules.md) covers export, `open`, and selective imports.

```haskell
type Stack a = | Empty | Push a (Stack a)
infix right 5 _onto_
item onto stack = Push item stack
```

This file's value is a module with the type `Stack`, the constructors `Empty`
and `Push`, the function `_onto_`, and the fixity `infix right 5 _onto_`.  A
file that opens it can write `1 onto 2 onto Empty`.

## Kernel forms

Every kernel form has a name that starts with `%`.  The `%` is part of the
spelling and means nothing to the reader.  These names are bound in exactly one
scope, the starting scope of the prelude; other code reaches them through
[`import "kernel"`](#the-kernel-module).

A kernel form is a group whose first item resolves to the form's name:
`(%define x 1)`.  A line is a group, so `%define x 1` on a line of its own works
as well.  When no `syntax` rule matches a group or line and its first item is
neither a kernel form nor a macro, the group is an application of that item to
the rest, curried: `(f a b)` applies `f` to `a`, then applies the result to `b`.
Form names are resolved by scope like any other name, so a scope that binds its
own `%define` has shadowed the form.  The names of forms other than the
primitives cannot be used as values; `f = %lambda` is an error.

While mixfix is on, as it is in the prelude's starting scope, parentheses around
a single item that is itself a group only group it: `((f x))` reads as the tree
`(f x)`.  Parentheses around a lone name or literal make a group of one, so
`(x)` stays a group.  With mixfix off, every pair of parentheses makes a group.

Each form receives its operands as trees and reads them according to its shape:
as expressions, patterns, types or names.  The patterns of a `%clause` are read
as patterns even when a surface first parsed them as an expression.

There are two namespaces.  Values, constructors, macros and kernel forms live in
the value namespace, and types live in the type namespace.  Each position
decides which one a name is looked up in, so `Float` can be both a type and a
module, and `%integer` is both the integer type and the record of integer
primitives.  [Types](types.md) gives the typing rule for every form below.

### Functions

<!-- example: skip -->
```scheme
(%lambda clause ...)
(%clause (pattern ...) body)
(%clause (pattern ...) (%when expression pattern) body)
```

The group after `%clause` is a list of patterns, which the kernel splits by
constructor arity as [patterns](#patterns) describes, so
`(%clause (More head tail) body)` has the one pattern `More head tail` when
`More` is a constructor with two fields, and
`(%clause ((More head tail) count) body)` has two patterns.  By the rule for
parentheses above, `(%clause ((More head tail)) body)` reads as the first of
these, and `mlisp expand` prints a clause whose one pattern is a constructor
with fields that way.  A list led by `%as`, `%or` or `%annotate` is that one
pattern.

A `%lambda` has one or more clauses, and every clause has the same number of
patterns, at least one.  That number is the function's arity, and the function
is curried: applying it to fewer arguments returns a function that waits for the
rest.  When all arguments are present, the clauses are tried from top to bottom,
and the first one whose patterns match runs its body with the pattern variables
bound.

`%when` adds a guard.  After the patterns match, the guard expression is
evaluated with the pattern variables in scope.  If its value matches the guard
pattern, the clause is chosen, and the guard pattern's variables are also in
scope in the body.  Otherwise the next clause is tried.  The kernel has no
boolean type, so the guard compares against a pattern; the standard prelude's
`when condition` expands to `(%when condition True)`, where `True` resolves at
the prelude.

A match that does not cover every value is a compile error, and so is a clause
that can never be chosen.  Pattern matching compiles to decision trees
([types](types.md), [implementation](implementation.md)). `%clause` and `%when`
mean something only inside `%lambda`.

### Binding fragments

`(%let (fragment ...) body)` evaluates `body` in the scope of the fragments,
grouped into steps as described in [recursive groups](#recursive-groups).  A
block is exactly a `%let`, and a fragment is what one binding line produces.

| Fragment | Binds | Step |
|---|---|---|
| `(%define name expression)` | A value | Recursive group |
| `(%signature name type)` | The declared type of a value in the same group | Recursive group |
| `(%data name (parameter ...) constructor ...)` | A type and its constructors | Recursive group |
| `(%open module)` | The module's values, types and notations | Own step |
| `(%syntax category level (piece ...) template)` | A syntax rule | Own step |
| `(%fixity associativity level name ...)` | Fixity of each spelling | Own step |
| `(%token kind spelling ...)` | A token rule | Own step |
| `(%alias newName existingName)` | A copy of a binding | Own step |
| `(%hide target ...)` | Removes bindings | Own step |
| `(%macro name expression)` | A procedural macro | Own step |
| `(%mixfix off)`, `(%mixfix on)` | The mixfix setting | Own step |

`%define` binds a name, which may be a mixfix name such as `_+_`, to the value
of the expression.  Destructuring bindings are a prelude rule that produces
several `%define` fragments.

`%signature` gives a value's type.  The value must be defined in the same group.
A signature is optional, except that a function needs one to take `%lazy`
parameters ([types](types.md)).

`%data` declares an algebraic data type.  Each constructor is a name, for a
constructor without fields, or a group of a name and field types.  Constructors
may be mixfix names.

```scheme
(%data Option (a) None (Some a))
(%data Tree (a) Leaf (Node (Tree a) a (Tree a)))
(%data Shape () (Circle %float) (Rectangle %float %float))
```

A constructor with fields is a curried function in the value namespace, and a
constructor without fields is a value.  Both can appear in patterns.  A data
type has at least one constructor.

`%open` takes an expression that denotes a module known at compile time, such as
an import, a name bound to one, or a projection of one.  It brings the module's
values, types and notations into scope for the rest of the block.  The notations
take effect from the next line.

`%syntax` adds a syntax rule.  The category is one of `expression`, `pattern`,
`type`, `binding`, `block`, `bindings`, `name`, `integer` and `group`, or a new
category name, which the rule creates.  The level is an optional integer
literal, or the word `application` for a rule that binds tighter than
application.  The pieces use the piece notation of [notation](notation.md)
(literal strings, `name:category` holes, `+`, `*` and `?` repetition,
`separated(category, "text")` and `|` alternation).  The kernel reads the pieces
from their spelling with that fixed grammar, so the token rules in scope do not
change what a piece means.  The template is a tree in which hole names stand for
the matched text; `(%each name template)` repeats `template` once for each match
of a repeated or optional group named `name`.  An item of a group in the
template that is followed by `...` is repeated too, once per match, in the style
of Scheme's `syntax-rules`.  When the item uses holes that a repeated category
or an unnamed repeated group bound to sequences, it repeats once per item of
those sequences, taking one item of each every time.  Otherwise it repeats once
per match of the innermost named repeated or optional group that holds every
hole of a named group that the item uses.  One `...` repeats one level.

`%fixity` declares the fixity of each listed mixfix spelling.  The associativity
is one of `left`, `right`, `none`, `prefix` and `postfix`, and the level is a
non-negative integer literal; higher levels bind tighter.
`(%fixity left 6 _+_ _-_)` is the kernel form of `infix left 6 _+_ _-_`.
[Notation](notation.md) gives the parsing rules.

`%alias` copies a binding as it stands at that point.  The new name gets the
value, and when both names are mixfix names with the same shape, the fixity of
the spelling as well.  An alias of a constructor is a constructor and works in
patterns.  An alias of a kernel form is that form, which is how the prelude
provides `import`.  When the existing name is a type, the alias is a type alias.
A type alias with parameters takes a group as its first operand and any type as
its second:

```scheme
(%alias Text %string)
(%alias (Pairs a) (List (Pair a a)))
```

`%hide` removes bindings from scope for the rest of the block, and the file
record leaves them out.  Each target is a name, which hides its value and type
bindings, `(%fixity name)`, `(%token kind spelling ...)`, or
`(%syntax category literal ...)`, which hides every rule of that category whose
literal tokens are exactly the listed ones, in order.  Hiding a name leaves the
fixity of its spelling in place.

### Records

<!-- example: skip -->
```scheme
(%record (name expression) ...)
(%field record name)
(%update record (name expression) ...)
```

`%record` builds a structural record.  Field names must be distinct, and their
order does not matter. `(%record)` is the empty record, which is the unit value
written `{}` in the standard surface. `%field` projects one field. `%update`
returns a copy of the record with the listed fields replaced; each field must
already exist and keeps its type.  Records are typed with row polymorphism
([types](types.md)).  There is no record pattern; code takes records apart with
`%field`.

### Annotation

`(%annotate expression type)` checks that the expression has the type and
evaluates to the expression's value.  Annotations also guide where `%lazy`
thunks are created.

### Quotation

`(%quote item)` evaluates to the tree of `item`, unread, as a value of the
kernel's syntax tree type `%tree`, which the standard prelude names `Syntax`.
Names inside the quoted tree carry the hygiene scopes of the place where the
quote appears.

`(%unquote expression)` is valid only inside `%quote`.  The expression is
evaluated, must be a `%tree`, and takes the place of the `%unquote` group in the
quoted tree.  Inside nested quotes, an `%unquote` belongs to the innermost
`%quote`.  [Macros](macros.md) covers the tree type, hygiene and expansion.

### Import

`(%import "path")` compiles the module at the path, if it is not compiled yet,
and evaluates to its record.  The operand must be a string literal, so that the
build can see every dependency without running code, and `%import` cannot be
used as a value.  A path that starts with `./` or `../` is relative to the
importing file's directory; any other path names a library module that the
manifest makes available.  The compiler adds the `.mlisp` extension.  The path
`"kernel"` always names the kernel's own module.  The import graph must be
acyclic, because a module's notations must be known before the importing file
can be read ([modules](modules.md)).  The standard prelude binds `import` to
`%import` with `%alias`.

### Macros

`(%macro name expression)` binds `name` to a procedural macro.  The expression
must have type `%tree → %tree`, or take a read-only scope description as an
extra first argument ([macros](macros.md)).  A group or line headed by the
macro's name is expanded at compile time.  A macro can be used only in modules
that import the module defining it, because the compiler must type check and
compile that module first.  The expression belongs to the recursive group after
the `%macro` line ([recursive groups](#recursive-groups)), so it can call helper
functions defined below the macro.

### Token rules

```scheme
(%token comment "--")
(%token comment "{-" "-}")
(%token delimiter "," ".")
(%token bracket "[" "]")
(%token bracket "{" "}")
(%token alias "λ" "lambda")
```

The kinds are `comment` (one marker for a line comment, two for a nesting block
comment), `delimiter` (one or more spellings), `bracket` (an opening and a
closing spelling) and `alias` (the new spelling, then the spelling it reads as).
[Token rules from the prelude](#token-rules-from-the-prelude) gives their effect
on lexing.  A token rule takes effect at the next logical line and lasts to the
end of the enclosing block.  It is exported with the module and removed with
`(%hide (%token kind spelling ...))`.

### Mixfix switch

`(%mixfix off)` turns off operator parsing for the rest of the block, and
`(%mixfix on)` turns it back on.  With mixfix off, fixity declarations still
bind and export, but the parser treats operator parts as plain prefix names, and
an unbound name resolves to the unique mixfix name in scope whose first part is
that name. `syntax` rules still apply.  The Lisp surface uses this
([surfaces](surfaces.md), [notation](notation.md#mixfix-off)).

### Patterns

| Pattern | Kernel spelling | Matches |
|---|---|---|
| Variable | `x` | Any value, and binds `x` |
| Wildcard | `_` | Any value, and binds nothing |
| Literal | `42`, `"text"` | An equal value |
| Constructor | `Leaf`, `(Node left value right)`, `(_∷_ head tail)` | That constructor, with field patterns |
| As | `(%as name pattern)` | What `pattern` matches, and binds the whole value to `name` |
| Or | `(%or pattern ...)` | What any alternative matches |
| Annotated | `(%annotate pattern type)` | What `pattern` matches, which must have the type |

A name is a constructor pattern when it resolves to a constructor in scope,
including an alias of one, and a variable otherwise; capitalization plays no
part.  A constructor pattern has exactly as many field patterns as the
constructor has fields.  A variable may appear only once in the patterns and
guard of one clause.  Every alternative of a `%or` binds the same variables at
the same types.  A float literal is not a pattern, because IEEE 754 equality is
not reflexive and has two zeros; the type checker rejects it with the error
`float-pattern` ([types](types.md#constructors-variables-and-pattern-types)).

A list of patterns, such as the patterns of a clause, is split by constructor
arity: a name that resolves to a constructor with `n` fields takes the `n`
patterns after it as its fields, and every other item is one pattern.  A group
inside a pattern is split the same way and must give exactly one pattern, so
`(Node left value right)` is one constructor pattern, while
`(Node left value right extra)` is the error `not-a-pattern`.

### Types

| Type | Kernel spelling |
|---|---|
| Function | `(%arrow parameter result)` |
| Lazy value | `(%lazy t)` |
| Integer | `%integer` (arbitrary precision) |
| Float | `%float` (IEEE 754 binary64) |
| String | `%string` (UTF-8, immutable) |
| List | `(%list t)`, with constructors `%nil` and `%cons` |
| Syntax tree | `%tree`, with constructors `%name`, `%integerLiteral`, `%floatLiteral`, `%textLiteral` and `%group` |
| Closed record | `(%record (name type) ...)` |
| Open record | `(%record (name type) ... rest)`, where the final name is a row variable |
| Data type | `Option`, `(Tree a)` |
| Type variable | A name that is not bound as a type |

The kernel owns `%list` and `%tree` because `%quote` produces trees whose groups
hold lists of trees.  The prelude gives them their usual names (`List`, `Nil`,
`_∷_`, `Syntax`, `Name`, and so on) with `%alias`.  In `%signature` and
`%annotate`, a name that is not bound as a type is a type variable, quantified
over the whole type.  In `%data` and type aliases, only the declared parameters
may be variables, and any other unbound name is an error.  The unit type is
`(%record)`.

### Primitives

Primitives are ordinary function values.  In the prelude's starting scope, where
`.` is not a delimiter, a name such as `%integer.add` is one token, and the
kernel binds it directly.  The kernel also binds `%integer`, `%float` and
`%string` as records of the same primitives, so where `.` is a delimiter and
projection is defined, `%integer.add` reads as a projection and means the same
function.

| Primitive | Type | Notes |
|---|---|---|
| `%integer.add` | `%integer → %integer → %integer` | |
| `%integer.subtract` | `%integer → %integer → %integer` | |
| `%integer.multiply` | `%integer → %integer → %integer` | |
| `%integer.divide` | `%integer → %integer → %integer` | Truncates toward zero; aborts when the divisor is zero |
| `%integer.remainder` | `%integer → %integer → %integer` | Has the sign of the dividend; aborts when the divisor is zero |
| `%integer.toString` | `%integer → %string` | Decimal |
| `%float.add` | `%float → %float → %float` | IEEE 754 |
| `%float.subtract` | `%float → %float → %float` | IEEE 754 |
| `%float.multiply` | `%float → %float → %float` | IEEE 754 |
| `%float.divide` | `%float → %float → %float` | IEEE 754; division by zero gives an infinity or NaN |
| `%float.squareRoot` | `%float → %float` | IEEE 754 |
| `%float.fromInteger` | `%integer → %float` | Nearest value, ties to even |
| `%float.truncate` | `%float → %integer` | Toward zero; aborts on NaN and infinities |
| `%float.toString` | `%float → %string` | Shortest decimal that reads back to the same value |
| `%string.append` | `%string → %string → %string` | |
| `%string.length` | `%string → %integer` | Counts Unicode scalar values |
| `%string.slice` | `%string → %integer → %integer → %string` | Start and end indices in scalar values; aborts when out of range |
| `%equal` | `a → a → %integer` | Structural; 1 when equal, 0 otherwise |
| `%compare` | `a → a → %integer` | Structural; -1, 0 or 1 |
| `%show` | `a → %string` | Structural; prints the value in the standard surface's literal notation |
| `%abort` | `%string → a` | Ends the program with the message |

`%equal`, `%compare` and `%show` accept only types that contain no functions and
no `%lazy` values; comparing functions is a type error ([types](types.md)).
Constructors compare by declaration order and then by fields from left to right,
records by field name and then value, strings by code point, and floats by the
IEEE 754 total order, so that both primitives are total and agree.  They return
integers because the kernel has no boolean type; the prelude converts the
result.  Every primitive is pure.  The table can gain more pure functions over
kernel types without changing the list in
[what the kernel fixes](#what-the-kernel-fixes).

## The starting scope

### The prelude's starting scope

The prelude is the only code whose starting scope contains the kernel names.
That scope has no comment markers, delimiters, brackets, aliases, `syntax` rules
or fixity declarations, and mixfix is on.  So the first lines of a prelude are
s-expressions.  The standard prelude starts with `(%token comment "--")` and its
delimiter and bracket rules, then about twenty lines of kernel forms that define
`syntax` itself, and after that it is written in its own surface
([prelude](prelude.md)).  Modules that the prelude imports start in the same
scope.

### The kernel module

`import "kernel"` returns a module that holds every kernel name: the forms, the
primitives and their records, and the kernel types.  Code outside the prelude
uses it to reach a raw form:

```haskell
Kernel = import "kernel"
three = Kernel.%integer.add 1 2
```

With `.` a delimiter, the second line reads `Kernel . %integer . add`, a
projection of `add` from the record `%integer` inside the kernel module.  A
block that needs many forms can `open Kernel` instead.

### The manifest setting

The manifest `mlisp.toml` chooses the prelude:

```toml
prelude = "standard"
```

| Setting | Outermost scope of every file |
|---|---|
| `"standard"` (default) | `Standard` and `Standard.Notation` opened |
| `"lisp"` | `Standard` and `Lisp.Notation` opened |
| `"none"` | The kernel's starting scope |
| A path, such as `"library/prelude.mlisp"` | That file's record opened; the file itself starts in the kernel's starting scope |

The language has no pragmas.  A file that wants another surface switches with an
`open` line, which scopes over the rest of the file ([surfaces](surfaces.md)).

### Kernel only

With `prelude = "none"`, every file starts in exactly the prelude's starting
scope: all kernel names are in scope without an import, and there are no
comments, delimiters, brackets, operators or syntax rules.  Layout and the block
rule still apply, and the file can declare its own token rules and syntax rules
from its first line, the way a prelude does.  The kernel-only test suite runs
with this setting ([implementation](implementation.md)).

## A program in kernel forms

With `prelude = "none"` in the manifest, this file computes the mean of the
integers from 1 to 10, using integer division:

```scheme
(%token comment ";")
; A semicolon starts a comment from this line on.

(%data Sequence (element) Done (More element (Sequence element)))

(%signature sum (%arrow (Sequence %integer) %integer))
(%define sum
  (%lambda
    (%clause (Done) 0)
    (%clause (More head tail) (%integer.add head (sum tail)))))

(%define count
  (%lambda
    (%clause (Done) 0)
    (%clause (More _ tail) (%integer.add 1 (count tail)))))

; The integers from low to high, inclusive.
(%define range
  (%lambda
    (%clause (low high) (%when (%compare low high) 1) Done)
    (%clause (low high) (More low (range (%integer.add low 1) high)))))

(%define statistics
  (%lambda
    (%clause (numbers)
      (%let ((%define total (sum numbers))
             (%define size (count numbers)))
        (%record (total total) (size size) (mean (%integer.divide total size)))))))

(%define main (%field (statistics (range 1 10)) mean))
```

The first line is a step of its own, so the comment marker applies from the
second line.  Every fragment after it is a value fragment, so `Sequence`, `sum`,
`count`, `range`, `statistics` and `main` form one recursive group.  Each
top-level form is one logical line, since newlines inside parentheses are
whitespace.  The file ends in a binding, so its value is a record with those
fields; `mlisp run` evaluates its `main` and prints `5`.  The `range` guard
compares `%compare low high` against the pattern `1`, which matches when `low`
is greater than `high`.

## What the kernel fixes

The kernel fixes this list, which matches [goals](goals.md#3-nothing-reserved),
and nothing else:

| Fixed by the kernel | Meaning | Details |
|---|---|---|
| Whitespace, newlines, indentation | Separate tokens; layout groups lines | [Whitespace](#whitespace), [layout](#layout) |
| `(` and `)` | Grouping | [Parentheses](#parentheses) |
| `"..."` with backslash escapes | String literals | [String literals](#string-literals) |
| A token starting with a digit | Number literal | [Number literals](#number-literals) |
| `_` inside a name, and a lone `_` | Hole in a mixfix name; alone, the wildcard pattern | [Notation](notation.md) |
| The block rule | Every line but the last in a block is a binding | [The block rule](#the-block-rule) |
| Kernel primitives (`%lambda`, `%define`, ...) | Bound only in the prelude's starting scope | [Kernel forms](#kernel-forms) |
| The manifest's `prelude` setting | Chooses which library supplies the syntax | [The manifest setting](#the-manifest-setting) |

The row for kernel primitives includes the shapes of their operands.  Those
shapes use a few fixed words and marks that are read by position inside a form
and bound in no scope: `_` as the wildcard in kernel patterns and as the hole
marker in the mixfix names given to `%fixity`; the category names, the word
`application` and the piece notation inside `%syntax`; `%each` and `...` inside
templates; `left`, `right`, `none`, `prefix` and `postfix` inside `%fixity`;
`comment`, `delimiter`, `bracket` and `alias` inside `%token`; `off` and `on`
inside `%mixfix`; and the path `"kernel"` for `%import`.  It also includes
application, the reading of a group whose first item is not a form.  A program
can still use every one of these words as an ordinary name.  `...` needs no `%`
for the same reason as `left` inside `%fixity`: it is bound in no scope and
means something only after an item of a template, so it takes no name from
programs.  It keeps the spelling of Scheme's `syntax-rules`, which the templates
of [prelude](prelude.md#syntax-rules) are written in, and both preludes declare
it a delimiter, so that it is one token.

Everything else is a library binding that any scope can shadow, hide or replace:
comment markers, `,`, `.`, `[`, `{`, `=`, `→`, `|`, `:`, `⇒`, every operator
and its fixity, `if`, `match`, `type`, `open`, `import` and `syntax` itself.
