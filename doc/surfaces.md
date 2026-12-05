<!--
SPDX-FileCopyrightText: 2026 Yiyu Zhou <yiyu@yiyuzhou.io>

SPDX-License-Identifier: GPL-3.0-or-later
-->

# Surfaces

A surface is a syntax layer: a module of token rules, `syntax` rules and fixity
declarations that tells the reader how to turn text into a tree.  Values are not
part of a surface.  Every surface sits on top of the same value layer,
`Standard`, so `map`, `_+_`, `List` and `match` are the same bindings whichever
surface a file is written in.

Meta Lisp ships two surfaces:

| Surface | Syntax layer | Manifest | Looks like |
|---|---|---|---|
| Standard | `Standard.Notation` | `prelude = "standard"` (default) | ML with layout |
| Lisp | `Lisp.Notation` | `prelude = "lisp"` | Fully parenthesized s-expressions |

Every surface means the same thing.  Each surface's rules produce the same
shared form tree, and only that tree expands to kernel terms, so a program
written in one surface, converted to another, or written in a mix of both has
one meaning.  This is part of the "Lisp structure" non-negotiable in
[goals](goals.md), and it constrains what a surface may contain: every rule in a
syntax layer produces shared forms, so anything one surface can say is a tree
that every other surface can print, if necessary through the
[fallback](#fallback).

## The standard surface

The standard surface is defined in [prelude](prelude.md).  It reads like ML with
significant indentation: `--` comments, definitions with `=`, lambdas with `⇒`,
multi-clause lambdas with `|`, `type` declarations, records in braces, lists in
brackets, infix operators with the precedences of the
[operator table](prelude.md#operators), and mixfix names such as
`if_then_else_`.

```haskell
type Shape = | Circle Float | Rectangle Float Float

area : Shape → Float
area shape = match shape
  | Circle radius ⇒ Float.(pi * radius * radius)
  | Rectangle width height ⇒ Float.(width * height)
```

## The Lisp surface

`prelude = "lisp"` opens `Standard` and then `Lisp.Notation`, which lives in
`library/lisp/syntax.mlisp`.  A file can also switch to it with an
`open Lisp.Notation` line (see
[mixing surfaces](#mixing-surfaces)).

```scheme
(type Shape (Circle Float) (Rectangle Float Float))

(signature area (→ Shape Float))
(define (area shape)
  (match shape
    ((Circle radius) Float.(* pi radius radius))
    ((Rectangle width height) Float.(* width height))))
```

### Tokens and comments

`Lisp.Notation` starts with its token rules:

```scheme
(%token comment ";")
(%token delimiter ".")
(%token bracket "[" "]")
```

`;` starts a comment that runs to the end of the line. `.` stays a delimiter, so
projection and qualified names work as in the standard surface. `[` and `]` are
brackets, used for the parameter patterns of clause-form definitions. `,` is an
ordinary name character in the Lisp surface, and `{` and `}` are not brackets;
the empty record is written `(record)`.

Newlines inside parentheses and brackets are whitespace, so ordinary Lisp
formatting works and indentation inside a form carries no meaning.  Layout still
applies at the top level of a block: each top-level form starts on its own line.

Each syntax layer begins its exports with bindings that hide the other layer's
tokens and rules.  Opening `Lisp.Notation` therefore replaces `--` comments with
`;` comments and removes the standard rules, so the two surfaces never apply at
the same time in one scope.

### Operators and mixfix names

`Lisp.Notation` contains `%mixfix off`.  In a scope with mixfix off, the
notation parser reads every group as a prefix application, unless a syntax rule
claims the group by its first literal, and it ignores fixity declarations.
Operators are therefore written first: `(< a b)`, `(∷ x rest)`.

Mixfix names still exist, and the Lisp surface reaches them through one
resolution rule.  In a scope with mixfix off, a name `n` that is not bound
resolves to the unique mixfix name in scope whose first part that is not a hole
is `n`.

| Written | Resolves to | Because |
|---|---|---|
| `<` | `_<_` | Its first part is `<` |
| `∷` | `_∷_` | Its first part is `∷` |
| `if` | `if_then_else_` | Its first part is `if` |
| `▷` | `_▷_` | Its first part is `▷` |
| `-` | `_-_` | Settled by a token alias in `Lisp.Notation` |
| `negate` | `-_` | Settled by a token alias in `Lisp.Notation` |

`(if (< x 0) (negate x) x)` is therefore `if_then_else_` applied to three
arguments, which is exactly what `if x < 0 then - x else x` is in the standard
surface.  The notation parser applies the rule while it builds the shared tree,
so both spellings produce the same tree before any later stage runs.  A bound
name always wins over resolution, so a local `if` shadows `if_then_else_`.

If two mixfix names in scope share their first part, using that part is an
ambiguity error that names both candidates.  The only such pair in `Standard` is
`_-_` and `-_`, and `Lisp.Notation` settles it explicitly:

<!-- example: skip -->
```scheme
(%token alias "-" "_-_")          ; Binary subtraction
(%token alias "negate" "-_")      ; Prefix minus
(alias Cons _∷_)                 ; List constructor
(alias pair _,_)                  ; Pair constructor, since "," reads badly in prefix position
```

The two settlements are token aliases, so the reader turns `-` into `_-_` before
resolution and the name resolves at the use site: inside `Float.( ... )`,
`(- a b)` is float subtraction.  A binding alias would copy the integer operator
once and keep it. `Cons` and `pair` name constructors that no module redefines,
so ordinary aliases are enough for them.

Aliases defined in a syntax layer are surface spellings.  The shared tree stores
the name they stand for (`_∷_`), and each surface prints its own spelling
(`Cons` in Lisp, `∷` in the standard surface).

A Lisp file defines a mixfix operator with its full name:
`(define (_<+>_ v w) ...)`.  Fixity declarations are written
`(infix left 6 _<+>_)`, with the same words as the standard surface.  They have
no effect while mixfix is off, but a module exports them, so standard-surface
code that opens the module parses `<+>` with that precedence.

### Variadic arithmetic and logic

`+`, `*`, `⧺`, `and` and `or` are variadic forms that fold left over the binary
operators:

| Form | Means |
|---|---|
| `(+ a b c)` | `(_+_ (_+_ a b) c)` |
| `(* a b)` | `(_*_ a b)` |
| `(⧺ "a" "b" "c")` | `(_⧺_ (_⧺_ "a" "b") "c")` |
| `(and p q r)` | `(_∧_ (_∧_ p q) r)` |
| `(or p q)` | `(_∨_ p q)` |
| `(+ a)` | `a` |
| `(+)`, `(*)`, `(and)`, `(or)` | `0`, `1`, `True`, `False` |

`(⧺)` is an error, since the empty value depends on the type.  The five forms
are procedural macros of `library/lisp/variadic.mlisp`, which `Lisp.Notation`
opens and passes on
([macros](macros.md#variadic-arithmetic-in-the-lisp-surface)).  A transformer
cannot be inverted, but the converter knows these five, so it prints `a + b + c`
as `(+ a b c)` and `(+ a b c)` as `a + b + c`.  Each macro introduces its
operator at the call, so the operator resolves at the use site:
`Float.(* pi radius radius)` multiplies floats. `and` and `or` expand to `_∧_`
and `_∨_`, which keep their `Lazy` right operand, so
`(and (> n 0) (< (/ 100 n) 5))` never divides by zero.  A macro receives its
arguments before they are expanded, so a macro given `(+ 1 2)` sees a call of
`+`, not the tree of `1 + 2` ([macros](macros.md#the-syntax-type)).  Every other
operator is binary: `(- a b)`, `(/ a b)`, `(== a b)`.

### Definitions

```scheme
(define limit 100)
(define (square x) (* x x))
(define (distance a b)
  (let ((dx (- b.x a.x))
        (dy (- b.y a.y)))
    (+ (* dx dx) (* dy dy))))
```

`(define name expression)` defines a value. `(define (name parameter...) body)`
defines a function; each parameter is a pattern, so
`(define (left (pair a _)) a)` works.

The clause form defines a function by several clauses.  Each clause puts one
pattern per argument in brackets, followed by an optional guard and the body:

```scheme
(type (Tree a) Leaf (Node (Tree a) a (Tree a)))

(define insert
  ([item Leaf] (Node Leaf item Leaf))
  ([item (Node left value right)] (when (< item value)) (Node (insert item left) value right))
  ([item (Node left value right)] (when (> item value)) (Node left value (insert item right)))
  ([_ tree] tree))
```

Both forms produce the shared form `define`, and the clause form produces
exactly the clauses that consecutive standard-surface clause lines produce.

### Signatures

<!-- example: skip -->
```scheme
(signature square (→ Integer Integer))
(signature insert (→ Integer (Tree Integer) (Tree Integer)))
(signature _∧_ (→ Boolean (Lazy Boolean) Boolean))
```

In types, `→` is variadic and nests to the right, so `(→ a b c)` is
`a → b → c`.  Type application is written as a group, `(Tree Integer)`, and a
pair type is `(Pair a b)`.

### Lambdas and matching

<!-- example: skip -->
```scheme
(lambda (x) (* x 2))
(lambda (total item) (+ total item.price))
(match shape
  ((Circle radius) Float.(* pi radius radius))
  ((Rectangle width height) Float.(* width height)))
(match-lambda
  (None 0)
  ((Some value) value))
(match-lambda
  ([0 _] 0)
  ([n items] (+ n (length items))))
```

`(lambda (pattern...) body)` produces the shared form `lambda` with one clause,
the same form as `pattern... ⇒ body`.  `(match subject clause...)` is a
template rule that produces an application of the value `match` to the subject
and a multi-clause lambda, which is the tree the standard surface builds for
`match subject | ...`.  `(match-lambda clause...)` produces the multi-clause
lambda alone.  A `match-lambda` clause with a bracketed pattern list takes
several arguments.

Each clause is `(pattern body)` or `(pattern (when condition) body)`.

### Patterns

| Pattern | Matches |
|---|---|
| `name` | Anything, binding it to `name`, unless a constructor called `name` is in scope |
| `_` | Anything, binding nothing |
| `0`, `2.5`, `"text"` | That literal |
| `Leaf`, `(Node left value right)` | That constructor, with sub-patterns for its fields |
| `(Cons first rest)`, `(∷ first rest)` | A non-empty list |
| `(list a b)` | A list of exactly two elements; `(list)` matches the empty list |
| `(pair a b)` | A pair |
| `(record (name n) age)` | A record with at least these fields; `age` is punned |
| `(as whole pattern)` | What `pattern` matches, also binding the whole value to `whole` |
| `(or pattern...)` | What any of the patterns matches; each must bind the same names |

A guard follows the pattern inside a clause:

```scheme
(define (classify reading)
  (match reading
    ((as value (Some n)) (when (> n 100)) (pair "high" value))
    ((or None (Some 0)) (pair "empty" reading))
    (_ (pair "normal" reading))))
```

### Constructors and variables

Whether a name in a pattern is a constructor or a new variable depends on scope,
never on capitalization.  If a constructor of that name is in scope, the pattern
matches that constructor; otherwise it binds a variable.  The standard surface
uses the same rule, so `| Circle radius ⇒ ...` and `((Circle radius) ...)`
resolve identically.

The rule means a misspelled constructor silently becomes a variable that matches
everything.  The redundancy check catches it, because every clause after such a
pattern is unreachable:

```scheme
(define (orZero option)
  (match option
    (Nnoe 0)
    ((Some value) value)))
```

```text
unreachable-clause

  error: clause 2 of this match can never be reached
   ╭─[source/counting.mlisp:4:5]
 3 │     (Nnoe 0)
 4 │     ((Some value) value)))
   ·     ──────────┬─────────
   ·               ╰── Clause 1 matches every value: Nnoe is not a constructor in scope, so it is a new variable.
   ╰────
  help: the constructor None of type Option is in scope; did you mean None?
```

The suggestion comes from comparing the variable's name with the constructors of
the type being matched.  A variable that shadows nothing and is never used in
its body also gets an unused-variable warning, which catches a misspelled
constructor in the last clause, where no later clause would become unreachable.

### Type declarations

```scheme
(type Boolean False True)
(type (Option a) None (Some a))
(type (Result error value) (Failure error) (Success value))
(type (Tree a) Leaf (Node (Tree a) a (Tree a)))
(type-alias Point (record (x Float) (y Float)))
(type-alias (Table key value) (List (Pair key value)))
```

`(type name constructor...)` declares an algebraic data type.  A parameterized
type is written as a group, `(Option a)`.  The shared tree always holds the name
and parameters in one group, so `(type Boolean False True)` reads as
`(type (Boolean) False True)`, the tree of `type Boolean = | False | True` in
the standard surface ([macros](macros.md#the-syntax-type)).  Each constructor is
either a bare name or a group of the constructor name and its field types.
`(type-alias name type)` declares an alias; it needs its own form because
`(type Meters Float)` would otherwise be ambiguous between an alias and a type
with one constructor called `Float`.  Record types are written
`(record (field type)...)`.

### Conditions and local bindings

<!-- example: skip -->
```scheme
(cond
  ((< item value) (Node (insert item left) value right))
  ((> item value) (Node left value (insert item right)))
  (otherwise (Node left value right)))

(let ((dx (- b.x a.x))
      (dy (- b.y a.y)))
  (+ (* dx dx) (* dy dy)))
```

`cond` is a template rule that expands to nested `if_then_else_` applications,
the same tree that `if ... else if ... else ...` produces in the standard
surface.  Its last clause must start with `otherwise`, which is a literal of the
`cond` rule (outside `cond` it is an ordinary name), so a `cond` always has a
final branch and needs no runtime failure case.

`(let ((pattern expression)...) body)` produces the same shared form as a
standard block: its bindings are lines of one block, so they form one recursive
group, and destructuring patterns are allowed, as in
`(let (((pair low high) (bounds measurements))) ...)`.

### Lists, records and projection

<!-- example: skip -->
```scheme
(list 1 2 3)                                ; [1, 2, 3]
(list)                                      ; []
(Cons 0 numbers)                            ; 0 ∷ numbers
(pair "Ada" 36)                             ; ("Ada", 36)
(record (name "Ada") (age 36))              ; { name = "Ada", age = 36 }
(record name age)                           ; { name, age }
(update ada (age 37))                       ; { ada with age = 37 }
(record)                                    ; {}
ada.name                                    ; Projection
Stack.push                                  ; Qualified name
Float.(* pi radius radius)                  ; Local open
```

Projection and local open are the same rules as in the standard surface, kept in
`Lisp.Notation`.  The group after `Float.` is read as one Lisp application.

### Modules, aliases and notation

<!-- example: skip -->
```scheme
(define Stack (import "stack"))
(open Float)
(hide _⨾_ _∘_)
(alias Cons _∷_)
(syntax expression ("unless" condition:expression otherwise:expression then:expression)
  (if condition then otherwise))
(macro (twice expression)
  (quote (pair (unquote expression) (unquote expression))))
```

`open`, `hide` and `alias` produce the same shared forms as their standard
counterparts.  `(syntax category (piece...) template)` defines a rule.  With
mixfix off, a rule's pieces always describe the contents of one parenthesized
group that starts with the rule's first literal, so the rule above reads
`(unless ready "wait" "go")`.  `(macro (name parameter) body)` defines a
procedural macro of type `Syntax → Syntax`; [macros](macros.md) covers quoting
and hygiene, and [notation](notation.md) covers rule pieces.

`(annotate expression type)` is a type annotation, the shared form that the
standard surface writes as `(expression : type)`:
`(annotate (list) (List Integer))`.  It expands to `%annotate`
([types](types.md)).

## Side by side

| Construct | Standard surface | Lisp surface |
|---|---|---|
| Comment | `-- note` | `; note` |
| Value | `limit = 100` | `(define limit 100)` |
| Function | `square x = x * x` | `(define (square x) (* x x))` |
| Clauses | `size Leaf = 0` on consecutive lines | `(define size ([Leaf] 0) ...)` |
| Guard | `f n when n > 0 = n` | `([n] (when (> n 0)) n)` |
| Signature | `square : Integer → Integer` | `(signature square (→ Integer Integer))` |
| Lambda | `x ⇒ x * 2` | `(lambda (x) (* x 2))` |
| Multi-clause lambda | `\| None ⇒ 0 \| Some v ⇒ v` | `(match-lambda (None 0) ((Some v) v))` |
| Match | `match t \| Leaf ⇒ 0 \| _ ⇒ 1` | `(match t (Leaf 0) (_ 1))` |
| Data type | `type Option a = \| None \| Some a` | `(type (Option a) None (Some a))` |
| Type alias | `type Point = { x : Float }` | `(type-alias Point (record (x Float)))` |
| Condition | `if a then b else c` | `(if a b c)` |
| Chained condition | `if a then b else if c then d else e` | `(cond (a b) (c d) (otherwise e))` |
| Local bindings | Indented block lines | `(let ((x 1)) ...)` |
| List | `[1, 2, 3]` | `(list 1 2 3)` |
| Cons | `x ∷ rest` | `(Cons x rest)` or `(∷ x rest)` |
| Pair | `(a, b)` | `(pair a b)` |
| Record | `{ name = "Ada", age }` | `(record (name "Ada") age)` |
| Update | `{ ada with age = 37 }` | `(update ada (age 37))` |
| Projection | `ada.name` | `ada.name` |
| Local open | `Float.(a * b)` | `Float.(* a b)` |
| Arithmetic | `a + b + c` | `(+ a b c)` |
| Negation | `- x` | `(negate x)` |
| Pipeline | `items ▷ map f` | `(▷ items (map f))` |
| Operator as value | `foldLeft _+_ 0 items` | `(foldLeft _+_ 0 items)` |
| Mixfix definition | `x ▷ f = f x` | `(define (_▷_ x f) (f x))` |
| Fixity | `infix left 6 _<+>_` | `(infix left 6 _<+>_)` |
| Open | `open Float` | `(open Float)` |
| Hide | `hide _⨾_` | `(hide _⨾_)` |
| Alias | `alias Cons _∷_` | `(alias Cons _∷_)` |
| Where | `x * x where x = 3` | No form; `(let ((x 3)) (* x x))` means the same |
| Annotation | `(items : List Integer)` | `(annotate items (List Integer))` |
| Syntax rule | `syntax expression "unless" ...` | `(syntax expression ("unless" ...) ...)` |
| Macro | `macro twice (e : Syntax) : Syntax = ...` | `(macro (twice e) ...)` |

## One program in both surfaces

A binary search tree, first in the standard surface:

<!-- example: value { sorted = [1, 3, 4, 5, 8], total = 21 } -->
```haskell
-- Binary search trees of integers
type Tree a =
  | Leaf
  | Node (Tree a) a (Tree a)

insert : Integer → Tree Integer → Tree Integer
insert item Leaf = Node Leaf item Leaf
insert item (Node left value right) =
  if item < value then Node (insert item left) value right
  else if item > value then Node left value (insert item right)
  else Node left value right

fromList : List Integer → Tree Integer
fromList items = foldLeft (tree item ⇒ insert item tree) Leaf items

toList : Tree a → List a
toList tree = match tree
  | Leaf ⇒ []
  | Node left value right ⇒ append (toList left) (value ∷ toList right)

main =
  tree = fromList [5, 3, 8, 1, 4]
  { sorted = toList tree, total = sum (toList tree) }
```

The same program in the Lisp surface:

<!-- example: value { sorted = [1, 3, 4, 5, 8], total = 21 } -->
```scheme
; Binary search trees of integers
(type (Tree a) Leaf (Node (Tree a) a (Tree a)))

(signature insert (→ Integer (Tree Integer) (Tree Integer)))
(define insert
  ([item Leaf] (Node Leaf item Leaf))
  ([item (Node left value right)]
    (cond
      ((< item value) (Node (insert item left) value right))
      ((> item value) (Node left value (insert item right)))
      (otherwise (Node left value right)))))

(signature fromList (→ (List Integer) (Tree Integer)))
(define (fromList items)
  (foldLeft (lambda (tree item) (insert item tree)) Leaf items))

(signature toList (→ (Tree a) (List a)))
(define (toList tree)
  (match tree
    (Leaf (list))
    ((Node left value right) (append (toList left) (Cons value (toList right))))))

(define main
  (let ((tree (fromList (list 5 3 8 1 4))))
    (record (sorted (toList tree)) (total (sum (toList tree))))))
```

Both files evaluate `main` to `{ sorted = [1, 3, 4, 5, 8], total = 21 }`.  They
read into the same shared form tree, apart from trivia: the comments, the
layout, and the fact that one file wrote `cond` and the other wrote
`if ... else if`.  Converting either file to the other surface prints the other
file, up to formatting.

## One tree, one kernel

Each surface's rules produce shared forms, and only shared forms expand to
kernel terms.  A function over the tree above, at all three levels:

<!-- example: continues one-program-in-both-surfaces:1 -->
```haskell
size tree = match tree
  | Leaf ⇒ 0
  | Node left _ right ⇒ size left + 1 + size right
```

<!-- example: continues one-program-in-both-surfaces:2 -->
```scheme
(define (size tree)
  (match tree
    (Leaf 0)
    ((Node left _ right) (+ (size left) 1 (size right)))))
```

The standard version reads into this shared form tree.  The Lisp version reads
into the same tree except for its sum, which is a call of the variadic macro
`+`, `(+ (size left) 1 (size right))`.  `a + b + c` is left-associative and
`(+ a b c)` folds to the left, so the macro's expansion has the same nesting:

<!-- example: skip -->
```scheme
(Form.define size
  (Form.clause tree
    (match tree
      (Form.lambda
        (Form.clause Leaf 0)
        (Form.clause (Node left _ right) (_+_ (_+_ (size left) 1) (size right)))))))
```

`Form.clause` takes its patterns in sequence and its body last
([prelude](prelude.md#lambda)).  The expander turns the tree into kernel terms,
where `%clause` holds the patterns in one group:

<!-- example: skip -->
```scheme
(%define size
  (%lambda
    (%clause (tree)
      (match tree
        (%lambda
          (%clause (Leaf) 0)
          (%clause ((Node left _ right)) (_+_ (_+_ (size left) 1) (size right))))))))
```

`match` and `_+_` stay names in both trees.  They are values from `Standard`,
and the resolver binds them like any other name. `mlisp expand` prints the
kernel level for any file.

## The shared form tree

The shared forms are the constructors of module `Form`, which both syntax layers
import and export.  Each one has a fixed expansion into kernel terms.

| Form | Kernel expansion |
|---|---|
| `define` | `%define`, with consecutive clauses merged into one `%lambda` |
| `destructure` | `%define` of a hidden value and one `%define` per variable |
| `signature` | `%signature` |
| `lambda`, `clause` | `%lambda`, `%clause`, `%when` |
| `block`, `where` | `%let` |
| `type`, `constructor` | `%data` |
| `typeAlias` | None; the alias is substituted |
| `record`, `field`, `update` | `%record`, `%field`, `%update` |
| `list` | Applications of `_∷_` ending in `Nil` |
| `annotate` | `%annotate` |
| `open`, `localOpen` | `%open`, `%let` with `%open` |
| `hide`, `alias`, `fixity` | `%hide`, `%alias`, `%fixity` |
| `syntax`, `macro` | `%syntax`, `%macro` |
| `quote`, `unquote` | `%quote`, `%unquote` |
| `import` | `%import` |

Applications, names and literals are tree nodes without a form.  Nodes that keep
the same expansion are still distinct forms when the surfaces spell them
differently, as `block` and `where` are, so that conversion can print each one
the way it was written.  The trivia on each node records which rule produced it,
which lets a printer reproduce `cond` where the source had `cond`.  Tree
equality ignores trivia.  [Implementation](implementation.md) describes the data
structure.

## Mixing surfaces

One program can use both surfaces.  Only syntax switches; every name keeps its
value, because `Standard.Notation` and `Lisp.Notation` both sit on the one
`Standard`.

Per module, each file starts in the surface its manifest selects, and an `open`
line switches the rest of the file.  No pragma is involved, because the switch
is an ordinary binding:

<!-- example: prelude standard -->
```scheme
open Lisp.Notation
; From this line on, the file is in the Lisp surface
(define (square x) (* x x))
(define (cube x) (* x x x))
```

The first line is still read with the standard surface, since the switch takes
effect after it.

Per scope, an `open` inside a block switches the rest of that block only:

```haskell
summary values =
  open Lisp.Notation
  (record (count (length values)) (total (foldLeft _+_ 0 values)))

next = summary [1, 2, 3] -- Standard surface again
```

Per expression, a local open switches one parenthesized group.
`Lisp.Notation.( ... )` embeds Lisp in standard code, and
`Standard.Notation.( ... )` embeds standard code in Lisp:

```haskell
rates = Lisp.Notation.(
  list
    (pair "low" 0.5)
    (pair "high" 2.0))
```

```scheme
(define (scaled values) Standard.Notation.(map (x ⇒ x * 10) values))
```

Four properties of the reader and the libraries make this work:

1. Fixity and mixfix parsing are scoped bindings. `%mixfix off` is a notation
   binding like any other, so it applies inside `Lisp.Notation`'s scope and ends
   with it.
2. The reader is sequential.  It lexes with the token rules of the current
   scope, and a scope changes only at a point it has already read: after a
   binding line, or at the start of a local-open group.  So `;` becomes the
   comment token exactly where Lisp begins, and the text before that point was
   already lexed with `--`.
3. Newlines inside parentheses are whitespace.  Lisp code embedded in an
   indented standard file can be formatted freely without the layout rule
   reading it as block lines.
4. Values never switch.  The two syntax layers export only notation, so
   switching cannot change what `map` or `List` means, and a list built in Lisp
   code is the same type as a list built in standard code.

The recommended convention is one surface per module, with inline switches only
for small embedded pieces such as a macro body that is easier to read as a tree,
or a data table.  This is a style rule, and the compiler accepts any mixture.

## Converting between surfaces

### Kernel printing and real conversion

The trivial converter expands a file to kernel terms and prints them as
s-expressions.  That is always correct, because kernel terms are the meaning,
and it is what `mlisp expand` does.  It is unreadable as source: comments are
gone, every `if` is an application of `if_then_else_`, every list is a chain of
`_∷_`, and the definitions of a module have become one nested `%let`.

Real conversion works one level higher, on the shared form tree.  The source
surface's rules read the file into shared forms, and the target surface's rules
print those forms.  Nothing is expanded, so `match`, `cond`, records and lists
survive as themselves.

### Lossless trees

The shared tree keeps everything needed to print the file again.  Comments,
blank lines and the choices that do not affect meaning (which rule produced a
node, whether a definition was one line or an indented block) are trivia
attached to the nodes, in the style of rust-analyzer and Roslyn.  A comment on
its own line belongs to the node after it, and a comment at the end of a line
belongs to the node it follows.  The printer translates comment syntax, so
`-- note` becomes `; note`.  Comment text is never edited.

### Printers come from rules

A template rule is a pattern (its pieces) plus a template, and the pair can be
read in either direction.  Read forward, it turns text into a form.  Read
backward, it turns a form into text.  Each surface's printer is derived from its
rules this way, so a new rule, including a user's rule, is printable as soon as
it is defined.  When several rules can print the same form, the printer uses the
rule recorded in the trivia if it belongs to the target surface, and otherwise
the most specific rule.

Calls of a program's procedural macros are printed unexpanded, as ordinary
applications in the target surface, with each argument written so that the
target surface reads it as the same tree.  A procedural macro receives its
arguments as shared form trees, which are the same whichever surface wrote them,
except where the Lisp surface calls a variadic macro: `(+ 1 2)` is a call of
`+`, which the macro receives unexpanded, while `1 + 2` is `(_+_ 1 2)`.  So
`debug (1 + 2)` becomes `(debug (_+_ 1 2))`, and the conversion does not change
what the macro sees.  `Syntax.render` always prints the standard surface, so
`debug` produces `"1 + 2 = 3"` from both spellings
([macros](macros.md#surface-conversion)).  The variadic macros themselves are
printed as the operators they fold, as [variadic arithmetic and
logic](#variadic-arithmetic-and-logic) describes.

### Fallback

Some nodes have no rule in the target surface.  When the target surface has
another form with the same meaning, the converter prints that form.  The Lisp
surface has no `where`, so a `where` becomes a `let`:

```haskell
sumOfSquares a b = square a + square b where square x = x * x
```

```scheme
(define (sumOfSquares a b) (let ((square (lambda (x) (* x x)))) (+ (square a) (square b))))
```

A node that the target surface cannot write at all stays in its source surface
inside a local open of the source syntax layer.  A call of a program's macro is
such a node when the target surface cannot write its arguments as the trees that
the macro receives.  The Lisp `(define main (debug (+ 1 2)))` passes `debug` a
call of the variadic `+`, which the standard surface has no way to write, so it
converts to this:

<!-- example: skip -->
```haskell
main = Lisp.Notation.(debug (+ 1 2))
```

Everything inside the fallback group is printed in the source surface, so
fallbacks never nest.  The goal is that every node can be printed this way, so
that conversion is total.  The converter falls short of it in three ways, and
reports each node it cannot print with the error `unconvertible`:

- A local open is a parenthesized group, inside which newlines are whitespace,
  so the fallback holds only text of one line without comments, and not a block
  argument of a macro or a quoted block.
- Opening the other surface's notation hides the program's own syntax rules, so
  a use of one that the target surface cannot print has no fallback.
- A quotation never uses the fallback, so the converter refuses a quoted tree
  that the target surface would read as another tree: a quoted block, whose
  lines the standard rules build of kernel forms that name the kernel only in
  the scope of those rules, or the Lisp layer's `⧺` in a quoted tree, which the
  standard surface reads as a part of the operator `_⧺_`.

### Renaming clashing locals

A name can clash with the target surface's notation.  A Lisp parameter called
`then` is fine in Lisp, but in the standard surface `if flag then then else ...`
does not parse, because `then` is a part of `if_then_else_`.  The converter
writes such a name in parentheses, `(then)`, where the literals of the enclosing
rule do not apply ([notation](notation.md#contextual-literal-tokens)), so the
name stays the same, whether it is a local or exported.

In the Lisp surface, `pair` and `Cons` name the constructors `_,_` and `_∷_` in
every pattern, so a pattern variable spelled like one of them would read as the
constructor.  A conversion to the Lisp surface renames such a variable and its
uses by appending the smallest number that no name of the module has, as in
`pair1`.  A definition of the module called `pair` keeps its name, and the
converter then writes the pair constructor as `_,_`.

### Programs without a surface

A program of a project with `prelude = "none"` is written in raw kernel forms,
which no surface's prelude binds.  The converter writes it in the target surface
with the kernel's own names: the result opens `import "kernel"` on its first
line and keeps each `%` name that the surface has no form for.  This
kernel-only program:

<!-- example: value 42 -->
```scheme
(%define double (%lambda (%clause (n) (%integer.add n n))))
(%define main (double 21))
```

converts to the standard surface as this:

<!-- example: value 42 -->
```haskell
open (import "kernel")
double n = %integer.add n n
main = double 21
```

The kernel's starting scope has no fixities, so the first conversion of a
kernel-only program writes every operator as a function, as in `_∷_ x rest`, and
converting the result again writes `x ∷ rest`.

### The round-trip check

For a target surface with printer `print` and reader `parse`, conversion is
correct when

```text
parse (print tree) == tree
```

with equality ignoring trivia.  The converter runs this check on every file it
produces, and a failure is a converter bug reported with the smallest failing
node.  The same property is a property test for every syntax rule in the
standard library: generate trees that the rule can print, print them, read them
back and compare.  A user's rule can be checked the same way with `mlisp check`.

### Tools

`mlisp format file.mlisp` reads a file and prints it in its own surface with
canonical layout, keeping comments and blank lines.
`mlisp convert --to lisp file.mlisp` and
`mlisp convert --to standard file.mlisp` print the file in the other surface.

Once conversion is total and checked, an editor can show any file in its
reader's preferred surface: convert on open, edit the converted text, and
convert back on save.  The file on disk keeps its own surface, and unchanged
nodes keep their original trivia.

### Worked example

A Lisp source file:

```scheme
; Classify a reading.  Readings above the limit are reported.
(signature classify (→ Integer Integer (Option String) (Option String)))
(define (classify reading limit then)
  (cond
    ((> reading limit) (Some (⧺ "high: " (show reading))))
    ((< reading 0) (Some "negative"))
    (otherwise then)))                      ; Parameter then holds the default answer
```

`mlisp convert --to standard classify.mlisp` prints:

```haskell
-- Classify a reading.  Readings above the limit are reported.
classify : Integer → Integer → Option String → Option String
classify reading limit (then) =
  if reading > limit then Some ("high: " ⧺ show reading)
  else if reading < 0 then Some "negative"
  else (then) -- Parameter then holds the default answer
```

The steps are:

1. The comments become `--` comments attached to the same nodes.  Their text is
   unchanged, so the second comment still says `then`.
2. `(→ Integer Integer (Option String) (Option String))` is a right-nested
   arrow, printed with the type-level `_→_`.
3. `(define (classify reading limit then) ...)` is a `define` with one clause of
   three patterns, which the standard printer writes as a definition line.
4. The parameter `then` would not read back, because the branch `else then`
   does not parse.  The printer writes it `(then)` everywhere it is bound or
   used, where the literal `then` of `if_then_else_` does not apply, and the
   parameter keeps its name.
5. `cond` expands to nested `if_then_else_` applications.  The standard surface
   has no `cond` rule, and the shared tree is the `if` chain, so the printer
   writes `if ... else if ... else`.
6. `(> reading limit)` resolved to `_>_` when the Lisp file was read, and the
   variadic `(⧺ "high: " (show reading))` expands to `_⧺_`.  The standard
   printer writes both infix, adding parentheses only where precedence requires
   them.

Converting the result back with `mlisp convert --to lisp` gives the original
file, apart from the spaces before the last comment.  The `if` chain now carries
trivia from a standard-surface read, which names no Lisp rule, so the Lisp
printer falls back to its most specific rule for an `if` whose else branch is
another `if`, which is `cond`.
