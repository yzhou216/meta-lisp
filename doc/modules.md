<!--
SPDX-FileCopyrightText: 2026 Yiyu Zhou <yiyu@yiyuzhou.io>

SPDX-License-Identifier: GPL-3.0-or-later
-->

# Modules

A Meta Lisp module is a record.  A file is a block, and a file that ends in a
binding evaluates to the record of its bindings, including the notation it
declares. `import "path"` compiles a file once and returns its record, `open`
brings a record's names and notation into scope, and `.` reaches a single field.
There is no separate module language.  Signatures, abstract types and the rules
for second-class type members are part of the type system and are described in
[types](types.md#module-types).

## Files are modules

Every line of a block except the last is a binding, and the last line is the
block's value.  When the last line is also a binding, the value is a record with
one field for each name the block binds.  A file is a block, so a file of
definitions is a module:

```haskell
-- Shapes and their measurements

type Shape =
  | Circle Float
  | Rectangle Float Float

area : Shape -> Float
area shape = match shape
  | Circle radius => Float.(pi * radius * radius)
  | Rectangle width height => Float.(width * height)

infix 4 _largerThan_

first largerThan second = area first > area second
```

Importing this file gives a record with the type member `Shape` and its
constructors `Circle` and `Rectangle`, the fields `area` and `_largerThan_`, and
the notation `infix 4 _largerThan_`.  Its type, in the notation of
[types](types.md#version-1), is:

<!-- example: skip -->
```haskell
{
  type Shape = | Circle Float | Rectangle Float Float,
  area : Shape -> Float,
  _largerThan_ : Shape -> Shape -> Boolean
}
```

The rule is the block rule, so it holds for nested blocks as well as files.  A
definition whose body is an indented block of bindings defines a nested module:

```haskell
Temperature =
  toFahrenheit degrees = Float.(degrees * 1.8 + 32.0)
  toCelsius degrees = Float.((degrees - 32.0) / 1.8)
```

`Temperature.toFahrenheit 100.0` is `212.0`.  A file or block that ends in an
expression has that expression's value.  A file whose last line is a list of
test cases evaluates to the list, and a file whose last line names a sealed
module evaluates to that module, which is how a file exports abstract types (see
the
[complete example](#a-complete-example)).

## What a module exports

| Binding | Kernel form | In the record |
|---|---|---|
| Value definition | `%define` | A field |
| Signature | `%signature` | The type of its field |
| Data type | `%data` | A type member, with its constructors as fields |
| Type alias | See [kernel](kernel.md) | A type member |
| Alias | `%alias` | A field, with the fixity the alias copied |
| Fixity declaration | `%fixity` | Notation |
| Syntax rule | `%syntax` | Notation |
| Token rule | `%token` | Notation |
| Mixfix setting | `%mixfix` | Notation |
| Macro | `%macro` | A macro binding |
| Open | `%open` | Nothing |
| Hide | `%hide` | Removes the hidden names |

The record is built from the bindings visible at the end of the block:

- Each spelling appears once in each namespace.  A later definition of a name,
  in a later recursive group, shadows an earlier one, and only the later one is
  exported.
- Names removed with `hide` are absent.
- Names that `open` brought into scope are not fields.  A Lisp-surface file in a
  standard-prelude package starts with `open Lisp.Notation`, and a file that
  uses floats often starts with `open Float`.  If `open` exported what it
  brought in, importing those files would switch the importer to the Lisp
  surface or to float arithmetic.
- Notation declared at the top level of the block travels with the record in
  declaration order, and `open` replays it in that order.

A module re-exports a single name by defining it again, as in `map = List.map`,
or with `alias map List.map`, which also copies the fixity.  It re-exports a
whole module as a field, as in `List = import "list"`, which importers reach as
`Standard.List.map`.  Version 1 has no form that re-exports all of another
module's names and notation at once, the way OCaml's `include` does, and
[open questions](open-questions.md) tracks whether it needs one.

`hide` at the top level keeps helpers private:

```haskell
square x = x * x
sumOfSquares list = foldLeft (total x => total + square x) 0 list
hide square
```

The module exports `sumOfSquares` only.  A module cannot hide a type that the
type of an exported binding mentions, or some of the constructors of an exported
data type.  Both would leave importers with a type they could see but not name
or match, and a signature is the way to make a type abstract
([types](types.md#version-1)).  A syntax rule or macro of the module may still
refer to a hidden helper, because templates are hygienic and resolve names where
they are defined; the compiled module keeps such helpers, and importers still
cannot name them
([macros](macros.md)).

## Importing a file

### The import form

`import` is the prelude's name for the kernel form `%import`.  Its argument must
be a string literal, because the compiler resolves and compiles imports before
it type checks the importing file. `import` with a computed path, or `import`
passed as a function value, is an error.  An import can appear wherever an
expression can, and these are the usual forms:

<!-- example: skip -->
```haskell
Stack = import "stack"
open import "geometry"
open (import "matrix") only _@_ multiply
```

<!-- example: skip -->
```scheme
(define Stack (import "stack"))
(open (import "geometry"))
```

`import` returns the module's value: the record of its fields, or whatever the
file's last expression evaluates to.  The compiler also attaches the module's
static description, which holds its type with type members, its notation and its
macros. `open` uses the static description, and the record type checks like any
other record. `import "kernel"` returns the kernel's primitives, which is how
code outside the prelude reaches `%lambda` and the rest.

### Path resolution

An import path names a file without its `.mlisp` extension.  Segments are
separated by `/` on every platform, and matching is exact and case-sensitive
even on file systems that ignore case.  An empty segment, a `.` or `..` segment
after the leading ones, a trailing `/` or a written `.mlisp` extension is an
error.

A path that starts with `./` or `../` is relative to the directory of the
importing file, and nothing else is searched.  Any other path is a bare path,
and the compiler looks for it in each of these places:

1. the directory of the importing file
2. each source directory of the current package, in manifest order
3. when the first segment names a dependency in the manifest or a bundled
   package (`standard`, `lisp` or `unicode`), the rest of the path within that
   package's source directories; a bare package name on its own means the
   package's library file
4. `kernel`, which names the kernel's primitives

Exactly one distinct file must match.  If none does, the error lists every place
searched.  If two different files match, the error lists both, and a `./` path
or a new file name settles it.  The same file found twice, for example through
the importing file's directory and a source directory, counts once.  A path may
not resolve outside the current package's root directory, so `../` cannot climb
out of the package, and another package's files are reachable only through its
name.

For an importing file `source/report/summary.mlisp`, with source directories
`["source"]` and a dependency `matrix`:

| Path | Resolves to |
|---|---|
| `"./format"` | `source/report/format.mlisp` |
| `"../statistics"` | `source/statistics.mlisp` |
| `"statistics"` | `source/statistics.mlisp`, found through the source directory |
| `"format"` | `source/report/format.mlisp`, or an error if `source/format.mlisp` also exists |
| `"matrix"` | the library file of the `matrix` package |
| `"matrix/vector"` | `vector.mlisp` in the source directories of `matrix` |
| `"unicode"` | the bundled `Unicode` module |

### Caching, identity and evaluation order

Each resolved file is compiled once per build and evaluated once per run of the
program.  Every import of the same file, from any importer, returns the same
module, so abstract types sealed inside it are the same types everywhere.  Since
modules are pure, sharing one evaluation is unobservable except in running time.

When a program runs, every module it reaches is evaluated after its
dependencies, in depth-first order following imports in the order they appear in
the text, and the entry module comes last; the runner then prints its `main`
field.  The order is observable only through aborts and non-termination: if two
modules would both abort, the first in this order is the one that does.

## Using a module

### Qualified access

`.` projects a field, and it works the same on modules as on any record:

<!-- example: skip -->
```haskell
Stack.push 1 Stack.empty                 -- Value
size : Geometry.Shape -> Float           -- Type
Geometry.Circle radius => radius         -- Constructor in a pattern
Standard.List.map                        -- Nested module
Matrix._@_ left right                    -- Operator used as a prefix function
```

`.` binds tighter than application, so `f record.field` is `f (record.field)`.
The prelude declares `.` a delimiter, so `Stack.push` is three tokens, while
number literals are lexed first and `3.14` stays one.  Qualified access reaches
values, types, constructors and macros and applies no notation: `Matrix._@_`
works without `_@_`'s fixity, and infix use needs an `open`.

### Open

`open M` is a binding line that brings everything in `M` into scope for the rest
of its block: each value, constructor and type under its own spelling, each
macro, and all of `M`'s notation, applied in the order `M` declared it.  Opened
names shadow earlier bindings of the same spelling, including prelude names.
Since `open` is a binding, it can appear at the top of a file or inside any
block:

```haskell
hypotenuse a b =
  open Float
  squareRoot (a * a + b * b)
```

The operand of `open` must be a static module expression, such as a module name,
an `import` with a literal path, or a projection of a static module, because the
reader needs to know which names and notation the line brings in when it reaches
the line.  A module must be defined before it is opened, since notation scope is
forward-only.  Opening a function parameter is an error, even when the parameter
is a record.

### Selective open

`open M only name...` brings in only the listed names:

<!-- example: skip -->
```haskell
open (import "matrix") only _@_ multiply
```

<!-- example: skip -->
```scheme
(open (import "matrix") only _@_ multiply)
```

Each listed spelling brings every binding `M` has under that spelling: a value
or constructor, a type, a macro, and the fixity of the spelling.  A type's
constructors are separate names, so `open Geometry only Shape Circle` brings the
type and one constructor.  A listed name that `M` does not have is an error that
suggests close spellings.  Syntax rules and token rules come only with a full
`open`; to take most of a module's rules, open it and `hide` the rest.  Renaming
needs no special form: `alias times Matrix.multiply` binds `times` to the same
value with the same fixity.

### Local open

`M.( ... )` opens `M` for one parenthesized group:

```haskell
distance x y = Float.(squareRoot (x * x + y * y))
row = Lisp.Notation.((list 1 2 3))
```

The reader applies `M`'s notation at the opening parenthesis and drops it at the
closing one, so a local open is the way to embed a few lines of another surface.
The same rule about static module expressions applies.

### Hide

`hide name...` removes names for the rest of the block.  A hidden name is
unbound afterwards, even when an outer scope also bound it, so `hide _+_` after
`open Float` leaves no `_+_` in scope.  At the top level of a module, hidden
names are also left out of the module's record.  `hide` also removes syntax
rules; [notation](notation.md) says how a rule is named for `hide` and how
hiding interacts with fixity.

### Notation and the open-conflict warning

Notation is exported like any other binding, and `open` brings it in.
[Notation](notation.md) describes how fixity, syntax rules and token rules work
once they are in scope.  Fixity belongs to a spelling, so opening a module can
change how an operator already in scope parses.  When `open`, with or without
`only`, brings a fixity for a spelling that already has a different fixity in
scope, the opened fixity wins for the rest of the block and the compiler warns:

```text
open-fixity

  warning: open changes the fixity of _++_
   ╭─[source/report.mlisp:3:1]
 2 │
 3 │ open (import "pretty")
   · ───────────┬──────────
   ·            ╰─┤ _++_ was infix right 5 (from Standard.Notation); the module from "pretty" declares infix left 6.
   ·              │ From here to the end of the block, a ++ b ++ c groups as (a ++ b) ++ c.
   ╰────
  help: open only the names you need, or write Pretty.( ... ) where its fixity is wanted.
```

Opening a module whose fixity for a spelling matches the one in scope is silent.
Whether some conflicts should be errors is an
[open question](open-questions.md).

## Imports form an acyclic graph

The import graph must be acyclic.  The reader reads a file in one pass and needs
the notation of every module the file opens before it can read the lines after
the `open`, so the module must be compiled first.  Type checking needs the
module's types for the same reason, macro expansion needs its macros compiled,
and strict evaluation needs its record to exist before the importer's record is
built.  A cycle would ask for a module's notation, types or value before they
exist.

```text
import-cycle

  error: these imports form a cycle
   ╭─[source/token.mlisp:5:10]
 4 │
 5 │ Parser = import "parser"
   ·          ───────┬───────
   ·                 ╰─┤ source/parser.mlisp, line 3, imports "lexer"
   ·                   │ source/lexer.mlisp, line 2, imports "token"
   ·                   │ source/token.mlisp, line 5, imports "parser"
   ·                   │ A file cannot be read until the notation of every module it opens is known, so imports cannot form a cycle.
   ╰────
  help: move what these files share into a new file that each of them imports.
```

The same rule means mutually recursive types and functions must live in one
file, where they can share a recursive group.  The cycle check covers the
prelude too: a prelude cannot import a file that starts with that prelude in
scope.

## The prelude

The prelude is the implicit outermost scope of every file.  Each file starts as
if its first lines opened the prelude's modules, and since those bindings are
the outermost ones, any file can shadow or hide prelude names.  The `prelude`
key of the manifest picks the starting scope:

| `prelude` | Starting scope of each file |
|---|---|
| `"standard"` (default) | `Standard`, then `Standard.Notation` |
| `"lisp"` | `Standard`, then `Lisp.Notation` |
| `"none"` | Kernel primitives only |
| A path ending in `.mlisp` | That file's record |
| The name of a dependency | That package's library file |
| A list such as `["standard", "library/testing.mlisp"]` | Each entry in order |

Both bundled preludes bind the module names `Standard` and `Lisp`, so
`open Lisp.Notation` and `Standard.Notation.( ... )` work in either surface.
Other bundled libraries are imported, as in `import "unicode"`.
[Prelude](prelude.md) describes what `Standard` and `Standard.Notation` contain
and how they bootstrap from kernel forms.

A file switches surface with a binding line.  In a package whose prelude is
`"standard"`, a file whose first line is `open Lisp.Notation` is read with Lisp
notation from the second line on.  [Surfaces](surfaces.md) describes mixing.

A custom prelude file, and every file of the same package that it imports,
starts with the kernel primitives in scope, since nothing else exists yet;
prelude code is the only code that starts this way.  A list composes preludes,
which matters because `open` does not re-export: a package that wants the
standard prelude plus a few testing helpers lists both, and its files start with
both opened.  In a list, each file entry starts with the entries before it as
its prelude, so `library/testing.mlisp` above is written with the standard
prelude in scope.  Each package is compiled with its own manifest's prelude.  A
dependency written against the Lisp prelude can be used from a standard-prelude
package, because the two preludes share the value layer `Standard`.

## The manifest

A package is a directory with a manifest, `mlisp.toml`, at its root.  The
manifest names the package, picks its prelude and lists its source directories
and dependencies.  The language itself has no pragmas, and apart from the
prelude and the dependencies, no manifest setting changes what a program means.

```toml
[package]
name = "inventory"
version = "1.2.0"
prelude = "standard"
source-directories = ["source", "shared"]
library = "source/inventory.mlisp"
main = "source/main.mlisp"

[dependencies]
matrix = { path = "../matrix" }
calendar = { git = "https://example.org/calendar.git", commit = "9c1e4b7f0d2a8e6c3b5f1a7d9e0c2b4f6a8d1e3c" }

[expansion]
depth-limit = 1000
step-limit = 100000000

[format]
unicode-symbols = true
```

| Key | Default | Meaning |
|---|---|---|
| `package.name` | Required | Lowercase letters, digits and hyphens, starting with a letter. Importers use it as the first segment of a path. It cannot be `kernel`, `standard`, `lisp`, `unicode` or `none`. |
| `package.version` | Required | `major.minor.patch`. Recorded in interface files; version 1 has no registry and does no version resolution. |
| `package.prelude` | `"standard"` | A string or a list of strings, as in [the prelude](#the-prelude). Paths are relative to the manifest. |
| `package.source-directories` | `["source"]` | Directories that bare import paths are resolved against, in order. |
| `package.library` | `source/<name>.mlisp` | The file other packages get with `import "<name>"`. |
| `package.main` | `source/main.mlisp` | The file whose `main` field `mlisp run` evaluates and prints. |
| `dependencies.<name>` | None | `{ path = "..." }` for a local directory, or `{ git = "...", commit = "..." }` with a full commit hash. The key must equal the dependency's `package.name`. |
| `expansion.depth-limit` | `1000` | The deepest chain of nested macro expansions; `0` turns the limit off. See [macros](macros.md). |
| `expansion.step-limit` | `100000000` | The most evaluator steps one macro run may take; `0` turns the limit off. |
| `format.unicode-symbols` | `true` | Whether `mlisp format` writes the main Unicode spelling of a symbol written with an ASCII shorthand, such as `≤` for `<=`. See [notation](notation.md#main-spellings-and-shorthands). |

A dependency is pinned by its path or its commit, so a build needs no lock file
and gives the same result on every machine.  A build contains at most one
package of each name; two dependencies that lead to different sources for the
same name are an error.  The manifest has no other settings.  Compiler flags
that would change meaning are pragmas under another name, and [goals](goals.md)
rules pragmas out.

## Separate compilation

Compiling a module writes an interface file and the module's compiled code into
the `build` directory next to the manifest, one pair per source file (for
example `build/source/score.interface`).  An importer needs only the interface
of each module it imports, so a dependency is never re-read or re-checked to
compile the files that use it.  The interface holds:

- a format version and the compiler version
- hashes of the source file, of the manifest settings that affect it, and of the
  interface of each module it imports
- the module's type: each field with its type scheme and constraints, each type
  member with its definition or, for an abstract type, its identity, each data
  type's constructors, and whether each data type admits equality and ordering
- the module's notation in declaration order: fixity declarations, syntax rules
  with their pieces and templates and the hygiene information templates need,
  token rules and the mixfix setting
- each macro, as a reference to the compiled code that runs it and to the
  modules that code depends on
- source spans of exported bindings, so diagnostics in importers can point at
  definitions in the dependency

A module is recompiled when its source changes, when a manifest setting that
affects it changes, or when the interface of a module it imports changes.  When
a module's code changes and its interface does not, its importers are not
re-read or re-checked.  Inferred types are part of the interface, so a change to
a function body that changes its inferred type changes the interface; signatures
on exported definitions keep interfaces stable.  A macro's code is part of what
importers use, so any change to a macro changes the interface.  Compilation is a
pure function of the sources, the manifest and the compiler version, so equal
inputs give equal interface files and build caches can be shared between
machines.  [Implementation](implementation.md) defines both file formats.

## Modules as values

A module is a record, so in version 1 everything that works on records works on
modules without type members.  Such a module can be passed to functions,
returned, stored and chosen at run time:

```haskell
ascending = { before = _<_, name = "ascending" }
descending = { before = _>_, name = "descending" }
-- Both : Comparable a => { before : a -> a -> Boolean, name : String }

order newestFirst = if newestFirst then descending else ascending
```

Inside a function that receives such a record its fields are monomorphic, as for
any parameter.  Notation never travels with a value: a function that receives a
module can project its fields but cannot open it.

A module with type members is second class in version 1
([types](types.md#version-1)).  It can be bound to a name, aliased by binding it
to another name (`Q = Queue`, after which `Q.Queue` and `Queue.Queue` are the
same type), opened, projected, sealed, and nested as a field of another module.
It cannot be passed to a function, returned from one, stored in a data
structure, or chosen at run time:

<!-- example: skip -->
```haskell
Map = if fast then FastMap else TreeMap
```

```text
second-class-module

  error: a module with type members cannot be chosen at run time in version 1
   ╭─[source/main.mlisp:4:7]
 3 │
 4 │ Map = if fast then FastMap else TreeMap
   ·       ────────────────┬────────────────
   ·                       ╰─┤ FastMap and TreeMap have type members, so they are second-class modules.
   ·                         │ They can be bound, opened, projected and sealed, but not passed to if_then_else_.
   ╰────
```

First-class modules with type members, elaborated in the style of 1ML, are the
later plan that makes this definition work once it has a signature such as
`Map : MapSignature`, and that turns functors into ordinary functions;
[types](types.md#later-first-class-modules) describes the plan and its open
points.  Notation stays static even then, because the reader needs it before it
reads the code that uses it.

## Macros and phases

A procedural macro is a binding that a module exports like a value, and
importers reach it with `open` or a qualified name such as
`Debugging.debug (1 + 2)`.  A macro used in a module must be defined in a module
that the using module imports, and using a macro in the module that defines it
is an error:

```text
macro-phase

  error: the macro debug cannot be used in the module that defines it
    ╭─[source/debugging.mlisp:12:3]
 11 │
 12 │   debug (1 + 2)
    ·   ──────┬──────
    ·         ╰── A macro runs while the modules that use it are compiled, so its own module must be compiled first.
    ╰────
  help: move debug into its own file and import that file here.
```

The import graph gives the phase order.  Before the compiler reads a module, it
compiles every module that module imports.  When expansion reaches a macro call,
the compiler evaluates the module that defines the macro, with its dependencies,
in the compile-time evaluator and runs the macro there.  An abort or an exceeded
expansion limit during that evaluation is a compile error reported at the macro
call.

Racket marks imports used at compile time with `for-syntax` and instantiates a
module separately for each phase, because its modules can have effects.  Meta
Lisp imports carry no phase marks.  Modules are pure, so a module evaluated at
compile time has the same value it has at run time, and one module can supply
both macros and run-time values.  Syntax rules are templates and need no
evaluation, so a module can use a `syntax` rule on the lines after the one that
defines it.  [Macros](macros.md) covers expansion, hygiene and the limits on
what a macro can see.

## A complete example

A small package that ranks students' scores, with three files in the standard
surface and one in the Lisp surface:

```text
scores/
  mlisp.toml
  source/
    main.mlisp
    queue.mlisp
    score.mlisp
    statistics.mlisp
```

```toml
[package]
name = "scores"
version = "0.1.0"
prelude = "standard"
main = "source/main.mlisp"
```

`score.mlisp` defines a record type, two functions and an operator with its
fixity:

<!-- example: file source/score.mlisp -->
```haskell
-- Student scores and how they compare

type Score = { points : Integer, student : String }

score : String -> Integer -> Score
score student points = { student, points }

bonus : Integer -> Score -> Score
bonus extra entry = { entry with points = entry.points + extra }

infix 4 _beats_

_beats_ : Score -> Score -> Boolean
winner beats loser = winner.points > loser.points
```

`queue.mlisp` seals its implementation and ends in an expression, so its value
is the sealed module and the type `Queue` is abstract to every importer:

<!-- example: file source/queue.mlisp -->
```haskell
-- First-in, first-out queues with a hidden representation

type Signature =
  {
    type Queue a,
    empty : Queue a,
    push : a -> Queue a -> Queue a,
    pop : Queue a -> Option (a, Queue a)
  }

implementation : Signature
implementation =
  type Queue a = | Halves (List a) (List a)
  empty = Halves [] []
  push item (Halves front back) = Halves front (item :: back)
  pop (Halves [] []) = None
  pop (Halves [] back) = pop (Halves (reverse back) [])
  pop (Halves (first :: rest) back) = Some (first, Halves rest back)

implementation
```

`statistics.mlisp` switches to the Lisp surface on its first line, which is
still read with the standard prelude's notation:

<!-- example: file source/statistics.mlisp -->
<!-- example: prelude standard -->
```scheme
open Lisp.Notation
; Summary statistics over lists of scores

(open (import "score"))

(signature total (-> (List Score) Integer))
(define (total scores)
  (foldLeft (lambda (sum entry) (+ sum entry.points)) 0 scores))

(signature average (-> (List Score) (Option Integer)))
(define (average scores)
  (match scores
    (Nil None)
    (_ (Some (/ (total scores) (length scores))))))

(signature best (-> (List Score) (Option Score)))
(define best
  ([Nil] None)
  ([(Cons first rest)]
     (match (best rest)
       (None (Some first))
       ((Some other) (if (beats other first) (Some other) (Some first))))))
```

`main.mlisp` uses all three:

<!-- example: file source/main.mlisp -->
<!-- example: value { adaBeatsGrace = True, average = Some 90, best = Some { points = 92, student = "Ada" }, nextStudent = "Ada", total = 270 } -->
```haskell
-- Ranks a small class and summarizes the results

open import "score"
Statistics = import "statistics"
Queue = import "queue"

entries = [score "Ada" 92, score "Grace" 88, bonus 5 (score "Edsger" 85)]

waiting = foldLeft (queue entry => Queue.push entry.student queue) Queue.empty entries

nextStudent = match (Queue.pop waiting)
  | None => "nobody"
  | Some (student, _) => student

main =
  {
    adaBeatsGrace = score "Ada" 92 beats score "Grace" 88,
    average = Statistics.average entries,
    best = Statistics.best entries,
    nextStudent,
    total = Statistics.total entries
  }
```

`mlisp run` compiles `score`, then `statistics`, then `queue`, then `main`,
following the imports of `main.mlisp` in text order, and prints the value of
`main`:

```text
{ adaBeatsGrace = True, average = Some 90, best = Some { points = 92, student = "Ada" }, nextStudent = "Ada", total = 270 }
```

The example exercises these parts of the module system:

- `open import "score"` brings in `_beats_` together with its fixity, so
  `main.mlisp` can write `score "Ada" 92 beats score "Grace" 88`.  In
  `statistics.mlisp` mixfix is off, and `beats` resolves to `_beats_` as a
  prefix function.
- `statistics.mlisp` is in the Lisp surface and `main.mlisp` uses its functions
  directly.  Its `open Lisp.Notation` is not exported, so importing it does not
  change how `main.mlisp` is read.
- Both `statistics` and `main` import `score` with a bare path, which resolves
  to `source/score.mlisp` through the importing file's directory and the source
  directory alike.  The file is compiled once, and `Score` is the same type in
  both importers.
- `Queue.Queue String` is abstract in `main.mlisp`.  Writing
  `Queue.Halves [] []` there is an error saying the module has no field
  `Halves`, and `waiting == Queue.empty` is an error saying the abstract type
  `Queue.Queue String` does not admit equality.
- The type `Signature` is not exported, because `queue.mlisp` ends in an
  expression.  A program that wants to name the signature puts it in a file of
  its own.
