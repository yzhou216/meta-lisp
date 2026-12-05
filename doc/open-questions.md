<!--
SPDX-FileCopyrightText: 2026 Yiyu Zhou <yiyu@yiyuzhou.io>

SPDX-License-Identifier: GPL-3.0-or-later
-->

# Open questions

Each entry gives the question, the current position, and the milestone it
blocks, where it blocks one.  Milestones are defined in
[implementation](implementation.md#milestones).  Answers must keep every
[non-negotiable](goals.md#non-negotiables).

## Language design

### Overloading

`_+_` is integer addition, Float arithmetic needs `open Float` or `Float.(...)`,
and `_⧺_` joins strings only, while lists use `List.append`.  Equality,
ordering and `show` rely on built-in `Equatable` and `Comparable` constraints in
the style of Standard ML equality types
([types](types.md#equality-and-ordering)).

The options are type classes as in Haskell, or modular implicits as proposed for
OCaml.  Type classes are well understood and work with inference.  Modular
implicits fit "modules are records" better, but they are less proven.  Either
choice decides how the prelude is written, so it should be made before the value
layer grows large.  It does not block M0 to M5.

### How far procedural macros go

Template `syntax` rules cover most notation and are simple to explain in error
messages.  Procedural macros (`Syntax → Syntax` functions) are what make Meta
Lisp a Lisp in practice, and they bring compile-time evaluation and phase
separation with them.  The current plan is to include them, in M5.  Choosing
templates only would remove the phase rules in
[macros](macros.md#phase-separation) and weaken goal 6.

### Numeric or relative fixity

Fixity uses numeric levels.  Third-party operators then have to fit between
fixed integers.  The proposal is relative declarations as sugar,
`infix left above _+_ below _*_ _@_`, resolving to the same ordering.  Not
blocking.

### Conflicting fixity on `open`

When `open` brings a fixity that differs from one already in scope for the same
spelling, the later one wins and the compiler warns
([notation](notation.md#fixity)).  The alternative is to make it an error and
require `hide` first, which is stricter and noisier.

### Case convention

The standard library uses camelCase for values (`foldLeft`, `squareRoot`) and
capitalized names for types, constructors and modules (`Option`, `Some`,
`List`).  Capitalization carries no meaning in Meta Lisp, since constructors are
recognized by scope, so this is a style rule only.

The ML family is split:

| Language | Values | Types | Constructors and modules |
|---|---|---|---|
| Standard ML (Basis Library) | camelCase: `List.foldl`, `Int.toString`, `String.concatWith` | lowercase: `int`, `string` | Structures capitalized (`List`), signatures in capitals (`LIST`), Basis constructors in capitals (`SOME`, `NONE`) |
| OCaml | snake_case: `List.fold_left`, `string_of_int` | snake_case: `int list` | Capitalized: `Some`, `List` |
| F# | camelCase: `List.map`, `Option.defaultValue` | PascalCase | PascalCase |
| Haskell, Elm, PureScript | camelCase | PascalCase | PascalCase |
| Lisp (Scheme, Common Lisp) | kebab-case: `fold-left`, `string-append` | | |

OCaml is the main snake_case language in the family.  Standard ML, F# and most
later ML-derived languages use camelCase for values and capitalized names for
types and constructors, which is the convention Meta Lisp follows now.

Kebab-case names such as `fold-left` are legal in both surfaces, since operators
need spaces around them.  The open question is whether the Lisp layer should add
kebab-case aliases for the whole value layer.  That would make Lisp code look
native, but every library function would have two names.

### Negative number literals

Negative numbers are written `- 1`, using prefix `-_`.  The kernel could lex
`-1` as a literal instead, which reads better but makes `f -1` mean `f (-1)`,
while `f - 1` means subtraction.

### Literal forms

[Kernel](kernel.md#number-literals) currently rejects `0x1F`, `1_000` and `1e10`
(an exponent needs a decimal point), which keeps those spellings free.  Still to
decide: hexadecimal and binary literals, digit separators, and whether there is
a character type with its own literal syntax.  These are kernel changes, so they
count against the closed list in [goals](goals.md#3-nothing-reserved) and need
care.

### Contextual keyword collisions

Inside a rule's parse, a literal token wins over a name with the same spelling,
so in `if flag then then else other` the second `then` is a parse error and the
name must be written `(then)`
([notation](notation.md#contextual-literal-tokens)).  This is simple and
predictable.  The alternative, backtracking to try the name, gives fewer errors
and worse ones.

### Fixed-width integers

`Integer` is arbitrary precision.  Fixed-width types (`Integer64`, `Natural8`)
would help performance and interoperation.  They can be added as library types
over new kernel primitives without changing `Integer`.

### Recursive group boundaries

A run of definition, signature and data type lines forms one recursive group,
and any other binding line (`open`, fixity, `syntax`, `alias`, macros) ends the
run ([kernel](kernel.md#recursive-groups)).  The simpler-to-use alternative lets
fixity and `syntax` lines sit inside a group without ending it, since they bind
no values.  That would let a fixity declaration sit between two mutually
recursive functions.

## Types and modules

### First-class modules with type members

In version 1, modules with type members are second-class at the type level
([types](types.md#module-types)).  First-class modules, elaborated in the style
of 1ML into System F-omega, would make `m = if fast then FastMap else TreeMap`
possible.  That example also shows a gap: `if_then_else_` is an ordinary
polymorphic function, and 1ML's rules alone do not let it choose between modules
with different abstract types.  It would need either a module-level conditional
or special treatment of `if_then_else_`, and special treatment breaks goal 3.
Deferred until after M5.

### Totality

Meta Lisp has no totality checking, and none is planned: aborts and
non-termination are allowed ([goals](goals.md#1-purity)).  A future question is
whether an optional checker for some functions is worth having.

## Effects

### Effect system design

Effects will be values of type `Effect a`, interpreted by the runtime, probably
as a monad, with a `do` rule in the library that desugars to `_>>=_`
([macros](macros.md#do-notation)).  Still to decide: monads or algebraic
effects, how `main` changes type, and how effects interact with `Lazy`.  Macros
stay pure whatever the answer is.

## Implementation

### Native code details

Native code goes through LLVM, emitted as textual IR
([implementation](implementation.md#code-generation)).  Still open: whether to
move to `inkwell` and an in-process LLVM, whether floats stay boxed or move to
NaN boxing, whether macros should run natively through ORC, and when Windows
becomes a supported target.

### Self-hosting

A compiler written in Meta Lisp would need effects, and probably overloading,
before it could be written comfortably.  The Rust interpreter could run it to
compile itself, so building from source would never need a downloaded binary.
Whether and when to do this is open, and it is not part of milestones M0 to M6.

### Language server

`mlisp language-server` exists.  After each change it checks every open
document again, and it reuses the modules that the module cache says are still
valid, which it keeps in memory beside the cache under `build/`
([implementation](implementation.md#incrementality-and-caching)).  Parsing
depends on scope, so the edited module itself goes through the reader, notation
parser, expander and type checker again from its first line, even for a change
of one character.  The open question is how much of that can be made incremental
for interactive use: whether reading can resume at the first changed line from
the notation scope recorded before it, whether checking can be limited to the
definitions an edit reaches, and whether a query-based design (for example
salsa) is needed for that, beyond the per-module cache.

## Provisional decisions to confirm

The documents settle these details, but each was chosen while writing them and
deserves a second look:

| Decision | Where |
|---|---|
| `Syntax.render` always prints the standard surface, so macro output never depends on the surface a call was written in | [Macros](macros.md#the-syntax-type) |
| The kernel owns `%list` and `%tree`, and the prelude names them `List` and `Syntax` | [Kernel](kernel.md) |
| Guards are pattern guards, `(%when expression pattern)`; `when condition` expands to `(%when condition True)` | [Kernel](kernel.md#kernel-forms) |
| `%equal` and `%compare` return integers, because the kernel has no boolean type | [Kernel](kernel.md#primitives) |
| A delimiter between two `_` stays inside a name, so `_,_` is one name | [Kernel](kernel.md#lexical-grammar) |
| Lambda bodies after `⇒` are `block` holes, so they may span several lines | [Notation](notation.md), [prelude](prelude.md) |
| Rows use Leijen's scoped labels; version 1 has no record extension and no record patterns | [Types](types.md#records) |
| `Lazy` may appear only on function parameters and constructor fields | [Types](types.md#lazy) |
| Polymorphic recursion needs a signature, and redundant clauses are errors | [Types](types.md) |
| `import` takes a string literal and is not a first-class function | [Modules](modules.md#importing-a-file) |
| Selective open is `open Module only name...`; renaming uses `alias` | [Modules](modules.md#using-a-module) |
| `open` does not re-export the names it brings in | [Modules](modules.md) |
| Hygiene can be broken only through `Syntax.introduceAtUseSite`, which needs a `Context` | [Macros](macros.md#hygiene) |
| Expansion limits live in the manifest's `[expansion]` table and count work, never time | [Macros](macros.md#purity), [modules](modules.md#the-manifest) |
| Float `==` and `<` use the IEEE 754 total order, and float division by zero gives an infinity or NaN | [Prelude](prelude.md#numbers) |
| The Lisp surface has `annotate`, `type-alias` and variadic `+ * ⧺ and or`; `cond` must end with `otherwise` | [Surfaces](surfaces.md#the-lisp-surface) |
| The converter renames a clashing local by appending a number (`then1`) | [Surfaces](surfaces.md#renaming-clashing-locals) |
