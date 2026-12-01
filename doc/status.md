<!--
SPDX-FileCopyrightText: 2026 Yiyu Zhou <yiyu@yiyuzhou.io>

SPDX-License-Identifier: GPL-3.0-or-later
-->

# Implementation status

The compiler and interpreter in `crates/` implement milestones M0 to M3 of
[implementation](implementation.md#milestones), the Lisp surface and mixing from M4, and a
first form of the procedural macros of M5. This page lists what works and every place where
the code departs from the design documents. Where it departs, the documents describe the
target, and the entries below say what the code does today.

## What works

| Area | State |
|---|---|
| Reader | Scoped token rules that change mid-file, string and number literals, layout with lazily read indented blocks |
| Notation | `syntax` rules with every piece kind, mixfix operators with levels and associativity, the cover grammar for `=>` and definitions, scoped and exported fixity, token rules and aliases |
| Hygiene | Sets of scopes, for templates and for procedural macros |
| Standard prelude | `library/standard/prelude.mlisp`, built from raw kernel forms one rule at a time, with `if`, `&&` and `\|\|` as functions with `Lazy` parameters |
| Lisp surface | `library/lisp/notation.mlisp`, selected with `prelude = "lisp"` or by opening it in a standard-surface file |
| Types | Hindley-Milner with levels, rows for records, equality types, rigid signature variables and polymorphic recursion through a signature |
| Patterns | Exhaustiveness and redundancy checks, with a missing case named in the error and a hint for a misspelled constructor |
| Modules | `import`, `open`, notation export, cycle detection, and parallel compilation of independent files |
| Macros | `macro` definitions, `quote` and `unquote`, syntax trees as values that keep their scopes |
| Evaluation | A CEK-style machine with proper tail calls, arbitrary-precision integers through malachite, memoized thunks |
| Tooling | `mlisp run`, `check`, `expand` and `types` |

The test suite in `crates/driver/src/tests.rs` runs whole programs in every surface.
`nix flake check` builds the tool, runs the tests, and checks clippy, REUSE and formatting.

## Departures from the design

### Kernel

- **Templates produce kernel terms.** The shared form tree and the `Form` module from
  [surfaces](surfaces.md#the-shared-form-tree) do not exist yet. Templates build kernel forms
  directly, which is also why surface conversion and the formatter are missing.
- **`%list` is a form.** `(%list a b c)` builds a list in expressions and patterns. The design
  has `Form.list`.
- **`%define` has a function shape.** `(%define (name pattern ...) [guard] body)` defines a
  function by one clause, and the standard definition rule produces it. A head that is a
  constructor would be a destructuring binding, which is reported as not implemented.
- **`%data` takes a combined header.** `(%data (Name parameter ...) constructor ...)` is
  accepted next to the separate form, for the Lisp surface.
- **Hiding a whole layer.** `(%hide %syntax)` and `(%hide %token)` remove every syntax rule or
  every token rule. The Lisp layer starts with both, so opening it replaces the standard
  surface's notation.
- **Quote placeholders.** The expander replaces each `(%unquote e)` with `(%splice n)` and
  evaluates the splices when the quote is evaluated.

### Notation

- **Continuation lines at the same indentation.** A line continues the line above it when that
  line is not a complete binding and the new line starts with a literal that only something
  already read can expect, such as `else` or a repeated `|`. The design's layout rule treats
  such a line as a sibling; the docs' own examples need this rule.
- **Mixfix fallback in the resolver.** An unbound name resolves to the unique mixfix name whose
  first part it is in every scope, and the resolver does it, not the parser. The trees of
  `(- a b)` and `a - b` therefore differ until resolution.
- **Literal-led rules cannot be shadowed by values.** A value named `if` does not hide the
  `if_then_else_` operator.
- **Missing forms.** Local open, `Module.( ... )`, and destructuring bindings such as
  `(low, high) = bounds` are not implemented. There are no record patterns, which matches the
  kernel.

### Types and evaluation

- **Rows without duplicate labels.** Records use Rémy-style rows. [Types](types.md#records)
  chooses Leijen's scoped labels, which only matters once records can be extended.
- **Laziness comes from the resolver.** A call that names a function with `Lazy` parameters
  directly passes thunks, and the function's body forces them. The type checker sees the
  elaborated `Delay` and `Force` terms.
- **Recursive groups are split for typing.** The definitions of a group are typed one strongly
  connected component at a time, so that independent definitions generalize separately.
- **No decision trees.** Clauses are tried in order at run time; exhaustiveness and redundancy
  are still checked at compile time.
- **The heap can hold cycles.** A recursive group's functions find each other through the group,
  as designed, but a non-function value of a group that holds a closure of the group keeps the
  group alive. Such values are rare and are only leaked.
- **One error per compilation.** Compilation stops at the first error.
- **No interface cache.** Every run compiles every module again.

### Macros

- **A macro takes its arguments.** The function receives one tree per argument, not the whole
  call. `macro name p1 p2 : Syntax = body` defines a macro of two arguments.
- **Trees print as s-expressions.** `show` of a syntax tree prints its kernel form, for example
  `(_+_ x 1)`. `Syntax.render` in the standard surface is not implemented.
- **Names built from text.** A name that a macro builds with `Name "x"` gets the scopes of the
  macro module's top level, so it resolves where the macro is defined.
- **No compile-time `Context` and no expansion step limit.** Expansion depth is limited to a
  thousand nested expansions.

### Lisp surface

- **`cond` aborts when no clause applies.** `otherwise` is a value that is always `True`, and a
  `cond` without it aborts if every condition is false.
- **No variadic operators.** `(+ a b c)` is not supported; write `(+ (+ a b) c)`.
- **Spelling settlements.** `-` means `_-_`, `negate` means `-_`, and `pair` means `_,_`.

## Not started

The formatter and the surface converter (M4), a native backend through LLVM (M6), the Lean
kernel model, the language server, and effects.
