<!--
SPDX-FileCopyrightText: 2026 Yiyu Zhou <yiyu@yiyuzhou.io>

SPDX-License-Identifier: GPL-3.0-or-later
-->

# Goals and non-negotiables

Meta Lisp is a pure functional language with ML semantics and Lisp structure.
Its types, pattern matching and evaluation model come from the ML family.  Its
reader, its macros and the idea that code is a data structure come from Lisp.
Every keyword and operator lives in a library.

The goals below come in three strengths.  Non-negotiables define the language,
and a design that breaks one of them is rejected however useful it looks.  Firm
commitments are the current best way to meet the non-negotiables and can change
when a better design keeps every goal intact.  Non-goals are things Meta Lisp
will not try to be.

## Non-negotiables

The first four are the project's founding requirements.  The last two come from
the name: "ML" originally stood for "Meta Language", so "Meta Lisp" promises
both parents.

| | Goal | In one sentence |
|---|---|---|
| 1 | Purity | Evaluating an expression yields a value, aborts, or does not terminate, and nothing else can happen. |
| 2 | Expressions only | There are no statements; a file is an expression. |
| 3 | Nothing reserved | The compiler knows no keywords and no operators; libraries define all of them. |
| 4 | Spelled-out names | The language and its library never abbreviate. |
| 5 | ML semantics | Inferred static types, algebraic data types, pattern matching, strict evaluation. |
| 6 | Lisp structure | Code reads into one tree type, macros are hygienic, and every surface means the same thing. |

### 1. Purity

Evaluating an expression produces a value, aborts the program, or runs forever.
The program cannot observe mutation, catch an exception, perform input or
output, or depend on hidden state.

Compile time is held to the same rule.  Macros are pure functions from syntax
trees to syntax trees, and they cannot read files, the clock or environment
variables.  A program therefore means the same thing on every machine that
builds it.

Aborts (integer division by zero, an explicit `abort`) end the whole program and
cannot be caught.  They are partiality, in the same sense as non-termination,
and they do not let a program observe anything.

Effects will arrive later as ordinary values of a type named `Effect`, which the
runtime interprets.  Adding them must not change the meaning of any program
written before them.  There will be no escape hatch in the style of Haskell's
`unsafePerformIO`.

This goal rules out:

- mutable references, mutable arrays and assignment
- exceptions that can be caught
- macros with access to input, output or the environment
- any primitive whose result depends on something other than its arguments

Two checks enforce it.  No kernel primitive may have an effect, and the
evaluator's only internal mutation is thunk memoization, which programs cannot
observe.

### 2. Expressions only

Every construct is an expression, with one kind of exception: a binding, which
exists only as a line in a block.  A binding always has a body, which is the
rest of the block.  The block's last line is its value.

```haskell
greet person =
  title = if person.formal then "Dr. " else ""
  name = title ⧺ person.name
  "Hello, " ⧺ name ⧺ "!"
```

The three lines of `greet` are two nested lets and a result:
`%let title ... (%let name ... ("Hello, " ⧺ name ⧺ "!"))`.  Fixity
declarations, `syntax` rules, `open` and `type` are bindings in the same sense,
and each one scopes over the rest of its block.

A file is a block too.  When a file ends in bindings, its value is a record of
those bindings, and that record is the module.

This goal rules out sequencing operators like `;`, `return`, loops, top-level
declarations that are not bindings, and any separate "statement" grammar.

### 3. Nothing reserved

The compiler contains no keywords and no operators.  Every name a programmer
writes, including `if`, `=`, `→`, `|`, `type`, `match` and `syntax` itself,
comes from a library and can be shadowed, hidden or replaced in any scope.
Nothing is reserved.  Names are only pre-bound.

The kernel fixes this list and nothing else:

| Fixed by the kernel | Meaning |
|---|---|
| Whitespace, newlines, indentation | Separate tokens; layout groups lines |
| `(` and `)` | Grouping |
| `"..."` with backslash escapes | String literals |
| A token starting with a digit | Number literal |
| `_` inside a name, and a lone `_` | Marks a hole in a mixfix name such as `_+_`; alone, the wildcard pattern |
| The block rule | Every line but the last in a block is a binding |
| Kernel primitives (`%lambda`, `%define`, ...) | Bound only in the prelude's starting scope |
| The manifest's `prelude` setting | Chooses which library supplies the syntax |

The list is closed.  Growing it counts as changing these goals.

The rule also binds the compiler's internals.  The type checker may not treat
`if` specially, the parser may not know what `=` means, and no operator
precedence may be hard-coded.  The compiler learns all of that from the prelude,
the same way it learns it from user code.

This goal rules out reserved words, reserved symbols, pragmas, hard-coded
precedence, and compiler shortcuts keyed on library names.

Two checks enforce it.  A test rejects every literal in the compiler crates that
spells a name the library exports, unless an allow list gives the reason, and a
kernel-only test suite runs every core feature with `prelude = "none"`.

### 4. Spelled-out names

The kernel, the standard library, syntax categories and compiler messages use
whole words.

| Instead of | Write |
|---|---|
| `expr`, `pat`, `sep` | `expression`, `pattern`, `separated` |
| `%lam`, `%def`, `%sig` | `%lambda`, `%define`, `%signature` |
| `Int`, `Bool`, `Vec` | `Integer`, `Boolean`, `Vector` |
| `infixl`, `infixr` | `infix left`, `infix right` |
| `foldl`, `sqrt` | `foldLeft`, `squareRoot` |

The rule covers the language and its library.  Programmers can name their own
variables `x` and `f`.  The project's own short names, the `mlisp` tool, the
`.mlisp` extension and `mlisp.toml`, are names for the project, not for anything
in the language.  Acronyms count as abbreviations, so the effect type is
`Effect`, not `IO`.

### 5. ML semantics

Types are static and inferred with Hindley-Milner inference, and signatures are
optional.  The type system is sound: a program that type checks cannot fail with
a type error at run time.  Data is defined with algebraic data types and taken
apart with pattern matching, and the compiler rejects a match that does not
cover every case.  Evaluation is strict.

This goal rules out dynamic typing, runtime type errors, implicit conversions
between number types, and catch-all types that switch off checking.  A program
inspects syntax trees through the ordinary `Syntax` type.  Nothing in the
language is untyped.

### 6. Lisp structure

Every program, whatever its surface syntax, reads into one tree type, `Syntax`,
which programs can construct and inspect.  Macros are functions over that type,
and the kernel keeps them hygienic.

Surfaces are interchangeable.  The standard surface looks like ML, the Lisp
surface looks like Lisp, and both expand to the same kernel terms:

```haskell
type Tree a = | Leaf | Node (Tree a) a (Tree a)

size tree = match tree
  | Leaf ⇒ 0
  | Node left _ right ⇒ size left + 1 + size right
```

```scheme
(type (Tree a) Leaf (Node (Tree a) a (Tree a)))

(define (size tree)
  (match tree
    (Leaf 0)
    ((Node left _ right) (+ (size left) 1 (size right)))))
```

A program means the same thing in every surface.  Surfaces can be mixed in one
program, and a tool can convert a file from one surface to another without
changing its meaning.

This goal rules out features that only one surface can express, macros that are
unhygienic by default, and macros that see anything beyond their syntax
arguments and a read-only description of scope.

## Firm commitments

| Commitment | Reason |
|---|---|
| Strict evaluation, with `Lazy a` parameters | Costs are easy to predict, and `if`, `∧` and `∨` can still be library functions |
| Fixity is a scoped binding attached to the spelling | Operators can be redefined and re-ranked locally, and modules can export precedence |
| Notation scope is forward-only | The reader can process a file in one pass |
| Imports form an acyclic graph | A module's notations must be known before code that imports it is read |
| A macro is defined in an earlier phase than its uses | The compiler can type check and run the macro before reading the code that calls it |
| Hygiene is the kernel's job | Macros never need to generate names, which would require state |
| `Integer` is arbitrary precision | There is no overflow behavior to specify or get wrong |
| Proper tail calls | Recursion is the only way to loop |
| Lossless syntax trees | Formatting and surface conversion keep comments and layout |
| One value layer shared by every surface | Switching surface changes how code is read and never what a name means |

[Implementation](implementation.md) covers how these commitments shape the
compiler.

## Non-goals

- Source compatibility with Scheme (R7RS), Common Lisp, Standard ML, OCaml or
  Haskell.  Meta Lisp borrows ideas from all of them and runs none of their
  programs.
- First-class continuations (`call/cc`) and dynamic typing.
- Runtime `eval` and redefining code while it runs.
- Dependent types and totality checking.
- Performance comparable to mature optimizing compilers in early versions.
  `mlisp run` interprets a program, and the native code of `mlisp build` still
  calls its runtime library for most operations.

## Deferred

These are wanted, but not yet: effects and monads, overloading (type classes or
modular implicits), first-class modules with type members, and a language server
that reads and checks only what an edit changes.  Each one has an entry in
[open questions](open-questions.md).

Native code and a first language server exist.  `mlisp build` compiles a program
to a native executable through LLVM, and `mlisp language-server` serves an
editor by checking every open document again after each change
([implementation](implementation.md#driver-and-the-mlisp-tool)).

## Judging a proposal

Ask these questions in order:

1. Does it keep every non-negotiable?  If not, reject it.
2. Can it live in a library instead of the kernel?  If so, put it in the
   library.
3. Does it mean the same thing in every surface, and can the surface converter
   print it?
4. Can every name it adds be spelled out in full?
5. Does it contradict a firm commitment?  If so, write down why the commitment
   should change.
