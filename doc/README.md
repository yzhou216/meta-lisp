<!--
SPDX-FileCopyrightText: 2026 Yiyu Zhou <yiyu@yiyuzhou.io>

SPDX-License-Identifier: GPL-3.0-or-later
-->

# Meta Lisp design documentation

Meta Lisp is a pure functional language with ML semantics and Lisp structure.
Programs are statically typed with inferred types, built from algebraic data
types and pattern matching, and evaluated strictly.  Every program reads into
one syntax tree that macros can inspect and build.  The compiler reserves no
keywords and no operators: `if`, `=`, `->`, `match`, `type` and even `syntax`
are defined by an ordinary library, and any scope can shadow or replace them.

The same function in the two surfaces the standard library provides:

```haskell
type Tree a = | Leaf | Node (Tree a) a (Tree a)

insert x Leaf = Node Leaf x Leaf
insert x (Node left value right) =
  if x < value then Node (insert x left) value right
  else if x > value then Node left value (insert x right)
  else Node left value right
```

```scheme
(type (Tree a) Leaf (Node (Tree a) a (Tree a)))

(define insert
  ([x Leaf] (Node Leaf x Leaf))
  ([x (Node left value right)]
     (cond
       ((< x value) (Node (insert x left) value right))
       ((> x value) (Node left value (insert x right)))
       (otherwise   (Node left value right)))))
```

Both expand to the same kernel terms, and one program can mix them.

The compiler and interpreter implement most of the design; [status](status.md)
says what works.  Source files use the extension `.mlisp`, packages are
described by `mlisp.toml`, and the command-line tool is `mlisp`.

## Reading order

| Document | Contents |
|---|---|
| [Goals](goals.md) | The non-negotiables, firm commitments and non-goals. Read this first. |
| [Tour](tour.md) | The language by example, for a programmer seeing it for the first time |
| [Kernel](kernel.md) | The reader, layout, the block rule, every kernel form and primitive |
| [Notation](notation.md) | `syntax` rules, mixfix names, fixity, aliases and token rules |
| [Standard prelude](prelude.md) | The library that defines the standard surface and the shared values |
| [Surfaces](surfaces.md) | The Lisp surface, mixing surfaces, and converting between them |
| [Types](types.md) | Inference, data types, records, `Lazy`, pattern matching, module types |
| [Modules](modules.md) | Files as records, `import`, `open`, the manifest, separate compilation |
| [Macros](macros.md) | The `Syntax` type, `quote`, procedural macros, hygiene, purity |
| [Implementation](implementation.md) | The Rust compiler, interpreter and LLVM backend, and the Lean kernel model: pipeline, crates, milestones |
| [Open questions](open-questions.md) | Decisions not yet made, and provisional ones to confirm |
| [Status](status.md) | What the implementation does today, and where it departs from these documents |

The reference documents (kernel through macros) are the specification.  Where
the tour and a reference document disagree, the reference document is right and
the tour has a bug.

Standard-surface examples use Haskell highlighting and Lisp-surface examples use
Scheme highlighting, since neither highlighter knows Meta Lisp.

## The name

"ML" originally stood for "Meta Language", the language Robin Milner's group
built for the LCF theorem prover.  "Meta Lisp" names both parents: ML semantics
and Lisp structure.

Earlier projects have used similar names, and Meta Lisp continues some of their
ideas:

- MLISP, written at Stanford by Horace Enea and reimplemented by David Canfield
  Smith in the late 1960s and early 1970s, put an Algol-like syntax over Lisp.
  Its successor MLISP 2 added an extensible syntax description language and
  pattern matching, and LISP70 later offered two notations for the same
  programs, one Algol-like and one fully parenthesized.  Meta Lisp's standard
  and Lisp surfaces are the same idea, with a static type system underneath.
- M-LISP (also called MetaLISP), Robert Muller's 1989 to 1992 research dialect,
  combined M-expression Lisp with Scheme.
- META Lisp is a small, statically typed, Lisp-like hobby language on GitHub,
  unrelated to this project.
