<!--
SPDX-FileCopyrightText: 2026 Yiyu Zhou <yiyu@yiyuzhou.io>

SPDX-License-Identifier: GPL-3.0-or-later
-->

# Meta Lisp

Meta Lisp is a pure functional language with ML semantics and Lisp structure.
It has inferred static types, algebraic data types and pattern matching.  Code
is data, and macros are hygienic.  The compiler reserves no keywords or
operators: the standard library defines all of them, and any program can
redefine them.

```haskell
-- shapes.mlisp
type Shape =
  | Circle Integer
  | Rectangle Integer Integer

area : Shape → Integer
area (Circle radius) = 3 * radius * radius
area (Rectangle width height) = width * height

main = [Circle 2, Rectangle 3 4] ▷ map area ▷ foldLeft _+_ 0
```

The same program in the Lisp surface, which a project chooses with
`prelude = "lisp"` in its `mlisp.toml`:

```scheme
; shapes.mlisp
(type Shape (Circle Integer) (Rectangle Integer Integer))

(signature area (→ Shape Integer))
(define area
  ([(Circle radius)] (* 3 radius radius))
  ([(Rectangle width height)] (* width height)))

(define main (foldLeft _+_ 0 (map area (list (Circle 2) (Rectangle 3 4)))))
```

```text
$ mlisp run shapes.mlisp
24
```

## Features

- **Two surfaces, one language.**  The standard surface reads like ML and
  Haskell, and the Lisp surface is made of s-expressions.  Both expand to the
  same kernel, a program may mix them, and `mlisp convert` turns a file from
  one into the other.
- **Notation is a library.**  Operators, their fixities, `if`, `match` and the
  block syntax are defined in the prelude by syntax rules, which a program can
  extend, hide or replace for its own modules.
- **Unicode with ASCII shorthands.**  Symbols are spelled in Unicode, such as
  `→`, `⇒`, `≤` and `▷`.  ASCII shorthands such as `->` read the same, and the
  formatter writes the Unicode spellings unless a project turns that off.
- **Hygienic macros.**  Templates and procedural macros work on syntax trees,
  with scope sets keeping the names a macro introduces apart from the names of
  the program.
- **Static types.**  Hindley-Milner inference with records typed by rows, data
  types, equality types in the manner of Standard ML, explicit laziness, and
  exhaustiveness checking of pattern matches.
- **Native code.**  `mlisp build` compiles a program through LLVM, with proper
  tail calls, reference counting and arbitrary-precision integers, and keeps
  each module's object file for the next build.
- **A model in Lean.**  `model/` holds an executable model of the kernel with a
  proof of type safety.  Its checker independently type checks the typed terms
  that the compiler infers, and its evaluator must agree with the interpreter
  and native code on every kernel test program and on generated ones.

## Getting started

The flake provides the tool and a development shell with everything the tests
need:

```sh
nix build                      # mlisp in result/bin
nix develop                    # Rust, clang, Lean and the test tools
cargo run --bin mlisp -- run program.mlisp
```

| Command | What it does |
|---|---|
| `mlisp run` | Compiles a program and prints the value of its `main` |
| `mlisp check` | Compiles files and reports their errors |
| `mlisp types` | Prints the inferred type of everything a file exports |
| `mlisp expand` | Prints a file's kernel terms, or with `--typed` its explicitly typed terms |
| `mlisp convert --to lisp` | Prints a file in the other surface |
| `mlisp format` | Prints files formatted, rewrites them with `--write`, or with `--check` reports the files that are not formatted |
| `mlisp build` | Compiles a program to a native executable |
| `mlisp language-server` | Serves an editor through the Language Server Protocol |

[mlisp(1)](crates/command-line/src/share/manual.rs) describes every command, its
options, the environment variables and the exit statuses, and
[mlisp.toml(5)](crates/command-line/man/mlisp.toml.5.scd) describes the
manifest.  A build lays out what mlisp installs besides its program in the
directory that `MLISP_SHARE_DIR` names, which is `target/share` in the
repository, as the share directory of a prefix holds it: the two manual pages,
and completions for bash, zsh, fish, Elvish, PowerShell and Nushell.  The Nix
package installs it all, so `man mlisp` and the completions work wherever its
`share` directory is on the search paths.  Elvish loads the completions with
`use mlisp`, and PowerShell with `Import-Module mlisp`.  scdoc renders
mlisp.toml(5), and a build without scdoc leaves that page out with a warning.

## Editors

`mlisp language-server` speaks the Language Server Protocol on standard input
and output.  It publishes the errors and warnings of each open document as you
type, formats a document as `mlisp format` does, shows the type of a name and
the expansion of a macro call on hover, and goes to where a name was bound.  It
lists a document's top-level declarations for an outline, and completes the
names in scope, and the fields of a module or record after a `.`.  Each
document's package is found from its `mlisp.toml`, as for any other command.

A program can change its notation from one line to the next, so a grammar in
the editor cannot highlight Meta Lisp correctly.  The server classifies every
token as semantic tokens instead: comments, strings and numbers as the notation
in scope reads them, names by what they refer to, and the literals of syntax
rules and the words of mixfix operators, such as `=`, `⇒` and `then`, as
keywords.  An editor highlights with them when its client supports semantic
tokens.

Emacs has no mode for Meta Lisp yet, so eglot needs one to attach the server to.
The repository's `.dir-locals.el` configures eglot only for rust-analyzer, for
the Rust sources, and the server takes no settings of its own, so these lines in
your init file are all it needs:

```elisp
(define-derived-mode meta-lisp-mode prog-mode "Meta Lisp"
  "Major mode for Meta Lisp source files.")
(add-to-list 'auto-mode-alist '("\\.mlisp\\'" . meta-lisp-mode))
(with-eval-after-load 'eglot
  (add-to-list 'eglot-server-programs '(meta-lisp-mode "mlisp" "language-server")))
```

Then `M-x eglot` in a `.mlisp` buffer starts the server, or
`(add-hook 'meta-lisp-mode-hook #'eglot-ensure)` starts it for every buffer.

Other editors need the same few settings: run the command
`mlisp language-server` with no arguments for files that end in `.mlisp`, over
standard input and output.  The server needs no initialization options or
workspace configuration, takes the whole document on each change, and counts
positions in UTF-16 code units, the protocol's default.

## Documentation

The design documentation is in [doc](doc/README.md), starting with the
[goals](doc/goals.md) and the [tour](doc/tour.md).  The compiler in `crates/`
implements most of it, and [status](doc/status.md) lists what works and where
the code departs from the design.

## License

The compiler and the Lean model are licensed under the GNU General Public
License, version 3 or later.  The library in `library/`, the preludes included,
and the runtime library in `crates/runtime/`, which native programs link
against, are licensed under the GNU Lesser General Public License, version 3 or
later.  Every file names its license in an SPDX header, and the license texts
are in `LICENSES/`.
