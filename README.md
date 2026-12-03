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

The design documentation is in [doc](doc/README.md), starting with the
[goals](doc/goals.md).  The compiler and interpreter in `crates/` implement most
of it; [status](doc/status.md) lists what works.

```sh
nix develop
cargo run --bin mlisp -- run program.mlisp
cargo run --bin mlisp -- convert --to lisp program.mlisp
cargo run --bin mlisp -- format --check program.mlisp
cargo run --bin mlisp -- build program.mlisp && ./program
```

## License

The compiler and the Lean model are licensed under the GNU General Public
License, version 3 or later.  The library in `library/`, the preludes included,
and the runtime library in `crates/runtime/`, which native programs link
against, are licensed under the GNU Lesser General Public License, version 3 or
later.  Every file names its license in an SPDX header, and the license texts
are in `LICENSES/`.
