<!--
SPDX-FileCopyrightText: 2026 Yiyu Zhou <yiyu@yiyuzhou.io>

SPDX-License-Identifier: GPL-3.0-or-later
-->

# Implementation status

The compiler and interpreter in `crates/` and the Lean model in `model/` meet
every criterion of milestones M1, M3, M6, L1, L2 and L3 of
[implementation](implementation.md#milestones), and every criterion of M0, M2,
M4 and M5 but those that the table below names.  Every milestone also asks that
its tests pass in continuous integration, which the repository does not have,
though `nix flake check` runs on x86-64 and AArch64 runners outside it (see
[testing](#testing)).  This page lists what works and every place where the code
departs from the design documents.  Where it departs, the documents describe the
target, and the entries below say what the code does today.

| Milestone | Criteria that are not met |
|---|---|
| M0 | What `mlisp expand` prints for 2 of the 55 files under `tests/` that expand does not read back to the same kernel terms in the kernel's starting scope: `macros/features/forms.mlisp` and `macros/hygiene/logic.mlisp`, which quote a block of two lines, whose tree holds a group of one item that is itself a group, which no kernel text gives back (see [tests](#tests)) |
| M1 | None |
| M2 | Two examples of [types](types.md#version-1) do not type check, since type members are [not started](#not-started), and one of [types](types.md#functions-with-lazy-parameters-as-values) fails with another error than the one it shows (see [types and evaluation](#types-and-evaluation)) |
| M3 | None |
| M4 | `mlisp convert` refuses 3 of the 55 files under `tests/` that expand, which `crates/driver/tests/conversion/refusals.txt` lists: the 2 that define macros which quote a block, which the Lisp surface cannot write as the same tree and the fallback cannot hold, and `macros/lisp-quotes/quoting.mlisp`, whose quotation names the Lisp layer's variadic `⧺`, which the standard surface can neither write nor bind.  It converts the 3 files that call those macros, but their programs cannot be checked without the refused files (see [surface conversion](#surface-conversion-and-formatting)).  The property tests convert programs of every rule of both layers but the 8 whose forms the other surface cannot write, which they check are refused instead (see [testing](#testing)) |
| M5 | `crates/driver/tests/documentation/known-failures.txt` lists 6 examples, which [tests](#tests) accounts for |
| M6 | None |
| L1, L2, L3 | None |

## What works

| Area | State |
|---|---|
| Reader | Scoped token rules that change mid-file, string and number literals, layout with lazily read indented blocks |
| Notation | `syntax` rules with every piece kind, mixfix operators with levels and associativity, the cover grammar for `=>` and definitions, scoped and exported fixity, token rules and aliases |
| Hygiene | Sets of scopes, for templates and for procedural macros |
| Standard prelude | `library/standard/notation.mlisp`, the standard surface's notation, built from raw kernel forms one rule at a time, and `library/standard/prelude.mlisp`, the values every surface shares, written in it, with `if`, `∧` and `∨` as functions with `Lazy` parameters, and Unicode main spellings for its symbols with ASCII shorthands from `library/standard/symbols.mlisp` |
| Lisp surface | `library/lisp/notation.mlisp`, selected with `prelude = "lisp"`, or with `open Lisp.Notation` or `Lisp.Notation.( ... )` in a standard-surface file, which `Standard.Notation` undoes |
| Types | Hindley-Milner with levels, rows for records, equality types, rigid signature variables and polymorphic recursion through a signature, the definitions of a recursive group typed one strongly connected component at a time, so that independent definitions generalize separately, and `Lazy` elaborated during checking as [types](types.md#elaboration) describes: lazy parameters, which nested lambdas may take, lazy constructor fields, and partial applications that keep the lazy parameters they leave, so a call of one delays those arguments |
| Patterns | Exhaustiveness and redundancy checks, with a missing case named in the error and a hint for a misspelled constructor; there are no record patterns, as the kernel has none |
| Modules | `import`, `open`, notation export, cycle detection, compilation in parallel of the files that `mlisp check` is given, and a cache of interfaces and code under `build/` that later commands load imported modules from |
| Macros | `macro` definitions with `Context`, `Syntax` and `List Syntax` parameters, qualified calls such as `Debugging.debug`, an indented block as an argument and an expansion of several lines, `quote`, `unquote` and `unquoteSplice`, syntax trees as values that keep their scopes, `Syntax.location`, `Syntax.introduceAtUseSite`, `Context.isBound`, `isConstructor` and `sameBinding`, `...` in templates and the `Form` module for programs' rules |
| Evaluation | A CEK-style machine with proper tail calls, arbitrary-precision integers through malachite, memoized thunks |
| Conversion | `mlisp convert --to standard` and `--to lisp`, with comments, and with parentheses only where the fixities in scope need them, of every file under `tests/` that expands, programs in raw kernel forms, macro definitions, calls of a program's macros, printed unexpanded, and a program's syntax rules and their uses among them, but the 3 that `crates/driver/tests/conversion/refusals.txt` lists as refused |
| Formatting | `mlisp format`, which prints, rewrites with `--write` or checks with `--check`, and refuses any result that expands to different kernel terms; the files in `library/` are formatted |
| Native code | `mlisp build`, which lowers a program to LLVM IR and compiles it with `clang` and the runtime library; native programs print the same output and exit with the same status as `mlisp run` |
| Tooling | `mlisp run`, `check`, `expand`, `types`, `convert`, `format`, `build` and `language-server`, with the manual pages mlisp(1) and mlisp.toml(5), and completions for bash, zsh, fish, Elvish, PowerShell and Nushell, which the build renders from the definition of the command line |
| Language server | `mlisp language-server`, which speaks the Language Server Protocol on standard input and output: after each change it checks every open document and publishes its errors and warnings, with columns in UTF-16 code units, the notes as related information and the hint in the message; it formats a document as `mlisp format` does, shows on hover the type scheme of a top-level, imported or local name and the expansion of a macro call, finds where a name was bound, classifies every token as a semantic token, by the notation each stretch of text was read with and by what each name refers to, lists a document's top-level declarations, and completes the names in scope and the fields of a module or record |
| Diagnostics | Every error and warning, the tool's own failures included, drawn through `miette`: graphically with the source around the span, colored on a terminal, or narrated in plain sentences, as `--diagnostics` or `MLISP_DIAGNOSTICS` chooses |
| Kernel model | `model/`, a Lean 4 project with the untyped kernel's syntax and a big-step evaluator with fuel, which agrees with the interpreter on every program under `tests/kernel/` but `even-odd.mlisp`, whose ten million calls it does not run (milestone L1), and with the interpreter and native code on those programs and on generated ones (milestone L3), and an explicitly typed core with floats, a checker proved to agree with its typing relation and a proof of type safety, which type checks what `mlisp expand --typed` prints for every module that `mlisp` accepts (milestone L2) |

### Tests

The test suite in `crates/driver/src/tests.rs` runs whole programs in every
surface.  The programs that the milestones name are files under `tests/`, in the
suites `kernel`, `standard`, `types`, `patterns`, `modules`, `surfaces` and
`macros`.  `crates/command-line/tests/corpus.rs` runs each against golden
output, which holds diagnostics and warnings and, for `types`, the schemes
`mlisp types` prints.  It checks that every program that reads is formatted,
that the standard and Lisp versions under `tests/surfaces/` expand to the same
kernel terms, and, on Unix, that the programs of `kernel`, `standard` and
`types` behave the same natively.  These runs keep the cache under each suite's
`build/`, so a second run of the tests loads the imported modules from it.
`crates/driver/src/tests/cache.rs` runs every program outside `kernel` twice
against an empty cache and checks that what each command prints, and the files
it writes, are the same both times.  It checks that a comment, a new function
body or a removed signature that keeps every scheme recompiles only the edited
module, that a changed scheme, rule or macro, a change to code a macro runs, an
import path that finds another file and damaged files recompile what depends on
them, and that an importer loaded from the cache reports an abort where the
edited module's new text has it.  `crates/driver/tests/conversion.rs` converts
every file under `tests/` to the other surface and back, and formats it, as
[surface conversion](#surface-conversion-and-formatting) describes.
`crates/language-server/tests/protocol.rs` starts the language server on a pair
of pipes and exchanges JSON-RPC messages with it as an editor does: it opens
documents, edits them, and asks for formatting, hover, definitions, semantic
tokens, document symbols and completion, in both surfaces, on lines with
characters that take two UTF-16 code units, and for documents that do not
check, with a document of 10,000 nested parentheses among them, and
`crates/command-line/tests/language_server.rs` starts `mlisp language-server` as
a child process.
`nix flake check` builds the tool, runs the tests, the model's checks and each
fuzz target over its seed corpus, and checks clippy, REUSE, formatting, and that
groff and mandoc read the manual pages without a warning.

`tests/kernel/even-odd.mlisp` makes a chain of ten million mutually recursive
tail calls.  The interpreter's continuation is a list of frames on the heap that
knows its length, and a test in `crates/driver/src/tests.rs` checks that the
chain's continuation never holds more frames than that of a chain of ten, which
is 5, while that of a recursion that is not a tail call holds a frame for each
call.  An optimized build, as `nix flake check` makes, runs the ten million
calls in the corpus and in that test, in about 16 seconds each on the
development machine.  A debug build, whose interpreter is several times slower,
leaves the file out of the corpus and runs the test with a chain of 100,000.
`crates/driver/src/tests/expansions.rs` reads every file under `tests/` that
expands, 55 of the 64, as milestone M0 asks.  The tokens and comments that the
lexer finds in each stretch of a file that the reader read, with the token rules
of that stretch, give the stretch back, and so do those of the text between
stretches, read with the rules of the stretch after it, as the language server
reads it; this is the check of the reader fuzz targets, made with the token
rules that each part of a file is read with.  What `mlisp expand` prints for a
file then reads back, as a module that starts in the kernel's scope at the
file's place, to the same kernel terms for 53 of the 55 files.  `mlisp expand`
prints a macro definition as `(%macro name function)`, with the function in
kernel terms, which is the hidden function that the expander binds after the
step, and an `%open` with its module in kernel terms: `%import` and `%field` by
their kernel names, and a module that the module's starting scope binds, such as
the prelude's `Float`, as an import of its library path or of a path relative to
the file.  The test lists the other 2, `macros/features/forms.mlisp` and
`macros/hygiene/logic.mlisp`, and fails when one of them reads back.  Each
quotes a block of two lines, whose tree `(%let ((line)) last)` holds a group of
one item that is itself a group.  The kernel's reader reads parentheses around
one group as that group, so the quotation reads back as `(%let (line) last)`,
which expands to the same terms but is another tree.  `mlisp expand` prints a
quote with each unquote where it was, and a clause whose one pattern is a group
without the parentheses around it that the reader drops, so that both read back
as printed.

The checks of the documentation and of the nothing-reserved rule in
[implementation](implementation.md#testing) are tests of the driver crate.
`crates/driver/tests/documentation.rs` compiles the examples of the documents:
of 219 blocks, 179 run and 40 are fragments, and 6 of those that run are listed
in `crates/driver/tests/documentation/known-failures.txt`.
`crates/driver/tests/prelude_names.rs` checks that no literal of the compiler
crates spells a name that the library exports, except those its allow list
names with a reason.

The six known failures are departures that this page lists.  Four examples of
[types](types.md#version-1) and [modules](modules.md#a-complete-example) need
type members, which are [not started](#not-started), and one example of
[types](types.md#functions-with-lazy-parameters-as-values) fails with the
shorter error that [types and evaluation](#types-and-evaluation) describes.  The
sixth, the `where` example of [notation](notation.md#examples), uses the
kernel's `%let` in a program's own template, where
[kernel](kernel.md#the-preludes-starting-scope) binds kernel forms only in the
prelude's starting scope and through `import "kernel"`, as the code does.  The
examples of `open M only name ...` are fragments, since they open a module that
the documents do not show, and the form is not implemented (see
[modules](#modules)).

The four fuzz targets of [implementation](implementation.md#testing) are under
`fuzz/`, and `nix flake check` runs each over its seed corpus.  Nothing fuzzes
them on a schedule, since the repository has no continuous integration.  On
2026-12-03 each target ran for 20 minutes on the development machine, and on
2026-12-04 for an hour on a GitHub-hosted `ubuntu-latest` runner, which meets
the milestone's hour per reader target: 7.59 million inputs for `read-kernel`,
5.83 million for `read-standard`, 284,000 for `parse-standard` and 616,000 for
`format-idempotent`, without a failure.  The first hour of `parse-standard`
ended in a segmentation fault without a saved input, most likely a stack
overflow, since the target expanded its input on libFuzzer's thread; every check
now runs on a thread with the stack that `mlisp` gives the compiler, and the
hour after that change passed.  Fuzzing found a lexer panic on a fraction
followed by a character of several bytes, and probing nested input found that
each level of parentheses or brackets doubled the parser's time; both are fixed
and tested.  About 2,000 levels of nested parentheses, a sum or a `∷` chain of
2,000 terms, or 2,000 nested kernel forms overflowed the stack of the main
thread, so the tool now runs its command on a thread with a 1 GiB stack, which
has held 50,000 levels; `crates/command-line/tests/nesting.rs` runs 10,000, in
both surfaces.

### Performance

Some long or deeply nested programs, such as those of `nesting.rs`, took time or
memory that grew faster than their length.
Each macro call changed the scopes of its arguments and of its result by copying
them, so a call nested in another call's argument was copied once for each call
around it.  The resolver and the type checker built the list of variables a term
uses anew at each level of the term.  For each token the parser went through
every rule and operator in scope; it made every alternative of a choice even
after one had succeeded, read nested parentheses through a dozen stack frames
per level, and kept every reading of a line that later lines joined.  A change
to the scopes of a tree is now recorded on its groups and made on their items
when they are read, the lists are built once, and the parser looks rules and
operators up by spelling.  On 2026-12-04, with a release build and an empty
cache, `mlisp run` took this user time and peak memory before and after these
changes:

| Program | Before | After |
|---|---|---|
| `else if` chain of 250 branches | 0.46 s, 68 MB | 0.20 s, 34 MB |
| `else if` chain of 1,000 branches | 8.4 s, 616 MB | 2.0 s, 46 MB |
| Sum of 50,000 terms | 8.5 s, 513 MB | 0.32 s, 511 MB |
| `∷` list of 50,000 terms | 1.33 s, 555 MB | 0.60 s, 556 MB |
| 50,000 nested parentheses | 0.20 s, 416 MB | 0.14 s, 58 MB |
| 5,000 nested Lisp `(+ 1 ...)` forms | 11.8 s, 3.4 GB | 0.46 s, 93 MB |

The `else if` chain is still read once for each of its lines, so its time still
grows with the square of its length, as the entry on continuation lines under
[notation](#notation) explains.  The other programs take time and memory in
proportion to their length.  A deeply nested tree takes about 10 KB of stack for
each level in a release build, most of it in the expander and the type checker,
so the sum and the list of 50,000 terms peak above 500 MB, and a sum of 100,000
terms at 980 MB, close to the 1 GiB of the tool's thread.  `nesting.rs` checks
that 5,000 nested Lisp macro calls and a sum of 60,000 terms each run within 8
seconds, where the code before took about 12 seconds for each, and that an
`else if` chain of 1,200 branches runs within 40, since the change that made it
quick only divided its time by four; debug builds, which run ten times slower,
leave these timed tests out.

The benchmarks in `crates/driver/benches/front-end.rs` ran with
`cargo bench --package meta-lisp-driver` on 2026-12-04, on a laptop with an
Intel Core i7-13700H of 20 threads shared with other work, at a load average of
about 2, so their numbers vary by about a tenth between runs.  Their medians
before and after the changes above:

| Benchmark | Before | After |
|---|---|---|
| Read and expand 10,000 lines of the standard surface | 0.88 s | 0.77 s |
| Read and expand 10,000 lines of the Lisp surface | 1.35 s | 1.29 s |
| Check 100 modules with an empty cache | 2.80 s | 2.79 s |
| Check 100 modules with a warm interface cache | 2.56 s | 3.03 s |
| Compile a sum of 10,000 terms | 494 ms | 95 ms |
| Compile a `∷` list of 10,000 elements | 238 ms | 161 ms |
| Compile 10,000 nested parentheses | 38 ms | 19 ms |
| Compile an `else if` chain of 250 branches | 622 ms | 193 ms |
| Compile 1,000 nested Lisp macro calls | 528 ms | 139 ms |

The check with a warm cache varied most: eight runs of `mlisp check` on the same
project, alternating the two builds, took at best 2.43 seconds before and 2.42
after.

A check against a warm cache then took nearly as long as one against an empty
cache, and checking one large module took time that grew with the square of its
size.  A profile of the warm check put 86 percent of its time in joining binding
tables.  The table that a module's importers resolve against joins the own
tables of every module it includes, and each module joined them all again, so a
project of n modules joined about n² tables, and every module that started in
the standard prelude made that starting scope again.  A module now starts from
the table of the module whose included modules begin its own list, a session
makes each starting scope of several modules once, and joining two tables adds
the names of the smaller to the larger.  A module's top level is one recursive
group, and each call of one of its functions made the group's whole environment
again.  An instance of a group now binds each of its definitions to its place in
the group once, and the environment of a call adds only the instance, through
which a variable bound to a place is looked up when it is used; a function still
sees only the values of its group computed before the call.  With that quick,
smaller costs that grew with the square of a module's size or faster came to the
front.  The resolver looked through every name in scope for the mixfix name that
a pattern name begins, and binding tables now index those names by their first
part.  The resolver and the type checker ordered a group's definitions by
scanning all of them in each round, and now count what each definition still
needs, with Tarjan's algorithm for the type checker's components, which gives
the order they had before.  The expander copied the list of a module's bindings
at each binding and compared each definition with every later one to find the
names a module exports, and the type checker copied the fields of a module's
record at each field; each is linear now.  On 2026-12-04, with release builds,
`mlisp` took this user time and peak memory before and after these changes, the
best of three runs, at a load average between 1 and 6:

| Command | Before | After |
|---|---|---|
| `check` of the benchmarks' generated file of 2,500 lines | 0.71 s, 52 MB | 0.12 s, 50 MB |
| `check` of the same file of 5,000 lines | 2.74 s, 74 MB | 0.19 s, 72 MB |
| `check` of the same file of 10,000 lines | 17.2 s, 112 MB | 0.63 s, 111 MB |
| `check` of the same file of 20,000 lines | not run | 1.23 s, 182 MB |
| `check` of the benchmarks' project of 100 modules, empty cache | 2.07 s, 614 MB | 0.43 s, 526 MB |
| `check` of the same project, warm cache | 2.41 s, 228 MB | 0.13 s, 140 MB |
| `check` of a project of 200 such modules, empty cache | 11.9 s, 1.88 GB | 1.32 s, 1.59 GB |
| `check` of the same project, warm cache | 11.2 s, 637 MB | 0.33 s, 350 MB |
| `run` of `main = 1 + 2`, empty cache | 103 ms | 70 ms |
| `run` of `main = 1 + 2`, warm cache | 48 ms | 30 ms |

The two `run` lines are the mean processor time of 10 and 30 runs.  The checks
with an empty cache vary most, since they compile modules in parallel: earlier
runs of the old build took 2.9 and 3.6 seconds for the 100 modules.  Checking
a large module still takes a little more than twice as long for twice as many
lines, a growth spread over every stage, and type checking grows a little faster
than the rest.  With a warm cache, a small program still loads the bundled
library from the cache, decoding its files, running its code and making its
tables.  The Lisp layer, which `standard/packages` imports, takes about 7.5 ms
of the 30, measured by leaving that import out, and a program with
`prelude = "none"` takes 9 ms.  A warm cache cannot leave the Lisp layer out
while the packages' code needs its value and a cached module's key names every
module that its expansion imported; that would need modules that load only when
something uses them.

The benchmarks ran again on 2026-12-04, at a load average of about 2, with one
more that checks the generated file of 10,000 lines.  Their medians before and
after these changes:

| Benchmark | Before | After |
|---|---|---|
| Read and expand 10,000 lines of the standard surface | 0.77 s | 0.29 s |
| Read and expand 10,000 lines of the Lisp surface | 1.44 s | 0.57 s |
| Check 10,000 lines of the standard surface | 19.7 s | 0.60 s |
| Check 100 modules with an empty cache | 3.14 s | 0.56 s |
| Check 100 modules with a warm interface cache | 3.06 s | 0.13 s |
| Compile a sum of 10,000 terms | 84 ms | 86 ms |
| Compile a `∷` list of 10,000 elements | 156 ms | 165 ms |
| Compile 10,000 nested parentheses | 19 ms | 17 ms |
| Compile an `else if` chain of 250 branches | 194 ms | 144 ms |
| Compile 1,000 nested Lisp macro calls | 176 ms | 94 ms |

The medians before these changes differ from those after the changes of the
first run by up to a quarter, more than the tenth that runs vary by: the Lisp
surface read in 1.29 and then 1.44 seconds, and the nested macro calls compiled
in 139 and then 176 ms.  So each table compares only its own two columns.

Two more runs of the list benchmark, alternating the builds at a load average
under 2, gave 155 and 153 ms before and 163 and 156 ms after, so the list is 3
to 6 percent slower, most likely because an environment of the evaluator now
holds two maps, which each step of the machine copies.  Tests that do not depend
on time keep these changes: the evaluator's check that every call of a group of
10,000 functions shares one set of bindings, and the driver's that a warm check
of a chain of 30 modules compiles only the file it names and starts each module
from the table of the one before.  `nesting.rs` also runs a generated module of
10,000 lines within 8 seconds, which took 14 before and takes half a second.

### How native code is built

`crates/lowering` turns each resolved module into first-order functions with
flat closures, `crates/code-generation` prints each module as an LLVM IR module
of its own, which `mlisp build` compiles to an object file cached under
`build/`, and `crates/runtime` is the static library the objects link against,
the one crate that uses `unsafe`.  Every function uses the calling convention
`tailcc i64 (i64 self, i64 x0, ..., i64 x5)`.  The tests in
`crates/command-line/tests/native.rs` build programs and compare them with the
interpreter, check that no object is alive at exit, run
`tests/kernel/even-odd.mlisp` with a chain of a hundred million mutually
recursive tail calls, more than the runtime's stack of 1 GiB could hold if each
call kept the 16 bytes that a call keeps at the least on x86-64 and AArch64, ten
million such calls in the standard surface and a million-element list natively,
and check that a second build compiles no module whose code did not change.  In
an optimized build the corpus also runs `even-odd.mlisp` natively with its ten
million calls.
`crates/driver/src/tests/intermediate.rs` compares with golden files the IR of a
saturated call, a partial application, a decision tree, a thunk and its force, a
call within a recursive group, and the symbols of two modules.

- **Objects cached by their IR.** Each module, the bundled library's included,
  compiles to `build/<path>.ll` and `build/<path>.o` next to the manifest,
  mirroring the source path, with the library under `build/bundled/` and the
  entry module that initializes the modules in order in
  `build/<main path>.entry.ll`.  Imported modules come from the interface cache,
  but every build lowers and prints the IR of every module again, from the
  resolved terms in its code file, and an object is reused when the IR in the
  cache, with a first line that names the `clang` and its flags, is the IR
  printed now.  An importer that comes from the interface cache after an edit of
  a module it imports is lowered against that module's new symbols.  A module's
  IR names other modules only through their symbols, so a change to a function's
  body recompiles its module alone, and its importers only when their own IR
  changes, as when a new constructor moves the others in their type.
  `mlisp build --emit-llvm` writes the main module's IR.
- **Symbols.** A top-level definition's global is named by its package, module
  path and name, as
  [implementation](implementation.md#symbols-and-separate-compilation)
  describes, with `program` for a project whose manifest names no package and
  `metalisp` for the bundled library; a module's record is `<module>$module`,
  and its initializer and releaser `<module>$initialize` and `<module>$release`.
  An exported definition has external linkage and a hidden one internal linkage,
  except in a module that exports syntax rules or macros, whose expansions in an
  importer may name its hidden definitions, so all of its definitions are
  external.  Names that two top-level definitions of a module share get `$2`,
  `$3` and so on.
- **Constructors by the address of their descriptor.** A constructor without
  fields is the address of its descriptor plus 2, and a constructed object
  points to its descriptor, instead of numbering every constructor of the
  program.  Every module that uses a constructor emits its descriptor as
  `<declaring module>.<name>$descriptor` with `linkonce_odr` linkage, and the
  linker keeps one, so modules agree on it without knowing each other's tables;
  a match switches on the constructor's position in its type.  The application
  helpers and the wrappers that make constructors and primitives values are
  `linkonce_odr` the same way.  The runtime knows the kernel's list constructors
  by their names, `%nil` and `%cons`.
- **A large stack.** The runtime runs the program on a thread with a 1 GiB
  stack, so recursion that is not in tail position, such as `range` over a
  million elements, works as it does in the interpreter.

### What the kernel model checks

`model/` reads what `mlisp expand` prints for a module, evaluates it, and prints
`main` as `mlisp run` does.  `model/differential.sh` runs every program under
`tests/kernel/` three ways, under `mlisp run`, as the executable `mlisp build`
makes and in the model, and compares the values, the exit statuses and the
messages of aborts, which is milestone L3.  The model does not run the programs
that `model/differential.skipped` lists with a reason, on which the interpreter
and native code must still agree: only `even-odd.mlisp`, whose ten million calls
the big-step evaluator keeps until they return, which took 1.2 GB and 8 seconds
on x86-64 and aborted with status 134 on both AArch64 runners.  Recursive groups
still run in the model in the other kernel programs and the generated ones.
`model --typed` reads what `mlisp expand --typed` prints and type checks it, and
`model/certificates.sh` does that for every module under `tests/` and
`library/`.  The flake's `model` check builds the model with Lake and runs both
scripts.

Generated programs are the second half of the differential check.
`crates/generator` holds a `proptest` strategy for well-typed kernel programs,
generated by type from a stream of random choices.  A failing stream is shrunk
by delta debugging, and since a shorter stream or a smaller choice picks simpler
options, the program shrinks with it.  A program declares an option type, a
shape type with integer, string and float fields, a tree, a rose tree and forest
that are mutually recursive, and, with laziness, a type with a `%lazy` field,
and defines up to four top-level groups: functions whose clauses match with
literals, nested constructor patterns, or-patterns, as-patterns and guards, some
taking their parameters in nested lambdas; functions with `%lazy` parameters and
a signature, which nested lambdas may take too; counting functions, alone or
mutually recursive, that recurse in tail position or bind the result in a block;
functions that recurse on a list, on both sides of a tree, or on a forest and
its roses; partial applications of functions with lazy parameters, or of the
constructor with the lazy field, that leave a lazy argument out; and constants.
Bodies use integers at the edges of the small representation and beyond; floats
from literals of large and small magnitude, subnormal, integral or rounding to a
neighbor, negated by subtraction from zero, with zeros of both signs and
infinities, through every float primitive, kept in fields of data, records and
lists and shown there; strings with escapes and characters outside ASCII;
records built, projected and updated, local functions that capture variables,
partial applications of functions, constructors and primitives, applications to
more arguments than a lambda takes, `%compare`, `%equal` and `%show`, and aborts
by `%abort`, division by zero, slices out of range and the integer part of an
infinity or a NaN, including arguments of lazy parameters and fields that abort
only when forced, and local partial applications of functions with lazy
parameters, called later through their names.  `main` is a record with a call of
each top-level function whose result can be shown, so it never shows a lazy
field.  Recursion is structural on values whose size the generator bounds, every
definition has a budget of work, and an application lets at most one argument
that holds a list or tree depend on local variables, so every program ends in
well under a second.

A NaN never becomes a value that a generated program keeps, since its sign bit
is the processor's and shows in a constructor's field and under `%compare` (see
[types and evaluation](#types-and-evaluation)).  Ruling out NaNs altogether
would take ruling out infinities, whose difference is one, and the generator
does not know values.  So arithmetic on two expressions and the square root of
an expression pass their result through a helper that gives zero for a NaN,
which it tells by the text that `%float.toString` gives; arithmetic with a
finite constant other than zero on one side gives no NaN and stays as it is.
NaNs come, from those operations and from `0.0 / 0.0` and its kind, only as an
operand of `%float.toString`, `%float.truncate`, `%equal` and `%show` of a list
of floats, where their sign does not show.  Without aborts, the operand of
`%float.truncate` passes through a helper that gives zero for an infinity or a
NaN.  Float literal patterns are not generated, since the type checker rejects
them.

`crates/command-line/tests/generated.rs` runs generated programs under
`mlisp run` and as native code with the leak check, and compares the output, the
exit status and the abort message; a program that does not compile counts as a
generator bug.  It runs 24 programs with seed 0 by default, and
`MLISP_GENERATED_CASES` and `MLISP_GENERATED_SEED` choose others.  When
`MLISP_MODEL` names the model's executable, the model also runs what
`mlisp expand` prints for each program.  The `generate-kernel-programs` binary
writes 40 programs with seed 0, and the flake's `model` check runs
`differential.sh` on them after `tests/kernel/`.  The model reads the terms
before `Lazy` elaboration and evaluates a lazy argument eagerly, so the programs
for it use laziness without aborts or aborts without laziness, where eager
evaluation cannot be observed; the Rust test without `MLISP_MODEL` uses both
together.

Generated programs found one disagreement, which is fixed: the interpreter
overflowed its stack when it dropped a chain of thunks, closures or partial
applications as long as the loop that built it, such as a lazy accumulator
passed on through a hundred thousand tail calls, which native code runs.  The
evaluator now releases those values with a work list, as it already did for
constructed values.

Programs that read a value of a recursive group before it was computed found
more.  The resolver ordered a group's values by their references outside
lambdas alone, so a value that called a function of its group could read a later
value, or itself, before it was computed.  The interpreter aborted when the
function read it, and native code with another message when it read it or when
a closure or thunk captured it, so a closure that was never called aborted only
natively.  The model stopped at an unbound name, and a value that referred to
itself inside a lambda did not build natively.  A lambda under an annotation was
a value rather than a function, so it could not call itself.  The resolver now
orders and rejects values as [types](types.md#recursive-values) describes, and
the model orders them the same way; `tests/kernel/group-order.mlisp`,
`group-order-abort.mlisp` and `annotated-function.mlisp` and the
`recursive-value` programs under `tests/types/` cover them.  The other aborts,
division by zero, an index or slice out of a string's range, `%abort` and a
call that no clause matches, have the same messages in all three, and the
corpus test compares the abort messages of the native programs too.

- **The typed kernel (L2).** `Model/Typed/` has the explicitly typed core:
  integers, floats, strings, functions by clauses, data types, records, closed
  or with a row variable, laziness, blocks as groups of recursive functions or
  single values, type schemes with an instantiation at every use, literal
  patterns, or-patterns whose alternatives bind nothing, the primitives on
  integers, floats and strings, and comparisons at equality types.  It has the
  typing relation, an executable checker with proofs that the checker is sound
  and complete with respect to the relation, `infer_sound` and `infer_complete`,
  and an erasure to the untyped terms that the evaluator runs, with examples
  that run when the model is built.  `type_safety` proves that a well-typed term
  over well-formed data types, run as its erasure in the untyped evaluator,
  gives a value of its type, aborts or runs out of fuel, and never gets stuck,
  polymorphic definitions included.  `HasType.substitute` proves that
  substituting types for type variables preserves typing, up to renaming the
  variables of inner definitions apart, and gives a term of the same erasure.  A
  runtime environment holds a value of every instance of each scheme: since
  erasure forgets types, the one value that a definition computes is a value of
  each instance, and a function of a group runs, at each instance, clauses that
  erase to the ones the group keeps.  The build fails if a proof uses anything
  beyond Lean's standard axioms.  A float is a value of the type `%float`; the
  proof needs of Lean's float operations only that they give floats, and of the
  integer part only that it is an integer or an abort.  Syntax trees are values
  of the kernel's data type `%tree`, and a quotation is a term that builds one,
  so the core needs no form of its own for them (see certificate checking
  below).  Modules need none either: a module is the record of its exports, and
  `mlisp expand --typed` prints a module used as a value, a file's, a nested
  block's or the kernel module's, with the records `%integer`, `%float` and
  `%string` in it, as a record of its fields, which the core checks like any
  other record.  The types that a module declares are not fields of its record
  (see [kernel](#kernel)), and type members, which would need more than records,
  are [not started](#not-started);
  [implementation](implementation.md#milestones) lists first-class modules with
  type members as later work.  This is L2 as
  [implementation](implementation.md#milestones) defines it: the typing
  relation, the checker, the type safety proof, and certificate checking of
  every test module, of which every module that `mlisp` accepts checks.  What
  the core leaves out is a [departure](#kernel-model).
- **Records with a row variable.** A record type that ends in a row variable,
  `(%record (label type) ... rest)`, is a type of its own beside the closed
  record type, and field access and update through it see the fields it names.
  An instantiation gives a row variable the row it stands for as a record type,
  closed or ending in a row variable of its own, or as a type variable, and
  substitution merges the row's fields into the record's with `mergeFields`,
  which sorts them by label and keeps each label once, the record's own field
  winning.  Substitution sorts only where it replaces a row variable by a row,
  so it is still the identity where it replaces nothing.  The substitution lemma
  needs two facts of the merge, that it commutes with substitution and that it
  is associative, and both follow from one lemma in `Model/Typed/Rows.lean`:
  two lists sorted by label, each label greater than the one before, that find
  the same field for every label are equal.  No value has a record type with a
  row variable, as no value has a type variable as its type, so type safety
  holds of such records through the substitution lemma alone: a function on
  them runs at the instances that its uses give.  A record with a row variable
  admits equality when its fields and its row variable do, so a scheme marks
  the row variable, and a use must give it a row whose fields admit equality.
  A row that names a label the record already has cannot change that field's
  type, since the record's own field wins; inference never builds such a row,
  as its rows have no label twice.
- **Equality types.** Comparisons follow Standard ML.  A scheme marks the
  variables whose instances must admit equality, as `(%equatable a)` in a
  certificate; a definition is checked where its marked variables admit
  equality, and a use must instantiate them at types that admit it.  Integers,
  floats, strings, records with distinct labels whose fields admit equality, and
  data types that admit equality at arguments that do, admit it; functions and
  lazy values never do.  A data type admits equality when its constructors'
  fields do, its parameters admitting it, and well-formed data
  (`dataWellFormed`) requires that of every data type that claims it, and that
  no two data types share a name.  `compare_admitted` proves that the
  evaluator's structural order never gets stuck on two values of a type that
  admits equality, which is what lets `%equal` and `%compare` at such types keep
  `type_safety`.  A runtime environment holds, for each scheme, a value of every
  instance that respects its marks, whichever type variables admit equality; no
  value has a type variable as its type, so these never matter at runtime.
- **Generalization and well-formed data.** The typing relation and the checker
  let a definition generalize only type variables that are not free in its
  context, as Hindley and Milner's system does.  Without the condition the
  checker accepted a program that gets stuck: inside `f : a -> Integer`, whose
  parameter `x` has the type `a`, a local `y = x` could claim a scheme that
  generalizes `a` and be used as an integer, and `f "s"` added a string to an
  integer.  Type safety also assumes that each constructor's fields mention only
  its type's parameters (`dataWellFormed`); a field of another variable would
  let a pattern give the value it binds any type.  Certificate checking checks
  both: `checkGroups` enforces the condition, and a certificate whose data types
  are not well formed fails. `mlisp expand --typed` gives every type variable a
  spelling of its own, so a definition's generalized variables are named apart
  from those its context fixes, the variables that a signature's rigid variables
  stand for included.
- **Certificate checking.** `mlisp expand --typed` prints a module's elaboration
  after `Lazy` elaboration and inference: the parameter and result types of
  every lambda, the scheme of every definition, and the instantiation of every
  polymorphic use, with each binding's name made unique.
  `Model/Typed/Certificate.lean` reads it and checks it with `infer`.  Of the 75
  modules, 58 check, every library module among them; `mlisp` rejects 17, the
  corpus's error tests; and none is skipped.
  `model/certificates.expected` lists the modules that are not checked, and the
  check fails when the list changes, so coverage changes in review.
  - A use of a function on records with a row variable is printed with the row
    that the variable stands for there:
    `(%at birthday (%record (name %string)))` in `tests/kernel/records`, where
    `birthday` updates the `age` of any record that has one, and
    `(%at greet (%record (born %integer)))` in `tests/types/rows`.  A row that
    adds no fields to a row variable is printed as that variable, and an unbound
    row variable as a type variable, as before.
  - Comparisons are checked at every type: at a function or lazy type, at a data
    type with such a field, or at a type variable that its scheme does not mark,
    the certificate fails.  The reader computes which data types admit equality
    from their declared constructors, as the greatest set whose fields admit
    equality, and the checker checks the result.
  - A module's body, the record of its exports, uses polymorphic values at type
    variables that no scheme generalizes, and the module is checked where these
    variables admit equality.
  - Syntax trees are the data type `%tree` of the kernel's five constructors;
    the reader declares it, and lists, when a certificate does not, and adds the
    kernel's constructors that a certificate's declaration of one of them leaves
    out, as a certificate declares only the constructors its module uses.
  - Floats are a type of the core.  A certificate writes a float literal as the
    shortest decimal that reads back to it, with a `-` in front when it is
    negative, and the reader reads it as that float, in a term, a pattern or a
    template; the float primitives are primitives of the core.  The checker so
    checks a module's float computations as they run, and type safety covers
    them, where the reader used to read a float as an abort.  Float literal
    patterns, the one use of floats that certificate checking skipped, are now
    rejected by the type checker, as
    [types](types.md#constructors-variables-and-pattern-types) specifies, so
    `tests/types/float-pattern.mlisp` is one of the modules that `mlisp`
    rejects, and none reaches the model.
  - A quotation is printed as `(%quote "template" splice ...)`, its template
    written as a string with a placeholder `(%splice n)` for the tree of each
    splice, and `(%spliceList n)` for a list of trees spliced among the items of
    a group.  The reader reads it as the term that `Model/Typed/Quotation.lean`
    builds: a function whose parameters receive the splices' trees, applied to
    the splices, so that they are evaluated first, in order and once each, as in
    the interpreter, with a body that builds the template's tree by applications
    of the tree and list constructors.  The checker checks that term like any
    other, so a splice that is not a tree fails, even one that no placeholder
    refers to, and type safety covers it with no new case.  `HasType.quotation`
    proves the typing rule this gives: where the tree and list constructors have
    their kernel types, as the reader declares them, a quotation whose splices
    are trees has the type `%tree` when every splice does.  A splice of a list
    is a parameter of the type of lists of trees, and putting its trees among
    other items needs the lists appended, which takes recursion that the
    template's term does not have, so the model does not compute it: like
    `%render`, the group aborts.  The checker still checks the splice against
    the type of lists of trees.
  - The model's trees leave out the hygiene scopes that the interpreter keeps on
    names, so a tree of the model is the interpreter's tree without its scopes.
    `%introduce`, which only changes scopes, is read as the function that gives
    its tree as it is.  `%render`, which writes a tree as standard-surface text,
    and `%location`, which gives where a tree starts in the source, are opaque,
    functions of their types that abort, since the model's trees hold no
    places.  Type safety then holds of the module with its trees without scopes
    and its renderings and locations replaced by aborts.
    The interpreter compares and shows a tree by its printed text, and the model
    a constructed value by its constructors, so `%equal`, `%compare` and `%show`
    on trees may give other results in the model; type safety does not depend on
    which.  A template that holds a block of bindings, which the certificate
    shows only by its position in the source, is skipped, since the model's
    trees have no blocks.
  - `mlisp expand --typed` prints a field of an earlier module's record, such as
    `Stack.push`, as an assumed name, and a module's record used as a value, as
    the prelude re-exports `Syntax`, as a record of such fields, each at its
    instantiation.
  - What is taken on trust: the schemes of values and module fields from earlier
    modules are assumed, as `(%assume name scheme)`, and checked only where the
    defining module's certificate is checked.  Every library module checks now,
    so the schemes of the prelude's values, which most modules use, and those of
    `standard/syntax`, which the prelude re-exports, are checked where they are
    defined; that an assumption repeats the scheme its definition was checked
    at is not checked, since each certificate is checked alone.  The reader,
    which turns a quotation's template into the term that builds its tree, is
    trusted like the rest of the reader.  Data types are declared with the
    constructors the module uses, as inference read their declarations, and are
    checked to be well formed but not against the source, so whether a data type
    admits equality is decided from the constructors the certificate declares.
    The skip rules decide what the model sees, and a skipped module proves
    nothing.  Rows add nothing to this: the row at each use of a row variable is
    printed and checked like any other instantiation.
  - The definitions of a block are printed in the order of their dependencies,
    signatures included, and functions that call each other form one recursive
    group, which may be a different grouping from the one inference used; the
    model's recursive groups allow polymorphic recursion, so a group that
    inference checked still checks.
- **Blocks.** The model splits a block into recursive groups as the resolver
  does, at the forms that only matter to reading, and reads each group as a
  block of its own inside the block of the group before it.  A group's values
  come after its functions, in the order that the resolver computes them, which
  the conversion from s-expressions finds the same way, from the names each
  definition refers to: each round takes the first value whose needs are all
  taken, where a value needs the values of its group that it refers to, inside
  lambdas too, and those that the group's functions it refers to reach in turn.
  A group whose values need themselves, which `mlisp` rejects, is an error of
  the conversion.  A group's functions see each other and the values computed
  before the function value was made, through a value that rebuilds the group's
  functions on each call instead of a cyclic environment.  The interpreter's
  functions see the values computed before the call instead, but every value
  that a function reads is computed before any value that can reach the
  function, so the two see the same values.

## Departures from the design

### Kernel

- **Templates produce kernel terms.** The shared form tree of
  [surfaces](surfaces.md#the-shared-form-tree) does not exist yet.  The
  prelude's templates build kernel forms directly, so surface conversion and
  formatting work on kernel terms and the source around them (see below).  The
  one named form that the prelude's rules produce is `type`, which the prelude
  binds to `%data` with `%alias`: a data declaration in either surface is
  `(type (Name parameter ...) constructor ...)`, so a macro can recognize it by
  its head with `Context.sameBinding`.  The header is a group even without
  parameters, `(type (Color) Red Green)`, where the table in
  [macros](macros.md#the-syntax-type) shows `(type Color Red Green)`, since
  `%data` reads a name followed by a group as a name and its parameters.
- **A `Form` module for programs' rules.** The standard notation binds
  `Form = %import "standard/form"`, which both surfaces see and a program's
  templates use, as
  `Form.lambda (Form.clause patterns body)` does.  The forms with the shapes of
  kernel forms are aliases of them: `lambda`, `signature`, `annotate`,
  `record`, `field`, `update`, `list`, `open`, `hide`, `alias`, `fixity`,
  `import`, `syntax`, `quote` and `unquote`.  `clause`, `define`, `block`,
  `where`, `localOpen`, `type`, `constructor` and `typeAlias` are macros that
  expand to kernel forms.  A template splices what a repeated hole matched, as
  [notation](notation.md#templates) says, so a form takes the parts of a
  repetition in sequence, as `(Form.clause pattern ... body)` does, and
  `Form.clause` takes no guard, since a guard and a pattern cannot be told apart
  in sequence.  `destructure` and `macro` do not exist.  The expander resolves
  a qualified head such as `Form.clause` to the form or macro that the module
  exports, and expands a macro call where `%lambda` expects a clause.  A line
  that uses a program's rule is kept as written when formatting, which the
  expander records by the rule's introduction scope on the line's names before
  expansion, since a rule that builds shared forms leaves none of its names in
  the kernel terms.
- **`%list` is a form.** `(%list a b c)` builds a list in expressions and
  patterns.  The design has `Form.list`.
- **`%define` has a function shape.**
  `(%define (name pattern ...) [guard] body)` defines a function by one clause,
  and the standard definition rule produces it.  A head that is a constructor
  would be a destructuring binding, which is reported as not implemented.
- **`%data` takes a combined header.**
  `(%data (Name parameter ...) constructor ...)` is accepted next to the
  separate form, for the Lisp surface.
- **Hiding a whole layer.** `(%hide %syntax)` and `(%hide %token)` remove every
  syntax rule or every token rule.  Both surfaces' notation layers start with
  both, so opening one replaces the other's notation.
- **Quote placeholders.** The expander replaces each `(%unquote e)` with
  `(%splice n)` and evaluates the splices when the quote is evaluated.  The type
  checker writes the placeholder of a splice whose type is a list as
  `(%spliceList n)`, which the evaluator replaces by the list's trees among the
  items of the group around it, as [macros](macros.md#quote-and-unquote) has
  `%unquote` splice by its operand's type; such a splice that is not inside a
  group is the error `misplaced-splice`.
- **Steps keep their notation.** Each step in the expanded module records the
  notation in effect after it, and the module records the notation it starts in,
  so that conversion knows the fixities and comment markers at every point.
- **A nested block that ends in a binding is a module.** As
  [modules](modules.md#files-are-modules) describes, an indented block whose
  last line is a binding evaluates to the record of the values it still binds at
  its end, as a file does, where [kernel](kernel.md#the-block-rule) calls such a
  block an error.  A data type it declares is not a type member, since record
  types have none yet: its constructors are fields, but no importer can name the
  type.
- **The kernel module's record.** The kernel module has no code, so the
  resolver builds its record where it is used, from the kernel names that have a
  value: the primitives, the records `%integer`, `%float` and `%string`, and the
  constructors.  A primitive such as `%integer.add` is a field of its record,
  not of the module, and forms are not fields, as a file's record leaves them
  out.  A projection such as `Kernel.%integer` is the kernel's value itself.
- **A block that binds nothing is its expression.** A right side on lines of its
  own expands to the expression, not to a `%let` with no bindings.
- **`%let` takes one fragment directly.** `(%let (%open Float) body)` is a let
  of one fragment, since a template in the standard surface cannot write the two
  pairs of parentheses around it; parentheses there only group.
- **`%arrow` takes any number of types.** `(%arrow a b c)` nests to the right,
  which the Lisp surface's `(-> a b c)` uses.

### Notation

- **`...` is read by the compiler.** An item of a template's group followed by
  `...` is repeated once per match, as
  [prelude](prelude.md#syntax-rules) describes, next to the kernel's `%each`.
  A hole that a repeated hole or an unnamed repeated group bound to a sequence
  is repeated item by item; otherwise the repetition is the innermost named
  group that holds every grouped hole the item uses.  One `...` repeats one
  level.  Both preludes declare `...` a delimiter, so it is one token, and the
  kernel recognizes it by position inside a template, as it does `%each`;
  [kernel](kernel.md#what-the-kernel-fixes) lists `%each` among the words it
  fixes, but not `...`.
- **A repeated group's nodes are located at the group.** What a template builds
  for one match of a repeated group, such as one clause of a `|` lambda, has the
  span of that match.  The rest of an expansion has the span of the whole rule
  use.
- **Continuation lines at the same indentation.** A line continues the line
  above it when that line is not a complete binding and the new line starts with
  a literal that only something already read can expect, such as `else` or a
  repeated `|`.  The design's layout rule treats such a line as a sibling; the
  docs' own examples need this rule.  Whether the joined line has become a
  complete binding is checked by reading it again after each line it takes, so
  a chain of n such lines is read n times and takes time that grows with the
  square of n: an `else if` chain of 1,000 branches took 2.0 seconds when
  [performance](#performance) measured it.
- **No rule tries.** The design merges the rules of a scope that share a key
  into tries, built once per scope change.  The parser instead makes, for each
  line it reads, a lookup of the scope's rules and operators by the spellings
  that start or continue them, and tries the rules under a spelling one after
  another, stopping at the first that reads the input.
- **Mixfix fallback in the resolver.** An unbound name resolves to the unique
  mixfix name whose first part it is in every scope, and the resolver does it,
  not the parser.  The trees of `(- a b)` and `a - b` therefore differ until
  resolution.
- **Prefix rules at `level application`.** A rule that starts with a literal
  and ends with a hole may have `level application`, which
  [notation](notation.md#levels) gives only to postfix rules.  Its last hole
  then reads one argument of an application, an atom with the rules at
  `level application` after it, and the rule's result is an argument too, so
  more arguments may follow it.  The prelude's `quote`, `unquote` and
  `unquoteSplice` use this to take one operand, so `unquote f unquote x` applies
  one unquoted tree to another.  A closed rule that starts with a literal is an
  argument in the same way.
- **Quoted binding lines.** `quote (f x = 1)` quotes a definition: a second
  `quote` rule reads a binding line in parentheses, and is tried before the
  expression reading, in which `=` would be a name.  A quoted `(x : T)` is
  therefore a signature, not an annotation.
- **Literal-led rules cannot be shadowed by values.** A value named `if` does
  not hide the `if_then_else_` operator.
- **The open warning is shorter.** An `open` that changes a spelling's fixity
  warns with the old and new fixity, but does not name the module the old one
  came from or show how an expression now groups.
- **A local open's group is a `deferred` hole.**
  [Prelude](prelude.md#projection-and-local-open) writes the local open rule
  with a `group` hole and a shared form that reads the group.  Here a `group`
  hole gives the raw tree that the bootstrap's rules take apart, so the local
  open rules of both surfaces use a hole of category `deferred`, which takes one
  parenthesized group and leaves it unread, as an indented block is left.  The
  rules expand to `%let (%open module) body`, and the expander reads the group
  as one expression when it reaches it, after the open, with the notation then
  in scope.  So `Lisp.Notation.( ... )` and `Standard.Notation.( ... )` switch
  surfaces, and a module's fixities apply inside its local open.  The line
  around the group was read before, with the notation outside it, so the group
  must close at the same parenthesis in both readings, or the error is
  `local-open-group`, as when only one of the notations reads a comment there.
  A local open inside a quotation is read with the notation of the quotation.
- **Steps after the body of a `%let`.** A step, such as a fixity declaration or
  an `open`, whose line comes after the body of its `%let` in the source is the
  `misplaced-form` error that
  [notation](notation.md#forward-only-notation-scope) gives for one inside
  `where`.  The compiler knows the kernel form, not the rule, so the message
  names the step's first word and says that it comes after the expression it
  would apply to, without naming `where`.
- **Missing forms.** Destructuring bindings such as `(low, high) = bounds`,
  which [prelude](prelude.md#destructuring-bindings) builds with
  `Form.destructure`, are not implemented.

### Types and evaluation

- **Rows without duplicate labels.** Records use Rémy-style rows.
  [Types](types.md#records) chooses Leijen's scoped labels, which only matters
  once records can be extended.
- **Lazy fields never admit equality.** A data type with a field of type
  `Lazy t` cannot be compared or shown, where
  [types](types.md#equality-and-ordering) lets it admit equality when `t` does
  and has the comparison force the thunk.
- **Another error for laziness used as an ordinary function.** Passing `_∧_`
  where a function that takes its arguments evaluated is expected, or the other
  way around, is reported by the rule it breaks.  Where a type variable of the
  expected type would stand for the lazy type, as `b` of `foldRight` would for
  `Lazy Boolean` in `foldRight _∧_ True list`, the error is
  `lazy-type-variable`, "a type variable cannot stand for the lazy type Lazy
  Boolean".  Where the expected type has another type there, it is
  `type-mismatch`, "this has type Lazy Boolean, but Boolean was expected".  Both
  come with the same note and hint, and point at the function passed.  Which
  one a mistake gets depends on the order in which unification meets the types,
  so a fold that takes its initial value before its function gives
  `type-mismatch` for the same `_∧_`.
  [Types](types.md#functions-with-lazy-parameters-as-values) shows
  `type-mismatch`, with a message that names the function and the argument it
  takes lazily, the type expected and the type variable, and a help that writes
  the lambda with the call's own arguments.
- **Record updates keep the types of fields.** An update
  `{ record with field = value }` needs `value` to have the type of the field,
  as [kernel](kernel.md#records) says of `%update`, where
  [types](types.md#literals-projection-and-update) and
  [implementation](implementation.md#rows) let an update change it.  So
  `relabel label item = { item with label }` is inferred as
  `a → { label : a | rest } → { label : a | rest }`, not as the
  `a → { label : b | rest } → { label : a | rest }` that types shows.
- **One constraint for equality and ordering.** A scheme writes `Equatable` for
  a variable whose values are compared, for equality or for order, so
  `largest first second = if first < second then second else first` is
  `Equatable a ⇒ a → a → a`, where [types](types.md#equality-and-ordering)
  writes `Comparable a ⇒ a → a → a`.  Both constraints admit the same types in
  version 1, and [implementation](implementation.md#equality-constraints) keeps
  one flag for both, so the checker does not know which one a variable needs.
- **Types print in the notation of the standard surface.** `mlisp types`,
  diagnostics and hover write `Integer → Boolean` in a file of the Lisp surface
  too, where [types](types.md#type-error-messages) writes `(→ Integer Boolean)`
  there.
- **Recursive values are reported in other words.** A value that needs its own
  value, such as `ones = 1 ∷ ones`, is "`ones` needs its own value to be
  computed, so it has none", with a note that names the cycle when it passes
  through other definitions, such as "`total` refers to `sum`, which refers to
  `total`", where [types](types.md#recursive-values) says that `ones` is defined
  in terms of itself but is not a function, and suggests a function of the
  length.
- **The interpreter tries clauses in order.** Native code matches through
  decision trees, but the interpreter tries one clause after another.
  Exhaustiveness and redundancy are checked at compile time either way.
- **A NaN's sign is the processor's.** The interpreter and native code compute
  floats with the processor's instructions, and an operation without a result,
  such as `0.0 / 0.0`, gives the processor's default NaN.  Its sign bit is set
  on x86-64 and not on AArch64, so `%show` writes a NaN that is a constructor's
  field in parentheses, as it writes a negative float, and `%compare` orders it
  before every other float on x86-64 and after them on AArch64.
  [Kernel](kernel.md#primitives) does not say which NaN an operation gives.
- **Two libraries for large integers.** The interpreter, the reader and syntax
  trees use `malachite`, which is pure Rust and licensed LGPL 3.0, where
  [implementation](implementation.md#evaluator) chooses `num-bigint`.  The
  native runtime uses `num-bigint` and `num-integer`, as designed.
- **The heap can hold cycles.** A recursive group's functions find each other
  through the group, as designed, but a non-function value of a group that holds
  a closure of the group keeps the group alive.  Such values are rare and are
  only leaked.

### Modules

- **No selective open.** `open M only name ...`, which
  [modules](modules.md#selective-open) describes, is not implemented.
- **Files given together compile in parallel.**
  [Implementation](implementation.md#driver-and-the-mlisp-tool) has version 1
  compile modules one at a time, and lists parallel compilation as later work.
  `mlisp check` compiles the prelude, then the files it is given in parallel;
  the modules that a file imports compile as its reader finds them.
- **The interface cache cuts off at interfaces.** Every command but
  `mlisp language-server` writes each module it compiles from source to
  `build/<path>.interface` and `build/<path>.code`, as
  [implementation](implementation.md#incrementality-and-caching) describes, and
  loads an imported module from them when their key still matches; the files a
  command names always compile from source.  An importer's key records the
  interface hash of each module it was compiled against, which leaves out
  positions, code and warnings, so a comment, a blank line, a new body for a
  function whose scheme stays the same, or a removed signature that inference
  agrees with recompiles only the edited module, and an importer loaded from the
  cache runs against the module's new code.  Scopes and variables are hashes of
  where they come from rather than the serial numbers that
  [hygiene](implementation.md#hygiene-data-structures) describes; definitions
  are named by their names and scope-changing lines by how many came before
  them, so those names stay put when other lines move.  Three limits remain.
  The interface hash includes those of the modules the key names, so a change
  that one importer could see recompiles every module above it, whether or not
  it uses the changed part.  A module that ran another module's macros is
  compiled again whenever that module's code, or that of a module it imports,
  changes in any way, including a comment, since the trees the macros built
  keep places in the macro's file.  A procedural macro's expansion is named by
  the position of its line in the block, so a line added before a top-level
  macro call whose expansion defines names changes the interface.  A module
  loaded from the cache still runs its code when it loads, since the interpreter
  needs its value and its macros.  The compiler is identified by its version and
  a hash of the sources it was built from, so any change to the compiler
  invalidates every file.

### Macros

- **A macro takes its arguments, not the call.** The parameter shapes of
  [macros](macros.md#defining-and-using-macros) are read from their written
  annotations: an optional `(context : Context)` first, `Syntax` parameters, and
  an optional final `(rest : List Syntax)`.  The expander checks the number of
  arguments at the call and applies the function to the context, one tree per
  `Syntax` parameter and a list of the rest, instead of handing a transformer
  the whole call.  A group led by a macro is a call even without arguments, so
  `(+)` calls `+`.
- **A `Context` is the call's head.** `type Context = Syntax`, and the value is
  the head of the call with the call site's scopes.  `Context` is also a record
  of the prelude with `isBound`, `isConstructor` and `sameBinding`, on the
  kernel primitives `%isBound`, `%isConstructor` and `%sameBinding`, which ask
  the binding table at the call while the macro runs and abort at any other
  time.  A name that a macro builds from text, as `Name "x"` does, gets the
  scopes of the macro module's top level, so it resolves where the macro is
  defined.  Two names are the same binding when they resolve to bindings with
  the same target, so an alias is the same binding as what it names, and two
  unbound names are when they are spelled alike.  Native code aborts on these
  primitives.  The name supply is not implemented.
- **Block arguments.** An indented group after a macro call is one argument:
  the parser reads it as a block when the name before it resolves to a macro,
  and the macro receives the tree of its one line, or the block form
  `(%let (line ...) last)` of several lines.  A call on a binding line whose
  expansion is such a block form puts the block's lines into the enclosing
  block, as lines of its recursive group, each located at the call.
- **A macro's function sees the group after it.** The function of
  `macro name ... = body` is a value of the recursive group that starts after
  the macro's line, so it can call the helpers defined below it, as the deriving
  example of [macros](macros.md#deriving-a-show-function) does.
  [Kernel](kernel.md#recursive-groups) makes `%macro` a step of its own, whose
  scope is what follows it, and says nothing of what its function can see.
- **A small `Syntax` module.** `Syntax.name`, `integer`, `float`, `text`,
  `group`, `children`, `render`, `location`, `introduceAtUseSite` and `reject`
  exist; `withChildren` does not. `reject` reports its message at the call, not
  at the tree it is given.
- **Trees that a macro builds have no place.** `Syntax.location`, the kernel
  primitive `%location`, gives where a tree read from source starts, with the
  path relative to the project root.  A tree that a macro builds with a
  constructor has no span, so `location` aborts on it, and `mlisp convert` does
  not list the macro calls that use `location`.  Native code aborts on
  `%location` as on the other primitives on trees.
- **`Syntax.render` does not read fixities.** It writes an operator in an open
  first or last hole of another operator in parentheses, so `(1 + 2) * 3 :: [4]`
  renders as `((1 + 2) * 3) :: [4]`; the text reads back as the same tree under
  any fixities. `show` of a tree still prints its kernel form, for example
  `(_+_ x 1)`, and `Syntax.renderLisp` does not exist.
- **Quoted blocks.** `quote` takes a block.  Its lines are read when the quote
  is expanded, so that the unquotes in them can be found, and every line is read
  with the notation at the start of the block.
- **An expansion is located at its call.** The kernel term that the expansion of
  a call of the program's own macro becomes takes the span of the call, while
  the terms inside it keep the places of the trees they come from, so a printer
  finds each call's expansion, and an error in that outermost term points at the
  call.  An error in a term inside it that the macro built points into the
  macro's source, where [macros](macros.md#errors-through-expansion) points at
  the call and names the place in the macro's source in a note.
- **Built names resolve against the top-level bindings.** Only the bindings at
  the top level of a macro's module, and those of the modules it imports, are
  kept for the trees that its macros build, so a name that a quotation writes
  inside a block that opens a module, such as `pi` after `open Float` in the
  macro's function, is unbound at the call, where
  [kernel](kernel.md#quotation) has the names of a quoted tree carry the scopes
  of the place where the quote appears.
- **Expansion limits.** The `[expansion]` table of `mlisp.toml` sets
  `depth-limit` (1000 by default) and `step-limit` (100,000,000 machine steps in
  one macro run); `0` turns a limit off.  An exceeded depth names the last five
  expansions of the chain.  The design's expansion record on every built tree,
  and the backtrace through it, do not exist.

### Surface conversion and formatting

The printers in `crates/printer` print the kernel terms of an expanded module,
where [surfaces](surfaces.md#converting-between-surfaces) has them print the
shared form tree.  `mlisp convert` prints in the other surface, and
`mlisp format` prints in the surface of the project's prelude.
`crates/driver/tests/conversion.rs` converts every file under `tests/` that
expands to the other surface, back, and to the other surface again.  Every
version must compute the value of the original, apart from the places in files
that `Syntax.location` gives, which [macros](macros.md#surface-conversion) lets
conversion change, or fail with the same error, the third conversion must give
the text of the first, and every version must keep the comments of the original,
written with its own surface's marker.  A debug build converts
`tests/kernel/even-odd.mlisp` without running it.  The printer refuses 3 files
for the reasons below, and converts the 3 files that call their macros, whose
programs cannot be read in the other surface without the refused files; the test
lists these 6 in `crates/driver/tests/conversion/refusals.txt`, which may only
shrink.  The same test formats every file under `tests/` that the formatter
accepts and checks that formatting the result changes nothing.  The test suite
converts smaller programs the same way, and the property tests of
[testing](#testing) do so for random well-typed programs.

- **Kernel shapes, not source rules.** The printers recognize the shapes that
  the standard rules produce: clause definitions, `if` chains, `match`, blocks,
  `where`, records, lists and tuples, and the Lisp `cond`.  A form that another
  library rule expanded is printed as its expansion.  A `cond` converts to the
  standard surface as the `if` chain it means, which ends in the `abort` that
  the `cond` falls through to when it has no `otherwise`, and an `if` chain of
  several conditions converts to the Lisp surface as a `cond`.
- **Kernel programs are written with the kernel module.** A program of a
  project with `prelude = "none"` names the kernel's forms and primitives
  without importing them, and neither surface's prelude binds them, so its
  conversion opens `import "kernel"` on its first line and names each primitive
  as the kernel does, as in `%integer.add 1 n`.  It writes each function clause
  by clause, since the kernel binds a name to a lambda to write any function,
  spells `%cons` and `%nil` as `∷` and `Nil`, and leaves out the
  `%token comment` rules and their `%hide`, since every comment is written with
  the target surface's marker.  The kernel's starting scope has no fixities, so
  the first conversion writes every operator as a function, as in `_∷_ x rest`,
  and the conversion after it writes `x ∷ rest`.
  [Surfaces](surfaces.md#converting-between-surfaces) does not say what
  converting a program without a surface means.
- **Guards and or-patterns are rewritten.** Neither surface's guard matches a
  pattern, as the kernel's `%when` does, so a guard that matches a pattern which
  binds no name is written as the condition it means, as in
  `when (| 1 ⇒ True | _ ⇒ False) (%compare x y)`, and one whose pattern binds a
  name is refused.  The standard surface has no or-patterns, so a clause with
  one is written as a clause for each choice of alternatives, in the order that
  matching tries them, and converts back to the Lisp surface as those clauses.
- **Macro definitions and quotations are printed from kernel terms.** A
  conversion writes a macro definition from the function that the expander
  binds to its hidden name, with each parameter as its annotation says, and a
  quotation with its tree written so that the target surface reads the same
  tree: a list in brackets or as `list`, a projection with `.`, an operator that
  has a fixity in its mixfix form in the standard surface, any other group as an
  application, and each placeholder as `unquote` or `unquoteSplice` of its
  expression.  It refuses a quoted tree that the target reads otherwise, and so
  cannot write as the same value: a group of one item, such as `(result)`, a
  negative number, or a part of an operator, such as the Lisp layer's `⧺`, in
  the standard surface, and a group led by one of the Lisp layer's expression
  forms, or the name `quote`, `unquote` or `unquoteSplice`, in the Lisp surface.
  It refuses any other kernel form in a quoted tree, such as the `%let` and
  `%define` that the standard rules build of a quoted block, since the form's
  name means the kernel's only in the scope of the rule that wrote it.
  Formatting keeps macro definitions and quotations as written.
- **The program's own macros and rules are printed as calls and uses.** A line
  that calls a macro from outside the bundled library, or uses a syntax rule the
  program defines, is printed as written when formatting, once for all the items
  that a call expands to.  A conversion cannot print the expansion, since its
  names resolve where the macro or rule is defined, so it prints each call
  unexpanded, as its head and the trees that the macro received, written as a
  quotation's tree is, so that the macro sees the same trees.  The expander
  records each call with those trees and locates its expansion at the call: the
  kernel term that the expansion's tree becomes takes the call's span, so the
  printer finds it among an item's terms by that span.  A call on a line of its
  own whose expansion is bindings is printed as that line, with a last argument
  that is a type declaration as its indented block in the standard surface.  A
  syntax rule of the program converts with its pieces as written, since the
  kernel reads pieces by their spelling, and its template as a tree that the
  target reads the same.  The expander records each use of a program's rule with
  its span, at which the template puts the term it builds, and a conversion
  prints the use as the rule's pieces, each hole the term that the template put
  it in, which the printer finds by matching the template against the use's
  terms.  A rule with pieces other than literals and expression holes, or a
  template with kernel forms other than lists, is refused, as is a call whose
  arguments use a program's rule.
  [Surfaces](surfaces.md#printers-come-from-rules) derives a printer from every
  rule; the printers derive one only from the program's rules, and know the
  shapes of the library's rules in code.  The printer finds the names that a
  program's rule introduced by their introduction scope, which it recomputes
  from each name's span, and refuses an item that still holds one.
  Where the source made a choice that kernel terms keep a trace of, the printers
  follow it: a function written as a name bound to a lambda stays one, a block
  written as a `where` or as a local open `M.( ... )` stays one, and a `cond`
  stays one in the Lisp surface.  The traces are spans: a `where` puts its
  expression before its bindings, the `open` of a local open covers its body,
  and the lambda of a `cond` has the span of the whole `cond`.  When formatting,
  an `if` chain, `|` clauses or a `where` written across lines stay across
  lines, and a `where` written on the line of its expression stays there.
- **Comments come from the source, not from trivia.** The printers read the
  comments between the items they print, with the comment markers in effect at
  each point, and write them with the target surface's marker.  A comment on a
  line of its own goes with the item after it, unless it is indented under the
  item before it; a comment after code goes with that code's item.  The standard
  printer places comments among the clauses of a definition, the lines of a
  block and the `|` clauses of a lambda.  The Lisp printer places a comment at
  the end of a line inside a top-level item after the part of the item it
  follows, and ends the printed line there; it places the other comments inside
  an item before the item.  A single comment at the end of an item's last line
  stays at the end of its item.
- **Blank lines are kept between lines, not inside them.** A blank line between
  top-level items or between the lines of a block stays; layout inside one
  expression is the printer's own.
- **Formatting keeps what it cannot print.** A raw kernel form, an item the
  printer cannot write, an item with a block or local open that switches to the
  other surface, and the rest of a file after it opens the other surface's
  notation stay as written. `mlisp format` expands its result again and
  refuses it if the kernel terms differ, which is the round-trip check that
  [surfaces](surfaces.md#the-round-trip-check) describes.
- **A fallback for macro calls only.** A call of a program's macro with a tree
  that the target cannot write stays in the surface that read it, inside a local
  open of that surface's notation, as in
  `Standard.Notation.(debug ((x ⇒ x) 3))`, or is written as it is when the
  target surface read it, as it does inside such a local open, when its text is
  one line without comments.  [Surfaces](surfaces.md#fallback) keeps any node in
  its source surface this way.  A local open is a parenthesized group, inside
  which newlines are whitespace, so it cannot hold text with an indented block,
  such as a quoted block or a block argument.  The other surface's notation
  hides the program's syntax rules, so a use of one has no fallback, and the
  names that a macro's quotation builds resolve against its module's top-level
  bindings (see [macros](#macros)), so a local open around a quotation inside a
  macro would not keep what they mean.  Every other construct that the target
  surface cannot write is reported with the `unconvertible` error.  This covers
  syntax rules with a level in the Lisp surface, uses of rules that the printer
  cannot read backward, token rules other than those of comments, the quotations
  above, as-patterns in the standard surface, steps such as `open` inside a
  block, record types and annotated patterns in the Lisp surface, whose layer
  has a rule for neither, and anonymous functions of several clauses and several
  parameters in the Lisp surface.  The table of patterns in
  [surfaces](surfaces.md#patterns) has no annotated pattern, though the standard
  surface has one.  It covers as well a name of the Lisp layer's that the
  standard surface does not bind, such as `-` for the prelude's `_-_`, where
  what the name stands for has another meaning, as the integers' `-` has inside
  `Float.( ... )`.  The Lisp printer writes `-`, `negate`, `pair` and `Cons`
  only where the operator or constructor means what the layer binds them to,
  and its mixfix name, such as `_-_`, elsewhere.
- **Clashing names are parenthesized, and renamed only in Lisp patterns.** A
  name spelled like a literal of the standard rules or a part of an operator is
  written `(then)`.  A pattern variable spelled like one of the Lisp layer's
  aliases of constructors, `otherwise`, `pair` or `Cons`, would read as the
  constructor in the Lisp surface, so a conversion to it renames the variable
  and its uses with the smallest number that no name of the module has, as in
  `otherwise1`, whether or not the round-trip check would fail, where
  [surfaces](surfaces.md#renaming-clashing-locals) renames any local that fails
  it.  In the Lisp surface, an operator is written by its first part, such as
  `+`, unless that spelling means something else where it is used; a program
  that defines its own `pair` gets `_,_` for the pair operator.
- **Names follow their meaning.** In a conversion, an alias that only the
  source surface has, such as the Lisp layer's `pair`, `negate`, `-` and
  `otherwise`, is printed as the operator or constructor it stands for.
  Formatting keeps each name as written, since the aliases it was written with
  are in scope there.  An operator without a fixity is printed as a function, as
  in `_<=>_ a b`.
- **Line breaking is minimal.** Long `if` chains put each `else` on its own
  line, a long application that ends in `|` clauses puts each clause on its own
  line, long data declarations put each constructor on its own line, a `where`
  too long for the line of its expression goes on the next line, and a long Lisp
  `cond` or `match-lambda` puts each clause on its own line.  Other long lines
  stay long.
- **One surface per output.** The output is meant for a project whose prelude
  reads the target surface.  Opening either surface's notation, whether for the
  rest of a file, a block or one local open, is dropped from the output, so a
  mixed file converts to one surface.  The printers know such an open by the
  module it opens, whichever expression names it.
- **No checking.** `mlisp convert` and `mlisp expand` only expand the file, so
  they do not run it, and they convert a program with a type error as it is.
  `mlisp expand --typed` resolves and type checks the file, but does not run it
  either.

### Standard prelude

- **Other files than the design's.** [Prelude](prelude.md#two-layers) spreads
  the value layer over `standard.mlisp` and eight files it re-exports, and
  starts the syntax layer, `syntax.mlisp`, with `bootstrap.mlisp`.  Here
  `library/standard/notation.mlisp` is the syntax layer, bootstrap included, and
  `library/standard/prelude.mlisp` the value layer, which opens it on its first
  line and binds it to `Notation`.  `Boolean` is declared in
  `library/standard/boolean.mlisp`, which the notation opens, since the guards
  of its clause rules compare with `True`, and which the prelude passes on with
  aliases.  `library/standard/float.mlisp` and `syntax.mlisp` are the modules
  that the prelude binds to `Float` and `Syntax`, so `syntax.mlisp` is not the
  syntax layer, `form.mlisp` is the one that the notation binds to `Form`, and
  `symbols.mlisp` holds the ASCII shorthands.  Since the prelude binds
  `Notation`, a file sees `Notation` unqualified, as it sees `Float` and
  `Syntax`.
- **The packages are bound by a file of their own.** `Standard` and `Lisp` are
  bound by `library/standard/packages.mlisp`, which both starting scopes
  include, and `Lisp` is `library/lisp/lisp.mlisp`, whose one field `Notation`
  is the Lisp layer.  The prelude cannot bind itself, so these names are not
  fields of `Standard`.  Every program therefore compiles the Lisp layer, and
  the Lisp layer's variadic operators, which are written in the standard
  surface, start in the standard starting scope without the two names, since the
  packages import them.
- **The standard notation replaces what is in scope.** `Standard.Notation`
  starts with `(%hide %token)`, `(%hide %syntax)` and `(%mixfix on)`, as the
  Lisp layer starts by hiding, so that opening either one switches surfaces.
  Opening one of them therefore also drops the shorthand spellings of
  `library/standard/symbols.mlisp`, which the starting scopes add after the
  notation, and any token or syntax rule of the program's own.
- **`List` is a record.** The list functions are defined once, unqualified, and
  `List` is the record of them, so `List.map` and `map` are the same function.
  The record is a value rather than a module known at compile time, so it
  cannot be opened, and it has only the list functions the prelude defines: of
  those [prelude](prelude.md#value-layer) lists, `flatMap`, `first`, `rest`,
  `last`, `take`, `drop`, `find`, `contains`, `zip`, `unzip`, `product`, `sort`
  and `sortBy` are missing.

### Lisp surface

The layer has every form of [surfaces](surfaces.md#the-lisp-surface) except
token aliases, which it settles with ordinary aliases (below): `define`,
`signature`, `lambda`, `match`, `match-lambda`, `cond`, `let`, `list`, `record`,
`update`, `annotate`, `as` and `or` patterns, `type`, `type-alias`, `open`,
`hide`, `alias`, `fixity`, `syntax`, `quote`, `unquote`, `unquoteSplice` and
their short spellings `'`, `,` and `,@`, `macro` with `(context name)` and
`(rest name)` parameters, `infix`, `prefix` and `postfix`, local open, `Cons`,
and a variadic `->`.

- **`cond` aborts when no clause applies.** `otherwise` is another name for
  `True`, and a `cond` without it aborts if every condition is false.
- **The standard fixities stay in scope.** With `prelude = "lisp"`, the standard
  prelude's fixities are part of the starting notation, as when a
  standard-surface file opens the Lisp layer.  Mixfix is off, so they do not
  change how Lisp text is read; conversion uses them.
- **Variadic operators are macros.** `+`, `*`, `⧺`, `and` and `or` are the
  macros of `library/lisp/variadic.mlisp`, which the layer opens and passes on
  with aliases; they fold left and introduce the operator at the call, as
  [macros](macros.md#variadic-arithmetic-in-the-lisp-surface) describes.  As in
  the design, they have no value, so `(foldLeft _+_ 0 numbers)` names the
  operator.  The converter writes a left-nested chain of one of these operators
  as one call.
- **Spelling settlements.** `-` means `_-_`, `negate` means `-_`, and `pair`
  means `_,_`.
- **Short quotation spellings.** `'`, `,` and `,@` are delimiters and token
  aliases of `quote`, `unquote` and `unquoteSplice`, and rules at
  `level application` read each name with one datum after it, as
  [macros](macros.md#quote-and-unquote) describes.  A standard-surface name that
  holds `'` or `,` cannot be read in the Lisp surface, and the converter does
  not rename it.

### Manifest

- **Fewer settings.** `mlisp.toml` holds the `name`, `version`, `prelude`,
  `source-directories` and `main` keys of `[package]` and the `[expansion]` and
  `[format]` tables, which mlisp.toml(5) describes.  The `library` key and the
  `[dependencies]` table of [modules](modules.md#the-manifest) are refused as
  unknown, and `prelude` takes a single string, so neither a list of preludes
  nor the name of a dependency works.
- **Every key is optional.** Nothing checks the form of `name`, and a package
  without one is called `program` in the symbols of native code. `version` is
  read but unused, and `main` has no default, so `mlisp run` needs a file when
  the manifest names none.  `source-directories` defaults to `[".", "source"]`.
  A `prelude` key at the top level is read as well, and wins over the one in
  `[package]`.

### Command line

[Implementation](implementation.md#driver-and-the-mlisp-tool) lists the commands
of `mlisp` in a table, which the tool follows with these differences.

- **More commands.** `mlisp types` prints the type scheme of each field of a
  file's record, and `mlisp language-server` serves an editor (see
  [language server](#language-server)); the table has neither.
- **Files are required.** `mlisp build` takes a file, where the table has
  `mlisp build [file]`, and `mlisp check` and `mlisp format` take at least one,
  where the table has `[files]`.  Only `mlisp run` falls back on the manifest's
  `main`.
- **Fewer options.** `mlisp expand` has no `--scopes`, which
  [risks and mitigations](implementation.md#risks-and-mitigations) also names
  for debugging hygiene.  `mlisp convert` takes `--to lisp` or
  `--to standard`, not the path of a prelude, and prints to standard output,
  without `--output`.
- **Formatting prints by default.** `mlisp format` prints each file formatted,
  rewrites the files with `--write`, and with `--check` reports each file that
  is not formatted as an error.  The table has it rewrite the files, and
  `--check` only list the files that would change.
- **The manifest is found from the files.** A command looks for `mlisp.toml`
  from the directory of the first file it is given, and from the current
  directory only when it is given none, where the design searches upward from
  the current directory.
- **Exit status 2 for a bad command line.** The tool ends with status 2 when it
  cannot parse its command line, as programs built with clap do, where the
  design gives that status only to an aborted evaluation.

### Diagnostics

- **One span per diagnostic.** A diagnostic has at most one span, which the
  graphical style draws with the notes beside it.  The other places it names,
  such as the imports of a cycle, are text in its notes.  The secondary labels,
  suggestions and steps of expansion of
  [implementation](implementation.md#diagnostics) do not exist.
- **One error per compilation.** Compilation stops at the first error.

### Language server

`crates/language-server` wraps what the driver does, as
[open questions](open-questions.md#language-server) leaves room for: it keeps no
query framework and parses nothing incrementally.

- **Whole documents.** The editor sends a document's whole text on every change,
  and the server checks it from the start through a session of its own, which
  reads open documents from memory and other files from disk.  After a change it
  checks every open document again, the changed one first, since the others may
  import it.  A compiling thread does the checks one at a time, each on a thread
  with the driver's large stack, while the protocol thread keeps answering, and
  of the checks that queue up behind a slow one only the latest of each document
  runs.  The modules a check compiles are kept in memory for the next one, and
  the cache under `build/` is read but never written.
- **Checks do not run the program.** A check reads, expands, resolves and type
  checks a document and checks its patterns, as `Session::check_file` does, but
  does not evaluate it, so a program that would loop or take long at the top
  level does not stall the server.  An abort while a module is evaluated, which
  `mlisp check` reports, is reported only when it happens in a module the
  document imports, since imports are compiled and run as usual.
- **Problems elsewhere.** An error in a module that the document imports is
  reported at the start of the document, with its place as related information
  and named in the message.  Warnings about other modules are left out, and
  each document's own are reported when it is checked.
- **Hover.** The type scheme comes from the type environment for top-level and
  imported names, and from the elaboration for local definitions and for
  parameters that a clause binds whole.  A variable that a constructor pattern
  binds has no type to show, and neither has an arbitrary expression, since the
  typed terms carry no spans.  The expansion of a macro call is the tree after
  every macro at its head has run, printed as `Syntax.render` prints it, in the
  standard surface whatever the document's surface is.  The driver stops at a
  module's first error, so a document that does not check has no types,
  definitions or macro calls to show until it checks again.
- **Semantic tokens.** The expander records each stretch of text it reads with
  the notation it reads it with, and the server reads the document again stretch
  by stretch, so comments, strings and numbers are classified as the reader read
  them, after a line that changes the token rules and inside a group that a
  local open reads with another surface's notation.  A name is classified by
  what it refers to: a parameter, a local variable, a function or another value
  by its type, a constructor, a type, a type parameter, a module, a field or a
  macro, with `declaration` where it is bound and `defaultLibrary` where the
  bundled library defines it.  A token that no binding accounts for is a keyword
  when the notation in scope has it as a literal of a syntax rule or as a word
  of a mixfix operator, and an operator when it is a symbol of a mixfix
  operator; the token that starts an operator is classified the same way, so
  `if` is a keyword although it names the function `if_then_else_`, and in the
  Lisp surface, which calls operators in prefix position, `if` is a function.
  Text that the expander reads only inside a template or a quoted block is read
  with the notation of the line after it.  The result type of a macro's
  definition is not in the expanded terms, so it is not classified, and neither
  are the names inside a quotation.
- **Documents that do not check.** The driver stops at a module's first error,
  so a document that does not check is classified from what the reader alone
  can tell and from the analysis before.  Its comments, strings and numbers are
  read afresh, with the notation that the analysis before had where the edit
  left the text alone, or with the notation the document starts in when it has
  never checked, and the other tokens of the analysis before are kept on the
  lines before the first change and after the last.  The outline keeps the
  entries of the analysis before whose names the change left alone, and
  completion the names that the analysis before knew, with their scopes moved
  over the change.
- **Document symbols.** The outline lists the top-level definitions, data types
  with their constructors, aliases of types and of names, macros, syntax rules
  and the names bound to imported modules, each with its type scheme where one
  is known.  Definitions in blocks, fixity declarations and token rules are not
  listed.  The protocol has no kind for a macro or a syntax rule, so a macro is
  a function whose detail starts with `macro`, and a syntax rule is an operator
  named by its pieces, with its category as its detail.
- **Completion.** The names offered are those bound at the top level or
  imported, as the scopes at the end of the module see them, when they are bound
  before the cursor or outside the document, and the parameters and block
  definitions whose scope holds the cursor.  A later definition of the same
  recursive group is not offered before its line, and neither are keywords,
  kernel names or the names of mixfix operators.  After a name and `.`, the
  fields of the module or record it refers to are offered, from the module's
  record type or the variable's type.  The protocol needs the character that
  triggers completion before the server reads any notation, so the server knows
  the spelling `.`, which the allow list of the nothing-reserved test names, but
  it takes `.` as a separator only where the notation in scope makes it a
  delimiter.
- **Definitions.** Go to definition finds the binding with a place in a file, so
  a name of the bundled library, which has no file, has no definition to go to.
  Renaming, which [macros](macros.md#the-substitution-caveat) describes for
  refactoring tools, does not exist.
- **UTF-16 only.** Positions count UTF-16 code units, the protocol's default,
  and the server offers no other position encoding.

### Native code

- **Reference counting, not Perceus.** Objects count their references and are
  freed through a work list, so a long list frees without recursion.  The counts
  are not the precise ones of Perceus: every read of a variable takes a
  reference, and a function drops its owned slots and its closure when it
  returns or makes a tail call, so a value lives until the end of the function
  that holds it.  Pattern variables borrow from the value matched.  With
  `MLISP_LEAK_CHECK` set, a program releases its globals at exit and reports the
  objects still alive, which is 0 for the test programs; the one cycle is the
  group that [types and evaluation](#types-and-evaluation) describes, which is
  leaked.
- **Lazy constants.** A lazy literal, constructor or lambda is passed as its
  value, without a thunk, since forcing a value that is not a thunk gives the
  value itself.  The interpreter does the same, so a lazy field that holds a
  constant shows its value in both, and one that holds a pending thunk shows
  `<thunk>`.
- **Unshared lazy values in tail position.** Forcing a pending thunk that
  nothing else refers to, in tail position, tail calls its closure instead of
  recording the value, which nobody could see.  This is what keeps a chain of
  the prelude's lazy `if` in constant stack.
- **Most work goes through the runtime.** Field access, the tests of matching
  and most primitives are calls into the runtime library.  Small integers are
  tagged words, as designed, and big ones use `num-bigint`.  Addition,
  subtraction and multiplication of small integers are inline, through LLVM's
  intrinsics that report overflow, and so are `%equal` of two words without
  objects and `%compare` of two small integers; anything else, overflow
  included, calls the runtime.
- **Direct calls of known functions.** A call of a function that a recursive
  group of the same module defines, with as many arguments as the function
  takes, calls the function's code directly.  A member of a group calls the
  group's other members with its own closure, since they share one environment,
  so such a call allocates nothing.  Any other call goes through a generated
  `ml_apply.N` function, which checks what it was given, handles partial and
  excess application, and tail calls the callee, so tail calls take no stack
  whether the callee is known or not.  A call of another module's function is
  such a call, since a module's functions have internal linkage and only its
  globals have symbols.  [Implementation](implementation.md#calls) calls every
  known function at its arity directly, and has the runtime's `apply1` to
  `apply4` for the other calls.
- **Decision trees.** A match compiles to a decision tree in the manner of
  Maranget, so each constructor and literal is tested once.  A constructor test
  is one `switch` on the constructor's position in its type, a test of small
  integers is one `switch` on the word, and other literals are compared one
  after another.  Each clause body is emitted once, and the tree branches to it.
  A clause whose guard fails goes on with the tree of the clauses after it.  The
  tree tests the first column that the first clause tests, without the
  heuristics that Maranget compares.
- **Groups.** A recursive group's functions share one environment, which also
  has a place for each of the group's other values that the functions use; the
  place is filled once the value is computed, as the interpreter's group cells
  are.  The resolver computes each value after every value it can reach through
  the group's functions, so no function reads a place before it is filled, and a
  closure or thunk that a function builds while a value is computed captures
  only values already computed.  Top-level definitions are LLVM globals, which
  the later groups of the module and the modules after it read, as the
  interpreter's table of globals lets them.
- **No syntax trees at run time.** Quotations and the primitives on trees abort
  with a message if a native program runs them; macros still run in the
  interpreter while compiling.
- **The runtime library and `clang` are found when a program is built.**
  [Implementation](implementation.md#runtime-library) has the driver embed the
  compiled runtime archive, so that `mlisp build` needs only `clang`, and lets
  the manifest or a flag name the `clang` to use.  `mlisp build` finds the
  runtime library next to `mlisp`, in the `lib` directory beside it, or where
  `MLISP_RUNTIME` says, and uses `clang` from the path unless `MLISP_CLANG`
  names another; the Nix package installs the library in its `lib` directory
  and sets `MLISP_CLANG`.  It links with `clang -lm -lpthread -ldl`, for the
  GNU/Linux and macOS targets that
  [implementation](implementation.md#symbols-and-separate-compilation) names.
  The native tests run on AArch64 GNU/Linux and AArch64 Darwin as well as on
  x86-64 GNU/Linux, and nothing records a run on x86-64 Darwin (see
  [testing](#testing)).

### Kernel model

- **No `cargo xtask model`.** The flake check and the script take its place, and
  there is no `xtask` crate.
- **Laziness that the generator leaves out.** The generator's types cannot say
  that a function value takes a lazy parameter, so a function with lazy
  parameters is never passed as an argument or stored in a record, and a call of
  one always gives it every lazy argument that is left.
- **Untyped terms for evaluation.** The evaluator reads the expanded terms
  before resolution and typing, as
  [implementation](implementation.md#kernel-model-in-lean) plans for L1; only
  the certificate check reads the typed terms.
- **Floats.** `Model/Floats.lean` reads a float literal as the nearest
  binary64 value, ties to even, and the evaluator computes the float primitives
  with Lean's `Float`, as the design has it.  Lean's library rounds and prints
  otherwise than Rust's, so the module computes from a float's bits with
  integers of arbitrary precision what the interpreter gets from Rust and
  malachite: the conversions from and to integers, the IEEE 754 total order of
  `%compare`, and the literal notation of `%show` and `%float.toString`, Rust's
  shortest decimal that reads back to the float, by the algorithm of Steele and
  White as Rust's `flt2dec` runs it, in positional notation from `0.0001` to
  `10 ^ 16` and in scientific notation outside, always with a point.  The
  notation was compared with Rust's on 335,000 floats, every subnormal and
  normal exponent and the neighbors of powers of ten among them, and the reading
  of literals on 100,000, the exact midpoints between floats among them; they
  agree on every one.  Lean identifies all NaNs, so the model has one NaN, whose
  sign bit is clear, as the default NaN of AArch64 is: on x86-64 the model shows
  a NaN that is a constructor's field without parentheses and orders it after
  every other float, where the interpreter does neither (see
  [types and evaluation](#types-and-evaluation)).  `tests/kernel/floats.mlisp`
  shows a NaN only where its sign does not show, and
  `truncate-infinity.mlisp` aborts on the integer part of an infinity, with the
  same message in all three.  Generated programs compute with floats too, and
  keep a NaN out of constructors' fields and `%compare`.
- **Eager `%lazy` parameters.** The untyped terms that `mlisp expand` prints
  come before the type checker's `Lazy` elaboration, so a `%lazy` parameter is
  evaluated eagerly there; the evaluator has `delay` and `force` for the typed
  terms that erase to it.
- **Partial helpers.** The evaluator is total by its fuel, and matching and
  comparison are total by structural recursion.  The reader, the conversion to
  terms and printing are `partial` definitions, which proofs cannot unfold; they
  terminate on the finite input they are given.
- **What the typed core leaves out.** The core has no or-patterns whose
  alternatives bind names, no quotations of blocks of bindings and no recursive
  groups with values that are not functions.  Certificate checking skips a
  module that uses one of them, with the reason, and no module of the corpus
  does.

### Testing

- **Golden files by program, not by stage.**
  [Implementation](implementation.md#testing) gives each stage of the compiler a
  directory of golden tests under `tests/golden/`, one snapshot per input file.
  There is no such directory.  `insta` snapshots hold the output, diagnostics
  and schemes of the programs under `tests/`, the decision trees of a few
  matches in `crates/lowering`, and the IR and the typed terms of a few small
  programs in `crates/driver`.
- **Property tests of every rule.** The design generates shared forms from the
  pieces of every syntax rule of both layers and reads them back, and M4 asks
  for 10,000 cases per rule.  `crates/driver/src/tests/properties.rs` generates
  random well-typed programs around each of 54 rules, written in either layer,
  and converts each to the other surface, back and to the other surface again,
  as [surface conversion](#surface-conversion-and-formatting) describes.  The
  rules are the operators of the operator table, the Lisp layer's variadic `+`,
  `*`, `⧺`, `and` and `or`, `if` and `cond`, local bindings of one name and of
  several, lambdas of one parameter and of several, pairs, lists and `∷`,
  records, record updates and punned fields, guarded clauses, `match` of
  integers with or-patterns, of pairs, of lists with list and cons patterns and
  of options, `▷`, `∘` and `⨾`, annotations with function, pair, list and alias
  types, floats in a local open, strings with escapes, quotations with `unquote`
  and `unquoteSplice` in both spellings of the Lisp layer, definitions by
  clauses with guards, signatures, data types, type aliases, operators of each
  of the five fixities at levels 0 to 10, macros with a context and remaining
  arguments, syntax rules of one and two holes and their uses, and `alias`,
  `hide` and `open`.  A rule that one layer lacks is written there as the forms
  it means, as `cond` is written as an `if` chain.  A rule's template is made of
  applications of names, since a conversion writes it as a quoted tree, and uses
  each hole, since the printers read a use back from where its holes are.  For
  the 8 rules whose forms the other surface cannot write, as
  [surface conversion](#surface-conversion-and-formatting) lists them, the test
  checks that conversion is refused with `unconvertible`: token rules, syntax
  rules with a level, annotated patterns, record types, anonymous functions of
  several clauses and several parameters, and quoted binding lines in the
  standard layer, and as-patterns and quoted parts of operators in the Lisp
  layer.  `PROPTEST_CASES` sets the number of programs for each rule and layer,
  16 by default.  On 2026-12-04 an optimized build on the development machine
  ran 10,000 for each rule and layer, 1,080,000 programs, and 10,000 for each
  refused rule, in 55 minutes on 10 threads and at most 1.5 GB, without a
  failure.  That reading any text gives it back from its tokens is checked by
  the fuzz targets instead, and on every file under `tests/` that expands by
  `expansions.rs` (see [tests](#tests)).
- **No continuous integration.** The milestones, and
  [implementation](implementation.md#calls) for native tail calls on every
  target, assume continuous integration, which the repository does not have.
  `nix flake check` runs the tests when someone runs it: on the development
  machine, an x86-64 GNU/Linux one, and on GitHub-hosted runners for AArch64
  GNU/Linux (`ubuntu-24.04-arm`) and AArch64 Darwin (`macos-latest`), in a
  runner sandbox that the project owner keeps outside this repository, with the
  results of its runs.  The check builds with optimizations and runs the native
  tests, so `even-odd.mlisp` makes its ten million tail calls natively, and a
  hundred million in `native.rs`, on x86-64 and on AArch64.  No runner builds
  for x86-64 Darwin, the fourth of the targets that
  [implementation](implementation.md#symbols-and-separate-compilation) names.
  Long fuzzing runs on a runner of its own.

## Not started

- Effects.
- The type members of [types](types.md#version-1): record types that declare
  types, signatures as record types, and sealing, which
  [modules](modules.md#a-complete-example) uses to hide the representation of a
  queue.
- Dependencies between packages: the `library` key and the `[dependencies]`
  table of [modules](modules.md#the-manifest), and the Git dependencies that
  [implementation](implementation.md#driver-and-the-mlisp-tool) checks out under
  `build/dependencies/` (see [manifest](#manifest)).
- A language server that reads and checks only what an edit changes, which
  [open questions](open-questions.md#language-server) asks about (see
  [language server](#language-server)).
