mlisp.toml(5) "mlisp" "File Formats Manual"

; SPDX-FileCopyrightText: 2026 Yiyu Zhou <yiyu@yiyuzhou.io>
; SPDX-License-Identifier: GPL-3.0-or-later

# NAME

mlisp.toml - manifest of a Meta Lisp package

# SYNOPSIS

_mlisp.toml_

# DESCRIPTION

A Meta Lisp package is a directory with a manifest, _mlisp.toml_, at its root.
The manifest names the package, picks the prelude that every file of the
package starts in, lists the directories that imports are looked up in, and
names the program that *mlisp run* runs.
The language has no pragmas: only the prelude and the source directories change
what a program means, and the other settings limit the work of macros or choose
how *mlisp format* writes.

*mlisp*(1) looks for the manifest in the directory of the first file that a
command is given, or in the current directory when it is given none, then in
each directory above, and reads the first that it finds.
The directory that holds the manifest is the root of the package.
Paths in the manifest are relative to the root, and the cache of compiled
modules is kept in _build/_ under it.
The cache records the prelude, the source directories and the expansion limits,
so a change to one of them compiles every module of the package again.
A file outside any package compiles as if under an empty manifest, with the
directory where the search began as its root.

The manifest is a TOML document of the tables below, each of them optional, as
is every key in them.
A key or table that this page does not list, and a value of the wrong type, are
errors, which point into the manifest and end *mlisp* with exit status 3.

# PACKAGE

The *[package]* table describes the package.

*name* = _string_
	Name of the package, which the symbols of its native code start with.
	A package without a name is called *program* there.

*version* = _string_
	Version of the package, such as *"1.2.0"*.
	It is read, but nothing uses it yet.

*prelude* = _string_
	Prelude that every file of the package starts in, which is one of:

	*"standard"*
		The standard prelude, with the notation of the standard surface, in
		the manner of ML and Haskell.
		This is the default.

	*"lisp"*
		The standard prelude, with the notation of the Lisp surface, which is
		made of s-expressions.

	*"none"*
		The primitives of the kernel alone, without any notation.

	_path_
		The record of a prelude file of the package's own, such as
		*"library/prelude.mlisp"*.
		That file, and every file of the package that it imports, starts with
		the primitives of the kernel alone.

	*mlisp format* writes the surface that the prelude reads, so it needs
	*"standard"* or *"lisp"*.
	A *prelude* key at the top level of the manifest, outside any table, is
	read as well, and takes precedence over this one.

*source-directories* = _array of strings_
	Directories that an import path is looked up in, in order, when the path
	starts with neither *./* nor *../* and names no module of the bundled
	library, such as *unicode*.
	The default is *[".", "source"]*.

*main* = _string_
	File that *mlisp run* runs when it is given none, such as
	*"source/main.mlisp"*.
	Without it, *mlisp run* has to be given a file.

# EXPANSION

The *[expansion]* table limits the work of macros, so that a runaway macro
stops with an error.
Both limits count work rather than time, so a program that exceeds one fails
the same way on every machine.

*depth-limit* = _integer_
	The deepest chain of nested macro expansions, 1000 by default.
	A limit of *0* turns it off.

*step-limit* = _integer_
	The most steps of the evaluator that one run of a macro may take,
	100000000 by default.
	A limit of *0* turns it off.

# FORMAT

The *[format]* table chooses how *mlisp format* writes what it can write in
more than one way.

*unicode-symbols* = _boolean_
	Whether *mlisp format* writes the main Unicode spelling of a symbol that is
	written with an ASCII shorthand, such as *≤* for *<=* and *→* for *->*.
	The default is *true*, and *false* keeps the shorthands as they are
	written.

# EXAMPLES

A package of the standard surface whose program is _source/main.mlisp_:

```
[package]
name = "scores"
version = "0.1.0"
main = "source/main.mlisp"
```

A package of the Lisp surface whose macros may run as long as they need, and
whose formatted files keep the ASCII shorthands:

```
[package]
name = "parser"
version = "0.1.0"
prelude = "lisp"

[expansion]
step-limit = 0

[format]
unicode-symbols = false
```

# BUGS

The design of Meta Lisp also gives a package a *library* key and a
*[dependencies]* table, and lets *prelude* be a list of preludes or the name of
a dependency, none of which *mlisp* reads yet.
It refuses the key and the table as unknown and a list as a value of the wrong
type, and takes the name of a dependency for a path.

# SEE ALSO

*mlisp*(1)

TOML
	https://toml.io/
