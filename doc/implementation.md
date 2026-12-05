<!--
SPDX-FileCopyrightText: 2026 Yiyu Zhou <yiyu@yiyuzhou.io>

SPDX-License-Identifier: GPL-3.0-or-later
-->

# Implementation

Meta Lisp is built as one Cargo workspace that holds a compiler, an interpreter
and a native code generator.  The compiler reads a module, expands it to kernel
terms, checks it and lowers it.  The interpreter evaluates lowered code, which
is how macros run at compile time and how `mlisp run` works.  The code generator
turns the same lowered code into LLVM IR for native executables.  A Lean model
of the kernel, outside the critical path, specifies the core calculus and checks
the compiler's output.  The language is specified in [kernel](kernel.md),
[notation](notation.md), [types](types.md), [modules](modules.md),
[macros](macros.md), [surfaces](surfaces.md) and [prelude](prelude.md), and the
compiler adds no language rules of its own.

Two constraints from [goals](goals.md) shape every stage.  The compiler may
contain no keyword, operator or precedence, so the reader, the parser and the
expander work from tables that the prelude fills in while it is compiled.
Notation scope is forward-only, so the compiler reads a file in a single pass
even though the meaning of each token depends on the lines before it.

## Architecture overview

| Stage | Crate | Consumes | Produces |
|---|---|---|---|
| Load | `command-line` | Project directory | `Manifest`, and source text and cache files through the `Sources` and `Cache` traits |
| Read | `reader` | `SourceText`, `TokenRules` | Tokens with trivia, layout events |
| Parse notation | `notation` | Tokens, `NotationScope` | `ConcreteTree`, `Syntax` shared forms |
| Expand | `expander` | `Syntax`, `BindingTable` | Kernel `Expression` and `BindingFragment` values |
| Resolve | `resolver` | Kernel terms | `ResolvedModule` |
| Infer types | `types` | `ResolvedModule`, imported `ModuleInterface` values | `TypedModule` |
| Check patterns | `patterns` | `TypedModule` | One `DecisionTree` per lambda, diagnostics |
| Lower | `lowering` | `TypedModule`, decision trees | `LoweredModule` |
| Evaluate | `evaluator` | `LoweredModule` | `Value` or `Abort` |
| Generate code | `code-generation` | `LoweredModule` | LLVM IR text, one `.ll` file per module |
| Link | `command-line` | `.ll` files, runtime library | Native executable, through `clang` |
| Save | `command-line` | What a `Session` produced | Cache files, formatted files, objects and executables, standard output |

Reading, parsing and expansion run one line at a time.  After each binding line
the driver computes the notation scope for the next line, because that scope
decides how the next line is lexed and parsed
([reading interleaved with name resolution](#reading-interleaved-with-name-resolution)
has the details).  From the resolver on, each stage works on a whole module.
Every stage is a function from immutable inputs to an immutable output and a
list of diagnostics.  The `command-line` and `language-server` crates read
files, and only `command-line` writes them.

```text
 mlisp.toml, .mlisp sources, cached interfaces
   |  Sources and Cache, read when a command or an import names a file
   v
 Session
   |  driver: prelude first, then each module when an import names it
   v
 SourceText  <--------------------------------------------+
   |  reader: scoped lexer, layout events                  |
   v                                                       |  NotationScope
 Token stream with trivia                                  |  for the next
   |  notation parser: rule tables, mixfix Pratt           |  line, computed
   v                                                       |  by the driver
 ConcreteTree and Syntax shared forms                      |  through
   |  expander: templates, macros, hygiene                 |  NotationResolver
   v                                                       |
 Kernel Expression and BindingFragment values  ------------+
   |  resolver: scopes, constructors, clauses, recursive groups
   v
 ResolvedModule
   |  types, then patterns
   v
 TypedModule and one DecisionTree per lambda
   |  lowering: decision trees, thunks, closure conversion
   v
 LoweredModule
   |                                            |
   |  evaluator: abstract machine with proper   |  code generation: LLVM IR text
   |  tail calls (macros, mlisp run)            |  (mlisp build)
   v                                            v
 Value or Abort                               .ll files
   |  command-line (the only writes)            |  command-line runs clang with
   v                                            v  the runtime library
 Standard output, cache files,                Native executable
 formatted files
```

## Cargo workspace layout

```text
Cargo.toml     workspace manifest and shared lint settings
crates/        one directory per crate below, named without the meta-lisp- prefix
library/       standard/, lisp/ and unicode/ prelude sources
tests/         Meta Lisp programs that the milestones name
fuzz/          cargo-fuzz targets
model/         Lean 4 model of the kernel, a Lake project
flake.nix      Nix flake: the package, the checks, fuzzing and a development shell
flake/         modules of the flake
doc/           language and implementation documents
```

| Crate | Responsibility | Depends on |
|---|---|---|
| `diagnostics` | `SourceText`, `Span`, line index, `Diagnostic` values and their rendering to text | None |
| `tree` | Token kinds, the green and red concrete tree, `Syntax`, trivia, origins, scopes, `BindingTable` | `diagnostics` |
| `reader` | `TokenRules`, the scoped lexer, layout events | `diagnostics`, `tree` |
| `notation` | Syntax rules, fixity, `NotationScope`, the mixfix parser, template instantiation, the `NotationResolver` trait | `diagnostics`, `tree`, `reader` |
| `kernel` | Kernel term types, kernel form shapes, printing kernel terms as s-expressions | `diagnostics`, `tree`, `notation` |
| `expander` | Block structure, template and macro expansion, hygiene, the `ModuleLoader` and `MacroRunner` traits | `diagnostics`, `tree`, `notation`, `kernel` |
| `resolver` | Name resolution, constructor or variable, clause merging, recursive groups, duplicate checks | `diagnostics`, `tree`, `kernel` |
| `types` | Inference, rows, equality constraints, `Lazy` elaboration | `diagnostics`, `kernel`, `resolver` |
| `patterns` | Exhaustiveness, redundancy, decision trees | `diagnostics`, `kernel`, `resolver`, `types` |
| `lowering` | Thunks, closure conversion, group environments, the `LoweredModule` format | `kernel`, `resolver`, `types`, `patterns` |
| `evaluator` | Abstract machine, values, primitives, aborts | `diagnostics`, `tree`, `lowering` |
| `code-generation` | LLVM IR printing: value layout, calls, decision trees, reference counting operations, symbols | `diagnostics`, `lowering` |
| `runtime` | Static library linked into native programs: allocation, reference counting, bignums, strings, thunks, generic application, printing, aborts | None; built as a `staticlib` |
| `printer` | Document algebra, derived printers, formatter, surface converter | `diagnostics`, `tree`, `notation` |
| `driver` | Manifest, `Session`, module graph, interface cache, native programs, the trait implementations | Every crate above |
| `command-line` | Argument parsing, the file system boundary, exit status; builds the binary `mlisp` | `driver`, `diagnostics`, `language-server` |
| `generator` | Random well-typed kernel programs, as a `proptest` strategy and the `generate-kernel-programs` binary, for differential tests | None |
| `language-server` | The Language Server Protocol over two streams: diagnostics, formatting, hover, definitions, semantic tokens, document symbols and completion for open documents | `driver`, `diagnostics`, `reader`, `expander`, `kernel`, `resolver`, `tree`, `types` |

Package names carry a `meta-lisp-` prefix so they stay unambiguous on crates.io.
The binary crate is `command-line`, because `cli` would be an abbreviation.
Repository tasks, such as the checks, fuzzing and updating the lock files, are
outputs of the Nix flake rather than a Cargo crate.

Three traits break what would otherwise be cycles.  The parser needs the effect
of each binding line on notation, which needs the expander and the module graph,
so `notation` defines `NotationResolver` and the driver implements it.  The
expander needs compiled imports and runs macros in the evaluator, so `expander`
defines `ModuleLoader` and `MacroRunner`, and the driver implements both with
`evaluator` and its own cache.

External crates: `num-bigint`, `num-integer` and `num-traits` for integers,
`ena` for union-find, `imbl` for persistent maps, `text-size` for offsets,
`serde` with `postcard` and `toml`, `blake3` for cache keys, `strsim` for
spelling suggestions, and `clap` for arguments.  Tests add `insta`, `proptest`,
`libfuzzer-sys`, `pulldown-cmark`, `syn` and `criterion`.

`library/standard/` holds the `Standard` value layer and the `Standard.Notation`
layer, `library/lisp/` holds `Lisp.Notation`, and `library/unicode/` holds the
optional `Unicode` module; [prelude](prelude.md) decides how each directory
splits into files.  The driver embeds `library/` in the binary through a table
of `include_str!` entries, so `mlisp` needs no installed library.
`prelude = "<path>"` in the manifest reads one from disk.

## Reader

The reader turns text into tokens.  It knows the kernel's lexical rules, and
every other lexical rule arrives in a `TokenRules` value taken from the current
notation scope.

### Token rules and the lexer

`TokenRules` holds what `%token` bindings declare: comment markers, delimiters,
bracket pairs and token aliases.  It is immutable, and adding a rule returns a
new value, so the rules of every open scope stay alive side by side behind `Rc`.

The lexer is one pure function, `next_token(text, offset, rules) -> Token`:

1. Spaces and newlines are trivia.  A tab in indentation produces an error
   token, and lexing continues after it.
2. `(` and `)` are single tokens under every rule set.
3. `"` starts a string literal with the escapes `\"`, `\\`, `\n`, `\t` and
   `\u{...}`.  An unterminated string is an error token that ends at the end of
   its line.
4. A digit starts a number literal: the longest decimal integer, extended to a
   float when a point is followed by a digit, with an optional exponent.
   Numbers are lexed before delimiters, so `3.14` stays one token when `.` is a
   delimiter.  A number followed directly by name characters, such as `12abc`,
   is an error token.
5. A comment marker at the start of a token begins a comment that runs to the
   end of the line.  Inside a name, such as `x--y`, the marker is part of the
   name.
6. The longest declared delimiter or bracket spelling at the offset is one
   token.
7. Anything else is a name: the maximal run of characters up to whitespace, a
   paren, `"`, or the start of a delimiter or bracket.  A name whose text is the
   source of a token alias takes the alias target as its spelling, so `λ` parses
   as `lambda` while the concrete tree keeps `λ`.

A `Token` records its kind, its `TextRange` and its spelling.  The lexer keeps
no state between calls.  The parser buffers tokens lexed with the current rules
and drops the unread part of the buffer at each scope change.

### Layout events

A `LayoutCursor` wraps the lexer and turns line structure into three virtual
tokens: `LineBreak` between sibling lines, `GroupStart` before a line indented
more than the line above it, and `GroupEnd` when indentation returns to an
enclosing level.  All lines of a group share the indentation of its first line,
and a line whose indentation falls between two open levels is an error.  Inside
parens and brackets the cursor emits nothing, and newlines are trivia.  Blank
lines and comment-only lines emit nothing either.

At a newline outside parens and brackets, the cursor looks past blank and
comment-only lines to the next line with content and compares its indentation
with the stack of open levels.  It classifies comment-only lines with the rules
in effect at the start of the line it is ending.  So the line right after a
binding that changes the comment marker is classified with the old marker, and
trivia lines between the end of a nested block and the next outer line are
classified with the nested block's rules, since the reader has not left that
block yet.  Both follow from the rule that scope changes only at points the
reader has already passed.

The parser decides how a group is read.  A hole of category `block` or
`bindings` that begins at `GroupStart` reads the group one line at a time, as a
block or as a list of bindings.  Anywhere else the group continues the line
above it: a `LineBreak` inside it is whitespace, and its `GroupEnd` closes every
hole opened inside the group.  The clause lines below continue the line
`area shape = match shape`, and each `|` starts a new repetition of the clause
rule:

<!-- example: skip -->
```haskell
area shape = match shape
  | Square side ⇒ side * side
  | Rectangle width height ⇒ width * height
```

A `where` group works the same way: the expression before `where` continues into
the group, the `where` rule ends it, and the rule's `bindings` hole reads the
nested group that follows.

### Why one pass is enough

The tokens at an offset depend only on the `TokenRules` in effect there, and the
parse of a line depends only on the `NotationScope` in effect there.  Both are
fixed by earlier text: a `syntax`, fixity, `%token` or `open` binding takes
effect after its line, and a local open `Module.( ... )` takes effect after its
`(`.  Value bindings are mutually recursive, but no value binding changes
notation, so nothing later in a file can change how an earlier line reads.  One
left-to-right pass therefore lexes and parses every token once, with no fixpoint
iteration.

Apart from the indentation lookahead above, the parser's lookahead never crosses
a scope change point.  A line is complete before the next line's tokens are
needed, and the token after `Module.` is `(`, which lexes the same under every
rule set, so the parser commits to the local open before it lexes the group's
contents with the module's rules.  Comment syntax can therefore change in the
middle of a file, and comments may contain parens, because the lexer knows which
comment marker applies before it reaches a comment.

## Lossless tree

The parser builds two trees from the same tokens.  The concrete tree records the
text exactly.  The shared form tree records meaning in the one tree type every
surface shares, and it carries comments and blank lines with it.

### Concrete tree

The concrete tree is a green and red tree in the style of rust-analyzer's rowan.
Green nodes are immutable and shared through `Rc`; each holds a `NodeKind`, its
text length and its children, and each green token holds a `TokenKind` and its
text.  Red nodes (`ConcreteNode`) are created on demand during a walk and add a
parent pointer and an absolute offset.  Trivia are ordinary tokens in the green
tree, as in rowan, so the leaves of a file's tree concatenate to the file byte
for byte, including text that failed to parse.

Node kinds name what the reader and parser found: `Line`, `Block`,
`Parenthesized`, `Bracketed`, `Rule(RuleReference)` for a node built by a syntax
rule or a mixfix operator, `Hole(Category)` and `Error`.  A `RuleReference` is
the defining module and the rule's index in that module.

The tree is a custom implementation.  The rowan and cstree crates identify node
kinds by a small integer fixed when the compiler is built, and here every syntax
rule in every loaded module is a node kind, so the set grows as modules load.
The parts of rowan this compiler needs (green nodes, red cursors, text ranges
from `text-size`) come to a few hundred lines without `unsafe`.  They keep
rowan's shape, so a later incremental reparser for the language server can
follow rust-analyzer's design.

### Shared form tree

The shared form tree is made of `Syntax` values, the same values procedural
macros receive.  A form such as `define`, `lambda` or an application is a group
whose first element names it, as in Lisp.  The notation parser builds the tree
by instantiating each rule's template on the rule's hole contents.

```rust
/// Node of the shared form tree and the Rust form of the Meta Lisp `Syntax` type.  Programs
/// see the shape; the properties are hidden from them.
#[derive(Clone, Debug)]
pub struct Syntax {
    pub shape: SyntaxShape,
    pub properties: Rc<SyntaxProperties>,
}

#[derive(Clone, Debug)]
pub enum SyntaxShape {
    Name(Symbol),
    IntegerLiteral(Rc<BigInt>),
    FloatLiteral(f64),
    TextLiteral(Rc<str>),
    Group(Rc<[Syntax]>),
}

#[derive(Clone, Debug)]
pub struct SyntaxProperties {
    pub origin: Origin,
    pub scopes: ScopeSet,
    pub leading_trivia: Rc<[Trivia]>,
    pub trailing_trivia: Rc<[Trivia]>,
    // Surface and mixfix setting of the scope the node was read in
    pub surface: SurfaceReference,
    pub mixfix: MixfixSetting,
}
```

Each comment and each run of blank lines attaches to exactly one node:

- A comment on a line of its own is leading trivia of the outermost node that
  starts at the next token, so a comment above a definition belongs to the whole
  binding.
- A comment after code on the same line is trailing trivia of the outermost node
  that ends at the last token before it.
- A comment before a literal token that has no node of its own (such as `else`)
  attaches to the node of the hole after the literal, or to the node before it
  when the literal ends the rule.
- A comment at the end of a block is trailing trivia of the block's last line.
- Blank lines are a count in the leading trivia of the node after them.

`Symbol` wraps an `Rc<str>` in version 1, which keeps symbols free of global
state; interning can come later behind the same type.

### Spans through expansion

Every `Syntax` node and every kernel term has an `Origin`, which is either
`Source(Span)` or `Expansion(Rc<ExpansionStep>)`.  An `ExpansionStep` holds the
call site (itself an `Origin`), the rule or macro that expanded, and the span of
the template node or macro definition.  Hole contents keep the origin they were
read with, and nodes that come from a template or a macro's result get an
`Expansion` origin.  A nested expansion's call site is itself an expansion, so
the chain always ends at source text, and a diagnostic about an introduced term
can report the outermost source span and list the chain as notes.

## Notation parser

### Scoped rule tables

A `NotationScope` holds `TokenRules`, one `RuleTable` per category, the fixity
of each spelling, the mixfix setting and the provenance of every rule.  It is a
persistent value built from `imbl` maps, so a binding line produces a new scope
that shares almost all its structure with the old one, and leaving a block
restores the outer scope by dropping the inner value.

A `RuleTable` indexes its rules two ways.  Rules that start with a literal token
are keyed by its spelling: `{`, `[`, `type`, `open`, `infix`, or `if` for the
mixfix name `if_then_else_`.  Rules that start with a hole are keyed by the
first literal after their leading holes: `.` for projection and local open,
`where`, `⇒` for the lambda, `+` for `_+_`, and `=` or `:` for binding rules.
A rule must contain at least one literal token, since a rule made only of holes
has no key.

Rules that share a key are merged into a trie over their pieces, so a shared
prefix is read once and the parser branches where the rules differ.  Repetitions
`(...)+`, `(...)*`, `(...)?` and `separated(category, ",")` compile to loops in
the trie, and an alternation `("lambda" | "λ")` compiles to parallel edges.
Where two rules diverge only at holes of different categories, the parser tries
them in definition order over the buffered tokens of the current paren or
bracket group and keeps the longest parse.  Two rules that could only be told
apart after reading a whole layout group conflict, and the conflict is reported
when the second rule enters scope.

Each mixfix name with a fixity becomes a rule. `_+_` at `infix left 6` is keyed
on `+` with a leading hole, and `if_then_else_` at `prefix 0` is keyed on `if`,
with closed inner holes and a last hole open at level 0.  The parser learns an
operator's parts from the fixity declarations and mixfix bindings it has already
read.  In a scope with `%mixfix off` no operator rules are built, and operator
parts read as ordinary names.

### Mixfix Pratt parsing

`parse(category, minimum)` follows Pratt's loop, extended for mixfix operators
as Danielsson and Norell describe in "Parsing Mixfix Operators":

1. Read a prefix: a rule keyed on the current token, or an atom (name, literal,
   paren group, bracket group).
2. In `expression` and `pattern` with mixfix on, collect further atoms as an
   application, which binds tighter than every operator.  Rules placed above
   application, such as projection, apply to each atom before it joins, so
   `f record.field` reads as `f (record.field)`.  [Notation](notation.md)
   defines how a rule is placed there; the parser uses only the order.
3. While the next token keys a hole-leading rule whose level is above `minimum`,
   apply it with the result so far as its leading hole.

A closed hole, between two literal parts, is parsed with the lowest minimum and
ends at the next literal part.  An open hole at the end of a rule is parsed at
the rule's level, adjusted by its associativity, so the last hole of
`if_then_else_` accepts another `if` and `else if` needs no special case.  When
the loop meets an operator at the level of the operator that built its left
operand, it continues only if both are left-associative.  A non-associative
operator there (`a == b == c`), or a mix of left and right associativity at one
level, is a parse error that names both operators and their fixity declarations.

Levels are compared through `Precedence::compare`, which returns an
`Option<Ordering>`.  Numeric levels compare as integers.  If relative fixity
declarations are adopted ([open questions](open-questions.md)), the same
function becomes reachability in a precedence graph, and an incomparable pair
becomes a parse error that asks for parentheses.

### Contextual literals

The parser keeps a terminator set: the literal tokens that the enclosing rules
in progress expect next.  A name token whose spelling is in the set ends the
current hole, which is how a literal part wins over a same-spelled name inside a
rule's parse.  Entering a paren group starts an empty set, so `(then)` inside an
`if` is a name, and outside any rule `then = 3` is an ordinary binding.

### Cover grammar

The lambda `patterns:pattern+ "⇒" body:expression` and the binding rules keyed
on `=` begin with pattern holes, and the parser cannot know it is reading
patterns until it reaches the literal.  It parses the left side as an expression
and converts it there, as JavaScript parsers do for arrow functions.  The `⇒`
rule has the lowest left binding power, so its left operand reaches back to the
start of the enclosing group or hole.  The conversion keeps names, `_`, literals
and parenthesized parts, splits an application into a sequence of patterns,
keeps operator applications as operator patterns (`x ∷ rest`), and rejects
anything else with an error that names the rule.  The left side's concrete nodes
are re-tagged as pattern holes.  Leading holes of category `pattern` or `name`
are read through this conversion, and a rule whose leading hole has any other
category that differs from the rule's own is rejected when it is defined.

A line in a block is parsed the same way, with a terminator set holding the
literals that key hole-leading binding rules (`=` and `:` in the standard
surface).  If the line's first token keys a literal-leading binding rule
(`type`, `open`, `infix`), that rule reads the line.  Otherwise the parser reads
a cover expression, and if a binding rule's literal follows, the line is a
binding.  A line that matches no binding rule is an expression, which only the
last line of a block may be.

Juxtaposed patterns are ambiguous before resolution: `| Circle radius ⇒` is one
pattern and `x y ⇒` is two, and only scope says which names are constructors.
The parser produces a flat sequence, and the resolver groups it.  The standard
surface's definition and destructuring rules are both keyed on `=` and match the
same tokens; [prelude](prelude.md) chooses by whether the head of the left side
is a constructor in scope.  The parser keeps the cover expression, the expander
makes the choice with the binding table as it stands at the line, and the
end-of-block check in
[reading interleaved with name resolution](#reading-interleaved-with-name-resolution)
confirms it.

### Error recovery

- A line that fails to parse becomes an error node up to the next `LineBreak` or
  `GroupEnd` at its depth, and the next line is read in the same scope.
- A failure inside a paren or bracket group turns the group into an error node,
  and parsing resumes after its closing token.
- When a hole ends at a literal that a rule further out expects, the inner rules
  close with error nodes for their missing pieces, so one missing `else`
  produces one message.
- Newlines inside parens are whitespace, so a missing `)` swallows the rest of
  the file.  The diagnostic points at the opening paren and suggests the first
  later line indented no deeper than the line where it opened.
- When a failed line starts with the key of a notation-defining rule (`infix`,
  `syntax`), later parse errors in the block carry a note that points to it.

Error nodes expand to an error expression that type checking accepts at any
type, so later stages report their own errors without cascades.

### Diagnostics that name rules

Every rule carries a `RuleProvenance`: the module and span of its definition,
and the span of the line that brought it into scope (an `open`, the manifest's
prelude, or a local open).  A parse error names the rule by spelling, category
and level, and gives both locations:

```text
parse

  error: _==_ cannot be chained without parentheses
   ╭─[source/compare.mlisp:4:15]
 3 │
 4 │ same = a == b == c
   ·               ─┬
   ·                ╰── _==_ is non-associative (infix 4). It is declared in Standard.Notation at library/standard/syntax.mlisp, line 61, and is in scope through the prelude.
   ╰────
  help: write (a == b) == c or a == (b == c).
```

## Reading interleaved with name resolution

Parsing depends on scope.  The tree for `a + b * c` depends on the fixities of
`_+_` and `_*_`, `then = 3` is a binding because no `if` rule is in progress,
`Lisp.Notation.( ... )` turns mixfix parsing off and changes the comment marker,
and an imported module can add a rule that changes how `[1, 2]` reads.  All of
these come from bindings, so the driver feeds each binding line's effect back
into the parser before the next line is read.  For one module:

1. The driver loads the manifest's prelude modules, compiling them first when
   their cached interfaces are stale, and builds the starting `NotationScope`
   and `BindingTable` from their interfaces.  Prelude modules start from the
   kernel scope, and so does a user's file under `prelude = "none"`.
2. The parser reads one line and produces its concrete node and its shared form.
3. The expander expands the shared form until its kernel binding fragments are
   known.
4. The parser calls `NotationResolver::advance(scope, fragments)` for the scope
   after the line.  `%syntax`, `%fixity`, `%token`, `%alias`, `%hide` and
   `%mixfix` change the scope directly.  For `%open module` the driver evaluates
   `module` as a static module expression, makes sure that module is compiled,
   and merges its exported names and notations (only the listed names for
   `open M only ...`), warning when a fixity differs from one already in scope.
5. Steps 2 to 4 repeat for every line.  A nested block runs the same loop inside
   step 2 with its own scope, which is dropped at the block's `GroupEnd`.
6. When a recursive group's last line has been read, the expander expands the
   expression positions of the group, so a macro call there sees every binding
   of the group, as [macros](macros.md) requires.  After the last line, the
   module's kernel terms go to the resolver.

Version 1 accepts these static module expressions: a name that resolves to the
kernel form `%import` applied to a string literal, a name bound on an earlier
line to a static module expression, and a projection of a module-valued export
of a static module.  Anything else after `open` or before `.(` is an error
explaining that first-class modules come later.  An import path must be a
literal string, because the compiler reads the imported module before the rest
of the file.

Imports are discovered while reading.  When step 3 meets `%import "path"`, the
driver compiles that module, depth-first, before the next line is read.  It
keeps the stack of modules being read; importing a module already on the stack
is a cycle, and the error lists each module in the cycle with its import line.
An interface is complete only after its module's last line is checked, so an
importer always sees the imported types and notations whole.

On a binding line the expander decides whether a group's head is a form or a
macro while the block is still being read, yet a value binding later in the
block is in scope for earlier lines.  At the end of each block the resolver
checks every such head, and if the finished binding table resolves it to a
binding of the block, reports an error naming both lines.  The same check
confirms each choice between a definition and a destructuring line, and it
enforces the phase rule for macros defined in the module itself.

## Expander

The expander turns shared forms into kernel terms: each binding line as soon as
it is read, and the expression positions of a recursive group once the group is
complete.  For a group it resolves the head name with the binding table.  A head
bound to a kernel form has its shape checked, and its parts are expanded in the
contexts the form defines: patterns in a `%clause`, types in `%annotate` and
`%signature`, binding fragments in `%let`.  A head bound to a template or a
procedural macro is expanded and the result examined again.  Any other group is
an application.

The expander also applies the block rule.  Each line becomes a `%let` whose body
is the rest of the block, and a run of consecutive definition lines becomes one
`%let` with several fragments, which the resolver treats as one recursive group.
Following [kernel](kernel.md#recursive-groups), only definition, signature and
data type lines extend the run; any other binding line (`open`, `hide`, `alias`,
fixity, `syntax`, token rules, macros) is a step of its own and ends it.  When a
file's last line is a binding, the expander adds a final body: the record of
every binding in the file.

### Template rules

A template rule pairs its pieces with a template.  Instantiation substitutes the
hole matches into the template and repeats template parts under a repetition
once per match, to the repetition's depth, as `syntax-rules` ellipses do.  It
adds a fresh introduction scope to every node that came from the template and
leaves hole contents alone.  The template was read in the module that defines
the rule, so its names already carry that module's scopes and resolve at the
definition site.

The same pieces and template are the rule's printer
([formatter and surface converter](#formatter-and-surface-converter)).  A
template that drops a hole or uses one twice cannot be matched in reverse, so
the rule is marked one-way and printers fall back for its nodes.

### Procedural macros

`%macro name expression` binds `name` to a macro of type `Syntax → Syntax`,
optionally with a `Context` argument.  Using a macro in the module that defines
it is an error.  At a use in another module the expander calls
`MacroRunner::run`, which the driver implements:

1. Initialize the defining module's lowered code in the evaluator, once per
   compiler run.
2. Add a fresh introduction scope to the argument, convert it to a `Value`,
   apply the macro and convert the result back to `Syntax`.
3. Flip the introduction scope on the result, so only nodes the macro introduced
   keep it.

A node the macro builds without `quote` gets the scopes of the macro's
definition site, so it resolves like a template name;
`Syntax.introduceAtUseSite` gives a node the call site's scopes instead.  Each
call runs under the step limit, and an abort or an exhausted limit becomes a
diagnostic at the call site that names the macro and its definition.  The
`Context` value is a read-only record built before the call with the fields
[macros](macros.md) lists.  Its answers come from the binding table, and its
name supply is seeded from the module path, the call's position and the
expansion chain, so they depend on source positions alone.

### Hygiene data structures

The model is Flatt's sets of scopes, as in Racket.

- `Scope` is a module index plus a serial number.  Serials come from a
  `ScopeSupply` value that is passed in and returned updated, so expansion is
  deterministic.  The module index keeps scopes from different modules apart
  when their interfaces are loaded together.
- `ScopeSet` is a sorted `Rc<[Scope]>`.  Adding, removing and flipping a scope
  return new sets, which stay small because their size follows nesting depth.
- `BindingTable` is a persistent map from `Symbol` to `(ScopeSet, Binding)`
  pairs, plus the sort of each binding: value, constructor with its arity, type,
  macro, kernel form or static module.
- Resolution collects the bindings whose scope set is a subset of the
  reference's and picks the one with the largest set.  No candidate is an
  unbound name; two largest candidates that are not subsets of each other are an
  ambiguity, which only macros can produce.

Each `%lambda` clause and each `%let` creates a scope for its body, and an
`open` creates one for the rest of its block.  A module's interface stores the
module-level part of its binding table, hidden names included, and an importer's
table is the union of the tables it loads, so a name introduced by an imported
template resolves in the defining module, even to a helper that module hides.

`CompilerOptions` carries the expansion limits from the manifest: the depth of
one expansion chain (default 1,000) and the evaluator steps of one transformer
run (default 100,000,000), as [macros](macros.md) defines them under the
manifest's `[expansion]` table.  Both count work, never time, and exceeding one
produces a diagnostic that lists the last steps of the expansion chain.

## Kernel terms

The expander's output is immutable, shared through `Rc`, and every node keeps
its `Origin`.

```rust
/// Kernel node together with the origin it was expanded from.
#[derive(Clone, Debug)]
pub struct Node<Kind> {
    pub kind: Rc<Kind>,
    pub origin: Origin,
}

pub type Expression = Node<ExpressionKind>;
pub type Pattern = Node<PatternKind>;
pub type Type = Node<TypeKind>;

/// Name as the expander leaves it.  The resolver maps it to a binding by comparing scope
/// sets.
#[derive(Clone, Debug)]
pub struct Identifier {
    pub symbol: Symbol,
    pub scopes: ScopeSet,
    pub origin: Origin,
}

#[derive(Clone, Debug)]
pub enum ExpressionKind {
    Variable(Identifier),
    Literal(Literal),
    Lambda(Rc<[Clause]>),
    // Curried in meaning, n-ary so that saturated calls stay cheap
    Application { function: Expression, arguments: Rc<[Expression]> },
    Let { bindings: Rc<[BindingFragment]>, body: Expression },
    Record(Rc<[FieldValue]>),
    Field { record: Expression, label: Label },
    Update { record: Expression, fields: Rc<[FieldValue]> },
    Annotate { expression: Expression, annotation: Type },
    Quote(Rc<QuoteTemplate>),
    Import(ModulePath),
    Primitive(Primitive),
    // Stands in for text that failed to read or expand
    Error,
}

#[derive(Clone, Debug)]
pub struct Clause {
    // Flat sequence; the resolver groups it by constructor arity
    pub patterns: Rc<[Pattern]>,
    pub guard: Option<Expression>,
    pub body: Expression,
}

#[derive(Clone, Debug)]
pub enum PatternKind {
    // Constructor or new variable, decided by the resolver
    Name(Identifier),
    Wildcard,
    Literal(Literal),
    Application { constructor: Identifier, arguments: Rc<[Pattern]> },
    As { name: Identifier, pattern: Pattern },
    Or(Rc<[Pattern]>),
}

#[derive(Clone, Debug)]
pub enum BindingFragment {
    Define { name: Identifier, expression: Expression },
    Signature { name: Identifier, signature: Type },
    Data { name: Identifier, parameters: Rc<[Identifier]>, constructors: Rc<[Constructor]> },
    Open { module: Expression },
    Alias { new_name: Identifier, existing_name: Identifier },
    Hide { names: Rc<[Identifier]> },
    Macro { name: Identifier, expression: Expression },
    // Syntax, fixity, token and mixfix bindings, already applied while reading
    Notation(Rc<NotationBinding>),
}

#[derive(Clone, Debug)]
pub enum TypeKind {
    // Type constructor or type variable, decided by the resolver
    Name(Identifier),
    Application { function: Type, arguments: Rc<[Type]> },
    Arrow { parameter: Type, result: Type },
    Lazy(Type),
    Integer,
    Float,
    String,
    Record { fields: Rc<[(Label, Type)]>, rest: Option<Identifier> },
}
```

`Literal` is an integer (`Rc<BigInt>`), a float or a string (`Rc<str>`).
`Primitive` is a fieldless enum with one variant per kernel primitive
(`IntegerAdd`, `FloatMultiply`, `StringAppend`, `Equal`, `Compare` and the rest
of the list in [kernel](kernel.md)), plus `Abort` for the explicit abort.  A
`QuoteTemplate` is a tree of fixed `Syntax` parts, `%unquote` expressions to
evaluate and splice in, and groups that keep their `SyntaxProperties`.  `Label`,
`FieldValue`, `Constructor` and `ModulePath` are small structs holding a
`Symbol` or a path, an origin, and a value or field types where needed.

`kernel` also prints these terms as raw kernel s-expressions for `mlisp expand`.
Where two bindings would print with one name, the printer appends a suffix that
no other name in the module uses, so the output reads back to the same terms
under `prelude = "none"`.

## Resolver

The resolver turns kernel terms into a `ResolvedModule` in which every name is a
`Binding`, a module index plus a binding number.

- It resolves every `Identifier` with the scope-set algorithm.  An unbound name
  is an error that suggests in-scope names within edit distance 2 (`strsim`).
- A pattern name that resolves to a constructor is a constructor pattern; any
  other name binds a new variable.  A flat pattern sequence is grouped by arity:
  a constructor of arity k takes the next k patterns, so `Circle radius` is one
  pattern and `x y` is two.
- In a scope read with mixfix off, an unbound name `n` resolves to the unique
  mixfix name in scope whose first part that is not a hole is `n`, so `*`
  becomes `_*_`.  Two candidates are an error unless the layer settles them with
  an alias.
- Consecutive `%define` fragments of one name whose expressions are `%lambda`
  forms merge into one lambda with their clauses in order, and every clause must
  take the same number of patterns.  Any other repeated name in one group is an
  error.
- Each `%let` group is split into strongly connected components with Tarjan's
  algorithm, in dependency order, which keeps inferred types as general as
  possible.  A recursive component must consist of `%lambda` definitions only.
  Anything else, such as `ones = 1 ∷ ones`, is an error that names the cycle.
  The output marks each component as a `RecursiveGroup`.
- It reports duplicates: a variable bound twice in one clause, `%or` branches
  that bind different names, a label repeated in a record or record type, a
  constructor repeated in a data type, and a signature with no definition in its
  group.

## Type inference

### Algorithm

Inference is Hindley-Milner with level-based generalization, the technique Rémy
introduced and OCaml uses.  Each type variable records the let-level at which it
was created, unification lowers levels, and a group generalizes the variables
whose level is deeper than its own, so no step scans the environment.  Type
variables live in an `ena` union-find table with path compression.  The table
belongs to one call of `infer_module`, so its mutation stays inside that
function, and callers see a pure function from a `ResolvedModule` and the
imported interfaces to a `TypedModule`.

Each strongly connected component is inferred and generalized on its own.  A
definition with a signature uses its declared scheme for every use inside the
group, which also permits polymorphic recursion.  The definition is then checked
against the signature with the signature's variables made rigid, and a rigid
variable that unifies with anything but itself produces an error that quotes the
signature.  The language is pure, so there is no value restriction.

### Rows

Records use Leijen's scoped labels, as [types](types.md) specifies.  Scoped
labels need no presence flags and no lacks constraints, so row variables are
ordinary variables in the same union-find table, with the same levels.  A row is
`Empty`, `Extend { label, field, rest }` or a variable.  To unify an extension
with a row, the unifier rewrites the other row until the label is at its head: a
variable tail is bound to a fresh extension, and an `Empty` tail is a missing
field error.  Leijen's side condition on the two tails keeps rewriting finite.
A record literal has a closed row, `record.name` has type
`{ name : a | rest } → a`, and update keeps the set of labels but may change a
field's type.

### Equality constraints

Until overloading is decided, `%equal` and `%compare` carry the built-in
constraints that [types](types.md) calls `Equatable` and `Comparable`, in the
style of Standard ML equality types.  In version 1 both admit the same types, so
one flag on each type variable serves both.  When a flagged variable is bound,
the requirement moves into the bound type, and an open row passes it to its row
variable.  Admission for each data type is computed once per declaration, as a
fixed point over its constructor fields, and stored in the interface.  Function
types and abstract types never admit the constraint, so comparing functions is a
type error that names the function type.  Flagged variables stay flagged in
generalized schemes.

### Lazy elaboration

[Types](types.md) states the rules; the checker implements them during its
bidirectional walk.  The resolver leaves laziness alone, and checking a module
gives its resolved terms back with explicit `Delay` and `Force` nodes, which the
evaluator runs and lowering reads:

1. At an application the checker infers the function's type first and resolves
   it through the union-find table.  An argument whose parameter type is
   `Lazy t` is checked against `t` and wrapped in `Delay`, unless the argument
   is a variable that already has type `Lazy t2`, in which case `t` is unified
   with `t2` and the existing thunk passes through.  A constructor's lazy fields
   are its parameters' types, so they are delayed the same way.
2. A use of a variable of type `Lazy t` anywhere else gets a `Force` node and
   type `t`.  Only variables have lazy types: parameters, and the variables that
   patterns bind to lazy fields.
3. A lambda checked against a type takes its parameters at the parameter types
   as far as the type is known to be a function type, and the bodies of its
   clauses are checked against the rest.  Its result type is still inferred and
   unified with the expected one afterwards, so a result that does not fit is
   reported where the lambda meets its signature or parameter.
4. A type variable never stands for `Lazy t`; the unifier rejects that binding.
   This also covers a function whose type is unknown at the call (a member of
   the current group without a signature): the call's parameter types are
   variables or evaluated types, so a lazy parameter that turns up later is an
   error that asks for a signature, and the result never depends on unification
   order.

A pattern in a position of type `Lazy t` must be a variable or `_`, so decision
trees never force a thunk.  A written type with `Lazy` where [types](types.md)
does not allow it is rejected when the type is read.

### Exhaustiveness and redundancy

The `patterns` crate runs after inference, when every scrutinee's type is known,
and uses Maranget's usefulness algorithm over pattern matrices.  A match is
exhaustive when the wildcard row is not useful after all clauses; clauses with
guards do not count.  Integer and string literals have no complete set of
constructors, so a match on them needs a variable or `_`, and float literal
patterns are rejected, as [types](types.md) specifies.  A non-exhaustive match
is an error whose witness is printed in the file's surface, for example
`missing case: Triangle _ _ _`.  A clause that is not useful given the clauses
before it is an unreachable-clause error.  When its first pattern is a variable
spelled close to a constructor of the scrutinee's type, the message suggests
that constructor, so `(Nnoe 0)` suggests `None`.

### Error reporting

Every constraint records the origin of the expression that produced it and a
reason (argument of a function, branch of a lambda, field of a record).  The
checking direction decides which type is expected and which is found.  An error
type unifies with everything, so one mistake gives one message.  Types print in
the file's surface, with the user's variable names when they come from a
signature, and an error in expanded code reports the call site and notes the
rule or macro.

## Lowering

Lowering turns a `TypedModule` into a `LoweredModule`: a table of `FunctionCode`
values, the module's initializer and its export list.  The format derives
`serde` traits for the cache.

- The `patterns` crate builds each lambda's decision tree with Maranget's
  algorithm from "Compiling pattern matching to good decision trees", choosing
  columns by the necessity heuristic.  Constructor tests switch on tags, literal
  tests switch with a default, and a guard is a node whose failure continues
  with the rest of the matrix.  Lowering turns clause bodies into join points
  that the leaves jump to, so a body appears once however many leaves reach it.
- A `Delay` node becomes a thunk allocation that captures the free variables of
  its expression, and a `Force` node becomes a force instruction.
- Closure conversion uses flat closures.  Each variable becomes `Local(slot)`,
  `Captured(index)`, `GroupMember(index)` or `Global(index)`.
- A recursive group shares one environment, built once per evaluation of its
  `%let`, holding the variables the group captures from outside and never the
  group's own functions.  A reference from one member to another is
  `GroupMember(index)`, which the evaluator turns into a function value with the
  same shared environment.
- A lambda with k patterns is a function of arity k.  A call with k arguments
  enters it directly, fewer build a partial application, and more call with k
  and apply the result to the rest.  Lowering marks every call in tail position.
- For native code, one more pass inserts reference counting operations
  ([code generation](#reference-counting)).  The interpreter skips it and relies
  on `Rc`.

## Evaluator

The evaluator is a CEK-style machine.  Its state is a control (code with an
environment, or a value being returned) and a continuation stack of frames:
argument evaluation, application of a result to further arguments, the body of a
`let`, a pending decision tree test, and a thunk update.  The machine loop is
one function, `evaluate`, whose registers are local mutable variables.  A call
in tail position pushes no frame, so tail calls run in constant space, and
recursion that is not a tail call grows a heap-allocated stack, so it cannot
overflow the Rust stack.  A configurable maximum depth turns runaway recursion
into an abort.

```rust
#[derive(Clone, Debug)]
pub enum Value {
    SmallInteger(i64),
    BigInteger(Rc<BigInt>),
    Float(f64),
    String(Rc<str>),
    // Constructor without fields, which needs no allocation
    Nullary(ConstructorTag),
    Constructor(Rc<ConstructorValue>),
    Record(Rc<RecordValue>),
    Function { group: Rc<FunctionGroup>, member: u32 },
    PartialApplication(Rc<PartialApplication>),
    Thunk(Rc<Thunk>),
    // Hidden part of a Syntax node that programs cannot construct or inspect
    SyntaxProperties(Rc<SyntaxProperties>),
}

/// Shared environment of one recursive group.  It holds the values the group captures from
/// outside and never the group's own functions, which keeps the heap acyclic.
#[derive(Debug)]
pub struct FunctionGroup {
    pub code: Rc<GroupCode>,
    pub captured: Box<[Value]>,
}
```

A `Thunk` is a `RefCell<ThunkState>`, where the state is `Pending` with code and
captured values, `Evaluating`, or `Evaluated` with the value; forcing an
`Evaluating` thunk is a compiler bug and stops with an internal error.  Integers
in the `i64` range are always `SmallInteger`; arithmetic uses checked `i64`
operations and promotes to `BigInteger` on overflow, and the canonical form lets
equality compare variants directly.  The large case uses `num-bigint`, with
`num-integer` for division and remainder.  It is pure Rust, needs no C
toolchain, and is licensed MIT or Apache 2.0; its speed
matters only for very large numbers, which the small-integer path keeps rare.
`malachite` is faster on large numbers but is licensed LGPL 3.0, and `rug` wraps
GMP, which adds a C dependency and the same license question.  Rounding of
division follows [kernel](kernel.md), and `num-integer` provides both truncated
and floored division.

Floats are `f64`.  On floats `%equal` and `%compare` use the IEEE 754 total
order, as [prelude](prelude.md) states, which is what `f64::total_cmp`
implements.  Strings are `Rc<str>` holding UTF-8; `%string.append` allocates,
and `%string.length` counts in the unit that [kernel](kernel.md) specifies.  A
record is a shape (a sorted list of labels, shared by every record with those
labels) and an array of values, and field access is a binary search on the
shape.  The kernel has no record extension, so a record value never holds one
label twice.  A `Syntax` value is a constructor value whose last field holds its
properties, and decision trees skip that field.

Forcing a pending thunk pushes an update frame, runs the thunk's code with its
captured values, stores the result and returns it.  This memoization is the only
mutation of heap values, as [goals](goals.md) requires.  An abort ends
evaluation with `Err(Abort)`, which holds the reason (division by zero, an
explicit abort with its message, an exhausted stack or step budget), the origin
of the operation and the origins of the frames still on the stack.  Nothing can
catch it.

`mlisp run` converts the value of `main` into `Syntax` (constructors become
groups, records become record forms, literals stay) and prints it with the
derived printer of the main module's surface.  A function prints as a
placeholder that names its definition site.

## Memory

Reference counting reclaims every object when the heap has no cycles, and the
Meta Lisp heap has none.  Every pointer is created in one of three ways:

1. A constructor, record, closure, partial application or pending thunk points
   at values that exist before it is allocated and is never changed afterwards.
   Data is immutable and evaluation is strict, so these pointers go from newer
   objects to older ones.
2. A recursive group's functions point at a `FunctionGroup` that holds only
   values captured from outside the group.  A reference from one member to
   another creates a new `Function` value with the same environment, so the
   environment never points at its own functions.  The resolver rejects
   recursive values that are not functions, so nothing else needs a pointer to
   itself.
3. Memoization makes a thunk T point at its value, which can be newer than T.
   Evaluating T reaches only T's captured values, which are older than T, and
   objects allocated during the evaluation.  An older object can come to reach T
   only through a memoization that stores a value reaching T.  The first such
   memoization, in time order, would have to reach T from its own thunk's
   captured values, which are older than T and so cannot reach it yet.  No such
   memoization exists, T's evaluation never reaches T, and its stored value
   cannot point back at it.

The pointer graph is therefore acyclic, and `Rc` needs no cycle collector.
Version 1 evaluates on one thread, so values use `Rc`; moving to `Arc` later is
mechanical.  Dropping a long list with the derived `Drop` would recurse once per
element and overflow the Rust stack, so `ConstructorValue` and the other
containers implement `Drop` with an explicit work list.

The same invariants allow in-place reuse later.  Perceus, as implemented in
Koka, inserts precise reference count operations and reuses a cell whose count
is one for the next allocation of the same size, so functional updates of unique
data run in place.  The interpreter can take a first step already: `%update` and
`%string.append` can use `Rc::get_mut` to write into a unique record or string.

## Code generation

The interpreter and the code generator start from the same `LoweredModule`.  The
interpreter keeps three jobs: it runs macros at compile time, it gives
`mlisp run` a fast start during development, and it is the seed for a compiler
written in Meta Lisp, if one is ever written
([open questions](open-questions.md#self-hosting)). `mlisp build` compiles a
program to a native executable through LLVM.

### Emitting LLVM IR

The `code-generation` crate prints LLVM IR as text, one `.ll` file per module,
and the driver runs `clang` on those files and the runtime library. `clang` runs
LLVM's optimizer, its code generator and the system linker in one step.
Printing text keeps LLVM out of the compiler's own build: there is no C++
toolchain to install, no binding crate tied to one LLVM release, and golden
tests compare IR directly.  The IR uses only opaque pointers, so it needs LLVM
17 or later.  `mlisp build` runs the `clang` on the path, or the compiler that
the environment variable `MLISP_CLANG` names.  If compile time becomes a
problem, or if macros should run as native code, `inkwell` can replace the
printer behind the same interface.

### Values

Every value is one 64-bit word.  A word whose lowest bit is 1 is a small integer
of 63 bits.  A word ending in the bits `10` is a constructor without fields: the
address of its descriptor, which is aligned to 8, plus 2.  Any other word points
to an 8-byte-aligned heap object.  A heap object starts with a header holding
its reference count and its kind, and a constructed value then points to its
constructor's descriptor, whose arity gives its size.  A descriptor holds the
constructor's name, its arity and its position in its type, which orders values
and which a match switches on.  Identifying a constructor by its descriptor's
address, instead of a number, lets modules compile separately: no table numbers
every constructor of the program.  Floats are boxed in the first version.

`Integer` keeps its arbitrary precision.  Arithmetic on two small integers is
inline and uses `llvm.sadd.with.overflow.i64` and its relatives; on overflow, or
when either operand is a bignum, it calls the runtime.  The interpreter's small
integers cover the `i64` range and native small integers cover 63 bits, but no
program can observe the difference.

A record object points to a shared shape descriptor, the sorted list of its
labels.  When the record type is known at compile time, a field access is a load
at a fixed offset.  A row-polymorphic access searches the shape at run time, as
the interpreter does.  Passing field offsets as hidden parameters would be
faster and is later work.

### Calls

Every Meta Lisp function uses LLVM's `tailcc` calling convention, which
guarantees that a call in tail position is compiled as a jump.  Lowering has
already marked those calls, and the code generator emits them as
`tail call tailcc`.  The C calling convention appears only at the boundary with
the runtime library.  A native test, which `nix flake check` runs, makes a
chain of a hundred million mutually recursive tail calls with `even-odd.mlisp`,
more than the stack could hold if each call kept a frame, on every supported
target.

Curried functions use the eval/apply model from Marlow and Peyton Jones, "Making
a Fast Curry: Push/Enter vs. Eval/Apply for Higher-order Languages".  A call to
a known function with exactly its arity is a direct call, so `add 1 2`
allocates nothing.  Any other call goes through a helper `ml_apply.N` for N
arguments, which checks what it was given, handles partial and over-saturated
application, and tail calls the callee.  The helpers are generated LLVM IR that
uses `tailcc` throughout, rather than functions of the runtime library, so a
call in tail position is a jump however many applications it passes through.
Each module emits the helpers it uses with `linkonce_odr` linkage.  A function
value is a heap object with a code pointer, an arity and its captured values.
The members of a recursive group share one environment object, as in the
interpreter, and each member's code receives a pointer to it, so a member calls
the others with its own closure.

### Pattern matching, thunks and aborts

A decision tree becomes `switch` instructions on constructor tags, and its join
points become basic blocks.  A thunk is a heap object with a state word.
Forcing one is an inline check of the state, with a runtime call for a pending
thunk.  `%abort` and failed primitives call the runtime's `abort`, which is
marked `noreturn`, prints the reason and the origin, and exits with status 2, as
the interpreter does.

### Reference counting

A lowering pass that runs only for native code inserts precise `duplicate` and
`drop` operations in the style of Perceus, so each object is freed as soon as
its last use ends.  The heap is acyclic ([memory](#memory)), so no cycle
collector is needed.  Reuse analysis, which turns a `drop` followed by an
allocation of the same size into an in-place update, comes after the first
native milestone.

### Runtime library

The `runtime` crate is a Rust `staticlib` linked into every native program.  It
exports C-ABI functions for allocation and freeing, bignum arithmetic (with
`num-bigint`, as in the interpreter), strings, thunk forcing, the parts of
application that inspect a function value or build a partial application,
`%equal`, `%compare` and `%show` over the object layout, and `abort`.  Freeing
uses an explicit work list, so dropping a long list does not recurse.  The
runtime also provides the program's entry point, which runs the module
initializers in import order and prints `main` in the main module's surface, as
`mlisp run` does.  `mlisp build` finds the archive, `libmeta_lisp_runtime.a`,
where the environment variable `MLISP_RUNTIME` says, or else next to the `mlisp`
executable or in the `lib` directory beside the directory that holds it.  The
Nix package installs the archive in its `lib` directory, and its wrapper sets
`MLISP_CLANG` to the `clang` it was tested with unless the environment names
another.  The objects and the archive are linked with
`clang -lm -lpthread -ldl`.  `runtime` is the one crate allowed to use `unsafe`,
and each `unsafe` block has a comment that says why it is sound.

### Symbols and separate compilation

Each module compiles to its own `.ll` and object file, cached next to its
interface in `build/`.  An exported definition's symbol is built from its
package, module path and name, with every character outside ASCII letters and
digits written as its hexadecimal code point between two `_`, so `foldLeft` in
`standard/list` becomes `metalisp.standard.list.foldLeft` and `_+_` becomes
`_5f__2b__5f_`.  The bundled library's package is `metalisp`.  A `$` never
appears in those parts, so it marks the symbols the compiler adds:
`metalisp.standard.list$module` holds the module's record, `$initialize` and
`$release` name the functions that compute it and free its globals, and
`metalisp.standard.prelude.Some$descriptor` is a constructor's descriptor.

A definition the module hides has internal linkage, unless the module exports
syntax rules or macros: their expansions in an importer can name the module's
hidden definitions, so every top-level definition of such a module has an
external symbol.  A module's functions have internal linkage, and calls between
modules go through the generic application path.  What several modules need, the
descriptors of the constructors they use, the `ml_apply` helpers and the
functions that make constructors and primitives values, each module emits with
`linkonce_odr` linkage under one name, and the linker keeps one copy, so a
constructor has one descriptor however many modules use it.  A small entry
module, made for each program, hands the runtime's entry point a function that
runs the module initializers in import order.

The first supported targets are x86-64 and AArch64 on Linux and macOS.  Debug
information (DWARF line tables built from spans) is later work.

Macros still run in the interpreter, so phase separation and the expansion
limits are unchanged.  Later, macro modules could be compiled natively and
loaded through LLVM's ORC JIT.

## Incrementality and caching

Version 1 uses a module-level cache of compiled interfaces and code, with no
query framework.  Reading is sequential within a module and every line's parse
depends on all earlier lines, so the natural unit of reuse is the module, which
matches the import graph.  A query system such as salsa pays off when an editor
recomputes fragments of a file, which is the language server's problem, and
salsa's API has changed often.  Every stage is already a pure function of its
inputs, so the language server can wrap the same functions as salsa queries.

[Modules](modules.md) places one pair of files per source file in the `build`
directory next to the manifest, mirroring the source path:
`build/source/score.interface` and `build/source/score.code`; bundled library
modules are cached the same way under `build/bundled/`, and a file outside the
project under `build/external/`.  Each file starts with a header line (the tag
`mlisp-interface` or `mlisp-code`, a format version, and the compiler version
with a fingerprint of the sources the compiler was built from), then the
`blake3` hash of the rest, then a `postcard` encoding of a `serde` struct;
`postcard`'s wire format is documented and stable.  A file with another header,
a hash that does not match, or contents that do not decode is ignored, and the
module compiles from source.  The interface holds the items listed there, in
these Rust forms:

- the cache key: `blake3` hashes of the module's path and source text, of the
  manifest settings that affect the module (the prelude, the source directories
  and the expansion limits), of the interface of each module of its starting
  scope and each import, with the path the import was asked for, so that a path
  that now finds another file invalidates the key, and of the code that each
  macro its expansion ran could run, by the module that defines the macro,
- the hash of its code file and its interface hash, which importers record,
- the module's `ModuleExports`: exported names and type members, the notation in
  declaration order (`SyntaxRule` values with pieces, templates as `Syntax` with
  scope sets and provenance, fixities, token rules and the mixfix setting), and
  macro bindings as the variables of their functions in the code file,
- the bindings the module makes at its top level, in order and with their spans,
  hidden names included; the exports that an `open` or the starting scope binds
  are kept as the module they come from with the scopes they get,
- the type scheme of every field of the module's record, and what the module
  adds to the type environment: the scheme of every module-level binding, hidden
  ones included, its data types with their constructors, arities and equality
  admission,
- the lazy parameters of its functions, the modules it imports in order, and its
  warnings, which are reported again whenever it is loaded.

Hash maps are encoded with their entries sorted, so equal modules give equal
files.  When a module is loaded, from source or from the cache, the driver makes
the table its importers resolve against from its top-level bindings and from
those of every module it imports, each once, with the exports they open as those
modules have them then.  An importer's table is the union of the tables it
loads, as [binding tables](#hygiene-data-structures) describe.

The interface hash covers what importers can observe of a module: the encoding
of all of its interface but the key, the code file's hash and the warnings, made
with every span and source file left out and with the variables of each type
scheme numbered in the order they appear, and after it the interface hashes of
the modules the key names, since the module's own bindings hold their exports
and its importers' tables hold their bindings.  Nothing in it depends on where
text lies.  A definition is named by its block, its name and how many earlier
definitions of the block share the name, and the clauses of one function share
that name.  The scope that a line such as `open` or `syntax` adds to the rest of
its block is named by how many such lines come before it.  The introduction
scope of a rule's expansion is named by what the rule is (its category,
literals, definition scopes and file) and by the use's place in its line, with
the line named by its text and how many earlier lines have the same text, and a
template places everything it introduces, literals included, at the use.  A
comment, a blank line, a new body for a function whose scheme stays the same, or
a removed signature that inference agrees with leaves the hash alone; a new
export, scheme, data type, rule, fixity or macro changes it.

The code that a module's macros run is something only the modules that run them
can observe, so the interface hash leaves out code.  The driver records the
modules whose macros each expansion runs, and the key holds, for each, a hash of
that module's code file and of the code of every module it imports, made when
those modules load, so an edit to anything such a macro can call recompiles the
modules that called it.  A template's expansion runs nothing while its importer
is compiled: it names the template's hidden helpers by their variables, whose
names and schemes are in the interface hash, and calls their code when it runs.

A span refers to its whole source file, so each file holds a table of the source
files its spans name, each by its path and the hash of its text, and a span is a
position in that table and a byte range.  A module is loaded only after every
module its key names, so the files a table names have all been read; a table
entry that matches no file read is a miss like any other.  A module loaded from
the cache therefore never reports a place in text that has changed.  Its own
spans point into its own file, which its key covers, and its interface keeps no
binding or template place of another file, so an edit elsewhere leaves it valid.
The trees that another module's macros build keep the places of that module's
quotations, so a module that ran such a macro is compiled again when the
macro's file changes, whatever its interface hash says.

The code file holds the module's resolved terms.  Loading a module runs them in
the interpreter, which gives the module its value and defines its macros'
functions for the modules that expand calls of them, and `mlisp build` lowers
them to LLVM IR as it lowers a module compiled from source.  A module is
recompiled when its key changes, and its importers only when its interface hash
changes, so editing a function body without changing its type, any notation or
any macro recompiles one module (early cutoff).  An importer's code names
another module's definitions by their variables, which come from that module's
interface, and its native code by their symbols, so an importer loaded from the
cache runs against the new code of a module that was compiled again, and an
abort in that code is reported where the new text has it.  The files a command
names are always compiled from source, and their interfaces are written like any
other.

Reads go through the driver's `Cache` trait and the files to write are part of
what a session produces, so the driver stays free of the file system.  The
command-line tool writes each file under a temporary name and renames it into
place, so two commands that run at once never see half a file, and a file that
cannot be written, as in a read-only source tree, is skipped without an error.

## Driver and the `mlisp` tool

| Command | Does | Writes |
|---|---|---|
| `mlisp run [file]` | Compiles the program, evaluates it and prints its `main` field, or its whole value when it has no such field | Cache, standard output |
| `mlisp check <file>...` | Compiles and evaluates each file as `run` does, in parallel, and prints only errors and warnings | Cache |
| `mlisp types <file>` | Compiles the file as `run` does and prints each field of its record with its type scheme | Cache, standard output |
| `mlisp expand <file>` | Prints kernel terms as raw kernel s-expressions; `--typed` prints the explicitly typed terms that inference produces, for certificate checking; `--library <module>` expands a module of the bundled library instead of a file; `--scopes`, which is not built yet, is to add scope sets | Cache, standard output |
| `mlisp convert --to <surface> <file>` | Prints a file in the other surface, `standard` or `lisp` | Cache, standard output |
| `mlisp format <file>...` | Prints files formatted in the surface of their package's prelude; `--write` rewrites each file that is not formatted, and `--check` reports each one as an error | Cache, standard output, or the files with `--write` |
| `mlisp build <file>` | Compiles the program through LLVM into a native executable; `--output` names the executable, and `--emit-llvm` writes the main module's IR instead | Cache, `.ll` and object files under `build/`, the executable |
| `mlisp language-server` | Serves an editor through the Language Server Protocol on standard input and output | Messages on standard output |

Only `mlisp run` falls back on the manifest: without a file it runs the file
that the manifest's `main` names.  A command finds `mlisp.toml` by searching
upward from the directory of the first file it is given, or from the current
directory when it is given none, and the language server does so for each
document.  Without a manifest it uses `prelude = "standard"`.  Every command
prints errors and warnings on standard error, drawn graphically or narrated in
plain sentences, as `--diagnostics` or `MLISP_DIAGNOSTICS` chooses.  The exit
status is 0 on success, 1 when there are errors (or `format --check` finds a
file that is not formatted), 2 when evaluation aborts or the command line cannot
be parsed, and 3 when the tool itself fails, for example on an unreadable file.
`mlisp check` ends with the status of the first file, in the order given, that
has an error.

The driver works through a `Session`, which holds the project's root, its parsed
manifest and every module compiled so far.  It reads source text through the
`Sources` trait and the files under `build/` through the `Cache` trait, each
when a command or an import names it, and it collects the cache files it would
write instead of writing them.  The `command-line` crate implements both traits
over the file system, the language server reads open documents from memory and
other files from disk, and tests compile programs held in memory.  Import paths
resolve as [modules](modules.md) specifies.  Git dependencies are to be checked
out under `build/dependencies/` at their pinned commits, with fetching a missing
one part of loading, but neither is built yet.  Only the `command-line` crate
writes files: the cache files that a session produced, formatted files, and the
objects and executable of `mlisp build`.

```rust
/// A session over the file system that keeps the cache of compiled modules under `build/`.
fn session(root: PathBuf, manifest: Manifest) -> Session<'static> {
    Session::new(root, manifest, &FileSystem).with_cache(&FileSystem)
}

/// Writes the cache files of every module a session compiled from source.  The cache only
/// saves work, so a file that cannot be written, as in a read-only source tree, is left out
/// without an error, and the next command compiles that module from source again.
fn keep_cache(session: &Session) {
    session.cache_files().iter().for_each(|file| {
        let _ = build::write_into_place(&file.path, &file.bytes);
    });
}
```

`mlisp check` compiles the prelude first and then the files it is given in
parallel, on a pool of threads.  A module's imports compile when its reader
finds them, on the thread that reads it, so the modules that one file imports
compile one after another.  A thread that needs a module another thread is
compiling waits for it, and a wait that would close a cycle is reported as an
import cycle rather than a deadlock.  Within a module, the pattern checker
checks every lambda in parallel.

`mlisp language-server` wraps the driver in four threads.  One reads messages
and one writes them, the protocol thread keeps the open documents and answers
requests, and the compiling thread checks and formats documents, each job on a
thread with the driver's large stack.  After each change it checks every open
document as `mlisp check` does, but without evaluating it, through a session
whose `Sources` give the open documents' text, and publishes their errors and
warnings; when checks queue up, only the latest of each document runs.  The
modules that a session compiles from source are kept in memory for the next
session, in front of the cache under `build/`, which the server reads but never
writes.  It formats a document as `mlisp format` does, and from the latest check
it shows the type scheme of a name and the expansion of a macro call on hover,
finds where a name was bound, classifies every token for highlighting by the
notation that read it and what each name refers to, lists a document's top-level
declarations, and completes the names in scope and the fields of a module or
record.  [Open questions](open-questions.md#language-server) asks how much of a
check can be made incremental.

## Formatter and surface converter

Both tools print a shared form tree with the rules of a target surface:
`mlisp format` uses the file's own surface, and `mlisp convert` uses another
one.

Each invertible template rule gives a printer.  The template, read as a pattern
over shared forms, matches a node and binds the holes, and the rule's pieces say
what to print, with each hole printed recursively in its category.  Mixfix
operators print from their fixity, with parentheses where an operand's level is
too low for its hole.  When several rules in the target scope match a node, the
printer prefers the template with the most fixed structure, then the rule
defined latest; in the source surface it prefers the rule that produced the
node.  A group that no rule matches prints as an application with mixfix on and
as an s-expression with mixfix off.  A form the target surface cannot print at
all stays in its source surface inside a local open such as
`Standard.Notation.( ... )`, so conversion is total.  Procedural macro calls
print unexpanded, since the shared form tree is built before procedural
expansion.

Layout uses a document algebra after Wadler's "A prettier printer", in the
strict formulation of Lindig's "Strictly Pretty", which suits a strict host
language: text, line breaks that may flatten, hard line breaks, nesting and
groups, as immutable `Rc` documents.  Blocks print with hard line breaks at the
block's indentation, so the reader's layout rules recover the same structure.
The width is 96 columns, and no option changes it.

Comments print where they are attached, with the comment marker of the target
scope at that point, so `-- note` becomes `; note` in the Lisp surface.  Runs of
blank lines print as at most one.  A bound local whose name would read
differently in the target surface, such as a variable named `define` in Lisp,
gets a fresh name.  An exported name is never renamed; where a literal token
would claim it, it is wrapped in parentheses.

Every printed file passes a round-trip check before it is accepted: reading the
output must give a shared form tree equal to the input, ignoring origins and
trivia positions.  A node that fails the check is printed again through the
fallback local open.

## Diagnostics

```rust
#[derive(Clone, Debug, PartialEq, Eq, Serialize)]
pub struct Diagnostic {
    pub severity: Severity,
    // Stable spelled-out identifier such as "non-exhaustive-match"
    pub code: &'static str,
    pub message: String,
    pub span: Option<Span>,
    pub notes: Vec<String>,
    pub hint: Option<String>,
}
```

A diagnostic is a plain value, built with chained calls such as
`Diagnostic::error("unreachable-clause", message).at(span).with_note(text).with_hint(fix)`,
each returning a new value.  Codes are spelled-out kebab-case names, following
the no-abbreviation rule. `Severity` is `Error` or `Warning`.  The notes explain
what the span shows, and the hint suggests a change.  Diagnostics serialize, so
the interface cache keeps the warnings about a module with the module.

When the primary location was introduced by a template or a macro, the
diagnostic points at the outermost source span (usually the call site), and a
note names each step of the expansion, as in "in the expansion of `match`,
defined in Standard.Notation at ...".  Notations are named by spelling (`_==_`,
`if_then_else_`) with their category, level and the place they entered scope.
Messages use whole words ("expected an expression after `then`", "this argument
has type String, but `_+_` expects Integer"), and types, patterns and witnesses
print in the file's surface.

### Drawing diagnostics

`diagnostics` implements the protocol of the `miette` crate and chooses no
report handler, which is the command-line tool's decision.  A diagnostic gives
miette its code, its severity, its span as a label in the source file the span
lies in, and its hint as help.  The notes are the label's text, one note to a
line, since they explain what the span shows.  A diagnostic without a span has
no label, and its notes follow its message.  The tool's own failures, such as a
file it cannot read or write, a missing runtime library or a native compiler
that fails, are diagnostics without a span too, with codes such as
`unreadable-file` and the system's reason as a note, so every error looks the
same.

`mlisp` draws diagnostics on standard error in one of two styles, chosen with
`--diagnostics` or the `MLISP_DIAGNOSTICS` variable:

- `graphical`, the default, uses miette's graphical handler.  It prints the
  code, the message after the severity spelled out as a word, the source around
  the span with the notes beside it, and the hint as help, as the examples in
  [types](types.md) and [modules](modules.md) show.  On a terminal it is
  colored, unless `NO_COLOR` is set, `CLICOLOR` is `0` or the terminal is dumb,
  and wrapped at the terminal's width.  Anywhere else it is neither colored,
  unless `CLICOLOR_FORCE` asks for color, nor wrapped, so what lands in a file
  or a pipe is the same on every machine.
- `narrated` uses miette's narratable handler, which describes the same
  diagnostic in plain sentences and names every location in words, for screen
  readers and for tools.

The program `tests/patterns/constructor-typo.mlisp` gives this error in the
graphical style:

```text
unreachable-clause

  error: clause 3 can never be chosen
    ╭─[constructor-typo.mlisp:10:5]
  9 │   | Nnoe ⇒ 0
 10 │   | None ⇒ 1
    ·     ────┬───
    ·         ╰── the clauses before it already match every value it matches
 11 │
    ╰────
  help: `Nnoe` is not a constructor in scope, so it is a new variable that matches every value; did you mean `None`?
```

and this one in the narrated style:

```text
clause 3 can never be chosen
    Diagnostic severity: error
Begin snippet for constructor-typo.mlisp starting at line 9, column 1

snippet line 9:   | Nnoe ⇒ 0
snippet line 10:   | None ⇒ 1
    label at line 10, columns 5 to 12: the clauses before it already match every value it matches
snippet line 11:
diagnostic help: `Nnoe` is not a constructor in scope, so it is a new variable that matches every value; did you mean `None`?
diagnostic code: unreachable-clause
```

No printed line ends with a space, and an empty line follows each diagnostic.
The exit status does not depend on the style: 1 for an error in the program, 2
for an aborted evaluation and 3 for a failure of the tool.  Golden tests run
`mlisp` in the graphical style with `NO_COLOR` set, so their output is what a
user sees on a terminal, without color or wrapping. `Diagnostic::render` gives
the narrated text, for tests and panics.  Native code and the model print an
abort as the single line `error: evaluation aborted: message`, which the
interpreter's graphical abort prints indented below its code, so the
differential checks compare the text from `evaluation aborted:` on.

## Testing

The repository has no continuous integration of its own, and `nix flake check`
is the gate.  It builds `mlisp` with optimizations, runs the tests of every
crate, the model's checks and each fuzz target over its seed corpus, and checks
clippy, REUSE, formatting and the manual pages.  The project owner runs it on
GitHub-hosted runners for x86-64 and AArch64 GNU/Linux and for AArch64 Darwin,
and runs `cargo test --workspace` on a Windows runner, where Nix does not run;
the tests that build native code are left out there.

The programs under `tests/` are the ones the milestones name, in the suites
`kernel`, `standard`, `types`, `patterns`, `modules`, `surfaces` and `macros`; a
program is a file, or a directory with a `main.mlisp` and the modules it
imports.  `crates/command-line/tests/corpus.rs` runs each under `mlisp run` and
compares its exit status, its output and any diagnostic with an `insta`
snapshot, one per program in `crates/command-line/tests/snapshots/`, which for
`tests/types/` also holds the schemes that `mlisp types` prints.  On Unix it
builds the programs of `kernel`, `standard` and `types` with `mlisp build` and
checks that each prints the same output, exits with the same status and leaves
no object alive, and everywhere it checks that every program that reads is
formatted.  Smaller snapshots hold the decision trees of a few matches in
`crates/lowering`, and the LLVM IR and the explicitly typed terms of a few small
programs in `crates/driver`. `cargo insta review` accepts changes.

Two tests read the files under `tests/` back.
`crates/driver/src/tests/expansions.rs` checks, for every file that expands,
that the tokens and comments that the lexer finds in each stretch of text, with
that stretch's token rules, give the stretch back, and that what `mlisp expand`
prints reads back, as a module that starts in the kernel's scope, to the same
kernel terms, but for the files it lists with the reason.
`crates/driver/tests/conversion.rs` converts every such file to the other
surface, back, and to the other surface again: each version must compute the
original's value, apart from the places in files that `Syntax.location` gives,
or fail with the same error, and keep its comments, and the third conversion
must give the text of the first.  It also checks that formatting each file that
the formatter accepts gives text that formats to itself.  The files that the
printer refuses to convert are listed in
`crates/driver/tests/conversion/refusals.txt`, which may only shrink.

Property tests use `proptest`.  `crates/driver/src/tests/properties.rs`
generates random well-typed programs around each syntax rule of the standard and
Lisp layers, from the operators of the operator table to definitions, data
types, macros, syntax rules and `open`, written in either layer.  It converts
each to the other surface, back, and to the other surface again, and checks that
every version computes the same value, that the third conversion gives the text
of the first, and that formatting what conversion wrote changes nothing.  A rule
whose forms the other surface cannot write is checked to be refused with
`unconvertible` instead.  `PROPTEST_CASES` sets the number of programs for each
rule and layer, 16 by default.  `crates/command-line/tests/generated.rs` runs
the random kernel programs of the `generator` crate under `mlisp run` and as
native executables, and checks that both print the same output, exit with the
same status and leave no object alive, which the
[model's](#kernel-model-in-lean) differential check extends to its evaluator.

The kernel-only suite under `tests/kernel/` has a manifest with
`prelude = "none"` and exercises every kernel form and primitive in raw kernel
syntax.  It runs from M0 onward, so no core feature can come to depend on the
prelude.

The test `crates/driver/tests/prelude_names.rs` enforces the nothing-reserved
rule.  It expands every module of `library/` and collects every exported name
and operator part (`if`, `then`, `match`, `=`, `→`, `|`, `.`, `[`) and the
spellings of the exported token rules.  It parses the Rust sources of the
compiler crates with `syn` and fails when a string, character or byte literal
equals one of them, inside a macro call or not.  Test code and test data are
excluded: `tests` modules and files, items marked `#[test]` or `#[cfg(test)]`,
and the `generator` crate.  Its allow list groups literals by crate, and each
group gives its reason: the kernel's own spellings (`(` and `)`, the point and
exponent sign of number literals in the reader, the piece notation and hole
categories of `%syntax` in the notation parser, the words of `%fixity` and
`%token`, and the fields of the primitive records), the departures that
[status](status.md) lists, output for people, such as the type names in
diagnostics, and names that only look alike, such as diagnostic codes and the
names of LLVM values.  An entry that no literal needs any more fails the test,
so the list stays as short as the sources allow.  The manifest values and the
reserved package names `kernel` and `unicode` need no entry, since no module of
the library exports them.

The test `crates/driver/tests/documentation.rs` extracts every `haskell` and
`scheme` block from `doc/*.md` with `pulldown-cmark` and compiles it in memory:
`haskell` blocks with the standard prelude, `scheme` blocks with the Lisp
prelude, or with `prelude = "none"` when the first form starts with `(%`.  Each
document is a project of its own.  A block must compile without warnings, and
it must be formatted as `mlisp format` writes it; a Lisp block is compared up to
its layout, since the Lisp printer writes each top-level form on one line.  When
a `text` block right after it shows `$ mlisp run` and the output, or a
diagnostic whose first line is its code, the block must print that output or
fail with that code.  HTML comments before a block change what is checked, one
directive in each:

| Directive | Meaning |
|---|---|
| `<!-- example: skip -->` | A fragment, such as a grammar shape, signatures alone or a form's operands |
| `<!-- example: error unreachable-clause -->` | The block must fail with that code |
| `<!-- example: warning open-fixity -->` | The block must compile with a warning of that code |
| `<!-- example: value 3 -->` | The block's `main` must print that value |
| `<!-- example: file source/score.mlisp -->` | The block is saved as that file of the document's project and compiled as it, and later blocks can import it |
| `<!-- example: continues -->` | The block adds to the program of the example before it, or of the example named after the word, such as `continues algebraic-data-types:1` |
| `<!-- example: prelude standard -->` | The block is read with that prelude: `standard`, `lisp`, `none` or the path of a file of the project |
| `<!-- example: unformatted -->` | The block's layout is not the formatter's on purpose, as in the examples of layout rules |

An example is named by its document, the anchor of its section and its position
among the section's examples, as in `types.md#lazy-constructor-fields:1`.
`crates/driver/tests/documentation/known-failures.txt` lists the examples that
show what the compiler does not do yet, each marked `fails` or `unformatted`
with the reason.  A listed example that passes fails the test, so the list only
shrinks.

The reader and parser are fuzzed with `cargo-fuzz`.  `fuzz/` is a workspace of
its own, which the compiler's workspace excludes, with four targets.
`read-kernel` and `read-standard` read arbitrary UTF-8 with kernel token rules
and with the token rules a module of the standard surface starts with.  Since
the reader keeps no concrete tree beyond its tokens, they check that the tokens,
the comments and the whitespace between them give the input back, that layout
finds the tokens the lexer finds, and that each token's text is what its span
holds or the main spelling of an alias it holds. `parse-standard` expands the
input through the full notation parser with the standard prelude, which the
target compiles once when it starts. `format-idempotent` formats the input in
the standard and in the Lisp surface and checks that formatting the result again
changes nothing; an input that does not read, or that the formatter refuses, is
left alone.  Every target checks that nothing panics and that every span of a
diagnostic or a kernel term lies inside its file on character boundaries, and
draws each diagnostic as `mlisp` does. `fuzz/seed-corpus.sh` seeds the corpora
from the programs under `tests/` and `library/` and the `haskell` and `scheme`
blocks of the documents, and `fuzz/meta-lisp.dict` gives libFuzzer the kernel
forms and the words and symbols of both layers.  `nix run .#fuzz -- <target>`
fuzzes one target with the nightly Rust that the flake pins, without a
sanitizer, since the crates forbid unsafe code, and with debug assertions.
Nothing fuzzes on a schedule; long runs go to a GitHub-hosted runner.
`nix flake check` builds the targets with stable Rust and runs each over the
seed corpus.  An input that a fuzzer finds becomes a test of the crate it fails
in, so `cargo test` keeps it.

`criterion` benchmarks in `crates/driver/benches/front-end.rs` expand a
generated 10,000-line file in each surface, with the prelude compiled before the
measurement, and check a generated 100-module project as `mlisp check` does,
against an empty cache and against a warm one.  They also compile five programs
of one long or deeply nested line each, a sum, a `∷` list, nested parentheses,
an `else if` chain and nested Lisp macro calls, whose time once grew faster than
their length.  They run on a thread with the tool's large stack. `cargo bench`
runs them, and `cargo test` leaves them out.

## Kernel model in Lean

The kernel is small enough to model completely, so the repository also holds a
Lean 4 project under `model/`.  It is an executable specification and the place
for proofs.  The Rust implementation never depends on it, and it may lag a
milestone behind.

The model covers the explicitly typed kernel: the terms the type checker
produces after inference and `Lazy` elaboration, with every binder annotated and
every polymorphic use instantiated.  Proving this calculus sound is much less
work than proving inference correct, and certificate checking, described below,
covers inference in practice.

| Part | Contents |
|---|---|
| Syntax | Inductive types for kernel terms, patterns, types and the primitive table |
| Typing | The typing relation, and an executable checker proved to agree with it |
| Evaluation | A big-step evaluator with fuel, with the interpreter's semantics for aborts and memoized thunks |
| Type safety | A well-typed term evaluates to a value of its type, aborts, or runs out of fuel; it never gets stuck |
| Later | Correctness of decision-tree compilation and of closure conversion |

Each primitive is modeled by its type and a reference implementation. `Integer`
is Lean's `Int` and strings are Lean strings.  Floats use Lean's `Float`, and
the proofs treat float operations as opaque functions.

Two checks connect the model to the Rust implementation:

- Certificate checking. `mlisp expand --typed` prints a module's elaborated,
  explicitly typed kernel terms as s-expressions, and the model's checker type
  checks them independently.  `nix flake check` runs it on every module under
  `tests/` and `library/`.  A Rust inference bug that produces an
  ill-typed elaboration fails the build, without any proof about inference.  A
  module that uses something the model does not cover yet is reported as skipped
  with the reason, never as checked, and a list of the modules that are not
  checked is kept in the repository, so a change in coverage shows up in review.
- Differential testing.  The same kernel programs run in the interpreter, as
  native code, and in the model's evaluator, and all three must produce the same
  value or the same abort.  The inputs are the programs under `tests/kernel/`
  and well-typed kernel terms generated by a `proptest` strategy.

`model/lean-toolchain` pins the Lean version.  Lean releases about once a month
and often changes its library, so upgrades are deliberate commits.
`nix flake check` builds the model with Lake and runs both checks, through
`model/differential.sh` and `model/certificates.sh`; the differential check runs
the programs under `tests/kernel/` and 40 generated programs, the same on every
run, and `crates/command-line/tests/generated.rs` also runs the model on its
generated programs when `MLISP_MODEL` names the model's executable.

## Rust style

Code is expression-oriented: iterator chains with `map`, `filter` and `fold`,
method chains and `match` expressions, as long as the result stays readable.
Bindings are immutable, and a method that produces a changed value returns a new
`Self` built with struct update syntax.  A local `let mut` is acceptable inside
a contained expression when an API requires it (the `ena` table, the machine
loop), and no public function takes `&mut self`.  Each stage returns its
diagnostics as values next to its result, and side effects happen only in
`ProjectSnapshot::load` and `Outcome::save`.  Configuration types use
hand-written builders whose setters take `self` and return `Self` and that end
in a method producing the configured thing.  Names are spelled out
(`Expression`, `Environment`, `Identifier`, `Configuration`).  Short label
comments omit the leading article, start with a capital and have no final
period; doc comments are full sentences with two spaces after each full stop.
Code and comments use no dashes other than hyphens and no emojis.  Every crate
except `runtime` sets `unsafe_code = "forbid"` through the workspace lint table.

```rust
/// Settings that choose the prelude and bound the work one compilation may do.  The
/// command-line crate builds them from the manifest and the flags, and tests build them
/// directly.
#[derive(Clone, Debug)]
pub struct CompilerOptions {
    prelude: PreludeChoice,
    expansion_depth_limit: usize,
    warnings_as_errors: bool,
}

impl CompilerOptions {
    pub fn new() -> Self {
        Self {
            prelude: PreludeChoice::Standard,
            expansion_depth_limit: 1000,
            warnings_as_errors: false,
        }
    }

    pub fn prelude(self, prelude: PreludeChoice) -> Self {
        Self { prelude, ..self }
    }

    pub fn expansion_depth_limit(self, expansion_depth_limit: usize) -> Self {
        Self { expansion_depth_limit, ..self }
    }

    pub fn warnings_as_errors(self, warnings_as_errors: bool) -> Self {
        Self { warnings_as_errors, ..self }
    }

    /// Finishes the configuration and returns a compiler that uses it.
    pub fn compiler(self) -> Compiler {
        Compiler::new(self)
    }
}

// Kernel-only test setup
let outcome = CompilerOptions::new()
    .prelude(PreludeChoice::None)
    .expansion_depth_limit(64)
    .compiler()
    .check(&snapshot);
```

Iterator chains carry most of the logic in the checking stages, as in the
redundancy check:

```rust
/// Reports every clause that no value can reach, given the clauses before it.
fn unreachable_clauses(matrix: &PatternMatrix) -> Vec<Diagnostic> {
    matrix
        .rows()
        .iter()
        .enumerate()
        .filter(|(index, row)| !matrix.unguarded_prefix(*index).is_useful(row))
        .map(|(_, row)| unreachable_clause(row, matrix.constructors()))
        .collect()
}
```

## Milestones

A milestone ends when its listed tests pass, together with the tests of every
earlier milestone, under `nix flake check` on x86-64 and AArch64 GNU/Linux and
on AArch64 Darwin ([testing](#testing) says where it runs).

M0 covers the reader, layout, raw kernel forms and an untyped interpreter: the
concrete tree, expansion of kernel forms, enough of the resolver for scopes,
constructors and recursive groups, clause-by-clause matching, and the evaluator.
It is done when:

- the `tests/kernel/` programs pass under `prelude = "none"`: `factorial.mlisp`
  prints 30!  exactly, `even-odd.mlisp` makes ten million mutually recursive
  tail calls with a constant continuation stack, `long-list.mlisp` builds and
  drops a million-element list, and `records.mlisp`, `strings.mlisp` and
  `data.mlisp` give their golden values,
- `divide-by-zero.mlisp` aborts with exit status 2 and the location of the
  division,
- `comment-change.mlisp` switches comment markers with `%token comment` mid-file
  and has parens inside comments,
- every file under `tests/` reads losslessly, and `mlisp expand` output reads
  back to the same kernel terms,
- each reader fuzz target runs for one hour without a failure.

M1 adds `syntax` rules, fixity, mixfix parsing, template hygiene and the
standard syntax layer, with a first form of `Lazy` elaboration that uses
declared signatures only, since inference arrives in M2.  It is done when:

- `library/standard/` reads, starting from its raw kernel bootstrap lines,
- `tests/standard/precedence.mlisp` evaluates `1 + 2 * 3 == 7`, `- 1 + 2`,
  `x ▷ f` and the right-associative `∷` and `⧺` as the operator table says,
- `tests/standard/if-chains.mlisp` runs `else if` chains, and an `abort` in a
  branch not taken never runs,
- `tests/standard/contextual-literals.mlisp` binds `then = 3` and uses it
  outside an `if`,
- `tests/standard/template-hygiene.mlisp` shadows a name that the template of
  the `| ... ⇒` clause rule uses, and `match` still works,
- `tests/standard/size.mlisp`, the `size` example from [goals](goals.md), runs,
- golden diagnostics cover `a == b == c`, mixed associativity at one level and a
  missing `then`.

M2 adds types, data types, pattern compilation and exhaustiveness.  It is done
when:

- `tests/types/` golden schemes show let-polymorphism, rigid signature
  variables, and `greet` inferred as
  `{ formal : Boolean, name : String | rest } → String`,
- `equality-on-functions.mlisp` and `recursive-value.mlisp` (`ones = 1 ∷ ones`)
  fail with their golden messages,
- `lazy-without-signature.mlisp` shows that `_?_:_` without a signature
  evaluates both branches, and with the signature only one,
- `tests/patterns/non-exhaustive.mlisp` reports its witness, and
  `constructor-typo.mlisp` reports the unreachable clause and suggests `None`,
- decision tree golden files cover nested constructors, literals, guards and
  or-patterns,
- every `haskell` example in [tour](tour.md) and [types](types.md) that uses no
  imports or macros type checks.

M3 adds modules, `import`, `open` and notation export.  It is done when:

- `tests/modules/stack/` uses `Stack = import "stack"`, `Stack.push`, and an
  `open Stack` that brings in a fixity and a syntax rule,
- `tests/modules/cycle/` reports the cycle with each import line,
- `tests/modules/fixity-conflict/` produces the warning,
- `tests/modules/local-open.mlisp` evaluates `Float.(a * b)`,
- `tests/modules/hidden-helper/` uses an imported rule whose template refers to
  a hidden name,
- a second `mlisp check` of an unchanged project compiles no module, and editing
  one function body without changing its type recompiles only that module, as
  driver statistics in the golden output show.

M4 adds the Lisp surface, mixing, conversion and the formatter.  It is done
when:

- `library/lisp/` is complete, and every `scheme` example in
  [surfaces](surfaces.md) runs; until M5 the variadic `+`, `*`, `⧺`, `and` and
  `or` are recursive template rules, and M5 replaces them with the procedural
  macros that [macros](macros.md) describes,
- `tests/surfaces/area/` holds standard and Lisp versions of one program, and
  `mlisp expand` prints identical kernel terms for both,
- `mlisp convert` passes the round-trip check in both directions on every file
  under `tests/`, with comments kept and comment markers translated,
- `mlisp format` is idempotent on every test file and on `library/`,
- mixing tests pass per module, per scope and per expression,
- the round-trip property tests run 10,000 cases per rule for both syntax
  layers.

M5 adds procedural macros.  It is done when:

- the `debug` example from [macros](macros.md) prints its expected text,
- `tests/macros/same-module.mlisp` fails with the phase error,
- `tests/macros/runaway/` stops at the expansion limit with the chain in its
  diagnostic,
- `tests/macros/hygiene/` shows that a binding a macro introduces does not
  capture a user's variable, and that a user's binding does not capture a name
  the macro introduces,
- `crates/driver/tests/documentation/known-failures.txt` is empty.

M6 adds native code through LLVM.  It is done when:

- every program under `tests/kernel/`, `tests/standard/` and `tests/types/`,
  built with `mlisp build`, prints the same output and exits with the same
  status as under `mlisp run`,
- `even-odd.mlisp` makes ten million mutually recursive tail calls natively,
  with a constant stack, on x86-64 and AArch64,
- `long-list.mlisp` frees a million-element list without recursion in the
  runtime, and a leak check finds no live objects at exit,
- `factorial.mlisp` prints 30! exactly, crossing from small integers to bignums,
- golden IR tests cover a saturated call, a partial application, a decision tree
  and a thunk.

The Lean model has its own milestones, each running alongside a compiler
milestone:

- L1, with M0: kernel syntax and an untyped evaluator that agrees with the
  interpreter on `tests/kernel/`,
- L2, with M2: the typing relation, the checker, the type safety proof, and
  certificate checking of every test module,
- L3, with M6: differential testing covers native code as well.

Later work: overloading (type classes or modular implicits), first-class modules
with type members through 1ML-style elaboration into System F-omega, effects
through the `Effect` type (kept out of macros), Perceus-style reuse analysis,
hidden field-offset parameters for records, native macros through LLVM's ORC
JIT, debug information, compiling the modules that one file imports in parallel,
and a language server that reads and checks only what an edit changes.

## Risks and mitigations

| Risk | Mitigation |
|---|---|
| Parsing with scoped notation is slow, since every binding line can change the rule tables | Persistent `imbl` maps make a new scope cost a few allocations; rule tries are built once per scope change; tokens are never lexed twice; `criterion` benchmarks of reading and checking |
| Mixfix parse errors are hard to explain, as Agda's experience shows | Errors name the rule, its fixity and where it entered scope; expected-token sets come from the rule trie; recovery stays inside one line or group; golden tests cover the messages |
| Hygiene is subtle, especially for recursive blocks and imported templates | Implement Flatt's model as published before optimizing; port applicable cases from Racket's hygiene tests; a planned `mlisp expand --scopes` is to show scope sets for debugging |
| Rows, levels and equality flags interact inside one unifier | Keep row rewriting in one module with its own property tests; compare inferred schemes with annotated variants to check principality; equality flags touch rows only by propagation |
| Formatting and conversion need the full front end, because notation and constructor arity depend on imports | The interface cache makes imports cheap; macros are pure, so running them while formatting is safe; a file whose imports fail is left unchanged, with a diagnostic |
| Imports are found during reading, which limits parallel compilation | The cache records each module's imports; a later build compiles stale modules from that record in parallel and falls back to discovery for changed files |
| LLVM's textual IR changes between releases | A minimum LLVM version is pinned, and `nix flake check` is to build the IR golden tests with that version and with the newest release |
| Guaranteed tail calls depend on target support | Supported targets are listed explicitly, and the native `even-odd.mlisp` test runs on each one |
| The interpreter and native code drift apart | Both consume the same `LoweredModule`, and differential tests compare them on every test program |
| Lean toolchain changes break the model | The toolchain is pinned, the model is off the critical path, and upgrades are deliberate |
