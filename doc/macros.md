<!--
SPDX-FileCopyrightText: 2026 Yiyu Zhou <yiyu@yiyuzhou.io>

SPDX-License-Identifier: GPL-3.0-or-later
-->

# Macros

Meta Lisp has two ways to add notation.  A `syntax` rule is a template: a
pattern of literal tokens and holes, and a tree to build from them
([notation](notation.md)).  A procedural macro is a function from `Syntax` to
`Syntax`, written in Meta Lisp, that the compiler runs while it expands a
program.  Both are bindings, so both are scoped, exported by modules,
shadowable, and removable with `hide`.

Procedural macros run in the expander.  The notation parser has already turned
source text into the shared form tree, and the macro's result is expanded
further until only kernel terms remain ([implementation](implementation.md)).  A
macro never sees raw tokens.  It receives a tree in which mixfix names are
resolved and template rules have been applied, and it returns a tree of the same
kind.

## The Syntax type

```haskell
type Syntax =
  | Name String
  | IntegerLiteral Integer
  | FloatLiteral Float
  | TextLiteral String
  | Group (List Syntax)
```

Every node also carries two pieces of hidden data that patterns cannot match:

- a source span: the file as a path relative to the project root, the start and
  end positions, the surface the node was read in, and, for a node built by a
  macro, a record of the expansion that produced it
- a scope set, which hygiene uses to decide what a name refers to (see
  [hygiene](#hygiene))

The pattern `Name spelling` matches any name and ignores both.  `_==_` on
`Syntax` compares the visible tree: two trees are equal when they have the same
constructors, spellings and literals, wherever they came from.

The tree a macro receives is the shared form tree, which is the same for every
surface.  An application is a group whose first element is the function, and
operators appear under their mixfix names.

| Standard surface | Lisp surface | Tree |
|---|---|---|
| `f x "a"` | `(f x "a")` | `Group [Name "f", Name "x", TextLiteral "a"]` |
| `1 + 2` | `(_+_ 1 2)` | `Group [Name "_+_", IntegerLiteral 1, IntegerLiteral 2]` |
| `if ready then 1 else 0` | `(if ready 1 0)` | `Group [Name "if_then_else_", Name "ready", IntegerLiteral 1, IntegerLiteral 0]` |
| `type Color = \| Red \| Green` | `(type (Color) Red Green)` | `Group [Name "type", Group [Name "Color"], Name "Red", Name "Green"]` |

In the Lisp surface `(+ 1 2)` is a call of the variadic `+` macro, which expands
to the tree in the second row.  A macro receives its arguments before they are
expanded, so a macro given `(+ 1 2)` sees a group led by the name `+`, not that
tree, and a Lisp program that wants a macro to see the tree of `1 + 2` writes
`(_+_ 1 2)`.  Named forms such as `type`, `define` and `lambda` are groups
headed by a name that resolves to the prelude's form, and each has the same
shape as its Lisp-surface spelling.  [Surfaces](surfaces.md) lists the forms.  A
`type` form holds the name and parameters of the type in one group, even when
there are no parameters, since `%data` reads the item after the name as the
parameter list.  A Lisp binding line may write `(type Color Red Green)`, which
the Lisp layer's `type` rule reads as the tree in the last row, but in the Lisp
surface a macro's argument is read as an expression, where that rule does not
apply, so a Lisp call passes `(type (Color) Red Green)`.  Parentheses that only
group, as in `debug (1 + 2)`, leave no node of their own; the printer adds them
back where precedence needs them.

### Helper functions

The `Standard` module `Syntax` holds the functions macros use.  The type and the
module share a name, as `Float` does.

| Function | Type | Result |
|---|---|---|
| `Syntax.name` | `String → Syntax` | A name, the same as the `Name` constructor |
| `Syntax.integer` | `Integer → Syntax` | An integer literal |
| `Syntax.float` | `Float → Syntax` | A float literal |
| `Syntax.text` | `String → Syntax` | A string literal |
| `Syntax.group` | `List Syntax → Syntax` | A group |
| `Syntax.children` | `Syntax → List Syntax` | The elements of a group, or `[]` for an atom |
| `Syntax.withChildren` | `List Syntax → Syntax → Syntax` | The same group with new elements, keeping its span |
| `Syntax.render` | `Syntax → String` | Source text for the tree |
| `Syntax.location` | `Syntax → String` | `"path:line:column"` of the tree's span |
| `Syntax.reject` | `Syntax → String → a` | Stops expansion with an error at the tree |
| `Syntax.introduceAtUseSite` | `Context → Syntax → Syntax` | The tree, with names that resolve at the macro call |

The lowercase constructor functions read well in pipelines
(`... ▷ Syntax.text`).  A tree built with a constructor or a constructor
function has the span of the expression that built it, plus the expansion record
of the current call, and its names carry the scopes of the macro's definition
site.  `Syntax.name "show"` therefore means whatever `show` means in the module
that defines the macro, exactly like the name `show` written inside a `quote`
there.

Rebuilding a name changes what it refers to.  If a macro takes `Name spelling`
apart and returns `Name spelling`, the new name has the macro's scopes and no
longer refers to the user's binding.  A macro that wants to keep the user's
meaning returns the original tree, and `Syntax.withChildren` rebuilds a group
without losing its span.

`Syntax.render` always prints a tree in the standard surface, with normalized
spacing and without comments, so `1  +  2  -- sum` renders as `1 + 2`, and the
Lisp-surface `(_+_ 1 2)` renders as `1 + 2` too.  The Lisp-surface `(+ 1 2)`
renders as `+ 1 2`, since its tree is a call of the macro `+`, which the
standard surface writes as an application.  The text does not depend on the
fixities in scope: an operator in the first or last hole of another operator is
written in parentheses, so the tree of `1 + 2 * 3` renders as `1 + (2 * 3)`, and
the text reads back as the same tree under any fixities.  `Syntax.renderLisp`
prints the Lisp surface.  Neither depends on the surface the source was written
in, only on the tree, so a program means the same thing in every surface, as
[goals](goals.md) requires.
`Syntax.location` uses paths relative to the project root, so its result is the
same on every machine that builds the project.

`Syntax.reject tree message` is an abort that carries a span.  It ends the
macro's run, and the expander reports the message as a compile error at the
tree.  Like every abort it is partiality, and the macro cannot catch it.

## Quote and unquote

`quote` turns code into the tree it reads as.  Inside a quote, `unquote`
evaluates an expression of type `Syntax` and puts the result in its place, and
`unquoteSplice` evaluates an expression of type `List Syntax` and puts the
elements in its place as siblings.

```haskell
increment = quote (x + 1)                 -- Group [Name "_+_", Name "x", IntegerLiteral 1]
plusOne argument = quote (unquote argument + 1)
call function arguments = quote (unquote function unquoteSplice arguments)
```

With `function = Syntax.name "f"` and `arguments = [quote a, quote b]`, `call`
builds `f a b`.  `quote`, `unquote` and `unquoteSplice` each take one operand,
the same as one argument of an application: a single token or a parenthesized
group.  `quote` also accepts an indented block on the lines that follow it.

- Names inside a quote resolve where the quote is written.  This is the template
  half of hygiene; see [hygiene](#hygiene).
- The quoted code is read with the notation in scope at the quote, so it uses
  the macro author's operators and precedence.  A module that calls the macro
  with other notation in scope does not change the tree.
- A quote of several lines produces a block form.  The expander checks each line
  when the result lands somewhere, so the same quote works as a list of bindings
  on a binding line or as a block with a value in an expression position.
- An `unquote` can stand anywhere the quote's notation has a hole: an
  expression, a pattern, a type, a name, or a whole line.  An `unquoteSplice`
  needs a sequence position: the arguments of an application, list elements,
  record fields, clauses, or the lines of a block.
- A quote inside a quote raises the level, and an `unquote` belongs to the
  innermost quote around it, as in Scheme's quasiquote.  To build a tree that
  contains the name `unquote`, use `Syntax.name "unquote"`.

In the prelude, `quote` expands to the kernel form `%quote`, `unquote x` expands
to `%unquote (x : Syntax)`, and `unquoteSplice x` expands to
`%unquote (x : List Syntax)`.  The kernel's `%unquote` splices when its operand
has type `List Syntax` and it sits in an element position, so splicing needs no
kernel form of its own.  The type checker settles the choice by checking the
operand against its annotation, the same bidirectional checking that elaborates
`Lazy` parameters ([types](types.md)).

In the Lisp surface the same three names work, and `Lisp.Notation` adds short
spellings:

<!-- example: skip -->
```scheme
(quote (_+_ x 1))
'(_+_ x 1)                 ; Same tree
'(f ,argument 1)           ; Unquote
'(f ,@arguments)           ; Unquote and splice
```

`Lisp.Notation` declares `'`, `,` and `,@` as delimiter tokens and as token
aliases for `quote`, `unquote` and `unquoteSplice`.  A token alias alone would
read `(f 'x)` as `(f quote x)`, so `Lisp.Notation` also has a rule that reads
each of the three names followed by one datum as a single expression, and
`(f 'x)` passes one argument.  The reader tries `,@` before `,`.  Because `'` is
a delimiter there, a Lisp-surface name cannot contain it; the standard surface
does not declare it, so `x'` is a name in the standard surface.  Lisp
programmers should read `'` as backquote: every quote allows `unquote`, and
there is no separate quote that ignores it.

## Template rules and procedural macros

A template rule fits when the output is a fixed rearrangement of the input.  The
standard prelude's `match` clauses, records, list literals, the optional
`lambda` keyword and the future `do` notation are all templates.  A procedural
macro fits when the output depends on a computation over the input: folding a
variable number of arguments, reading the constructors of a declaration, or
turning code into text.

| | Template `syntax` rule | Procedural macro |
|---|---|---|
| Written as | Pattern and template | Function `Syntax → Syntax` |
| Usable | On the next line of the same block | Only from modules that import it |
| Runs | In the notation parser | In the expander, on the evaluator |
| Printing and conversion | Invertible, so each surface derives a printer | Call printed unexpanded |
| Round-trip test | Automatic for every rule | Not applicable |
| Error messages | From the grammar, at parse time | From `Syntax.reject` or from checking the expansion |
| Substitution caveat | Holes are ordinary code | Arguments are syntax |

Prefer a template whenever one can express the transformation.
[Notation](notation.md) covers rule pieces, hole categories and repetition.

## Defining and using macros

The `macro` binding form has three parameter shapes, recognized by their written
annotations:

<!-- example: skip -->
```haskell
macro name (parameter : Syntax) ... : Syntax = body
macro name (context : Context) (parameter : Syntax) ... : Syntax = body
macro name (parameter : Syntax) ... (rest : List Syntax) : Syntax = body
```

A `Context` parameter is optional and comes first.  Any number of `Syntax`
parameters follow, and an optional final `List Syntax` parameter receives the
remaining arguments.  Each parameter is a pattern, so `(Group parts : Syntax)`
is allowed.

The kernel form is `%macro name transformer`.  The transformer has type
`Syntax → Syntax` or `Context → Syntax → Syntax` and receives the entire
call, `Group (head ∷ arguments)`, in every surface.  The `macro` form builds a
transformer that matches the call against its parameters and reports an arity
error at the call when the count is wrong.
`macro debug (expression : Syntax) : Syntax = body` becomes:

<!-- example: skip -->
```scheme
(%macro debug
  (%lambda
    (%clause ((Group (_∷_ _ (_∷_ expression Nil)))) body)
    (%clause (call) (Syntax.reject call "debug expects one argument"))))
```

Passing the whole call keeps one convention for every surface and keeps
`(m (a b))` distinct from `(m a b)`.

In the Lisp surface, every parameter is a `Syntax` unless it is wrapped:

<!-- example: skip -->
```scheme
(macro (debug expression) body)
(macro (deriveShow (context callSite) declaration) body)
(macro (+ (rest arguments)) body)
```

A call is an application whose head resolves to a macro binding.  The macro
receives every argument of that application, so `debug x y` is an arity error;
`(debug x) y` applies the expansion to `y`.  A macro is not a value, and a macro
name anywhere other than the head of an application is an error.

A `macro` line is a step of its block, as `%macro` is
([kernel](kernel.md#recursive-groups)), but the macro's function also sees the
recursive group that starts on the next line: the value bindings after the
macro, up to the next step.  The function can therefore call helpers defined
below it, as `deriveShow` calls `showDeclaration` in the
[worked example](#deriving-a-show-function).  Another `macro` line is a step
that ends the group, so helpers that several macros share are defined above the
first of them.

<!-- example: file debugging.mlisp -->
```haskell
-- debugging.mlisp
macro debug (expression : Syntax) : Syntax =
  quote (unquote (Syntax.render expression ▷ Syntax.text) ⧺ " = " ⧺ show (unquote expression))
```

<!-- example: value "1 + 2 = 3" -->
```haskell
-- main.mlisp
open (import "debugging")
main = debug (1 + 2)                      -- "1 + 2 = 3"
```

A qualified call works too: after `Debugging = import "debugging"`, write
`Debugging.debug (1 + 2)`.  Modules are second-class in version 1, so the
expander knows statically that the field `debug` is a macro
([modules](modules.md)).

## Hygiene

Hygiene is the kernel's job, and it uses Racket's sets-of-scopes model (Flatt,
"Binding as Sets of Scopes", 2016).  Template rules and procedural macros share
the same mechanism.

A scope is a fresh, unique identifier.  Every name in a tree carries a set of
scopes, and every binding records the spelling and the scope set of the name
that introduced it.  The expander adds scopes in two situations.

- Binding forms.  When the expander enters a binding form, it creates a fresh
  scope and adds it to every name in the form's region.  A `%lambda` clause adds
  one to its patterns, guard and body.  A block adds one to every line of its
  recursive group and to its body, which is how mutually recursive definitions
  see each other.  Each file gets a module scope, and the prelude's top level
  has a scope that every file starts inside.
- Macro introduction.  For each macro call the expander creates a fresh
  introduction scope.  It flips that scope on the call tree before passing it to
  the transformer, and flips it again on the result.  Flipping adds the scope to
  names that lack it and removes it from names that have it.  Names that came
  from the arguments therefore leave without the introduction scope, and names
  the macro created (by `quote` or by a constructor) keep it.

A reference resolves to the binding with the same spelling whose scope set is
the largest subset of the reference's scope set.  If no binding's set is a
subset, the name is unbound.  If the largest candidates are not ordered by
inclusion, the reference is ambiguous and the compiler reports an error naming
both bindings.

```rust
/// Finds the binding a reference resolves to.  Candidates share the reference's spelling and
/// have a scope set that is a subset of the reference's.  The winner is the candidate whose
/// set contains every other candidate's set.
fn resolve<'a>(reference: &Name, bindings: &'a [Binding]) -> Result<&'a Binding, ResolveError> {
    let candidates: Vec<&Binding> = bindings
        .iter()
        .filter(|binding| binding.spelling == reference.spelling)
        .filter(|binding| binding.scopes.is_subset(&reference.scopes))
        .collect();
    candidates
        .iter()
        .copied()
        .max_by_key(|binding| binding.scopes.len())
        .ok_or(ResolveError::Unbound)
        .and_then(|best| {
            candidates
                .iter()
                .all(|other| other.scopes.is_subset(&best.scopes))
                .then_some(best)
                .ok_or(ResolveError::Ambiguous)
        })
}
```

Racket also adds use-site scopes, which it needs mainly for macros used in the
same definition context that defines them.  Phase separation rules that case out
in Meta Lisp, so the expander needs only binding scopes and introduction scopes.

### A capture that hygiene prevents

This macro returns its first argument when it is `True` and otherwise its
second.  The prelude's `∨` does the same job with a `Lazy` parameter; the macro
is the textbook illustration of capture.

<!-- example: file logic.mlisp -->
```haskell
-- logic.mlisp
macro or (first : Syntax) (second : Syntax) : Syntax =
  quote
    result = unquote first
    if result then result else unquote second
```

```haskell
-- main.mlisp
open (import "logic")
check ready result = or ready result
```

Pasted as text, the expansion would be `result = ready` followed by
`if result then result else result`, and the user's `result` after `else` would
refer to the macro's temporary.  With scopes, write `p` for the prelude scope,
`d` for the module scope of `logic.mlisp`, `m` for the module scope of
`main.mlisp`, `c` for the clause scope of `check`, `i` for the introduction
scope of this call, and `b` for the block the expansion creates.  The scopes of
the binding forms around the quote inside the macro body are left out, since
they change nothing here.

| Name | Written by | Scope set | Resolves to |
|---|---|---|---|
| `result` before `=` | macro | `{p, d, i, b}` | Itself, a new binding |
| `result` after `if` and `then` | macro | `{p, d, i, b}` | The macro's binding |
| `result` after `else` | user | `{p, m, c, b}` | The parameter of `check` |
| `ready` | user | `{p, m, c, b}` | The parameter of `check` |
| `if_then_else_` | macro | `{p, d, i, b}` | The prelude's function |

The macro's binding `{p, d, i, b}` is not a subset of the user's reference
`{p, m, c, b}`, so it cannot capture it.  The capture also fails in the other
direction.  If `main.mlisp` shadowed `if_then_else_` or `show` at `{p, m}`, the
macro's references, which lack `m`, would still resolve to the prelude.  The
same holds for template rules, which is why `match` keeps working when a user
shadows something its template uses.

### Breaking hygiene on purpose

Sometimes a macro should bind or refer to a name at the call site.
`Syntax.introduceAtUseSite context tree` gives every name in `tree` the scope
set of the macro call itself, adjusted for the coming flip, so after expansion
those names behave as if the user had written them.  It is the only way to break
hygiene, and it needs the `Context` argument, so a macro that does it says so in
its type.

```haskell
-- Binds `it` in the body, for example `withValue (lookup key table) (it + 1) 0`
macro withValue (context : Context) (option : Syntax) (body : Syntax) (default : Syntax) : Syntax =
  it = Syntax.introduceAtUseSite context (Syntax.name "it")
  quote (match (unquote option) | Some (unquote it) ⇒ unquote body | None ⇒ unquote default)
```

Without the call to `Syntax.introduceAtUseSite`, the pattern `it` would carry
the introduction scope, and the user's `it` in the body would stay unbound.  The
Lisp surface's `+` and the deriving macro in the worked examples use the same
function.

## Phase separation

A macro used in module `M` must be defined in a module that `M` imports,
directly or through a module that re-exports it.  A call of a macro defined in
the same module is an error that names the macro and suggests moving it to its
own module.  The rule concerns where the call is; a macro binding may appear in
any block, and it is callable wherever an importing module can reach it.

When the compiler reads `open (import "debugging")` in `main.mlisp`, it does
this before reading the next line:

1. It compiles `debugging.mlisp` completely: reading, expansion with the macros
   that module imports, resolution, type checking and lowering.  Type checking
   verifies that every `%macro` transformer has type `Syntax → Syntax` or
   `Context → Syntax → Syntax`.
2. It evaluates the module's record.  Transformers and the helper functions they
   call are ordinary closures in the evaluator.
3. It continues reading `main.mlisp`.  When the expander reaches
   `debug (1 + 2)`, it applies the transformer to the call tree in the
   evaluator, under the step limit, and expands the result.

The import graph is acyclic and a module's notations must be known before the
importing code is read, so the compiler already compiles imports first.  Macros
add step 2.  The phases form a tower that follows the import graph: a macro's
body may call macros from the modules its own module imports.

Because modules have no state, one evaluation of a module serves both compile
time and run time.  Racket instantiates a module separately for each phase
because modules can have state.  Meta Lisp's build caches each module's compiled
record by content and uses the same record at every phase.

Type checking `debugging.mlisp` means a transformer never fails with a type
error while it expands `main.mlisp`.  It can still reject its input, abort, or
run out of steps.  The expanded code is type checked as part of `main.mlisp`,
and errors in it are reported through the expansion backtrace (see
[errors through expansion](#errors-through-expansion)).

Template `syntax` rules need none of this.  They are data, and a rule is usable
on the line after it is bound.

## Context and the name supply

A transformer that takes a `Context` receives a read-only description of the
scope at the call.

| Function | Type | Result |
|---|---|---|
| `Context.isBound` | `Context → Syntax → Boolean` | Whether the name resolves at the call site |
| `Context.isConstructor` | `Context → Syntax → Boolean` | Whether the name resolves to a constructor |
| `Context.sameBinding` | `Context → Syntax → Syntax → Boolean` | Whether two names resolve to the same binding |
| `Context.nameSupply` | `Context → NameSupply` | The deterministic name supply for this call |
| `NameSupply.fresh` | `String → NameSupply → Pair Syntax NameSupply` | A fresh name and the rest of the supply |

`Context.sameBinding` is how a macro recognizes a form reliably.  A pattern on
`Name "type"` matches any name spelled `type`, including a user's own;
`Context.sameBinding context head (Syntax.name "type")` checks that the head
means the prelude's `type`.

A `Context` describes scope only.  It has no types, since expansion happens
before type inference, and it has no access to files, to other macros' output,
or to the compiler's state.  Its answers depend on source positions alone.  In a
block, the expander first expands macro calls on binding lines, from top to
bottom, to learn what each line binds, and then expands the expression
positions.  A call on a binding line sees the enclosing scopes and the lines
above it.  A call in an expression position sees the whole recursive group.  No
answer depends on the order in which the compiler schedules its work.

Hygiene means a macro never needs to invent a unique spelling for a temporary: a
name built with `Syntax.name "result"` cannot clash with a user's `result`.  A
spelling does have to be unique when it falls outside hygiene, such as a record
field label or a module field, since labels are strings and carry no scopes.
For that case the macro threads the supply explicitly:

<!-- example: skip -->
```haskell
(label, supply) = NameSupply.fresh "cache" (Context.nameSupply context)
(index, _) = NameSupply.fresh "index" supply
```

The supply is seeded from the identity of the call: the module's path relative
to the project root, the call's position in the module's tree, and the chain of
expansions around it.  A fresh name is spelled from the base, a `%`, and a short
hash of that seed and a counter, for example `cache%5c1e2`, and it also carries
the introduction scope.  The same source produces the same names on every build,
and two calls never share a name.

## Purity

A program means the same thing on every machine that builds it, and macros are
held to that rule ([goals](goals.md)).  Each way a macro system usually leaks
impurity is closed by a specific rule.

| Leak | How Meta Lisp closes it |
|---|---|
| Input and output: files, the clock, environment variables, the network | A transformer's type is exactly `Syntax → Syntax` or `Context → Syntax → Syntax`, and no kernel primitive has an effect.  File inclusion goes through `import`, which the build tracks. |
| Name generation with a global counter (`gensym`) | Hygiene removes the need.  The rare unique spelling comes from the explicit `NameSupply`, derived from the call's identity. |
| Order-dependent expansion | Transformers share no state, each call sees only its own call tree and `Context`, and `Context` answers from source positions. |
| Machine-dependent data in spans | Spans hold project-relative paths and positions, with no timestamps or absolute paths. |
| Non-termination | The expansion limits below, counted in steps. |

When `Effect` arrives, it stays out of macros.  A transformer that returns an
`Effect Syntax` does not have a macro's type, and `%macro` rejects it.

A macro can still fail to terminate, as any function can.  Two limits stop a
runaway macro.  Both count evaluation work, so a build that exceeds a limit
fails the same way on every machine, however fast it is:

```toml
[expansion]
depth-limit = 1000        # Nested expansions in one chain
step-limit = 100000000    # Evaluator steps in one transformer run
```

Both keys are optional, and the values shown are the defaults.  A value of `0`
turns a limit off.  Exceeding a limit is a compile error that shows the last
expansions of the chain.

## The substitution caveat

Macros keep the language pure, at compile time and at run time, but they break
one property programmers rely on in a pure language.  Normally `1 + 2` can be
replaced by `3` anywhere.  A macro's argument is syntax, so `debug (1 + 2)` and
`debug 3` are different programs: the first evaluates to `"1 + 2 = 3"` and the
second to `"3 = 3"`.  Once a call is expanded, substitution holds again for the
expanded code, so equational reasoning about a macro call starts from its
expansion.

Tooling marks macro calls for this reason.  The language server colors the head
of every macro call differently from functions and shows the expansion on hover,
and `mlisp expand` prints the kernel terms a file expands to.  Refactoring tools
work on the expanded program: a rename inside a macro argument is applied only
where the expansion uses that name as a reference, which the scope sets decide.

## Errors through expansion

Every tree carries a span, and every tree a macro builds also carries an
expansion record: the macro's name, the span of the call, and the record of the
expansion that produced the call, if any.  The records form a backtrace from any
tree to the source the user wrote.

The compiler reports an error in expanded code at the nearest span the user
wrote.  If the failing tree came from a macro argument, it still has its
original span, and the error points there.  If the macro built it, the error
points at the call and names the place in the macro's source.

```text
compare-functions

  error: show cannot print a function; the value has type Integer → Integer
   ╭─[source/main.mlisp:4:8]
 3 │
 4 │ main = debug increment
   ·        ───────┬───────
   ·               ╰─┤ The failing code comes from the macro debug, defined at source/debugging.mlisp, line 3, column 44.
   ·                 │ It was expanded from the call at source/main.mlisp, line 4, column 8.
   ╰────
```

`Syntax.reject` errors point at the tree the macro passed, usually part of the
call.  An abort inside a transformer and an exceeded limit are reported at the
call, with the backtrace and the abort message.  For nested expansions, each
note names one level, innermost first.

## Surface conversion

The surface converter prints a call of a program's procedural macro unexpanded,
because a transformer cannot be inverted.  It writes each argument so that the
target surface reads it as the same tree, so `main = debug (1 + 2)` converts to
`(define main (debug (_+_ 1 2)))`, since the Lisp `(+ 1 2)` would hand `debug` a
call of the variadic `+`.  A call whose arguments the target surface cannot
write as the same trees stays in its source surface through a local open, so the
Lisp `(define main (debug (+ 1 2)))` converts to
`main = Lisp.Notation.(debug (+ 1 2))` in the standard surface
([surfaces](surfaces.md#fallback)).  The Lisp layer's variadic macros are the
exception to printing calls unexpanded: the converter knows their expansions, so
the Lisp `(+ a b c)` converts to `a + b + c`, and `a + b + c` converts back to
`(+ a b c)`.

Conversion keeps every tree that a macro receives the same, so `Syntax.render`
gives the same text before and after: the converted `debug` call still evaluates
to `"1 + 2 = 3"`.
`Syntax.location` is the one helper that looks at how the source is laid out, so
conversion and `mlisp format` can change the line and column it reports.
`mlisp convert` lists every macro call that uses `Syntax.location`, so those
changes are visible.

## Worked examples

### Debug

```haskell
-- debugging.mlisp
macro debug (expression : Syntax) : Syntax =
  quote (unquote (Syntax.render expression ▷ Syntax.text) ⧺ " = " ⧺ show (unquote expression))
```

`debug (1 + 2)` expands to `"1 + 2" ⧺ " = " ⧺ show (1 + 2)`.  The string
literal was computed at expansion time, and `⧺` and `show` resolve in
`debugging.mlisp` whatever the caller has bound to those names.  The same macro
written in the Lisp surface uses the short quote spellings and the variadic
`⧺`, whose own call is expanded after `debug` returns:

```scheme
; debugging.mlisp, with prelude = "lisp"
(macro (debug expression)
  '(⧺ ,(Syntax.text (Syntax.render expression)) " = " (show ,expression)))
```

Called from a Lisp-surface module, `(debug (_+_ 1 2))` evaluates to
`"1 + 2 = 3"`, as the standard-surface call does.  `(debug (+ 1 2))` evaluates
to `"+ 1 2 = 3"`: its argument is a call of the variadic `+`, which `debug`
receives unexpanded, and `Syntax.render` writes it in the standard surface as an
application of `+`.  `mlisp convert` refuses this module, because the standard
surface reads the name `⧺` in a quoted tree as a part of the operator `_⧺_`; a
Lisp macro that should convert quotes `_⧺_` instead.

### Variadic arithmetic in the Lisp surface

`Lisp.Notation` cannot call a macro it defines, so `+` lives in a module that
`Lisp.Notation` imports and re-exports.  That module is written in the standard
surface, since the Lisp surface does not exist yet while it is compiled.

```haskell
-- library/lisp/variadic.mlisp
-- (+ a b c) is (a + b) + c, (+ a) is a, and (+) is 0
macro + (context : Context) (arguments : List Syntax) : Syntax =
  plus = Syntax.introduceAtUseSite context (Syntax.name "_+_")
  match arguments
    | [] ⇒ Syntax.integer 0
    | first ∷ others ⇒ foldLeft (sum next ⇒ Syntax.group [plus, sum, next]) first others
```

<!-- example: skip -->
```scheme
(+ price tax shipping)       ; (_+_ (_+_ price tax) shipping)
(+)                          ; 0
```

The macro breaks hygiene for `_+_` on purpose.  In the standard surface, `a + b`
uses whatever `_+_` is bound at the call, including a local redefinition, and
`(+ a b)` must mean the same thing.  `*`, `and` and `or` are the same macro with
another operator and another result for no arguments: `1`, `True` and `False`.
`(⧺)` with no arguments is rejected with `Syntax.reject`, since the empty value
depends on the type.

### Assert with source text

There are no statements, so `assert` takes the value to return when the
condition holds.

<!-- example: file checking.mlisp -->
```haskell
-- checking.mlisp
macro assert (condition : Syntax) (value : Syntax) : Syntax =
  message = "assertion failed at " ⧺ Syntax.location condition ⧺ ": " ⧺ Syntax.render condition
  quote (if unquote condition then unquote value else abort (unquote (Syntax.text message)))
```

```haskell
-- statistics.mlisp
open (import "checking")

average numbers =
  total = sum numbers
  count = length numbers
  assert (count > 0) (total / count)
```

`average []` aborts with `assertion failed at statistics.mlisp:7:11: count > 0`.
The message is a string literal in the expanded code, built once at expansion
time.  `if_then_else_` takes its branches as `Lazy`, so `total / count` is
evaluated only when the condition holds and the abort only when it fails.

### Deriving a show function

`deriveShow` reads a `type` declaration and returns the declaration together
with a show function for the type.  It uses the declaration's shape in the
shared tree, which matches the Lisp form
`(type (Tree a) Leaf (Node (Tree a) a (Tree a)))`.

<!-- example: file deriving.mlisp -->
```haskell
-- deriving.mlisp
macro deriveShow (context : Context) (declaration : Syntax) : Syntax = match declaration
  | Group (head ∷ header ∷ constructors) when Context.sameBinding context head (Syntax.name "type") ⇒
      showDeclaration context declaration header constructors
  | _ ⇒ Syntax.reject declaration "deriveShow expects a type declaration"

showDeclaration context declaration header constructors =
  typeName = Syntax.render (constructorName header)
  function = Syntax.introduceAtUseSite context (Syntax.name ("show" ⧺ typeName))
  quote
    unquote declaration
    unquoteSplice (map (showClause function) constructors)

-- One clause line, such as `showTree (Node field1 field2 field3) = ...`
showClause function constructor =
  name = constructorName constructor
  fields = fieldNames 1 (constructorFields constructor)
  pattern = if fields == [] then name else Syntax.group (name ∷ fields)
  quote (unquote function (unquote pattern) = unquote (showBody (Syntax.render name) fields))

-- Body of a clause: "Red", or "(Node " ⧺ show field1 ⧺ ... ⧺ ")"
showBody label fields = match fields
  | [] ⇒ Syntax.text label
  | _ ⇒ quote (unquote (foldLeft addField (Syntax.text ("(" ⧺ label)) fields) ⧺ ")")

addField text field = quote (unquote text ⧺ " " ⧺ show (unquote field))

-- Constructor or type name, written as `Red` or as `(Node ...)`
constructorName tree = match tree
  | Group (name ∷ _) ⇒ name
  | name ⇒ name

constructorFields tree = match tree
  | Group (_ ∷ fields) ⇒ fields
  | _ ⇒ []

-- Pattern variables field1, field2, and so on, one for each field
fieldNames count fields = match fields
  | [] ⇒ []
  | _ ∷ rest ⇒ Syntax.name ("field" ⧺ show count) ∷ fieldNames (count + 1) rest
```

<!-- example: value "Green (Node Leaf 1 Leaf)" -->
```haskell
-- main.mlisp
open (import "deriving")

deriveShow
  type Color = | Red | Green | Blue
deriveShow
  type Tree a = | Leaf | Node (Tree a) a (Tree a)

main = showColor Green ⧺ " " ⧺ showTree (Node Leaf 1 Leaf) -- "Green (Node Leaf 1 Leaf)"
```

A macro call can stand on a binding line when its expansion is bindings.  The
parser accepts such a line because the imported module, and with it the macro
binding, is known before the line is read.  An indented group after the call is
one argument, read as a block, and a block of one line is that line's tree.  The
expansion's lines are spliced into the enclosing block as consecutive lines of
the same recursive group, so the clause lines merge into one function by the
block rule.

Each part of the generated code gets its meaning from where its tree came from.
The constructor names in the patterns are the trees from the user's declaration,
so they resolve to the user's constructors; a name rebuilt with `Syntax.name`
would carry the macro's scopes and read as a fresh variable pattern.  `field1`
and the other pattern variables are macro-introduced, so they need no name
supply and cannot clash with anything the user wrote.  `show` and `⧺` resolve
in `deriving.mlisp`.  The function name `showColor` is the one deliberate
exception, introduced at the use site so that `main` can call it.

## Do notation

A future `do` notation for effects will be a template `syntax` rule in the
library, with no compiler support.  Each line `pattern <- action` becomes
`action >>= (pattern ⇒ rest)`, where `rest` is the translation of the following
lines, and the last line is the result.  `<-` is a literal token of the rule,
special only inside a `do` block, and the rule reads its indented group itself,
since those lines are not bindings.

<!-- example: skip -->
```haskell
main : Effect Unit
main = do
  name <- readLine
  printLine ("hi " ⧺ name)
```

As a template, `do` is invertible, so the converter prints it in every surface,
and it runs in the notation parser, so `Effect` never enters a macro.
