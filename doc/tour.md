<!--
SPDX-FileCopyrightText: 2026 Yiyu Zhou <yiyu@yiyuzhou.io>

SPDX-License-Identifier: GPL-3.0-or-later
-->

# A tour of Meta Lisp

Meta Lisp is a pure functional language with ML semantics and Lisp structure.
Programs have static inferred types, algebraic data types and pattern matching,
and every keyword and operator in them comes from a library that the program can
change.  Most examples below use the standard surface, and most sections end
with the same code in the Lisp surface.  [Goals](goals.md) explains why the
language looks the way it does.

## Values and main

A program is a file with the extension `.mlisp`.  Its `main` is a value, and
`mlisp run` evaluates it and prints the result.

```haskell
-- hello.mlisp
main = "Hello, world"
```

```text
$ mlisp run hello.mlisp
"Hello, world"
```

There is no input or output yet, so a program computes one value.  Literals are
integers (`42`, arbitrary precision), floats (`3.14`, `6.02e23`), strings
(`"line\n"`) and the constructors `True` and `False`.  A negative number is
written with prefix minus, `- 1`.  Comments start with `--`.

A project has a manifest, `mlisp.toml`, which chooses the prelude that supplies
the syntax:

```toml
prelude = "standard"
```

In the Lisp surface (`prelude = "lisp"`), comments start with `;`:

```scheme
(define main "Hello, world")    ; Same program
```

## Definitions and blocks

A definition is `name = value`.  An indented group of lines is a block: every
line but the last is a binding, and the last line is the block's value.

```haskell
boxVolume =
  width = 3
  height = 4
  depth = 5
  width * height * depth
```

A block is nested lets.  `boxVolume` is
`%let width ... (%let height ... (%let depth ... (width * height * depth)))` in
kernel terms, so there are no statements anywhere.  Consecutive definitions in a
block form one recursive group and may refer to each other in any order.
Defining the same name twice in one group is an error, and a nested block may
shadow an outer name.

`where` puts helper definitions after the expression that uses them:

```haskell
sumOfSquares a b = square a + square b
  where square x = x * x
```

A file is a block too.  When it ends in bindings, as `hello.mlisp` does, its
value is a record of those bindings, and that record is the module
([modules](modules.md)).

```scheme
(define boxVolume
  (let ((width 3) (height 4) (depth 5))
    (* width height depth)))
```

## Functions

A definition with parameters defines a function.  Types are inferred, and a
signature is optional.

```haskell
double : Integer -> Integer
double x = x * 2

add x y = x + y
increment = add 1                         -- Currying: add takes one argument at a time
```

A lambda lists its patterns before `=>`.  A lambda with several clauses starts
each clause with `|`, like OCaml's `function`:

```haskell
triple = x => x * 3
midpoint = x y => (x + y) / 2
valueOrZero = | None => 0 | Some value => value
```

There is no `fn` and no `lambda` keyword.  A function can also be defined by
clauses on consecutive lines, which merge into one multi-clause function:

```haskell
factorial 0 = 1
factorial n = n * factorial (n - 1)
```

An operator's name is a value, so `_+_` can be passed like any function, and
`|>` feeds a value into a pipeline:

<!-- example: continues functions:1 -->
```haskell
total = [1, 2, 3] |> map double |> foldLeft _+_ 0     -- 12
```

The language has proper tail calls, and recursion is its only way to loop.

```scheme
(signature double (-> Integer Integer))
(define (double x) (* x 2))
(define (add x y) (+ x y))
(define increment (add 1))
(define triple (lambda (x) (* x 3)))
(define valueOrZero (match-lambda (None 0) ((Some value) value)))
(define factorial
  ([0] 1)
  ([n] (* n (factorial (- n 1)))))
```

## Data types and match

`type` declares an algebraic data type.  Each constructor starts with `|`.

```haskell
type Shape =
  | Square Integer
  | Rectangle Integer Integer

area shape = match shape
  | Square side => side * side
  | Rectangle width height => width * height
```

`match` is an ordinary function: `match subject clauses = clauses subject`.  Its
second argument is a multi-clause lambda.  Types take parameters, and clauses
take guards with `when`:

```haskell
type Tree a = | Leaf | Node (Tree a) a (Tree a)

insert item tree = match tree
  | Leaf => Node Leaf item Leaf
  | Node left value right when item < value => Node (insert item left) value right
  | Node left value right when item > value => Node left value (insert item right)
  | node => node
```

The compiler rejects a match that misses a case and reports a clause that can
never match.  A name in a pattern is a constructor if a constructor of that name
is in scope, and a new variable otherwise, so a misspelled `Nnoe` would bind a
variable and make the following clauses unreachable.  The error suggests the
constructor `None`.

The prelude defines `Boolean`, `Option a` (`None`, `Some`), `Result error value`
(`Failure`, `Success`), `List a`, and pairs, written `(a, b)`.
[Types](types.md) covers inference, exhaustiveness and the rest of the type
system.

```scheme
(type Shape (Square Integer) (Rectangle Integer Integer))
(type (Tree a) Leaf (Node (Tree a) a (Tree a)))

(define (area shape)
  (match shape
    ((Square side) (* side side))
    ((Rectangle width height) (* width height))))
```

## Lists and records

List literals use brackets, and `::` adds an element at the front.  Both work in
patterns.

```haskell
numbers = [1, 2, 3]
sameNumbers = 1 :: 2 :: 3 :: []

addAll list = match list
  | [] => 0
  | first :: rest => first + addAll rest

names = List.append ["Ada"] ["Alan", "Grace"]
```

A record is a set of named fields in braces.  `.` projects a field and binds
tighter than application, so `show person.age` is `show (person.age)`.  `with`
builds an updated copy, and a field written without a value takes a variable of
the same name.

```haskell
ada = { name = "Ada", age = 36 }
older = { ada with age = 37 }
point x y = { x, y }

greet person = (if person.formal then "Dr. " else "") ++ person.name
```

Records are structural.  `greet` accepts any record with the two fields it uses;
its inferred type is `{ formal : Boolean, name : String | rest } -> String`.
The empty record `{}` is the unit value.

```scheme
(define numbers (list 1 2 3))
(define ada (record (name "Ada") (age 36)))
(define (greet person)
  (++ (if person.formal "Dr. " "") person.name))
```

## Operators are library functions

Every operator is a function with a mixfix name, defined in the prelude with a
fixity declaration.  `_+_` is the integer addition primitive, and its precedence
comes from one line:

<!-- example: skip -->
```haskell
_+_ = %integer.add
infix left 6 _+_ _-_
```

Higher levels bind tighter, and application binds tighter than every operator.
The standard prelude declares these levels:

| Level | Names | Associativity |
|---|---|---|
| 0 | `_,_` | right |
| 0 | `if_then_else_` | prefix |
| 1 | `_\|>_` | left |
| 2 | `_\|\|_` | right |
| 3 | `_&&_` | right |
| 4 | `_==_` `_!=_` `_<_` `_<=_` `_>_` `_>=_` | none |
| 5 | `_::_` `_++_` | right |
| 6 | `_+_` `_-_` | left |
| 7 | `_*_` `_/_` | left |
| 9 | `_>>_` `_<<_` | right |
| 10 | `-_` | prefix |

[Notation](notation.md) covers fixity declarations in full.  A new operator is a
fixity line and a definition with a mixfix left-hand side:

```haskell
infix left 6 _<+>_
a <+> b = { x = a.x + b.x, y = a.y + b.y }
```

Fixity belongs to the spelling, and it is a binding like any other, so it is
scoped.  Redefining `+` in a block keeps its precedence, and redeclaring its
fixity keeps its meaning:

```haskell
greeting =
  x + y = x ++ y                          -- Local _+_ joins strings
  "Hello, " + "world"                     -- "Hello, world"

regrouped =
  infix left 8 _+_                        -- Local _+_ binds tighter than _*_
  1 + 2 * 3                               -- (1 + 2) * 3, which is 9
```

Outside those blocks, `+` is the prelude's addition again.  `hide` removes a
name or a rule from the rest of a block, and `alias plus _+_` copies a value
together with its fixity.  Chaining a non-associative operator, as in
`a == b == c`, is a parse error.

The Lisp surface turns mixfix parsing off, so operators are plain prefix names
there and fixity has no effect.  An unbound name such as `<` means the mixfix
name it starts, `_<_`.  `+`, `*`, `++`, `and` and `or` are macros that take any
number of arguments, and they use whatever `_+_` and the others mean at the
call:

<!-- example: skip -->
```scheme
(* (+ 1 2) 3)                         ; 9
(let ((_+_ (lambda (x y) (++ x y))))
  (+ "Hello, " "world"))              ; "Hello, world"
```

## If is a function

`if_then_else_` is a mixfix function in the prelude.  Its branches have type
`Lazy a`, so the argument is wrapped in a thunk at the call and only the chosen
branch is evaluated:

```haskell
if_then_else_ : Boolean -> Lazy a -> Lazy a -> a
if True  then t else _ = t
if False then _ else e = e
```

`if` has prefix level 0, and its last hole is open, so `else if` chains need no
special case:

```haskell
sign n = if n < 0 then - 1 else if n == 0 then 0 else 1
```

`&&` and `||` are functions with a `Lazy` second parameter in the same way.
Inferred types never introduce `Lazy`, so a function of your own needs a written
signature to take lazy parameters.  This conditional operator would evaluate
both branches without its signature, and `average []` would divide by zero:

```haskell
infix right 1 _?_:_
_?_:_ : Boolean -> Lazy a -> Lazy a -> a
condition ? yes : no = if condition then yes else no

average list = count == 0 ? 0 : sum list / count
  where count = length list
```

Level 2 places `?` below `&&` and the comparisons, so `count == 0` needs no
parentheses.  It shares the level with `||`, which is also right associative.

A thunk is evaluated at most once and its value is remembered, which is safe
because nothing can observe the difference.

```scheme
(define (sign n)
  (cond
    ((< n 0) (negate 1))
    ((== n 0) 0)
    (otherwise 1)))
```

## Modules

A file that ends in bindings is a module, and its value is a record of those
bindings, including its types, fixity declarations and syntax rules.

<!-- example: file stack.mlisp -->
```haskell
-- stack.mlisp
type Stack a = | Empty | Push a (Stack a)

empty = Empty
push item stack = Push item stack

pop stack = match stack
  | Empty => None
  | Push item rest => Some (item, rest)
```

`import` is a prelude function that compiles a file and returns its record.  Its
fields are reached with `.`, and `open` brings them, with their notation, into
scope for the rest of a block.  `Module.( ... )` opens a module for one
expression:

```haskell
-- main.mlisp
Stack = import "stack"

oneTwo = Stack.push 2 (Stack.push 1 Stack.empty)

fromList items =
  open Stack
  foldLeft (stack item => push item stack) empty items

circleArea radius = Float.(pi * radius * radius)
```

Integer arithmetic is the default, and float arithmetic lives in the `Float`
module, so `circleArea` uses a local open.  The import graph must be acyclic,
because a module's notations must be known before the code that imports it can
be read.  [Modules](modules.md) covers `hide`, notation export and the rules for
conflicting fixity.

<!-- example: skip -->
```scheme
(define Stack (import "stack"))
(define oneTwo (Stack.push 2 (Stack.push 1 Stack.empty)))

(open Float)                          ; Float operators for the rest of the file
(define (circleArea radius) (* pi radius radius))
```

## The Lisp surface and mixing surfaces

A Lisp-surface file reads as fully parenthesized forms and shares the standard
surface's values: the same `map`, `List`, `_+_` and `Option`.  Both surfaces
produce the same tree, so a program means the same thing in either.

```scheme
; tree.mlisp, with prelude = "lisp"
(type (Tree a) Leaf (Node (Tree a) a (Tree a)))

(define insert                        ; Brackets hold one pattern per argument
  ([item Leaf] (Node Leaf item Leaf))
  ([item (Node left value right)]
     (cond
       ((< item value) (Node (insert item left) value right))
       ((> item value) (Node left value (insert item right)))
       (otherwise      (Node left value right)))))
```

Surfaces mix at three sizes.  A binding line `open Lisp.Notation` switches the
rest of a file or block, and `Lisp.Notation.( ... )` switches one expression.
`Standard.Notation.( ... )` goes the other way.  Only the syntax changes; every
name keeps its value.

```haskell
people = Lisp.Notation.(
  (list
    (record (name "Ada") (age 36))
    (record (name "Alan") (age 41))))

ages = map (person => person.age) people
```

The convention is one surface per module, with inline switches for small
embedded pieces such as data tables.  `mlisp convert --to lisp file.mlisp` and
`--to standard` rewrite a file in the other surface, keeping its comments.
[Surfaces](surfaces.md) covers both surfaces and conversion.

## Macros in brief

A `syntax` rule adds notation from a template.  This one line adds a `lambda`
keyword:

```haskell
syntax expression "lambda" patterns:pattern+ "=>" body:expression = patterns => body
```

A procedural macro is a function from `Syntax` to `Syntax`, run by the compiler.
It must be defined in a module that the calling module imports:

<!-- example: file debugging.mlisp -->
```haskell
-- debugging.mlisp
macro debug (expression : Syntax) : Syntax =
  quote (unquote (Syntax.render expression |> Syntax.text) ++ " = " ++ show (unquote expression))
```

<!-- example: value "1 + 2 = 3" -->
```haskell
-- main.mlisp
open (import "debugging")
main = debug (1 + 2)                      -- "1 + 2 = 3"
```

Macros are hygienic, so the `show` and `++` in `debug` mean what they mean in
`debugging.mlisp`, whatever `main.mlisp` binds.  A macro cannot read files or
the clock, so compile time is as pure as run time.  Its argument is syntax,
though, so `debug (1 + 2)` and `debug 3` give different strings.
[Macros](macros.md) covers quoting, hygiene and phases, and
[notation](notation.md) covers `syntax` rules.

```scheme
(macro (debug expression)
  '(++ ,(Syntax.text (Syntax.render expression)) " = " (show ,expression)))
```

## What is not in the language yet

Effects are not in the language yet.  `main` is a value, and there is no input
or output.  When effects arrive they will be ordinary values, and `do` will be a
library `syntax` rule over `_>>=_`:

<!-- example: skip -->
```haskell
main : Effect Unit
main = do
  name <- readLine
  printLine ("hi " ++ name)
```

Overloading is undecided.  Until it is settled, `+` and the other arithmetic
operators work on `Integer`, float arithmetic needs `Float.( ... )` or
`open Float`, and `==` and `<` are built in for every type that contains no
functions.  Comparing two functions is a type error.

First-class modules with type members, a compiled backend and a language server
come later.  [Open questions](open-questions.md) lists what is still undecided,
including how effects will work.
