/-
SPDX-FileCopyrightText: 2026 Yiyu Zhou <yiyu@yiyuzhou.io>

SPDX-License-Identifier: GPL-3.0-or-later
-/

/-!
# S-expressions

`mlisp expand` prints a module's kernel terms as s-expressions: names, integers, strings and
parenthesized groups.  This reader takes that output apart.  It is not a model of the reader in
`crates/reader`, which reads every surface; it only reads what `mlisp expand` prints.
-/

namespace Model

/-- An s-expression as `mlisp expand` prints it. -/
inductive Sexp where
  | atom (name : String)
  | integer (value : Int)
  /-- A float literal, kept as written; `Model.Floats.ofLiteral` gives its value -/
  | float (spelling : String)
  | text (value : String)
  | group (items : List Sexp)
  deriving Repr, Inhabited, BEq

namespace Sexp

/-- Whether a character ends a name or number. -/
def isDelimiter (character : Char) : Bool :=
  character.isWhitespace || character == '(' || character == ')' || character == '"'

/-- The value of hexadecimal digits, as in the escape `\u{e9}`. -/
def hexadecimal (digits : List Char) : Option Nat :=
  digits.foldl
    (fun value digit =>
      value.bind fun value =>
        let lower := digit.toLower
        if lower.isDigit then some (value * 16 + (lower.toNat - '0'.toNat))
        else if 'a' ≤ lower ∧ lower ≤ 'f' then some (value * 16 + (lower.toNat - 'a'.toNat + 10))
        else none)
    (if digits.isEmpty then none else some 0)

/-- The rest of a string literal after its opening quote, with the escapes the reader
accepts, and what follows the closing quote. -/
partial def readText (characters : List Char) (read : String) :
    Except String (String × List Char) :=
  match characters with
  | [] => .error "a string literal is not closed"
  | '"' :: rest => .ok (read, rest)
  | '\\' :: 'n' :: rest => readText rest (read.push '\n')
  | '\\' :: 't' :: rest => readText rest (read.push '\t')
  | '\\' :: '"' :: rest => readText rest (read.push '"')
  | '\\' :: '\\' :: rest => readText rest (read.push '\\')
  | '\\' :: 'u' :: '{' :: rest =>
    let digits := rest.takeWhile (· != '}')
    match hexadecimal digits with
    | some code => readText ((rest.dropWhile (· != '}')).drop 1) (read.push (Char.ofNat code))
    | none => .error "a `\\u{...}` escape needs hexadecimal digits"
  | '\\' :: other :: _ => .error s!"`\\{other}` is not an escape"
  | character :: rest => readText rest (read.push character)

/-- A name or a number.  The kernel has no negative literals, so `-1` is a name. -/
def classify (spelling : String) : Sexp :=
  if !spelling.isEmpty && spelling.all Char.isDigit then
    .integer spelling.toInt!
  else if spelling.front.isDigit then
    .float spelling
  else
    .atom spelling

mutual
  /-- One s-expression from the front of the input, and the input after it. -/
  partial def readOne (characters : List Char) : Except String (Sexp × List Char) :=
    match characters.dropWhile Char.isWhitespace with
    | [] => .error "the input ended where an s-expression was expected"
    | '(' :: rest => do
      let (items, rest) ← readMany rest
      .ok (.group items, rest)
    | ')' :: _ => .error "a closing parenthesis has no opening one"
    | '"' :: rest => do
      let (value, rest) ← readText rest ""
      .ok (.text value, rest)
    | input =>
      let spelling := input.takeWhile (fun character => !isDelimiter character)
      .ok (classify (String.ofList spelling), input.drop spelling.length)

  /-- The s-expressions of a group up to its closing parenthesis, and the input after it. -/
  partial def readMany (characters : List Char) : Except String (List Sexp × List Char) :=
    match characters.dropWhile Char.isWhitespace with
    | [] => .error "a group is not closed"
    | ')' :: rest => .ok ([], rest)
    | input => do
      let (first, rest) ← readOne input
      let (others, rest) ← readMany rest
      .ok (first :: others, rest)
end

/-- The one s-expression that a whole text holds. -/
def read (input : String) : Except String Sexp := do
  let (sexp, rest) ← readOne input.toList
  if (rest.dropWhile Char.isWhitespace).isEmpty then .ok sexp
  else .error "the input goes on after its s-expression"

end Sexp

end Model
