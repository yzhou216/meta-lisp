/-
SPDX-FileCopyrightText: 2026 Yiyu Zhou <yiyu@yiyuzhou.io>

SPDX-License-Identifier: GPL-3.0-or-later
-/

import Model.Syntax

/-!
# Evaluation

A big-step evaluator with fuel for the untyped kernel, with the interpreter's semantics: call
by value, clauses tried in order, a guard that must match its pattern, integers of arbitrary
precision with division that truncates toward zero, IEEE 754 binary64 floats, which compare by
the standard's total order, strings indexed by Unicode scalar values, and aborts that end the
program.  Every recursive call takes one unit of fuel, so evaluation
always ends, with a value, an abort, a stuck term, or no fuel left.

The functions of a block refer to each other through `Value.recursive`, which rebuilds the
block's functions each time one of them is called instead of building a cyclic environment.
-/

namespace Model

inductive Value where
  | integer (value : Int)
  | float (value : Float)
  | text (value : String)
  | constructed (constructor : Constructor) (fields : List Value)
  /-- A record, with its fields sorted by label -/
  | record (fields : List (String × Value))
  | closure (environment : List (String × Value)) (clauses : List Clause)
  /-- The function `name` of a block whose functions are `group`, which sees the block's
  values in `environment` and every function of the group -/
  | recursive (environment : List (String × Value)) (group : List (String × List Clause))
      (name : String)
  | partialApplication (function : Value) (arguments : List Value)
  | primitive (name : String)
  | constructorFunction (constructor : Constructor)
  /-- A term not yet evaluated, with the environment it is evaluated in.  The language is
  pure, so forcing it again gives the same value, and the model does not record it -/
  | thunk (environment : List (String × Value)) (term : Term)
  deriving Inhabited

abbrev Environment := List (String × Value)

/-- A field among fields sorted by label, before the first with a greater label. -/
def insertByLabel {α : Type} (field : String × α) : List (String × α) → List (String × α)
  | [] => [field]
  | first :: rest =>
    if field.1 ≤ first.1 then field :: first :: rest else first :: insertByLabel field rest

/-- Fields sorted by label, as records keep them.  The type checker sorts the types of a
record's fields the same way. -/
def sortByLabel {α : Type} : List (String × α) → List (String × α)
  | [] => []
  | field :: fields => insertByLabel field (sortByLabel fields)

/-- Why evaluation stopped without a value. -/
inductive Failure where
  /-- The program aborted, as `%abort` and division by zero do -/
  | abort (message : String)
  /-- The term has no meaning, which the type checker rules out for well-typed programs -/
  | stuck (message : String)
  | outOfFuel
  deriving Repr, Inhabited

abbrev Result := Except Failure

def stuck {α : Type} (message : String) : Result α := throw (.stuck message)

/-- The environment of a block's functions: every function of the group, seeing `values`. -/
def withGroup (values : Environment) (group : List (String × List Clause)) : Environment :=
  group.map (fun (name, _) => (name, Value.recursive values group name)) ++ values

/-- The functions of a block: its definitions whose values are lambdas. -/
def lambdasOf (definitions : List (String × Term)) : List (String × List Clause) :=
  definitions.filterMap fun (name, value) =>
    match value with
    | .lambda clauses => some (name, clauses)
    | _ => none

/-- A record's fields after an update, each with the updated value when there is one. -/
def updateFields (fields updates : List (String × Value)) : List (String × Value) :=
  fields.map fun (label, value) => (label, ((updates.find? (·.1 == label)).map (·.2)).getD value)

def lookup (environment : Environment) (name : String) : Result Value :=
  match environment.find? (·.1 == name) with
  | some (_, value) => pure value
  | none => stuck s!"`{name}` is not bound"

/-- How many arguments a function takes before it runs. -/
def primitiveArity : String → Option Nat
  | "%integer.add" | "%integer.subtract" | "%integer.multiply" | "%integer.divide"
  | "%integer.remainder" | "%float.add" | "%float.subtract" | "%float.multiply"
  | "%float.divide" | "%string.append" | "%equal" | "%compare" => some 2
  | "%integer.toString" | "%float.squareRoot" | "%float.fromInteger" | "%float.truncate"
  | "%float.toString" | "%string.length" | "%show" | "%abort" => some 1
  | "%string.slice" => some 3
  | _ => none

def Value.arity : Value → Option Nat
  | .closure _ (clause :: _) => some clause.patterns.length
  | .recursive _ group name =>
    (group.find? (·.1 == name)).bind fun (_, clauses) => clauses.head?.map (·.patterns.length)
  | .primitive name => primitiveArity name
  | .constructorFunction constructor => some constructor.arity
  | _ => none

/-- The elements of a list value, if it is one. -/
def Value.listElements : Value → Option (List Value)
  | .constructed constructor [] => if constructor.name == "%nil" then some [] else none
  | .constructed constructor [head, tail] =>
    if constructor.name == "%cons" then tail.listElements.map (head :: ·) else none
  | _ => none

mutual
  /-- Structural order: constructors by position in their type and then by fields, records by
  labels and then values, strings by code point, and floats by the IEEE 754 total order.
  Functions cannot be compared. -/
  def compare : Value → Value → Result Ordering
    | .integer left, .integer right => pure (Ord.compare left right)
    | .float left, .float right => pure (Model.Floats.totalCompare left right)
    | .text left, .text right => pure (Ord.compare left right)
    | .constructed left leftFields, .constructed right rightFields =>
      match Ord.compare left.index right.index with
      | .eq => compareAll leftFields rightFields
      | other => pure other
    | .record left, .record right =>
      match Ord.compare (left.map (·.1)) (right.map (·.1)) with
      | .eq => compareFields left right
      | other => pure other
    | _, _ => stuck "only data can be compared"

  /-- The order of the first values that differ. -/
  def compareAll : List Value → List Value → Result Ordering
    | left :: lefts, right :: rights => do
      match ← compare left right with
      | .eq => compareAll lefts rights
      | other => pure other
    | _, _ => pure .eq

  /-- The order of the first field values that differ, the labels being the same. -/
  def compareFields : List (String × Value) → List (String × Value) → Result Ordering
    | (_, left) :: lefts, (_, right) :: rights => do
      match ← compare left right with
      | .eq => compareFields lefts rights
      | other => pure other
    | _, _ => pure .eq
end

/-- A character the interpreter shows as an escape. -/
def isControl (character : Char) : Bool :=
  character.toNat < 0x20 || (0x7f ≤ character.toNat && character.toNat ≤ 0x9f)

/-- A string in literal notation, with the escapes that the reader accepts. -/
def textLiteral (text : String) : String :=
  let escaped := text.toList.map fun character =>
    match character with
    | '"' => "\\\""
    | '\\' => "\\\\"
    | '\n' => "\\n"
    | '\t' => "\\t"
    | other =>
      if isControl other then s!"\\u\{{String.ofList (Nat.toDigits 16 other.toNat)}}"
      else other.toString
  "\"" ++ String.join escaped ++ "\""

mutual
  /-- A value as the interpreter shows it, in the standard surface's literal notation. -/
  partial def display : Value → String
    | .integer value => toString value
    | .float value => Model.Floats.literal value
    | .text value => textLiteral value
    | .record [] => "{}"
    | .record fields =>
      "{ " ++ ", ".intercalate (fields.map fun (label, value) => s!"{label} = {display value}") ++
        " }"
    | value@(.constructed constructor fields) =>
      match value.listElements, fields with
      | some elements, _ => "[" ++ ", ".intercalate (elements.map display) ++ "]"
      | none, [first, second] =>
        if constructor.name == "_,_" then s!"({display first}, {display second})"
        else " ".intercalate (constructor.name :: fields.map argument)
      | none, _ => " ".intercalate (constructor.name :: fields.map argument)
    | _ => "<function>"

  /-- A constructor's field, in parentheses when it is itself an application or negative, as a
  float is when its sign bit is set. -/
  partial def argument (value : Value) : String :=
    let parenthesized := match value with
      | .constructed constructor (_ :: _) =>
        value.listElements.isNone && constructor.name != "_,_"
      | .integer integer => integer < 0
      | .float float => Model.Floats.isSignNegative float
      | _ => false
    if parenthesized then s!"({display value})" else display value
end

def integerOf : Value → Result Int
  | .integer value => pure value
  | _ => stuck "an integer was expected"

def floatOf : Value → Result Float
  | .float value => pure value
  | _ => stuck "a float was expected"

def textOf : Value → Result String
  | .text value => pure value
  | _ => stuck "a string was expected"

/-- A position in a string, which must be within it. -/
def position (text : String) (index : Int) : Result Nat :=
  if 0 ≤ index ∧ index.toNat ≤ text.length then pure index.toNat
  else throw (.abort s!"the index {index} is outside a string of length {text.length}")

/-- A primitive applied to as many arguments as it takes. -/
def primitive (name : String) (arguments : List Value) : Result Value :=
  match name, arguments with
  | "%integer.add", [a, b] => do pure (.integer ((← integerOf a) + (← integerOf b)))
  | "%integer.subtract", [a, b] => do pure (.integer ((← integerOf a) - (← integerOf b)))
  | "%integer.multiply", [a, b] => do pure (.integer ((← integerOf a) * (← integerOf b)))
  | "%integer.divide", [a, b] => do
    let divisor ← integerOf b
    if divisor == 0 then throw (.abort "division by zero")
    pure (.integer ((← integerOf a).tdiv divisor))
  | "%integer.remainder", [a, b] => do
    let divisor ← integerOf b
    if divisor == 0 then throw (.abort "division by zero")
    pure (.integer ((← integerOf a).tmod divisor))
  | "%integer.toString", [a] => do pure (.text (toString (← integerOf a)))
  | "%float.add", [a, b] => do pure (.float ((← floatOf a) + (← floatOf b)))
  | "%float.subtract", [a, b] => do pure (.float ((← floatOf a) - (← floatOf b)))
  | "%float.multiply", [a, b] => do pure (.float ((← floatOf a) * (← floatOf b)))
  | "%float.divide", [a, b] => do pure (.float ((← floatOf a) / (← floatOf b)))
  | "%float.squareRoot", [a] => do pure (.float (← floatOf a).sqrt)
  | "%float.fromInteger", [a] => do pure (.float (Model.Floats.ofInteger (← integerOf a)))
  | "%float.truncate", [a] => do
    let value ← floatOf a
    match Model.Floats.truncate value with
    | some integer => pure (.integer integer)
    | none => throw (.abort s!"{Model.Floats.literal value} has no integer part")
  | "%float.toString", [a] => do pure (.text (Model.Floats.literal (← floatOf a)))
  | "%string.append", [a, b] => do pure (.text ((← textOf a) ++ (← textOf b)))
  | "%string.length", [a] => do pure (.integer (← textOf a).length)
  | "%string.slice", [a, start, stop] => do
    let text ← textOf a
    let first ← position text (← integerOf start)
    let last ← position text (← integerOf stop)
    if first > last then
      throw (.abort s!"a slice cannot start at {first} and end at {last}")
    pure (.text (String.ofList ((text.toList.drop first).take (last - first))))
  | "%equal", [a, b] => do pure (.integer (if (← compare a b) == .eq then 1 else 0))
  | "%compare", [a, b] => do
    pure (.integer (match ← compare a b with | .lt => -1 | .eq => 0 | .gt => 1))
  | "%show", [a] => pure (.text (display a))
  | "%abort", [message] => do throw (.abort (← textOf message))
  | _, _ => stuck s!"the model does not know the primitive `{name}`"

mutual
  /-- The bindings a pattern makes when it matches a value. -/
  def matchPattern : Pattern → Value → Option Environment
    | .wildcard, _ => some []
    | .variable name, value => some [(name, value)]
    | .integer expected, .integer value => if expected == value then some [] else none
    | .float expected, .float value =>
      if Model.Floats.totalCompare expected value == .eq then some [] else none
    | .text expected, .text value => if expected == value then some [] else none
    | .constructor expected arguments, .constructed constructor fields =>
      if expected.name == constructor.name then matchAll arguments fields else none
    | .as name pattern, value => (matchPattern pattern value).map ((name, value) :: ·)
    | .or alternatives, value => matchFirst alternatives value
    | _, _ => none

  def matchAll : List Pattern → List Value → Option Environment
    | [], [] => some []
    | pattern :: patterns, value :: values =>
      match matchPattern pattern value, matchAll patterns values with
      | some first, some others => some (first ++ others)
      | _, _ => none
    | _, _ => none

  def matchFirst : List Pattern → Value → Option Environment
    | [], _ => none
    | alternative :: alternatives, value =>
      (matchPattern alternative value).orElse fun _ => matchFirst alternatives value
end

mutual
  def eval : Nat → Environment → Term → Result Value
    | 0, _, _ => throw .outOfFuel
    | fuel + 1, environment, term =>
      match term with
      | .variable name => lookup environment name
      | .integer value => pure (.integer value)
      | .float value => pure (.float value)
      | .text value => pure (.text value)
      | .constructor constructor =>
        pure (if constructor.arity == 0 then .constructed constructor []
          else .constructorFunction constructor)
      | .primitive name => pure (.primitive name)
      | .lambda clauses => pure (.closure environment clauses)
      | .apply function arguments => do
        let function ← eval fuel environment function
        let arguments ← evalAll fuel environment arguments
        apply fuel function arguments
      | .block definitions body => do
        let group := lambdasOf definitions
        let values ← evalBlock fuel environment group definitions
        eval fuel (withGroup values group) body
      | .record fields => do
        let values ← evalFields fuel environment fields
        pure (.record (sortByLabel values))
      | .field record label => do
        match ← eval fuel environment record with
        | .record fields => lookup fields label
        | _ => stuck s!"`{label}` is projected from a value that is not a record"
      | .update record updates => do
        let record ← eval fuel environment record
        let updates ← evalFields fuel environment updates
        match record with
        | .record fields =>
          if updates.all fun (label, _) => fields.any (·.1 == label) then
            pure (.record (updateFields fields updates))
          else stuck "an update names a field the record does not have"
        | _ => stuck "a value that is not a record is updated"
      | .delay inner => pure (.thunk environment inner)
      | .force inner => do
        match ← eval fuel environment inner with
        | .thunk saved term => eval fuel saved term
        | value => pure value

  def evalAll : Nat → Environment → List Term → Result (List Value)
    | 0, _, _ => throw .outOfFuel
    | _ + 1, _, [] => pure []
    | fuel + 1, environment, term :: terms => do
      let first ← eval fuel environment term
      let others ← evalAll fuel environment terms
      pure (first :: others)

  /-- Fields in the order they are written. -/
  def evalFields : Nat → Environment → List (String × Term) → Result (List (String × Value))
    | 0, _, _ => throw .outOfFuel
    | _ + 1, _, [] => pure []
    | fuel + 1, environment, (label, term) :: fields => do
      let first ← eval fuel environment term
      let others ← evalFields fuel environment fields
      pure ((label, first) :: others)

  /-- The values of a block in order, each seeing the values before it and the block's
  functions. -/
  def evalBlock : Nat → Environment → List (String × List Clause) → List (String × Term) →
      Result Environment
    | 0, _, _, _ => throw .outOfFuel
    | _ + 1, values, _, [] => pure values
    | fuel + 1, values, group, (_, .lambda _) :: definitions =>
      evalBlock fuel values group definitions
    | fuel + 1, values, group, (name, term) :: definitions => do
      let value ← eval fuel (withGroup values group) term
      evalBlock fuel ((name, value) :: values) group definitions

  /-- A function applied to arguments: a call when they are as many as it takes, a partial
  application when they are fewer, and a call whose result takes the rest when they are
  more. -/
  def apply : Nat → Value → List Value → Result Value
    | 0, _, _ => throw .outOfFuel
    | _ + 1, function, [] => pure function
    | fuel + 1, .partialApplication function earlier, arguments =>
      apply fuel function (earlier ++ arguments)
    | fuel + 1, function, arguments =>
      match function.arity with
      | none => stuck "a value that is not a function is applied"
      | some arity =>
        if arguments.length < arity then pure (.partialApplication function arguments)
        else do
          let result ← call fuel function (arguments.take arity)
          apply fuel result (arguments.drop arity)

  /-- A function called with exactly as many arguments as it takes. -/
  def call : Nat → Value → List Value → Result Value
    | 0, _, _ => throw .outOfFuel
    | fuel + 1, function, arguments =>
      match function with
      | .closure environment clauses => clauses' fuel environment clauses arguments
      | .recursive values group name =>
        match group.find? (·.1 == name) with
        | some (_, clauses) => clauses' fuel (withGroup values group) clauses arguments
        | none => stuck s!"`{name}` is not a function of its group"
      | .primitive name => primitive name arguments
      | .constructorFunction constructor => pure (.constructed constructor arguments)
      | _ => stuck "a value that is not a function is called"

  /-- The first clause whose patterns match the arguments and whose guard holds. -/
  def clauses' : Nat → Environment → List Clause → List Value → Result Value
    | 0, _, _, _ => throw .outOfFuel
    | _ + 1, _, [], _ => throw (.abort "no clause of this function matches its arguments")
    | fuel + 1, environment, .mk patterns guard body :: others, arguments =>
      match matchAll patterns arguments with
      | none => clauses' fuel environment others arguments
      | some bindings =>
        let inner := bindings ++ environment
        match guard with
        | none => eval fuel inner body
        | some (condition, pattern) => do
          match matchPattern pattern (← eval fuel inner condition) with
          | some more => eval fuel (more ++ inner) body
          | none => clauses' fuel environment others arguments
end

/-- The fuel `run` gives a program, far more than any test program needs. -/
def fuel : Nat := 1000000000

/-- The value of a module's `main`. -/
def run (module : Term) : Result Value := do
  match ← eval fuel [] module with
  | .record fields => lookup fields "main"
  | _ => stuck "a module's value is a record"

end Model
