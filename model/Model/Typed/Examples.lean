/-
SPDX-FileCopyrightText: 2026 Yiyu Zhou <yiyu@yiyuzhou.io>

SPDX-License-Identifier: GPL-3.0-or-later
-/

import Model.Floats
import Model.Typed.Erase

/-!
# Examples

Typed programs that the checker accepts, whose erasures compute the expected values in the
untyped evaluator, and ill-typed programs that it rejects.  The `#guard` commands run when the
model is built, so a change that breaks one fails the build.
-/

namespace Model.Typed.Examples

open Model.Typed

def integerOperation (name : String) (left right : Term) : Term :=
  .apply (.primitive name []) [left, right]

/-- `factorial n = if n == 0 then 1 else n * factorial (n - 1)`, by clauses. -/
def factorial : Term :=
  .block
    [.functions [.mk "factorial" (.mono (.arrow .integer .integer))
      (.lambda [.integer] .integer
        [.plain [.integer 0] (.integer 1),
         .plain [.variable "n"]
           (integerOperation "%integer.multiply" (.variable "n" [])
             (.apply (.variable "factorial" [])
               [integerOperation "%integer.subtract" (.variable "n" []) (.integer 1)]))])]]
    (.apply (.variable "factorial" []) [.integer 20])

/-- An option type, a polymorphic function on it, and a record. -/
def option : DataType :=
  { name := "Option", parameters := ["a"],
    constructors := [("None", []), ("Some", [.variable "a"])] }

def withDefault : Term :=
  .block
    [.functions [.mk "withDefault"
        { variables := ["a"], body := arrows [.variable "a", .data "Option" (.cons (.variable "a") .nil)] (.variable "a") }
        (.lambda [.variable "a", .data "Option" (.cons (.variable "a") .nil)] (.variable "a")
          [.plain [.wildcard, .constructor "Some" [.variable "x"]] (.variable "x" []),
           .plain [.variable "fallback", .constructor "None" []] (.variable "fallback" [])])],
     .value (.mk "found" (.mono .integer)
       (.apply (.variable "withDefault" [.integer])
         [.integer 0, .apply (.constructor "Some" [.integer]) [.integer 7]]))]
    (.record [.mk "found" (.variable "found" []),
              .mk "missing" (.apply (.variable "withDefault" [.string])
                [.text "none", .constructor "None" [.string]])])

def empty (data : List DataType) : Context := { data, values := [] }

/-- The value a typed program computes when its erasure runs. -/
def run (data : List DataType) (term : Term) : Model.Result Model.Value :=
  Model.eval Model.fuel [] (term.erase data)

#guard infer (empty []) factorial == some .integer
#guard match run [] factorial with
  | .ok (.integer 2432902008176640000) => true
  | _ => false

#guard infer (empty [option]) withDefault ==
  some (.record (.cons "found" .integer (.cons "missing" .string .nil)))
#guard match run [option] withDefault with
  | .ok value => Model.display value == "{ found = 7, missing = \"none\" }"
  | _ => false

-- A value cannot refer to itself, so `ones = ones` does not check
#guard infer (empty [])
    (.block [.value (.mk "ones" (.mono .integer) (.variable "ones" []))] (.variable "ones" [])) ==
  none

-- Applying an integer is a type error
#guard infer (empty []) (.apply (.integer 1) [.integer 2]) == none

/-- A polymorphic value, the identity, used at two types. -/
def identity : Term :=
  .block
    [.value (.mk "identity" { variables := ["a"], body := .arrow (.variable "a") (.variable "a") }
      (.lambda [.variable "a"] (.variable "a") [.plain [.variable "x"] (.variable "x" [])]))]
    (.record [.mk "number" (.apply (.variable "identity" [.integer]) [.integer 1]),
              .mk "text" (.apply (.variable "identity" [.string]) [.text "one"])])

#guard infer (empty []) identity ==
  some (.record (.cons "number" .integer (.cons "text" .string .nil)))
#guard match run [] identity with
  | .ok value => Model.display value == "{ number = 1, text = \"one\" }"
  | _ => false

/-- A definition that generalizes a type variable that its context has fixed: inside
`f : ∀a. a → integer`, the parameter `x` has the type `a`, and `y = x` cannot claim every type.
Were it accepted, `f [string] "s"` would add a string to an integer. -/
def capturing : Term :=
  .block
    [.functions [.mk "f" { variables := ["a"], body := .arrow (.variable "a") .integer }
      (.lambda [.variable "a"] .integer
        [.plain [.variable "x"]
          (.block [.value (.mk "y" { variables := ["a"], body := .variable "a" } (.variable "x" []))]
            (integerOperation "%integer.add" (.variable "y" [.integer]) (.integer 1)))])]]
    (.apply (.variable "f" [.string]) [.text "s"])

#guard infer (empty []) capturing == none

-- Data types whose constructors mention only their parameters are well formed
#guard dataWellFormed [option]

/-- The option type marked as admitting equality, which its fields allow. -/
def equatableOption : DataType := { option with equality := true }

/-- Comparing two options of integers, which gives 0 since they differ. -/
def sameOptions : Term :=
  .apply (.primitive "%equal" [.data "Option" (.cons .integer .nil)])
    [.apply (.constructor "Some" [.integer]) [.integer 1], .constructor "None" [.integer]]

#guard dataWellFormed [equatableOption]
#guard infer (empty [equatableOption]) sameOptions == some .integer
#guard match run [equatableOption] sameOptions with
  | .ok (.integer 0) => true
  | _ => false

-- Without the mark, the option type does not admit equality
#guard infer (empty [option]) sameOptions == none

-- A data type with a function field cannot claim equality
def functionBox : DataType :=
  { name := "Box", parameters := [], constructors := [("Box", [arrows [.integer] .integer])],
    equality := true }

#guard !dataWellFormed [functionBox]

-- Functions cannot be compared
#guard infer (empty []) (.primitive "%compare" [arrows [.integer] .integer]) == none

/-- A comparison at a type variable that the scheme marks. -/
def same : Term :=
  .block
    [.value (.mk "same"
      { variables := ["a"], body := arrows [.variable "a", .variable "a"] .integer,
        equatable := [true] }
      (.lambda [.variable "a", .variable "a"] .integer
        [.plain [.variable "x", .variable "y"]
          (.apply (.primitive "%equal" [.variable "a"]) [.variable "x" [], .variable "y" []])]))]
    (.apply (.variable "same" [.string]) [.text "x", .text "x"])

#guard infer (empty []) same == some .integer
#guard match run [] same with
  | .ok (.integer 1) => true
  | _ => false

-- The same definition used at a function type does not check
#guard infer (empty [])
  (.block [.value (.mk "same"
      { variables := ["a"], body := arrows [.variable "a", .variable "a"] .integer,
        equatable := [true] }
      (.lambda [.variable "a", .variable "a"] .integer
        [.plain [.variable "x", .variable "y"]
          (.apply (.primitive "%equal" [.variable "a"]) [.variable "x" [], .variable "y" []])]))]
    (.variable "same" [arrows [.integer] .integer])) == none
#guard !dataWellFormed [{ name := "Box", parameters := [], constructors := [("Box", [.variable "d"])] }]

def floatOperation (name : String) (left right : Term) : Term :=
  .apply (.primitive name []) [left, right]

/-- A float from its literal, which the examples' literals all are. -/
def float (spelling : String) : Term :=
  .float ((Model.Floats.ofLiteral spelling).getD 0)

/-- `hypotenuse a b = squareRoot (a * a + b * b)`, applied to 3 and 4, and the integer part of
its result, shown. -/
def hypotenuse : Term :=
  .block
    [.value (.mk "hypotenuse" (.mono (arrows [.float, .float] .float))
      (.lambda [.float, .float] .float
        [.plain [.variable "a", .variable "b"]
          (.apply (.primitive "%float.squareRoot" [])
            [floatOperation "%float.add"
              (floatOperation "%float.multiply" (.variable "a" []) (.variable "a" []))
              (floatOperation "%float.multiply" (.variable "b" []) (.variable "b" []))])]))]
    (.record
      [.mk "length" (.apply (.variable "hypotenuse" []) [float "3.0", float "4.0"]),
       .mk "whole" (.apply (.primitive "%float.truncate" [])
         [.apply (.variable "hypotenuse" []) [float "1.0", float "1.0"]])])

#guard infer (empty []) hypotenuse ==
  some (.record (.cons "length" .float (.cons "whole" .integer .nil)))
#guard match run [] hypotenuse with
  | .ok value => Model.display value == "{ length = 5.0, whole = 1 }"
  | _ => false

-- Floats admit equality, and a float pattern matches a float
#guard infer (empty []) (.apply (.primitive "%compare" [.float]) [float "0.1", float "0.2"]) ==
  some .integer
#guard infer (empty [])
  (.lambda [.float] .string [.plain [.float ((Model.Floats.ofLiteral "0.5").getD 0)] (.text "half"),
    .plain [.wildcard] (.text "other")]) == some (.arrow .float .string)

-- A float is not an integer
#guard infer (empty []) (floatOperation "%float.add" (float "1.0") (.integer 1)) == none
#guard infer (empty []) (.lambda [.integer] .integer
  [.plain [.float ((Model.Floats.ofLiteral "0.5").getD 0)] (.integer 0)]) == none

end Model.Typed.Examples
