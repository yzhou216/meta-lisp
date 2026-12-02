/-
SPDX-FileCopyrightText: 2026 Yiyu Zhou <yiyu@yiyuzhou.io>

SPDX-License-Identifier: GPL-3.0-or-later
-/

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

end Model.Typed.Examples
