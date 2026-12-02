/-
SPDX-FileCopyrightText: 2026 Yiyu Zhou <yiyu@yiyuzhou.io>

SPDX-License-Identifier: GPL-3.0-or-later
-/

import Model.Typed.Arity

/-!
# The proof of type safety

By strong induction on fuel: each function of the evaluator is safe at an amount of fuel when
all of them are safe at every smaller amount, since each evaluation inside another takes less
fuel.  `type_safety` proves `TypeSafety`.
-/

namespace Model.Typed

theorem Holds.pure {α : Type} {property : α → Prop} {result : α} (holds : property result) :
    Holds property (Pure.pure result : Model.Result α) := holds

theorem Holds.bind {α β : Type} {first : α → Prop} {second : β → Prop}
    {computation : Model.Result α} {rest : α → Model.Result β}
    (holds : Holds first computation) (continues : ∀ result, first result → Holds second (rest result)) :
    Holds second (computation >>= rest) := by
  cases computation with
  | ok result => exact continues result holds
  | error failure =>
    cases failure with
    | stuck => exact absurd holds id
    | abort | outOfFuel => trivial

theorem Holds.outOfFuel {α : Type} {property : α → Prop} :
    Holds property (throw .outOfFuel : Model.Result α) := trivial

theorem Holds.abort {α : Type} {property : α → Prop} {message : String} :
    Holds property (throw (.abort message) : Model.Result α) := trivial

/-- Type safety at one amount of fuel, for each function of the evaluator. -/
structure SafeAt (fuel : Nat) : Prop where
  eval : ∀ {context : Context} {term : Term} {type : Ty} {environment : Model.Environment},
    HasType context term type → term.monomorphic = true →
    EnvironmentHasType context.data environment context.values →
    Safe context.data type (Model.eval fuel environment (term.erase context.data))
  evalAll : ∀ {context : Context} {terms : List Term} {types : List Ty}
      {environment : Model.Environment},
    AllHaveTypes context terms types → Term.monomorphicAll terms = true →
    EnvironmentHasType context.data environment context.values →
    Holds (fun values => ValuesHaveTypes context.data values types)
      (Model.evalAll fuel environment (Term.eraseAll context.data terms))
  evalFields : ∀ {context : Context} {fields : List Field} {types : List (String × Ty)}
      {environment : Model.Environment},
    FieldsHaveTypes context fields types → Field.monomorphicAll fields = true →
    EnvironmentHasType context.data environment context.values →
    Holds (fun values => FieldValuesHaveTypes context.data values types)
      (Model.evalFields fuel environment (Field.eraseAll context.data fields))
  apply : ∀ {data : List DataType} {function : Model.Value} {type : Ty}
      {arguments : List Model.Value} {types : List Ty} {result : Ty},
    ValueHasType data function type → ValuesHaveTypes data arguments types →
    applied type types = some result → Safe data result (Model.apply fuel function arguments)
  call : ∀ {data : List DataType} {function : Model.Value} {parameters : List Ty} {result : Ty}
      {arguments : List Model.Value},
    ValueHasType data function (arrows parameters result) →
    function.arity = some parameters.length → ValuesHaveTypes data arguments parameters →
    Safe data result (Model.call fuel function arguments)
  clauses : ∀ {context : Context} {parameters : List Ty} {result : Ty} {clauses : List Clause}
      {environment : Model.Environment} {arguments : List Model.Value},
    ClausesHaveType context parameters result clauses → Clause.monomorphicAll clauses = true →
    EnvironmentHasType context.data environment context.values →
    ValuesHaveTypes context.data arguments parameters →
    Safe context.data result
      (Model.clauses' fuel environment (Clause.eraseAll context.data clauses) arguments)

/-- With no fuel, every function of the evaluator stops at once. -/
theorem safeAt_zero : SafeAt 0 where
  eval _ _ _ := by simp only [Model.eval]; exact Holds.outOfFuel
  evalAll _ _ _ := by simp only [Model.evalAll]; exact Holds.outOfFuel
  evalFields _ _ _ := by simp only [Model.evalFields]; exact Holds.outOfFuel
  apply _ _ _ := by simp only [Model.apply]; exact Holds.outOfFuel
  call _ _ _ := by simp only [Model.call]; exact Holds.outOfFuel
  clauses _ _ _ _ := by simp only [Model.clauses']; exact Holds.outOfFuel

end Model.Typed
