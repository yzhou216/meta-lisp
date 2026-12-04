/-
SPDX-FileCopyrightText: 2026 Yiyu Zhou <yiyu@yiyuzhou.io>

SPDX-License-Identifier: GPL-3.0-or-later
-/

import Model.Typed.Matching

/-!
# Canonical forms

What a value of each type looks like, and how many arguments a function value takes.  No value
has a record type with a row variable.
-/

namespace Model.Typed

/-- What no function value's type is: a type that is not an arrow. -/
def Ty.isArrow : Ty → Bool
  | .arrow .. => true
  | _ => false

/-- Every value that is not a datum has a function type, except a thunk, whose type is lazy. -/
theorem function_types {data : List DataType} {value : Model.Value} {type : Ty}
    (typed : ValueHasType data value type) :
    type.isArrow = true ∨
      (∃ integer, value = .integer integer) ∨ (∃ text, value = .text text) ∨
      (∃ constructor values, value = .constructed constructor values) ∨
      (∃ fields, value = .record fields) ∨ (∃ environment term, value = .thunk environment term) ∨
      (∃ float, value = .float float) := by
  cases typed with
  | integer => exact .inr (.inl ⟨_, rfl⟩)
  | float => exact .inr (.inr (.inr (.inr (.inr (.inr ⟨_, rfl⟩)))))
  | text => exact .inr (.inr (.inl ⟨_, rfl⟩))
  | constructed => exact .inr (.inr (.inr (.inl ⟨_, _, rfl⟩)))
  | record => exact .inr (.inr (.inr (.inr (.inl ⟨_, rfl⟩))))
  | closure _ _ nonempty _ _ _ shape =>
    obtain ⟨_, _, arrow⟩ := arrows_arrow nonempty
    rw [shape, arrow]
    exact .inl rfl
  | recursive _ _ lambdas _ _ typedDefinitions _ found instantiated =>
    obtain ⟨_, _, arrow⟩ := group_instance_arrow lambdas typedDefinitions found instantiated
    rw [arrow]
    exact .inl rfl
  | partialApplication _ _ _ _ nonempty shape =>
    obtain ⟨_, _, arrow⟩ := arrows_arrow nonempty
    rw [shape, arrow]
    exact .inl rfl
  | primitive _ found instantiated =>
    obtain ⟨_, _, arrow⟩ := primitive_arrow found instantiated
    rw [arrow]
    exact .inl rfl
  | constructorFunction _ _ nonempty shape =>
    obtain ⟨_, _, arrow⟩ := arrows_arrow nonempty
    rw [shape, arrow]
    exact .inl rfl
  | thunk => exact .inr (.inr (.inr (.inr (.inr (.inl ⟨_, _, rfl⟩)))))

/-- A constructed value has a data type. -/
theorem constructed_data {data : List DataType} {constructor : Model.Constructor}
    {values : List Model.Value} {type : Ty}
    (typed : ValueHasType data (.constructed constructor values) type) :
    ∃ name arguments, type = .data name arguments := by
  cases typed with
  | constructed _ fields _ =>
    obtain ⟨_, shape⟩ := constructorFields_value fields
    exact ⟨_, _, shape⟩

theorem integer_canonical {data : List DataType} {value : Model.Value}
    (typed : ValueHasType data value .integer) : ∃ integer, value = .integer integer := by
  rcases function_types typed with arrow | ⟨_, shape⟩ | ⟨_, shape⟩ | ⟨_, _, shape⟩ | ⟨_, shape⟩ |
      ⟨_, _, shape⟩ | ⟨_, shape⟩
  · simp [Ty.isArrow] at arrow
  · exact ⟨_, shape⟩
  · subst shape; cases typed
  · subst shape
    obtain ⟨_, _, wrong⟩ := constructed_data typed
    cases wrong
  · subst shape; cases typed
  · subst shape; cases typed
  · subst shape; cases typed

theorem float_canonical {data : List DataType} {value : Model.Value}
    (typed : ValueHasType data value .float) : ∃ float, value = .float float := by
  rcases function_types typed with arrow | ⟨_, shape⟩ | ⟨_, shape⟩ | ⟨_, _, shape⟩ | ⟨_, shape⟩ |
      ⟨_, _, shape⟩ | ⟨_, shape⟩
  · simp [Ty.isArrow] at arrow
  · subst shape; cases typed
  · subst shape; cases typed
  · subst shape
    obtain ⟨_, _, wrong⟩ := constructed_data typed
    cases wrong
  · subst shape; cases typed
  · subst shape; cases typed
  · exact ⟨_, shape⟩

theorem text_canonical {data : List DataType} {value : Model.Value}
    (typed : ValueHasType data value .string) : ∃ text, value = .text text := by
  rcases function_types typed with arrow | ⟨_, shape⟩ | ⟨_, shape⟩ | ⟨_, _, shape⟩ | ⟨_, shape⟩ |
      ⟨_, _, shape⟩ | ⟨_, shape⟩
  · simp [Ty.isArrow] at arrow
  · subst shape; cases typed
  · exact ⟨_, shape⟩
  · subst shape
    obtain ⟨_, _, wrong⟩ := constructed_data typed
    cases wrong
  · subst shape; cases typed
  · subst shape; cases typed
  · subst shape; cases typed

theorem record_canonical {data : List DataType} {value : Model.Value} {row : Row}
    (typed : ValueHasType data value (.record row)) :
    ∃ fields types, value = .record fields ∧ row = .ofList types ∧
      fields.map (·.1) = types.map (·.1) ∧
      ∀ label type value, fieldType types label = some type →
        (fields.find? (·.1 == label)).map (·.2) = some value → ValueHasType data value type := by
  rcases function_types typed with arrow | ⟨_, shape⟩ | ⟨_, shape⟩ | ⟨_, _, shape⟩ | ⟨_, shape⟩ |
      ⟨_, _, shape⟩ | ⟨_, shape⟩
  · simp [Ty.isArrow] at arrow
  · subst shape; cases typed
  · subst shape; cases typed
  · subst shape
    obtain ⟨_, _, wrong⟩ := constructed_data typed
    cases wrong
  · subst shape
    cases typed with
    | record labels fieldsTyped => exact ⟨_, _, rfl, rfl, labels, fieldsTyped⟩
  · subst shape; cases typed
  · subst shape; cases typed

/-- No value has a record type with a row variable, as no value has a type variable as its
type: a record value has the record type of its own fields. -/
theorem openRecord_uninhabited {data : List DataType} {value : Model.Value} {fields : Row}
    {rest : String} (typed : ValueHasType data value (.openRecord fields rest)) : False := by
  rcases function_types typed with arrow | ⟨_, shape⟩ | ⟨_, shape⟩ | ⟨_, _, shape⟩ | ⟨_, shape⟩ |
      ⟨_, _, shape⟩ | ⟨_, shape⟩
  · simp [Ty.isArrow] at arrow
  · subst shape; cases typed
  · subst shape; cases typed
  · subst shape
    obtain ⟨_, _, wrong⟩ := constructed_data typed
    cases wrong
  · subst shape; cases typed
  · subst shape; cases typed
  · subst shape; cases typed

theorem lazy_canonical {data : List DataType} {value : Model.Value} {type : Ty}
    (typed : ValueHasType data value (.lazy type)) :
    ∃ environment term, ∃ context : Context, value = .thunk environment (term.erase data) ∧
      context.data = data ∧ EnvironmentHasType data environment context.values ∧
      HasType context term type := by
  rcases function_types typed with arrow | ⟨_, shape⟩ | ⟨_, shape⟩ | ⟨_, _, shape⟩ | ⟨_, shape⟩ |
      ⟨_, _, shape⟩ | ⟨_, shape⟩
  · simp [Ty.isArrow] at arrow
  · subst shape; cases typed
  · subst shape; cases typed
  · subst shape
    obtain ⟨_, _, wrong⟩ := constructed_data typed
    cases wrong
  · subst shape; cases typed
  · subst shape
    cases typed with
    | thunk same environmentTyped termTyped erased =>
      exact ⟨_, _, _, by rw [erased], same, environmentTyped, termTyped⟩
  · subst shape; cases typed

end Model.Typed
