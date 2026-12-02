/-
SPDX-FileCopyrightText: 2026 Yiyu Zhou <yiyu@yiyuzhou.io>

SPDX-License-Identifier: GPL-3.0-or-later
-/

import Model.Typed.Groups

/-!
# Arity and application

A function value takes as many arguments as its type has parameters, and arguments split the
way `applied` consumes them.
-/

namespace Model.Typed

theorem lookup_ok {environment : Model.Environment} {name : String} {value : Model.Value}
    (found : (environment.find? (·.1 == name)).map (·.2) = some value) :
    Model.lookup environment name = .ok value := by
  unfold Model.lookup
  cases looked : environment.find? (·.1 == name) with
  | none => simp [looked] at found
  | some entry =>
    simp only [looked, Option.map_some, Option.some.injEq] at found
    subst found
    rfl

theorem ValuesHaveTypes.append {data : List DataType} {later : List Model.Value}
    {laterTypes : List Ty} (laterTyped : ValuesHaveTypes data later laterTypes) :
    {earlier : List Model.Value} → {earlierTypes : List Ty} →
    ValuesHaveTypes data earlier earlierTypes →
    ValuesHaveTypes data (earlier ++ later) (earlierTypes ++ laterTypes)
  | _, _, .nil => laterTyped
  | _, _, .cons typed rest => .cons typed (ValuesHaveTypes.append laterTyped rest)

theorem ValuesHaveTypes.take {data : List DataType} :
    (count : Nat) → {values : List Model.Value} → {types : List Ty} →
    ValuesHaveTypes data values types → ValuesHaveTypes data (values.take count) (types.take count)
  | 0, _, _, _ => .nil
  | _ + 1, _, _, .nil => .nil
  | count + 1, _, _, .cons typed rest => .cons typed (ValuesHaveTypes.take count rest)

theorem ValuesHaveTypes.drop {data : List DataType} :
    (count : Nat) → {values : List Model.Value} → {types : List Ty} →
    ValuesHaveTypes data values types → ValuesHaveTypes data (values.drop count) (types.drop count)
  | 0, _, _, typed => typed
  | _ + 1, _, _, .nil => .nil
  | count + 1, _, _, .cons _ rest => ValuesHaveTypes.drop count rest

theorem arrows_append (first second : List Ty) (result : Ty) :
    arrows (first ++ second) result = arrows first (arrows second result) := by
  simp [arrows, List.foldr_append]

theorem applied_append :
    (parameters : List Ty) → (result : Ty) → (arguments : List Ty) →
    applied (arrows parameters result) (parameters ++ arguments) = applied result arguments
  | [], _, _ => by simp [arrows]
  | parameter :: parameters, result, arguments => by
    simp only [arrows_cons, List.cons_append, applied, ite_true]
    exact applied_append parameters result arguments

theorem applied_self (parameters : List Ty) (result : Ty) :
    applied (arrows parameters result) parameters = some result := by
  simpa [applied] using applied_append parameters result []

/-- Applying a non-function to arguments has no type. -/
theorem applied_arrow {type : Ty} {argument : Ty} {arguments : List Ty} {result : Ty}
    (found : applied type (argument :: arguments) = some result) : type.isArrow = true := by
  cases type <;> simp_all [applied, Ty.isArrow]

/-- A primitive takes as many arguments as its type has parameters. -/
theorem primitive_shape {data : List DataType} {name : String} {type : Ty}
    (typed : ValueHasType data (.primitive name) type) :
    ∃ parameters result, type = arrows parameters result ∧ parameters ≠ [] ∧
      Model.primitiveArity name = some parameters.length := by
  cases typed with
  | primitive _ schemeFound instantiated =>
    unfold primitiveScheme at schemeFound
    split at schemeFound
    all_goals simp only [Option.some.injEq, reduceCtorEq] at schemeFound
    all_goals try subst schemeFound
    case h_1 | h_2 | h_3 | h_4 | h_5 =>
      rw [mono_instantiate instantiated]
      exact ⟨[.integer, .integer], .integer, rfl, by simp, rfl⟩
    case h_6 =>
      rw [mono_instantiate instantiated]
      exact ⟨[.integer], .string, rfl, by simp, rfl⟩
    case h_7 =>
      rw [mono_instantiate instantiated]
      exact ⟨[.string, .string], .string, rfl, by simp, rfl⟩
    case h_8 =>
      rw [mono_instantiate instantiated]
      exact ⟨[.string], .integer, rfl, by simp, rfl⟩
    case h_9 =>
      rw [mono_instantiate instantiated]
      exact ⟨[.string, .integer, .integer], .string, rfl, by simp, rfl⟩
    case h_10 | h_11 =>
      obtain ⟨argument, rfl, rfl⟩ := single_instantiate instantiated
      exact ⟨[argument, argument], .integer, by simp [Ty.substitute, arrows], by simp, rfl⟩
    case h_12 =>
      obtain ⟨argument, rfl, rfl⟩ := single_instantiate instantiated
      exact ⟨[argument], .string, by simp [Ty.substitute, arrows], by simp, rfl⟩
    case h_13 =>
      obtain ⟨argument, rfl, rfl⟩ := single_instantiate instantiated
      exact ⟨[.string], argument, by simp [Ty.substitute, arrows], by simp, rfl⟩

/-- A constructor's runtime arity is the number of its fields. -/
theorem constructorInfo_arity {data : List DataType} {name : String} {info : Model.Constructor}
    {arguments : List Ty} {fields : List Ty} {value : Ty}
    (found : constructorInfo data name = some info)
    (fieldsFound : Context.constructorFields { data, values := [] } name arguments =
      some (fields, value)) :
    info.arity = fields.length := by
  unfold constructorInfo at found
  unfold Context.constructorFields at fieldsFound
  split at fieldsFound
  · rename_i type fields' constructor
    simp only [constructor, Option.map_some, Option.some.injEq] at found
    subst found
    split at fieldsFound
    · simp only [Option.some.injEq, Prod.mk.injEq] at fieldsFound
      rw [← fieldsFound.1, List.length_map]
    · contradiction
  · contradiction

end Model.Typed
