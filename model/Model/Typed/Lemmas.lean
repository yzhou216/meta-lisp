/-
SPDX-FileCopyrightText: 2026 Yiyu Zhou <yiyu@yiyuzhou.io>

SPDX-License-Identifier: GPL-3.0-or-later
-/

import Model.Typed.Safety
import Model.Typed.Substitution

/-!
# Lemmas for type safety

Facts about substitution, schemes and environments that the type safety proof uses.
-/

namespace Model.Typed

/-- A scheme that generalizes nothing gives its body, at the empty instantiation only. -/
theorem Scheme.instantiate_mono {scheme : Scheme} {instantiation : List Ty} {type : Ty}
    (mono : scheme.variables = []) (found : scheme.instantiate instantiation = some type) :
    instantiation = [] ∧ type = scheme.body := by
  unfold Scheme.instantiate at found
  rw [mono] at found
  split at found
  · rename_i lengths
    simp only [List.length_nil] at lengths
    have empty : instantiation = [] := List.eq_nil_of_length_eq_zero lengths.symm
    subst empty
    simp only [List.zip_nil_left, Ty.substitute_nil, Option.some.injEq] at found
    exact ⟨rfl, found.symm⟩
  · contradiction

/-- An environment of a context's schemes holds a value of every instance of the scheme of
each name the context binds that respects the scheme's equality flags, found at the same
place. -/
theorem EnvironmentHasType.lookup {data : List DataType} {name : String} :
    {environment : Model.Environment} → {context : List (String × Scheme)} →
    EnvironmentHasType data environment context → {scheme : Scheme} →
    (context.find? (·.1 == name)).map (·.2) = some scheme →
    ∃ value, (environment.find? (·.1 == name)).map (·.2) = some value ∧
      ∀ equatable instantiation type, scheme.instantiate instantiation = some type →
        scheme.admits (·.admitsEquality data equatable) instantiation = true →
        ValueHasType data value type
  | _, _, .nil, _, found => by simp at found
  | _, _, .cons (name := bound) (value := value) valueTyped rest, scheme, found => by
    by_cases same : bound = name
    · subst same
      simp only [List.find?_cons, beq_self_eq_true, Option.map_some, Option.some.injEq] at found
      subst found
      exact ⟨value, by simp, valueTyped⟩
    · have different : (bound == name) = false := by simpa using same
      simp only [List.find?_cons, different] at found ⊢
      exact EnvironmentHasType.lookup rest found

/-- Environments of two contexts side by side are an environment of both. -/
theorem EnvironmentHasType.append {data : List DataType} {second : Model.Environment}
    {secondContext : List (String × Scheme)}
    (typedSecond : EnvironmentHasType data second secondContext) :
    {first : Model.Environment} → {firstContext : List (String × Scheme)} →
    EnvironmentHasType data first firstContext →
    EnvironmentHasType data (first ++ second) (firstContext ++ secondContext)
  | _, _, .nil => by simpa using typedSecond
  | _, _, .cons valueTyped rest => .cons valueTyped (EnvironmentHasType.append typedSecond rest)

/-- A value of a type has every instance of the scheme that generalizes nothing. -/
theorem ValueHasType.mono {data : List DataType} {value : Model.Value} {type : Ty}
    (typed : ValueHasType data value type) :
    ∀ (equatable : List String) instantiation instance',
      (Scheme.mono type).instantiate instantiation = some instance' →
      (Scheme.mono type).admits (·.admitsEquality data equatable) instantiation = true →
      ValueHasType data value instance' := by
  intro _ instantiation instance' found _
  obtain ⟨_, rfl⟩ := Scheme.instantiate_mono rfl found
  exact typed

/-- What type safety allows a computation to give holds of a weaker property. -/
theorem Holds.imply {α : Type} {first second : α → Prop} {computation : Model.Result α}
    (holds : Holds first computation) (implies : ∀ result, first result → second result) :
    Holds second computation := by
  cases computation with
  | ok result => exact implies result holds
  | error failure =>
    cases failure with
    | stuck => exact absurd holds id
    | abort | outOfFuel => trivial

/-- What type safety allows a computation to give holds of every property when it holds of
each, provided it holds of one at least, which rules out a stuck computation. -/
theorem Holds.all {α : Type} {index : Type} {property : α → Prop} {properties : index → α → Prop}
    {computation : Model.Result α} (one : Holds property computation)
    (each : ∀ choice, Holds (properties choice) computation) :
    Holds (fun result => ∀ choice, properties choice result) computation := by
  cases computation with
  | ok result => exact fun choice => each choice
  | error failure =>
    cases failure with
    | stuck => exact absurd one id
    | abort | outOfFuel => trivial

end Model.Typed
