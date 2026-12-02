/-
SPDX-FileCopyrightText: 2026 Yiyu Zhou <yiyu@yiyuzhou.io>

SPDX-License-Identifier: GPL-3.0-or-later
-/

import Model.Typed.Safety

/-!
# Lemmas for type safety

Facts about substitution, schemes and environments that the type safety proof uses.
-/

namespace Model.Typed

mutual
  theorem Ty.substitute_nil : (type : Ty) → type.substitute [] = type
    | .integer => rfl
    | .string => rfl
    | .variable _ => rfl
    | .arrow parameter result => by
      simp only [Ty.substitute, Ty.substitute_nil parameter, Ty.substitute_nil result]
    | .data _ arguments => by simp only [Ty.substitute, Types.substitute_nil arguments]
    | .record fields => by simp only [Ty.substitute, Row.substitute_nil fields]
    | .lazy inner => by simp only [Ty.substitute, Ty.substitute_nil inner]

  theorem Types.substitute_nil : (types : Types) → types.substitute [] = types
    | .nil => rfl
    | .cons head tail => by
      simp only [Types.substitute, Ty.substitute_nil head, Types.substitute_nil tail]

  theorem Row.substitute_nil : (row : Row) → row.substitute [] = row
    | .nil => rfl
    | .cons _ type rest => by
      simp only [Row.substitute, Ty.substitute_nil type, Row.substitute_nil rest]
end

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

/-- An environment of a context's types holds a value of the type of each name the context
binds, found at the same place. -/
theorem EnvironmentHasType.lookup {data : List DataType} {name : String} :
    {environment : Model.Environment} → {context : List (String × Scheme)} →
    EnvironmentHasType data environment context → {scheme : Scheme} →
    (context.find? (·.1 == name)).map (·.2) = some scheme →
    scheme.variables = [] ∧ ∃ value, (environment.find? (·.1 == name)).map (·.2) = some value ∧
      ValueHasType data value scheme.body
  | _, _, .nil, _, found => by simp at found
  | _, _, .cons (name := bound) (value := value) mono valueTyped rest, scheme, found => by
    by_cases same : bound = name
    · subst same
      simp only [List.find?_cons, beq_self_eq_true, Option.map_some, Option.some.injEq] at found
      subst found
      exact ⟨mono, value, by simp, valueTyped⟩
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
  | _, _, .cons mono valueTyped rest => .cons mono valueTyped (EnvironmentHasType.append typedSecond rest)

end Model.Typed
