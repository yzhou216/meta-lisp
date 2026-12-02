/-
SPDX-FileCopyrightText: 2026 Yiyu Zhou <yiyu@yiyuzhou.io>

SPDX-License-Identifier: GPL-3.0-or-later
-/

import Model.Typed.Lemmas

/-!
# Values and patterns

The shapes that values of each type have, and the fact that a well-typed pattern, matched
against a value of its type, binds values of the types its bindings say.
-/

namespace Model.Typed

theorem arrows_cons (parameter : Ty) (parameters : List Ty) (result : Ty) :
    arrows (parameter :: parameters) result = .arrow parameter (arrows parameters result) := rfl

/-- A function type of some parameters is an arrow. -/
theorem arrows_arrow {parameters : List Ty} {result : Ty} (nonempty : parameters ≠ []) :
    ∃ parameter result', arrows parameters result = .arrow parameter result' := by
  cases parameters with
  | nil => contradiction
  | cons parameter parameters => exact ⟨parameter, _, arrows_cons parameter parameters result⟩

/-- Every primitive is a function. -/
theorem primitive_arrow {name : String} {scheme : Scheme} {instantiation : List Ty} {type : Ty}
    (found : primitiveScheme name = some scheme)
    (instantiated : scheme.instantiate instantiation = some type) :
    ∃ parameter result, type = .arrow parameter result := by
  have body : ∃ parameter result, scheme.body = .arrow parameter result := by
    unfold primitiveScheme at found
    split at found <;> simp only [Option.some.injEq, reduceCtorEq] at found <;> subst found <;>
      exact ⟨_, _, rfl⟩
  obtain ⟨parameter, result, shape⟩ := body
  unfold Scheme.instantiate at instantiated
  split at instantiated
  · simp only [Option.some.injEq, shape, Ty.substitute] at instantiated
    exact ⟨_, _, instantiated.symm⟩
  · contradiction

/-- A function of a group, all of whose definitions are lambdas, has a function type. -/
theorem group_arrow {context : Context} {name : String} {scheme : Scheme} :
    {definitions : List Definition} →
    (definitions.all fun (.mk _ _ value) => value.isLambda) = true →
    DefinitionsHaveTypes context definitions →
    (definitions.map fun definition => (definition.name, definition.scheme)).lookup name =
      some scheme →
    ∃ parameter result, scheme.body = .arrow parameter result
  | [], _, _, found => by simp at found
  | .mk bound boundScheme value :: definitions, lambdas, typed, found => by
    simp only [List.all_cons, Bool.and_eq_true] at lambdas
    cases typed with
    | cons valueTyped rest =>
      simp only [List.map_cons, Definition.name, Definition.scheme, List.lookup_cons] at found
      split at found
      · simp only [Option.some.injEq] at found
        subst found
        cases value with
        | lambda parameters result clauses =>
          generalize boundScheme.body = body at valueTyped ⊢
          cases valueTyped with
          | lambda nonempty _ _ => exact arrows_arrow nonempty
        | _ => simp [Term.isLambda] at lambdas
      · exact group_arrow lambdas.2 rest found

/-- A value of a data type is a constructor applied to values of its fields' types. -/
theorem data_constructed {data : List DataType} {value : Model.Value} {name : String}
    {arguments : Types} (typed : ValueHasType data value (.data name arguments)) :
    ∃ constructorName constructor instantiation fields values,
      value = .constructed constructor values ∧
      constructorInfo data constructorName = some constructor ∧
      Context.constructorFields { data, values := [] } constructorName instantiation =
        some (fields, .data name arguments) ∧
      ValuesHaveTypes data values fields := by
  cases typed with
  | constructed info fields valuesTyped => exact ⟨_, _, _, _, _, rfl, info, fields, valuesTyped⟩
  | closure _ _ nonempty _ _ _ _ shape =>
    obtain ⟨_, _, arrow⟩ := arrows_arrow nonempty
    rw [arrow] at shape
    cases shape
  | recursive _ _ lambdas typedDefinitions _ _ found shape =>
    obtain ⟨_, _, arrow⟩ := group_arrow lambdas typedDefinitions found
    rw [arrow] at shape
    cases shape
  | partialApplication _ _ _ _ nonempty shape =>
    obtain ⟨_, _, arrow⟩ := arrows_arrow nonempty
    rw [arrow] at shape
    cases shape
  | primitive _ found instantiated =>
    obtain ⟨_, _, arrow⟩ := primitive_arrow found instantiated
    cases arrow
  | constructorFunction _ _ nonempty shape =>
    obtain ⟨_, _, arrow⟩ := arrows_arrow nonempty
    rw [arrow] at shape
    cases shape

end Model.Typed
