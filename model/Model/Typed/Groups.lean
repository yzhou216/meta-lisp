/-
SPDX-FileCopyrightText: 2026 Yiyu Zhou <yiyu@yiyuzhou.io>

SPDX-License-Identifier: GPL-3.0-or-later
-/

import Model.Typed.Functions

/-!
# Groups of functions

What the untyped evaluator makes of a typed group of functions: each function becomes a
recursive value that sees the group, and these values have the types of their definitions.
-/

namespace Model.Typed

/-- Among bindings of distinct names, a binding is what its name looks up. -/
theorem lookup_of_nodup {β : Type} :
    {bindings : List (String × β)} → (bindings.map (·.1)).Nodup → {name : String} → {value : β} →
    (name, value) ∈ bindings → bindings.lookup name = some value
  | [], _, _, _, member => by simp at member
  | (first, firstValue) :: rest, distinct, name, value, member => by
    simp only [List.map_cons, List.nodup_cons] at distinct
    rcases List.mem_cons.mp member with here | later
    · simp only [Prod.mk.injEq] at here
      obtain ⟨rfl, rfl⟩ := here
      simp [List.lookup]
    · have different : name ≠ first := by
        intro same
        subst same
        exact distinct.1 (List.mem_map.mpr ⟨_, later, rfl⟩)
      have unequal : (name == first) = false := by simpa using different
      simp only [List.lookup, unequal]
      exact lookup_of_nodup distinct.2 later

theorem groupOf_cons {data : List DataType} (name : String) (scheme : Scheme)
    (parameters : List Ty) (result : Ty) (clauses : List Clause) (definitions : List Definition) :
    groupOf data (.mk name scheme (.lambda parameters result clauses) :: definitions) =
      (name, Clause.eraseAll data clauses) :: groupOf data definitions := rfl

/-- A function of a typed group, which the group's lookup finds. -/
theorem groupOf_find {data : List DataType} {context : Context} {name : String} {scheme : Scheme} :
    {definitions : List Definition} →
    (definitions.all fun (.mk _ _ value) => value.isLambda) = true →
    DefinitionsHaveTypes context definitions → Definition.monomorphicAll definitions = true →
    (definitions.map fun definition => (definition.name, definition.scheme)).lookup name =
      some scheme →
    ∃ parameters result clauses,
      (groupOf data definitions).find? (·.1 == name) = some (name, Clause.eraseAll data clauses) ∧
      scheme.body = arrows parameters result ∧ parameters ≠ [] ∧ clauses ≠ [] ∧
      ClausesHaveType context parameters result clauses ∧ Clause.monomorphicAll clauses = true ∧
      scheme.variables = []
  | [], _, _, _, found => by simp [List.lookup] at found
  | .mk bound boundScheme value :: definitions, lambdas, typed, mono, found => by
    simp only [List.all_cons, Bool.and_eq_true] at lambdas
    simp only [Definition.monomorphicAll, Bool.and_eq_true, List.isEmpty_iff] at mono
    cases value with
    | lambda parameters result clauses =>
      cases typed with
      | cons valueTyped rest =>
        simp only [List.map_cons, Definition.name, Definition.scheme, List.lookup] at found
        by_cases here : name = bound
        · subst here
          simp only [beq_self_eq_true, Option.some.injEq] at found
          subst found
          generalize bodyShape : boundScheme.body = body at valueTyped
          cases valueTyped with
          | lambda nonempty clausesNonempty clausesTyped =>
            refine ⟨parameters, result, clauses, ?_, by first | rfl | exact bodyShape, nonempty,
              clausesNonempty,
              clausesTyped, ?_, mono.1.1⟩
            · rw [groupOf_cons]
              simp
            · simpa [Term.monomorphic] using mono.1.2
        · have different : (name == bound) = false := by simpa using here
          simp only [different] at found
          obtain ⟨parameters', result', clauses', groupFound, rest'⟩ :=
            groupOf_find lambdas.2 rest mono.2 found
          refine ⟨parameters', result', clauses', ?_, rest'⟩
          have unequal : (bound == name) = false :=
            beq_eq_false_iff_ne.mpr fun same => here same.symm
          rw [groupOf_cons, List.find?_cons]
          simp only [unequal]
          exact groupFound
    | _ => simp [Term.isLambda] at lambdas

/-- The names of a typed group's functions, as the group keeps them. -/
theorem groupOf_names {data : List DataType} :
    {definitions : List Definition} →
    (definitions.all fun (.mk _ _ value) => value.isLambda) = true →
    (groupOf data definitions).map (·.1) = definitions.map (·.name)
  | [], _ => rfl
  | .mk _ _ value :: definitions, lambdas => by
    simp only [List.all_cons, Bool.and_eq_true] at lambdas
    cases value with
    | lambda =>
      rw [groupOf_cons]
      simp [Definition.name, groupOf_names lambdas.2]
    | _ => simp [Term.isLambda] at lambdas

/-- The functions the untyped evaluator finds in an erased group of functions. -/
theorem lambdasOf_eraseAll {data : List DataType} :
    {definitions : List Definition} →
    (definitions.all fun (.mk _ _ value) => value.isLambda) = true →
    Model.lambdasOf (Definition.eraseAll data definitions) = groupOf data definitions
  | [], _ => rfl
  | .mk name scheme value :: definitions, lambdas => by
    simp only [List.all_cons, Bool.and_eq_true] at lambdas
    cases value with
    | lambda parameters result clauses =>
      rw [groupOf_cons]
      simp only [Definition.eraseAll, Term.erase, Model.lambdasOf, List.filterMap_cons]
      exact congrArg _ (lambdasOf_eraseAll lambdas.2)
    | _ => simp [Term.isLambda] at lambdas

/-- A block of lambdas computes no value, so evaluating it only takes fuel. -/
theorem evalBlock_lambdas {data : List DataType} {group : List (String × List Model.Clause)} :
    (fuel : Nat) → (values : Model.Environment) → (definitions : List Definition) →
    (definitions.all fun (.mk _ _ value) => value.isLambda) = true →
    Model.evalBlock fuel values group (Definition.eraseAll data definitions) = .ok values ∨
      Model.evalBlock fuel values group (Definition.eraseAll data definitions) =
        .error .outOfFuel
  | 0, _, _, _ => .inr rfl
  | _ + 1, _, [], _ => .inl rfl
  | fuel + 1, values, .mk name scheme value :: definitions, lambdas => by
    simp only [List.all_cons, Bool.and_eq_true] at lambdas
    cases value with
    | lambda parameters result clauses =>
      simp only [Definition.eraseAll, Term.erase, Model.evalBlock]
      exact evalBlock_lambdas fuel values definitions lambdas.2
    | _ => simp [Term.isLambda] at lambdas

/-- The recursive values of some functions of a group have the types of their definitions. -/
theorem group_values_typed {data : List DataType} {values : Model.Environment}
    {context : Context} {definitions : List Definition}
    (same : context.data = data) (valuesTyped : EnvironmentHasType data values context.values)
    (lambdas : (definitions.all fun (.mk _ _ value) => value.isLambda) = true)
    (distinct : distinctNames definitions = true)
    (typed : DefinitionsHaveTypes (context.extend (Group.functions definitions).bindings)
      definitions)
    (mono : Definition.monomorphicAll definitions = true) :
    (some : List Definition) → (∀ definition ∈ some, definition ∈ definitions) →
    (some.all fun (.mk _ _ value) => value.isLambda) = true →
    Definition.monomorphicAll some = true →
    EnvironmentHasType data
      ((groupOf data some).map fun (name, _) =>
        (name, Model.Value.recursive values (groupOf data definitions) name))
      (some.map fun definition => (definition.name, definition.scheme))
  | [], _, _, _ => .nil
  | .mk name scheme value :: rest, within, someLambdas, someMono => by
    simp only [List.all_cons, Bool.and_eq_true] at someLambdas
    simp only [Definition.monomorphicAll, Bool.and_eq_true, List.isEmpty_iff] at someMono
    cases value with
    | lambda parameters result clauses =>
      rw [groupOf_cons]
      simp only [List.map_cons, Definition.name, Definition.scheme]
      have member : Definition.mk name scheme (.lambda parameters result clauses) ∈ definitions :=
        within _ (List.mem_cons_self ..)
      have names : ((Group.functions definitions).bindings.map (·.1)).Nodup := by
        simp only [Group.bindings, List.map_map]
        exact of_decide_eq_true distinct
      have looked : (Group.functions definitions).bindings.lookup name = some scheme :=
        lookup_of_nodup names (by
          simp only [Group.bindings, List.mem_map]
          exact ⟨_, member, rfl⟩)
      exact .cons someMono.1.1
        (.recursive same valuesTyped lambdas distinct typed mono rfl looked rfl)
        (group_values_typed same valuesTyped lambdas distinct typed mono rest
          (fun definition inRest => within definition (List.mem_cons_of_mem _ inRest))
          someLambdas.2 someMono.2)
    | _ => simp [Term.isLambda] at someLambdas

/-- The environment a group of functions makes has the group's types before the context's. -/
theorem withGroup_typed {data : List DataType} {values : Model.Environment} {context : Context}
    {definitions : List Definition}
    (same : context.data = data) (valuesTyped : EnvironmentHasType data values context.values)
    (lambdas : (definitions.all fun (.mk _ _ value) => value.isLambda) = true)
    (distinct : distinctNames definitions = true)
    (typed : DefinitionsHaveTypes (context.extend (Group.functions definitions).bindings)
      definitions)
    (mono : Definition.monomorphicAll definitions = true) :
    EnvironmentHasType data (Model.withGroup values (groupOf data definitions))
      ((Group.functions definitions).bindings ++ context.values) :=
  EnvironmentHasType.append valuesTyped
    (group_values_typed same valuesTyped lambdas distinct typed mono definitions
      (fun _ member => member) lambdas mono)

end Model.Typed
