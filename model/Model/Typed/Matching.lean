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

/-- The type a scheme gives at an instantiation is its body with its variables replaced. -/
theorem Scheme.instantiate_some {scheme : Scheme} {instantiation : List Ty} {type : Ty}
    (found : scheme.instantiate instantiation = some type) :
    scheme.variables.length = instantiation.length ∧
      type = scheme.body.substitute (scheme.variables.zip instantiation) := by
  unfold Scheme.instantiate at found
  split at found
  · rename_i lengths
    simp only [Option.some.injEq] at found
    exact ⟨lengths, found.symm⟩
  · contradiction

/-- An instance of a function of a group has a function type. -/
theorem group_instance_arrow {context : Context} {name : String} {scheme : Scheme}
    {instantiation : List Ty} {type : Ty} {definitions : List Definition}
    (lambdas : (definitions.all fun (.mk _ _ value) => value.isLambda) = true)
    (typed : DefinitionsHaveTypes context definitions)
    (found : (definitions.map fun definition => (definition.name, definition.scheme)).lookup name =
      some scheme)
    (instantiated : scheme.instantiate instantiation = some type) :
    ∃ parameter result, type = .arrow parameter result := by
  obtain ⟨_, _, body⟩ := group_arrow lambdas typed found
  obtain ⟨_, rfl⟩ := Scheme.instantiate_some instantiated
  rw [body]
  exact ⟨_, _, rfl⟩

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
  | closure _ _ nonempty _ _ _ shape =>
    obtain ⟨_, _, arrow⟩ := arrows_arrow nonempty
    rw [arrow] at shape
    cases shape
  | recursive _ _ lambdas _ _ typedDefinitions _ found instantiated =>
    obtain ⟨_, _, arrow⟩ := group_instance_arrow lambdas typedDefinitions found instantiated
    cases arrow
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

theorem Types.toList_ofList : (types : List Ty) → (Types.ofList types).toList = types
  | [] => rfl
  | head :: tail => by simp only [Types.ofList, Types.toList, Types.toList_ofList tail]

/-- The constructor lookup sees only a context's data types. -/
theorem Context.constructor_data (context : Context) (name : String) :
    context.constructor name = Context.constructor { data := context.data, values := [] } name :=
  rfl

theorem Context.constructorFields_data (context : Context) (name : String) (arguments : List Ty) :
    context.constructorFields name arguments =
      Context.constructorFields { data := context.data, values := [] } name arguments :=
  rfl

/-- A constructor that has fields in a data context has runtime information of the same name. -/
theorem constructorInfo_of_fields {data : List DataType} {name : String} {arguments : List Ty}
    {fields : List Ty} {type : Ty}
    (found : Context.constructorFields { data, values := [] } name arguments = some (fields, type)) :
    ∃ info, constructorInfo data name = some info ∧ info.name = name := by
  unfold Context.constructorFields at found
  split at found
  · rename_i type fields' constructor
    let info : Model.Constructor :=
      { name, arity := fields'.length, index := (type.constructors.findIdx? (·.1 == name)).getD 0 }
    exact ⟨info, by simp [constructorInfo, constructor, info], rfl⟩
  · contradiction

/-- The runtime information of a constructor carries the constructor's name. -/
theorem constructorInfo_name {data : List DataType} {name : String} {info : Model.Constructor}
    (found : constructorInfo data name = some info) : info.name = name := by
  unfold constructorInfo at found
  cases constructor : Context.constructor { data, values := [] } name with
  | none => simp [constructor] at found
  | some pair =>
    simp only [constructor, Option.map_some, Option.some.injEq] at found
    subst found
    rfl

/-- The type of a constructor's value names the data type and its arguments. -/
theorem constructorFields_value {context : Context} {name : String} {arguments : List Ty}
    {fields : List Ty} {type : Ty}
    (found : context.constructorFields name arguments = some (fields, type)) :
    ∃ typeName, type = .data typeName (.ofList arguments) := by
  unfold Context.constructorFields at found
  split at found
  · split at found
    · simp only [Option.some.injEq, Prod.mk.injEq] at found
      exact ⟨_, found.2.symm⟩
    · contradiction
  · contradiction

mutual
  /-- A well-typed pattern that matches a value of its type binds values of its bindings'
  types. -/
  theorem matchPattern_typed {data : List DataType} {context : Context} (same : context.data = data) :
      (pattern : Pattern) → (type : Ty) → (value : Model.Value) →
      {bindings : List (String × Scheme)} → {matched : Model.Environment} →
      patternBindings context pattern type = some bindings →
      ValueHasType data value type →
      Model.matchPattern (pattern.erase data) value = some matched →
      EnvironmentHasType data matched bindings
    | .wildcard, _, _, _, _, bound, _, found => by
      simp only [patternBindings, Option.some.injEq] at bound
      simp only [Pattern.erase, Model.matchPattern, Option.some.injEq] at found
      subst bound found
      exact .nil
    | .variable _, _, _, _, _, bound, typed, found => by
      simp only [patternBindings, Option.some.injEq] at bound
      simp only [Pattern.erase, Model.matchPattern, Option.some.injEq] at found
      subst bound found
      exact .cons typed.mono .nil
    | .integer _, type, value, _, _, bound, _, found => by
      cases type <;> simp only [patternBindings, Option.some.injEq, reduceCtorEq] at bound
      subst bound
      cases value <;> simp only [Pattern.erase, Model.matchPattern, reduceCtorEq] at found
      split at found
      · simp only [Option.some.injEq] at found
        subst found
        exact .nil
      · contradiction
    | .float _, type, value, _, _, bound, _, found => by
      cases type <;> simp only [patternBindings, Option.some.injEq, reduceCtorEq] at bound
      subst bound
      cases value <;> simp only [Pattern.erase, Model.matchPattern, reduceCtorEq] at found
      split at found
      · simp only [Option.some.injEq] at found
        subst found
        exact .nil
      · contradiction
    | .text _, type, value, _, _, bound, _, found => by
      cases type <;> simp only [patternBindings, Option.some.injEq, reduceCtorEq] at bound
      subst bound
      cases value <;> simp only [Pattern.erase, Model.matchPattern, reduceCtorEq] at found
      split at found
      · simp only [Option.some.injEq] at found
        subst found
        exact .nil
      · contradiction
    | .constructor name arguments, type, value, _, _, bound, typed, found => by
      cases type with
      | data typeName typeArguments =>
        simp only [patternBindings] at bound
        split at bound
        · rename_i fields found' _ fieldsFound
          split at bound
          · rename_i sameType
            subst sameType
            obtain ⟨constructorName, constructor, instantiation, fields', values, shape, info,
              fieldsFound', valuesTyped⟩ := data_constructed typed
            subst shape
            obtain ⟨expected, expectedInfo, expectedName⟩ :=
              constructorInfo_of_fields (data := data)
                (by rw [← same, ← Context.constructorFields_data]; exact fieldsFound)
            simp only [Pattern.erase, expectedInfo, Option.getD_some, Model.matchPattern] at found
            split at found
            · rename_i sameName
              have names : name = constructorName := by
                rw [← expectedName, ← constructorInfo_name info]
                simpa using sameName
              subst names
              obtain ⟨_, valueShape⟩ := constructorFields_value fieldsFound'
              simp only [Ty.data.injEq] at valueShape
              have arguments' : instantiation = typeArguments.toList := by
                rw [valueShape.2, Types.toList_ofList]
              subst arguments'
              rw [Context.constructorFields_data, same, fieldsFound'] at fieldsFound
              simp only [Option.some.injEq, Prod.mk.injEq] at fieldsFound
              rw [fieldsFound.1] at valuesTyped
              exact matchAll_typed same arguments fields values bound valuesTyped found
            · contradiction
          · contradiction
        · contradiction
      | _ => simp [patternBindings] at bound
    | .as name pattern, type, value, _, _, bound, typed, found => by
      simp only [patternBindings] at bound
      cases inner : patternBindings context pattern type with
      | none => simp [inner] at bound
      | some innerBindings =>
        simp only [inner, Option.map_some, Option.some.injEq] at bound
        subst bound
        simp only [Pattern.erase, Model.matchPattern] at found
        cases innerMatch : Model.matchPattern (pattern.erase data) value with
        | none => simp [innerMatch] at found
        | some innerMatched =>
          simp only [innerMatch, Option.map_some, Option.some.injEq] at found
          subst found
          exact .cons typed.mono (matchPattern_typed same pattern type value inner typed innerMatch)
    | .or alternatives, type, value, _, _, bound, typed, found => by
      simp only [patternBindings] at bound
      split at bound
      · rename_i matching
        simp only [Option.some.injEq] at bound
        subst bound
        simp only [Pattern.erase, Model.matchPattern] at found
        exact matchFirst_typed same alternatives type value matching typed found
      · contradiction

  /-- Alternatives that bind no names, of which one matches a value of their type, bind
  nothing. -/
  theorem matchFirst_typed {data : List DataType} {context : Context} (same : context.data = data) :
      (alternatives : List Pattern) → (type : Ty) → (value : Model.Value) →
      {matched : Model.Environment} →
      alternativesMatch context alternatives type = true →
      ValueHasType data value type →
      Model.matchFirst (Pattern.eraseAll data alternatives) value = some matched →
      EnvironmentHasType data matched []
    | [], _, _, _, _, _, found => by
      simp [Pattern.eraseAll, Model.matchFirst] at found
    | alternative :: alternatives, type, value, _, matching, typed, found => by
      simp only [alternativesMatch, Bool.and_eq_true, decide_eq_true_eq] at matching
      simp only [Pattern.eraseAll, Model.matchFirst] at found
      cases first : Model.matchPattern (alternative.erase data) value with
      | some firstMatched =>
        simp only [first, Option.orElse_some, Option.some.injEq] at found
        subst found
        exact matchPattern_typed same alternative type value matching.1 typed first
      | none =>
        simp only [first, Option.orElse_none] at found
        exact matchFirst_typed same alternatives type value matching.2 typed found

  /-- Well-typed patterns that match values of their types bind values of their bindings'
  types. -/
  theorem matchAll_typed {data : List DataType} {context : Context} (same : context.data = data) :
      (patterns : List Pattern) → (types : List Ty) → (values : List Model.Value) →
      {bindings : List (String × Scheme)} → {matched : Model.Environment} →
      patternsBindings context patterns types = some bindings →
      ValuesHaveTypes data values types →
      Model.matchAll (Pattern.eraseAll data patterns) values = some matched →
      EnvironmentHasType data matched bindings
    | [], [], [], _, _, bound, _, found => by
      simp only [patternsBindings, Option.some.injEq] at bound
      simp only [Pattern.eraseAll, Model.matchAll, Option.some.injEq] at found
      subst bound found
      exact .nil
    | pattern :: patterns, type :: types, value :: values, _, _, bound, typed, found => by
      cases typed with
      | cons valueTyped valuesTyped =>
        simp only [patternsBindings] at bound
        split at bound
        · rename_i firstBindings otherBindings first others
          simp only [Option.some.injEq] at bound
          subst bound
          simp only [Pattern.eraseAll, Model.matchAll] at found
          split at found
          · rename_i firstMatched otherMatched firstMatch otherMatch
            simp only [Option.some.injEq] at found
            subst found
            exact EnvironmentHasType.append
              (matchAll_typed same patterns types values others valuesTyped otherMatch)
              (matchPattern_typed same pattern type value first valueTyped firstMatch)
          · contradiction
        · contradiction
    | [], _ :: _, _, _, _, bound, _, _ => by simp [patternsBindings] at bound
    | _ :: _, [], _, _, _, bound, _, _ => by simp [patternsBindings] at bound
    | [], [], _ :: _, _, _, _, typed, _ => by cases typed
    | _ :: _, _ :: _, [], _, _, _, typed, _ => by cases typed
end

end Model.Typed
