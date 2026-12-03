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

/-- Clauses are safe with one more unit of fuel than their bodies. -/
theorem clauses_succ {fuel : Nat} (smaller : SafeAt fuel) :
    ∀ {context : Context} {parameters : List Ty} {result : Ty} {clauses : List Clause}
      {environment : Model.Environment} {arguments : List Model.Value},
    ClausesHaveType context parameters result clauses → Clause.monomorphicAll clauses = true →
    EnvironmentHasType context.data environment context.values →
    ValuesHaveTypes context.data arguments parameters →
    Safe context.data result
      (Model.clauses' (fuel + 1) environment (Clause.eraseAll context.data clauses) arguments)
  | _, _, _, [], _, _, .nil, _, _, _ => by
    simp only [Clause.eraseAll, Model.clauses']
    exact Holds.abort
  | context, parameters, result, .plain patterns body :: rest, environment, arguments,
      .plain bound bodyTyped restTyped, mono, environmentTyped, argumentsTyped => by
    simp only [Clause.monomorphicAll, Bool.and_eq_true] at mono
    simp only [Clause.eraseAll, Model.clauses']
    split
    · exact smaller.clauses restTyped mono.2 environmentTyped argumentsTyped
    · rename_i bindings matched
      exact smaller.eval (context := context.extend _) bodyTyped mono.1
        (EnvironmentHasType.append environmentTyped
          (matchAll_typed rfl patterns parameters arguments bound argumentsTyped matched))
  | context, parameters, result, .guarded patterns condition pattern body :: rest, environment,
      arguments, .guarded bound conditionTyped boundMore bodyTyped restTyped, mono,
      environmentTyped, argumentsTyped => by
    simp only [Clause.monomorphicAll, Bool.and_eq_true] at mono
    simp only [Clause.eraseAll, Model.clauses']
    split
    · exact smaller.clauses restTyped mono.2 environmentTyped argumentsTyped
    · rename_i bindings matched
      have innerTyped := EnvironmentHasType.append environmentTyped
        (matchAll_typed rfl patterns parameters arguments bound argumentsTyped matched)
      refine Holds.bind (smaller.eval (context := context.extend _) conditionTyped mono.1.1
        innerTyped) fun value valueTyped => ?_
      split
      · rename_i more matchedMore
        exact smaller.eval (context := (context.extend _).extend _) bodyTyped mono.1.2
          (EnvironmentHasType.append innerTyped
            (matchPattern_typed rfl pattern _ value boundMore valueTyped matchedMore))
      · exact smaller.clauses restTyped mono.2 environmentTyped argumentsTyped

/-- A call is safe with one more unit of fuel than the clauses it runs. -/
theorem call_succ {fuel : Nat} (smaller : SafeAt fuel) :
    ∀ {data : List DataType} {function : Model.Value} {parameters : List Ty} {result : Ty}
      {arguments : List Model.Value},
    ValueHasType data function (arrows parameters result) →
    function.arity = some parameters.length → ValuesHaveTypes data arguments parameters →
    Safe data result (Model.call (fuel + 1) function arguments) := by
  intro data function parameters result arguments typed arity argumentsTyped
  generalize shape : arrows parameters result = type at typed
  cases typed with
  | integer => simp [Model.Value.arity] at arity
  | text => simp [Model.Value.arity] at arity
  | constructed => simp [Model.Value.arity] at arity
  | record => simp [Model.Value.arity] at arity
  | closure same environmentTyped _ clausesNonempty clausesTyped mono erased typeShape =>
    subst same
    obtain ⟨first, rest, split, length⟩ :=
      clauses_arity (data := _) clausesNonempty clausesTyped
    rw [erased, split] at arity
    simp only [Model.Value.arity, Option.some.injEq] at arity
    obtain ⟨rfl, rfl⟩ := arrows_injective (by omega) (shape.trans typeShape)
    simp only [Model.call]
    rw [erased]
    exact smaller.clauses clausesTyped mono environmentTyped argumentsTyped
  | @recursive values definitions group name scheme type' context same valuesTyped lambdas distinct
      typedDefinitions mono groupShape found typeShape =>
    subst same
    obtain ⟨parameters', result', clauses, groupFound, body, _, clausesNonempty, clausesTyped,
      clausesMono, _⟩ := groupOf_find (data := context.data) lambdas typedDefinitions mono found
    obtain ⟨first, rest, split, length⟩ :=
      clauses_arity (data := context.data) clausesNonempty clausesTyped
    subst groupShape
    simp [Model.Value.arity, groupFound, split] at arity
    obtain ⟨rfl, rfl⟩ := arrows_injective (by omega) ((shape.trans typeShape).trans body)
    simp only [Model.call, groupFound]
    exact smaller.clauses (context := context.extend _) clausesTyped clausesMono
      (withGroup_typed rfl valuesTyped lambdas distinct typedDefinitions mono) argumentsTyped
  | partialApplication => simp [Model.Value.arity] at arity
  | primitive admittedHere schemeFound instantiated =>
    subst shape
    simp only [Model.Value.arity] at arity
    simp only [Model.call]
    exact primitive_safe (.primitive admittedHere schemeFound instantiated) arity argumentsTyped
      rfl (applied_self parameters result)
  | constructorFunction info fieldsFound _ typeShape =>
    simp only [Model.Value.arity, constructorInfo_arity info fieldsFound, Option.some.injEq]
      at arity
    obtain ⟨rfl, rfl⟩ := arrows_injective (by omega) (shape.trans typeShape)
    simp only [Model.call]
    exact Holds.pure (.constructed info fieldsFound argumentsTyped)
  | thunk => simp [Model.Value.arity] at arity

/-- Applying a function that is not a partial application to arguments. -/
theorem apply_whole {fuel : Nat} {function : Model.Value} {argument : Model.Value}
    {arguments : List Model.Value}
    (whole : ∀ inner earlier, function ≠ .partialApplication inner earlier) :
    Model.apply (fuel + 1) function (argument :: arguments) =
      match function.arity with
      | none => Model.stuck "a value that is not a function is applied"
      | some arity =>
        if (argument :: arguments).length < arity then
          pure (.partialApplication function (argument :: arguments))
        else
          Model.call fuel function ((argument :: arguments).take arity) >>= fun result =>
            Model.apply fuel result ((argument :: arguments).drop arity) := by
  cases function <;> first | rfl | exact absurd rfl (whole _ _)

/-- An application is safe with one more unit of fuel than its calls and the applications of
their results. -/
theorem apply_succ {fuel : Nat} (smaller : SafeAt fuel) :
    ∀ {data : List DataType} {function : Model.Value} {type : Ty}
      {arguments : List Model.Value} {types : List Ty} {result : Ty},
    ValueHasType data function type → ValuesHaveTypes data arguments types →
    applied type types = some result → Safe data result (Model.apply (fuel + 1) function arguments) := by
  intro data function type arguments types result typed argumentsTyped found
  cases argumentsTyped with
  | nil =>
    simp only [applied, Option.some.injEq] at found
    subst found
    simp only [Model.apply]
    exact Holds.pure typed
  | @cons argument arguments argumentType argumentTypes argumentTyped restTyped =>
    by_cases isPartial : ∃ inner earlier, function = .partialApplication inner earlier
    · obtain ⟨inner, earlier, rfl⟩ := isPartial
      cases typed with
      | partialApplication innerTyped _ earlierTyped _ _ typeShape =>
        subst typeShape
        simp only [Model.apply]
        refine smaller.apply innerTyped
          (ValuesHaveTypes.append (.cons argumentTyped restTyped) earlierTyped) ?_
        rw [arrows_append, applied_append]
        exact found
    · have whole : ∀ inner earlier, function ≠ .partialApplication inner earlier :=
        fun inner earlier same => isPartial ⟨inner, earlier, same⟩
      obtain ⟨parameters, result', typeShape, nonempty, arity⟩ :=
        function_shape typed (applied_arrow found) whole
      subst typeShape
      have lengths := (ValuesHaveTypes.cons argumentTyped restTyped).length
      obtain ⟨short, long⟩ := applied_arrows_prefix found
      rw [apply_whole whole, arity]
      simp only
      split
      · rename_i fewer
        rw [lengths] at fewer
        obtain ⟨taken, rfl⟩ := short fewer
        refine Holds.pure (.partialApplication
          (parameters := parameters.take (argumentType :: argumentTypes).length)
          (later := parameters.drop (argumentType :: argumentTypes).length) ?_ ?_ ?_ ?_ ?_ rfl)
        · rw [List.take_append_drop]
          exact typed
        · rw [arity, ← List.length_append, List.take_append_drop]
        · rw [← taken]
          exact .cons argumentTyped restTyped
        · rw [← taken]
          simp
        · intro empty
          rw [List.drop_eq_nil_iff] at empty
          omega
      · rename_i enough
        rw [lengths] at enough
        obtain ⟨taken, reached⟩ := long (by omega)
        have prefixTyped := ValuesHaveTypes.take parameters.length (.cons argumentTyped restTyped)
        rw [taken] at prefixTyped
        exact Holds.bind (smaller.call typed arity prefixTyped) fun value valueTyped =>
          smaller.apply valueTyped (ValuesHaveTypes.drop _ (.cons argumentTyped restTyped))
            reached

/-- Terms in order are safe with one more unit of fuel than each of them. -/
theorem evalAll_succ {fuel : Nat} (smaller : SafeAt fuel) :
    ∀ {context : Context} {terms : List Term} {types : List Ty} {environment : Model.Environment},
    AllHaveTypes context terms types → Term.monomorphicAll terms = true →
    EnvironmentHasType context.data environment context.values →
    Holds (fun values => ValuesHaveTypes context.data values types)
      (Model.evalAll (fuel + 1) environment (Term.eraseAll context.data terms))
  | _, [], _, _, .nil, _, _ => by
    simp only [Term.eraseAll, Model.evalAll]
    exact Holds.pure .nil
  | _, _ :: _, _, _, .cons termTyped restTyped, mono, environmentTyped => by
    simp only [Term.monomorphicAll, Bool.and_eq_true] at mono
    simp only [Term.eraseAll, Model.evalAll]
    exact Holds.bind (smaller.eval termTyped mono.1 environmentTyped) fun value valueTyped =>
      Holds.bind (smaller.evalAll restTyped mono.2 environmentTyped) fun values valuesTyped =>
        Holds.pure (.cons valueTyped valuesTyped)

/-- Fields in order are safe with one more unit of fuel than each of their values. -/
theorem evalFields_succ {fuel : Nat} (smaller : SafeAt fuel) :
    ∀ {context : Context} {fields : List Field} {types : List (String × Ty)}
      {environment : Model.Environment},
    FieldsHaveTypes context fields types → Field.monomorphicAll fields = true →
    EnvironmentHasType context.data environment context.values →
    Holds (fun values => FieldValuesHaveTypes context.data values types)
      (Model.evalFields (fuel + 1) environment (Field.eraseAll context.data fields))
  | _, [], _, _, .nil, _, _ => by
    simp only [Field.eraseAll, Model.evalFields]
    exact Holds.pure .nil
  | _, .mk _ _ :: _, _, _, .cons valueTyped restTyped, mono, environmentTyped => by
    simp only [Field.monomorphicAll, Bool.and_eq_true] at mono
    simp only [Field.eraseAll, Model.evalFields]
    exact Holds.bind (smaller.eval valueTyped mono.1 environmentTyped) fun value typed =>
      Holds.bind (smaller.evalFields restTyped mono.2 environmentTyped) fun values valuesTyped =>
        Holds.pure (.cons typed valuesTyped)

theorem erase_block_nil (data : List DataType) (body : Term) :
    (Term.block [] body).erase data = .block [] (body.erase data) := by
  simp [Term.erase, Group.eraseAll]

theorem erase_block_functions (data : List DataType) (definitions : List Definition)
    (groups : List Group) (body : Term) :
    (Term.block (.functions definitions :: groups) body).erase data =
      .block (Definition.eraseAll data definitions) ((Term.block groups body).erase data) := by
  simp [Term.erase, Group.eraseAll]

theorem erase_block_value (data : List DataType) (name : String) (scheme : Scheme) (value : Term)
    (groups : List Group) (body : Term) :
    (Term.block (.value (.mk name scheme value) :: groups) body).erase data =
      .block [(name, .force (.delay (value.erase data)))] ((Term.block groups body).erase data) := by
  simp [Term.erase, Group.eraseAll]

theorem withGroup_nil (values : Model.Environment) : Model.withGroup values [] = values := by
  simp [Model.withGroup]

/-- Evaluating a term is safe with one more unit of fuel than everything it evaluates. -/
theorem eval_succ {fuel : Nat} (smaller : ∀ less, less ≤ fuel → SafeAt less) :
    ∀ {context : Context} {term : Term} {type : Ty} {environment : Model.Environment},
    HasType context term type → term.monomorphic = true →
    EnvironmentHasType context.data environment context.values →
    Safe context.data type (Model.eval (fuel + 1) environment (term.erase context.data)) := by
  intro context term type environment typed mono environmentTyped
  have current := smaller fuel (Nat.le_refl fuel)
  cases typed with
  | @«variable» _ name instantiation scheme _ found instantiated =>
    obtain ⟨schemeMono, value, valueFound, valueTyped⟩ := environmentTyped.lookup found
    obtain ⟨_, rfl⟩ := Scheme.instantiate_mono schemeMono instantiated
    simp only [Term.erase, Model.eval]
    rw [lookup_ok valueFound]
    exact valueTyped
  | integer =>
    simp only [Term.erase, Model.eval]
    exact Holds.pure .integer
  | text =>
    simp only [Term.erase, Model.eval]
    exact Holds.pure .text
  | @constructor _ name instantiation fields value fieldsFound =>
    rw [Context.constructorFields_data] at fieldsFound
    obtain ⟨info, infoFound, _⟩ := constructorInfo_of_fields fieldsFound
    have arity := constructorInfo_arity infoFound fieldsFound
    simp only [Term.erase, infoFound, Model.eval]
    by_cases empty : fields = []
    · subst empty
      simp only [arity, List.length_nil, beq_self_eq_true, ite_true]
      exact Holds.pure (.constructed infoFound fieldsFound .nil)
    · have nonzero : (info.arity == 0) = false := by
        rw [arity]
        simpa using empty
      simp only [nonzero]
      exact Holds.pure (.constructorFunction infoFound fieldsFound empty rfl)
  | primitive admittedHere schemeFound instantiated =>
    simp only [Term.erase, Model.eval]
    exact Holds.pure (.primitive admittedHere schemeFound instantiated)
  | lambda nonempty clausesNonempty clausesTyped =>
    simp only [Term.monomorphic] at mono
    simp only [Term.erase, Model.eval]
    exact Holds.pure (.closure rfl environmentTyped nonempty clausesNonempty clausesTyped mono rfl rfl)
  | apply functionTyped argumentsTyped found =>
    simp only [Term.monomorphic, Bool.and_eq_true] at mono
    simp only [Term.erase, Model.eval]
    exact Holds.bind (current.eval functionTyped mono.1 environmentTyped) fun function typed =>
      Holds.bind (current.evalAll argumentsTyped mono.2 environmentTyped) fun arguments typed' =>
        current.apply typed typed' found
  | @block _ groups inner body _ groupsTyped bodyTyped =>
    simp only [Term.monomorphic, Bool.and_eq_true] at mono
    cases groupsTyped with
    | nil =>
      rw [erase_block_nil]
      simp only [Model.eval, Model.lambdasOf, List.filterMap_nil]
      cases fuel with
      | zero => simp only [Model.evalBlock]; exact Holds.outOfFuel
      | succ less =>
        simp only [Model.evalBlock]
        refine Holds.bind (Holds.pure (property := fun values => values = environment) rfl) ?_
        intro values same
        subst same
        rw [withGroup_nil]
        exact current.eval bodyTyped mono.2 environmentTyped
    | @functions _ definitions rest _ lambdas distinct _ definitionsTyped restTyped =>
      simp only [Group.monomorphicAll, Bool.and_eq_true] at mono
      rw [erase_block_functions]
      simp only [Model.eval, lambdasOf_eraseAll lambdas]
      have afterTyped := withGroup_typed (values := environment) rfl environmentTyped lambdas
        distinct definitionsTyped mono.1.1
      rcases evalBlock_lambdas (data := context.data) (group := groupOf context.data definitions)
          fuel environment definitions lambdas with done | stopped
      · rw [done]
        exact current.eval (context := context.extend (Group.functions definitions).bindings)
          (.block restTyped bodyTyped) (by simp [Term.monomorphic, mono.1.2, mono.2]) afterTyped
      · rw [stopped]
        exact Holds.outOfFuel
    | @value _ name scheme value rest _ valueTyped _ restTyped =>
      simp only [Group.monomorphicAll, Bool.and_eq_true, List.isEmpty_iff] at mono
      rw [erase_block_value]
      simp only [Model.eval, Model.lambdasOf, List.filterMap_cons, List.filterMap_nil]
      cases fuel with
      | zero => simp only [Model.evalBlock]; exact Holds.outOfFuel
      | succ less =>
        simp only [Model.evalBlock, withGroup_nil]
        have computed : Holds (fun computed => ValueHasType context.data computed scheme.body)
            (Model.eval less environment (.force (.delay (value.erase context.data)))) := by
          cases less with
          | zero => simp only [Model.eval]; exact Holds.outOfFuel
          | succ least =>
            simp only [Model.eval]
            cases least with
            | zero => simp only [Model.eval]; exact Holds.outOfFuel
            | succ smallest =>
              simp only [Model.eval]
              exact (smaller (smallest + 1) (by omega)).eval valueTyped mono.1.1.2 environmentTyped
        refine Holds.bind (first := fun values =>
          EnvironmentHasType context.data values ((name, scheme) :: context.values)) ?_ ?_
        · refine Holds.bind computed fun computed computedTyped => ?_
          cases less with
          | zero => simp only [Model.evalBlock]; exact Holds.outOfFuel
          | succ least =>
            simp only [Model.evalBlock]
            exact Holds.pure (.cons mono.1.1.1 computedTyped environmentTyped)
        · intro values valuesTyped
          exact current.eval (context := context.extend [(name, scheme)]) (.block restTyped bodyTyped)
            (by simp [Term.monomorphic, mono.1.2, mono.2]) valuesTyped
  | @record _ fields types fieldsTyped _ =>
    simp only [Term.monomorphic] at mono
    simp only [Term.erase, Model.eval]
    refine Holds.bind (current.evalFields fieldsTyped mono environmentTyped) fun values valuesTyped => ?_
    have sorted := FieldValuesHaveTypes.sort valuesTyped
    exact Holds.pure (.record sorted.labels sorted.lookup)
  | @field _ record row label _ recordTyped fieldFound =>
    simp only [Term.monomorphic] at mono
    simp only [Term.erase, Model.eval]
    refine Holds.bind (current.eval recordTyped mono environmentTyped) fun computed computedTyped => ?_
    obtain ⟨fields, types, rfl, rfl, labels, lookups⟩ := record_canonical computedTyped
    rw [Row.toList_ofList] at fieldFound
    obtain ⟨value, found⟩ := lookup_of_labels labels label _ fieldFound
    simp only
    rw [lookup_ok found]
    exact lookups label _ value fieldFound found
  | @update _ record row updates types recordTyped updatesTyped agreeing =>
    simp only [Term.monomorphic, Bool.and_eq_true] at mono
    simp only [Term.erase, Model.eval]
    refine Holds.bind (current.eval recordTyped mono.1 environmentTyped) fun computed computedTyped => ?_
    refine Holds.bind (current.evalFields updatesTyped mono.2 environmentTyped) fun values valuesTyped => ?_
    obtain ⟨fields, rowTypes, rfl, rfl, labels, lookups⟩ := record_canonical computedTyped
    rw [Row.toList_ofList] at agreeing
    simp only [updates_present labels valuesTyped agreeing, ite_true]
    exact Holds.pure (update_typed labels lookups valuesTyped agreeing)
  | delay innerTyped =>
    simp only [Term.monomorphic] at mono
    simp only [Term.erase, Model.eval]
    exact Holds.pure (.thunk rfl environmentTyped innerTyped mono rfl)
  | force innerTyped =>
    simp only [Term.monomorphic] at mono
    simp only [Term.erase, Model.eval]
    refine Holds.bind (current.eval innerTyped mono environmentTyped) fun computed computedTyped => ?_
    obtain ⟨saved, term, savedContext, rfl, same, savedTyped, termTyped, termMono⟩ :=
      lazy_canonical computedTyped
    simp only
    rw [← same]
    exact current.eval termTyped termMono (same ▸ savedTyped)

/-- Every function of the evaluator is safe at every amount of fuel. -/
theorem safeAt : (fuel : Nat) → SafeAt fuel
  | 0 => safeAt_zero
  | fuel + 1 =>
    have smaller : ∀ less, less ≤ fuel → SafeAt less := fun less _ => safeAt less
    { eval := eval_succ smaller
      evalAll := evalAll_succ (smaller fuel (Nat.le_refl fuel))
      evalFields := evalFields_succ (smaller fuel (Nat.le_refl fuel))
      apply := apply_succ (smaller fuel (Nat.le_refl fuel))
      call := call_succ (smaller fuel (Nat.le_refl fuel))
      clauses := clauses_succ (smaller fuel (Nat.le_refl fuel)) }
termination_by fuel => fuel
decreasing_by omega

/-- Type safety for monomorphic programs. -/
theorem type_safety : TypeSafety :=
  fun fuel _ _ _ _ typed mono environmentTyped => (safeAt fuel).eval typed mono environmentTyped

-- The proofs use only Lean's standard axioms, so a `sorry` anywhere in them fails the build
/-- info: 'Model.Typed.type_safety' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms type_safety

/-- info: 'Model.Typed.infer_sound' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms infer_sound

end Model.Typed
