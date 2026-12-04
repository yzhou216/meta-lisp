/-
SPDX-FileCopyrightText: 2026 Yiyu Zhou <yiyu@yiyuzhou.io>

SPDX-License-Identifier: GPL-3.0-or-later
-/

import Model.Typed.Records

/-!
# Equality types

Two values of a type that admits equality can be compared: the evaluator's structural order
never meets a function or a thunk in them, so it never gets stuck.  A type variable admits
equality only by assumption, and no value has a type variable as its type, so the variables
that admit equality do not matter here.  The proof follows the order's recursion: two values
of a data type built by the same constructor have fields of the same types, which admit
equality since the data type does, and two records of a type have the type's fields in order,
since a record type that admits equality has no label twice.
-/

namespace Model.Typed

/-- Two members of a list with the same image under a function whose images are distinct are
the same. -/
theorem eq_of_nodup_map {α β : Type} {function : α → β} {first second : α} :
    {elements : List α} → (elements.map function).Nodup → first ∈ elements → second ∈ elements →
    function first = function second → first = second
  | [], _, member, _, _ => by simp at member
  | head :: rest, distinct, firstMember, secondMember, same => by
    simp only [List.map_cons, List.nodup_cons, List.mem_map, not_exists, not_and] at distinct
    rcases List.mem_cons.mp firstMember with rfl | firstInRest <;>
      rcases List.mem_cons.mp secondMember with rfl | secondInRest
    · rfl
    · exact absurd same.symm (distinct.1 _ secondInRest)
    · exact absurd same (distinct.1 _ firstInRest)
    · exact eq_of_nodup_map distinct.2 firstInRest secondInRest same

/-- Two elements that the first index of what they satisfy tells apart are found at the same
index only when they are the same element. -/
theorem find?_of_findIdx? {α : Type} {first second : α → Bool} {found found' : α} :
    (elements : List α) → elements.find? first = some found →
    elements.find? second = some found' →
    (elements.findIdx? first).getD 0 = (elements.findIdx? second).getD 0 → found = found'
  | [], firstFound, _, _ => by simp at firstFound
  | head :: rest, firstFound, secondFound, same => by
    rw [List.find?_cons] at firstFound secondFound
    rw [List.findIdx?_cons, List.findIdx?_cons] at same
    have someIndex : ∀ {test : α → Bool} {element : α}, rest.find? test = some element →
        ∃ index, rest.findIdx? test = some index := by
      intro test element elementFound
      cases indexFound : rest.findIdx? test with
      | some index => exact ⟨index, rfl⟩
      | none =>
        have isSome := List.findIdx?_isSome (xs := rest) (p := test)
        rw [indexFound] at isSome
        have exists' : (rest.find? test).isSome := by rw [elementFound]; rfl
        rw [List.find?_isSome] at exists'
        obtain ⟨element', member, holds⟩ := exists'
        have any : rest.any test = true := List.any_eq_true.mpr ⟨element', member, holds⟩
        simp [any] at isSome
    cases firstHead : first head <;> cases secondHead : second head <;>
      simp only [firstHead, secondHead, Option.some.injEq, ite_true, ite_false,
        Bool.false_eq_true] at firstFound secondFound same
    · obtain ⟨index, indexFound⟩ := someIndex firstFound
      obtain ⟨index', indexFound'⟩ := someIndex secondFound
      rw [indexFound, indexFound'] at same
      simp only [Option.map_some, Option.getD_some, Nat.add_right_cancel_iff] at same
      refine find?_of_findIdx? rest firstFound secondFound ?_
      rw [indexFound, indexFound', same]
    · obtain ⟨index, indexFound⟩ := someIndex firstFound
      rw [indexFound] at same
      simp at same
    · obtain ⟨index, indexFound⟩ := someIndex secondFound
      rw [indexFound] at same
      simp at same
    · rw [← firstFound, ← secondFound]

/-- Where the constructor lookup finds a constructor: among the constructors of one of the data
types. -/
theorem Context.constructor_found {context : Context} {name : String} {type : DataType}
    {fields : List Ty} (found : context.constructor name = some (type, fields)) :
    type ∈ context.data ∧ ∃ label, type.constructors.find? (·.1 == name) = some (label, fields) := by
  unfold Context.constructor at found
  obtain ⟨candidate, member, candidateFound⟩ := List.exists_of_findSome?_eq_some found
  cases constructorFound : candidate.constructors.find? (·.1 == name) with
  | none => simp [constructorFound] at candidateFound
  | some constructor =>
    simp only [constructorFound, Option.map_some, Option.some.injEq, Prod.mk.injEq] at candidateFound
    obtain ⟨rfl, rfl⟩ := candidateFound
    exact ⟨member, constructor.1, constructorFound⟩

/-- What a constructor of a data type gives at an instantiation. -/
theorem Context.constructorFields_found {context : Context} {name typeName : String}
    {instantiation : List Ty} {fields : List Ty} {arguments : Types}
    (found : context.constructorFields name instantiation = some (fields, .data typeName arguments)) :
    ∃ type raw, context.constructor name = some (type, raw) ∧ type.name = typeName ∧
      arguments = .ofList instantiation ∧
      type.parameters.length = instantiation.length ∧
      fields = raw.map (·.substitute (type.parameters.zip instantiation)) := by
  unfold Context.constructorFields at found
  split at found
  · rename_i type raw constructorFound
    split at found
    · rename_i lengths
      simp only [Option.some.injEq, Prod.mk.injEq, Ty.data.injEq] at found
      obtain ⟨rfl, rfl, rfl⟩ := found
      exact ⟨type, raw, constructorFound, rfl, rfl, lengths, rfl⟩
    · contradiction
  · contradiction

theorem Types.ofList_injective : {first second : List Ty} → Types.ofList first = Types.ofList second →
    first = second := by
  intro first second same
  have lists := congrArg Types.toList same
  rwa [Types.toList_ofList, Types.toList_ofList] at lists

theorem Row.ofList_injective {first second : List (String × Ty)}
    (same : Row.ofList first = Row.ofList second) : first = second := by
  have lists := congrArg Row.toList same
  rwa [Row.toList_ofList, Row.toList_ofList] at lists

theorem Types.admitsEquality_ofList {data : List DataType} {equatable : List String} :
    (types : List Ty) → (Types.ofList types).admitsEquality data equatable = true →
    ∀ type ∈ types, type.admitsEquality data equatable = true
  | [], _, _, member => by simp at member
  | head :: tail, admits, type, member => by
    simp only [Types.ofList, Types.admitsEquality, Bool.and_eq_true] at admits
    rcases List.mem_cons.mp member with rfl | inTail
    · exact admits.1
    · exact Types.admitsEquality_ofList tail admits.2 type inTail

theorem Row.admitsEquality_ofList {data : List DataType} {equatable : List String} :
    (fields : List (String × Ty)) → (Row.ofList fields).admitsEquality data equatable = true →
    ∀ field ∈ fields, field.2.admitsEquality data equatable = true
  | [], _, _, member => by simp at member
  | (label, head) :: tail, admits, field, member => by
    simp only [Row.ofList, Row.admitsEquality, Bool.and_eq_true] at admits
    rcases List.mem_cons.mp member with rfl | inTail
    · exact admits.1
    · exact Row.admitsEquality_ofList tail admits.2 field inTail

/-- Two values of a data type that admits equality, built by constructors at the same index,
have fields of the same types, each of which admits equality. -/
theorem constructed_same_fields {data : List DataType} {equatable : List String}
    (wellFormed : dataWellFormed data = true)
    {name name' typeName : String} {constructor constructor' : Model.Constructor}
    {instantiation instantiation' fields fields' : List Ty} {arguments : Types}
    (info : constructorInfo data name = some constructor)
    (found : Context.constructorFields { data, values := [] } name instantiation =
      some (fields, .data typeName arguments))
    (info' : constructorInfo data name' = some constructor')
    (found' : Context.constructorFields { data, values := [] } name' instantiation' =
      some (fields', .data typeName arguments))
    (admits : (Ty.data typeName arguments).admitsEquality data equatable = true)
    (index : constructor.index = constructor'.index) :
    fields = fields' ∧ ∀ field ∈ fields, field.admitsEquality data equatable = true := by
  obtain ⟨type, raw, constructorFound, named, rfl, lengths, rfl⟩ :=
    Context.constructorFields_found found
  obtain ⟨type', raw', constructorFound', named', sameArguments, _, rfl⟩ :=
    Context.constructorFields_found found'
  have sameInstantiation := Types.ofList_injective sameArguments
  subst sameInstantiation
  obtain ⟨member, label, rawFound⟩ := Context.constructor_found constructorFound
  obtain ⟨member', label', rawFound'⟩ := Context.constructor_found constructorFound'
  have sameType : type = type' :=
    eq_of_nodup_map (dataWellFormed.names wellFormed) member member' (named.trans named'.symm)
  subst sameType
  unfold constructorInfo at info info'
  simp only [Context.constructor] at constructorFound constructorFound'
  simp only [Context.constructor, constructorFound, constructorFound', Option.map_some,
    Option.some.injEq] at info info'
  subst info
  subst info'
  have sameRaw : (label, raw) = (label', raw') :=
    find?_of_findIdx? type.constructors rawFound rawFound' index
  simp only [Prod.mk.injEq] at sameRaw
  obtain ⟨_, rfl⟩ := sameRaw
  refine ⟨rfl, fun field fieldMember => ?_⟩
  simp only [Ty.admitsEquality, Bool.and_eq_true] at admits
  obtain ⟨equality, argumentsAdmit⟩ := admits
  have typeFound : data.find? (·.name == typeName) = some type := by
    cases search : data.find? (·.name == typeName) with
    | none =>
      have absent := List.find?_eq_none.mp search type member
      simp [named] at absent
    | some other =>
      have otherMember := List.mem_of_find?_eq_some search
      have otherNamed : other.name = typeName := by simpa using List.find?_some search
      rw [eq_of_nodup_map (dataWellFormed.names wellFormed) otherMember member
        (otherNamed.trans named.symm)]
  simp only [dataEquality, typeFound] at equality
  have equalityWellFormed :=
    List.all_eq_true.mp (dataWellFormed.equality wellFormed) type member
  simp only [DataType.equalityWellFormed, equality, Bool.not_true, Bool.false_or,
    List.all_eq_true] at equalityWellFormed
  obtain ⟨rawField, rawMember, rfl⟩ := List.mem_map.mp fieldMember
  have rawAdmits := equalityWellFormed (label, raw) (List.mem_of_find?_eq_some rawFound) rawField
    rawMember
  refine Ty.admitsEquality_substitute _ (fun parameter parameterMember => ?_) rawField rawAdmits
  obtain ⟨argument, argumentFound⟩ :=
    assigned_zip_mem type.parameters instantiation lengths parameterMember
  rw [Ty.substitute_variable, argumentFound, Option.getD_some]
  exact Types.admitsEquality_ofList instantiation argumentsAdmit argument
    (assigned_zip_value_mem _ _ argumentFound)

/-- The fields of a record whose type has no label twice have its field types in order. -/
theorem fieldValues_of_lookups {data : List DataType} :
    (fields : List (String × Model.Value)) → (types : List (String × Ty)) →
    (types.map (·.1)).Nodup → fields.map (·.1) = types.map (·.1) →
    (∀ label type value, fieldType types label = some type →
      (fields.find? (·.1 == label)).map (·.2) = some value → ValueHasType data value type) →
    FieldValuesHaveTypes data fields types
  | [], [], _, _, _ => .nil
  | [], _ :: _, _, labels, _ => by simp at labels
  | _ :: _, [], _, labels, _ => by simp at labels
  | (label, value) :: fields, (label', type) :: types, distinct, labels, lookups => by
    simp only [List.map_cons, List.cons.injEq] at labels
    obtain ⟨rfl, labels⟩ := labels
    simp only [List.map_cons, List.nodup_cons] at distinct
    refine .cons (lookups label type value (by simp [fieldType]) (by simp)) ?_
    refine fieldValues_of_lookups fields types distinct.2 labels fun other otherType otherValue
      otherFound valueFound => lookups other otherType otherValue ?_ ?_
    · have different : label ≠ other := by
        intro same
        subst same
        obtain ⟨entry, entryFound⟩ : ∃ entry, types.find? (·.1 == label) = some entry := by
          cases search : types.find? (·.1 == label) with
          | none => simp [fieldType, search] at otherFound
          | some entry => exact ⟨entry, rfl⟩
        have named : entry.1 = label := by simpa using List.find?_some entryFound
        exact distinct.1 (List.mem_map.mpr ⟨entry, List.mem_of_find?_eq_some entryFound, named⟩)
      have unequal : (label == other) = false := by simpa using different
      simp only [fieldType, List.find?_cons, unequal] at otherFound ⊢
      exact otherFound
    · have different : label ≠ other := by
        intro same
        subst same
        obtain ⟨entry, entryFound⟩ : ∃ entry, types.find? (·.1 == label) = some entry := by
          cases search : types.find? (·.1 == label) with
          | none => simp [fieldType, search] at otherFound
          | some entry => exact ⟨entry, rfl⟩
        have named : entry.1 = label := by simpa using List.find?_some entryFound
        exact distinct.1 (List.mem_map.mpr ⟨entry, List.mem_of_find?_eq_some entryFound, named⟩)
      have unequal : (label == other) = false := by simpa using different
      simp only [List.find?_cons, unequal]
      exact valueFound

/-- Whether a value is a datum, which the order can compare. -/
def comparable : Model.Value → Bool
  | .integer _ | .float _ | .text _ | .constructed .. | .record _ => true
  | _ => false

/-- A value of a type that admits equality is a datum. -/
theorem comparable_of_admits {data : List DataType} {equatable : List String}
    {value : Model.Value} {type : Ty} (typed : ValueHasType data value type)
    (admits : type.admitsEquality data equatable = true) : comparable value = true := by
  rcases function_types typed with arrow | ⟨_, rfl⟩ | ⟨_, rfl⟩ | ⟨_, _, rfl⟩ | ⟨_, rfl⟩ |
      ⟨_, _, rfl⟩ | ⟨_, rfl⟩
  · cases type <;> simp [Ty.isArrow, Ty.admitsEquality] at arrow admits
  · rfl
  · rfl
  · rfl
  · rfl
  · cases typed
    simp [Ty.admitsEquality] at admits
  · rfl

mutual
  /-- Two values of a type that admits equality compare without getting stuck. -/
  theorem compare_admitted {data : List DataType} {equatable : List String}
      (wellFormed : dataWellFormed data = true) :
      (left right : Model.Value) → (type : Ty) → type.admitsEquality data equatable = true →
      ValueHasType data left type → ValueHasType data right type →
      ∃ ordering, Model.compare left right = .ok ordering
    | .integer _, right, type, _, leftTyped, rightTyped => by
      cases leftTyped
      obtain ⟨_, rfl⟩ := integer_canonical rightTyped
      exact ⟨_, rfl⟩
    | .float _, right, type, _, leftTyped, rightTyped => by
      cases leftTyped
      obtain ⟨_, rfl⟩ := float_canonical rightTyped
      exact ⟨_, rfl⟩
    | .text _, right, type, _, leftTyped, rightTyped => by
      cases leftTyped
      obtain ⟨_, rfl⟩ := text_canonical rightTyped
      exact ⟨_, rfl⟩
    | .constructed constructor values, right, type, admits, leftTyped, rightTyped => by
      cases leftTyped with
      | constructed info found valuesTyped =>
        obtain ⟨typeName, rfl⟩ := constructorFields_value found
        obtain ⟨_, constructor', _, fields', values', rfl, info', found', valuesTyped'⟩ :=
          data_constructed rightTyped
        simp only [Model.compare]
        split
        · rename_i index
          obtain ⟨rfl, fieldsAdmit⟩ := constructed_same_fields wellFormed info found info' found'
            admits (Nat.compare_eq_eq.mp index)
          exact compareAll_admitted wellFormed values values' _ fieldsAdmit valuesTyped valuesTyped'
        · exact ⟨_, rfl⟩
    | .record fields, right, type, admits, leftTyped, rightTyped => by
      cases leftTyped with
      | @record _ types labels lookups =>
        obtain ⟨fields', types', rfl, sameRow, labels', lookups'⟩ := record_canonical rightTyped
        have sameTypes := Row.ofList_injective sameRow
        subst sameTypes
        simp only [Ty.admitsEquality, Bool.and_eq_true, decide_eq_true_eq,
          Row.toList_ofList] at admits
        obtain ⟨distinct, fieldsAdmit⟩ := admits
        simp only [Model.compare]
        split
        · exact compareFields_admitted wellFormed fields fields' types
            (Row.admitsEquality_ofList types fieldsAdmit)
            (fieldValues_of_lookups fields types distinct labels lookups)
            (fieldValues_of_lookups fields' types distinct labels' lookups')
        · exact ⟨_, rfl⟩
    | .closure .., _, _, admits, leftTyped, _ =>
      absurd (comparable_of_admits leftTyped admits) (by simp [comparable])
    | .recursive .., _, _, admits, leftTyped, _ =>
      absurd (comparable_of_admits leftTyped admits) (by simp [comparable])
    | .partialApplication .., _, _, admits, leftTyped, _ =>
      absurd (comparable_of_admits leftTyped admits) (by simp [comparable])
    | .primitive _, _, _, admits, leftTyped, _ =>
      absurd (comparable_of_admits leftTyped admits) (by simp [comparable])
    | .constructorFunction _, _, _, admits, leftTyped, _ =>
      absurd (comparable_of_admits leftTyped admits) (by simp [comparable])
    | .thunk .., _, _, admits, leftTyped, _ =>
      absurd (comparable_of_admits leftTyped admits) (by simp [comparable])

  theorem compareAll_admitted {data : List DataType} {equatable : List String}
      (wellFormed : dataWellFormed data = true) :
      (lefts rights : List Model.Value) → (types : List Ty) →
      (∀ type ∈ types, type.admitsEquality data equatable = true) →
      ValuesHaveTypes data lefts types → ValuesHaveTypes data rights types →
      ∃ ordering, Model.compareAll lefts rights = .ok ordering
    | [], _, _, _, _, _ => ⟨.eq, by simp [Model.compareAll]; rfl⟩
    | _ :: _, [], _, _, _, _ => ⟨.eq, by simp [Model.compareAll]; rfl⟩
    | left :: lefts, right :: rights, types, admits, leftsTyped, rightsTyped => by
      cases leftsTyped with
      | cons leftTyped restTyped =>
        cases rightsTyped with
        | cons rightTyped restTyped' =>
          obtain ⟨ordering, ordered⟩ := compare_admitted wellFormed left right _
            (admits _ (List.mem_cons_self ..)) leftTyped rightTyped
          obtain ⟨rest, restOrdered⟩ := compareAll_admitted wellFormed lefts rights _
            (fun type member => admits type (List.mem_cons_of_mem _ member)) restTyped restTyped'
          simp only [Model.compareAll, ordered, bind, Except.bind]
          cases ordering
          all_goals first | exact ⟨_, restOrdered⟩ | exact ⟨_, rfl⟩

  theorem compareFields_admitted {data : List DataType} {equatable : List String}
      (wellFormed : dataWellFormed data = true) :
      (lefts rights : List (String × Model.Value)) → (types : List (String × Ty)) →
      (∀ field ∈ types, field.2.admitsEquality data equatable = true) →
      FieldValuesHaveTypes data lefts types → FieldValuesHaveTypes data rights types →
      ∃ ordering, Model.compareFields lefts rights = .ok ordering
    | [], _, _, _, _, _ => ⟨.eq, by simp [Model.compareFields]; rfl⟩
    | _ :: _, [], _, _, _, _ => ⟨.eq, by simp [Model.compareFields]; rfl⟩
    | (_, left) :: lefts, (_, right) :: rights, types, admits, leftsTyped, rightsTyped => by
      cases leftsTyped with
      | cons leftTyped restTyped =>
        cases rightsTyped with
        | cons rightTyped restTyped' =>
          obtain ⟨ordering, ordered⟩ := compare_admitted wellFormed left right _
            (admits _ (List.mem_cons_self ..)) leftTyped rightTyped
          obtain ⟨rest, restOrdered⟩ := compareFields_admitted wellFormed lefts rights _
            (fun field member => admits field (List.mem_cons_of_mem _ member)) restTyped
            restTyped'
          simp only [Model.compareFields, ordered, bind, Except.bind]
          cases ordering
          all_goals first | exact ⟨_, restOrdered⟩ | exact ⟨_, rfl⟩
end

end Model.Typed
