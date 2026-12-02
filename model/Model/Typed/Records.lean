/-
SPDX-FileCopyrightText: 2026 Yiyu Zhou <yiyu@yiyuzhou.io>

SPDX-License-Identifier: GPL-3.0-or-later
-/

import Model.Typed.Values

/-!
# Records

The fields of a record that evaluation builds, and of one that an update changes, have the
types that the record's type gives their labels.
-/

namespace Model.Typed

theorem Row.toList_ofList : (fields : List (String × Ty)) → (Row.ofList fields).toList = fields
  | [] => rfl
  | (_, _) :: rest => by simp only [Row.ofList, Row.toList, Row.toList_ofList rest]

/-- Inserting a field and its type into fields that match their types keeps them matched. -/
theorem FieldValuesHaveTypes.insert {data : List DataType} {label : String}
    {value : Model.Value} {type : Ty} (typed : ValueHasType data value type) :
    {fields : List (String × Model.Value)} → {types : List (String × Ty)} →
    FieldValuesHaveTypes data fields types →
    FieldValuesHaveTypes data (Model.insertByLabel (label, value) fields)
      (Model.insertByLabel (label, type) types)
  | _, _, .nil => .cons typed .nil
  | _, _, .cons (label := first) firstTyped rest => by
    by_cases before : label ≤ first
    · simp only [Model.insertByLabel, before, ite_true]
      exact .cons typed (.cons firstTyped rest)
    · simp only [Model.insertByLabel, before, ite_false]
      exact .cons firstTyped (FieldValuesHaveTypes.insert typed rest)

/-- Sorting fields that match their types by label keeps them matched. -/
theorem FieldValuesHaveTypes.sort {data : List DataType} :
    {fields : List (String × Model.Value)} → {types : List (String × Ty)} →
    FieldValuesHaveTypes data fields types →
    FieldValuesHaveTypes data (Model.sortByLabel fields) (Model.sortByLabel types)
  | _, _, .nil => .nil
  | _, _, .cons typed rest => by
    simp only [Model.sortByLabel]
    exact FieldValuesHaveTypes.insert typed (FieldValuesHaveTypes.sort rest)

theorem FieldValuesHaveTypes.labels {data : List DataType} :
    {fields : List (String × Model.Value)} → {types : List (String × Ty)} →
    FieldValuesHaveTypes data fields types → fields.map (·.1) = types.map (·.1)
  | _, _, .nil => rfl
  | _, _, .cons _ rest => by simp only [List.map_cons, FieldValuesHaveTypes.labels rest]

/-- The value that field access finds has the type that the types give its label. -/
theorem FieldValuesHaveTypes.lookup {data : List DataType} :
    {fields : List (String × Model.Value)} → {types : List (String × Ty)} →
    FieldValuesHaveTypes data fields types →
    ∀ label type value, fieldType types label = some type →
      (fields.find? (·.1 == label)).map (·.2) = some value → ValueHasType data value type
  | _, _, .nil, _, _, _, found, _ => by simp [fieldType] at found
  | _, _, .cons (label := first) typed rest, label, type, value, found, looked => by
    by_cases same : first = label
    · subst same
      simp only [fieldType, List.find?_cons, beq_self_eq_true, Option.map_some,
        Option.some.injEq] at found looked
      subst found looked
      exact typed
    · have different : (first == label) = false := by simpa using same
      simp only [fieldType, List.find?_cons, different] at found looked
      exact FieldValuesHaveTypes.lookup rest label type value found looked

/-- Fields with the labels of some types have a value for each label the types have. -/
theorem lookup_of_labels {α β : Type} :
    {fields : List (String × α)} → {types : List (String × β)} →
    fields.map (·.1) = types.map (·.1) → ∀ label type,
      (types.find? (·.1 == label)).map (·.2) = some type →
      ∃ value, (fields.find? (·.1 == label)).map (·.2) = some value
  | [], [], _, _, _, found => by simp at found
  | (first, value) :: fields, (first', type') :: types, labels, label, type, found => by
    simp only [List.map_cons, List.cons.injEq] at labels
    obtain ⟨same, labels⟩ := labels
    subst same
    by_cases here : first = label
    · subst here
      exact ⟨value, by simp⟩
    · have different : (first == label) = false := by simpa using here
      simp only [List.find?_cons, different] at found ⊢
      exact lookup_of_labels labels label type found
  | [], _ :: _, labels, _, _, _ => by simp at labels
  | _ :: _, [], labels, _, _, _ => by simp at labels

/-- The value field access finds among updates that match their types has the type found for
the label among their types. -/
theorem FieldValuesHaveTypes.find {data : List DataType} :
    {fields : List (String × Model.Value)} → {types : List (String × Ty)} →
    FieldValuesHaveTypes data fields types → ∀ label value,
      (fields.find? (·.1 == label)).map (·.2) = some value →
      ∃ type, (types.find? (·.1 == label)).map (·.2) = some type ∧ ValueHasType data value type
  | _, _, .nil, _, _, looked => by simp at looked
  | _, _, .cons (label := first) (type := type) typed rest, label, value, looked => by
    by_cases same : first = label
    · subst same
      simp only [List.find?_cons, beq_self_eq_true, Option.map_some, Option.some.injEq] at looked
      subst looked
      exact ⟨type, by simp, typed⟩
    · have different : (first == label) = false := by simpa using same
      simp only [List.find?_cons, different] at looked ⊢
      exact FieldValuesHaveTypes.find rest label value looked

/-- Finding a label among fields changed without changing their labels. -/
theorem find?_relabel {α : Type} (change : String × α → α) (label : String) :
    (fields : List (String × α)) →
    (fields.map fun field => (field.1, change field)).find? (·.1 == label) =
      (fields.find? (·.1 == label)).map fun field => (field.1, change field)
  | [] => rfl
  | field :: fields => by
    by_cases here : field.1 = label
    · simp [here]
    · have different : (field.1 == label) = false := by simpa using here
      simp only [List.map_cons, List.find?_cons, different]
      exact find?_relabel change label fields

/-- Every update of a well-typed update names a field the record has. -/
theorem updates_present {data : List DataType} {fields : List (String × Model.Value)}
    {types : List (String × Ty)} (labels : fields.map (·.1) = types.map (·.1)) :
    {updates : List (String × Model.Value)} → {updateTypes : List (String × Ty)} →
    FieldValuesHaveTypes data updates updateTypes →
    (updateTypes.all fun (label, type) => fieldType types label = some type) = true →
    (updates.all fun (label, _) => fields.any (·.1 == label)) = true
  | _, _, .nil, _ => rfl
  | _, _, .cons (label := label) (type := type) _ rest, agreeing => by
    simp only [List.all_cons, Bool.and_eq_true, decide_eq_true_eq] at agreeing ⊢
    obtain ⟨present, others⟩ := agreeing
    obtain ⟨_, found⟩ := lookup_of_labels labels label type present
    refine ⟨?_, updates_present labels rest others⟩
    cases looked : fields.find? (·.1 == label) with
    | none => simp [looked] at found
    | some entry =>
      have holds := List.find?_some looked
      exact List.any_eq_true.mpr ⟨entry, List.mem_of_find?_eq_some looked, holds⟩

/-- A well-typed update of a record gives a record of the same type. -/
theorem update_typed {data : List DataType} {fields : List (String × Model.Value)}
    {types : List (String × Ty)} {updates : List (String × Model.Value)}
    {updateTypes : List (String × Ty)}
    (labels : fields.map (·.1) = types.map (·.1))
    (fieldsTyped : ∀ label type value, fieldType types label = some type →
      (fields.find? (·.1 == label)).map (·.2) = some value → ValueHasType data value type)
    (updatesTyped : FieldValuesHaveTypes data updates updateTypes)
    (agreeing : (updateTypes.all fun (label, type) => fieldType types label = some type) = true) :
    ValueHasType data
      (.record (fields.map fun (label, value) =>
        (label, ((updates.find? (·.1 == label)).map (·.2)).getD value)))
      (.record (.ofList types)) := by
  have shape : (fields.map fun (label, value) =>
      (label, ((updates.find? (·.1 == label)).map (·.2)).getD value)) =
      fields.map fun field =>
        (field.1, ((updates.find? (·.1 == field.1)).map (·.2)).getD field.2) := by
    congr 1
  rw [shape]
  refine .record ?_ ?_
  · rw [List.map_map]
    exact labels
  · intro label type value found looked
    rw [find?_relabel (fun field => ((updates.find? (·.1 == field.1)).map (·.2)).getD field.2)]
      at looked
    cases old : fields.find? (·.1 == label) with
    | none => simp [old] at looked
    | some entry =>
      obtain ⟨entryLabel, oldValue⟩ := entry
      have sameLabel : entryLabel = label := by
        have := List.find?_some old
        simpa using this
      subst sameLabel
      simp only [old, Option.map_some, Option.some.injEq] at looked
      cases update : updates.find? (·.1 == entryLabel) with
      | none =>
        simp only [update, Option.map_none, Option.getD_none] at looked
        subst looked
        exact fieldsTyped _ type _ found (by simp [old])
      | some updateEntry =>
        simp only [update, Option.map_some, Option.getD_some] at looked
        subst looked
        obtain ⟨updateType, updateFound, updateTyped⟩ :=
          FieldValuesHaveTypes.find updatesTyped entryLabel updateEntry.2 (by simp [update])
        cases typeEntry : updateTypes.find? (·.1 == entryLabel) with
        | none => simp [typeEntry] at updateFound
        | some typeEntry' =>
          simp only [typeEntry, Option.map_some, Option.some.injEq] at updateFound
          have member := List.mem_of_find?_eq_some typeEntry
          have entryLabel' : typeEntry'.1 = entryLabel := by
            have := List.find?_some typeEntry
            simpa using this
          have agrees := List.all_eq_true.mp agreeing typeEntry' member
          simp only [decide_eq_true_eq] at agrees
          rw [entryLabel', updateFound, found] at agrees
          simp only [Option.some.injEq] at agrees
          rw [agrees]
          exact updateTyped

end Model.Typed
