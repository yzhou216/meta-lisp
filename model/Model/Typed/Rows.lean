/-
SPDX-FileCopyrightText: 2026 Yiyu Zhou <yiyu@yiyuzhou.io>

SPDX-License-Identifier: GPL-3.0-or-later
-/

import Model.Typed.Check

/-!
# Rows

Substituting a row for a row variable merges the row's fields into the record's with
`mergeFields`, which sorts them by label and keeps each label once, the record's own field
winning.  The substitution lemma needs two facts of it: merging commutes with changing the
types of fields, and merging is associative.  Both follow from one property: two lists sorted
by label, each label greater than the one before, that find the same field for every label are
equal, and what the merge finds for a label is what the first list finds, or else what the
second finds.  No other fact about sorting is needed, and the fields need not be sorted, nor
their labels distinct, beforehand.
-/

namespace Model.Typed

/-! ## Lookup -/

theorem assigned_nil {β : Type} (name : String) : assigned ([] : List (String × β)) name = none :=
  rfl

theorem assigned_cons {β : Type} (key : String) (value : β) (pairs : List (String × β))
    (name : String) :
    assigned ((key, value) :: pairs) name = if key = name then some value else assigned pairs name := by
  unfold assigned
  by_cases same : key = name
  · subst same
    simp
  · have different : (key == name) = false := by simpa using same
    simp [different, same]

/-- What a lookup finds among entries that are not taken apart. -/
theorem assigned_cons_entry {β : Type} (entry : String × β) (pairs : List (String × β))
    (name : String) :
    assigned (entry :: pairs) name = if entry.1 = name then some entry.2 else assigned pairs name := by
  obtain ⟨key, value⟩ := entry
  exact assigned_cons key value pairs name

theorem assigned_append {β : Type} (name : String) :
    (first second : List (String × β)) →
    assigned (first ++ second) name = (assigned first name).or (assigned second name)
  | [], second => by simp [assigned_nil]
  | (key, value) :: first, second => by
    rw [List.cons_append, assigned_cons, assigned_cons, assigned_append name first second]
    split <;> simp

/-- What a lookup finds is an entry for the name. -/
theorem mem_of_assigned {β : Type} {name : String} {value : β} :
    {pairs : List (String × β)} → assigned pairs name = some value → (name, value) ∈ pairs
  | [], found => by simp [assigned_nil] at found
  | (key, value') :: pairs, found => by
    rw [assigned_cons] at found
    split at found
    · rename_i same
      simp only [Option.some.injEq] at found
      subst same found
      exact List.mem_cons_self ..
    · exact List.mem_cons_of_mem _ (mem_of_assigned found)

/-- A lookup finds an entry for every name that has one. -/
theorem assigned_of_mem {β : Type} {name : String} {value : β} :
    {pairs : List (String × β)} → (name, value) ∈ pairs → ∃ found, assigned pairs name = some found
  | [], member => by simp at member
  | (key, value') :: pairs, member => by
    rw [assigned_cons]
    by_cases same : key = name
    · exact ⟨value', by simp [same]⟩
    · rw [ite_eq_right_of_eq_false _ _ (eq_false same)]
      rcases List.mem_cons.mp member with here | later
      · simp only [Prod.mk.injEq] at here
        exact absurd here.1.symm same
      · exact assigned_of_mem later

/-! ## Insertion -/

theorem assigned_insertField {α : Type} (field : String × α) (label : String) :
    (fields : List (String × α)) →
    assigned (insertField field fields) label =
      if field.1 = label then some field.2 else assigned fields label
  | [] => by simp [insertField, assigned_cons_entry, assigned_nil]
  | first :: rest => by
    unfold insertField
    by_cases before : field.1 < first.1
    · simp only [before, ite_true, assigned_cons_entry]
    · by_cases same : field.1 = first.1
      · rw [ite_eq_right_of_eq_false _ _ (eq_false before), ite_eq_left_of_eq_true _ _ (eq_true same)]
        simp only [assigned_cons_entry]
        by_cases here : field.1 = label
        · simp [here]
        · have elsewhere : first.1 ≠ label := same ▸ here
          simp [here, elsewhere]
      · simp only [before, same, ite_false, assigned_cons_entry,
          assigned_insertField field label rest]
        by_cases here : first.1 = label
        · by_cases there : field.1 = label
          · exact absurd (there.trans here.symm) same
          · simp [here, there]
        · simp [here]

theorem canonicalFields_cons {α : Type} (field : String × α) (fields : List (String × α)) :
    canonicalFields (field :: fields) = insertField field (canonicalFields fields) := rfl

/-- The canonical fields find for each label what the fields find. -/
theorem assigned_canonicalFields {α : Type} (label : String) :
    (fields : List (String × α)) → assigned (canonicalFields fields) label = assigned fields label
  | [] => rfl
  | (key, value) :: fields => by
    rw [canonicalFields_cons, assigned_insertField, assigned_canonicalFields label fields,
      assigned_cons]

/-- What merged fields find for a label is what the record's fields find, or else what the
row's find. -/
theorem assigned_mergeFields {α : Type} (fields more : List (String × α)) (label : String) :
    assigned (mergeFields fields more) label = (assigned fields label).or (assigned more label) := by
  rw [mergeFields, assigned_canonicalFields, assigned_append]

theorem mem_insertField {α : Type} {field entry : String × α} :
    {fields : List (String × α)} → entry ∈ insertField field fields → entry = field ∨ entry ∈ fields
  | [], member => by simpa [insertField] using member
  | first :: rest, member => by
    unfold insertField at member
    split at member
    · simpa using member
    · split at member
      · rcases List.mem_cons.mp member with here | later
        · exact .inl here
        · exact .inr (List.mem_cons_of_mem _ later)
      · rcases List.mem_cons.mp member with here | later
        · exact .inr (here ▸ List.mem_cons_self ..)
        · rcases mem_insertField later with inserted | inRest
          · exact .inl inserted
          · exact .inr (List.mem_cons_of_mem _ inRest)

theorem mem_canonicalFields {α : Type} {entry : String × α} :
    {fields : List (String × α)} → entry ∈ canonicalFields fields → entry ∈ fields
  | [], member => by simp [canonicalFields] at member
  | field :: fields, member => by
    rw [canonicalFields_cons] at member
    rcases mem_insertField member with here | later
    · exact here ▸ List.mem_cons_self ..
    · exact List.mem_cons_of_mem _ (mem_canonicalFields later)

/-- A merged field is one of the record's or one of the row's. -/
theorem mem_mergeFields {α : Type} {entry : String × α} {fields more : List (String × α)}
    (member : entry ∈ mergeFields fields more) : entry ∈ fields ∨ entry ∈ more :=
  List.mem_append.mp (mem_canonicalFields member)

/-! ## Changing the types of fields -/

theorem insertField_map {α β : Type} (function : α → β) (field : String × α) :
    (fields : List (String × α)) →
    insertField (Prod.map id function field) (fields.map (Prod.map id function)) =
      (insertField field fields).map (Prod.map id function)
  | [] => rfl
  | first :: rest => by
    simp only [List.map_cons, insertField, Prod.map_fst, id]
    by_cases before : field.1 < first.1
    · simp [before]
    · by_cases same : field.1 = first.1
      · simp [same]
      · simp [before, same, insertField_map function field rest]

theorem canonicalFields_map {α β : Type} (function : α → β) :
    (fields : List (String × α)) →
    canonicalFields (fields.map (Prod.map id function)) =
      (canonicalFields fields).map (Prod.map id function)
  | [] => rfl
  | field :: fields => by
    rw [List.map_cons, canonicalFields_cons, canonicalFields_cons, canonicalFields_map function fields,
      insertField_map]

/-- Merging commutes with changing the types of fields. -/
theorem mergeFields_map {α β : Type} (function : α → β) (fields more : List (String × α)) :
    mergeFields (fields.map (Prod.map id function)) (more.map (Prod.map id function)) =
      (mergeFields fields more).map (Prod.map id function) := by
  rw [mergeFields, mergeFields, ← List.map_append, canonicalFields_map]

/-! ## Sorted fields -/

/-- Fields sorted by label, each label greater than the one before. -/
def Ascending {α : Type} (fields : List (String × α)) : Prop :=
  fields.Pairwise fun first second => first.1 < second.1

/-- Of two different labels, one that is not before the other is after it. -/
theorem lt_of_not_lt_of_ne {first second : String} (notBefore : ¬ first < second)
    (different : first ≠ second) : second < first := by
  rw [String.not_lt] at notBefore
  apply Decidable.byContradiction
  intro notAfter
  rw [String.not_lt] at notAfter
  exact different (String.le_antisymm notAfter notBefore)

theorem ascending_insertField {α : Type} (field : String × α) :
    {fields : List (String × α)} → Ascending fields → Ascending (insertField field fields)
  | [], _ => List.pairwise_singleton _ _
  | first :: rest, ascending => by
    unfold Ascending at ascending ⊢
    rw [List.pairwise_cons] at ascending
    obtain ⟨firstBefore, restAscending⟩ := ascending
    unfold insertField
    split
    · rename_i before
      refine List.Pairwise.cons (fun entry member => ?_) (List.Pairwise.cons firstBefore restAscending)
      rcases List.mem_cons.mp member with rfl | later
      · exact before
      · exact String.lt_trans before (firstBefore entry later)
    · split
      · rename_i _ same
        refine List.Pairwise.cons (fun entry member => ?_) restAscending
        rw [same]
        exact firstBefore entry member
      · rename_i notBefore different
        have after := lt_of_not_lt_of_ne notBefore different
        refine List.Pairwise.cons (fun entry member => ?_)
          (ascending_insertField field restAscending)
        rcases mem_insertField member with rfl | inRest
        · exact after
        · exact firstBefore entry inRest

theorem ascending_canonicalFields {α : Type} :
    (fields : List (String × α)) → Ascending (canonicalFields fields)
  | [] => List.Pairwise.nil
  | field :: fields => by
    rw [canonicalFields_cons]
    exact ascending_insertField field (ascending_canonicalFields fields)

/-- No field after the first of sorted fields has the first's label. -/
theorem assigned_ascending_head {α : Type} {field : String × α} {fields : List (String × α)}
    (ascending : Ascending (field :: fields)) : assigned fields field.1 = none := by
  unfold Ascending at ascending
  rw [List.pairwise_cons] at ascending
  cases found : assigned fields field.1 with
  | none => rfl
  | some value =>
    have after := ascending.1 _ (mem_of_assigned found)
    exact absurd after (String.lt_irrefl _)

/-- Two lists of fields sorted by label that find the same field for every label are equal. -/
theorem eq_of_ascending {α : Type} :
    {first second : List (String × α)} → Ascending first → Ascending second →
    (∀ label, assigned first label = assigned second label) → first = second
  | [], [], _, _, _ => rfl
  | [], (label, value) :: _, _, _, same => by
    have found := same label
    rw [assigned_nil, assigned_cons, ite_eq_left_of_eq_true _ _ (eq_true rfl)] at found
    cases found
  | (label, value) :: _, [], _, _, same => by
    have found := same label
    rw [assigned_nil, assigned_cons, ite_eq_left_of_eq_true _ _ (eq_true rfl)] at found
    cases found
  | (label, value) :: first, (label', value') :: second, ascending, ascending', same => by
    have firstAscending := ascending
    have secondAscending := ascending'
    unfold Ascending at ascending ascending'
    rw [List.pairwise_cons] at ascending ascending'
    -- Each list's first label is the least label of the other
    have inSecond : (label, value) ∈ (label', value') :: second := by
      have found := same label
      rw [assigned_cons, ite_eq_left_of_eq_true _ _ (eq_true rfl)] at found
      exact mem_of_assigned found.symm
    have inFirst : (label', value') ∈ (label, value) :: first := by
      have found := same label'
      rw [assigned_cons (key := label') (value := value'), ite_eq_left_of_eq_true _ _ (eq_true rfl)] at found
      exact mem_of_assigned found
    have sameLabel : label = label' := by
      rcases List.mem_cons.mp inSecond with here | later
      · exact (Prod.mk.injEq _ _ _ _ ▸ here).1
      · rcases List.mem_cons.mp inFirst with here' | later'
        · exact ((Prod.mk.injEq _ _ _ _ ▸ here').1).symm
        · exact absurd (String.lt_trans (ascending'.1 _ later) (ascending.1 _ later'))
            (String.lt_irrefl _)
    subst sameLabel
    have sameValue : value = value' := by
      have found := same label
      rw [assigned_cons, assigned_cons, ite_eq_left_of_eq_true _ _ (eq_true rfl), ite_eq_left_of_eq_true _ _ (eq_true rfl)] at found
      exact Option.some.inj found
    subst sameValue
    refine congrArg _ (eq_of_ascending ascending.2 ascending'.2 fun other => ?_)
    by_cases here : label = other
    · subst here
      rw [assigned_ascending_head firstAscending, assigned_ascending_head secondAscending]
    · have found := same other
      rw [assigned_cons, assigned_cons, ite_eq_right_of_eq_false _ _ (eq_false here), ite_eq_right_of_eq_false _ _ (eq_false here)] at found
      exact found

/-- Merging is associative. -/
theorem mergeFields_assoc {α : Type} (first second third : List (String × α)) :
    mergeFields (mergeFields first second) third = mergeFields first (mergeFields second third) :=
  eq_of_ascending (ascending_canonicalFields _) (ascending_canonicalFields _) fun label => by
    simp only [assigned_mergeFields, Option.or_assoc]

/-! ## Rows as lists -/

theorem Row.toList_ofList : (fields : List (String × Ty)) → (Row.ofList fields).toList = fields
  | [] => rfl
  | (_, _) :: rest => by simp only [Row.ofList, Row.toList, Row.toList_ofList rest]

/-- A type variable of a row is one of a field's. -/
theorem Row.mem_freeVariables {name : String} :
    (row : Row) → (name ∈ row.freeVariables ↔ ∃ entry ∈ row.toList, name ∈ entry.2.freeVariables)
  | .nil => by simp [Row.freeVariables, Row.toList]
  | .cons label type rest => by
    simp only [Row.freeVariables, Row.toList, List.mem_append, List.mem_cons,
      Row.mem_freeVariables rest]
    constructor
    · rintro (inType | ⟨entry, member, inside⟩)
      · exact ⟨(label, type), .inl rfl, inType⟩
      · exact ⟨entry, .inr member, inside⟩
    · rintro ⟨entry, rfl | member, inside⟩
      · exact .inl inside
      · exact .inr ⟨entry, member, inside⟩

/-- A type variable of a row of merged fields is one of a field's of either row. -/
theorem Row.freeVariables_mergeFields {name : String} {fields more : Row}
    (member : name ∈ (Row.ofList (mergeFields fields.toList more.toList)).freeVariables) :
    name ∈ fields.freeVariables ∨ name ∈ more.freeVariables := by
  rw [Row.mem_freeVariables, Row.toList_ofList] at member
  obtain ⟨entry, entryMember, inside⟩ := member
  rcases mem_mergeFields entryMember with inFields | inMore
  · exact .inl ((Row.mem_freeVariables fields).mpr ⟨entry, inFields, inside⟩)
  · exact .inr ((Row.mem_freeVariables more).mpr ⟨entry, inMore, inside⟩)

/-- Labels in ascending order are distinct. -/
theorem nodup_of_ascending {α : Type} {fields : List (String × α)} (ascending : Ascending fields) :
    (fields.map (·.1)).Nodup :=
  List.pairwise_map.mpr (ascending.imp fun before => String.ne_of_lt before)

/-- A row admits equality when each of its fields does. -/
theorem Row.admitsEquality_iff {data : List DataType} {equatable : List String} :
    (row : Row) → (row.admitsEquality data equatable = true ↔
      ∀ entry ∈ row.toList, entry.2.admitsEquality data equatable = true)
  | .nil => by simp [Row.admitsEquality, Row.toList]
  | .cons label type rest => by
    simp only [Row.admitsEquality, Row.toList, Bool.and_eq_true, List.mem_cons, forall_eq_or_imp,
      Row.admitsEquality_iff rest]

/-! ## Records with a row variable -/

/-- What a row variable stands for does not depend on its name once it stands for something. -/
theorem Ty.withRest_rename (fields : Row) (rest other : String) (replacement : Ty) :
    Ty.withRest fields rest (some replacement) = Ty.withRest fields other (some replacement) := by
  cases replacement <;> rfl

/-- A row that extends a record with a row variable is merged into its fields: the record's
fields stand first, then the row's own, and the rest is the row's. -/
theorem Ty.withRest_withRest (fields more : Row) (rest other : String) :
    (replacement : Option Ty) →
    Ty.withRest fields rest (some (Ty.withRest more other replacement)) =
      Ty.withRest (.ofList (mergeFields fields.toList more.toList)) other replacement
  | none => rfl
  | some (.variable _) => rfl
  | some (.record last) => by
    simp only [Ty.withRest, Row.toList_ofList, mergeFields_assoc]
  | some (.openRecord last _) => by
    simp only [Ty.withRest, Row.toList_ofList, mergeFields_assoc]
  | some .integer | some .float | some .string | some (.arrow ..) | some (.data ..)
  | some (.lazy _) => rfl

/-- The fields of a record extend to every record that a row variable's replacement gives:
each label that the fields have keeps its type. -/
theorem Ty.withRest_extends (fields : Row) (rest : String) (replacement : Option Ty) :
    (∃ more, Ty.withRest fields rest replacement = .record more ∧
      ∀ label type, fieldType fields.toList label = some type →
        fieldType more.toList label = some type) ∨
    (∃ more name, Ty.withRest fields rest replacement = .openRecord more name ∧
      ∀ label type, fieldType fields.toList label = some type →
        fieldType more.toList label = some type) := by
  have merged : ∀ more : Row, ∀ label type, fieldType fields.toList label = some type →
      fieldType (Row.ofList (mergeFields fields.toList more.toList)).toList label = some type := by
    intro more label type found
    have lookup : fieldType (Row.ofList (mergeFields fields.toList more.toList)).toList label =
        assigned (mergeFields fields.toList more.toList) label := by
      rw [Row.toList_ofList]
      rfl
    rw [lookup, assigned_mergeFields]
    have found' : assigned fields.toList label = some type := found
    rw [found']
    rfl
  match replacement with
  | none => exact .inr ⟨fields, rest, rfl, fun _ _ found => found⟩
  | some (.variable name) => exact .inr ⟨fields, name, rfl, fun _ _ found => found⟩
  | some (.record more) => exact .inl ⟨_, rfl, merged more⟩
  | some (.openRecord more name) => exact .inr ⟨_, name, rfl, merged more⟩
  | some .integer | some .float | some .string | some (.arrow ..) | some (.data ..)
  | some (.lazy _) => exact .inl ⟨fields, rfl, fun _ _ found => found⟩

/-- A type variable of a record with a row variable whose replacement is given is one of the
fields', the rest itself when there is no replacement, or one of the replacement's. -/
theorem Ty.freeVariables_withRest {name : String} {fields : Row} {rest : String} :
    {replacement : Option Ty} → name ∈ (Ty.withRest fields rest replacement).freeVariables →
    name ∈ fields.freeVariables ∨ (replacement = none ∧ name = rest) ∨
      ∃ type, replacement = some type ∧ name ∈ type.freeVariables
  | none, member => by
    simp only [Ty.withRest, Ty.freeVariables, List.mem_append, List.mem_singleton] at member
    rcases member with inFields | rfl
    · exact .inl inFields
    · exact .inr (.inl ⟨rfl, rfl⟩)
  | some (.variable other), member => by
    simp only [Ty.withRest, Ty.freeVariables, List.mem_append, List.mem_singleton] at member
    rcases member with inFields | rfl
    · exact .inl inFields
    · exact .inr (.inr ⟨_, rfl, by simp [Ty.freeVariables]⟩)
  | some (.record more), member => by
    simp only [Ty.withRest, Ty.freeVariables] at member
    rcases Row.freeVariables_mergeFields member with inFields | inMore
    · exact .inl inFields
    · exact .inr (.inr ⟨_, rfl, by simpa [Ty.freeVariables] using inMore⟩)
  | some (.openRecord more other), member => by
    simp only [Ty.withRest, Ty.freeVariables, List.mem_append, List.mem_singleton] at member
    rcases member with merged | rfl
    · rcases Row.freeVariables_mergeFields merged with inFields | inMore
      · exact .inl inFields
      · exact .inr (.inr ⟨_, rfl, by simp [Ty.freeVariables, inMore]⟩)
    · exact .inr (.inr ⟨_, rfl, by simp [Ty.freeVariables]⟩)
  | some .integer, member | some .float, member | some .string, member
  | some (.arrow ..), member | some (.data ..), member | some (.lazy _), member => by
    simp only [Ty.withRest, Ty.freeVariables] at member
    exact .inl member

/-- A record with a row variable whose fields have distinct labels and admit equality admits
it once the variable's replacement, or the variable itself when there is none, does. -/
theorem Ty.admitsEquality_withRest {data : List DataType} {equatable : List String}
    {fields : Row} {rest : String} (distinct : (fields.toList.map (·.1)).Nodup)
    (fieldsAdmit : fields.admitsEquality data equatable = true) :
    {replacement : Option Ty} →
    (replacement.getD (.variable rest)).admitsEquality data equatable = true →
    (Ty.withRest fields rest replacement).admitsEquality data equatable = true := by
  have merged : ∀ more : Row, more.admitsEquality data equatable = true →
      (Row.ofList (mergeFields fields.toList more.toList)).admitsEquality data equatable = true ∧
        decide ((Row.ofList (mergeFields fields.toList more.toList)).toList.map (·.1)).Nodup =
          true := by
    intro more moreAdmit
    rw [Row.toList_ofList]
    refine ⟨(Row.admitsEquality_iff _).mpr fun entry member => ?_,
      decide_eq_true (nodup_of_ascending (ascending_canonicalFields _))⟩
    rw [Row.toList_ofList] at member
    rcases mem_mergeFields member with inFields | inMore
    · exact (Row.admitsEquality_iff fields).mp fieldsAdmit entry inFields
    · exact (Row.admitsEquality_iff more).mp moreAdmit entry inMore
  intro replacement admits
  match replacement, admits with
  | none, admits =>
    simp only [Option.getD_none, Ty.admitsEquality] at admits
    simp [Ty.withRest, Ty.admitsEquality, distinct, fieldsAdmit, admits]
  | some (.variable _), admits =>
    simp only [Option.getD_some, Ty.admitsEquality] at admits
    simp [Ty.withRest, Ty.admitsEquality, distinct, fieldsAdmit, admits]
  | some (.record more), admits =>
    simp only [Option.getD_some, Ty.admitsEquality, Bool.and_eq_true] at admits
    obtain ⟨admitted, distinctLabels⟩ := merged more admits.2
    simp only [Ty.withRest, Ty.admitsEquality, Bool.and_eq_true]
    exact ⟨distinctLabels, admitted⟩
  | some (.openRecord more _), admits =>
    simp only [Option.getD_some, Ty.admitsEquality, Bool.and_eq_true] at admits
    obtain ⟨admitted, distinctLabels⟩ := merged more admits.1.2
    simp only [Ty.withRest, Ty.admitsEquality, Bool.and_eq_true]
    exact ⟨⟨distinctLabels, admitted⟩, admits.2⟩
  | some .integer, _ | some .float, _ | some .string, _ | some (.data ..), _ =>
    simp [Ty.withRest, Ty.admitsEquality, distinct, fieldsAdmit]
  | some (.arrow ..), admits | some (.lazy _), admits =>
    simp [Ty.admitsEquality] at admits

end Model.Typed
