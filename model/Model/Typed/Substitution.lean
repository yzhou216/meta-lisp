/-
SPDX-FileCopyrightText: 2026 Yiyu Zhou <yiyu@yiyuzhou.io>

SPDX-License-Identifier: GPL-3.0-or-later
-/

import Model.Typed.Erase
import Model.Typed.Rows
import Model.Typed.Typing

/-!
# Type substitution

Replacing type variables by types in a well-typed term gives a well-typed term: if a term has a
type in a context, then a term that erases to the same untyped term has the substituted type in
the substituted context.  This is what lets a definition of a polymorphic scheme serve at every
instantiation of the scheme, and it is the core of type safety for polymorphic programs.

The substitution may mention type variables that a definition inside the term generalizes, so a
definition's variables are renamed to fresh names on the way, which is why the lemma gives a term
of the same erasure rather than the substituted term itself.  Since a scheme in a substituted
context may have renamed variables, a context is related to its image by what their schemes
give at each instantiation (`ContextImage`), not by syntactic equality.

The lemma needs the data types to be well formed: a constructor's field that mentioned a type
variable other than its type's parameters would keep that variable through instantiation, and
substitution would not commute with it.
-/

namespace Model.Typed

/-! ## Lookup in substitutions -/

theorem assigned_map {β γ : Type} (function : β → γ) (name : String) :
    (pairs : List (String × β)) →
    assigned (pairs.map (Prod.map id function)) name = (assigned pairs name).map function
  | [] => rfl
  | (key, value) :: pairs => by
    rw [List.map_cons, Prod.map, id, assigned_cons, assigned_cons, assigned_map function name pairs]
    split <;> simp

/-- A name a substitution gives a value has an entry with that value. -/
theorem assigned_mem {β : Type} {name : String} {value : β} :
    {pairs : List (String × β)} → assigned pairs name = some value → ∃ key, (key, value) ∈ pairs
  | [], found => by simp [assigned_nil] at found
  | (key, value') :: pairs, found => by
    rw [assigned_cons] at found
    split at found
    · simp only [Option.some.injEq] at found
      subst found
      exact ⟨key, List.mem_cons_self ..⟩
    · obtain ⟨key', member⟩ := assigned_mem found
      exact ⟨key', List.mem_cons_of_mem _ member⟩

theorem assigned_zip_not_mem {β : Type} {name : String} :
    (keys : List String) → (values : List β) → name ∉ keys → assigned (keys.zip values) name = none
  | [], _, _ => by simp [assigned_nil]
  | _ :: _, [], _ => by simp [assigned_nil]
  | key :: keys, value :: values, absent => by
    simp only [List.mem_cons, not_or] at absent
    rw [List.zip_cons_cons, assigned_cons, ite_eq_right_of_eq_false _ _ (eq_false fun same => absent.1 same.symm)]
    exact assigned_zip_not_mem keys values absent.2

theorem assigned_zip_mem {β : Type} {name : String} :
    (keys : List String) → (values : List β) → keys.length = values.length → name ∈ keys →
    ∃ value, assigned (keys.zip values) name = some value
  | [], _, _, member => by simp at member
  | _ :: _, [], lengths, _ => by simp at lengths
  | key :: keys, value :: values, lengths, member => by
    rw [List.zip_cons_cons, assigned_cons]
    by_cases same : key = name
    · exact ⟨value, ite_eq_left_of_eq_true _ _ (eq_true same)⟩
    · rw [ite_eq_right_of_eq_false _ _ (eq_false same)]
      simp only [List.length_cons, Nat.add_right_cancel_iff] at lengths
      exact assigned_zip_mem keys values lengths
        (by simpa [Ne.symm same] using member)

theorem assigned_zip_value_mem {β : Type} {name : String} {value : β} :
    (keys : List String) → (values : List β) → assigned (keys.zip values) name = some value →
    value ∈ values
  | [], _, found => by simp [assigned_nil] at found
  | _ :: _, [], found => by simp [assigned_nil] at found
  | key :: keys, value' :: values, found => by
    rw [List.zip_cons_cons, assigned_cons] at found
    split at found
    · simp only [Option.some.injEq] at found
      subst found
      exact List.mem_cons_self ..
    · exact List.mem_cons_of_mem _ (assigned_zip_value_mem keys values found)

/-- Renaming keys to distinct names and then looking the new name up among values finds what
looking the old key up finds. -/
theorem assigned_zip_rename {β : Type} :
    (keys renamed : List String) → (values : List β) → renamed.Nodup →
    keys.length = renamed.length →
    ∀ name target, assigned (keys.zip renamed) name = some target →
      assigned (renamed.zip values) target = assigned (keys.zip values) name
  | [], _, _, _, _, _, _, found => by simp [assigned_nil] at found
  | _ :: _, [], _, _, lengths, _, _, _ => by simp at lengths
  | _ :: _, _ :: _, [], _, _, _, _, _ => by simp [assigned_nil]
  | key :: keys, new :: renamed, value :: values, distinct, keyLengths, name, target,
      found => by
    simp only [List.length_cons, Nat.add_right_cancel_iff] at keyLengths
    rw [List.nodup_cons] at distinct
    rw [List.zip_cons_cons, assigned_cons] at found
    simp only [List.zip_cons_cons, assigned_cons]
    by_cases same : key = name
    · rw [ite_eq_left_of_eq_true _ _ (eq_true same)] at found
      simp only [Option.some.injEq] at found
      subst found
      simp [same]
    · rw [ite_eq_right_of_eq_false _ _ (eq_false same)] at found
      have member := assigned_zip_value_mem keys renamed found
      have different : new ≠ target := fun equal => distinct.1 (equal ▸ member)
      rw [ite_eq_right_of_eq_false _ _ (eq_false different), ite_eq_right_of_eq_false _ _ (eq_false same)]
      exact assigned_zip_rename keys renamed values distinct.2 keyLengths name target found

/-- What two lists zipped with the same keys give a key are a pair of the two lists zipped. -/
theorem assigned_zip_pair {β γ : Type} {name : String} {first : β} {second : γ} :
    (keys : List String) → (firsts : List β) → (seconds : List γ) →
    assigned (keys.zip firsts) name = some first → assigned (keys.zip seconds) name = some second →
    (first, second) ∈ firsts.zip seconds
  | [], _, _, found, _ => by simp [assigned_nil] at found
  | _ :: _, [], _, found, _ => by simp [assigned_nil] at found
  | _ :: _, _ :: _, [], _, found => by simp [assigned_nil] at found
  | key :: keys, value :: values, other :: others, found, found' => by
    rw [List.zip_cons_cons, assigned_cons] at found found'
    rw [List.zip_cons_cons]
    by_cases same : key = name
    · simp only [same, ↓reduceIte] at found found'
      simp only [Option.some.injEq] at found found'
      subst found
      subst found'
      exact List.mem_cons_self ..
    · simp only [same, ↓reduceIte] at found found'
      exact List.mem_cons_of_mem _ (assigned_zip_pair keys values others found found')

/-! ## Substitution on types -/

mutual
  theorem Ty.substitute_nil : (type : Ty) → type.substitute [] = type
    | .integer => rfl
    | .float => rfl
    | .string => rfl
    | .variable _ => rfl
    | .arrow parameter result => by
      simp only [Ty.substitute, Ty.substitute_nil parameter, Ty.substitute_nil result]
    | .data _ arguments => by simp only [Ty.substitute, Types.substitute_nil arguments]
    | .record fields => by simp only [Ty.substitute, Row.substitute_nil fields]
    | .openRecord fields rest => by
      simp only [Ty.substitute, Row.substitute_nil fields, assigned_nil]
      rfl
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

theorem Ty.substitute_variable (substitution : List (String × Ty)) (name : String) :
    (Ty.variable name).substitute substitution =
      (assigned substitution name).getD (.variable name) := by
  simp only [Ty.substitute]

theorem Row.toList_substitute (substitution : List (String × Ty)) :
    (row : Row) →
    (row.substitute substitution).toList = row.toList.map (Prod.map id (Ty.substitute substitution))
  | .nil => rfl
  | .cons label type rest => by
    simp only [Row.substitute, Row.toList, List.map_cons, Prod.map, id,
      Row.toList_substitute substitution rest]

theorem Row.ofList_substitute (substitution : List (String × Ty)) :
    (fields : List (String × Ty)) →
    (Row.ofList fields).substitute substitution =
      Row.ofList (fields.map (Prod.map id (Ty.substitute substitution)))
  | [] => rfl
  | (label, type) :: rest => by
    simp only [Row.ofList, Row.substitute, List.map_cons, Prod.map, id,
      Row.ofList_substitute substitution rest]

/-- Substituting in a record with a row variable whose replacement is given substitutes in the
fields and in the replacement, and replaces the rest as the substitution says when there is no
replacement. -/
theorem Ty.withRest_substitute (substitution : List (String × Ty)) (fields : Row) (rest : String) :
    (replacement : Option Ty) →
    (Ty.withRest fields rest replacement).substitute substitution =
      Ty.withRest (fields.substitute substitution) rest
        ((replacement.map (Ty.substitute substitution)).or (assigned substitution rest))
  | none => rfl
  | some (.variable name) => by
    show Ty.withRest (fields.substitute substitution) name (assigned substitution name) =
      Ty.withRest (fields.substitute substitution) rest
        (some ((assigned substitution name).getD (.variable name)))
    cases assigned substitution name with
    | none => rfl
    | some replacement => exact (Ty.withRest_rename _ _ _ _).symm
  | some (.record more) => by
    show Ty.record ((Row.ofList (mergeFields fields.toList more.toList)).substitute substitution) =
      .record (.ofList (mergeFields (fields.substitute substitution).toList
        (more.substitute substitution).toList))
    rw [Row.ofList_substitute, Row.toList_substitute, Row.toList_substitute, mergeFields_map]
  | some (.openRecord more name) => by
    show Ty.withRest ((Row.ofList (mergeFields fields.toList more.toList)).substitute substitution)
        name (assigned substitution name) =
      Ty.withRest (fields.substitute substitution) rest
        (some (Ty.withRest (more.substitute substitution) name (assigned substitution name)))
    rw [Ty.withRest_withRest, Row.ofList_substitute, Row.toList_substitute, Row.toList_substitute,
      mergeFields_map]
  | some .integer | some .float | some .string | some (.arrow ..) | some (.data ..)
  | some (.lazy _) => rfl

mutual
  /-- Substituting twice is substituting once, by the first substitution with the second
  applied to its types, then the second. -/
  theorem Ty.substitute_substitute (first second : List (String × Ty)) :
      (type : Ty) → (type.substitute first).substitute second =
        type.substitute (first.map (Prod.map id (Ty.substitute second)) ++ second)
    | .integer => rfl
    | .float => rfl
    | .string => rfl
    | .variable name => by
      rw [Ty.substitute_variable, Ty.substitute_variable, assigned_append, assigned_map]
      cases assigned first name with
      | none => simp [Ty.substitute_variable]
      | some replacement => rfl
    | .arrow parameter result => by
      simp only [Ty.substitute, Ty.substitute_substitute first second parameter,
        Ty.substitute_substitute first second result]
    | .data _ arguments => by
      simp only [Ty.substitute, Types.substitute_substitute first second arguments]
    | .record fields => by
      simp only [Ty.substitute, Row.substitute_substitute first second fields]
    | .openRecord fields rest => by
      simp only [Ty.substitute]
      rw [Ty.withRest_substitute, Row.substitute_substitute first second fields, assigned_append,
        assigned_map]
    | .lazy inner => by simp only [Ty.substitute, Ty.substitute_substitute first second inner]

  theorem Types.substitute_substitute (first second : List (String × Ty)) :
      (types : Types) → (types.substitute first).substitute second =
        types.substitute (first.map (Prod.map id (Ty.substitute second)) ++ second)
    | .nil => rfl
    | .cons head tail => by
      simp only [Types.substitute, Ty.substitute_substitute first second head,
        Types.substitute_substitute first second tail]

  theorem Row.substitute_substitute (first second : List (String × Ty)) :
      (row : Row) → (row.substitute first).substitute second =
        row.substitute (first.map (Prod.map id (Ty.substitute second)) ++ second)
    | .nil => rfl
    | .cons _ type rest => by
      simp only [Row.substitute, Ty.substitute_substitute first second type,
        Row.substitute_substitute first second rest]
end

mutual
  /-- Substitutions that agree on a type's variables give it the same image. -/
  theorem Ty.substitute_congr {first second : List (String × Ty)} :
      (type : Ty) → (∀ name ∈ type.freeVariables, assigned first name = assigned second name) →
      type.substitute first = type.substitute second
    | .integer, _ => rfl
    | .float, _ => rfl
    | .string, _ => rfl
    | .variable name, agree => by
      rw [Ty.substitute_variable, Ty.substitute_variable,
        agree name (by simp [Ty.freeVariables])]
    | .arrow parameter result, agree => by
      simp only [Ty.freeVariables, List.mem_append] at agree
      simp only [Ty.substitute,
        Ty.substitute_congr parameter fun name member => agree name (.inl member),
        Ty.substitute_congr result fun name member => agree name (.inr member)]
    | .data _ arguments, agree => by
      simp only [Ty.freeVariables] at agree
      simp only [Ty.substitute, Types.substitute_congr arguments agree]
    | .record fields, agree => by
      simp only [Ty.freeVariables] at agree
      simp only [Ty.substitute, Row.substitute_congr fields agree]
    | .openRecord fields rest, agree => by
      simp only [Ty.freeVariables, List.mem_append, List.mem_singleton] at agree
      simp only [Ty.substitute,
        Row.substitute_congr fields fun name member => agree name (.inl member),
        agree rest (.inr rfl)]
    | .lazy inner, agree => by
      simp only [Ty.freeVariables] at agree
      simp only [Ty.substitute, Ty.substitute_congr inner agree]

  theorem Types.substitute_congr {first second : List (String × Ty)} :
      (types : Types) → (∀ name ∈ types.freeVariables, assigned first name = assigned second name) →
      types.substitute first = types.substitute second
    | .nil, _ => rfl
    | .cons head tail, agree => by
      simp only [Types.freeVariables, List.mem_append] at agree
      simp only [Types.substitute,
        Ty.substitute_congr head fun name member => agree name (.inl member),
        Types.substitute_congr tail fun name member => agree name (.inr member)]

  theorem Row.substitute_congr {first second : List (String × Ty)} :
      (row : Row) → (∀ name ∈ row.freeVariables, assigned first name = assigned second name) →
      row.substitute first = row.substitute second
    | .nil, _ => rfl
    | .cons _ type rest, agree => by
      simp only [Row.freeVariables, List.mem_append] at agree
      simp only [Row.substitute,
        Ty.substitute_congr type fun name member => agree name (.inl member),
        Row.substitute_congr rest fun name member => agree name (.inr member)]
end

/-- Where a variable of a substituted type comes from: a variable of the type that the
substitution replaces by a type mentioning it, or that the substitution leaves alone. -/
def Origin (substitution : List (String × Ty)) (name source : String) : Prop :=
  (∃ replacement, assigned substitution source = some replacement ∧
    name ∈ replacement.freeVariables) ∨
  (assigned substitution source = none ∧ name = source)

mutual
  theorem Ty.freeVariables_substitute (substitution : List (String × Ty)) (name : String) :
      (type : Ty) → name ∈ (type.substitute substitution).freeVariables →
      ∃ source ∈ type.freeVariables, Origin substitution name source
    | .integer, member => by simp [Ty.substitute, Ty.freeVariables] at member
    | .float, member => by simp [Ty.substitute, Ty.freeVariables] at member
    | .string, member => by simp [Ty.substitute, Ty.freeVariables] at member
    | .variable source, member => by
      refine ⟨source, by simp [Ty.freeVariables], ?_⟩
      rw [Ty.substitute_variable] at member
      cases found : assigned substitution source with
      | none =>
        rw [found] at member
        simp only [Option.getD_none, Ty.freeVariables, List.mem_singleton] at member
        exact .inr ⟨found, member⟩
      | some replacement =>
        rw [found] at member
        exact .inl ⟨replacement, found, member⟩
    | .arrow parameter result, member => by
      simp only [Ty.substitute, Ty.freeVariables, List.mem_append] at member
      rcases member with member | member
      · obtain ⟨source, inside, origin⟩ :=
          Ty.freeVariables_substitute substitution name parameter member
        exact ⟨source, by simp [Ty.freeVariables, inside], origin⟩
      · obtain ⟨source, inside, origin⟩ :=
          Ty.freeVariables_substitute substitution name result member
        exact ⟨source, by simp [Ty.freeVariables, inside], origin⟩
    | .data _ arguments, member => by
      simp only [Ty.substitute, Ty.freeVariables] at member ⊢
      exact Types.freeVariables_substitute substitution name arguments member
    | .record fields, member => by
      simp only [Ty.substitute, Ty.freeVariables] at member ⊢
      exact Row.freeVariables_substitute substitution name fields member
    | .openRecord fields rest, member => by
      simp only [Ty.substitute] at member
      rcases Ty.freeVariables_withRest member with inFields | ⟨absent, same⟩ |
          ⟨replacement, found, inside⟩
      · obtain ⟨source, sourceInside, origin⟩ :=
          Row.freeVariables_substitute substitution name fields inFields
        exact ⟨source, by simp [Ty.freeVariables, sourceInside], origin⟩
      · exact ⟨rest, by simp [Ty.freeVariables], .inr ⟨absent, same⟩⟩
      · exact ⟨rest, by simp [Ty.freeVariables], .inl ⟨replacement, found, inside⟩⟩
    | .lazy inner, member => by
      simp only [Ty.substitute, Ty.freeVariables] at member ⊢
      exact Ty.freeVariables_substitute substitution name inner member

  theorem Types.freeVariables_substitute (substitution : List (String × Ty)) (name : String) :
      (types : Types) → name ∈ (types.substitute substitution).freeVariables →
      ∃ source ∈ types.freeVariables, Origin substitution name source
    | .nil, member => by simp [Types.substitute, Types.freeVariables] at member
    | .cons head tail, member => by
      simp only [Types.substitute, Types.freeVariables, List.mem_append] at member
      rcases member with member | member
      · obtain ⟨source, inside, origin⟩ :=
          Ty.freeVariables_substitute substitution name head member
        exact ⟨source, by simp [Types.freeVariables, inside], origin⟩
      · obtain ⟨source, inside, origin⟩ :=
          Types.freeVariables_substitute substitution name tail member
        exact ⟨source, by simp [Types.freeVariables, inside], origin⟩

  theorem Row.freeVariables_substitute (substitution : List (String × Ty)) (name : String) :
      (row : Row) → name ∈ (row.substitute substitution).freeVariables →
      ∃ source ∈ row.freeVariables, Origin substitution name source
    | .nil, member => by simp [Row.substitute, Row.freeVariables] at member
    | .cons _ type rest, member => by
      simp only [Row.substitute, Row.freeVariables, List.mem_append] at member
      rcases member with member | member
      · obtain ⟨source, inside, origin⟩ :=
          Ty.freeVariables_substitute substitution name type member
        exact ⟨source, by simp [Row.freeVariables, inside], origin⟩
      · obtain ⟨source, inside, origin⟩ :=
          Row.freeVariables_substitute substitution name rest member
        exact ⟨source, by simp [Row.freeVariables, inside], origin⟩
end

/-- A type that mentions no variable of a substitution is its own image. -/
theorem Ty.substitute_unmentioned {substitution : List (String × Ty)} {type : Ty}
    (unmentioned : ∀ name ∈ type.freeVariables, assigned substitution name = none) :
    type.substitute substitution = type := by
  rw [Ty.substitute_congr (second := []) type (fun name member => by
    rw [unmentioned name member, assigned_nil])]
  exact Ty.substitute_nil type

theorem arrows_cons (parameter : Ty) (parameters : List Ty) (result : Ty) :
    arrows (parameter :: parameters) result = .arrow parameter (arrows parameters result) := rfl

theorem arrows_substitute (substitution : List (String × Ty)) (result : Ty) :
    (parameters : List Ty) →
    (arrows parameters result).substitute substitution =
      arrows (parameters.map (Ty.substitute substitution)) (result.substitute substitution)
  | [] => rfl
  | parameter :: parameters => by
    simp only [arrows_cons, List.map_cons, Ty.substitute, arrows_substitute substitution result]

theorem Types.toList_substitute (substitution : List (String × Ty)) :
    (types : Types) →
    (types.substitute substitution).toList = types.toList.map (Ty.substitute substitution)
  | .nil => rfl
  | .cons head tail => by
    simp only [Types.substitute, Types.toList, List.map_cons,
      Types.toList_substitute substitution tail]

theorem Types.ofList_substitute (substitution : List (String × Ty)) :
    (types : List Ty) →
    (Types.ofList types).substitute substitution =
      Types.ofList (types.map (Ty.substitute substitution))
  | [] => rfl
  | head :: tail => by
    simp only [Types.ofList, Types.substitute, List.map_cons,
      Types.ofList_substitute substitution tail]

/-- Substituting the variables of a type that mentions only them, and then substituting again,
substitutes the variables by the substituted types. -/
theorem Ty.substitute_zip_closed {substitution : List (String × Ty)} {variables : List String}
    {types : List Ty} {type : Ty} (lengths : variables.length = types.length)
    (closed : ∀ name ∈ type.freeVariables, name ∈ variables) :
    (type.substitute (variables.zip types)).substitute substitution =
      type.substitute (variables.zip (types.map (Ty.substitute substitution))) := by
  rw [Ty.substitute_substitute]
  refine Ty.substitute_congr type fun name member => ?_
  obtain ⟨value, found⟩ := assigned_zip_mem variables types lengths (closed name member)
  rw [assigned_append, assigned_map, found, List.zip_map_right, assigned_map, found]
  rfl


/-! ## Fresh names -/

theorem le_maximum {α : Type} (measure : α → Nat) (elements : List α) :
    ∀ element ∈ elements, measure element ≤ (elements.map measure).foldr max 0 := by
  induction elements with
  | nil => simp
  | cons first rest previous =>
    intro element member
    simp only [List.map_cons, List.foldr_cons]
    rcases List.mem_cons.mp member with same | later
    · subst same
      exact Nat.le_max_left _ _
    · exact Nat.le_trans (previous element later) (Nat.le_max_right _ _)

/-- Distinct names, as many as `count`, none of which is in `avoid`: each is longer than every
name to avoid. -/
def freshNames (avoid : List String) (count : Nat) : List String :=
  (List.range count).map fun index =>
    String.ofList (List.replicate ((avoid.map String.length).foldr max 0 + index + 1) 'v')

theorem freshNames_length (avoid : List String) (count : Nat) :
    (freshNames avoid count).length = count := by
  simp [freshNames]

theorem freshNames_fresh {avoid : List String} {count : Nat} {name : String}
    (member : name ∈ freshNames avoid count) : name ∉ avoid := by
  simp only [freshNames, List.mem_map, List.mem_range] at member
  obtain ⟨index, _, rfl⟩ := member
  intro inside
  have bound := le_maximum String.length avoid _ inside
  simp only [String.length_ofList, List.length_replicate] at bound
  omega

theorem freshNames_nodup (avoid : List String) (count : Nat) : (freshNames avoid count).Nodup := by
  unfold freshNames
  refine List.Pairwise.map _ ?_ List.nodup_range
  intro first second different same
  have lengths := congrArg String.length same
  simp only [String.length_ofList, List.length_replicate] at lengths
  omega

/-! ## Schemes and contexts under substitution -/

/-- The type a scheme gives at `types` when `substitution` also replaces its free variables. -/
def Scheme.instantiateUnder (substitution : List (String × Ty)) (scheme : Scheme)
    (types : List Ty) : Option Ty :=
  if scheme.variables.length = types.length then
    some (scheme.body.substitute (scheme.variables.zip types ++ substitution))
  else
    none

/-- `image` is `scheme` with its free variables replaced as `substitution` says: it gives at each
instantiation what `scheme` gives there under the substitution, and it has the same equality
flags. -/
structure SchemeImage (substitution : List (String × Ty)) (scheme image : Scheme) : Prop where
  instantiate : ∀ types, image.instantiate types = scheme.instantiateUnder substitution types
  equatable : image.equatable = scheme.equatable

/-- Bindings in order, each the image of the other's under a substitution. -/
inductive BindingsImage (substitution : List (String × Ty)) :
    List (String × Scheme) → List (String × Scheme) → Prop
  | nil : BindingsImage substitution [] []
  | cons {name scheme image bindings images} :
      SchemeImage substitution scheme image → BindingsImage substitution bindings images →
      BindingsImage substitution ((name, scheme) :: bindings) ((name, image) :: images)

/-- A context's image under a substitution: the same data types, the image of each binding,
and type variables admitting equality whose images admit it. -/
structure ContextImage (substitution : List (String × Ty)) (context image : Context) : Prop where
  data : image.data = context.data
  values : BindingsImage substitution context.values image.values
  equatable : ∀ name ∈ context.equatable,
    ((Ty.variable name).substitute substitution).admitsEquality image.data image.equatable = true

theorem BindingsImage.append {substitution : List (String × Ty)}
    {later laterImages : List (String × Scheme)}
    (laterImage : BindingsImage substitution later laterImages) :
    {earlier earlierImages : List (String × Scheme)} →
    BindingsImage substitution earlier earlierImages →
    BindingsImage substitution (earlier ++ later) (earlierImages ++ laterImages)
  | _, _, .nil => laterImage
  | _, _, .cons image rest => .cons image (BindingsImage.append laterImage rest)

theorem ContextImage.extend {substitution : List (String × Ty)} {context image : Context}
    {bindings images : List (String × Scheme)} (related : ContextImage substitution context image)
    (bindingsImage : BindingsImage substitution bindings images) :
    ContextImage substitution (context.extend bindings) (image.extend images) :=
  ⟨related.data, BindingsImage.append related.values bindingsImage, related.equatable⟩

theorem BindingsImage.lookup {substitution : List (String × Ty)} {name : String} :
    {bindings images : List (String × Scheme)} → BindingsImage substitution bindings images →
    {scheme : Scheme} → (bindings.find? (·.1 == name)).map (·.2) = some scheme →
    ∃ image, (images.find? (·.1 == name)).map (·.2) = some image ∧
      SchemeImage substitution scheme image
  | _, _, .nil, _, found => by simp at found
  | _, _, .cons (name := bound) (image := image) schemeImage rest, scheme, found => by
    by_cases same : bound = name
    · subst same
      simp only [List.find?_cons, beq_self_eq_true, Option.map_some, Option.some.injEq] at found ⊢
      subst found
      exact ⟨image, rfl, schemeImage⟩
    · have different : (bound == name) = false := by simpa using same
      simp only [List.find?_cons, different] at found ⊢
      exact BindingsImage.lookup rest found

/-- A scheme's image depends only on what the substitution gives the scheme's free variables. -/
theorem SchemeImage.congr {first second : List (String × Ty)} {scheme image : Scheme}
    (schemeImage : SchemeImage first scheme image)
    (agree : ∀ name ∈ scheme.freeVariables, assigned first name = assigned second name) :
    SchemeImage second scheme image := by
  refine ⟨fun types => ?_, schemeImage.equatable⟩
  rw [schemeImage.instantiate types]
  unfold Scheme.instantiateUnder
  split
  · rename_i lengths
    refine congrArg some (Ty.substitute_congr _ fun name member => ?_)
    rw [assigned_append, assigned_append]
    by_cases generalized : name ∈ scheme.variables
    · obtain ⟨value, found⟩ := assigned_zip_mem _ types lengths generalized
      rw [found]
      rfl
    · rw [assigned_zip_not_mem _ types generalized]
      exact agree name (by simp [Scheme.freeVariables, member, generalized])
  · rfl

theorem BindingsImage.congr {first second : List (String × Ty)} :
    {bindings images : List (String × Scheme)} → BindingsImage first bindings images →
    (∀ binding ∈ bindings, ∀ name ∈ binding.2.freeVariables,
      assigned first name = assigned second name) →
    BindingsImage second bindings images
  | _, _, .nil, _ => .nil
  | _, _, .cons schemeImage rest, agree =>
    .cons (schemeImage.congr (agree _ (List.mem_cons_self ..)))
      (BindingsImage.congr rest fun binding member => agree binding (List.mem_cons_of_mem _ member))

theorem Context.mem_freeVariables {context : Context} {name : String} {binding : String × Scheme}
    (member : binding ∈ context.values) (free : name ∈ binding.2.freeVariables) :
    name ∈ context.freeVariables :=
  List.mem_append_right _ (List.mem_flatMap.mpr ⟨binding, member, free⟩)

theorem Context.generalizes_not_mem {context : Context} {scheme : Scheme}
    (generalizes : context.generalizes scheme = true) {name : String}
    (generalized : name ∈ scheme.variables) : name ∉ context.freeVariables := by
  simp only [Context.generalizes, List.all_eq_true, decide_eq_true_eq] at generalizes
  exact generalizes name generalized

/-- A context is its own image under a substitution of variables that are not free in it. -/
theorem ContextImage.self {substitution : List (String × Ty)} {context : Context}
    (unmentioned : ∀ name ∈ context.freeVariables, assigned substitution name = none) :
    ContextImage substitution context context := by
  refine ⟨rfl, ?_, ?_⟩
  · have identity : ∀ {bindings : List (String × Scheme)}, BindingsImage [] bindings bindings := by
      intro bindings
      induction bindings with
      | nil => exact .nil
      | cons binding rest previous =>
        refine .cons ⟨fun types => ?_, rfl⟩ previous
        simp [Scheme.instantiate, Scheme.instantiateUnder]
    exact BindingsImage.congr identity fun binding member name free => by
      rw [assigned_nil, unmentioned name (Context.mem_freeVariables member free)]
  · intro name member
    rw [Ty.substitute_variable, unmentioned name (List.mem_append_left _ member)]
    simp [Ty.admitsEquality, member]

theorem SchemeImage.mono (substitution : List (String × Ty)) (type : Ty) :
    SchemeImage substitution (.mono type) (.mono (type.substitute substitution)) := by
  refine ⟨fun types => ?_, rfl⟩
  by_cases empty : 0 = types.length <;>
    simp [Scheme.instantiate, Scheme.instantiateUnder, Scheme.mono, Ty.substitute_nil, empty]

/-- A scheme gives, under a substitution, the image of what it gives at an instantiation, at
the image of the instantiation. -/
theorem Scheme.instantiateUnder_substitute {substitution : List (String × Ty)} {scheme : Scheme}
    {types : List Ty} {type : Ty} (found : scheme.instantiate types = some type) :
    scheme.instantiateUnder substitution (types.map (Ty.substitute substitution)) =
      some (type.substitute substitution) := by
  unfold Scheme.instantiate at found
  split at found
  · rename_i lengths
    simp only [Option.some.injEq] at found
    subst found
    unfold Scheme.instantiateUnder
    rw [List.length_map, ite_eq_left_of_eq_true _ _ (eq_true lengths), Ty.substitute_substitute,
      List.zip_map_right]
  · contradiction

/-- A scheme whose body mentions only its variables commutes with substitution. -/
theorem Scheme.instantiate_substitute {substitution : List (String × Ty)} {scheme : Scheme}
    {types : List Ty} {type : Ty}
    (closed : ∀ name ∈ scheme.body.freeVariables, name ∈ scheme.variables)
    (found : scheme.instantiate types = some type) :
    scheme.instantiate (types.map (Ty.substitute substitution)) =
      some (type.substitute substitution) := by
  unfold Scheme.instantiate at found ⊢
  split at found
  · rename_i lengths
    simp only [Option.some.injEq] at found
    subst found
    rw [List.length_map, ite_eq_left_of_eq_true _ _ (eq_true lengths),
      Ty.substitute_zip_closed lengths closed]
  · contradiction

/-! ## Renaming the variables of a scheme -/

/-- The substitution that renames a scheme's variables to the first of `names` and replaces its
free variables as `substitution` says. -/
def Scheme.renaming (substitution : List (String × Ty)) (names : List String) (scheme : Scheme) :
    List (String × Ty) :=
  scheme.variables.zip ((names.take scheme.variables.length).map Ty.variable) ++ substitution

/-- A scheme with its variables renamed to the first of `names` and its free variables replaced
as `substitution` says. -/
def Scheme.rename (substitution : List (String × Ty)) (names : List String) (scheme : Scheme) :
    Scheme :=
  { variables := names.take scheme.variables.length
    body := scheme.body.substitute (scheme.renaming substitution names)
    equatable := scheme.equatable }

/-- Renaming a scheme's variables to fresh names gives its image. -/
theorem Scheme.rename_image {substitution : List (String × Ty)} {names : List String}
    {scheme : Scheme} (distinct : names.Nodup) (enough : scheme.variables.length ≤ names.length)
    (freshInBody : ∀ name ∈ names, name ∉ scheme.body.freeVariables)
    (freshInSubstitution : ∀ name ∈ names, ∀ entry ∈ substitution,
      name ∉ entry.2.freeVariables) :
    SchemeImage substitution scheme (scheme.rename substitution names) := by
  refine ⟨fun types => ?_, rfl⟩
  have renamedLength : (names.take scheme.variables.length).length = scheme.variables.length := by
    simp [List.length_take, Nat.min_eq_left enough]
  have renamedDistinct : (names.take scheme.variables.length).Nodup :=
    List.Nodup.sublist (List.take_sublist _ _) distinct
  unfold Scheme.instantiate Scheme.instantiateUnder Scheme.rename
  simp only [renamedLength]
  split
  · rename_i lengths
    refine congrArg some ?_
    rw [Scheme.renaming, Ty.substitute_substitute]
    refine Ty.substitute_congr _ fun name member => ?_
    simp only [List.map_append, assigned_append, assigned_map]
    rw [List.zip_map_right, assigned_map]
    by_cases generalized : name ∈ scheme.variables
    · obtain ⟨target, found⟩ :=
        assigned_zip_mem scheme.variables (names.take scheme.variables.length)
          renamedLength.symm generalized
      have same := assigned_zip_rename scheme.variables (names.take scheme.variables.length) types
        renamedDistinct renamedLength.symm name target found
      obtain ⟨value, valueFound⟩ := assigned_zip_mem scheme.variables types lengths generalized
      rw [found, valueFound]
      rw [valueFound] at same
      simp only [Option.map_some, Option.some_or, Ty.substitute_variable, same, Option.getD_some]
    · rw [assigned_zip_not_mem _ _ generalized, assigned_zip_not_mem _ _ generalized]
      simp only [Option.map_none, Option.none_or]
      cases found : assigned substitution name with
      | some replacement =>
        obtain ⟨key, entry⟩ := assigned_mem found
        simp only [Option.map_some, Option.some_or]
        refine congrArg some (Ty.substitute_unmentioned fun inner inside => ?_)
        exact assigned_zip_not_mem _ _ fun renamed => freshInSubstitution inner
          (List.mem_of_mem_take renamed) _ entry inside
      | none =>
        simp only [Option.map_none, Option.none_or]
        exact assigned_zip_not_mem _ _ fun renamed => freshInBody name
          (List.mem_of_mem_take renamed) member
  · rfl

/-- A free variable of a renamed scheme comes from its body or from the substitution. -/
theorem Scheme.rename_freeVariables {substitution : List (String × Ty)} {names : List String}
    {scheme : Scheme} {name : String}
    (member : name ∈ (scheme.rename substitution names).freeVariables) :
    name ∈ scheme.body.freeVariables ∨ ∃ entry ∈ substitution, name ∈ entry.2.freeVariables := by
  simp only [Scheme.freeVariables, Scheme.rename, List.mem_filter] at member
  obtain ⟨inside, notRenamed⟩ := member
  obtain ⟨source, sourceInside, origin⟩ := Ty.freeVariables_substitute _ name _ inside
  rcases origin with ⟨replacement, found, replacementInside⟩ | ⟨_, rfl⟩
  · rw [Scheme.renaming, assigned_append] at found
    cases renamed : assigned (scheme.variables.zip
        ((names.take scheme.variables.length).map Ty.variable)) source with
    | some target =>
      rw [renamed] at found
      simp only [Option.some_or, Option.some.injEq] at found
      subst found
      have targetMember := assigned_zip_value_mem _ _ renamed
      simp only [List.mem_map] at targetMember
      obtain ⟨renamedName, renamedMember, rfl⟩ := targetMember
      simp only [Ty.freeVariables, List.mem_singleton] at replacementInside
      subst replacementInside
      exact absurd renamedMember (of_decide_eq_true notRenamed)
    | none =>
      rw [renamed, Option.none_or] at found
      obtain ⟨key, entry⟩ := assigned_mem found
      exact .inr ⟨_, entry, replacementInside⟩
  · exact .inl sourceInside


/-! ## Equality admission under substitution -/

mutual
  /-- A type that admits equality has an image that admits it, when the image of each of its
  variables that admit equality does. -/
  theorem Ty.admitsEquality_substitute {data : List DataType} {first second : List String}
      (substitution : List (String × Ty))
      (variables : ∀ name ∈ first,
        ((Ty.variable name).substitute substitution).admitsEquality data second = true) :
      (type : Ty) → type.admitsEquality data first = true →
      (type.substitute substitution).admitsEquality data second = true
    | .integer, _ => by simp [Ty.substitute, Ty.admitsEquality]
    | .float, _ => by simp [Ty.substitute, Ty.admitsEquality]
    | .string, _ => by simp [Ty.substitute, Ty.admitsEquality]
    | .variable name, admits => variables name (by simpa [Ty.admitsEquality] using admits)
    | .arrow .., admits => by simp [Ty.admitsEquality] at admits
    | .lazy _, admits => by simp [Ty.admitsEquality] at admits
    | .openRecord fields rest, admits => by
      simp only [Ty.admitsEquality, Bool.and_eq_true, decide_eq_true_eq] at admits
      obtain ⟨⟨distinct, fieldsAdmit⟩, restAdmits⟩ := admits
      have restImage := variables rest restAdmits
      rw [Ty.substitute_variable] at restImage
      simp only [Ty.substitute]
      refine Ty.admitsEquality_withRest ?_
        (Row.admitsEquality_substitute substitution variables fields fieldsAdmit) restImage
      rw [Row.toList_substitute, List.map_map]
      exact distinct
    | .data name arguments, admits => by
      simp only [Ty.admitsEquality, Bool.and_eq_true] at admits
      simp only [Ty.substitute, Ty.admitsEquality, Bool.and_eq_true]
      exact ⟨admits.1, Types.admitsEquality_substitute substitution variables arguments admits.2⟩
    | .record fields, admits => by
      simp only [Ty.admitsEquality, Bool.and_eq_true] at admits
      simp only [Ty.substitute, Ty.admitsEquality, Bool.and_eq_true]
      refine ⟨?_, Row.admitsEquality_substitute substitution variables fields admits.2⟩
      rw [Row.toList_substitute, List.map_map]
      exact admits.1

  theorem Types.admitsEquality_substitute {data : List DataType} {first second : List String}
      (substitution : List (String × Ty))
      (variables : ∀ name ∈ first,
        ((Ty.variable name).substitute substitution).admitsEquality data second = true) :
      (types : Types) → types.admitsEquality data first = true →
      (types.substitute substitution).admitsEquality data second = true
    | .nil, _ => by simp [Types.substitute, Types.admitsEquality]
    | .cons head tail, admits => by
      simp only [Types.admitsEquality, Bool.and_eq_true] at admits
      simp only [Types.substitute, Types.admitsEquality, Bool.and_eq_true]
      exact ⟨Ty.admitsEquality_substitute substitution variables head admits.1,
        Types.admitsEquality_substitute substitution variables tail admits.2⟩

  theorem Row.admitsEquality_substitute {data : List DataType} {first second : List String}
      (substitution : List (String × Ty))
      (variables : ∀ name ∈ first,
        ((Ty.variable name).substitute substitution).admitsEquality data second = true) :
      (row : Row) → row.admitsEquality data first = true →
      (row.substitute substitution).admitsEquality data second = true
    | .nil, _ => by simp [Row.substitute, Row.admitsEquality]
    | .cons _ type rest, admits => by
      simp only [Row.admitsEquality, Bool.and_eq_true] at admits
      simp only [Row.substitute, Row.admitsEquality, Bool.and_eq_true]
      exact ⟨Ty.admitsEquality_substitute substitution variables type admits.1,
        Row.admitsEquality_substitute substitution variables rest admits.2⟩
end

/-- A type that admits equality admits it when more variables do. -/
theorem Ty.admitsEquality_mono {data : List DataType} {first second : List String}
    (more : ∀ name ∈ first, name ∈ second) {type : Ty}
    (admits : type.admitsEquality data first = true) : type.admitsEquality data second = true := by
  have image := Ty.admitsEquality_substitute (data := data) (second := second) []
    (fun name member => by simp [Ty.substitute_variable, assigned_nil, Ty.admitsEquality, more name member])
    type admits
  rwa [Ty.substitute_nil] at image

/-- A type that admits equality in a context has an image that admits it in the context's
image. -/
theorem ContextImage.admitsEquality {substitution : List (String × Ty)} {context image : Context}
    (related : ContextImage substitution context image) {type : Ty}
    (admits : context.admitsEquality type = true) :
    image.admitsEquality (type.substitute substitution) = true := by
  unfold Context.admitsEquality at admits ⊢
  rw [related.data]
  exact Ty.admitsEquality_substitute substitution
    (fun name member => related.data ▸ related.equatable name member) type admits

/-- Types that respect a scheme's equality flags have images that respect the flags of a scheme
with the same flags. -/
theorem Scheme.admits_map {scheme image : Scheme} {first second : Ty → Bool} {function : Ty → Ty}
    (same : image.equatable = scheme.equatable)
    (preserves : ∀ type, first type = true → second (function type) = true)
    {types : List Ty} (admits : scheme.admits first types = true) :
    image.admits second (types.map function) = true := by
  unfold Scheme.admits at admits ⊢
  rw [same]
  generalize scheme.equatable = flags at admits ⊢
  induction types generalizing flags with
  | nil => simp
  | cons type types previous =>
    cases flags with
    | nil => simp
    | cons flag flags =>
      simp only [List.map_cons, List.zip_cons_cons, List.all_cons, Bool.and_eq_true,
        Bool.or_eq_true, Bool.not_eq_true'] at admits ⊢
      refine ⟨?_, previous flags admits.2⟩
      rcases admits.1 with unflagged | admitted
      · exact .inl unflagged
      · exact .inr (preserves type admitted)

/-- A primitive admitted at an instantiation is admitted at its image. -/
theorem ContextImage.primitiveAdmitted {substitution : List (String × Ty)} {context image : Context}
    (related : ContextImage substitution context image) {name : String}
    {instantiation : List Ty} (allowed : admitted context.data context.equatable name instantiation = true) :
    admitted image.data image.equatable name (instantiation.map (Ty.substitute substitution)) = true := by
  unfold admitted at allowed ⊢
  split
  · rename_i comparison
    simp only [comparison, ite_true, List.all_map, List.all_eq_true, Function.comp_apply]
      at allowed ⊢
    intro type member
    exact related.admitsEquality (allowed type member)
  · rfl

/-- Renaming the variables of a scheme that a context may generalize to distinct names relates
the context the scheme's definition is checked in to the image's. -/
theorem ContextImage.admitting {substitution : List (String × Ty)} {context image : Context}
    {scheme : Scheme} {names : List String} (related : ContextImage substitution context image)
    (generalizes : context.generalizes scheme = true) (distinct : names.Nodup)
    (enough : scheme.variables.length ≤ names.length) :
    ContextImage (scheme.renaming substitution names) (context.admitting scheme)
      (image.admitting (scheme.rename substitution names)) := by
  refine ⟨related.data, related.values.congr fun _ member name free => ?_, ?_⟩
  · rw [Scheme.renaming, assigned_append,
      assigned_zip_not_mem _ _ fun generalized => Context.generalizes_not_mem generalizes
        generalized (Context.mem_freeVariables member free),
      Option.none_or]
  · intro name member
    simp only [Context.admitting, List.mem_append] at member
    rcases member with marked | inContext
    · have renamedLength :
          (names.take scheme.variables.length).length = scheme.variables.length := by
        simp [List.length_take, Nat.min_eq_left enough]
      simp only [Scheme.equatableVariables, List.mem_filter, decide_eq_true_eq] at marked
      obtain ⟨generalized, flagged⟩ := marked
      obtain ⟨target, found⟩ := assigned_zip_mem scheme.variables
        (names.take scheme.variables.length) renamedLength.symm generalized
      have flag := assigned_zip_rename scheme.variables (names.take scheme.variables.length)
        scheme.equatable (List.Nodup.sublist (List.take_sublist _ _) distinct) renamedLength.symm
        name target found
      rw [flagged] at flag
      have renamedTo :
          assigned (scheme.renaming substitution names) name = some (.variable target) := by
        rw [Scheme.renaming, assigned_append, List.zip_map_right, assigned_map, found]
        rfl
      rw [Ty.substitute_variable, renamedTo, Option.getD_some]
      simp only [Ty.admitsEquality, Context.admitting, Scheme.equatableVariables, Scheme.rename,
        List.mem_append, List.mem_filter, decide_eq_true_eq]
      exact .inl ⟨assigned_zip_value_mem _ _ found, decide_eq_true flag⟩
    · have notGeneralized : name ∉ scheme.variables := fun generalized =>
        Context.generalizes_not_mem generalizes generalized (List.mem_append_left _ inContext)
      have same : (Ty.variable name).substitute (scheme.renaming substitution names) =
          (Ty.variable name).substitute substitution := by
        rw [Ty.substitute_variable, Ty.substitute_variable, Scheme.renaming, assigned_append,
          assigned_zip_not_mem _ _ notGeneralized, Option.none_or]
      rw [same]
      exact Ty.admitsEquality_mono (fun _ inside => List.mem_append_right _ inside)
        (related.equatable name inContext)

/-- The context a definition is checked in, with the scheme's variables replaced by an
instantiation that respects the scheme's equality flags, has as its image the context where
more variables admit equality. -/
theorem ContextImage.instance {context : Context} {scheme : Scheme} {instantiation : List Ty}
    {equatable : List String} (generalizes : context.generalizes scheme = true)
    (lengths : scheme.variables.length = instantiation.length)
    (admits : scheme.admits (·.admitsEquality context.data equatable) instantiation = true) :
    ContextImage (scheme.variables.zip instantiation) (context.admitting scheme)
      { context with equatable := equatable ++ context.equatable } := by
  refine ⟨rfl, (ContextImage.self (context := context) fun _ free =>
    assigned_zip_not_mem _ _ fun inside =>
      Context.generalizes_not_mem generalizes inside free).values, ?_⟩
  intro name member
  simp only [Context.admitting, List.mem_append] at member
  rcases member with marked | inContext
  · simp only [Scheme.equatableVariables, List.mem_filter, decide_eq_true_eq] at marked
    obtain ⟨generalized, flagged⟩ := marked
    obtain ⟨chosen, found⟩ := assigned_zip_mem _ instantiation lengths generalized
    have pair := assigned_zip_pair _ _ _ found flagged
    unfold Scheme.admits at admits
    have chosenAdmits := List.all_eq_true.mp admits _ pair
    simp only [Bool.not_true, Bool.false_or] at chosenAdmits
    rw [Ty.substitute_variable, found, Option.getD_some]
    exact Ty.admitsEquality_mono (fun _ inside => List.mem_append_left _ inside) chosenAdmits
  · rw [Ty.substitute_variable, assigned_zip_not_mem _ _ (fun inside =>
      Context.generalizes_not_mem generalizes inside (List.mem_append_left _ inContext)),
      Option.getD_none]
    simp [Ty.admitsEquality, inContext]

/-- The bindings of definitions whose schemes are renamed, each to its image. -/
theorem BindingsImage.rename {substitution : List (String × Ty)} {names : List String} :
    (definitions : List Definition) →
    (∀ definition ∈ definitions,
      SchemeImage substitution definition.scheme (definition.scheme.rename substitution names)) →
    BindingsImage substitution (definitions.map fun definition => (definition.name, definition.scheme))
      (definitions.map fun definition =>
        (definition.name, definition.scheme.rename substitution names))
  | [], _ => .nil
  | definition :: definitions, images =>
    .cons (images definition (List.mem_cons_self ..))
      (BindingsImage.rename definitions fun other member => images other (List.mem_cons_of_mem _ member))

/-! ## Data types, patterns and records under substitution -/

/-- The constructor lookup sees only a context's data types. -/
theorem Context.constructorFields_sameData {first second : Context} (same : second.data = first.data)
    (name : String) (arguments : List Ty) :
    second.constructorFields name arguments = first.constructorFields name arguments := by
  unfold Context.constructorFields Context.constructor
  rw [same]

theorem dataWellFormed.types {data : List DataType} (wellFormed : dataWellFormed data = true) :
    data.all DataType.wellFormed = true := by
  simp only [dataWellFormed, Bool.and_eq_true] at wellFormed
  exact wellFormed.1.1

theorem dataWellFormed.names {data : List DataType} (wellFormed : dataWellFormed data = true) :
    (data.map (·.name)).Nodup := by
  simp only [dataWellFormed, Bool.and_eq_true, decide_eq_true_eq] at wellFormed
  exact wellFormed.1.2

theorem dataWellFormed.equality {data : List DataType} (wellFormed : dataWellFormed data = true) :
    data.all (DataType.equalityWellFormed data) = true := by
  simp only [dataWellFormed, Bool.and_eq_true] at wellFormed
  exact wellFormed.2

/-- The fields of a constructor of a well-formed data type mention only the type's
parameters. -/
theorem Context.constructor_wellFormed {context : Context} {name : String} {type : DataType}
    {fields : List Ty} (wellFormed : dataWellFormed context.data = true)
    (found : context.constructor name = some (type, fields)) :
    ∀ field ∈ fields, ∀ inner ∈ field.freeVariables, inner ∈ type.parameters := by
  unfold Context.constructor at found
  obtain ⟨candidate, member, candidateFound⟩ := List.exists_of_findSome?_eq_some found
  cases constructorFound : candidate.constructors.find? (·.1 == name) with
  | none => simp [constructorFound] at candidateFound
  | some constructor =>
    simp only [constructorFound, Option.map_some, Option.some.injEq, Prod.mk.injEq] at candidateFound
    obtain ⟨rfl, rfl⟩ := candidateFound
    have typeWellFormed : candidate.wellFormed = true :=
      List.all_eq_true.mp (dataWellFormed.types wellFormed) candidate member
    have constructorWellFormed :=
      List.all_eq_true.mp typeWellFormed constructor (List.mem_of_find?_eq_some constructorFound)
    intro field fieldMember inner innerMember
    have innerWellFormed :=
      List.all_eq_true.mp (List.all_eq_true.mp constructorWellFormed field fieldMember) inner
        innerMember
    simpa using innerWellFormed

/-- A constructor of a well-formed data type commutes with substitution. -/
theorem constructorFields_substitute {context : Context} {name : String} {arguments : List Ty}
    {fields : List Ty} {value : Ty} (substitution : List (String × Ty))
    (wellFormed : dataWellFormed context.data = true)
    (found : context.constructorFields name arguments = some (fields, value)) :
    context.constructorFields name (arguments.map (Ty.substitute substitution)) =
      some (fields.map (Ty.substitute substitution), value.substitute substitution) := by
  unfold Context.constructorFields at found ⊢
  cases constructorFound : context.constructor name with
  | none => simp [constructorFound] at found
  | some pair =>
    obtain ⟨type, declared⟩ := pair
    simp only [constructorFound] at found ⊢
    split at found
    · rename_i lengths
      simp only [Option.some.injEq, Prod.mk.injEq] at found
      obtain ⟨rfl, rfl⟩ := found
      have closed := Context.constructor_wellFormed wellFormed constructorFound
      rw [List.length_map, ite_eq_left_of_eq_true _ _ (eq_true lengths), List.map_map]
      refine congrArg some (Prod.ext ?_ ?_)
      · exact List.map_congr_left fun field member =>
          (Ty.substitute_zip_closed lengths (closed field member)).symm
      · simp [Ty.substitute, Types.ofList_substitute]
    · contradiction

mutual
  /-- A pattern that matches values of a type matches values of the type's image, binding the
  images of its bindings. -/
  theorem patternBindings_substitute {context image : Context} (substitution : List (String × Ty))
      (same : image.data = context.data) (wellFormed : dataWellFormed context.data = true) :
      (pattern : Pattern) → (type : Ty) → {bindings : List (String × Scheme)} →
      patternBindings context pattern type = some bindings →
      ∃ images, patternBindings image pattern (type.substitute substitution) = some images ∧
        BindingsImage substitution bindings images
    | .wildcard, _, _, bound => by
      simp only [patternBindings, Option.some.injEq] at bound
      subst bound
      exact ⟨[], by simp [patternBindings], .nil⟩
    | .variable name, type, _, bound => by
      simp only [patternBindings, Option.some.injEq] at bound
      subst bound
      exact ⟨_, by simp [patternBindings], .cons (SchemeImage.mono substitution type) .nil⟩
    | .integer _, type, _, bound => by
      cases type <;> simp only [patternBindings, Option.some.injEq, reduceCtorEq] at bound
      subst bound
      exact ⟨[], by simp [patternBindings, Ty.substitute], .nil⟩
    | .float _, type, _, bound => by
      cases type <;> simp only [patternBindings, Option.some.injEq, reduceCtorEq] at bound
      subst bound
      exact ⟨[], by simp [patternBindings, Ty.substitute], .nil⟩
    | .text _, type, _, bound => by
      cases type <;> simp only [patternBindings, Option.some.injEq, reduceCtorEq] at bound
      subst bound
      exact ⟨[], by simp [patternBindings, Ty.substitute], .nil⟩
    | .constructor name arguments, type, _, bound => by
      cases type with
      | data typeName typeArguments =>
        simp only [patternBindings] at bound
        split at bound
        · rename_i fields found _ fieldsFound
          split at bound
          · rename_i sameType
            subst sameType
            have imageFound := constructorFields_substitute substitution wellFormed fieldsFound
            rw [← Context.constructorFields_sameData same, ← Types.toList_substitute] at imageFound
            obtain ⟨images, imagesBound, imagesRelated⟩ :=
              patternsBindings_substitute substitution same wellFormed arguments fields bound
            refine ⟨images, ?_, imagesRelated⟩
            simp only [Ty.substitute, patternBindings, imageFound]
            simp [imagesBound]
          · contradiction
        · contradiction
      | _ => simp [patternBindings] at bound
    | .as name pattern, type, _, bound => by
      simp only [patternBindings] at bound
      cases inner : patternBindings context pattern type with
      | none => simp [inner] at bound
      | some innerBindings =>
        simp only [inner, Option.map_some, Option.some.injEq] at bound
        subst bound
        obtain ⟨images, imagesBound, related⟩ :=
          patternBindings_substitute substitution same wellFormed pattern type inner
        exact ⟨_, by simp [patternBindings, imagesBound],
          .cons (SchemeImage.mono substitution type) related⟩
    | .or alternatives, type, _, bound => by
      simp only [patternBindings] at bound
      split at bound
      · rename_i matching
        simp only [Option.some.injEq] at bound
        subst bound
        refine ⟨[], ?_, .nil⟩
        simp only [patternBindings,
          alternativesMatch_substitute substitution same wellFormed alternatives type matching,
          ite_true]
      · contradiction

  theorem alternativesMatch_substitute {context image : Context}
      (substitution : List (String × Ty)) (same : image.data = context.data)
      (wellFormed : dataWellFormed context.data = true) :
      (alternatives : List Pattern) → (type : Ty) →
      alternativesMatch context alternatives type = true →
      alternativesMatch image alternatives (type.substitute substitution) = true
    | [], _, _ => by simp [alternativesMatch]
    | alternative :: alternatives, type, matching => by
      simp only [alternativesMatch, Bool.and_eq_true, decide_eq_true_eq] at matching ⊢
      obtain ⟨images, imagesBound, related⟩ :=
        patternBindings_substitute substitution same wellFormed alternative type matching.1
      cases related
      exact ⟨imagesBound,
        alternativesMatch_substitute substitution same wellFormed alternatives type matching.2⟩

  theorem patternsBindings_substitute {context image : Context}
      (substitution : List (String × Ty)) (same : image.data = context.data)
      (wellFormed : dataWellFormed context.data = true) :
      (patterns : List Pattern) → (types : List Ty) → {bindings : List (String × Scheme)} →
      patternsBindings context patterns types = some bindings →
      ∃ images,
        patternsBindings image patterns (types.map (Ty.substitute substitution)) = some images ∧
        BindingsImage substitution bindings images
    | [], [], _, bound => by
      simp only [patternsBindings, Option.some.injEq] at bound
      subst bound
      exact ⟨[], by simp [patternsBindings], .nil⟩
    | pattern :: patterns, type :: types, _, bound => by
      simp only [patternsBindings] at bound
      split at bound
      · rename_i first others firstBound othersBound
        simp only [Option.some.injEq] at bound
        subst bound
        obtain ⟨firstImages, firstImagesBound, firstRelated⟩ :=
          patternBindings_substitute substitution same wellFormed pattern type firstBound
        obtain ⟨otherImages, otherImagesBound, otherRelated⟩ :=
          patternsBindings_substitute substitution same wellFormed patterns types othersBound
        exact ⟨firstImages ++ otherImages,
          by simp [patternsBindings, firstImagesBound, otherImagesBound],
          BindingsImage.append otherRelated firstRelated⟩
      · contradiction
    | [], _ :: _, _, bound => by simp [patternsBindings] at bound
    | _ :: _, [], _, bound => by simp [patternsBindings] at bound
end

/-- Applying a function to arguments commutes with substitution. -/
theorem applied_substitute (substitution : List (String × Ty)) :
    (types : List Ty) → (function : Ty) → {result : Ty} → applied function types = some result →
    applied (function.substitute substitution) (types.map (Ty.substitute substitution)) =
      some (result.substitute substitution)
  | [], _, _, found => by
    simp only [applied, Option.some.injEq] at found
    subst found
    simp [applied]
  | argument :: arguments, function, result, found => by
    cases function with
    | arrow parameter rest =>
      simp only [applied] at found
      split at found
      · rename_i same
        subst same
        simp only [Ty.substitute, List.map_cons, applied, ite_true]
        exact applied_substitute substitution arguments rest found
      · contradiction
    | _ => simp [applied] at found

/-- The scheme of a primitive mentions only its variables. -/
theorem primitiveScheme_closed {name : String} {scheme : Scheme}
    (found : primitiveScheme name = some scheme) :
    ∀ inner ∈ scheme.body.freeVariables, inner ∈ scheme.variables := by
  unfold primitiveScheme at found
  split at found <;> simp only [Option.some.injEq, reduceCtorEq] at found <;> subst found <;>
    simp [Scheme.mono, arrows, Ty.freeVariables]

theorem insertByLabel_map {α β : Type} (function : α → β) (field : String × α) :
    (fields : List (String × α)) →
    Model.insertByLabel (Prod.map id function field) (fields.map (Prod.map id function)) =
      (Model.insertByLabel field fields).map (Prod.map id function)
  | [] => rfl
  | first :: rest => by
    simp only [List.map_cons, Model.insertByLabel, Prod.map_fst, id]
    by_cases order : field.1 ≤ first.1
    · simp [order]
    · simp [order, insertByLabel_map function field rest]

theorem sortByLabel_map {α β : Type} (function : α → β) :
    (fields : List (String × α)) →
    Model.sortByLabel (fields.map (Prod.map id function)) =
      (Model.sortByLabel fields).map (Prod.map id function)
  | [] => rfl
  | field :: fields => by
    simp only [List.map_cons, Model.sortByLabel, sortByLabel_map function fields, insertByLabel_map]

theorem fieldType_map (substitution : List (String × Ty)) (fields : List (String × Ty))
    (label : String) :
    fieldType (fields.map (Prod.map id (Ty.substitute substitution))) label =
      (fieldType fields label).map (Ty.substitute substitution) :=
  assigned_map _ label fields

theorem distinctLabels_map (substitution : List (String × Ty)) (fields : List (String × Ty)) :
    distinctLabels (fields.map (Prod.map id (Ty.substitute substitution))) = distinctLabels fields := by
  simp [distinctLabels, List.map_map, Function.comp_def]

/-! ## Erasure -/

theorem Clause.eraseAll_length (data : List DataType) :
    (clauses : List Clause) → (Clause.eraseAll data clauses).length = clauses.length
  | [] => rfl
  | .plain _ _ :: clauses => by simp [Clause.eraseAll, Clause.eraseAll_length data clauses]
  | .guarded _ _ _ _ :: clauses => by simp [Clause.eraseAll, Clause.eraseAll_length data clauses]

/-- Only a lambda erases to a lambda. -/
theorem Term.isLambda_of_erase {data : List DataType} {term other : Term}
    (same : other.erase data = term.erase data) (lambda : term.isLambda = true) :
    other.isLambda = true := by
  cases term with
  | lambda =>
    cases other with
    | lambda => rfl
    | constructor name _ =>
      simp only [Term.erase] at same
      split at same <;> cases same
    | block groups body =>
      simp only [Term.erase] at same
      generalize Group.eraseAll data groups = erased at same
      cases erased <;> cases same
    | _ => simp [Term.erase] at same
  | _ => simp [Term.isLambda] at lambda

theorem lambdas_of_eraseAll {data : List DataType} :
    (definitions others : List Definition) →
    Definition.eraseAll data others = Definition.eraseAll data definitions →
    (definitions.all fun (.mk _ _ value) => value.isLambda) = true →
    (others.all fun (.mk _ _ value) => value.isLambda) = true
  | [], [], _, _ => rfl
  | [], .mk .. :: _, same, _ => by simp [Definition.eraseAll] at same
  | .mk .. :: _, [], same, _ => by simp [Definition.eraseAll] at same
  | .mk _ _ value :: definitions, .mk _ _ other :: others, same, lambdas => by
    simp only [Definition.eraseAll, List.cons.injEq, Prod.mk.injEq] at same
    simp only [List.all_cons, Bool.and_eq_true] at lambdas ⊢
    exact ⟨Term.isLambda_of_erase same.1.2 lambdas.1,
      lambdas_of_eraseAll definitions others same.2 lambdas.2⟩

/-- The groups of a block keep the data types of its context. -/
theorem GroupsHaveTypes.data : {context : Context} → (groups : List Group) → {inner : Context} →
    GroupsHaveTypes context groups inner → inner.data = context.data
  | _, [], _, .nil => rfl
  | _, .functions _ :: groups, _, .functions _ _ _ _ rest => by
    have inner := GroupsHaveTypes.data groups rest
    exact inner
  | _, .value _ :: groups, _, .value _ _ rest => by
    have inner := GroupsHaveTypes.data groups rest
    exact inner

/-- A free variable of the context that a group of functions sees is free in the context or in
a renamed scheme of the group, which comes from the scheme or from the substitution. -/
theorem freeVariables_renamedGroup {substitution : List (String × Ty)} {names : List String}
    {image : Context} {definitions : List Definition} {name : String}
    (member : name ∈ (image.extend (definitions.map fun definition =>
      (definition.name, definition.scheme.rename substitution names))).freeVariables) :
    name ∈ image.freeVariables ∨
      (∃ entry ∈ substitution, name ∈ entry.2.freeVariables) ∨
      ∃ definition ∈ definitions, name ∈ definition.scheme.body.freeVariables := by
  simp only [Context.freeVariables, Context.extend, List.mem_flatMap, List.mem_append,
    List.mem_map] at member
  rcases member with inEquatable | ⟨binding, inside, free⟩
  · exact .inl (List.mem_append_left _ inEquatable)
  rcases inside with ⟨definition, definitionMember, rfl⟩ | inside
  · rcases Scheme.rename_freeVariables free with fromBody | fromSubstitution
    · exact .inr (.inr ⟨definition, definitionMember, fromBody⟩)
    · exact .inr (.inl fromSubstitution)
  · exact .inl (List.mem_append_right _ (List.mem_flatMap.mpr ⟨binding, inside, free⟩))


/-- The types of updates that agree with a record's fields agree with them after
substitution. -/
theorem agreeing_substitute (substitution : List (String × Ty)) {fields : Row}
    {types : List (String × Ty)}
    (agreeing : (types.all fun (label, type) => fieldType fields.toList label = some type) = true) :
    ((types.map (Prod.map id (Ty.substitute substitution))).all fun (label, type) =>
      fieldType (fields.substitute substitution).toList label = some type) = true := by
  simp only [List.all_eq_true] at agreeing ⊢
  intro entry member
  obtain ⟨⟨label, type⟩, originalMember, rfl⟩ := List.mem_map.mp member
  have agrees := agreeing (label, type) originalMember
  simp only [decide_eq_true_eq] at agrees
  simp only [Prod.map, id, decide_eq_true_eq]
  rw [Row.toList_substitute, fieldType_map, agrees]
  rfl

/-- The types of updates that agree with a record's fields agree with the fields of a record
that has those fields at the same types. -/
theorem agreeing_extend {fields more : Row} {types : List (String × Ty)}
    (extended : ∀ label type, fieldType fields.toList label = some type →
      fieldType more.toList label = some type)
    (agreeing : (types.all fun (label, type) => fieldType fields.toList label = some type) = true) :
    (types.all fun (label, type) => fieldType more.toList label = some type) = true := by
  simp only [List.all_eq_true, decide_eq_true_eq] at agreeing ⊢
  intro entry member
  exact extended _ _ (agreeing entry member)

/-! ## The substitution lemma -/

mutual
  /-- Substitution preserves typing: a well-typed term has a term of the same erasure of the
  substituted type in the substituted context. -/
  theorem HasType.substitute : (context : Context) → (term : Term) → (type : Ty) →
      HasType context term type → (substitution : List (String × Ty)) → (image : Context) →
      dataWellFormed context.data = true → ContextImage substitution context image →
      ∃ term', term'.erase context.data = term.erase context.data ∧
        HasType image term' (type.substitute substitution)
    | context, .variable name instantiation, type, typed, substitution, image, _, related => by
      cases typed with
      | «variable» found instantiated admits =>
        obtain ⟨imageScheme, imageFound, schemeImage⟩ := related.values.lookup found
        refine ⟨.variable name (instantiation.map (Ty.substitute substitution)), rfl,
          .variable imageFound ?_ ?_⟩
        · rw [schemeImage.instantiate]
          exact Scheme.instantiateUnder_substitute instantiated
        · exact Scheme.admits_map schemeImage.equatable
            (fun _ typeAdmits => related.admitsEquality typeAdmits) admits
    | _, .integer value, _, typed, substitution, _, _, _ => by
      cases typed
      exact ⟨.integer value, rfl, by simp only [Ty.substitute]; exact .integer⟩
    | _, .float value, _, typed, substitution, _, _, _ => by
      cases typed
      exact ⟨.float value, rfl, by simp only [Ty.substitute]; exact .float⟩
    | _, .text value, _, typed, substitution, _, _, _ => by
      cases typed
      exact ⟨.text value, rfl, by simp only [Ty.substitute]; exact .text⟩
    | context, .constructor name instantiation, _, typed, substitution, image, wellFormed,
        related => by
      cases typed with
      | constructor fieldsFound =>
        refine ⟨.constructor name (instantiation.map (Ty.substitute substitution)),
          by simp only [Term.erase], ?_⟩
        rw [arrows_substitute]
        refine .constructor ?_
        rw [Context.constructorFields_sameData related.data]
        exact constructorFields_substitute substitution wellFormed fieldsFound
    | _, .primitive name instantiation, _, typed, substitution, _, _, related => by
      cases typed with
      | primitive allowed schemeFound instantiated =>
        exact ⟨.primitive name (instantiation.map (Ty.substitute substitution)), rfl,
          .primitive (related.primitiveAdmitted allowed) schemeFound
            (Scheme.instantiate_substitute (primitiveScheme_closed schemeFound) instantiated)⟩
    | context, .lambda parameters result clauses, _, typed, substitution, image, wellFormed,
        related => by
      cases typed with
      | lambda nonempty clausesNonempty clausesTyped =>
        obtain ⟨clauses', erased, clausesTyped'⟩ := ClausesHaveType.substitute context parameters
          result clauses clausesTyped substitution image wellFormed related
        refine ⟨.lambda (parameters.map (Ty.substitute substitution))
          (result.substitute substitution) clauses', by simp only [Term.erase, erased], ?_⟩
        rw [arrows_substitute]
        refine .lambda (by simpa using nonempty) ?_ clausesTyped'
        intro empty
        subst empty
        have lengths := congrArg List.length erased
        simp only [Clause.eraseAll_length, List.length_nil] at lengths
        exact clausesNonempty (List.eq_nil_of_length_eq_zero lengths.symm)
    | context, .apply function arguments, _, typed, substitution, image, wellFormed, related => by
      cases typed with
      | apply functionTyped argumentsTyped found =>
        obtain ⟨function', functionErased, functionTyped'⟩ := HasType.substitute context function
          _ functionTyped substitution image wellFormed related
        obtain ⟨arguments', argumentsErased, argumentsTyped'⟩ := AllHaveTypes.substitute context
          arguments _ argumentsTyped substitution image wellFormed related
        exact ⟨.apply function' arguments',
          by simp only [Term.erase, functionErased, argumentsErased],
          .apply functionTyped' argumentsTyped' (applied_substitute substitution _ _ found)⟩
    | context, .block groups body, _, typed, substitution, image, wellFormed, related => by
      cases typed with
      | block groupsTyped bodyTyped =>
        obtain ⟨groups', inner', groupsErased, groupsTyped', innerRelated⟩ :=
          GroupsHaveTypes.substitute context groups _ groupsTyped substitution image wellFormed
            related
        have sameData := GroupsHaveTypes.data groups groupsTyped
        obtain ⟨body', bodyErased, bodyTyped'⟩ := HasType.substitute _ body _ bodyTyped
          substitution inner' (by rw [sameData]; exact wellFormed) innerRelated
        rw [sameData] at bodyErased
        exact ⟨.block groups' body', by simp only [Term.erase, groupsErased, bodyErased],
          .block groupsTyped' bodyTyped'⟩
    | context, .record fields, _, typed, substitution, image, wellFormed, related => by
      cases typed with
      | @record _ _ types fieldsTyped distinct =>
        obtain ⟨fields', fieldsErased, fieldsTyped'⟩ := FieldsHaveTypes.substitute context fields
          types fieldsTyped substitution image wellFormed related
        refine ⟨.record fields', by simp only [Term.erase, fieldsErased], ?_⟩
        have sorted : (Ty.record (.ofList (sortFields types))).substitute substitution =
            .record (.ofList (sortFields
              (types.map (Prod.map id (Ty.substitute substitution))))) := by
          simp only [Ty.substitute, Row.ofList_substitute, sortFields, sortByLabel_map]
        rw [sorted]
        exact .record fieldsTyped' (by rw [distinctLabels_map]; exact distinct)
    | context, .field record label, type, typed, substitution, image, wellFormed, related => by
      cases typed with
      | field recordTyped fieldFound =>
        obtain ⟨record', recordErased, recordTyped'⟩ := HasType.substitute context record _
          recordTyped substitution image wellFormed related
        simp only [Ty.substitute] at recordTyped'
        refine ⟨.field record' label, by simp only [Term.erase, recordErased],
          .field recordTyped' ?_⟩
        rw [Row.toList_substitute, fieldType_map, fieldFound]
        rfl
      | @fieldOpen _ _ fields rest _ _ recordTyped fieldFound =>
        obtain ⟨record', recordErased, recordTyped'⟩ := HasType.substitute context record _
          recordTyped substitution image wellFormed related
        simp only [Ty.substitute] at recordTyped'
        have found : fieldType (fields.substitute substitution).toList label =
            some (type.substitute substitution) := by
          rw [Row.toList_substitute, fieldType_map, fieldFound]
          rfl
        rcases Ty.withRest_extends (fields.substitute substitution) rest
            (assigned substitution rest) with ⟨more, shape, extended⟩ |
            ⟨more, name, shape, extended⟩
        · rw [shape] at recordTyped'
          exact ⟨.field record' label, by simp only [Term.erase, recordErased],
            .field recordTyped' (extended _ _ found)⟩
        · rw [shape] at recordTyped'
          exact ⟨.field record' label, by simp only [Term.erase, recordErased],
            .fieldOpen recordTyped' (extended _ _ found)⟩
    | context, .update record updates, _, typed, substitution, image, wellFormed, related => by
      cases typed with
      | @update _ _ fields _ types recordTyped updatesTyped agreeing =>
        obtain ⟨record', recordErased, recordTyped'⟩ := HasType.substitute context record _
          recordTyped substitution image wellFormed related
        obtain ⟨updates', updatesErased, updatesTyped'⟩ := FieldsHaveTypes.substitute context
          updates types updatesTyped substitution image wellFormed related
        simp only [Ty.substitute] at recordTyped' ⊢
        exact ⟨.update record' updates',
          by simp only [Term.erase, recordErased, updatesErased],
          .update recordTyped' updatesTyped' (agreeing_substitute substitution agreeing)⟩
      | @updateOpen _ _ fields rest _ types recordTyped updatesTyped agreeing =>
        obtain ⟨record', recordErased, recordTyped'⟩ := HasType.substitute context record _
          recordTyped substitution image wellFormed related
        obtain ⟨updates', updatesErased, updatesTyped'⟩ := FieldsHaveTypes.substitute context
          updates types updatesTyped substitution image wellFormed related
        simp only [Ty.substitute] at recordTyped' ⊢
        have agreeing' := agreeing_substitute substitution agreeing
        rcases Ty.withRest_extends (fields.substitute substitution) rest
            (assigned substitution rest) with ⟨more, shape, extended⟩ |
            ⟨more, name, shape, extended⟩
        · rw [shape] at recordTyped' ⊢
          exact ⟨.update record' updates',
            by simp only [Term.erase, recordErased, updatesErased],
            .update recordTyped' updatesTyped' (agreeing_extend extended agreeing')⟩
        · rw [shape] at recordTyped' ⊢
          exact ⟨.update record' updates',
            by simp only [Term.erase, recordErased, updatesErased],
            .updateOpen recordTyped' updatesTyped' (agreeing_extend extended agreeing')⟩
    | context, .delay inner, _, typed, substitution, image, wellFormed, related => by
      cases typed with
      | delay innerTyped =>
        obtain ⟨inner', innerErased, innerTyped'⟩ := HasType.substitute context inner _
          innerTyped substitution image wellFormed related
        exact ⟨.delay inner', by simp only [Term.erase, innerErased],
          by simp only [Ty.substitute]; exact .delay innerTyped'⟩
    | context, .force inner, _, typed, substitution, image, wellFormed, related => by
      cases typed with
      | force innerTyped =>
        obtain ⟨inner', innerErased, innerTyped'⟩ := HasType.substitute context inner _
          innerTyped substitution image wellFormed related
        simp only [Ty.substitute] at innerTyped'
        exact ⟨.force inner', by simp only [Term.erase, innerErased], .force innerTyped'⟩

  theorem AllHaveTypes.substitute : (context : Context) → (terms : List Term) →
      (types : List Ty) → AllHaveTypes context terms types →
      (substitution : List (String × Ty)) → (image : Context) →
      dataWellFormed context.data = true → ContextImage substitution context image →
      ∃ terms', Term.eraseAll context.data terms' = Term.eraseAll context.data terms ∧
        AllHaveTypes image terms' (types.map (Ty.substitute substitution))
    | _, [], _, typed, _, _, _, _ => by
      cases typed
      exact ⟨[], rfl, .nil⟩
    | context, term :: terms, _, typed, substitution, image, wellFormed, related => by
      cases typed with
      | cons termTyped restTyped =>
        obtain ⟨term', termErased, termTyped'⟩ := HasType.substitute context term _ termTyped
          substitution image wellFormed related
        obtain ⟨terms', restErased, restTyped'⟩ := AllHaveTypes.substitute context terms _
          restTyped substitution image wellFormed related
        exact ⟨term' :: terms', by simp only [Term.eraseAll, termErased, restErased],
          .cons termTyped' restTyped'⟩

  theorem FieldsHaveTypes.substitute : (context : Context) → (fields : List Field) →
      (types : List (String × Ty)) → FieldsHaveTypes context fields types →
      (substitution : List (String × Ty)) → (image : Context) →
      dataWellFormed context.data = true → ContextImage substitution context image →
      ∃ fields', Field.eraseAll context.data fields' = Field.eraseAll context.data fields ∧
        FieldsHaveTypes image fields' (types.map (Prod.map id (Ty.substitute substitution)))
    | _, [], _, typed, _, _, _, _ => by
      cases typed
      exact ⟨[], rfl, .nil⟩
    | context, .mk label value :: fields, _, typed, substitution, image, wellFormed, related => by
      cases typed with
      | cons valueTyped restTyped =>
        obtain ⟨value', valueErased, valueTyped'⟩ := HasType.substitute context value _
          valueTyped substitution image wellFormed related
        obtain ⟨fields', restErased, restTyped'⟩ := FieldsHaveTypes.substitute context fields _
          restTyped substitution image wellFormed related
        exact ⟨.mk label value' :: fields', by simp only [Field.eraseAll, valueErased, restErased],
          .cons valueTyped' restTyped'⟩

  theorem ClausesHaveType.substitute : (context : Context) → (parameters : List Ty) →
      (result : Ty) → (clauses : List Clause) → ClausesHaveType context parameters result clauses →
      (substitution : List (String × Ty)) → (image : Context) →
      dataWellFormed context.data = true → ContextImage substitution context image →
      ∃ clauses', Clause.eraseAll context.data clauses' = Clause.eraseAll context.data clauses ∧
        ClausesHaveType image (parameters.map (Ty.substitute substitution))
          (result.substitute substitution) clauses'
    | _, _, _, [], _, _, _, _, _ => ⟨[], rfl, .nil⟩
    | context, parameters, result, .plain patterns body :: clauses, typed, substitution, image,
        wellFormed, related => by
      cases typed with
      | plain bound bodyTyped restTyped =>
        obtain ⟨images, imagesBound, bindingsImage⟩ :=
          patternsBindings_substitute substitution related.data wellFormed patterns parameters bound
        obtain ⟨body', bodyErased, bodyTyped'⟩ := HasType.substitute _ body result bodyTyped
          substitution (image.extend images) wellFormed (related.extend bindingsImage)
        obtain ⟨clauses', restErased, restTyped'⟩ := ClausesHaveType.substitute context parameters
          result clauses restTyped substitution image wellFormed related
        exact ⟨.plain patterns body' :: clauses',
          by simp only [Clause.eraseAll, Context.extend] at bodyErased ⊢; rw [bodyErased, restErased],
          .plain imagesBound bodyTyped' restTyped'⟩
    | context, parameters, result, .guarded patterns condition pattern body :: clauses, typed,
        substitution, image, wellFormed, related => by
      cases typed with
      | @guarded _ _ _ _ _ _ _ _ bindings type more bound conditionTyped boundMore bodyTyped
          restTyped =>
        obtain ⟨images, imagesBound, bindingsImage⟩ :=
          patternsBindings_substitute substitution related.data wellFormed patterns parameters bound
        obtain ⟨condition', conditionErased, conditionTyped'⟩ := HasType.substitute _ condition
          type conditionTyped substitution (image.extend images) wellFormed
          (related.extend bindingsImage)
        obtain ⟨moreImages, moreBound, moreImage⟩ :=
          patternBindings_substitute substitution related.data wellFormed pattern type boundMore
        obtain ⟨body', bodyErased, bodyTyped'⟩ := HasType.substitute _ body result bodyTyped
          substitution ((image.extend images).extend moreImages) wellFormed
          ((related.extend bindingsImage).extend moreImage)
        obtain ⟨clauses', restErased, restTyped'⟩ := ClausesHaveType.substitute context parameters
          result clauses restTyped substitution image wellFormed related
        exact ⟨.guarded patterns condition' pattern body' :: clauses',
          by
            simp only [Clause.eraseAll, Context.extend] at bodyErased conditionErased ⊢
            rw [bodyErased, conditionErased, restErased],
          .guarded imagesBound conditionTyped' moreBound bodyTyped' restTyped'⟩

  theorem DefinitionsHaveTypes.substitute : (context : Context) → (definitions : List Definition) →
      DefinitionsHaveTypes context definitions → (substitution : List (String × Ty)) →
      (image : Context) → (names : List String) → names.Nodup →
      (∀ definition ∈ definitions, definition.scheme.variables.length ≤ names.length) →
      dataWellFormed context.data = true → ContextImage substitution context image →
      (∀ definition ∈ definitions, context.generalizes definition.scheme = true) →
      ∃ definitions', DefinitionsHaveTypes image definitions' ∧
        definitions'.map (fun definition => (definition.name, definition.scheme)) =
          definitions.map (fun definition =>
            (definition.name, definition.scheme.rename substitution names)) ∧
        Definition.eraseAll context.data definitions' = Definition.eraseAll context.data definitions
    | _, [], _, _, _, _, _, _, _, _, _ => ⟨[], .nil, rfl, rfl⟩
    | context, .mk name scheme value :: definitions, typed, substitution, image, names, distinct,
        enough, wellFormed, related, generalizes => by
      cases typed with
      | cons valueTyped restTyped =>
        obtain ⟨value', valueErased, valueTyped'⟩ := HasType.substitute _ value scheme.body
          valueTyped _ _ wellFormed
          (related.admitting (generalizes _ (List.mem_cons_self ..)) distinct
            (enough _ (List.mem_cons_self ..)))
        have valueErased : value'.erase context.data = value.erase context.data := valueErased
        obtain ⟨definitions', restTyped', restBindings, restErased⟩ :=
          DefinitionsHaveTypes.substitute context definitions restTyped substitution image names
            distinct (fun other member => enough other (List.mem_cons_of_mem _ member))
            wellFormed related fun other member => generalizes other (List.mem_cons_of_mem _ member)
        refine ⟨.mk name (scheme.rename substitution names) value' :: definitions',
          .cons valueTyped' restTyped', ?_, ?_⟩
        · rw [List.map_cons, List.map_cons, restBindings]
          rfl
        · simp only [Definition.eraseAll, valueErased, restErased]

  theorem GroupsHaveTypes.substitute : (context : Context) → (groups : List Group) →
      (inner : Context) → GroupsHaveTypes context groups inner →
      (substitution : List (String × Ty)) → (image : Context) →
      dataWellFormed context.data = true → ContextImage substitution context image →
      ∃ groups' inner', Group.eraseAll context.data groups' = Group.eraseAll context.data groups ∧
        GroupsHaveTypes image groups' inner' ∧ ContextImage substitution inner inner'
    | _, [], _, typed, _, image, _, related => by
      cases typed
      exact ⟨[], image, rfl, .nil, related⟩
    | context, .functions definitions :: groups, inner, typed, substitution, image, wellFormed,
        related => by
      cases typed with
      | functions lambdas distinct generalizes definitionsTyped restTyped =>
        let avoid := image.freeVariables ++
          substitution.flatMap (fun entry => entry.2.freeVariables) ++
          definitions.flatMap (fun definition => definition.scheme.body.freeVariables)
        let names := freshNames avoid
          ((definitions.map fun definition => definition.scheme.variables.length).foldr max 0)
        have fresh : ∀ name ∈ names, name ∉ avoid := fun _ member => freshNames_fresh member
        let images := definitions.map fun definition =>
          (definition.name, definition.scheme.rename substitution names)
        have bindingsImage : BindingsImage substitution (Group.functions definitions).bindings
            images := by
          refine BindingsImage.rename definitions fun definition member => ?_
          refine Scheme.rename_image (freshNames_nodup _ _) ?_ ?_ ?_
          · rw [freshNames_length]
            exact le_maximum (fun definition => definition.scheme.variables.length) definitions
              definition member
          · intro name named inside
            exact fresh name named (List.mem_append_right _
              (List.mem_flatMap.mpr ⟨definition, member, inside⟩))
          · intro name named entry entryMember inside
            exact fresh name named (List.mem_append_left _ (List.mem_append_right _
              (List.mem_flatMap.mpr ⟨entry, entryMember, inside⟩)))
        obtain ⟨definitions', definitionsTyped', sameBindings, erased⟩ :=
          DefinitionsHaveTypes.substitute _ definitions definitionsTyped substitution
            (image.extend images) names (freshNames_nodup _ _)
            (fun definition member => by
              rw [freshNames_length]
              exact le_maximum (fun definition => definition.scheme.variables.length) definitions
                definition member)
            wellFormed (related.extend bindingsImage)
            fun definition member => List.all_eq_true.mp generalizes definition member
        have bindings' : (Group.functions definitions').bindings = images := sameBindings
        obtain ⟨groups', inner', groupsErased, groupsTyped', innerRelated⟩ :=
          GroupsHaveTypes.substitute _ groups inner restTyped substitution (image.extend images)
            wellFormed (related.extend bindingsImage)
        have names' : definitions'.map (·.name) = definitions.map (·.name) := by
          have firsts := congrArg (List.map Prod.fst) sameBindings
          simpa [List.map_map, Function.comp_def] using firsts
        refine ⟨.functions definitions' :: groups', inner', ?_, .functions ?_ ?_ ?_ ?_ ?_,
          innerRelated⟩
        · simp only [Group.eraseAll, Context.extend] at erased groupsErased ⊢
          rw [erased, groupsErased]
        · exact lambdas_of_eraseAll definitions definitions' erased lambdas
        · simpa [distinctNames, names'] using distinct
        · unfold generalizesGroup
          rw [bindings']
          refine List.all_eq_true.mpr fun definition' member => ?_
          have pair : (definition'.name, definition'.scheme) ∈ definitions.map fun definition =>
              (definition.name, definition.scheme.rename substitution names) := by
            rw [← sameBindings]
            exact List.mem_map.mpr ⟨definition', member, rfl⟩
          obtain ⟨definition, _, same⟩ := List.mem_map.mp pair
          simp only [Prod.mk.injEq] at same
          rw [← same.2]
          simp only [Context.generalizes, List.all_eq_true, decide_eq_true_eq]
          intro name named free
          have named' : name ∈ names := List.mem_of_mem_take named
          rcases freeVariables_renamedGroup free with inImage | inSubstitution | inBody
          · exact fresh name named' (List.mem_append_left _ (List.mem_append_left _ inImage))
          · obtain ⟨entry, entryMember, inside⟩ := inSubstitution
            exact fresh name named' (List.mem_append_left _ (List.mem_append_right _
              (List.mem_flatMap.mpr ⟨entry, entryMember, inside⟩)))
          · obtain ⟨other, otherMember, inside⟩ := inBody
            exact fresh name named' (List.mem_append_right _
              (List.mem_flatMap.mpr ⟨other, otherMember, inside⟩))
        · rw [bindings']
          exact definitionsTyped'
        · rw [bindings']
          exact groupsTyped'
    | context, .value (.mk name scheme value) :: groups, inner, typed, substitution, image,
        wellFormed, related => by
      cases typed with
      | value valueTyped generalizes restTyped =>
        let avoid := image.freeVariables ++
          substitution.flatMap (fun entry => entry.2.freeVariables) ++ scheme.body.freeVariables
        let names := freshNames avoid scheme.variables.length
        have fresh : ∀ name ∈ names, name ∉ avoid := fun _ member => freshNames_fresh member
        obtain ⟨value', valueErased, valueTyped'⟩ := HasType.substitute _ value scheme.body
          valueTyped _ _ wellFormed
          (related.admitting generalizes (freshNames_nodup _ _)
            (Nat.le_of_eq (freshNames_length _ _).symm))
        have valueErased : value'.erase context.data = value.erase context.data := valueErased
        have schemeImage : SchemeImage substitution scheme (scheme.rename substitution names) := by
          refine Scheme.rename_image (freshNames_nodup _ _)
            (Nat.le_of_eq (freshNames_length _ _).symm) ?_ ?_
          · intro name named inside
            exact fresh name named (List.mem_append_right _ inside)
          · intro name named entry entryMember inside
            exact fresh name named (List.mem_append_left _ (List.mem_append_right _
              (List.mem_flatMap.mpr ⟨entry, entryMember, inside⟩)))
        obtain ⟨groups', inner', groupsErased, groupsTyped', innerRelated⟩ :=
          GroupsHaveTypes.substitute _ groups inner restTyped substitution
            (image.extend [(name, scheme.rename substitution names)]) wellFormed
            (related.extend (.cons schemeImage .nil))
        refine ⟨.value (.mk name (scheme.rename substitution names) value') :: groups', inner', ?_,
          .value valueTyped' ?_ groupsTyped', innerRelated⟩
        · simp only [Group.eraseAll, Context.extend] at groupsErased ⊢
          rw [valueErased, groupsErased]
        · simp only [Context.generalizes, List.all_eq_true, decide_eq_true_eq]
          intro generalized named free
          exact fresh generalized (List.mem_of_mem_take named)
            (List.mem_append_left _ (List.mem_append_left _ free))
end

end Model.Typed
