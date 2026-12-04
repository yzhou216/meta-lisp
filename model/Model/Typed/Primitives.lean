/-
SPDX-FileCopyrightText: 2026 Yiyu Zhou <yiyu@yiyuzhou.io>

SPDX-License-Identifier: GPL-3.0-or-later
-/

import Model.Typed.Equality

/-!
# Primitives

A primitive applied to as many well-typed arguments as it takes gives a value of its result
type or aborts, as division by zero, the integer part of an infinity and `%abort` do.  It never
gets stuck: the comparisons are used only at types that admit equality, whose values
`Model.Typed.Equality` shows they compare.  The float operations are Lean's, which the proof
needs only to give floats.
-/

namespace Model.Typed

/-- The arguments of a function type that `applied` consumes, when they are as many as its
parameters. -/
theorem applied_arrows {parameters arguments : List Ty} {result type : Ty}
    (lengths : parameters.length = arguments.length)
    (found : applied (arrows parameters result) arguments = some type) :
    parameters = arguments ∧ type = result := by
  induction parameters generalizing arguments with
  | nil =>
    cases arguments with
    | nil => simp only [arrows, List.foldr, applied, Option.some.injEq] at found; exact ⟨rfl, found.symm⟩
    | cons => simp at lengths
  | cons parameter parameters rest =>
    cases arguments with
    | nil => simp at lengths
    | cons argument arguments =>
      simp only [List.length_cons, Nat.add_right_cancel_iff] at lengths
      simp only [arrows, List.foldr, applied] at found
      split at found
      · rename_i same
        obtain ⟨same', result'⟩ := rest lengths found
        exact ⟨by rw [same, same'], result'⟩
      · contradiction

/-- The instantiation of a monomorphic primitive's scheme is its body. -/
theorem mono_instantiate {body type : Ty} {instantiation : List Ty}
    (found : (Scheme.mono body).instantiate instantiation = some type) : type = body :=
  (Scheme.instantiate_mono rfl found).2

/-- The instantiation of a scheme of one variable. -/
theorem single_instantiate {bound : String} {body type : Ty} {instantiation : List Ty}
    (found : Scheme.instantiate { variables := [bound], body } instantiation = some type) :
    ∃ argument, instantiation = [argument] ∧ type = body.substitute [(bound, argument)] := by
  unfold Scheme.instantiate at found
  split at found
  · rename_i lengths
    match instantiation, lengths with
    | [argument], _ =>
      simp only [List.zip_cons_cons, List.zip_nil_right, Option.some.injEq] at found
      exact ⟨argument, rfl, found.symm⟩
  · contradiction

/-- Two arguments of the types `[first, second]`. -/
theorem two_arguments {data : List DataType} {arguments : List Model.Value} {first second : Ty}
    (typed : ValuesHaveTypes data arguments [first, second]) :
    ∃ left right, arguments = [left, right] ∧ ValueHasType data left first ∧
      ValueHasType data right second := by
  cases typed with
  | cons leftTyped rest =>
    cases rest with
    | cons rightTyped rest' =>
      cases rest'
      exact ⟨_, _, rfl, leftTyped, rightTyped⟩

theorem one_argument {data : List DataType} {arguments : List Model.Value} {first : Ty}
    (typed : ValuesHaveTypes data arguments [first]) :
    ∃ value, arguments = [value] ∧ ValueHasType data value first := by
  cases typed with
  | cons valueTyped rest =>
    cases rest
    exact ⟨_, rfl, valueTyped⟩

theorem three_arguments {data : List DataType} {arguments : List Model.Value}
    {first second third : Ty} (typed : ValuesHaveTypes data arguments [first, second, third]) :
    ∃ a b c, arguments = [a, b, c] ∧ ValueHasType data a first ∧ ValueHasType data b second ∧
      ValueHasType data c third := by
  cases typed with
  | cons aTyped rest =>
    cases rest with
    | cons bTyped rest' =>
      cases rest' with
      | cons cTyped rest'' =>
        cases rest''
        exact ⟨_, _, _, rfl, aTyped, bTyped, cTyped⟩

theorem ValuesHaveTypes.length {data : List DataType} :
    {values : List Model.Value} → {types : List Ty} → ValuesHaveTypes data values types →
    values.length = types.length
  | _, _, .nil => rfl
  | _, _, .cons _ rest => by simp [ValuesHaveTypes.length rest]

/-- A primitive applied to as many well-typed arguments as it takes is safe. -/
theorem primitive_safe {data : List DataType} {name : String} {type result : Ty}
    {arguments : List Model.Value} {types : List Ty} {arity : Nat}
    (wellFormed : dataWellFormed data = true) (typed : ValueHasType data (.primitive name) type)
    (arityFound : primitiveArity name = some arity)
    (argumentsTyped : ValuesHaveTypes data arguments types) (lengths : types.length = arity)
    (found : applied type types = some result) :
    Safe data result (Model.primitive name arguments) := by
  cases typed with
  | primitive admittedHere schemeFound instantiated =>
    unfold primitiveScheme at schemeFound
    split at schemeFound
    all_goals simp only [Option.some.injEq, reduceCtorEq] at schemeFound
    all_goals try subst schemeFound
    all_goals simp only [primitiveArity, Option.some.injEq] at arityFound
    all_goals try (rename_i scheme' ; skip)
    -- The integer operations
    case h_1 | h_2 | h_3 | h_4 | h_5 =>
      rw [mono_instantiate instantiated] at found
      subst arityFound
      obtain ⟨same, rfl⟩ := applied_arrows (by simp [lengths]) found
      rw [← same] at argumentsTyped
      obtain ⟨left, right, rfl, leftTyped, rightTyped⟩ := two_arguments argumentsTyped
      obtain ⟨_, rfl⟩ := integer_canonical leftTyped
      obtain ⟨_, rfl⟩ := integer_canonical rightTyped
      simp [Model.primitive, Model.integerOf]
      all_goals first
        | exact .integer
        | (split <;> first | trivial | exact .integer)
    case h_6 =>
      rw [mono_instantiate instantiated] at found
      subst arityFound
      have found : applied (arrows [.integer] .string) types = some result := found
      obtain ⟨same, rfl⟩ := applied_arrows (by simp [lengths]) found
      rw [← same] at argumentsTyped
      obtain ⟨value, rfl, valueTyped⟩ := one_argument argumentsTyped
      obtain ⟨_, rfl⟩ := integer_canonical valueTyped
      exact .text
    case h_7 =>
      rw [mono_instantiate instantiated] at found
      subst arityFound
      obtain ⟨same, rfl⟩ := applied_arrows (by simp [lengths]) found
      rw [← same] at argumentsTyped
      obtain ⟨left, right, rfl, leftTyped, rightTyped⟩ := two_arguments argumentsTyped
      obtain ⟨_, rfl⟩ := text_canonical leftTyped
      obtain ⟨_, rfl⟩ := text_canonical rightTyped
      exact .text
    case h_8 =>
      rw [mono_instantiate instantiated] at found
      subst arityFound
      have found : applied (arrows [.string] .integer) types = some result := found
      obtain ⟨same, rfl⟩ := applied_arrows (by simp [lengths]) found
      rw [← same] at argumentsTyped
      obtain ⟨value, rfl, valueTyped⟩ := one_argument argumentsTyped
      obtain ⟨_, rfl⟩ := text_canonical valueTyped
      exact .integer
    case h_9 =>
      rw [mono_instantiate instantiated] at found
      subst arityFound
      obtain ⟨same, rfl⟩ := applied_arrows (by simp [lengths]) found
      rw [← same] at argumentsTyped
      obtain ⟨a, b, c, rfl, aTyped, bTyped, cTyped⟩ := three_arguments argumentsTyped
      obtain ⟨_, rfl⟩ := text_canonical aTyped
      obtain ⟨_, rfl⟩ := integer_canonical bTyped
      obtain ⟨_, rfl⟩ := integer_canonical cTyped
      simp only [Model.primitive, Model.textOf, Model.integerOf, Model.position, pure_bind]
      repeat' split
      all_goals try simp only [pure, Except.pure, bind, Except.bind, throw, throwThe,
        MonadExceptOf.throw]
      all_goals try split
      all_goals first
        | exact True.intro
        | exact (ValueHasType.text : ValueHasType data _ .string)
    case h_10 | h_11 =>
      obtain ⟨argument, rfl, rfl⟩ := single_instantiate instantiated
      simp only [admitted, List.all_cons, List.all_nil, Bool.and_true, true_or, ite_true,
        or_true] at admittedHere
      subst arityFound
      have found : applied (arrows [argument, argument] .integer) types = some result := by
        simpa [Ty.substitute, arrows, assigned] using found
      obtain ⟨same, rfl⟩ := applied_arrows (by simp [lengths]) found
      rw [← same] at argumentsTyped
      obtain ⟨left, right, rfl, leftTyped, rightTyped⟩ := two_arguments argumentsTyped
      obtain ⟨ordering, ordered⟩ :=
        compare_admitted wellFormed left right _ admittedHere leftTyped rightTyped
      simp [Model.primitive, ordered]
      all_goals first | exact .integer | (split <;> exact .integer)
    case h_12 =>
      obtain ⟨argument, rfl, rfl⟩ := single_instantiate instantiated
      subst arityFound
      have found : applied (arrows [argument] .string) types = some result := by
        simpa [Ty.substitute, arrows, assigned] using found
      obtain ⟨same, rfl⟩ := applied_arrows (by simp [lengths]) found
      rw [← same] at argumentsTyped
      obtain ⟨value, rfl, _⟩ := one_argument argumentsTyped
      exact .text
    case h_13 =>
      obtain ⟨argument, rfl, rfl⟩ := single_instantiate instantiated
      subst arityFound
      have found : applied (arrows [.string] argument) types = some result := by
        simpa [Ty.substitute, arrows, assigned] using found
      obtain ⟨same, rfl⟩ := applied_arrows (by simp [lengths]) found
      rw [← same] at argumentsTyped
      obtain ⟨value, rfl, valueTyped⟩ := one_argument argumentsTyped
      obtain ⟨_, rfl⟩ := text_canonical valueTyped
      exact True.intro
    -- The float operations
    case h_14 | h_15 | h_16 | h_17 =>
      rw [mono_instantiate instantiated] at found
      subst arityFound
      obtain ⟨same, rfl⟩ := applied_arrows (by simp [lengths]) found
      rw [← same] at argumentsTyped
      obtain ⟨left, right, rfl, leftTyped, rightTyped⟩ := two_arguments argumentsTyped
      obtain ⟨_, rfl⟩ := float_canonical leftTyped
      obtain ⟨_, rfl⟩ := float_canonical rightTyped
      exact .float
    case h_18 =>
      rw [mono_instantiate instantiated] at found
      subst arityFound
      have found : applied (arrows [.float] .float) types = some result := found
      obtain ⟨same, rfl⟩ := applied_arrows (by simp [lengths]) found
      rw [← same] at argumentsTyped
      obtain ⟨value, rfl, valueTyped⟩ := one_argument argumentsTyped
      obtain ⟨_, rfl⟩ := float_canonical valueTyped
      exact .float
    case h_19 =>
      rw [mono_instantiate instantiated] at found
      subst arityFound
      have found : applied (arrows [.integer] .float) types = some result := found
      obtain ⟨same, rfl⟩ := applied_arrows (by simp [lengths]) found
      rw [← same] at argumentsTyped
      obtain ⟨value, rfl, valueTyped⟩ := one_argument argumentsTyped
      obtain ⟨_, rfl⟩ := integer_canonical valueTyped
      exact .float
    case h_20 =>
      rw [mono_instantiate instantiated] at found
      subst arityFound
      have found : applied (arrows [.float] .integer) types = some result := found
      obtain ⟨same, rfl⟩ := applied_arrows (by simp [lengths]) found
      rw [← same] at argumentsTyped
      obtain ⟨value, rfl, valueTyped⟩ := one_argument argumentsTyped
      obtain ⟨_, rfl⟩ := float_canonical valueTyped
      simp only [Model.primitive, Model.floatOf, pure_bind]
      split
      all_goals first
        | exact (ValueHasType.integer : ValueHasType data _ .integer)
        | exact True.intro
    case h_21 =>
      rw [mono_instantiate instantiated] at found
      subst arityFound
      have found : applied (arrows [.float] .string) types = some result := found
      obtain ⟨same, rfl⟩ := applied_arrows (by simp [lengths]) found
      rw [← same] at argumentsTyped
      obtain ⟨value, rfl, valueTyped⟩ := one_argument argumentsTyped
      obtain ⟨_, rfl⟩ := float_canonical valueTyped
      exact .text

end Model.Typed
