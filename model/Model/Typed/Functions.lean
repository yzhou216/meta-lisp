/-
SPDX-FileCopyrightText: 2026 Yiyu Zhou <yiyu@yiyuzhou.io>

SPDX-License-Identifier: GPL-3.0-or-later
-/

import Model.Typed.Primitives
import Model.Typed.Records

/-!
# Function values

How many arguments a function value takes, which is as many as the parameters of its type,
and what a function of a group runs when it is called.
-/

namespace Model.Typed

theorem patternsBindings_length {context : Context} :
    (patterns : List Pattern) → (types : List Ty) → {bindings : List (String × Scheme)} →
    patternsBindings context patterns types = some bindings → patterns.length = types.length
  | [], [], _, _ => rfl
  | _ :: patterns, _ :: types, _, bound => by
    simp only [patternsBindings] at bound
    split at bound
    · rename_i _ _ _ others
      simp [patternsBindings_length patterns types others]
    · contradiction
  | [], _ :: _, _, bound => by simp [patternsBindings] at bound
  | _ :: _, [], _, bound => by simp [patternsBindings] at bound

theorem Pattern.eraseAll_length (data : List DataType) :
    (patterns : List Pattern) → (Pattern.eraseAll data patterns).length = patterns.length
  | [] => rfl
  | _ :: patterns => by simp [Pattern.eraseAll, Pattern.eraseAll_length data patterns]

/-- A well-typed function by clauses takes as many arguments as it has parameters. -/
theorem clauses_arity {context : Context} {data : List DataType} {parameters : List Ty}
    {result : Ty} :
    {clauses : List Clause} → clauses ≠ [] → ClausesHaveType context parameters result clauses →
    ∃ first rest, Clause.eraseAll data clauses = first :: rest ∧
      first.patterns.length = parameters.length
  | [], nonempty, _ => absurd rfl nonempty
  | .plain patterns _ :: _, _, .plain bound _ _ => by
    refine ⟨_, _, rfl, ?_⟩
    simp only [Model.Clause.patterns, Pattern.eraseAll_length]
    exact patternsBindings_length patterns parameters bound
  | .guarded patterns _ _ _ :: _, _, .guarded bound _ _ _ _ => by
    refine ⟨_, _, rfl, ?_⟩
    simp only [Model.Clause.patterns, Pattern.eraseAll_length]
    exact patternsBindings_length patterns parameters bound

/-- A function type of as many parameters as another's, equal to it, has the same parameters
and result. -/
theorem arrows_injective {first second : List Ty} {firstResult secondResult : Ty}
    (lengths : first.length = second.length)
    (same : arrows first firstResult = arrows second secondResult) :
    first = second ∧ firstResult = secondResult := by
  induction first generalizing second with
  | nil =>
    cases second with
    | nil => exact ⟨rfl, same⟩
    | cons => simp at lengths
  | cons parameter first rest =>
    cases second with
    | nil => simp at lengths
    | cons parameter' second =>
      simp only [arrows_cons, Ty.arrow.injEq] at same
      simp only [List.length_cons, Nat.add_right_cancel_iff] at lengths
      obtain ⟨parameters, results⟩ := rest lengths same.2
      exact ⟨by rw [same.1, parameters], results⟩

/-- The arguments `applied` takes from a function type: fewer than its parameters leave a
function of the rest, and at least as many reach its result. -/
theorem applied_arrows_prefix {parameters : List Ty} {result : Ty} :
    {arguments : List Ty} → {type : Ty} → applied (arrows parameters result) arguments = some type →
    (arguments.length < parameters.length →
      arguments = parameters.take arguments.length ∧
        type = arrows (parameters.drop arguments.length) result) ∧
    (parameters.length ≤ arguments.length →
      arguments.take parameters.length = parameters ∧
        applied result (arguments.drop parameters.length) = some type) := by
  induction parameters with
  | nil =>
    intro arguments type found
    exact ⟨fun short => absurd short (Nat.not_lt_zero _), fun _ => by simpa [arrows] using found⟩
  | cons parameter parameters rest =>
    intro arguments type found
    cases arguments with
    | nil =>
      simp only [applied, Option.some.injEq] at found
      subst found
      exact ⟨fun _ => ⟨rfl, rfl⟩, fun long => absurd long (by simp)⟩
    | cons argument arguments =>
      simp only [arrows_cons, applied] at found
      split at found
      · rename_i same
        subst same
        obtain ⟨short, long⟩ := rest found
        refine ⟨fun lengths => ?_, fun lengths => ?_⟩
        · simp only [List.length_cons, Nat.add_lt_add_iff_right] at lengths
          obtain ⟨taken, shape⟩ := short lengths
          exact ⟨by simp only [List.length_cons, List.take_succ_cons]; exact congrArg _ taken,
            by simpa using shape⟩
        · simp only [List.length_cons, Nat.add_le_add_iff_right] at lengths
          obtain ⟨taken, reached⟩ := long lengths
          exact ⟨by simp only [List.length_cons, List.take_succ_cons]; exact congrArg _ taken,
            by simpa using reached⟩
      · contradiction

end Model.Typed
