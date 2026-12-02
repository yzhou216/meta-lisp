/-
SPDX-FileCopyrightText: 2026 Yiyu Zhou <yiyu@yiyuzhou.io>

SPDX-License-Identifier: GPL-3.0-or-later
-/

import Model.Typed.Erase
import Model.Typed.Typing

/-!
# Type safety

What type safety says about the evaluator: a well-typed term, run as the untyped term it erases
to, gives a value of its type, aborts, or runs out of fuel, and never gets stuck.  This file
defines what it means for a runtime value to have a type and states the theorem for monomorphic
programs, whose definitions generalize no type variable; polymorphic definitions need a
substitution lemma on typed terms, which is still to come.
-/

namespace Model.Typed

mutual
  /-- Whether no definition in a term generalizes a type variable. -/
  def Term.monomorphic : Term → Bool
    | .variable .. | .integer _ | .text _ | .constructor .. | .primitive .. => true
    | .lambda _ _ clauses => Clause.monomorphicAll clauses
    | .apply function arguments => function.monomorphic && Term.monomorphicAll arguments
    | .block groups body => Group.monomorphicAll groups && body.monomorphic
    | .record fields => Field.monomorphicAll fields
    | .field record _ => record.monomorphic
    | .update record fields => record.monomorphic && Field.monomorphicAll fields
    | .delay inner | .force inner => inner.monomorphic

  def Term.monomorphicAll : List Term → Bool
    | [] => true
    | term :: terms => term.monomorphic && Term.monomorphicAll terms

  def Clause.monomorphicAll : List Clause → Bool
    | [] => true
    | .plain _ body :: clauses => body.monomorphic && Clause.monomorphicAll clauses
    | .guarded _ condition _ body :: clauses =>
      condition.monomorphic && body.monomorphic && Clause.monomorphicAll clauses

  def Field.monomorphicAll : List Field → Bool
    | [] => true
    | .mk _ value :: fields => value.monomorphic && Field.monomorphicAll fields

  def Definition.monomorphicAll : List Definition → Bool
    | [] => true
    | .mk _ scheme value :: definitions =>
      scheme.variables.isEmpty && value.monomorphic && Definition.monomorphicAll definitions

  def Group.monomorphicAll : List Group → Bool
    | [] => true
    | .functions definitions :: groups =>
      Definition.monomorphicAll definitions && Group.monomorphicAll groups
    | .value (.mk _ scheme value) :: groups =>
      scheme.variables.isEmpty && value.monomorphic && Group.monomorphicAll groups
end

/-- The functions of a group as the untyped evaluator's block keeps them. -/
def groupOf (data : List DataType) (definitions : List Definition) :
    List (String × List Model.Clause) :=
  definitions.filterMap fun
    | .mk name _ (.lambda _ _ clauses) => some (name, Clause.eraseAll data clauses)
    | _ => none

mutual
  /-- A runtime value has a type in a data context. -/
  inductive ValueHasType (data : List DataType) : Model.Value → Ty → Prop
    | integer {value} : ValueHasType data (.integer value) .integer
    | text {value} : ValueHasType data (.text value) .string
    | constructed {name constructor arguments fields type values} :
        constructorInfo data name = some constructor →
        Context.constructorFields { data, values := [] } name arguments = some (fields, type) →
        ValuesHaveTypes data values fields →
        ValueHasType data (.constructed constructor values) type
    /-- A record has the labels of its type in order, and the value that field access finds
    for a label has the type that the record type gives the label -/
    | record {fields types} :
        fields.map (·.1) = types.map (·.1) →
        (∀ label type value, fieldType types label = some type →
          (fields.find? (·.1 == label)).map (·.2) = some value → ValueHasType data value type) →
        ValueHasType data (.record fields) (.record (.ofList types))
    | closure {environment parameters result clauses erased type} {context : Context} :
        context.data = data → EnvironmentHasType data environment context.values →
        parameters ≠ [] → clauses ≠ [] → ClausesHaveType context parameters result clauses →
        Clause.monomorphicAll clauses = true →
        erased = Clause.eraseAll data clauses → type = arrows parameters result →
        ValueHasType data (.closure environment erased) type
    | recursive {values definitions group name scheme type} {context : Context} :
        context.data = data → EnvironmentHasType data values context.values →
        (definitions.all fun (.mk _ _ value) => value.isLambda) = true →
        distinctNames definitions = true →
        DefinitionsHaveTypes (context.extend (Group.functions definitions).bindings) definitions →
        Definition.monomorphicAll definitions = true →
        group = groupOf data definitions →
        (Group.functions definitions).bindings.lookup name = some scheme → type = scheme.body →
        ValueHasType data (.recursive values group name) type
    | partialApplication {function earlier parameters later result type} :
        ValueHasType data function (arrows (parameters ++ later) result) →
        function.arity = some (parameters.length + later.length) →
        ValuesHaveTypes data earlier parameters → parameters ≠ [] → later ≠ [] →
        type = arrows later result →
        ValueHasType data (.partialApplication function earlier) type
    | primitive {name instantiation scheme type} :
        admitted name instantiation = true → primitiveScheme name = some scheme →
        scheme.instantiate instantiation = some type →
        ValueHasType data (.primitive name) type
    | constructorFunction {name constructor arguments fields value type} :
        constructorInfo data name = some constructor →
        Context.constructorFields { data, values := [] } name arguments = some (fields, value) →
        fields ≠ [] → type = arrows fields value →
        ValueHasType data (.constructorFunction constructor) type
    | thunk {environment term erased type} {context : Context} :
        context.data = data → EnvironmentHasType data environment context.values →
        HasType context term type → term.monomorphic = true → erased = term.erase data →
        ValueHasType data (.thunk environment erased) (.lazy type)

  inductive ValuesHaveTypes (data : List DataType) : List Model.Value → List Ty → Prop
    | nil : ValuesHaveTypes data [] []
    | cons {value values type types} :
        ValueHasType data value type → ValuesHaveTypes data values types →
        ValuesHaveTypes data (value :: values) (type :: types)

  /-- A record's fields have the types of a record type's fields, label for label. -/
  inductive FieldValuesHaveTypes (data : List DataType) :
      List (String × Model.Value) → List (String × Ty) → Prop
    | nil : FieldValuesHaveTypes data [] []
    | cons {label value fields type types} :
        ValueHasType data value type → FieldValuesHaveTypes data fields types →
        FieldValuesHaveTypes data ((label, value) :: fields) ((label, type) :: types)

  /-- An environment holds a value of each type of a context, name for name in the same
  order, every scheme being monomorphic. -/
  inductive EnvironmentHasType (data : List DataType) :
      Model.Environment → List (String × Scheme) → Prop
    | nil : EnvironmentHasType data [] []
    | cons {name value environment scheme context} :
        scheme.variables = [] → ValueHasType data value scheme.body →
        EnvironmentHasType data environment context →
        EnvironmentHasType data ((name, value) :: environment) ((name, scheme) :: context)
end

/-- What type safety allows a computation to give: a result with the property, an abort, or the
end of the fuel, but not a stuck term. -/
def Holds {α : Type} (property : α → Prop) : Model.Result α → Prop
  | .ok result => property result
  | .error (.stuck _) => False
  | .error _ => True

/-- What type safety allows an evaluation to give: a value of the type, an abort, or the end of
the fuel. -/
def Safe (data : List DataType) (type : Ty) : Model.Result Model.Value → Prop :=
  Holds fun value => ValueHasType data value type

/-- Type safety for monomorphic programs: a well-typed term, in an environment of values of
its context's types, never gets stuck, and a value it gives has its type. -/
def TypeSafety : Prop :=
  ∀ (fuel : Nat) (context : Context) (term : Term) (type : Ty) (environment : Model.Environment),
    HasType context term type → term.monomorphic = true →
    EnvironmentHasType context.data environment context.values →
    Safe context.data type (Model.eval fuel environment (term.erase context.data))

end Model.Typed
