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
defines what it means for a runtime value to have a type and states the theorem.

A runtime environment may hold values of polymorphic schemes: a value has a scheme when it has
every instance of the scheme.  A value that a definition computes has every instance because
erasure forgets types: the substitution lemma of `Model.Typed.Substitution` turns the typed
definition into one of each instance that erases to the same untyped term, and the evaluator
computes the same value from it.
-/

namespace Model.Typed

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
    | float {value} : ValueHasType data (.float value) .float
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
        erased = Clause.eraseAll data clauses → type = arrows parameters result →
        ValueHasType data (.closure environment erased) type
    /-- A function of a group has every instance of its scheme that respects its equality
    flags, whatever type variables admit equality -/
    | recursive {values definitions group name scheme instantiation type equatable}
        {context : Context} :
        context.data = data → EnvironmentHasType data values context.values →
        (definitions.all fun (.mk _ _ value) => value.isLambda) = true →
        distinctNames definitions = true → generalizesGroup context definitions = true →
        DefinitionsHaveTypes (context.extend (Group.functions definitions).bindings) definitions →
        group = groupOf data definitions →
        (Group.functions definitions).bindings.lookup name = some scheme →
        scheme.instantiate instantiation = some type →
        scheme.admits (·.admitsEquality data equatable) instantiation = true →
        ValueHasType data (.recursive values group name) type
    | partialApplication {function earlier parameters later result type} :
        ValueHasType data function (arrows (parameters ++ later) result) →
        function.arity = some (parameters.length + later.length) →
        ValuesHaveTypes data earlier parameters → parameters ≠ [] → later ≠ [] →
        type = arrows later result →
        ValueHasType data (.partialApplication function earlier) type
    | primitive {name instantiation scheme type equatable} :
        admitted data equatable name instantiation = true → primitiveScheme name = some scheme →
        scheme.instantiate instantiation = some type →
        ValueHasType data (.primitive name) type
    | constructorFunction {name constructor arguments fields value type} :
        constructorInfo data name = some constructor →
        Context.constructorFields { data, values := [] } name arguments = some (fields, value) →
        fields ≠ [] → type = arrows fields value →
        ValueHasType data (.constructorFunction constructor) type
    | thunk {environment term erased type} {context : Context} :
        context.data = data → EnvironmentHasType data environment context.values →
        HasType context term type → erased = term.erase data →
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

  /-- An environment holds a value of each scheme of a context, name for name in the same
  order, where a value has a scheme when it has every instance of the scheme that respects
  its equality flags, whatever type variables admit equality.  No value has a type variable
  as its type, so which variables admit equality never matters to a value. -/
  inductive EnvironmentHasType (data : List DataType) :
      Model.Environment → List (String × Scheme) → Prop
    | nil : EnvironmentHasType data [] []
    | cons {name value environment scheme context} :
        (∀ equatable instantiation type, scheme.instantiate instantiation = some type →
          scheme.admits (·.admitsEquality data equatable) instantiation = true →
          ValueHasType data value type) →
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

/-- Type safety: a well-typed term over well-formed data types, in an environment of values of
its context's schemes, never gets stuck, and a value it gives has its type. -/
def TypeSafety : Prop :=
  ∀ (fuel : Nat) (context : Context) (term : Term) (type : Ty) (environment : Model.Environment),
    HasType context term type → dataWellFormed context.data = true →
    EnvironmentHasType context.data environment context.values →
    Safe context.data type (Model.eval fuel environment (term.erase context.data))

end Model.Typed
