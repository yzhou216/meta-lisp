/-
SPDX-FileCopyrightText: 2026 Yiyu Zhou <yiyu@yiyuzhou.io>

SPDX-License-Identifier: GPL-3.0-or-later
-/

import Model.Eval
import Model.Typed.Syntax

/-!
# The type checker

An executable checker for explicitly typed terms.  Every type it needs is written in the term,
so it only compares types: it gives a term's type, or nothing when the term is ill typed.
`Model.Typed.Typing` proves that it agrees with the typing relation.
-/

namespace Model.Typed

/-- What a term is checked in: the data types in scope, the scheme of each name, and the type
variables in scope whose instances admit equality, which the definitions around the term
mark. -/
structure Context where
  data : List DataType
  values : List (String × Scheme)
  equatable : List String := []
  deriving Inhabited

/-- The scheme of a name, the innermost binding first. -/
def Context.lookup (context : Context) (name : String) : Option Scheme :=
  (context.values.find? (·.1 == name)).map (·.2)

/-- The context with more names bound, which shadow the earlier ones. -/
def Context.extend (context : Context) (bindings : List (String × Scheme)) : Context :=
  { context with values := bindings ++ context.values }

/-- The type variables free in a scheme: those of its body that it does not generalize. -/
def Scheme.freeVariables (scheme : Scheme) : List String :=
  scheme.body.freeVariables.filter fun name => decide (name ∉ scheme.variables)

/-- The type variables free in a context: those that admit equality, and those free in its
schemes. -/
def Context.freeVariables (context : Context) : List String :=
  context.equatable ++ context.values.flatMap fun binding => binding.2.freeVariables

/-- The context that a definition of a scheme is checked in, where the variables that the
scheme marks admit equality. -/
def Context.admitting (context : Context) (scheme : Scheme) : Context :=
  { context with equatable := scheme.equatableVariables ++ context.equatable }

/-- Whether a definition checked in a context may generalize the variables of a scheme: none of
them is free in the context, so each of them stands for any type. -/
def Context.generalizes (context : Context) (scheme : Scheme) : Bool :=
  scheme.variables.all fun name => decide (name ∉ context.freeVariables)

/-- Whether a group of functions may generalize the variables of its schemes: no function's
variables are free in the context that the functions see, which holds the group's own
bindings. -/
def generalizesGroup (context : Context) (definitions : List Definition) : Bool :=
  definitions.all fun definition =>
    (context.extend (Group.functions definitions).bindings).generalizes definition.scheme

/-- Whether the fields of a data type's constructors mention no type variable but the type's
parameters. -/
def DataType.wellFormed (type : DataType) : Bool :=
  type.constructors.all fun constructor =>
    constructor.2.all fun field => field.freeVariables.all fun name => decide (name ∈ type.parameters)

/-- Whether the data type of a name admits equality. -/
def dataEquality (data : List DataType) (name : String) : Bool :=
  match data.find? (·.name == name) with
  | some type => type.equality
  | none => false

mutual
  /-- Whether values of a type may be compared, as `%equal` and `%compare` do, when the type
  variables `equatable` admit equality: integers, floats, strings, the variables, records whose
  fields admit equality, and data types that admit equality at arguments that do.  A record with
  a row variable admits it when the variable does too, which passes the condition on to the row
  it stands for.  Functions and lazy values never admit it. -/
  def Ty.admitsEquality (data : List DataType) (equatable : List String) : Ty → Bool
    | .integer | .float | .string => true
    | .variable name => decide (name ∈ equatable)
    | .arrow .. | .lazy _ => false
    | .data name arguments => dataEquality data name && arguments.admitsEquality data equatable
    | .record fields =>
      decide (fields.toList.map (·.1)).Nodup && fields.admitsEquality data equatable
    | .openRecord fields rest =>
      decide (fields.toList.map (·.1)).Nodup && fields.admitsEquality data equatable &&
        decide (rest ∈ equatable)

  def Types.admitsEquality (data : List DataType) (equatable : List String) : Types → Bool
    | .nil => true
    | .cons head tail => head.admitsEquality data equatable && tail.admitsEquality data equatable

  def Row.admitsEquality (data : List DataType) (equatable : List String) : Row → Bool
    | .nil => true
    | .cons _ type rest => type.admitsEquality data equatable && rest.admitsEquality data equatable
end

/-- Whether a type admits equality in a context. -/
def Context.admitsEquality (context : Context) (type : Ty) : Bool :=
  type.admitsEquality context.data context.equatable

/-- Whether a data type that admits equality has fields that admit it, its parameters
admitting it. -/
def DataType.equalityWellFormed (data : List DataType) (type : DataType) : Bool :=
  !type.equality || type.constructors.all fun constructor =>
    constructor.2.all fun field => field.admitsEquality data type.parameters

/-- Whether every data type is well formed, no two share a name, and those that admit equality
have fields that admit it. -/
def dataWellFormed (data : List DataType) : Bool :=
  data.all DataType.wellFormed && decide (data.map (·.name)).Nodup &&
    data.all (DataType.equalityWellFormed data)

/-- A constructor's data type and the types of its fields, before instantiation. -/
def Context.constructor (context : Context) (name : String) :
    Option (DataType × List Ty) :=
  context.data.findSome? fun type =>
    (type.constructors.find? (·.1 == name)).map fun (_, fields) => (type, fields)

/-- The types of a constructor's fields and of its value, when its data type's parameters
stand for `arguments`. -/
def Context.constructorFields (context : Context) (name : String) (arguments : List Ty) :
    Option (List Ty × Ty) :=
  match context.constructor name with
  | some (type, fields) =>
    if type.parameters.length = arguments.length then
      some (fields.map (·.substitute (type.parameters.zip arguments)),
        .data type.name (.ofList arguments))
    else
      none
  | none => none

/-- The schemes of the primitives that the typed core covers. -/
def primitiveScheme (name : String) : Option Scheme :=
  let integers := Scheme.mono (arrows [.integer, .integer] .integer)
  let floats := Scheme.mono (arrows [.float, .float] .float)
  match name with
  | "%integer.add" | "%integer.subtract" | "%integer.multiply" | "%integer.divide"
  | "%integer.remainder" => some integers
  | "%integer.toString" => some (.mono (.arrow .integer .string))
  | "%string.append" => some (.mono (arrows [.string, .string] .string))
  | "%string.length" => some (.mono (.arrow .string .integer))
  | "%string.slice" => some (.mono (arrows [.string, .integer, .integer] .string))
  | "%equal" | "%compare" =>
    some { variables := ["a"], body := arrows [.variable "a", .variable "a"] .integer }
  | "%show" => some { variables := ["a"], body := .arrow (.variable "a") .string }
  | "%abort" => some { variables := ["a"], body := .arrow .string (.variable "a") }
  | "%float.add" | "%float.subtract" | "%float.multiply" | "%float.divide" => some floats
  | "%float.squareRoot" => some (.mono (.arrow .float .float))
  | "%float.fromInteger" => some (.mono (.arrow .integer .float))
  | "%float.truncate" => some (.mono (.arrow .float .integer))
  | "%float.toString" => some (.mono (.arrow .float .string))
  | _ => none

/-- Whether a primitive may be used at an instantiation: a comparison only at a type that
admits equality. -/
def admitted (data : List DataType) (equatable : List String) (name : String)
    (instantiation : List Ty) : Bool :=
  if name = "%equal" ∨ name = "%compare" then
    instantiation.all (·.admitsEquality data equatable)
  else
    true

/-- Whether no two definitions share a name, as the functions of a group must not. -/
def distinctNames (definitions : List Definition) : Bool :=
  decide (definitions.map (·.name)).Nodup

/-- Whether a term is a lambda, as each definition of a group of functions must be. -/
def Term.isLambda : Term → Bool
  | .lambda .. => true
  | _ => false

/-- The type of applying a function of type `function` to arguments of types `arguments`. -/
def applied : Ty → List Ty → Option Ty
  | function, [] => some function
  | .arrow parameter result, argument :: arguments =>
    if parameter = argument then applied result arguments else none
  | _, _ :: _ => none

/-- Fields sorted by label, as a record type keeps them. -/
def sortFields (fields : List (String × Ty)) : List (String × Ty) :=
  Model.sortByLabel fields

/-- Whether no two fields share a label. -/
def distinctLabels (fields : List (String × Ty)) : Bool :=
  (fields.map (·.1)).eraseDups.length = fields.length

/-- The type of a record's field, if it has the field. -/
def fieldType (fields : List (String × Ty)) (label : String) : Option Ty :=
  (fields.find? (·.1 == label)).map (·.2)

mutual
  /-- The names a pattern binds when it matches a value of `type`, if it can match one. -/
  def patternBindings (context : Context) : Pattern → Ty → Option (List (String × Scheme))
    | .wildcard, _ => some []
    | .variable name, type => some [(name, .mono type)]
    | .integer _, .integer => some []
    | .float _, .float => some []
    | .text _, .string => some []
    | .constructor name arguments, .data typeName typeArguments =>
      match context.constructorFields name typeArguments.toList with
      | some (fields, .data found _) =>
        if found = typeName then patternsBindings context arguments fields else none
      | _ => none
    | .as name pattern, type =>
      (patternBindings context pattern type).map ((name, .mono type) :: ·)
    | .or alternatives, type =>
      if alternativesMatch context alternatives type then some [] else none
    | _, _ => none

  /-- Whether each alternative of an or-pattern can match a value of `type` and binds no
  names. -/
  def alternativesMatch (context : Context) : List Pattern → Ty → Bool
    | [], _ => true
    | alternative :: alternatives, type =>
      decide (patternBindings context alternative type = some []) &&
        alternativesMatch context alternatives type

  /-- The names that patterns bind when they match values of the given types in order. -/
  def patternsBindings (context : Context) :
      List Pattern → List Ty → Option (List (String × Scheme))
    | [], [] => some []
    | pattern :: patterns, type :: types =>
      match patternBindings context pattern type, patternsBindings context patterns types with
      | some first, some others => some (first ++ others)
      | _, _ => none
    | _, _ => none
end

mutual
  /-- A term's type, or nothing when it is ill typed. -/
  def infer (context : Context) : Term → Option Ty
    | .variable name instantiation =>
      (context.lookup name).bind fun scheme =>
        if scheme.admits context.admitsEquality instantiation then
          scheme.instantiate instantiation
        else
          none
    | .integer _ => some .integer
    | .float _ => some .float
    | .text _ => some .string
    | .constructor name instantiation =>
      (context.constructorFields name instantiation).map fun (fields, value) => arrows fields value
    | .primitive name instantiation =>
      if admitted context.data context.equatable name instantiation then
        (primitiveScheme name).bind (·.instantiate instantiation)
      else
        none
    | .lambda parameters result clauses =>
      if !parameters.isEmpty && !clauses.isEmpty &&
          checkClauses context parameters result clauses then
        some (arrows parameters result)
      else
        none
    | .apply function arguments =>
      match infer context function, inferAll context arguments with
      | some function, some arguments => applied function arguments
      | _, _ => none
    | .block groups body =>
      match checkGroups context groups with
      | some inner => infer inner body
      | none => none
    | .record fields =>
      match inferFields context fields with
      | some types =>
        if distinctLabels types then some (.record (.ofList (sortFields types))) else none
      | none => none
    | .field record label =>
      match infer context record with
      | some (.record fields) => fieldType fields.toList label
      | some (.openRecord fields _) => fieldType fields.toList label
      | _ => none
    | .update record updates =>
      match infer context record, inferFields context updates with
      | some (.record fields), some types =>
        if types.all fun (label, type) => fieldType fields.toList label = some type then
          some (.record fields)
        else
          none
      | some (.openRecord fields rest), some types =>
        if types.all fun (label, type) => fieldType fields.toList label = some type then
          some (.openRecord fields rest)
        else
          none
      | _, _ => none
    | .delay inner => (infer context inner).map .lazy
    | .force inner =>
      match infer context inner with
      | some (.lazy type) => some type
      | _ => none

  /-- The types of terms in order, if each has one. -/
  def inferAll (context : Context) : List Term → Option (List Ty)
    | [] => some []
    | term :: terms =>
      match infer context term, inferAll context terms with
      | some first, some others => some (first :: others)
      | _, _ => none

  /-- The label and type of each field, if each has a type. -/
  def inferFields (context : Context) : List Field → Option (List (String × Ty))
    | [] => some []
    | .mk label value :: fields =>
      match infer context value, inferFields context fields with
      | some first, some others => some ((label, first) :: others)
      | _, _ => none

  /-- Whether every clause takes arguments of the parameter types and gives the result type. -/
  def checkClauses (context : Context) (parameters : List Ty) (result : Ty) :
      List Clause → Bool
    | [] => true
    | .plain patterns body :: clauses =>
      match patternsBindings context patterns parameters with
      | some bindings =>
        infer (context.extend bindings) body = some result &&
          checkClauses context parameters result clauses
      | none => false
    | .guarded patterns condition pattern body :: clauses =>
      match patternsBindings context patterns parameters with
      | some bindings =>
        let inner := context.extend bindings
        match infer inner condition with
        | some type =>
          match patternBindings context pattern type with
          | some more =>
            infer (inner.extend more) body = some result &&
              checkClauses context parameters result clauses
          | none => false
        | none => false
      | none => false

  /-- Whether every definition's value has the type its scheme gives, with the scheme's
  variables standing for themselves and those it marks admitting equality. -/
  def checkDefinitions (context : Context) : List Definition → Bool
    | [] => true
    | .mk _ scheme value :: definitions =>
      infer (context.admitting scheme) value = some scheme.body &&
        checkDefinitions context definitions

  /-- The context after groups in order, if each is well typed: a group of functions sees its
  own functions, and a value sees only what comes before it.  A definition generalizes only
  type variables that are not free in the context it is checked in. -/
  def checkGroups (context : Context) : List Group → Option Context
    | [] => some context
    | .functions definitions :: groups =>
      let inner := context.extend (Group.functions definitions).bindings
      if (definitions.all fun (.mk _ _ value) => value.isLambda) && distinctNames definitions &&
          checkDefinitions inner definitions && generalizesGroup context definitions then
        checkGroups inner groups
      else
        none
    | .value (.mk name scheme value) :: groups =>
      if infer (context.admitting scheme) value = some scheme.body ∧
          context.generalizes scheme = true then
        checkGroups (context.extend [(name, scheme)]) groups
      else
        none
end

end Model.Typed
