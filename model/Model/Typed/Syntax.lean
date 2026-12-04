/-
SPDX-FileCopyrightText: 2026 Yiyu Zhou <yiyu@yiyuzhou.io>

SPDX-License-Identifier: GPL-3.0-or-later
-/

/-!
# The explicitly typed kernel

The terms that type inference produces: every parameter of a function has its type, every
definition has its type scheme, and every use of a polymorphic name says what its type
variables stand for.  Checking such a term needs no inference, which is what makes the checker
of `Model.Typed.Check` small enough to prove correct.

This is the core of the typed kernel.  Records, closed or with a row variable, data types,
functions, blocks, laziness and the primitives on integers, floats and strings are covered.
Comparisons follow Standard ML's equality types: a scheme marks the variables whose instances
must admit equality, and a data type admits equality when the fields of its constructors do.

A row variable is a type variable that stands for the fields a record has beyond those its type
names.  An instantiation gives it a record type, closed or with a row variable of its own, whose
fields substitution merges into the record's.
-/

namespace Model.Typed

mutual
  /-- A type.  A type variable is named; a scheme binds the names it generalizes. -/
  inductive Ty where
    | integer
    | float
    | string
    | variable (name : String)
    | arrow (parameter result : Ty)
    | data (name : String) (arguments : Types)
    /-- A record, with its fields sorted by label -/
    | record (fields : Row)
    /-- A record with at least the fields `fields`, sorted by label, whose other fields are those
    of the row that the row variable `rest` stands for -/
    | openRecord (fields : Row) (rest : String)
    | lazy (inner : Ty)
    deriving Repr, Inhabited, DecidableEq

  /-- Types in order, as the arguments of a data type -/
  inductive Types where
    | nil
    | cons (head : Ty) (tail : Types)
    deriving Repr, Inhabited, DecidableEq

  /-- The labeled fields of a record type -/
  inductive Row where
    | nil
    | cons (label : String) (type : Ty) (rest : Row)
    deriving Repr, Inhabited, DecidableEq
end

def Types.ofList : List Ty → Types
  | [] => .nil
  | head :: tail => .cons head (Types.ofList tail)

def Types.toList : Types → List Ty
  | .nil => []
  | .cons head tail => head :: tail.toList

def Row.ofList : List (String × Ty) → Row
  | [] => .nil
  | (label, type) :: rest => .cons label type (Row.ofList rest)

def Row.toList : Row → List (String × Ty)
  | .nil => []
  | .cons label type rest => (label, type) :: rest.toList

/-- A type scheme: a type with the variables it generalizes.  The flags of `equatable` go with
the variables in order and mark those whose instances must admit equality; a variable without
a flag need not. -/
structure Scheme where
  variables : List String
  body : Ty
  equatable : List Bool := []
  deriving Repr, Inhabited, DecidableEq

/-- A type that generalizes nothing. -/
def Scheme.mono (body : Ty) : Scheme := { variables := [], body }

/-- A data type: its parameters, the fields of each constructor, which may mention the
parameters, and whether its values may be compared, which holds when the fields of its
constructors admit equality. -/
structure DataType where
  name : String
  parameters : List String
  constructors : List (String × List Ty)
  equality : Bool := false
  deriving Repr, Inhabited

/-- A pattern.  A constructor pattern names its constructor; the types of the variables come
from the type of the value matched. -/
inductive Pattern where
  | wildcard
  | variable (name : String)
  | integer (value : Int)
  /-- A float literal, which matches the same float in the total order -/
  | float (value : Float)
  | text (value : String)
  | constructor (name : String) (arguments : List Pattern)
  | as (name : String) (pattern : Pattern)
  /-- A pattern that matches when one of its alternatives does, the first that matches
  winning; the core admits alternatives that bind no names -/
  | or (alternatives : List Pattern)
  deriving Repr, Inhabited

mutual
  inductive Term where
    /-- A name, with the types its scheme's variables stand for here -/
    | variable (name : String) (instantiation : List Ty)
    | integer (value : Int)
    | float (value : Float)
    | text (value : String)
    /-- A constructor, with the arguments of its data type -/
    | constructor (name : String) (instantiation : List Ty)
    /-- A primitive, with the types its scheme's variables stand for here -/
    | primitive (name : String) (instantiation : List Ty)
    /-- A function of the given parameter types and result type, by clauses -/
    | lambda (parameters : List Ty) (result : Ty) (clauses : List Clause)
    | apply (function : Term) (arguments : List Term)
    /-- Groups of definitions in order, each seeing those before it, then a value -/
    | block (groups : List Group) (body : Term)
    | record (fields : List Field)
    | field (record : Term) (label : String)
    | update (record : Term) (fields : List Field)
    | delay (inner : Term)
    | force (inner : Term)
    deriving Repr, Inhabited

  inductive Clause where
    | plain (patterns : List Pattern) (body : Term)
    /-- A clause that applies only when `condition` matches `pattern` -/
    | guarded (patterns : List Pattern) (condition : Term) (pattern : Pattern) (body : Term)
    deriving Repr, Inhabited

  inductive Field where
    | mk (label : String) (value : Term)
    deriving Repr, Inhabited

  inductive Definition where
    | mk (name : String) (scheme : Scheme) (value : Term)
    deriving Repr, Inhabited

  /-- Definitions that are compiled together: functions that may call each other, or one value,
  which cannot refer to itself -/
  inductive Group where
    | functions (definitions : List Definition)
    | value (definition : Definition)
    deriving Repr, Inhabited
end

def Field.label : Field → String
  | .mk label _ => label

def Definition.name : Definition → String
  | .mk name _ _ => name

def Definition.scheme : Definition → Scheme
  | .mk _ scheme _ => scheme

/-- The names a group binds, with their schemes. -/
def Group.bindings : Group → List (String × Scheme)
  | .functions definitions => definitions.map fun definition => (definition.name, definition.scheme)
  | .value definition => [(definition.name, definition.scheme)]

/-- A function type from its parameter types and its result. -/
def arrows (parameters : List Ty) (result : Ty) : Ty :=
  parameters.foldr Ty.arrow result

/-- What a substitution or a renaming gives a name, the first entry for it winning. -/
def assigned {β : Type} (pairs : List (String × β)) (name : String) : Option β :=
  (pairs.find? (·.1 == name)).map (·.2)

/-- A field inserted among fields sorted by label, before the first with a greater label, in
place of a field with its own label. -/
def insertField {α : Type} (field : String × α) : List (String × α) → List (String × α)
  | [] => [field]
  | first :: rest =>
    if field.1 < first.1 then field :: first :: rest
    else if field.1 = first.1 then field :: rest
    else first :: insertField field rest

/-- Fields sorted by label with each label once, the first field with a label winning. -/
def canonicalFields {α : Type} (fields : List (String × α)) : List (String × α) :=
  fields.foldr insertField []

/-- The fields of a record together with those of a row that extends it, sorted by label, the
record's own field winning where both have a label. -/
def mergeFields {α : Type} (fields more : List (String × α)) : List (String × α) :=
  canonicalFields (fields ++ more)

/-- The record type with the fields `fields` whose row variable `rest` stands for `replacement`.
A record type adds its fields and ends the record where it ends, a variable renames the rest,
and nothing leaves the rest as it is.  Any other type stands for no row, and the record ends
with its own fields. -/
def Ty.withRest (fields : Row) (rest : String) : Option Ty → Ty
  | none => .openRecord fields rest
  | some (.variable name) => .openRecord fields name
  | some (.record more) => .record (.ofList (mergeFields fields.toList more.toList))
  | some (.openRecord more name) =>
    .openRecord (.ofList (mergeFields fields.toList more.toList)) name
  | some .integer | some .float | some .string | some (.arrow ..) | some (.data ..)
  | some (.lazy _) => .record fields

mutual
  /-- A type with its variables replaced as `substitution` says. -/
  def Ty.substitute (substitution : List (String × Ty)) : Ty → Ty
    | .integer => .integer
    | .float => .float
    | .string => .string
    | .variable name => (assigned substitution name).getD (.variable name)
    | .arrow parameter result =>
      .arrow (parameter.substitute substitution) (result.substitute substitution)
    | .data name arguments => .data name (arguments.substitute substitution)
    | .record fields => .record (fields.substitute substitution)
    | .openRecord fields rest =>
      Ty.withRest (fields.substitute substitution) rest (assigned substitution rest)
    | .lazy inner => .lazy (inner.substitute substitution)

  def Types.substitute (substitution : List (String × Ty)) : Types → Types
    | .nil => .nil
    | .cons head tail => .cons (head.substitute substitution) (tail.substitute substitution)

  def Row.substitute (substitution : List (String × Ty)) : Row → Row
    | .nil => .nil
    | .cons label type rest =>
      .cons label (type.substitute substitution) (rest.substitute substitution)
end

mutual
  /-- The type variables that occur in a type, in order and with repetitions. -/
  def Ty.freeVariables : Ty → List String
    | .integer => []
    | .float => []
    | .string => []
    | .variable name => [name]
    | .arrow parameter result => parameter.freeVariables ++ result.freeVariables
    | .data _ arguments => arguments.freeVariables
    | .record fields => fields.freeVariables
    | .openRecord fields rest => fields.freeVariables ++ [rest]
    | .lazy inner => inner.freeVariables

  def Types.freeVariables : Types → List String
    | .nil => []
    | .cons head tail => head.freeVariables ++ tail.freeVariables

  def Row.freeVariables : Row → List String
    | .nil => []
    | .cons _ type rest => type.freeVariables ++ rest.freeVariables
end

/-- The variables of a scheme that must admit equality, each by the flag of its first
occurrence, as instantiation also takes the first. -/
def Scheme.equatableVariables (scheme : Scheme) : List String :=
  scheme.variables.filter fun name =>
    decide (assigned (scheme.variables.zip scheme.equatable) name = some true)

/-- Whether the types that a scheme's variables stand for admit equality where its flags say
they must, by the test `admits`. -/
def Scheme.admits (scheme : Scheme) (admits : Ty → Bool) (types : List Ty) : Bool :=
  (types.zip scheme.equatable).all fun (type, equatable) => !equatable || admits type

/-- The type a scheme gives when its variables stand for `types`, if there is one for each. -/
def Scheme.instantiate (scheme : Scheme) (types : List Ty) : Option Ty :=
  if scheme.variables.length = types.length then
    some (scheme.body.substitute (scheme.variables.zip types))
  else
    none

end Model.Typed
