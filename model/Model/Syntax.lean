/-
SPDX-FileCopyrightText: 2026 Yiyu Zhou <yiyu@yiyuzhou.io>

SPDX-License-Identifier: GPL-3.0-or-later
-/

import Model.Sexp

/-!
# Kernel terms

The untyped kernel: the terms that `mlisp expand` prints for a module, read from their
s-expressions.  A list of patterns is split by constructor arity, as the resolver splits it,
so `(Some (Some x))` as a clause's patterns is the one pattern `Some (Some x)`.  Signatures,
token rules and other forms that only matter to reading and typing are dropped.
-/

namespace Model

/-- What the model knows of a constructor: its name, how many fields it has, and its position
among the constructors of its type, which orders values. -/
structure Constructor where
  name : String
  arity : Nat
  index : Nat
  deriving Repr, Inhabited, BEq

inductive Pattern where
  | wildcard
  | variable (name : String)
  | integer (value : Int)
  | text (value : String)
  | constructor (constructor : Constructor) (arguments : List Pattern)
  | as (name : String) (pattern : Pattern)
  | or (alternatives : List Pattern)
  deriving Repr, Inhabited

mutual
  inductive Term where
    | variable (name : String)
    | integer (value : Int)
    | text (value : String)
    | constructor (constructor : Constructor)
    | primitive (name : String)
    | lambda (clauses : List Clause)
    | apply (function : Term) (arguments : List Term)
    /-- A block: definitions in order, which may refer to each other's functions, and its
    value -/
    | block (definitions : List (String × Term)) (body : Term)
    | record (fields : List (String × Term))
    | field (record : Term) (label : String)
    | update (record : Term) (fields : List (String × Term))
    /-- A lazy value of a term, which the resolver makes for a `%lazy` parameter -/
    | delay (inner : Term)
    | force (inner : Term)
    deriving Repr, Inhabited

  /-- A clause: its patterns, an optional guard that must match a pattern, and its body. -/
  inductive Clause where
    | mk (patterns : List Pattern) (guard : Option (Term × Pattern)) (body : Term)
    deriving Repr, Inhabited
end

def Clause.patterns : Clause → List Pattern
  | .mk patterns _ _ => patterns

/-- The constructors in scope, by name. -/
abbrev Constructors := List Constructor

namespace Syntax

/-- The kernel's list constructors. -/
def nil : Constructor := { name := "%nil", arity := 0, index := 0 }
def cons : Constructor := { name := "%cons", arity := 2, index := 1 }

/-- The constructors of one `%data` form, in either of its shapes: `(%data Name (parameter
...) constructor ...)` or `(%data (Name parameter ...) constructor ...)`. -/
def dataConstructors : List Sexp → List Constructor
  | .atom _ :: .group _ :: constructors | .group _ :: constructors =>
    constructors.zipIdx.filterMap fun (constructor, index) =>
      match constructor with
      | .atom name => some { name, arity := 0, index }
      | .group (.atom name :: fields) => some { name, arity := fields.length, index }
      | _ => none
  | _ => []

/-- Every constructor that the `%data` forms of a term declare, anywhere in it. -/
partial def declared : Sexp → Constructors
  | .group (.atom "%data" :: rest) => dataConstructors rest
  | .group items => items.flatMap declared
  | _ => []

/-- The constructors of a module: the kernel's, and those its `%data` forms declare. -/
def constructors (sexp : Sexp) : Constructors :=
  [nil, cons] ++ declared sexp

/-- The constructor a name refers to, if any. -/
def constructorNamed (table : Constructors) (name : String) : Option Constructor :=
  table.find? (·.name == name)

/-- Primitives: the fields of the kernel's records and the bare primitives. -/
def isPrimitive (name : String) : Bool :=
  name.startsWith "%integer." || name.startsWith "%string." || name.startsWith "%float." ||
    ["%equal", "%compare", "%show", "%abort"].contains name

/-- A list as `%cons` cells ending in `%nil`. -/
def listTerm (elements : List Term) : Term :=
  elements.foldr (fun element rest => .apply (.constructor cons) [element, rest])
    (.constructor nil)

def listPattern (elements : List Pattern) : Pattern :=
  elements.foldr (fun element rest => .constructor cons [element, rest]) (.constructor nil [])

/-- Forms whose group is one pattern, never a list of them. -/
def isPatternForm : Sexp → Bool
  | .group (.atom head :: _) => ["%as", "%or", "%list", "%annotate"].contains head
  | _ => false

mutual
  /-- One pattern from the front of a list, and the rest of the list.  A constructor takes as
  many of the following patterns as it has fields. -/
  partial def takePattern (table : Constructors) :
      List Sexp → Except String (Pattern × List Sexp)
    | [] => .error "a pattern was expected"
    | .atom name :: rest =>
      match constructorNamed table name with
      | some constructor => do
        let (arguments, rest) ← takeArguments table name constructor.arity rest
        .ok (.constructor constructor arguments, rest)
      | none => do .ok (← single table (.atom name), rest)
    | item :: rest => do .ok (← single table item, rest)

  /-- The `count` patterns after a constructor named `name`. -/
  partial def takeArguments (table : Constructors) (name : String) :
      Nat → List Sexp → Except String (List Pattern × List Sexp)
    | 0, rest => .ok ([], rest)
    | _ + 1, [] => .error s!"the constructor `{name}` has too few patterns"
    | count + 1, items => do
      let (first, rest) ← takePattern table items
      let (others, rest) ← takeArguments table name count rest
      .ok (first :: others, rest)

  /-- Patterns from a list, split by constructor arity. -/
  partial def patterns (table : Constructors) : List Sexp → Except String (List Pattern)
    | [] => .ok []
    | items => do
      let (first, rest) ← takePattern table items
      .ok (first :: (← patterns table rest))

  /-- A pattern that stands alone. -/
  partial def single (table : Constructors) : Sexp → Except String Pattern
    | .atom "_" => .ok .wildcard
    | .atom name =>
      match constructorNamed table name with
      | some constructor =>
        if constructor.arity == 0 then .ok (.constructor constructor [])
        else .error s!"the constructor `{name}` takes {constructor.arity} patterns"
      | none => .ok (.variable name)
    | .integer value => .ok (.integer value)
    | .text value => .ok (.text value)
    | .float spelling => .error s!"the model has no floats yet, as in `{spelling}`"
    | .group [.atom "%as", .atom name, pattern] => do .ok (.as name (← single table pattern))
    | .group (.atom "%or" :: alternatives) => do .ok (.or (← alternatives.mapM (single table)))
    | .group (.atom "%list" :: elements) => do .ok (listPattern (← elements.mapM (single table)))
    | .group [.atom "%annotate", pattern, _] => single table pattern
    | .group items => do
      match ← patterns table items with
      | [pattern] => .ok pattern
      | _ => .error "this group is not one pattern"
end

/-- The patterns of a clause, from the group that holds them. -/
def clausePatterns (table : Constructors) (sexp : Sexp) : Except String (List Pattern) :=
  if isPatternForm sexp then do .ok [← single table sexp]
  else
    match sexp with
    | .group items => patterns table items
    | other => do .ok [← single table other]

mutual
  partial def term (table : Constructors) : Sexp → Except String Term
    | .integer value => .ok (.integer value)
    | .text value => .ok (.text value)
    | .float spelling => .error s!"the model has no floats yet, as in `{spelling}`"
    | .atom name =>
      match constructorNamed table name with
      | some constructor => .ok (.constructor constructor)
      | none => .ok (if isPrimitive name then .primitive name else .variable name)
    | .group [] => .error "an empty group has no value"
    | .group (.atom "%lambda" :: clauses) => do .ok (.lambda (← clauses.mapM (clause table)))
    | .group [.atom "%let", .group bindings, body] => do
      .ok (.block (← definitions table bindings) (← term table body))
    | .group (.atom "%record" :: fields) => do .ok (.record (← fields.mapM (labeled table)))
    | .group [.atom "%field", record, .atom label] => do .ok (.field (← term table record) label)
    | .group (.atom "%update" :: record :: fields) => do
      .ok (.update (← term table record) (← fields.mapM (labeled table)))
    | .group (.atom "%list" :: elements) => do .ok (listTerm (← elements.mapM (term table)))
    | .group [.atom "%annotate", subject, _] => term table subject
    | .group [single] => term table single
    | .group (function :: arguments) => do
      .ok (.apply (← term table function) (← arguments.mapM (term table)))

  partial def labeled (table : Constructors) : Sexp → Except String (String × Term)
    | .group [.atom label, value] => do .ok (label, ← term table value)
    | _ => .error "a record field is a label and a value"

  /-- A clause: `(%clause (pattern ...) [(%when expression pattern)] body)`. -/
  partial def clause (table : Constructors) : Sexp → Except String Clause
    | .group [.atom "%clause", patterns, body] => do
      .ok (.mk (← clausePatterns table patterns) none (← term table body))
    | .group [.atom "%clause", patterns, .group [.atom "%when", condition, pattern], body] => do
      .ok (.mk (← clausePatterns table patterns)
        (some (← term table condition, ← single table pattern)) (← term table body))
    | _ => .error "a `%lambda` holds `%clause` forms"

  /-- The definitions of a block.  A function shape `(%define (name pattern ...) body)` is a
  lambda of one clause, and forms that only matter to reading and typing are dropped. -/
  partial def definitions (table : Constructors) (bindings : List Sexp) :
      Except String (List (String × Term)) :=
    bindings.filterMapM fun binding =>
      match binding with
      | .group [.atom "%define", .atom name, value] => do .ok (some (name, ← term table value))
      | .group (.atom "%define" :: .group (.atom name :: parameters) :: rest) => do
        let clause ← clause table (.group (.atom "%clause" :: .group parameters :: rest))
        .ok (some (name, .lambda [clause]))
      | .group (.atom head :: _) =>
        if ["%data", "%signature", "%token", "%hide", "%alias", "%fixity", "%syntax"].contains head
        then .ok none
        else .error s!"the model does not know the binding form `{head}`"
      | _ => .error "a block holds binding forms"
end

/-- A module's term from the s-expression `mlisp expand` prints for it. -/
def module (sexp : Sexp) : Except String Term :=
  term (constructors sexp) sexp

end Syntax

end Model
