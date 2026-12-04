/-
SPDX-FileCopyrightText: 2026 Yiyu Zhou <yiyu@yiyuzhou.io>

SPDX-License-Identifier: GPL-3.0-or-later
-/

import Model.Floats
import Model.Sexp

/-!
# Kernel terms

The untyped kernel: the terms that `mlisp expand` prints for a module, read from their
s-expressions.  A list of patterns is split by constructor arity, as the resolver splits it,
so `(Some (Some x))` as a clause's patterns is the one pattern `Some (Some x)`.  Signatures,
token rules and other forms that only matter to reading and typing are dropped.

A block's fragments are split into recursive groups as the resolver splits them: each maximal
run of value fragments is one group, which a token rule or another form that only matters to
reading ends.  Each group is a block of its own, inside the block of the group before it, and
its values come in the order the resolver computes them, after its functions, so the evaluator
computes them in sequence.  Each round takes the first value, in the order of the group, whose
needs are all taken, where a value needs the values of its group that it refers to, inside
lambdas too, and those that the group's functions it refers to reach in turn.  A value that
needs itself has no value, which `mlisp` rejects, and the model reports as an error.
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
  /-- A float literal, which matches the same float in the total order, so `0.0` does not match
  negative zero, as in the interpreter -/
  | float (value : Float)
  | text (value : String)
  | constructor (constructor : Constructor) (arguments : List Pattern)
  | as (name : String) (pattern : Pattern)
  | or (alternatives : List Pattern)
  deriving Repr, Inhabited

mutual
  inductive Term where
    | variable (name : String)
    | integer (value : Int)
    | float (value : Float)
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

/-- The value of a float literal. -/
def floatLiteral (spelling : String) : Except String Float :=
  match Model.Floats.ofLiteral spelling with
  | some value => .ok value
  | none => .error s!"`{spelling}` is not a float literal"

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
    | .float spelling => do .ok (.float (← floatLiteral spelling))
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

/-- A fragment of a block as the model sees it: a step, which ends a recursive group, or a value
fragment of one, with the definition it makes, if any. -/
inductive Fragment where
  | step
  | value (definition : Option (String × Term))

/-- The names a pattern binds. -/
partial def patternNames : Pattern → List String
  | .wildcard | .integer _ | .float _ | .text _ => []
  | .variable name => [name]
  | .constructor _ arguments => arguments.flatMap patternNames
  | .as name pattern => name :: patternNames pattern
  | .or alternatives => alternatives.flatMap patternNames

/-- The names among some names that a list of bound names does not hide. -/
def unbound (bound : List String) (names : List String) : List String :=
  names.filter fun name => !bound.contains name

mutual
  /-- The names a term refers to and does not bind itself, inside lambdas too. -/
  partial def freeNames : Term → List String
    | .variable name => [name]
    | .integer _ | .float _ | .text _ | .constructor _ | .primitive _ => []
    | .lambda clauses => clauses.flatMap clauseFreeNames
    | .apply function arguments => freeNames function ++ arguments.flatMap freeNames
    | .block definitions body =>
      unbound (definitions.map (·.1)) (definitions.flatMap (freeNames ·.2) ++ freeNames body)
    | .record fields => fields.flatMap (freeNames ·.2)
    | .field record _ => freeNames record
    | .update record fields => freeNames record ++ fields.flatMap (freeNames ·.2)
    | .delay inner | .force inner => freeNames inner

  /-- The names a clause refers to that its patterns do not bind. -/
  partial def clauseFreeNames : Clause → List String
    | .mk patterns guard body =>
      let inner := match guard with
        | none => freeNames body
        | some (condition, pattern) =>
          freeNames condition ++ unbound (patternNames pattern) (freeNames body)
      unbound (patterns.flatMap patternNames) inner
end

/-- The names of values that some names reach among a recursive group's definitions: the name of
a value is reached, and the name of a function leads on to the names that its term refers to.
`seen` holds the names already followed. -/
partial def reachedValues (functions : List (String × List String)) (values : List String) :
    List String → List String → List String
  | [], _ => []
  | name :: pending, seen =>
    if seen.contains name then reachedValues functions values pending seen
    else if values.contains name then
      name :: reachedValues functions values pending (name :: seen)
    else
      match functions.find? (·.1 == name) with
      | some (_, next) => reachedValues functions values (next ++ pending) (name :: seen)
      | none => reachedValues functions values pending (name :: seen)

/-- Values in the order they are computed, each with the values it needs: each round takes the
first value whose needs are all among the names in `done`.  Values that are never taken need
themselves. -/
partial def placeValues :
    List (String × Term × List String) → List String → Except String (List (String × Term))
  | [], _ => .ok []
  | waiting, done =>
    match waiting.find? fun (_, _, needs) => needs.all done.contains with
    | some (name, value, _) => do
      let rest ← placeValues (waiting.filter (·.1 != name)) (name :: done)
      .ok ((name, value) :: rest)
    | none =>
      let names := ", ".intercalate (waiting.map fun (name, _, _) => s!"`{name}`")
      .error s!"no value among {names} can be computed, since each needs itself or another"

/-- The definitions of a recursive group, its functions first and then its values in the order
they are computed. -/
def orderGroup (definitions : List (String × Term)) : Except String (List (String × Term)) := do
  let names := definitions.map (·.1)
  let refersTo (term : Term) := (freeNames term).filter names.contains
  let (functions, values) := definitions.partition fun (_, term) =>
    match term with
    | .lambda _ => true
    | _ => false
  let followed := functions.map fun (name, term) => (name, refersTo term)
  let valueNames := values.map (·.1)
  let needs := values.map fun (name, term) =>
    (name, term, reachedValues followed valueNames (refersTo term) [])
  .ok (functions ++ (← placeValues needs []))

/-- The recursive groups of a block's fragments: the definitions of each maximal run of value
fragments. -/
def runs (fragments : List Fragment) : List (List (String × Term)) :=
  let groups := fragments.foldr (init := [[]]) fun fragment groups =>
    match fragment, groups with
    | .step, _ => [] :: groups
    | .value none, _ => groups
    | .value (some definition), first :: rest => (definition :: first) :: rest
    | .value (some definition), [] => [[definition]]
  groups.filter (!·.isEmpty)

mutual
  partial def term (table : Constructors) : Sexp → Except String Term
    | .integer value => .ok (.integer value)
    | .text value => .ok (.text value)
    | .float spelling => do .ok (.float (← floatLiteral spelling))
    | .atom name =>
      match constructorNamed table name with
      | some constructor => .ok (.constructor constructor)
      | none => .ok (if isPrimitive name then .primitive name else .variable name)
    | .group [] => .error "an empty group has no value"
    | .group (.atom "%lambda" :: clauses) => do .ok (.lambda (← clauses.mapM (clause table)))
    | .group [.atom "%let", .group bindings, body] => do
      let groups ← (runs (← bindings.mapM (fragment table))).mapM orderGroup
      let inner ← term table body
      .ok (groups.foldr .block inner)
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

  /-- A fragment of a block.  A function shape `(%define (name pattern ...) body)` is a lambda
  of one clause, and forms that only matter to reading and typing make no definition. -/
  partial def fragment (table : Constructors) : Sexp → Except String Fragment
    | .group [.atom "%define", .atom name, value] => do
      .ok (.value (some (name, ← term table value)))
    | .group (.atom "%define" :: .group (.atom name :: parameters) :: rest) => do
      let clause ← clause table (.group (.atom "%clause" :: .group parameters :: rest))
      .ok (.value (some (name, .lambda [clause])))
    | .group (.atom head :: _) =>
      if ["%data", "%signature"].contains head then .ok (.value none)
      else if ["%token", "%hide", "%alias", "%fixity", "%syntax"].contains head then .ok .step
      else .error s!"the model does not know the binding form `{head}`"
    | _ => .error "a block holds binding forms"
end

/-- A module's term from the s-expression `mlisp expand` prints for it. -/
def module (sexp : Sexp) : Except String Term :=
  term (constructors sexp) sexp

end Syntax

end Model
