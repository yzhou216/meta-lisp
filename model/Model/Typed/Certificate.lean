/-
SPDX-FileCopyrightText: 2026 Yiyu Zhou <yiyu@yiyuzhou.io>

SPDX-License-Identifier: GPL-3.0-or-later
-/

import Model.Sexp
import Model.Typed.Check

/-!
# Certificates

`mlisp expand --typed` prints a module's elaboration: the explicitly typed kernel terms that
type inference produces, with every lambda's parameter and result types, every definition's
scheme and every use's instantiation.  This reader turns that output into a context and a
`Model.Typed.Term`, and `check` type checks the term with `infer`, which `infer_sound` proves
sound.  A Rust inference bug that produces an ill-typed elaboration is caught here, without
any proof about inference.

The output has this shape:

- The module is `(%let (binding ...) body)`.  Its first bindings are `%data` declarations of
  the data types it mentions, with the constructors it uses, and `(%assume name scheme)` for
  each value it uses from an earlier module.  The data types become the context's data types
  and the assumptions its values.
- A binding is `(%define name scheme value)`, a group of one value, or
  `(%recursive (%define name scheme value) ...)`, a group of functions.
- A scheme is a type or `(%forall (variable ...) type)`, where `(%equatable variable)` marks a
  variable whose instances must admit equality.
- A lambda is `(%lambda (parameter-type ...) result-type clause ...)`, a clause is
  `(%clause (pattern ...) [(%when condition pattern)] body)`, and `(%at name type ...)` is a
  use of a variable, constructor or primitive with its instantiation.
- Types are `%integer`, `%string`, `(%arrow a b)`, `(%lazy a)`, `(%record (label type) ...)`,
  a declared data type by name, or a type variable.

Every name in the output is bound once, so names need no scope rules beyond shadowing.

The typed core lacks some of the language.  A certificate that uses floats, syntax trees,
modules, or-patterns, records with a row variable, recursive groups with values that are not
functions, or comparisons at types other than integers and strings, which need the equality
admission of data types, is reported as outside the core with the reason, and never as checked.
-/

namespace Model.Typed.Certificate

/-- Why a certificate does not check. -/
inductive Problem where
  /-- The text is not a certificate -/
  | malformed (message : String)
  /-- The certificate uses something the typed core does not cover -/
  | unsupported (reason : String)
  /-- The certificate is ill typed in a way the reader sees before the checker runs -/
  | illTyped (message : String)
  deriving Repr, Inhabited

abbrev Reading := Except Problem

def malformed {α : Type} (message : String) : Reading α := .error (.malformed message)
def unsupported {α : Type} (reason : String) : Reading α := .error (.unsupported reason)

/-- What the reader needs to know while it reads: the data types with their arities, the
constructor names, and, for each name with a scheme, which of its scheme's variables must
admit equality. -/
structure Tables where
  data : List (String × Nat)
  constructors : List String
  equatable : List (String × List Bool)
  deriving Inhabited

def Tables.isData (tables : Tables) (name : String) : Bool :=
  tables.data.any (·.1 == name)

def Tables.isConstructor (tables : Tables) (name : String) : Bool :=
  tables.constructors.contains name

/-- The kernel's names for syntax trees, which the typed core does not cover. -/
def syntaxTreeNames : List String :=
  ["%introduce", "%render", "%name", "%integerLiteral", "%floatLiteral", "%textLiteral",
    "%group"]

/-- An integer written as a name, as a negative literal is. -/
def negative? (name : String) : Option Int :=
  if name.startsWith "-" && name.length > 1 && (name.drop 1).all Char.isDigit then
    name.toInt?
  else
    none

/-- Whether a name is a negative float literal. -/
def negativeFloat (name : String) : Bool :=
  name.startsWith "-" && (negative? name).isNone && ((name.drop 1).front).isDigit

/-- Whether values of a type may be compared, as an equality type variable's instance must:
integers and strings are in the core, functions and lazy values never may be, and data types,
records and type variables need the equality admission that the core lacks. -/
def admitsEquality (subject : String) : Ty → Reading Unit
  | .integer | .string => .ok ()
  | .arrow .. | .lazy _ =>
    .error (.illTyped s!"`{subject}` is used where values of a function or lazy type must be compared")
  | _ => unsupported "comparisons of data types, records or type variables"

/-- The types of a record's fields, from `(label type)` pairs. -/
def fieldPairs : List Sexp → Reading (List (String × Sexp))
  | [] => .ok []
  | .group [.atom label, type] :: rest => do .ok ((label, type) :: (← fieldPairs rest))
  | .atom _ :: _ => unsupported "records with a row variable"
  | _ :: _ => malformed "a record type holds `(label type)` pairs"

partial def type (tables : Tables) : Sexp → Reading Ty
  | .atom "%integer" => .ok .integer
  | .atom "%string" => .ok .string
  | .atom "%float" => unsupported "floats"
  | .atom "%tree" => unsupported "syntax trees"
  | .atom name =>
    match tables.data.find? (·.1 == name) with
    | some (_, 0) => .ok (.data name .nil)
    | some (_, arity) => malformed s!"the data type `{name}` takes {arity} arguments"
    | none => .ok (.variable name)
  | .group [.atom "%arrow", parameter, result] => do
    .ok (.arrow (← type tables parameter) (← type tables result))
  | .group [.atom "%lazy", inner] => do .ok (.lazy (← type tables inner))
  | .group (.atom "%record" :: fields) => do
    let pairs ← fieldPairs fields
    let types ← pairs.mapM fun (label, field) => do .ok (label, ← type tables field)
    if distinctLabels types then .ok (.record (.ofList (sortFields types)))
    else malformed "a record type has a label twice"
  | .group (.atom name :: arguments) =>
    match tables.data.find? (·.1 == name) with
    | some (_, arity) =>
      if arity == arguments.length then do
        .ok (.data name (.ofList (← arguments.mapM (type tables))))
      else malformed s!"the data type `{name}` takes {arity} arguments"
    | none => malformed s!"`{name}` is applied to types but is not a data type"
  | _ => malformed "this is not a type"

/-- A scheme's variables, with whether each must admit equality. -/
def schemeVariables : List Sexp → Reading (List (String × Bool))
  | [] => .ok []
  | .atom name :: rest => do .ok ((name, false) :: (← schemeVariables rest))
  | .group [.atom "%equatable", .atom name] :: rest => do
    .ok ((name, true) :: (← schemeVariables rest))
  | _ :: _ => malformed "a scheme's variables are names"

def scheme (tables : Tables) : Sexp → Reading Scheme
  | .group [.atom "%forall", .group variables, body] => do
    let variables ← schemeVariables variables
    .ok { variables := variables.map (·.1), body := ← type tables body }
  | other => do .ok (.mono (← type tables other))

/-- Which of a scheme's variables must admit equality, without reading its body. -/
def equalityFlags : Sexp → List Bool
  | .group [.atom "%forall", .group variables, _] =>
    match schemeVariables variables with
    | .ok variables => variables.map (·.2)
    | .error _ => []
  | _ => []

/-- The equality flags of every `%define` and `%assume` in a certificate, at any depth. -/
partial def collectEquatable : Sexp → List (String × List Bool)
  | .group [.atom "%define", .atom name, scheme, value] =>
    (name, equalityFlags scheme) :: collectEquatable value
  | .group [.atom "%assume", .atom name, scheme] => [(name, equalityFlags scheme)]
  | .group items => items.flatMap collectEquatable
  | _ => []

partial def pattern (tables : Tables) : Sexp → Reading Pattern
  | .atom "_" => .ok .wildcard
  | .atom name =>
    match negative? name with
    | some value => .ok (.integer value)
    | none =>
      if negativeFloat name then unsupported "floats"
      else if tables.isConstructor name then .ok (.constructor name [])
      else if name.startsWith "%" then malformed s!"`{name}` is not a pattern"
      else .ok (.variable name)
  | .integer value => .ok (.integer value)
  | .text value => .ok (.text value)
  | .float _ => unsupported "floats"
  | .group [.atom "%as", .atom name, inner] => do .ok (.as name (← pattern tables inner))
  | .group (.atom "%or" :: _) => unsupported "or-patterns"
  | .group (.atom name :: arguments) =>
    if tables.isConstructor name then do
      .ok (.constructor name (← arguments.mapM (pattern tables)))
    else if syntaxTreeNames.contains name then unsupported "syntax trees"
    else malformed s!"`{name}` is not a constructor"
  | _ => malformed "this is not a pattern"

/-- A name, with the types its scheme's variables stand for: a constructor, a primitive or a
variable. -/
def named (tables : Tables) (name : String) (instantiation : List Ty) : Reading Term :=
  if tables.isConstructor name then .ok (.constructor name instantiation)
  else if name.startsWith "%" then
    match primitiveScheme name with
    | some _ =>
      if name == "%equal" || name == "%compare" then do
        let _ ← instantiation.mapM (admitsEquality name)
        .ok (.primitive name instantiation)
      else .ok (.primitive name instantiation)
    | none =>
      if name.startsWith "%float." then unsupported "floats"
      else if syntaxTreeNames.contains name then unsupported "syntax trees"
      else malformed s!"`{name}` is not a primitive the model knows"
  else do
    let flags := ((tables.equatable.find? (·.1 == name)).map (·.2)).getD []
    let _ ← (flags.zip instantiation).mapM fun (equatable, chosen) =>
      if equatable then admitsEquality name chosen else .ok ()
    .ok (.variable name instantiation)

mutual
  partial def term (tables : Tables) : Sexp → Reading Term
    | .integer value => .ok (.integer value)
    | .text value => .ok (.text value)
    | .float _ => unsupported "floats"
    | .atom name =>
      match negative? name with
      | some value => .ok (.integer value)
      | none => if negativeFloat name then unsupported "floats" else named tables name []
    | .group [] => malformed "an empty group has no value"
    | .group (.atom "%at" :: head :: types) => do
      let instantiation ← types.mapM (type tables)
      match head with
      | .atom name => named tables name instantiation
      | .group (.atom "%field" :: .group (.atom "%module" :: _) :: _) => unsupported "modules"
      | _ => malformed "`%at` names what it instantiates"
    | .group (.atom "%lambda" :: .group parameters :: result :: clauses) => do
      .ok (.lambda (← parameters.mapM (type tables)) (← type tables result)
        (← clauses.mapM (clause tables)))
    | .group [.atom "%let", .group bindings, body] => do
      .ok (.block (← bindings.mapM (binding tables)) (← term tables body))
    | .group (.atom "%record" :: fields) => do .ok (.record (← fields.mapM (field tables)))
    | .group [.atom "%field", record, .atom label] => do .ok (.field (← term tables record) label)
    | .group (.atom "%update" :: record :: fields) => do
      .ok (.update (← term tables record) (← fields.mapM (field tables)))
    | .group [.atom "%delay", inner] => do .ok (.delay (← term tables inner))
    | .group [.atom "%force", inner] => do .ok (.force (← term tables inner))
    | .group (.atom "%module" :: _) => unsupported "modules"
    | .group (.atom "%quote" :: _) => unsupported "syntax trees"
    | .group [_] => malformed "an application needs arguments"
    | .group (function :: arguments) => do
      .ok (.apply (← term tables function) (← arguments.mapM (term tables)))

  partial def field (tables : Tables) : Sexp → Reading Field
    | .group [.atom label, value] => do .ok (.mk label (← term tables value))
    | _ => malformed "a record field is a label and a value"

  partial def clause (tables : Tables) : Sexp → Reading Clause
    | .group [.atom "%clause", .group patterns, body] => do
      .ok (.plain (← patterns.mapM (pattern tables)) (← term tables body))
    | .group [.atom "%clause", .group patterns, .group [.atom "%when", condition, guard], body] =>
      do
      .ok (.guarded (← patterns.mapM (pattern tables)) (← term tables condition)
        (← pattern tables guard) (← term tables body))
    | _ => malformed "a `%lambda` holds `%clause` forms"

  partial def definition (tables : Tables) : Sexp → Reading Definition
    | .group [.atom "%define", .atom name, written, value] => do
      .ok (.mk name (← scheme tables written) (← term tables value))
    | _ => malformed "a definition is `(%define name scheme value)`"

  partial def binding (tables : Tables) : Sexp → Reading Group
    | .group (.atom "%recursive" :: definitions) => do
      let definitions ← definitions.mapM (definition tables)
      if definitions.all fun (.mk _ _ value) => value.isLambda then .ok (.functions definitions)
      else unsupported "recursive groups with values that are not functions"
    | other => do .ok (.value (← definition tables other))
end

/-- The name of a `%data` declaration, its parameters and its constructors. -/
def dataParts : Sexp → Option (String × List Sexp × List Sexp)
  | .group (.atom "%data" :: .atom name :: .group parameters :: constructors) =>
    some (name, parameters, constructors)
  | _ => none

def dataType (tables : Tables) (name : String) (parameters constructors : List Sexp) :
    Reading DataType := do
  let parameters ← parameters.mapM fun
    | .atom parameter => .ok parameter
    | _ => malformed s!"the parameters of `{name}` are names"
  let constructors ← constructors.mapM fun
    | .atom constructor => .ok (constructor, [])
    | .group (.atom constructor :: fields) => do
      .ok (constructor, ← fields.mapM (type tables))
    | _ => malformed s!"a constructor of `{name}` is a name, or a name and field types"
  .ok { name, parameters, constructors }

def assumption (tables : Tables) : Sexp → Option (Reading (String × Scheme))
  | .group [.atom "%assume", .atom name, written] =>
    some do .ok (name, ← scheme tables written)
  | _ => none

/-- A certificate's context: its data types and the schemes it assumes; and its term. -/
def module (sexp : Sexp) : Reading (Context × Term) :=
  match sexp with
  | .group [.atom "%let", .group bindings, body] => do
    let declared := bindings.filterMap dataParts
    let tables : Tables :=
      { data := declared.map fun (name, parameters, _) => (name, parameters.length),
        constructors := declared.flatMap fun (_, _, constructors) =>
          constructors.filterMap fun
            | .atom constructor => some constructor
            | .group (.atom constructor :: _) => some constructor
            | _ => none,
        equatable := collectEquatable sexp }
    let data ← declared.mapM fun (name, parameters, constructors) =>
      dataType tables name parameters constructors
    let values ← (bindings.filterMap (assumption tables)).mapM id
    let definitions := bindings.filter fun binding =>
      (dataParts binding).isNone && (assumption tables binding).isNone
    .ok ({ data, values }, .block (← definitions.mapM (binding tables)) (← term tables body))
  | _ => malformed "a certificate is `(%let (binding ...) body)`"

/-- The names of a group's definitions. -/
def groupNames (group : Group) : String :=
  ", ".intercalate (group.bindings.map fun (name, _) => s!"`{name}`")

/-- Where a module that does not check first goes wrong: the first top-level group that does
not check, or the body. -/
def diagnose (context : Context) : List Group → Term → String
  | [], _ => "the module's body does not check"
  | group :: groups, body =>
    match checkGroups context [group] with
    | some inner => diagnose inner groups body
    | none => s!"the definitions of {groupNames group} do not check"

/-- What checking a certificate found. -/
inductive Outcome where
  /-- The module checks and its body has this type -/
  | checked (type : Ty)
  /-- The module uses something outside the typed core -/
  | skipped (reason : String)
  /-- The module is ill typed -/
  | failed (message : String)
  /-- The text is not a certificate -/
  | malformed (message : String)
  deriving Repr, Inhabited

/-- Reads a certificate and type checks it.  Its data types must be well formed, with fields that
mention only their type's parameters, since type safety assumes it. -/
def check (text : String) : Outcome :=
  match Sexp.read text with
  | .error message => .malformed message
  | .ok sexp =>
    match module sexp with
    | .error (.malformed message) => .malformed message
    | .error (.unsupported reason) => .skipped reason
    | .error (.illTyped message) => .failed message
    | .ok (context, term) =>
      match context.data.find? (!·.wellFormed) with
      | some type =>
        .failed s!"a field of the data type `{type.name}` mentions a type variable that is not \
          one of its parameters"
      | none =>
      match infer context term with
      | some type => .checked type
      | none =>
        match term with
        | .block groups body => .failed (diagnose context groups body)
        | _ => .failed "the module does not check"

/-- Whether a certificate checks. -/
def checks (text : String) : Bool :=
  match check text with
  | .checked _ => true
  | _ => false

/-- Whether a certificate is skipped as outside the core. -/
def skips (text : String) : Bool :=
  match check text with
  | .skipped _ => true
  | _ => false

/-- Whether a certificate is found ill typed. -/
def fails (text : String) : Bool :=
  match check text with
  | .failed _ => true
  | _ => false

-- A polymorphic identity, used at two types, and a recursive function on lists
#guard checks "(%let ((%data %list (a) (%cons a (%list a)) %nil)
  (%define identity (%forall (b) (%arrow b b)) (%lambda (b) b (%clause (x) x)))
  (%recursive (%define length (%forall (c) (%arrow (%list c) %integer))
    (%lambda ((%list c)) %integer (%clause (%nil) 0)
      (%clause ((%cons _ rest)) (%integer.add 1 ((%at length c) rest)))))))
  (%record (one ((%at identity %integer) 1)) (two ((%at identity %string) \"two\"))
    (size ((%at length %integer) ((%at %cons %integer) 1 (%at %nil %integer))))))"

-- A use at the wrong instantiation does not check
#guard fails "(%let ((%define identity (%forall (b) (%arrow b b)) (%lambda (b) b (%clause (x) x))))
  ((%at identity %string) 1))"

-- An equality type variable cannot stand for a function type
#guard fails "(%let ((%assume same (%forall ((%equatable a)) (%arrow a (%arrow a %integer)))))
  ((%at same (%arrow %integer %integer)) (%lambda (%integer) %integer (%clause (x) x))
    (%lambda (%integer) %integer (%clause (x) x))))"

-- A data type whose field mentions a variable that is not a parameter is not well formed
#guard fails "(%let ((%data Box () (Box a))) (%at Box))"

-- A definition cannot generalize a type variable that its context fixes: inside a function
-- whose parameter has the type `a`, a value equal to the parameter has the type `a` only
#guard fails "(%let ((%define f (%forall (a) (%arrow a %integer))
  (%lambda (a) %integer (%clause (x)
    (%let ((%define y (%forall (a) a) x)) (%integer.add (%at y %integer) 1))))))
  (%at f %string))"

-- Comparing data types, or-patterns and open records are outside the core
#guard skips "(%let ((%data Unit () Unit)) ((%at %equal Unit) Unit Unit))"
#guard skips "(%let () (%lambda (%integer) %integer (%clause ((%or 1 2)) 0)))"
#guard skips "(%let () (%lambda ((%record (x %integer) r)) %integer (%clause (p) (%field p x))))"

end Model.Typed.Certificate
