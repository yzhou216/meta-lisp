/-
SPDX-FileCopyrightText: 2026 Yiyu Zhou <yiyu@yiyuzhou.io>

SPDX-License-Identifier: GPL-3.0-or-later
-/

import Model.Sexp
import Model.Typed.Erase
import Model.Typed.Quotation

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
  and the assumptions its values.  A field of an earlier module's record is assumed like a
  value, and a module's record used as a value is a record of such fields.
- A binding is `(%define name scheme value)`, a group of one value, or
  `(%recursive (%define name scheme value) ...)`, a group of functions.
- A scheme is a type or `(%forall (variable ...) type)`, where `(%equatable variable)` marks a
  variable whose instances must admit equality.  The checker enforces the marks: a use must
  instantiate a marked variable at a type that admits equality, and a definition may compare
  values of a type variable only when its scheme marks the variable.
- A lambda is `(%lambda (parameter-type ...) result-type clause ...)`, a clause is
  `(%clause (pattern ...) [(%when condition pattern)] body)`, and `(%at name type ...)` is a
  use of a variable, constructor or primitive with its instantiation.
- Types are `%integer`, `%float`, `%string`, `(%arrow a b)`, `(%lazy a)`,
  `(%record (label type) ...)`, a declared data type by name, or a type variable.  A record type
  may end in a type variable, its row variable, as `(%record (label type) ... rest)`.  An
  instantiation gives a row variable the row it stands for as a record type, closed or ending in
  a row variable of its own, or as a type variable, and substitution merges the row's fields
  into the record's.

The kernel's syntax trees are the data type `%tree`, whose constructors `%name`,
`%integerLiteral`, `%floatLiteral`, `%textLiteral` and `%group` take a string, an integer, a
float, a string and a list of trees.  The reader declares it, and lists, when the certificate
does not.  A certificate declares only the constructors that its module uses, so the reader adds
the kernel's constructors that a declaration of one of these types leaves out.

Floats are a type of the core, as integers and strings are.  A float literal, which the
certificate writes as the shortest decimal that reads back to it, with a `-` in front when it is
negative, is read as the float it denotes, in a term, a pattern or a quotation's template, and
the float primitives are primitives of the core.

A quotation `(%quote "template" splice ...)`, whose template the certificate writes as a string,
is read as the term of `Model.Typed.Quotation` that builds the template's tree from its splices'
trees, and the checker checks it as it checks any term.  The model's trees leave out the hygiene
scopes that the interpreter's trees carry, so `%introduce`, which gives a tree the scopes of a
macro call, is read as the function that gives its tree as it is.  `%render`, which writes a
tree as standard-surface text, and `%location`, which gives the place in the source where a
tree starts, are opaque, functions of their types that abort, and so are `%isBound`,
`%isConstructor` and `%sameBinding`, which answer from the scope at a macro call.
A template that holds a block of bindings, which the certificate shows only by its position in the
source, stays outside the core.

A module's body, the record of what it exports, uses its polymorphic values at type variables
that no scheme generalizes.  The module is checked where these variables admit equality, as a
scheme over them would mark those that a comparison needs.

Whether a data type admits equality is not printed; the reader computes it from the declared
constructors as Standard ML does, as the greatest set of data types whose fields admit equality
when the types of the set and the parameters do, and the checker checks the result.

Every name in the output is bound once, so names need no scope rules beyond shadowing.

The typed core lacks some of the language.  A certificate that uses quotations of blocks of
bindings, or-patterns whose alternatives bind names, or recursive groups with values that are
not functions is reported as outside the core with the reason, and never as checked.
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

/-- What the reader needs to know while it reads: the data types with their arities, and the
constructor names. -/
structure Tables where
  data : List (String × Nat)
  constructors : List String
  deriving Inhabited

def Tables.isData (tables : Tables) (name : String) : Bool :=
  tables.data.any (·.1 == name)

def Tables.isConstructor (tables : Tables) (name : String) : Bool :=
  tables.constructors.contains name

/-- The kernel's data types that a certificate may use without declaring them: lists and syntax
trees. -/
def builtinData : List DataType :=
  [{ name := "%list", parameters := ["a"],
     constructors := [("%nil", []), ("%cons", [.variable "a", .data "%list" (.ofList [.variable "a"])])] },
   { name := "%tree", parameters := [],
     constructors := [("%name", [.string]), ("%integerLiteral", [.integer]),
       ("%floatLiteral", [.float]), ("%textLiteral", [.string]), ("%group", [treesType])] }]

/-- A declared data type with the constructors of the kernel's data type of its name that it
leaves out, their fields written with the declaration's parameters.  A certificate declares
only the constructors that its module uses, and a quotation builds lists with both of the
kernel's. -/
def withKernelConstructors (type : DataType) : DataType :=
  match builtinData.find? (·.name == type.name) with
  | some kernel =>
    if kernel.parameters.length = type.parameters.length then
      let substitution := kernel.parameters.zip (type.parameters.map .variable)
      let missing := kernel.constructors.filter fun (name, _) =>
        !type.constructors.any (·.1 == name)
      { type with constructors := type.constructors ++
          missing.map fun (name, fields) => (name, fields.map (·.substitute substitution)) }
    else type
  | none => type

/-- An integer written as a name, as a negative literal is. -/
def negative? (name : String) : Option Int :=
  if name.startsWith "-" && name.length > 1 && (name.drop 1).all Char.isDigit then
    name.toInt?
  else
    none

/-- Whether a name is a negative float literal. -/
def negativeFloat (name : String) : Bool :=
  name.startsWith "-" && (negative? name).isNone && ((name.drop 1).front).isDigit

/-- The float that a literal denotes. -/
def floatValue (spelling : String) : Reading Float :=
  match Model.Floats.ofLiteral spelling with
  | some value => .ok value
  | none => malformed s!"`{spelling}` is not a float literal"

/-- The types of a record's fields, from `(label type)` pairs, and the name of its row variable
when it ends in one. -/
def recordParts : List Sexp → Reading (List (String × Sexp) × Option String)
  | [] => .ok ([], none)
  | [.atom rest] => .ok ([], some rest)
  | .group [.atom label, type] :: more => do
    let (pairs, rest) ← recordParts more
    .ok ((label, type) :: pairs, rest)
  | _ :: _ =>
    malformed "a record type holds `(label type)` pairs, and may end in its row variable"

partial def type (tables : Tables) : Sexp → Reading Ty
  | .atom "%integer" => .ok .integer
  | .atom "%float" => .ok .float
  | .atom "%string" => .ok .string
  | .atom name =>
    match tables.data.find? (·.1 == name) with
    | some (_, 0) => .ok (.data name .nil)
    | some (_, arity) => malformed s!"the data type `{name}` takes {arity} arguments"
    | none => .ok (.variable name)
  | .group [.atom "%arrow", parameter, result] => do
    .ok (.arrow (← type tables parameter) (← type tables result))
  | .group [.atom "%lazy", inner] => do .ok (.lazy (← type tables inner))
  | .group (.atom "%record" :: fields) => do
    let (pairs, rest) ← recordParts fields
    let types ← pairs.mapM fun (label, field) => do .ok (label, ← type tables field)
    if !distinctLabels types then malformed "a record type has a label twice"
    else
      match rest with
      | none => .ok (.record (.ofList (sortFields types)))
      | some rest =>
        if tables.isData rest || rest.startsWith "%" then
          malformed s!"the rest of a record type is a row variable, not `{rest}`"
        else .ok (.openRecord (.ofList (sortFields types)) rest)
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
    .ok { variables := variables.map (·.1), body := ← type tables body,
          equatable := variables.map (·.2) }
  | other => do .ok (.mono (← type tables other))

/-- Whether a pattern binds no names. -/
partial def Pattern.bindsNothing : Pattern → Bool
  | .wildcard | .integer _ | .float _ | .text _ => true
  | .variable _ | .as .. => false
  | .constructor _ arguments => arguments.all Pattern.bindsNothing
  | .or alternatives => alternatives.all Pattern.bindsNothing

partial def pattern (tables : Tables) : Sexp → Reading Pattern
  | .atom "_" => .ok .wildcard
  | .atom name =>
    match negative? name with
    | some value => .ok (.integer value)
    | none =>
      if negativeFloat name then do .ok (.float (← floatValue name))
      else if tables.isConstructor name then .ok (.constructor name [])
      else if name.startsWith "%" then malformed s!"`{name}` is not a pattern"
      else .ok (.variable name)
  | .integer value => .ok (.integer value)
  | .text value => .ok (.text value)
  | .float spelling => do .ok (.float (← floatValue spelling))
  | .group [.atom "%as", .atom name, inner] => do .ok (.as name (← pattern tables inner))
  | .group (.atom "%or" :: alternatives) => do
    let alternatives ← alternatives.mapM (pattern tables)
    if alternatives.all Pattern.bindsNothing then .ok (.or alternatives)
    else unsupported "or-patterns whose alternatives bind names"
  | .group (.atom name :: arguments) =>
    if tables.isConstructor name then do
      .ok (.constructor name (← arguments.mapM (pattern tables)))
    else malformed s!"`{name}` is not a constructor"
  | _ => malformed "this is not a pattern"

/-- A primitive that the model does not compute as an opaque function of its type. -/
def opaquePrimitive (name : String) (parameters : List Ty) (result : Ty) : Term :=
  .lambda parameters result [.plain (parameters.map fun _ => .wildcard) (uncomputed s!"`{name}`" result)]

/-- `%introduce`, which gives a tree the scopes of the macro call that its first argument
describes.  The model's trees have no scopes, so it gives its tree as it is. -/
def introduce : Term :=
  .lambda [treeType, treeType] treeType [.plain [.wildcard, .variable "tree"] (.variable "tree" [])]

/-- The primitives on syntax trees: `%introduce`, and `%render` and `%location`, which the
model does not compute, since its trees hold no places in the source, and `%isBound`,
`%isConstructor` and `%sameBinding`, which answer from the scope at a macro call, which the model
does not have. -/
def treePrimitive : String → Option Term
  | "%introduce" => some introduce
  | "%render" => some (opaquePrimitive "%render" [treeType] .string)
  | "%location" => some (opaquePrimitive "%location" [treeType] .string)
  | "%isBound" => some (opaquePrimitive "%isBound" [treeType, treeType] .integer)
  | "%isConstructor" => some (opaquePrimitive "%isConstructor" [treeType, treeType] .integer)
  | "%sameBinding" =>
    some (opaquePrimitive "%sameBinding" [treeType, treeType, treeType] .integer)
  | _ => none

mutual
  /-- The template of a quotation with `count` splices, from the tree that its string holds.  A
  placeholder `(%splice n)` refers to the splice at position `n`, and `(%spliceList n)` among
  the items of a group to the list that the splice at position `n` gives; one without such a
  splice stays in the tree, as in the interpreter.  A block of bindings, which the string shows
  only by its position in the source, is outside the core. -/
  partial def template (count : Nat) : Sexp → Reading Template
    | .atom spelling => .ok (.name spelling)
    | .integer value => .ok (.integer value)
    | .float spelling => do .ok (.float (← floatValue spelling))
    | .text value => .ok (.text value)
    | .group [.atom "%splice", .integer index] =>
      if index < count then .ok (.splice index.toNat)
      else .ok (.group [.one (.name "%splice"), .one (.integer index)])
    | .group (.atom "%block" :: _) => unsupported "quotations of blocks of bindings"
    | .group items => do .ok (.group (← items.mapM (templateItem count)))

  /-- An item of a group in a template. -/
  partial def templateItem (count : Nat) : Sexp → Reading Item
    | .group [.atom "%spliceList", .integer index] =>
      if index < count then .ok (.spliced index.toNat)
      else .ok (.one (.group [.one (.name "%spliceList"), .one (.integer index)]))
    | item => do .ok (.one (← template count item))
end

/-- A name, with the types its scheme's variables stand for: a constructor, a primitive or a
variable. -/
def named (tables : Tables) (name : String) (instantiation : List Ty) : Reading Term :=
  if tables.isConstructor name then .ok (.constructor name instantiation)
  else if name.startsWith "%" then
    match primitiveScheme name with
    | some _ => .ok (.primitive name instantiation)
    | none =>
      match treePrimitive name with
      | some primitive =>
        if instantiation.isEmpty then .ok primitive
        else malformed s!"`{name}` is not polymorphic"
      | none => malformed s!"`{name}` is not a primitive the model knows"
  else .ok (.variable name instantiation)

mutual
  partial def term (tables : Tables) : Sexp → Reading Term
    | .integer value => .ok (.integer value)
    | .text value => .ok (.text value)
    | .float spelling => do .ok (.float (← floatValue spelling))
    | .atom name =>
      match negative? name with
      | some value => .ok (.integer value)
      | none =>
        if negativeFloat name then do .ok (.float (← floatValue name)) else named tables name []
    | .group [] => malformed "an empty group has no value"
    | .group (.atom "%at" :: head :: types) => do
      let instantiation ← types.mapM (type tables)
      match head with
      | .atom name => named tables name instantiation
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
    | .group (.atom "%quote" :: .text text :: splices) => do
      let tree ← match Sexp.read text with
        | .ok tree => .ok tree
        | .error message => malformed s!"the template of a quotation is not a tree: {message}"
      let template ← template splices.length tree
      .ok (quotation template (template.spliceTypes splices.length) (← splices.mapM (term tables)))
    | .group (.atom "%quote" :: _) =>
      malformed "a quotation is `(%quote template splice ...)`, with its template as a string"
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

/-- The data types with the equality flags that Standard ML gives them: starting from all of
them, each round keeps the data types whose fields admit equality when the parameters and the
data types kept so far do, until no round removes one.  Each round that changes anything
removes a data type, so as many rounds as there are data types suffice. -/
def withEquality (data : List DataType) : List DataType :=
  let round (current : List DataType) : List DataType :=
    current.map fun type =>
      { type with equality := type.equality && DataType.equalityWellFormed current type }
  (List.range data.length).foldl (fun current _ => round current)
    (data.map fun type => { type with equality := true })

/-- A certificate's context: its data types and the schemes it assumes; and its term. -/
def module (sexp : Sexp) : Reading (Context × Term) :=
  match sexp with
  | .group [.atom "%let", .group bindings, body] => do
    let declared := bindings.filterMap dataParts
    let builtins := builtinData.filter fun type =>
      !declared.any fun (name, _, _) => name == type.name
    let arities : Tables :=
      { data := declared.map (fun (name, parameters, _) => (name, parameters.length)) ++
          builtins.map fun type => (type.name, type.parameters.length),
        constructors := [] }
    let data ← declared.mapM fun (name, parameters, constructors) =>
      dataType arities name parameters constructors
    let data := withEquality (data.map withKernelConstructors ++ builtins)
    let tables := { arities with constructors := data.flatMap (·.constructors.map (·.1)) }
    let values ← (bindings.filterMap (assumption tables)).mapM id
    let definitions := bindings.filter fun binding =>
      (dataParts binding).isNone && (assumption tables binding).isNone
    .ok ({ data, values }, .block (← definitions.mapM (binding tables)) (← term tables body))
  | _ => malformed "a certificate is `(%let (binding ...) body)`"

mutual
  /-- Every type written in a term: instantiations, the types of lambdas, and schemes. -/
  partial def termTypes : Term → List Ty
    | .variable _ types | .constructor _ types | .primitive _ types => types
    | .integer _ | .float _ | .text _ => []
    | .lambda parameters result clauses => parameters ++ result :: clauses.flatMap clauseTypes
    | .apply function arguments => termTypes function ++ arguments.flatMap termTypes
    | .block groups body => groups.flatMap groupTypes ++ termTypes body
    | .record fields => fields.flatMap fieldTypes
    | .field record _ => termTypes record
    | .update record fields => termTypes record ++ fields.flatMap fieldTypes
    | .delay inner | .force inner => termTypes inner

  partial def clauseTypes : Clause → List Ty
    | .plain _ body => termTypes body
    | .guarded _ condition _ body => termTypes condition ++ termTypes body

  partial def fieldTypes : Field → List Ty
    | .mk _ value => termTypes value

  partial def groupTypes : Group → List Ty
    | .functions definitions =>
      definitions.flatMap fun (.mk _ scheme value) => scheme.body :: termTypes value
    | .value (.mk _ scheme value) => scheme.body :: termTypes value
end

mutual
  /-- The type variables that the schemes of a term's definitions generalize. -/
  partial def termGeneralized : Term → List String
    | .lambda _ _ clauses => clauses.flatMap clauseGeneralized
    | .apply function arguments => termGeneralized function ++ arguments.flatMap termGeneralized
    | .block groups body => groups.flatMap groupGeneralized ++ termGeneralized body
    | .record fields => fields.flatMap fun (.mk _ value) => termGeneralized value
    | .field record _ => termGeneralized record
    | .update record fields =>
      termGeneralized record ++ fields.flatMap fun (.mk _ value) => termGeneralized value
    | .delay inner | .force inner => termGeneralized inner
    | _ => []

  partial def clauseGeneralized : Clause → List String
    | .plain _ body => termGeneralized body
    | .guarded _ condition _ body => termGeneralized condition ++ termGeneralized body

  partial def groupGeneralized : Group → List String
    | .functions definitions =>
      definitions.flatMap fun (.mk _ scheme value) => scheme.variables ++ termGeneralized value
    | .value (.mk _ scheme value) => scheme.variables ++ termGeneralized value
end

/-- The type variables of a module that no scheme generalizes, which admit equality where the
module is checked. -/
def moduleVariables (term : Term) : List String :=
  let generalized := termGeneralized term
  (((termTypes term).flatMap Ty.freeVariables).filter (· ∉ generalized)).eraseDups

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

/-- Reads a certificate and type checks it.  Its data types must be well formed, since type
safety assumes it: fields mention only their type's parameters, no two data types share a name,
and the fields of a data type that admits equality admit it. -/
def check (text : String) : Outcome :=
  match Sexp.read text with
  | .error message => .malformed message
  | .ok sexp =>
    match module sexp with
    | .error (.malformed message) => .malformed message
    | .error (.unsupported reason) => .skipped reason
    | .error (.illTyped message) => .failed message
    | .ok (context, term) =>
      let context := { context with equatable := moduleVariables term }
      match context.data.find? (!·.wellFormed) with
      | some type =>
        .failed s!"a field of the data type `{type.name}` mentions a type variable that is not \
          one of its parameters"
      | none =>
      if !dataWellFormed context.data then
        .failed "the data types share a name or do not admit equality as declared"
      else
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

/-- Whether a text is not a certificate. -/
def notCertificate (text : String) : Bool :=
  match check text with
  | .malformed _ => true
  | _ => false

/-- Whether the context that a certificate is read into gives the kernel's tree and list
constructors their kernel types, as `HasType.quotation` needs. -/
def declaresTrees (text : String) : Bool :=
  match Sexp.read text with
  | .ok sexp =>
    match module sexp with
    | .ok (context, _) => context.hasTrees
    | .error _ => false
  | .error _ => false

/-- What a certificate's module computes when its erasure runs in the untyped evaluator, as the
interpreter shows a value, or how it ends without one. -/
def evaluate (text : String) : String :=
  match Sexp.read text with
  | .error message => s!"not read: {message}"
  | .ok sexp =>
    match module sexp with
    | .error _ => "not read"
    | .ok (context, term) =>
      match Model.eval Model.fuel [] (term.erase context.data) with
      | .ok value => Model.display value
      | .error (.abort message) => s!"aborted: {message}"
      | .error (.stuck message) => s!"stuck: {message}"
      | .error .outOfFuel => "out of fuel"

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

-- A comparison of a data type whose fields admit equality, at an instance that admits it
#guard checks "(%let ((%data Option (a) None (Some a)))
  ((%at %equal (Option %integer)) ((%at Some %integer) 1) (%at None %integer)))"

-- A record of integers and strings admits equality
#guard checks "(%let () ((%at %compare (%record (x %integer) (y %string)))
  (%record (x 1) (y \"one\")) (%record (y \"two\") (x 2))))"

-- A recursive data type admits equality through itself
#guard checks "(%let ((%data %list (a) (%cons a (%list a)) %nil))
  ((%at %equal (%list %string)) (%at %nil %string) (%at %nil %string)))"

-- A comparison at a function type does not check
#guard fails "(%let () ((%at %equal (%arrow %integer %integer))
  (%lambda (%integer) %integer (%clause (x) x)) (%lambda (%integer) %integer (%clause (x) x))))"

-- Nor does one at a lazy type, or at a data type with a function field
#guard fails "(%let () (%lambda ((%lazy %integer)) %integer
  (%clause (x) ((%at %equal (%lazy %integer)) x x))))"
#guard fails "(%let ((%data Box () (Box (%arrow %integer %integer))))
  (%lambda (Box) %integer (%clause (x) ((%at %equal Box) x x))))"

-- A data type with a function field is fine as long as nothing compares it, however many data
-- types the module declares
#guard checks "(%let ((%data Wrapped () (Wrapped (%arrow %integer %integer)))) 0)"
#guard checks "(%let ((%data Wrapped () (Wrapped (%arrow %integer %integer)))
  (%data Pair () (Pair %integer %integer))) 0)"

-- A data type admits equality only at arguments that do
#guard fails "(%let ((%data Option (a) None (Some a)))
  (%lambda ((Option (%arrow %integer %integer))) %integer
    (%clause (x) ((%at %equal (Option (%arrow %integer %integer))) x x))))"

-- A definition may compare values of a type variable that its scheme marks, and its uses must
-- instantiate the variable at a type that admits equality
#guard checks "(%let ((%define same (%forall ((%equatable a)) (%arrow a (%arrow a %integer)))
    (%lambda (a a) %integer (%clause (x y) ((%at %equal a) x y)))))
  ((%at same %string) \"x\" \"y\"))"
#guard fails "(%let ((%define same (%forall ((%equatable a)) (%arrow a (%arrow a %integer)))
    (%lambda (a a) %integer (%clause (x y) ((%at %equal a) x y)))))
  ((%at same (%arrow %integer %integer)) (%lambda (%integer) %integer (%clause (x) x))
    (%lambda (%integer) %integer (%clause (x) x))))"

-- A type variable that the scheme does not mark cannot be compared
#guard fails "(%let ((%define same (%forall (a) (%arrow a (%arrow a %integer)))
    (%lambda (a a) %integer (%clause (x y) ((%at %equal a) x y)))))
  ((%at same %string) \"x\" \"y\"))"

-- Or-patterns whose alternatives bind names are outside the core
#guard skips "(%let () (%lambda (%integer) %integer (%clause ((%or x 2)) 0)))"

-- An or-pattern that binds nothing is in the core
#guard checks "(%let () (%lambda (%integer) %integer (%clause ((%or 1 2)) 0) (%clause (_) 1)))"

-- A module's body may use an equatable value at a type variable that no scheme generalizes
#guard checks "(%let ((%assume same (%forall ((%equatable a)) (%arrow a (%arrow a %integer)))))
  (%record (same (%at same b))))"

-- Syntax trees are a data type of the kernel
#guard checks "(%let () ((%at %equal %tree) (%name \"x\") (%integerLiteral 1)))"

-- A quotation is a tree when its splices are, as a macro builds one
#guard checks "(%let () (%lambda (%tree %tree) %tree
  (%clause (first second) (%quote \"(if_then_else_ (%splice 0) (%splice 0) (%splice 1))\"
    first second))))"

-- A template holds names, integers, strings and groups, and may have no splices
#guard checks "(%let () (%quote \"(f x 1 \\\"text\\\" (g))\"))"

-- A splice that is not a tree does not check, even one that no placeholder refers to
#guard fails "(%let () (%quote \"(f (%splice 0))\" 1))"
#guard fails "(%let () (%quote \"x\" \"text\"))"

-- A quotation is a tree and nothing else
#guard fails "(%let () (%integer.add (%quote \"x\") 1))"

-- A placeholder without a splice of its position stays in the tree, as in the interpreter
#guard checks "(%let () (%quote \"(%splice 1)\" (%name \"x\")))"

-- A template holding a block of bindings is outside the core, and one that is not a tree, or
-- not a string, is not a certificate
#guard skips "(%let () (%quote \"(f (%block at 12))\"))"
#guard notCertificate "(%let () (%quote \"(f\"))"
#guard notCertificate "(%let () (%quote (f x)))"

-- A quotation builds lists with both of the kernel's constructors, whichever the certificate
-- declares, and the reader gives the tree and list constructors their kernel types
#guard checks "(%let ((%data %list (b) %nil)) (%quote \"(f x)\"))"
#guard checks "(%let ((%data %list (b) (%cons b (%list b))))
  (%record (empty (%at %nil %integer)) (tree (%quote \"(f x)\"))))"
#guard declaresTrees "(%let () 0)"
#guard declaresTrees "(%let ((%data %list (b) %nil)) 0)"
#guard declaresTrees "(%let ((%data %list (b) (%cons b (%list b)))) 0)"

-- A certificate that declares a tree constructor with other fields has no quotations
#guard !declaresTrees "(%let ((%data %tree () (%name %integer))) 0)"
#guard fails "(%let ((%data %tree () (%name %integer))) (%quote \"x\"))"

-- The primitives on trees check at their types
#guard checks "(%let () (%string.append (%render (%introduce (%name \"context\") (%name \"it\")))
  \"!\"))"
#guard fails "(%let () (%render \"text\"))"
#guard fails "(%let () (%introduce (%name \"context\") \"it\"))"
#guard fails "(%let () (%integer.add (%render (%name \"x\")) 1))"
#guard checks "(%let () (%string.append (%location (%name \"x\")) \"!\"))"
#guard fails "(%let () (%location \"text\"))"
#guard checks "(%let () (%integer.add (%sameBinding (%name \"c\") (%name \"x\") (%name \"y\"))
  (%isBound (%name \"c\") (%name \"x\"))))"
#guard fails "(%let () (%isConstructor (%name \"c\") \"x\"))"

-- A splice of a list of trees checks against the type of lists of trees, and only that
#guard checks "(%let () (%quote \"(f (%spliceList 0) x)\" ((%at %cons %tree) (%name \"a\") (%at %nil %tree))))"
#guard fails "(%let () (%quote \"(f (%spliceList 0))\" (%name \"a\")))"
#guard fails "(%let () (%quote \"(f (%splice 0))\" ((%at %cons %tree) (%name \"a\") (%at %nil %tree))))"
#guard evaluate "(%let () (%quote \"(f (%spliceList 0))\" (%at %nil %tree)))" ==
  "aborted: the model does not compute the splice of a list of trees"

-- A quotation's erasure builds the tree with the splice's tree in place of its placeholder,
-- `%introduce` gives its tree as it is, since the model keeps no scopes, and `%render` aborts
#guard evaluate "(%let () (%quote \"(f (%splice 0) 1 \\\"text\\\")\"
  (%introduce (%name \"context\") (%name \"x\"))))" ==
  "%group [%name \"f\", %name \"x\", %integerLiteral 1, %textLiteral \"text\"]"
#guard evaluate "(%let () (%render (%name \"x\")))" ==
  "aborted: the model does not compute `%render`"

-- Floats are values: literals, negative ones among them, and primitives check at their types,
-- and the erasure computes with them
#guard checks "(%let ((%define half (%arrow %float %float)
    (%lambda (%float) %float (%clause (x) (%float.divide x 2.0)))))
  (%float.truncate (half -3.5)))"
#guard evaluate "(%let ((%define half (%arrow %float %float)
    (%lambda (%float) %float (%clause (x) (%float.divide x 2.0)))))
  (%float.truncate (half -3.5)))" == "-1"
#guard fails "(%let () (%float.add 1.0 1))"
#guard fails "(%let () (%float.toString 1))"
#guard evaluate "(%let () (%float.truncate (%float.divide 1.0 0.0)))" ==
  "aborted: inf has no integer part"

-- A float pattern matches a float, the same one in the total order, so not negative zero
#guard checks "(%let () (%lambda (%float) %integer (%clause (1.5) 0) (%clause (-2.5) 1)
  (%clause (_) 2)))"
#guard fails "(%let () (%lambda (%integer) %integer (%clause (1.5) 0) (%clause (_) 1)))"
#guard evaluate "(%let () ((%lambda (%float) %integer (%clause (0.0) 0) (%clause (_) 1))
  (%float.multiply 0.0 -1.0)))" == "1"

-- Floats admit equality, alone and in records
#guard checks "(%let () ((%at %compare (%record (x %float) (y %string)))
  (%record (x 1.5) (y \"a\")) (%record (x 2.5) (y \"b\"))))"

-- A quotation's float literal is the float of a `%floatLiteral` tree
#guard evaluate "(%let () (%quote \"(f 2.5)\"))" == "%group [%name \"f\", %floatLiteral 2.5]"

-- A function on records with a row variable takes any record with the fields it names: the
-- instantiation gives the row the variable stands for, closed, open or a type variable
#guard checks "(%let ((%define getX (%forall (r) (%arrow (%record (x %integer) r) %integer))
    (%lambda ((%record (x %integer) r)) %integer (%clause (p) (%field p x)))))
  (%record (alone ((%at getX (%record)) (%record (x 1))))
    (more ((%at getX (%record (y %string) (a %integer))) (%record (y \"y\") (x 2) (a 3))))
    (open (%at getX (%record (z %integer) s)))
    (renamed (%at getX t))))"

-- An update through a row variable keeps the row, and the record it gives has every field
#guard checks "(%let ((%define bump (%forall (r) (%arrow (%record (x %integer) r)
      (%record (x %integer) r)))
    (%lambda ((%record (x %integer) r)) (%record (x %integer) r)
      (%clause (p) (%update p (x (%integer.add (%field p x) 1)))))))
  (%field ((%at bump (%record (y %string))) (%record (x 1) (y \"y\"))) y))"

-- A row variable's row extends a row variable of the scheme around it
#guard checks "(%let ((%define getX (%forall (r) (%arrow (%record (x %integer) r) %integer))
    (%lambda ((%record (x %integer) r)) %integer (%clause (p) (%field p x))))
  (%define twice (%forall (s) (%arrow (%record (x %integer) (y %integer) s) %integer))
    (%lambda ((%record (y %integer) (x %integer) s)) %integer
      (%clause (p) (%integer.add ((%at getX (%record (y %integer) s)) p) (%field p y))))))
  ((%at twice (%record)) (%record (x 1) (y 2))))"

-- A field that the type does not name cannot be read or updated through the row variable
#guard fails "(%let () (%lambda ((%record (x %integer) r)) %integer (%clause (p) (%field p y))))"
#guard fails "(%let () (%lambda ((%record (x %integer) r)) (%record (x %integer) r)
  (%clause (p) (%update p (y 1)))))"
#guard fails "(%let () (%lambda ((%record (x %integer) r)) (%record (x %integer) r)
  (%clause (p) (%update p (x \"one\")))))"

-- A row cannot change the type of a field that the record names: the record's own field wins,
-- so this instance still takes a record whose field is an integer
#guard fails "(%let ((%define getX (%forall (r) (%arrow (%record (x %integer) r) %integer))
    (%lambda ((%record (x %integer) r)) %integer (%clause (p) (%field p x)))))
  ((%at getX (%record (x %string))) (%record (x \"one\"))))"

-- A record is built with each label once, and a record type names each label once
#guard fails "(%let () (%record (x 1) (x 2)))"
#guard notCertificate "(%let () (%lambda ((%record (x %integer) (x %string) r)) %integer
  (%clause (p) 0)))"

-- A record with a row variable admits equality when its row variable does, which a scheme
-- marks, and a use must then give the variable a row whose fields admit equality
#guard checks "(%let ((%define same (%forall ((%equatable r))
      (%arrow (%record (x %integer) r) (%arrow (%record (x %integer) r) %integer)))
    (%lambda ((%record (x %integer) r) (%record (x %integer) r)) %integer
      (%clause (p q) ((%at %equal (%record (x %integer) r)) p q)))))
  ((%at same (%record (y %string))) (%record (x 1) (y \"y\")) (%record (y \"z\") (x 1))))"
#guard fails "(%let ((%define same (%forall (r)
      (%arrow (%record (x %integer) r) (%arrow (%record (x %integer) r) %integer)))
    (%lambda ((%record (x %integer) r) (%record (x %integer) r)) %integer
      (%clause (p q) ((%at %equal (%record (x %integer) r)) p q)))))
  (%at same (%record)))"
#guard fails "(%let ((%assume same (%forall ((%equatable r))
    (%arrow (%record (x %integer) r) (%arrow (%record (x %integer) r) %integer)))))
  (%at same (%record (f (%arrow %integer %integer)))))"

end Model.Typed.Certificate
