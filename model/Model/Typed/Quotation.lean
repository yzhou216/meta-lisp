/-
SPDX-FileCopyrightText: 2026 Yiyu Zhou <yiyu@yiyuzhou.io>

SPDX-License-Identifier: GPL-3.0-or-later
-/

import Model.Typed.Arity

/-!
# Quotations

`(%quote template splice ...)` evaluates its splices in order and builds the syntax tree of its
template, with each placeholder `(%splice n)` replaced by the tree that the splice at position
`n` gave, and each placeholder `(%spliceList n)` among the items of a group replaced by the trees
of the list that the splice at position `n` gave.  The model represents a syntax tree as a value of the data type `%tree`, whose
constructors `%name`, `%integerLiteral`, `%floatLiteral`, `%textLiteral` and `%group` take a
string, an integer, a float, a string and a list of trees.  The interpreter's trees also carry
the hygiene scopes of their names, which the model leaves out, so a tree of the model is the
interpreter's tree without its scopes.

A quotation is then a term of the typed core: `quotation` builds the template's tree by
constructor applications, inside a function whose parameters receive the splices' trees, so
the splices are evaluated first, in order and once each, as the interpreter evaluates them.  The
typed core needs no form of its own for quotations, the checker checks a quotation as the term
it is, and type safety covers it as it covers any other term.  `HasType.quotation` proves the
typing rule that this gives: in a context where the kernel's constructors of trees and of lists
have their kernel types, a quotation whose splices give trees has the type `%tree` when every
splice does.

Putting the trees of a list among other items needs the lists appended, which takes recursion
that a template's term does not have, so the model does not compute it: the term of such a
group aborts, as `%render` does.  The checker still checks the splice of a list against the
type of lists of trees.
-/

namespace Model.Typed

/-- The kernel's type of syntax trees. -/
def treeType : Ty := .data "%tree" .nil

/-- The kernel's type of floats, which the model treats as opaque. -/
def floatType : Ty := .data "%float" .nil

/-- The type of lists of syntax trees, which a group holds. -/
def treesType : Ty := .data "%list" (.cons treeType .nil)

/-- The term that stands for a computation the model does not perform, of the type `type`: an
abort that names it. -/
def uncomputed (what : String) (type : Ty) : Term :=
  .apply (.primitive "%abort" [type]) [.text s!"the model does not compute {what}"]

/-- A float literal as an opaque value. -/
def floatLiteral (spelling : String) : Term :=
  uncomputed s!"the float `{spelling}`" floatType

mutual
  /-- A quotation's template: the tree it builds, with placeholders for the trees that its
  splices give. -/
  inductive Template where
    | name (spelling : String)
    | integer (value : Int)
    /-- A float literal, kept as written, since the model does not compute with floats -/
    | float (spelling : String)
    | text (value : String)
    | group (items : List Item)
    /-- The place of the tree that the splice at this position gives -/
    | splice (index : Nat)

  /-- An item of a group in a template: a template, or the place of the trees of the list that
  the splice at this position gives -/
  inductive Item where
    | one (template : Template)
    | spliced (index : Nat)
end

instance : Inhabited Template := ⟨.integer 0⟩

/-- The term that puts the trees of a list before those of another, which the model does not
compute. -/
def appendTrees : Term :=
  uncomputed "the splice of a list of trees" (.arrow treesType (.arrow treesType treesType))

/-- The name that a quotation binds the tree of the splice at a position to.  It holds a space,
which no name that a certificate writes does, so it never captures a name of a splice. -/
def spliceName (index : Nat) : String :=
  s!"%splice {index}"

/-- The names of the trees of the first `count` splices. -/
def spliceNames (count : Nat) : List String :=
  (List.range count).map spliceName

mutual
  /-- The term that builds a template's tree, in which a placeholder refers to the tree of its
  splice by `spliceName`.  A float literal is opaque, so a tree that holds one aborts. -/
  def Template.term : Template → Term
    | .name spelling => .apply (.constructor "%name" []) [.text spelling]
    | .integer value => .apply (.constructor "%integerLiteral" []) [.integer value]
    | .float spelling => .apply (.constructor "%floatLiteral" []) [floatLiteral spelling]
    | .text value => .apply (.constructor "%textLiteral" []) [.text value]
    | .group items => .apply (.constructor "%group" []) [Template.list items]
    | .splice index => .variable (spliceName index) []

  /-- The term that builds the list of the trees of a group's items. -/
  def Template.list : List Item → Term
    | [] => .constructor "%nil" [treeType]
    | .one item :: items =>
      .apply (.constructor "%cons" [treeType]) [item.term, Template.list items]
    | .spliced index :: items =>
      .apply appendTrees [.variable (spliceName index) [], Template.list items]
end

mutual
  /-- The positions of the splices whose lists a template puts among the items of a group. -/
  def Template.listSplices : Template → List Nat
    | .name _ | .integer _ | .float _ | .text _ | .splice _ => []
    | .group items => Template.itemListSplices items

  def Template.itemListSplices : List Item → List Nat
    | [] => []
    | .one item :: items => item.listSplices ++ Template.itemListSplices items
    | .spliced index :: items => index :: Template.itemListSplices items
end

/-- The types of what the first `count` splices of a template give: a list of trees for a splice
whose list the template puts among the items of a group, and a tree for any other. -/
def Template.spliceTypes (template : Template) (count : Nat) : List Ty :=
  (List.range count).map fun index =>
    if template.listSplices.contains index then treesType else treeType

mutual
  /-- Whether every placeholder of a template refers to one of the first `count` splices, each
  of which gives a tree. -/
  def Template.splicesBelow (count : Nat) : Template → Bool
    | .name _ | .integer _ | .float _ | .text _ => true
    | .group items => Template.allSplicesBelow count items
    | .splice index => decide (index < count)

  def Template.allSplicesBelow (count : Nat) : List Item → Bool
    | [] => true
    | .one item :: items => item.splicesBelow count && Template.allSplicesBelow count items
    | .spliced _ :: _ => false
end

/-- A quotation: a function whose parameters, of the types `types`, receive what the splices
give, in order, and which builds the template's tree, applied to the splices.  A quotation
without splices is the term that builds its tree. -/
def quotation (template : Template) (types : List Ty) (splices : List Term) : Term :=
  match splices with
  | [] => template.term
  | _ :: _ =>
    let names := spliceNames splices.length
    .apply
      (.lambda types treeType [.plain (names.map Pattern.variable) template.term])
      splices

/-- What `Context.hasTrees` checks: the kernel's constructors of trees, and those of lists of
trees, have their kernel types. -/
structure Context.TreeConstructors (context : Context) : Prop where
  name : context.constructorFields "%name" [] = some ([.string], treeType)
  integer : context.constructorFields "%integerLiteral" [] = some ([.integer], treeType)
  float : context.constructorFields "%floatLiteral" [] = some ([floatType], treeType)
  text : context.constructorFields "%textLiteral" [] = some ([.string], treeType)
  group : context.constructorFields "%group" [] = some ([treesType], treeType)
  nil : context.constructorFields "%nil" [treeType] = some ([], treesType)
  cons : context.constructorFields "%cons" [treeType] = some ([treeType, treesType], treesType)

/-- Whether the kernel's constructors of trees, and those of lists of trees, have their kernel
types in a context, as they do where a certificate's reader declares the kernel's data types. -/
def Context.hasTrees (context : Context) : Bool :=
  decide (context.constructorFields "%name" [] = some ([.string], treeType)) &&
    decide (context.constructorFields "%integerLiteral" [] = some ([.integer], treeType)) &&
    decide (context.constructorFields "%floatLiteral" [] = some ([floatType], treeType)) &&
    decide (context.constructorFields "%textLiteral" [] = some ([.string], treeType)) &&
    decide (context.constructorFields "%group" [] = some ([treesType], treeType)) &&
    decide (context.constructorFields "%nil" [treeType] = some ([], treesType)) &&
    decide (context.constructorFields "%cons" [treeType] = some ([treeType, treesType], treesType))

/-- A context that passes `Context.hasTrees` has the kernel's tree and list constructors. -/
theorem Context.treeConstructors {context : Context} (trees : context.hasTrees = true) :
    context.TreeConstructors := by
  simp only [Context.hasTrees, Bool.and_eq_true, decide_eq_true_eq] at trees
  obtain ⟨⟨⟨⟨⟨⟨name, integer⟩, float⟩, text⟩, group⟩, nil⟩, cons⟩ := trees
  exact { name, integer, float, text, group, nil, cons }

/-- Binding names leaves the constructors as they were. -/
theorem Context.hasTrees_extend (context : Context) (bindings : List (String × Scheme)) :
    (context.extend bindings).hasTrees = context.hasTrees :=
  rfl

/-- A constructor applied to arguments of its fields' types has the type of its value. -/
theorem HasType.constructed {context : Context} {name : String} {instantiation : List Ty}
    {fields : List Ty} {value : Ty} {arguments : List Term}
    (found : context.constructorFields name instantiation = some (fields, value))
    (typed : AllHaveTypes context arguments fields) :
    HasType context (.apply (.constructor name instantiation) arguments) value :=
  .apply (.constructor found) typed (applied_self fields value)

/-- An opaque float has its type. -/
theorem HasType.floatLiteral {context : Context} (spelling : String) :
    HasType context (floatLiteral spelling) floatType :=
  .apply (.primitive (by simp [admitted]) rfl rfl) (.cons .text .nil)
    (by simp [Ty.substitute, assigned, applied])

mutual
  /-- A template's tree is a tree, where each placeholder's name has the type of trees. -/
  theorem Template.term_hasType {context : Context} (trees : context.TreeConstructors)
      (count : Nat)
      (bound : ∀ index, index < count → context.lookup (spliceName index) = some (.mono treeType)) :
      (template : Template) → template.splicesBelow count = true →
      HasType context template.term treeType
    | .name _, _ => .constructed trees.name (.cons .text .nil)
    | .integer _, _ => .constructed trees.integer (.cons .integer .nil)
    | .float spelling, _ => .constructed trees.float (.cons (.floatLiteral spelling) .nil)
    | .text _, _ => .constructed trees.text (.cons .text .nil)
    | .group items, below =>
      .constructed trees.group
        (.cons (Template.list_hasType trees count bound items below) .nil)
    | .splice index, below => by
      simp only [Template.splicesBelow, decide_eq_true_eq] at below
      exact .variable (bound index below) rfl rfl

  /-- The list of the trees of a group's items is a list of trees. -/
  theorem Template.list_hasType {context : Context} (trees : context.TreeConstructors)
      (count : Nat)
      (bound : ∀ index, index < count → context.lookup (spliceName index) = some (.mono treeType)) :
      (items : List Item) → Template.allSplicesBelow count items = true →
      HasType context (Template.list items) treesType
    | [], _ => .constructor trees.nil
    | .one item :: items, below => by
      simp only [Template.allSplicesBelow, Bool.and_eq_true] at below
      exact .constructed trees.cons
        (.cons (Template.term_hasType trees count bound item below.1)
          (.cons (Template.list_hasType trees count bound items below.2) .nil))
    | .spliced _ :: _, below => by simp [Template.allSplicesBelow] at below
end

/-- Variables bind the names they are, each at the type of its value. -/
theorem patternsBindings_variables (context : Context) (names : List String) :
    patternsBindings context (names.map Pattern.variable) (names.map fun _ => treeType) =
      some (names.map fun name => (name, Scheme.mono treeType)) := by
  induction names with
  | nil => rfl
  | cons name names inner => simp [patternsBindings, patternBindings, inner]

/-- Inside a quotation's function, each splice's name has the type of trees. -/
theorem lookup_spliceName (context : Context) {count index : Nat} (below : index < count) :
    (context.extend ((spliceNames count).map fun name => (name, Scheme.mono treeType))).lookup
      (spliceName index) = some (.mono treeType) := by
  have member : (spliceName index, Scheme.mono treeType) ∈
      (spliceNames count).map fun name => (name, Scheme.mono treeType) := by
    simp only [spliceNames, List.map_map, List.mem_map, List.mem_range]
    exact ⟨index, below, rfl⟩
  simp only [Context.lookup, Context.extend, List.find?_append]
  cases found : List.find? (fun binding => binding.1 == spliceName index)
      ((spliceNames count).map fun name => (name, Scheme.mono treeType)) with
  | none =>
    have := List.find?_eq_none.mp found _ member
    revert this
    simp
  | some binding =>
    obtain ⟨_, _, same⟩ := List.mem_map.mp (List.mem_of_find?_eq_some found)
    subst same
    rfl

/-- The typing rule of quotations: where the kernel's constructors of trees and of lists have
their kernel types, a quotation whose placeholders refer to its splices, each a tree, has the
type `%tree` when every splice does. -/
theorem HasType.quotation {context : Context} {template : Template} {splices : List Term}
    (trees : context.hasTrees = true) (below : template.splicesBelow splices.length = true)
    (typed : AllHaveTypes context splices (splices.map fun _ => treeType)) :
    HasType context (quotation template (splices.map fun _ => treeType) splices) treeType := by
  have constructors := Context.treeConstructors trees
  cases splices with
  | nil =>
    exact Template.term_hasType constructors 0 (fun _ none => absurd none (Nat.not_lt_zero _))
      template below
  | cons splice more =>
    have names : (spliceNames (more.length + 1)).length = more.length + 1 := by
      simp [spliceNames]
    have types : ((spliceNames (more.length + 1)).map fun _ => treeType) =
        (splice :: more).map fun _ => treeType := by
      simp only [List.map_const', List.length_cons, names]
    have inner := Template.term_hasType
      (context := context.extend
        ((spliceNames (more.length + 1)).map fun name => (name, Scheme.mono treeType)))
      (Context.treeConstructors (by rw [Context.hasTrees_extend]; exact trees))
      (more.length + 1) (fun _ lower => lookup_spliceName context lower) template below
    change HasType context
      (.apply (.lambda ((splice :: more).map fun _ => treeType) treeType
        [.plain ((spliceNames (splice :: more).length).map Pattern.variable) template.term])
        (splice :: more)) treeType
    rw [← types]
    refine .apply (.lambda ?_ (by simp) (.plain (patternsBindings_variables context _) inner .nil))
      typed (by rw [types]; exact applied_self _ _)
    intro empty
    have := congrArg List.length empty
    simp [names] at this

-- The proof uses only Lean's standard axioms, so a `sorry` in it fails the build
/-- info: 'Model.Typed.HasType.quotation' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms HasType.quotation

end Model.Typed
