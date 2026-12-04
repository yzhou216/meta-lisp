/-
SPDX-FileCopyrightText: 2026 Yiyu Zhou <yiyu@yiyuzhou.io>

SPDX-License-Identifier: GPL-3.0-or-later
-/

import Model.Eval
import Model.Typed.Check

/-!
# Erasure

Types do not change what a program computes, so a typed term runs as the untyped term it erases
to, in the evaluator of `Model.Eval` that is tested against the interpreter.  A block's groups
erase to nested blocks, one for each group, so that each group sees only the groups before it.
The untyped evaluator makes every lambda of a block a recursive function, so a group of one
value erases to `force (delay value)`, which computes the value where it is and refers to no
name of the group.  The body sits in an empty block of its own, so that every level of a
block takes a step of fuel.
-/

namespace Model.Typed

/-- What the untyped evaluator knows of a constructor: its arity and its position among the
constructors of its type. -/
def constructorInfo (data : List DataType) (name : String) : Option Model.Constructor :=
  (Context.constructor { data, values := [] } name).map fun (type, fields) =>
    { name, arity := fields.length, index := (type.constructors.findIdx? (·.1 == name)).getD 0 }

mutual
  def Pattern.erase (data : List DataType) : Pattern → Model.Pattern
    | .wildcard => .wildcard
    | .variable name => .variable name
    | .integer value => .integer value
    | .float value => .float value
    | .text value => .text value
    | .constructor name arguments =>
      .constructor ((constructorInfo data name).getD { name, arity := arguments.length, index := 0 })
        (Pattern.eraseAll data arguments)
    | .as name pattern => .as name (pattern.erase data)
    | .or alternatives => .or (Pattern.eraseAll data alternatives)

  def Pattern.eraseAll (data : List DataType) : List Pattern → List Model.Pattern
    | [] => []
    | pattern :: patterns => pattern.erase data :: Pattern.eraseAll data patterns
end

mutual
  def Term.erase (data : List DataType) : Term → Model.Term
    | .variable name _ => .variable name
    | .integer value => .integer value
    | .float value => .float value
    | .text value => .text value
    | .constructor name _ =>
      match constructorInfo data name with
      | some constructor => .constructor constructor
      | none => .variable name
    | .primitive name _ => .primitive name
    | .lambda _ _ clauses => .lambda (Clause.eraseAll data clauses)
    | .apply function arguments => .apply (function.erase data) (Term.eraseAll data arguments)
    | .block groups body =>
      (Group.eraseAll data groups).foldr (fun definitions inner => .block definitions inner)
        (.block [] (body.erase data))
    | .record fields => .record (Field.eraseAll data fields)
    | .field record label => .field (record.erase data) label
    | .update record fields => .update (record.erase data) (Field.eraseAll data fields)
    | .delay inner => .delay (inner.erase data)
    | .force inner => .force (inner.erase data)

  def Term.eraseAll (data : List DataType) : List Term → List Model.Term
    | [] => []
    | term :: terms => term.erase data :: Term.eraseAll data terms

  def Clause.eraseAll (data : List DataType) : List Clause → List Model.Clause
    | [] => []
    | .plain patterns body :: clauses =>
      .mk (Pattern.eraseAll data patterns) none (body.erase data) :: Clause.eraseAll data clauses
    | .guarded patterns condition pattern body :: clauses =>
      .mk (Pattern.eraseAll data patterns) (some (condition.erase data, pattern.erase data))
          (body.erase data) ::
        Clause.eraseAll data clauses

  def Field.eraseAll (data : List DataType) : List Field → List (String × Model.Term)
    | [] => []
    | .mk label value :: fields => (label, value.erase data) :: Field.eraseAll data fields

  def Definition.eraseAll (data : List DataType) : List Definition → List (String × Model.Term)
    | [] => []
    | .mk name _ value :: definitions => (name, value.erase data) :: Definition.eraseAll data definitions

  /-- The definitions of each group in order, which become nested blocks. -/
  def Group.eraseAll (data : List DataType) : List Group → List (List (String × Model.Term))
    | [] => []
    | .functions definitions :: groups =>
      Definition.eraseAll data definitions :: Group.eraseAll data groups
    | .value (.mk name _ value) :: groups =>
      [(name, .force (.delay (value.erase data)))] :: Group.eraseAll data groups
end

end Model.Typed
