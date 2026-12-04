/-
SPDX-FileCopyrightText: 2026 Yiyu Zhou <yiyu@yiyuzhou.io>

SPDX-License-Identifier: GPL-3.0-or-later
-/

import Model.Typed.Check

/-!
# The typing relation

`HasType context term type` says that `term` has `type` in `context`.  The relation is syntax
directed, as the typed kernel's annotations allow: each form of term has one rule, except that
field access and update have one for closed records and one for records with a row variable,
which see only the fields that the type names.  A pattern's
bindings are those that `patternBindings` gives, which follow the type of the value matched.  A
definition generalizes only type variables that are not free in its context, as in Hindley and
Milner's system, and is checked where the variables its scheme marks admit equality, which a use
of the definition must then respect; without this condition a definition could claim a type variable that the
context has already fixed, and a program that the relation accepted could get stuck.

The theorem `infer_sound` says that the checker is sound: a type it gives is one the relation
gives too, so a term that the checker accepts is well typed.  `infer_complete` says that it is
complete: a type the relation gives is the one the checker gives, so the checker rejects only
ill-typed terms.  Together they are `infer_iff`.
-/

namespace Model.Typed

mutual
  inductive HasType : Context → Term → Ty → Prop
    | variable {context name instantiation scheme type} :
        context.lookup name = some scheme → scheme.instantiate instantiation = some type →
        scheme.admits context.admitsEquality instantiation = true →
        HasType context (.variable name instantiation) type
    | integer {context value} : HasType context (.integer value) .integer
    | float {context value} : HasType context (.float value) .float
    | text {context value} : HasType context (.text value) .string
    | constructor {context name instantiation fields value} :
        context.constructorFields name instantiation = some (fields, value) →
        HasType context (.constructor name instantiation) (arrows fields value)
    | primitive {context name instantiation scheme type} :
        admitted context.data context.equatable name instantiation = true →
        primitiveScheme name = some scheme → scheme.instantiate instantiation = some type →
        HasType context (.primitive name instantiation) type
    | lambda {context parameters result clauses} :
        parameters ≠ [] → clauses ≠ [] → ClausesHaveType context parameters result clauses →
        HasType context (.lambda parameters result clauses) (arrows parameters result)
    | apply {context function arguments type types result} :
        HasType context function type → AllHaveTypes context arguments types →
        applied type types = some result → HasType context (.apply function arguments) result
    | block {context groups inner body type} :
        GroupsHaveTypes context groups inner → HasType inner body type →
        HasType context (.block groups body) type
    | record {context fields types} :
        FieldsHaveTypes context fields types → distinctLabels types = true →
        HasType context (.record fields) (.record (.ofList (sortFields types)))
    | field {context record fields label type} :
        HasType context record (.record fields) → fieldType fields.toList label = some type →
        HasType context (.field record label) type
    | update {context record fields updates types} :
        HasType context record (.record fields) → FieldsHaveTypes context updates types →
        (types.all fun (label, type) => fieldType fields.toList label = some type) = true →
        HasType context (.update record updates) (.record fields)
    /-- A record with a row variable has the fields its type names, whatever the row adds -/
    | fieldOpen {context record fields rest label type} :
        HasType context record (.openRecord fields rest) →
        fieldType fields.toList label = some type → HasType context (.field record label) type
    | updateOpen {context record fields rest updates types} :
        HasType context record (.openRecord fields rest) → FieldsHaveTypes context updates types →
        (types.all fun (label, type) => fieldType fields.toList label = some type) = true →
        HasType context (.update record updates) (.openRecord fields rest)
    | delay {context inner type} :
        HasType context inner type → HasType context (.delay inner) (.lazy type)
    | force {context inner type} :
        HasType context inner (.lazy type) → HasType context (.force inner) type

  inductive AllHaveTypes : Context → List Term → List Ty → Prop
    | nil {context} : AllHaveTypes context [] []
    | cons {context term terms type types} :
        HasType context term type → AllHaveTypes context terms types →
        AllHaveTypes context (term :: terms) (type :: types)

  inductive FieldsHaveTypes : Context → List Field → List (String × Ty) → Prop
    | nil {context} : FieldsHaveTypes context [] []
    | cons {context label value fields type types} :
        HasType context value type → FieldsHaveTypes context fields types →
        FieldsHaveTypes context (.mk label value :: fields) ((label, type) :: types)

  inductive ClausesHaveType : Context → List Ty → Ty → List Clause → Prop
    | nil {context parameters result} : ClausesHaveType context parameters result []
    | plain {context parameters result patterns body clauses bindings} :
        patternsBindings context patterns parameters = some bindings →
        HasType (context.extend bindings) body result →
        ClausesHaveType context parameters result clauses →
        ClausesHaveType context parameters result (.plain patterns body :: clauses)
    | guarded {context parameters result patterns condition pattern body clauses bindings type
        more} :
        patternsBindings context patterns parameters = some bindings →
        HasType (context.extend bindings) condition type →
        patternBindings context pattern type = some more →
        HasType ((context.extend bindings).extend more) body result →
        ClausesHaveType context parameters result clauses →
        ClausesHaveType context parameters result (.guarded patterns condition pattern body :: clauses)

  inductive DefinitionsHaveTypes : Context → List Definition → Prop
    | nil {context} : DefinitionsHaveTypes context []
    | cons {context name scheme value definitions} :
        HasType (context.admitting scheme) value scheme.body →
        DefinitionsHaveTypes context definitions →
        DefinitionsHaveTypes context (.mk name scheme value :: definitions)

  /-- Groups in order are well typed, and the context after them is `inner`. -/
  inductive GroupsHaveTypes : Context → List Group → Context → Prop
    | nil {context} : GroupsHaveTypes context [] context
    | functions {context definitions groups inner} :
        (definitions.all fun (.mk _ _ value) => value.isLambda) = true →
        distinctNames definitions = true → generalizesGroup context definitions = true →
        DefinitionsHaveTypes (context.extend (Group.functions definitions).bindings) definitions →
        GroupsHaveTypes (context.extend (Group.functions definitions).bindings) groups inner →
        GroupsHaveTypes context (.functions definitions :: groups) inner
    | value {context name scheme value groups inner} :
        HasType (context.admitting scheme) value scheme.body → context.generalizes scheme = true →
        GroupsHaveTypes (context.extend [(name, scheme)]) groups inner →
        GroupsHaveTypes context (.value (.mk name scheme value) :: groups) inner
end

mutual
  theorem infer_sound : (context : Context) → (term : Term) → (type : Ty) →
      infer context term = some type → HasType context term type
    | context, .variable name instantiation, type, found => by
      simp only [infer] at found
      cases scheme : context.lookup name with
      | none => simp [scheme] at found
      | some scheme' =>
        simp only [scheme, Option.bind_some] at found
        split at found
        · rename_i admits
          exact .variable scheme found admits
        · contradiction
    | _, .integer _, type, found => by
      simp only [infer, Option.some.injEq] at found
      subst found
      exact .integer
    | _, .float _, type, found => by
      simp only [infer, Option.some.injEq] at found
      subst found
      exact .float
    | _, .text _, type, found => by
      simp only [infer, Option.some.injEq] at found
      subst found
      exact .text
    | context, .constructor name instantiation, type, found => by
      simp only [infer] at found
      cases fields : context.constructorFields name instantiation with
      | none => simp [fields] at found
      | some pair =>
        simp only [fields, Option.map_some, Option.some.injEq] at found
        subst found
        exact .constructor fields
    | context, .primitive name instantiation, type, found => by
      simp only [infer] at found
      split at found
      · rename_i allowed
        cases scheme : primitiveScheme name with
        | none => simp [scheme] at found
        | some scheme' =>
          simp only [scheme, Option.bind_some] at found
          exact .primitive allowed scheme found
      · contradiction
    | context, .lambda parameters result clauses, type, found => by
      simp only [infer] at found
      split at found
      · rename_i accepted
        simp only [Option.some.injEq] at found
        subst found
        simp only [Bool.and_eq_true, Bool.not_eq_true', List.isEmpty_eq_false_iff] at accepted
        obtain ⟨⟨nonempty, clausesNonempty⟩, checked⟩ := accepted
        exact .lambda nonempty clausesNonempty
          (checkClauses_sound context parameters result clauses checked)
      · contradiction
    | context, .apply function arguments, type, found => by
      simp only [infer] at found
      split at found
      · rename_i functionType argumentTypes inferred inferredAll
        exact .apply (infer_sound context function functionType inferred)
          (inferAll_sound context arguments argumentTypes inferredAll) found
      · contradiction
    | context, .block groups body, type, found => by
      simp only [infer] at found
      split at found
      · rename_i inner checked
        exact .block (checkGroups_sound context groups inner checked) (infer_sound _ body type found)
      · contradiction
    | context, .record fields, type, found => by
      simp only [infer] at found
      split at found
      · rename_i types inferred
        split at found
        · rename_i distinct
          simp only [Option.some.injEq] at found
          subst found
          exact .record (inferFields_sound context fields types inferred) distinct
        · contradiction
      · contradiction
    | context, .field record label, type, found => by
      simp only [infer] at found
      split at found
      · rename_i fields inferred
        exact .field (infer_sound context record _ inferred) found
      · rename_i fields rest inferred
        exact .fieldOpen (infer_sound context record _ inferred) found
      · contradiction
    | context, .update record updates, type, found => by
      simp only [infer] at found
      split at found
      · rename_i fields types inferred inferredFields
        split at found
        · rename_i agreeing
          simp only [Option.some.injEq] at found
          subst found
          exact .update (infer_sound context record _ inferred)
            (inferFields_sound context updates types inferredFields) agreeing
        · contradiction
      · rename_i fields rest types inferred inferredFields
        split at found
        · rename_i agreeing
          simp only [Option.some.injEq] at found
          subst found
          exact .updateOpen (infer_sound context record _ inferred)
            (inferFields_sound context updates types inferredFields) agreeing
        · contradiction
      · contradiction
    | context, .delay inner, type, found => by
      simp only [infer] at found
      cases inferred : infer context inner with
      | none => simp [inferred] at found
      | some innerType =>
        simp only [inferred, Option.map_some, Option.some.injEq] at found
        subst found
        exact .delay (infer_sound context inner innerType inferred)
    | context, .force inner, type, found => by
      simp only [infer] at found
      split at found
      · rename_i innerType inferred
        simp only [Option.some.injEq] at found
        subst found
        exact .force (infer_sound context inner _ inferred)
      · contradiction

  theorem inferAll_sound : (context : Context) → (terms : List Term) → (types : List Ty) →
      inferAll context terms = some types → AllHaveTypes context terms types
    | _, [], types, found => by
      simp only [inferAll, Option.some.injEq] at found
      subst found
      exact .nil
    | context, term :: terms, types, found => by
      simp only [inferAll] at found
      split at found
      · rename_i first others inferred inferredOthers
        simp only [Option.some.injEq] at found
        subst found
        exact .cons (infer_sound context term first inferred)
          (inferAll_sound context terms others inferredOthers)
      · contradiction

  theorem inferFields_sound : (context : Context) → (fields : List Field) →
      (types : List (String × Ty)) →
      inferFields context fields = some types → FieldsHaveTypes context fields types
    | _, [], types, found => by
      simp only [inferFields, Option.some.injEq] at found
      subst found
      exact .nil
    | context, .mk label value :: fields, types, found => by
      simp only [inferFields] at found
      split at found
      · rename_i first others inferred inferredOthers
        simp only [Option.some.injEq] at found
        subst found
        exact .cons (infer_sound context value first inferred)
          (inferFields_sound context fields others inferredOthers)
      · contradiction

  theorem checkClauses_sound : (context : Context) → (parameters : List Ty) → (result : Ty) →
      (clauses : List Clause) →
      checkClauses context parameters result clauses = true →
      ClausesHaveType context parameters result clauses
    | _, _, _, [], _ => .nil
    | context, parameters, result, .plain patterns body :: clauses, checked => by
      simp only [checkClauses] at checked
      split at checked
      · rename_i bindings bound
        simp only [Bool.and_eq_true, decide_eq_true_eq] at checked
        exact .plain bound (infer_sound _ body result checked.1)
          (checkClauses_sound context parameters result clauses checked.2)
      · contradiction
    | context, parameters, result, .guarded patterns condition pattern body :: clauses,
        checked => by
      simp only [checkClauses] at checked
      split at checked
      · rename_i bindings bound
        split at checked
        · rename_i type inferred
          split at checked
          · rename_i more boundMore
            simp only [Bool.and_eq_true, decide_eq_true_eq] at checked
            exact .guarded bound (infer_sound _ condition type inferred) boundMore
              (infer_sound _ body result checked.1)
              (checkClauses_sound context parameters result clauses checked.2)
          · contradiction
        · contradiction
      · contradiction

  theorem checkDefinitions_sound : (context : Context) → (definitions : List Definition) →
      checkDefinitions context definitions = true → DefinitionsHaveTypes context definitions
    | _, [], _ => .nil
    | context, .mk name scheme value :: definitions, checked => by
      simp only [checkDefinitions, Bool.and_eq_true, decide_eq_true_eq] at checked
      exact .cons (infer_sound _ value scheme.body checked.1)
        (checkDefinitions_sound context definitions checked.2)

  theorem checkGroups_sound : (context : Context) → (groups : List Group) → (inner : Context) →
      checkGroups context groups = some inner → GroupsHaveTypes context groups inner
    | _, [], inner, checked => by
      simp only [checkGroups, Option.some.injEq] at checked
      subst checked
      exact .nil
    | context, .functions definitions :: groups, inner, checked => by
      simp only [checkGroups] at checked
      split at checked
      · rename_i accepted
        simp only [Bool.and_eq_true] at accepted
        exact .functions accepted.1.1.1 accepted.1.1.2 accepted.2
          (checkDefinitions_sound _ definitions accepted.1.2)
          (checkGroups_sound _ groups inner checked)
      · contradiction
    | context, .value (.mk name scheme value) :: groups, inner, checked => by
      simp only [checkGroups] at checked
      split at checked
      · rename_i accepted
        exact .value (infer_sound _ value scheme.body accepted.1) accepted.2
          (checkGroups_sound _ groups inner checked)
      · contradiction
end

mutual
  /-- The checker is complete: a type the relation gives is the one the checker gives, so the
  checker accepts every well-typed term. -/
  theorem infer_complete : (context : Context) → (term : Term) → (type : Ty) →
      HasType context term type → infer context term = some type
    | context, .variable name instantiation, type, typed => by
      cases typed with
      | «variable» found instantiated admits =>
        simp only [infer, found, Option.bind_some, admits, ite_true]
        exact instantiated
    | _, .integer _, _, typed => by cases typed; rfl
    | _, .float _, _, typed => by cases typed; rfl
    | _, .text _, _, typed => by cases typed; rfl
    | context, .constructor name instantiation, _, typed => by
      cases typed with
      | constructor found => simp [infer, found]
    | context, .primitive name instantiation, _, typed => by
      cases typed with
      | primitive allowed found instantiated =>
        simp only [infer, allowed, found, ite_true, Option.bind_some]
        exact instantiated
    | context, .lambda parameters result clauses, _, typed => by
      cases typed with
      | lambda nonempty clausesNonempty clausesTyped =>
        have parametersFilled : parameters.isEmpty = false :=
          List.isEmpty_eq_false_iff.mpr nonempty
        have clausesFilled : clauses.isEmpty = false :=
          List.isEmpty_eq_false_iff.mpr clausesNonempty
        simp [infer, parametersFilled, clausesFilled,
          checkClauses_complete context parameters result clauses clausesTyped]
    | context, .apply function arguments, _, typed => by
      cases typed with
      | apply functionTyped argumentsTyped found =>
        simp only [infer, infer_complete context function _ functionTyped,
          inferAll_complete context arguments _ argumentsTyped]
        exact found
    | context, .block groups body, _, typed => by
      cases typed with
      | block groupsTyped bodyTyped =>
        simp only [infer, checkGroups_complete context groups _ groupsTyped]
        exact infer_complete _ body _ bodyTyped
    | context, .record fields, _, typed => by
      cases typed with
      | record fieldsTyped distinct =>
        simp [infer, inferFields_complete context fields _ fieldsTyped, distinct]
    | context, .field record label, _, typed => by
      cases typed with
      | field recordTyped found =>
        simp only [infer, infer_complete context record _ recordTyped]
        exact found
      | fieldOpen recordTyped found =>
        simp only [infer, infer_complete context record _ recordTyped]
        exact found
    | context, .update record updates, _, typed => by
      cases typed with
      | update recordTyped updatesTyped agreeing =>
        simp only [infer, infer_complete context record _ recordTyped,
          inferFields_complete context updates _ updatesTyped]
        split
        · rfl
        · rename_i rejected
          exact absurd agreeing rejected
      | updateOpen recordTyped updatesTyped agreeing =>
        simp only [infer, infer_complete context record _ recordTyped,
          inferFields_complete context updates _ updatesTyped]
        split
        · rfl
        · rename_i rejected
          exact absurd agreeing rejected
    | context, .delay inner, _, typed => by
      cases typed with
      | delay innerTyped => simp [infer, infer_complete context inner _ innerTyped]
    | context, .force inner, _, typed => by
      cases typed with
      | force innerTyped => simp [infer, infer_complete context inner _ innerTyped]

  theorem inferAll_complete : (context : Context) → (terms : List Term) → (types : List Ty) →
      AllHaveTypes context terms types → inferAll context terms = some types
    | _, [], _, typed => by cases typed; rfl
    | context, term :: terms, _, typed => by
      cases typed with
      | cons first rest =>
        simp [inferAll, infer_complete context term _ first,
          inferAll_complete context terms _ rest]

  theorem inferFields_complete : (context : Context) → (fields : List Field) →
      (types : List (String × Ty)) →
      FieldsHaveTypes context fields types → inferFields context fields = some types
    | _, [], _, typed => by cases typed; rfl
    | context, .mk label value :: fields, _, typed => by
      cases typed with
      | cons first rest =>
        simp [inferFields, infer_complete context value _ first,
          inferFields_complete context fields _ rest]

  theorem checkClauses_complete : (context : Context) → (parameters : List Ty) → (result : Ty) →
      (clauses : List Clause) → ClausesHaveType context parameters result clauses →
      checkClauses context parameters result clauses = true
    | _, _, _, [], _ => rfl
    | context, parameters, result, .plain patterns body :: clauses, typed => by
      cases typed with
      | plain bound bodyTyped rest =>
        simp [checkClauses, bound, infer_complete _ body _ bodyTyped,
          checkClauses_complete context parameters result clauses rest]
    | context, parameters, result, .guarded patterns condition pattern body :: clauses,
        typed => by
      cases typed with
      | guarded bound conditionTyped boundMore bodyTyped rest =>
        simp [checkClauses, bound, infer_complete _ condition _ conditionTyped, boundMore,
          infer_complete _ body _ bodyTyped,
          checkClauses_complete context parameters result clauses rest]

  theorem checkDefinitions_complete : (context : Context) → (definitions : List Definition) →
      DefinitionsHaveTypes context definitions → checkDefinitions context definitions = true
    | _, [], _ => rfl
    | context, .mk name scheme value :: definitions, typed => by
      cases typed with
      | cons valueTyped rest =>
        simp [checkDefinitions, infer_complete _ value _ valueTyped,
          checkDefinitions_complete context definitions rest]

  theorem checkGroups_complete : (context : Context) → (groups : List Group) → (inner : Context) →
      GroupsHaveTypes context groups inner → checkGroups context groups = some inner
    | _, [], _, typed => by cases typed; rfl
    | context, .functions definitions :: groups, inner, typed => by
      cases typed with
      | functions lambdas distinct generalizes definitionsTyped rest =>
        simp only [checkGroups]
        split
        · exact checkGroups_complete _ groups inner rest
        · rename_i rejected
          refine absurd ?_ rejected
          simp only [Bool.and_eq_true]
          exact ⟨⟨⟨lambdas, distinct⟩, checkDefinitions_complete _ definitions definitionsTyped⟩,
            generalizes⟩
    | context, .value (.mk name scheme value) :: groups, inner, typed => by
      cases typed with
      | value valueTyped generalizes rest =>
        simp only [checkGroups]
        split
        · exact checkGroups_complete _ groups inner rest
        · rename_i rejected
          exact absurd ⟨infer_complete _ value _ valueTyped, generalizes⟩ rejected
end

/-- The checker and the relation agree: the checker gives a term a type exactly when the
relation does. -/
theorem infer_iff (context : Context) (term : Term) (type : Ty) :
    infer context term = some type ↔ HasType context term type :=
  ⟨infer_sound context term type, infer_complete context term type⟩

end Model.Typed
