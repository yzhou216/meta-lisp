// SPDX-FileCopyrightText: 2026 Yiyu Zhou <yiyu@yiyuzhou.io>
//
// SPDX-License-Identifier: GPL-3.0-or-later

//! A module's elaboration printed as explicitly typed kernel terms, the certificate that the
//! Lean model's checker checks.  The shape follows what `mlisp expand` prints, with types
//! added:
//!
//! - The module is `(%let (binding ...) body)`.  Its first bindings declare, with `%data`, every
//!   data type the certificate mentions, with the constructors it uses, and give, with
//!   `(%assume name scheme)`, the scheme of every value the module uses from earlier modules.
//!   A field of an earlier module's record, such as `Stack.push`, is assumed the same way, and
//!   a module's record used as a value is printed as a record of its fields, each instantiated.
//! - A definition is `(%define name scheme value)` and sees only the definitions before it.
//!   A function that refers to itself, and functions that refer to each other, are grouped as
//!   `(%recursive definition ...)`.  The definitions of a block come in the order of their
//!   dependencies.
//! - A scheme is a type, or `(%forall (variable ...) type)`, where a variable whose instances
//!   must admit equality is written `(%equatable variable)`.
//! - A lambda is `(%lambda (parameter-type ...) result-type clause ...)`.
//! - A use of a variable, constructor or primitive whose scheme has variables is
//!   `(%at name type ...)`, with the types its scheme's variables stand for there.  A row
//!   variable stands for a row, which is written as the record type of its fields, ending in
//!   the row's own row variable when it has one, or as that variable alone when the row adds
//!   no fields.
//! - Types are written as in the kernel: `%integer`, `(%arrow a b)`, `(%list a)`, `(%lazy a)`,
//!   `(%record (label type) ... rest)`, and data types by name.
//!
//! Every binding has a spelling of its own: when two bindings share a name, the one printed
//! first keeps it and the others get a suffix such as `#2`, so the checker needs no scope rules
//! beyond shadowing.

use std::collections::{BTreeSet, HashMap, HashSet};

use meta_lisp_kernel::{ConstructorId, KernelType, ModuleId, TypeId, VariableId};
use meta_lisp_resolver::Pattern;
use meta_lisp_tree::{Symbol, text_literal};

use crate::{
    elaboration::{Elaboration, Typed, TypedClause, TypedDefinition, TypedGroup},
    state::State,
    types::{Constant, Rigid, Scheme, Type, TypeVariable},
};

/// Something a certificate names, which gets one spelling throughout.
#[derive(Clone, Debug, PartialEq, Eq, Hash)]
enum Key {
    Variable(VariableId),
    Constructor(ConstructorId),
    /// A data type and the number of its parameters
    Data(TypeId, usize),
    /// A type variable of the module's own inference
    TypeVariable(TypeVariable),
    /// A variable of the scheme of a value from an earlier module
    Assumed(VariableId, TypeVariable),
    /// A parameter of a data type, by position
    Parameter(TypeId, usize),
    /// A rigid variable of a signature that no scheme accounts for
    Rigid(u32),
    /// A field of an earlier module's record
    Field(ModuleId, Symbol),
    /// A variable of the scheme of a field of an earlier module's record
    AssumedField(ModuleId, Symbol, TypeVariable),
}

impl Key {
    /// Whether the key names a type rather than a value.
    fn is_type(&self) -> bool {
        !matches!(
            self,
            Key::Variable(_) | Key::Constructor(_) | Key::Field(..)
        )
    }
}

/// An s-expression whose names are still keys.  A name without a spelling of its own is a type
/// variable, which gets a letter.
#[derive(Clone, Debug)]
enum Node {
    Atom(String),
    Name(Key, Option<Symbol>),
    Group(Vec<Node>),
}

impl Node {
    fn atom(text: impl Into<String>) -> Self {
        Node::Atom(text.into())
    }

    fn form(head: &str, rest: impl IntoIterator<Item = Node>) -> Self {
        Node::Group(std::iter::once(Node::atom(head)).chain(rest).collect())
    }

    /// Every name in the node, in order.
    fn names(&self) -> Vec<(&Key, Option<&Symbol>)> {
        match self {
            Node::Atom(_) => Vec::new(),
            Node::Name(key, spelling) => vec![(key, spelling.as_ref())],
            Node::Group(items) => items.iter().flat_map(Node::names).collect(),
        }
    }
}

/// A type as a node.  `variable` names the type's variables and `rigid` writes its rigid
/// variables.
fn type_node(
    type_: &Type,
    variable: &dyn Fn(TypeVariable) -> Key,
    rigid: &dyn Fn(&Rigid) -> Node,
) -> Node {
    let written = |inner: &Type| type_node(inner, variable, rigid);
    match type_ {
        Type::Variable(found) => Node::Name(variable(*found), None),
        Type::Rigid(found) => rigid(found),
        Type::Constant(constant, arguments) => {
            let head = match constant {
                Constant::Integer => Node::atom("%integer"),
                Constant::Float => Node::atom("%float"),
                Constant::String => Node::atom("%string"),
                Constant::Tree => Node::atom("%tree"),
                Constant::List => Node::Name(
                    Key::Data(TypeId::Kernel(KernelType::List), arguments.len()),
                    Some(Symbol::from(KernelType::List.name())),
                ),
                Constant::Data(id, name) => {
                    Node::Name(Key::Data(*id, arguments.len()), Some(name.clone()))
                }
            };
            if arguments.is_empty() {
                head
            } else {
                Node::Group(
                    std::iter::once(head)
                        .chain(arguments.iter().map(written))
                        .collect(),
                )
            }
        }
        Type::Arrow(parameter, result) => {
            Node::form("%arrow", [written(parameter), written(result)])
        }
        Type::Lazy(inner) => Node::form("%lazy", [written(inner)]),
        Type::Record(row) => Node::form(
            "%record",
            row.fields
                .iter()
                .map(|(label, field)| {
                    Node::Group(vec![Node::atom(label.to_string()), written(field)])
                })
                .chain(row.rest.map(|rest| Node::Name(variable(rest), None))),
        ),
    }
}

/// A scheme as a node, with its body already written.
fn scheme_node(scheme: &Scheme, variable: &dyn Fn(TypeVariable) -> Key, body: Node) -> Node {
    if scheme.quantified.is_empty() {
        body
    } else {
        Node::form(
            "%forall",
            [
                Node::Group(
                    scheme
                        .quantified
                        .iter()
                        .map(|(quantified, admits)| {
                            let name = Node::Name(variable(*quantified), None);
                            if *admits {
                                Node::form("%equatable", [name])
                            } else {
                                name
                            }
                        })
                        .collect(),
                ),
                body,
            ],
        )
    }
}

/// The parameter types of a function type, and its result.
fn fields_and_result(type_: &Type) -> (Vec<Type>, Type) {
    match type_ {
        Type::Arrow(parameter, result) => {
            let (fields, value) = fields_and_result(result);
            (
                std::iter::once((**parameter).clone())
                    .chain(fields)
                    .collect(),
                value,
            )
        }
        other => (Vec::new(), other.clone()),
    }
}

/// The data type a constructor's scheme builds a value of, with its number of parameters.
fn constructed(scheme: &Scheme) -> Option<(TypeId, Symbol, usize)> {
    match fields_and_result(&scheme.body).1 {
        Type::Constant(Constant::Data(id, name), arguments) => Some((id, name, arguments.len())),
        Type::Constant(Constant::List, arguments) => Some((
            TypeId::Kernel(KernelType::List),
            Symbol::from(KernelType::List.name()),
            arguments.len(),
        )),
        _ => None,
    }
}

/// Groups of definitions that refer to each other, each after the groups it refers to, from
/// the definitions each one refers to by position.  Definitions keep their order where their
/// dependencies allow it.
fn components(references: &[BTreeSet<usize>]) -> Vec<Vec<usize>> {
    let reach = std::iter::successors(Some(references.to_vec()), |reach| {
        let next: Vec<BTreeSet<usize>> = reach
            .iter()
            .map(|reached| {
                reached
                    .iter()
                    .flat_map(|other| reach[*other].iter().copied())
                    .chain(reached.iter().copied())
                    .collect()
            })
            .collect();
        (next != *reach).then_some(next)
    })
    .last()
    .unwrap_or_default();
    let together = |first: usize, second: usize| {
        first == second || (reach[first].contains(&second) && reach[second].contains(&first))
    };
    let all: Vec<Vec<usize>> = (0..references.len()).fold(Vec::new(), |found, index| {
        if found.iter().any(|component| component.contains(&index)) {
            found
        } else {
            let component = (0..references.len())
                .filter(|other| together(index, *other))
                .collect();
            found.into_iter().chain([component]).collect()
        }
    });
    (0..all.len())
        .fold(
            (Vec::new(), BTreeSet::new()),
            |(ordered, placed): (Vec<Vec<usize>>, BTreeSet<usize>), _| {
                let ready = all.iter().find(|component| {
                    component.iter().all(|member| !placed.contains(member))
                        && component.iter().all(|member| {
                            references[*member]
                                .iter()
                                .all(|need| placed.contains(need) || component.contains(need))
                        })
                });
                match ready {
                    Some(component) => (
                        ordered.into_iter().chain([component.clone()]).collect(),
                        placed
                            .into_iter()
                            .chain(component.iter().copied())
                            .collect(),
                    ),
                    None => (ordered, placed),
                }
            },
        )
        .0
}

/// What printing a module's terms needs: the final state of inference, the scheme variable
/// each rigid variable stands for, and the scheme of each definition, which a use inside the
/// definition's own recursive group instantiates with its own variables.
struct Printer<'elaboration> {
    state: &'elaboration State,
    rigids: HashMap<u32, TypeVariable>,
    schemes: HashMap<VariableId, &'elaboration Scheme>,
}

impl<'elaboration> Printer<'elaboration> {
    fn new(
        elaboration: &'elaboration Elaboration,
        definitions: &[&'elaboration TypedDefinition],
    ) -> Self {
        Self {
            state: &elaboration.state,
            rigids: definitions
                .iter()
                .flat_map(|definition| definition.rigids.iter())
                .map(|(variable, rigid)| (rigid.id, *variable))
                .collect(),
            schemes: definitions
                .iter()
                .map(|definition| (definition.id, &definition.scheme))
                .collect(),
        }
    }

    /// A type of the module's own inference, completed by the final state.
    fn type_node(&self, type_: &Type) -> Node {
        type_node(
            &self.state.resolve(type_),
            &Key::TypeVariable,
            &|rigid| match self.rigids.get(&rigid.id) {
                Some(variable) => Node::Name(Key::TypeVariable(*variable), None),
                None => Node::Name(Key::Rigid(rigid.id), Some(rigid.name.clone())),
            },
        )
    }

    /// A use of something with a scheme: its name alone, or with its instantiation.
    fn instance(&self, head: Node, instantiation: &[Type]) -> Node {
        if instantiation.is_empty() {
            head
        } else {
            Node::form(
                "%at",
                std::iter::once(head).chain(
                    instantiation
                        .iter()
                        .map(|type_| self.instantiation_node(type_)),
                ),
            )
        }
    }

    /// What a scheme's variable stands for at a use.  A row variable that inference bound to a
    /// row stands for the row: the record type of its fields, ending in the row's own row
    /// variable, or that variable alone when the row adds no fields.  The record that a
    /// variable ends resolves to that row, and to the variable itself when it is not bound to
    /// a row, so other variables are written as before.
    fn instantiation_node(&self, type_: &Type) -> Node {
        match self.state.shallow(type_) {
            Type::Variable(variable) => {
                match self.state.resolve(&Type::record([], Some(variable))) {
                    Type::Record(row) => match (row.fields.is_empty(), row.rest) {
                        (true, Some(rest)) => self.type_node(&Type::Variable(rest)),
                        _ => self.type_node(&Type::Record(row)),
                    },
                    other => self.type_node(&other),
                }
            }
            _ => self.type_node(type_),
        }
    }

    fn term(&self, typed: &Typed) -> Node {
        match typed {
            Typed::Variable {
                id,
                name,
                instantiation,
            } => {
                let head = Node::Name(Key::Variable(*id), Some(name.clone()));
                match self.schemes.get(id) {
                    // A use inside the definition's own group, at the type being generalized
                    Some(scheme) if instantiation.is_empty() => self.instance(
                        head,
                        &scheme
                            .quantified
                            .iter()
                            .map(|(variable, _)| Type::Variable(*variable))
                            .collect::<Vec<_>>(),
                    ),
                    _ => self.instance(head, instantiation),
                }
            }
            Typed::Constructor {
                info,
                instantiation,
            } => self.instance(
                Node::Name(Key::Constructor(info.id), Some(info.name.clone())),
                instantiation,
            ),
            Typed::Primitive {
                primitive,
                instantiation,
            } => self.instance(Node::atom(primitive.name()), instantiation),
            Typed::Module { module, fields } => Node::form(
                "%record",
                fields.iter().map(|(label, instantiation)| {
                    Node::Group(vec![
                        Node::atom(label.to_string()),
                        self.instance(field_node(module, label), instantiation),
                    ])
                }),
            ),
            Typed::ModuleField {
                module,
                label,
                instantiation,
            } => self.instance(field_node(module, label), instantiation),
            Typed::Literal(literal) => Node::atom(literal.to_string()),
            Typed::Apply {
                function,
                arguments,
            } => Node::Group(
                std::iter::once(self.term(function))
                    .chain(arguments.iter().map(|argument| self.term(argument)))
                    .collect(),
            ),
            Typed::Lambda(lambda) => Node::form(
                "%lambda",
                [
                    Node::Group(
                        lambda
                            .parameters
                            .iter()
                            .map(|parameter| self.type_node(parameter))
                            .collect(),
                    ),
                    self.type_node(&lambda.result),
                ]
                .into_iter()
                .chain(lambda.clauses.iter().map(|clause| self.clause(clause))),
            ),
            Typed::Let { groups, body } => Node::form(
                "%let",
                [Node::Group(self.bindings(groups)), self.term(body)],
            ),
            Typed::Record(fields) => Node::form("%record", self.fields(fields)),
            Typed::Field { record, label } => {
                Node::form("%field", [self.term(record), Node::atom(label.to_string())])
            }
            Typed::Update { record, fields } => Node::form(
                "%update",
                std::iter::once(self.term(record)).chain(self.fields(fields)),
            ),
            // The template is written as a string, so its text never has to read as terms
            Typed::Quote { template, splices } => Node::form(
                "%quote",
                std::iter::once(Node::atom(text_literal(&template.to_string())))
                    .chain(splices.iter().map(|splice| self.term(splice))),
            ),
            Typed::Delay(inner) => Node::form("%delay", [self.term(inner)]),
            Typed::Force(inner) => Node::form("%force", [self.term(inner)]),
        }
    }

    fn fields(&self, fields: &[(Symbol, Typed)]) -> Vec<Node> {
        fields
            .iter()
            .map(|(label, value)| {
                Node::Group(vec![Node::atom(label.to_string()), self.term(value)])
            })
            .collect()
    }

    fn clause(&self, clause: &TypedClause) -> Node {
        Node::form(
            "%clause",
            std::iter::once(Node::Group(
                clause.patterns.iter().map(pattern_node).collect(),
            ))
            .chain(clause.guard.iter().map(|(condition, pattern)| {
                Node::form("%when", [self.term(condition), pattern_node(pattern)])
            }))
            .chain([self.term(&clause.body)]),
        )
    }

    /// The definitions of a block's groups: each group split into the definitions that refer
    /// to each other, in the order of their dependencies.
    fn bindings(&self, groups: &[TypedGroup]) -> Vec<Node> {
        groups
            .iter()
            .flat_map(|group| {
                let positions: HashMap<VariableId, usize> = group
                    .definitions
                    .iter()
                    .enumerate()
                    .map(|(position, definition)| (definition.id, position))
                    .collect();
                let references: Vec<BTreeSet<usize>> = group
                    .definitions
                    .iter()
                    .map(|definition| {
                        used_variables(&definition.value)
                            .into_iter()
                            .filter_map(|id| positions.get(&id).copied())
                            .collect()
                    })
                    .collect();
                components(&references)
                    .into_iter()
                    .map(|component| match component.as_slice() {
                        [single] if !references[*single].contains(single) => {
                            self.definition(&group.definitions[*single])
                        }
                        members => Node::form(
                            "%recursive",
                            members
                                .iter()
                                .map(|member| self.definition(&group.definitions[*member])),
                        ),
                    })
                    .collect::<Vec<_>>()
            })
            .collect()
    }

    fn definition(&self, definition: &TypedDefinition) -> Node {
        Node::form(
            "%define",
            [
                Node::Name(Key::Variable(definition.id), Some(definition.name.clone())),
                scheme_node(
                    &definition.scheme,
                    &Key::TypeVariable,
                    self.type_node(&definition.scheme.body),
                ),
                self.term(&definition.value),
            ],
        )
    }
}

/// A field of an earlier module's record, which the certificate assumes like a value of an
/// earlier module.
fn field_node(module: &ModuleId, label: &Symbol) -> Node {
    Node::Name(
        Key::Field(module.clone(), label.clone()),
        Some(label.clone()),
    )
}

fn pattern_node(pattern: &Pattern) -> Node {
    match pattern {
        Pattern::Variable { id, name } => Node::Name(Key::Variable(*id), Some(name.name.clone())),
        Pattern::Wildcard(_) => Node::atom("_"),
        Pattern::Literal(literal, _) => Node::atom(literal.to_string()),
        Pattern::Constructor {
            info, arguments, ..
        } => {
            let head = Node::Name(Key::Constructor(info.id), Some(info.name.clone()));
            if arguments.is_empty() {
                head
            } else {
                Node::Group(
                    std::iter::once(head)
                        .chain(arguments.iter().map(pattern_node))
                        .collect(),
                )
            }
        }
        Pattern::As { id, name, pattern } => Node::form(
            "%as",
            [
                Node::Name(Key::Variable(*id), Some(name.name.clone())),
                pattern_node(pattern),
            ],
        ),
        Pattern::Or { alternatives, .. } => {
            Node::form("%or", alternatives.iter().map(pattern_node))
        }
        Pattern::Annotated { pattern, .. } => pattern_node(pattern),
    }
}

/// The variables a term uses, in order, each once.
fn used_variables(typed: &Typed) -> Vec<VariableId> {
    first_appearances(
        typed
            .descendants()
            .into_iter()
            .filter_map(|inner| match inner {
                Typed::Variable { id, .. } => Some(*id),
                _ => None,
            }),
    )
}

/// Every definition in groups and in the terms inside them.
fn all_definitions<'typed>(
    groups: &'typed [TypedGroup],
    body: &'typed Typed,
) -> Vec<&'typed TypedDefinition> {
    let nested = |typed: &'typed Typed| {
        typed
            .descendants()
            .into_iter()
            .filter_map(|inner| match inner {
                Typed::Let { groups, .. } => Some(groups.iter()),
                _ => None,
            })
            .flatten()
            .flat_map(|group| group.definitions.iter())
            .collect::<Vec<_>>()
    };
    groups
        .iter()
        .flat_map(|group| group.definitions.iter())
        .flat_map(|definition| std::iter::once(definition).chain(nested(&definition.value)))
        .chain(nested(body))
        .collect()
}

/// Every variable that a pattern or definition binds, in groups and the terms inside them.
fn bound_variables(
    groups: &[TypedGroup],
    body: &Typed,
    definitions: &[&TypedDefinition],
) -> HashSet<VariableId> {
    let patterns = |typed: &Typed| {
        typed
            .descendants()
            .into_iter()
            .filter_map(|inner| match inner {
                Typed::Lambda(lambda) => Some(lambda.clone()),
                _ => None,
            })
            .flat_map(|lambda| {
                lambda
                    .clauses
                    .iter()
                    .flat_map(|clause| {
                        clause
                            .patterns
                            .iter()
                            .chain(clause.guard.iter().map(|(_, pattern)| pattern))
                            .flat_map(Pattern::variables)
                            .map(|(_, id)| id)
                    })
                    .collect::<Vec<_>>()
            })
            .collect::<Vec<_>>()
    };
    definitions
        .iter()
        .map(|definition| definition.id)
        .chain(
            groups
                .iter()
                .flat_map(|group| group.definitions.iter())
                .flat_map(|definition| patterns(&definition.value)),
        )
        .chain(patterns(body))
        .collect()
}

/// The schemes of the constructors a certificate may use: those the module declares and
/// those of earlier modules.
fn constructor_schemes<'elaboration>(
    elaboration: &'elaboration Elaboration,
    groups: &[&'elaboration TypedGroup],
) -> HashMap<ConstructorId, &'elaboration Scheme> {
    elaboration
        .environment
        .constructors
        .iter()
        .map(|(id, scheme)| (*id, scheme))
        .chain(
            groups
                .iter()
                .flat_map(|group| group.constructors.iter())
                .map(|(info, scheme)| (info.id, scheme)),
        )
        .collect()
}

/// The `%data` declarations of the data types that nodes mention, and of those that the
/// declarations mention in turn.
fn declarations(nodes: &[Node], schemes: &HashMap<ConstructorId, &Scheme>) -> Vec<Node> {
    /// A data type to declare: its name, arity, and the constructors used, by name
    struct Declared {
        id: TypeId,
        name: Symbol,
        arity: usize,
        constructors: Vec<(ConstructorId, Symbol)>,
    }
    let wanted = |nodes: &[Node]| -> Vec<Declared> {
        let names: Vec<(Key, Option<Symbol>)> = nodes
            .iter()
            .flat_map(Node::names)
            .map(|(key, spelling)| (key.clone(), spelling.cloned()))
            .collect();
        let constructors: Vec<(ConstructorId, Symbol, TypeId, Symbol, usize)> = names
            .iter()
            .filter_map(|(key, spelling)| match key {
                Key::Constructor(id) => schemes.get(id).and_then(|scheme| constructed(scheme)).map(
                    |(data, name, arity)| {
                        (*id, spelling.clone().unwrap_or_default(), data, name, arity)
                    },
                ),
                _ => None,
            })
            .collect();
        let types = names
            .iter()
            .filter_map(|(key, spelling)| match key {
                Key::Data(id, arity) => Some((*id, spelling.clone().unwrap_or_default(), *arity)),
                _ => None,
            })
            .chain(
                constructors
                    .iter()
                    .map(|(_, _, data, name, arity)| (*data, name.clone(), *arity)),
            );
        types.fold(Vec::new(), |found: Vec<Declared>, (id, name, arity)| {
            if found.iter().any(|declared| declared.id == id) {
                found
            } else {
                let used = constructors
                    .iter()
                    .filter(|(_, _, data, _, _)| *data == id)
                    .fold(
                        Vec::new(),
                        |used: Vec<(ConstructorId, Symbol)>, (constructor, spelling, ..)| {
                            if used.iter().any(|(seen, _)| seen == constructor) {
                                used
                            } else {
                                used.into_iter()
                                    .chain([(*constructor, spelling.clone())])
                                    .collect()
                            }
                        },
                    );
                found
                    .into_iter()
                    .chain([Declared {
                        id,
                        name,
                        arity,
                        constructors: used,
                    }])
                    .collect()
            }
        })
    };
    let declaration = |declared: &Declared| -> Node {
        let parameter = |position: usize| Node::Name(Key::Parameter(declared.id, position), None);
        let constructors = declared.constructors.iter().map(|(id, spelling)| {
            let head = Node::Name(Key::Constructor(*id), Some(spelling.clone()));
            let scheme = schemes[id];
            let positions: HashMap<TypeVariable, usize> = scheme
                .quantified
                .iter()
                .enumerate()
                .map(|(position, (variable, _))| (*variable, position))
                .collect();
            let fields = fields_and_result(&scheme.body).0;
            if fields.is_empty() {
                head
            } else {
                Node::Group(
                    std::iter::once(head)
                        .chain(fields.iter().map(|field| {
                            type_node(
                                field,
                                &|variable| {
                                    Key::Parameter(
                                        declared.id,
                                        positions.get(&variable).copied().unwrap_or(usize::MAX),
                                    )
                                },
                                &|rigid| Node::Name(Key::Rigid(rigid.id), Some(rigid.name.clone())),
                            )
                        }))
                        .collect(),
                )
            }
        });
        Node::form(
            "%data",
            [
                Node::Name(
                    Key::Data(declared.id, declared.arity),
                    Some(declared.name.clone()),
                ),
                Node::Group((0..declared.arity).map(parameter).collect()),
            ]
            .into_iter()
            .chain(constructors),
        )
    };
    // Each round declares the data types that the nodes and the declarations so far mention
    std::iter::successors(Some(Vec::<Node>::new()), |declared| {
        let all: Vec<Node> = nodes
            .iter()
            .cloned()
            .chain(declared.iter().cloned())
            .collect();
        let next: Vec<Node> = wanted(&all).iter().map(declaration).collect();
        (next.len() != declared.len()).then_some(next)
    })
    .last()
    .unwrap_or_default()
}

/// The `(%assume name scheme)` bindings of the variables that nodes use but the module does
/// not bind, with the schemes of the earlier modules that define them.
fn assumptions(
    nodes: &[Node],
    bound: &HashSet<VariableId>,
    elaboration: &Elaboration,
) -> Vec<Node> {
    first_appearances(
        nodes
            .iter()
            .flat_map(Node::names)
            .filter_map(|(key, spelling)| match key {
                Key::Variable(id) if !bound.contains(id) => Some((*id, spelling.cloned())),
                _ => None,
            }),
    )
    .into_iter()
    .filter_map(|(id, spelling)| {
        elaboration.environment.values.get(&id).map(|scheme| {
            let variable = |found: TypeVariable| Key::Assumed(id, found);
            assumption(Node::Name(Key::Variable(id), spelling), scheme, &variable)
        })
    })
    .chain(
        first_appearances(
            nodes
                .iter()
                .flat_map(Node::names)
                .filter_map(|(key, _)| match key {
                    Key::Field(module, label) => Some((module.clone(), label.clone())),
                    _ => None,
                }),
        )
        .into_iter()
        .filter_map(|(module, label)| {
            elaboration
                .environment
                .modules
                .get(&module)
                .and_then(|fields| fields.get(&label))
                .map(|scheme| {
                    let variable = |found: TypeVariable| {
                        Key::AssumedField(module.clone(), label.clone(), found)
                    };
                    assumption(field_node(&module, &label), scheme, &variable)
                })
        }),
    )
    .collect()
}

/// The `(%assume name scheme)` binding of a name with a scheme from an earlier module.
fn assumption(name: Node, scheme: &Scheme, variable: &dyn Fn(TypeVariable) -> Key) -> Node {
    let body = type_node(&scheme.body, variable, &|rigid| {
        Node::Name(Key::Rigid(rigid.id), Some(rigid.name.clone()))
    });
    Node::form("%assume", [name, scheme_node(scheme, variable, body)])
}

/// The spelling of every key in a node, in order of first appearance.  A name keeps its own
/// spelling unless an earlier key took it, and then gets the first free suffix `#2`, `#3`, and
/// so on.  Type variables are lettered in order.
fn spellings(node: &Node) -> imbl::HashMap<Key, String> {
    let (spelled, _, _) = node.names().into_iter().fold(
        (imbl::HashMap::new(), imbl::HashSet::new(), 0_usize),
        |(spelled, taken, letters): (
            imbl::HashMap<Key, String>,
            imbl::HashSet<(bool, String)>,
            usize,
        ),
         (key, spelling)| {
            if spelled.contains_key(key) {
                return (spelled, taken, letters);
            }
            let (base, letters) = match spelling {
                Some(spelling) => (spelling.to_string(), letters),
                None => (letter(letters), letters + 1),
            };
            let namespace = key.is_type();
            let chosen = std::iter::once(base.clone())
                .chain((2..).map(|suffix| format!("{base}#{suffix}")))
                .find(|candidate| !taken.contains(&(namespace, candidate.clone())))
                .unwrap_or(base);
            (
                spelled.update(key.clone(), chosen.clone()),
                taken.update((namespace, chosen)),
                letters,
            )
        },
    );
    spelled
}

/// The letters `a` to `z`, then `a1` to `z1`, and so on.
fn letter(index: usize) -> String {
    let letter = char::from(b'a' + u8::try_from(index % 26).unwrap_or(0));
    match index / 26 {
        0 => letter.to_string(),
        round => format!("{letter}{round}"),
    }
}

/// Items in order, each at its first appearance only.
fn first_appearances<T: Clone + Eq + std::hash::Hash>(
    items: impl IntoIterator<Item = T>,
) -> Vec<T> {
    let mut seen = HashSet::new();
    items
        .into_iter()
        .filter(|item| seen.insert(item.clone()))
        .collect()
}

fn render(node: &Node, spelled: &imbl::HashMap<Key, String>) -> String {
    match node {
        Node::Atom(text) => text.clone(),
        Node::Name(key, _) => spelled.get(key).cloned().unwrap_or_default(),
        Node::Group(items) => format!(
            "({})",
            items
                .iter()
                .map(|item| render(item, spelled))
                .collect::<Vec<_>>()
                .join(" ")
        ),
    }
}

impl Elaboration {
    /// The module as explicitly typed kernel terms, as `mlisp expand --typed` prints them.
    pub fn certificate(&self) -> String {
        let definitions = all_definitions(&self.groups, &self.body);
        let printer = Printer::new(self, &definitions);
        let bindings = printer.bindings(&self.groups);
        let body = printer.term(&self.body);
        let terms: Vec<Node> = bindings.iter().cloned().chain([body.clone()]).collect();
        let bound = bound_variables(&self.groups, &self.body, &definitions);
        let assumed = assumptions(&terms, &bound, self);
        let groups: Vec<&TypedGroup> = self
            .groups
            .iter()
            .chain(
                std::iter::once(&*self.body)
                    .chain(
                        self.groups
                            .iter()
                            .flat_map(|group| group.definitions.iter())
                            .map(|definition| &definition.value),
                    )
                    .flat_map(Typed::descendants)
                    .filter_map(|inner| match inner {
                        Typed::Let { groups, .. } => Some(groups.iter()),
                        _ => None,
                    })
                    .flatten(),
            )
            .collect();
        let schemes = constructor_schemes(self, &groups);
        let mentioned: Vec<Node> = terms
            .iter()
            .cloned()
            .chain(assumed.iter().cloned())
            .collect();
        let data = declarations(&mentioned, &schemes);
        let module = Node::form(
            "%let",
            [
                Node::Group(data.into_iter().chain(assumed).chain(bindings).collect()),
                body,
            ],
        );
        render(&module, &spellings(&module))
    }
}
