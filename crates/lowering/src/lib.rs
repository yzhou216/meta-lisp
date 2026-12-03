// SPDX-FileCopyrightText: 2026 Yiyu Zhou <yiyu@yiyuzhou.io>
//
// SPDX-License-Identifier: GPL-3.0-or-later

//! Lowering: resolved modules to a first-order program for native code.
//!
//! Every lambda becomes a function of the uniform calling convention with flat closure
//! conversion: a closure holds the values it captures, and a variable is a local slot, a
//! captured value or another member of the running function's recursive group.  The members
//! of a recursive group share one environment of the values they capture from outside, so the
//! environment never points to the group's own functions.  Calls in tail position are marked,
//! a call of a group's function with as many arguments as it takes is direct, and `decision`
//! gives the decision tree of a match, which code generation follows.

mod code;
mod decision;
mod symbols;

use std::collections::{BTreeSet, HashMap};

use imbl::{OrdMap, Vector};
use meta_lisp_diagnostics::{Diagnostic, Outcome, Span};
use meta_lisp_kernel::{
    ConstructorId, ConstructorInfo, KernelConstructor, Literal, Primitive, VariableId,
};
use meta_lisp_resolver::{
    Clause as ResolvedClause, Group, Lambda, Pattern as ResolvedPattern, ResolvedModule, Term,
};
use meta_lisp_tree::Symbol;

pub use code::{
    Clause, Code, Constructor, Function, FunctionId, MOST_PARAMETERS, Module, Pattern, Program,
    Slot,
};
pub use decision::{Decision, Occurrence, Test, decision};
pub use symbols::{BUNDLED_PACKAGE, Linkage, ModuleName, ModuleSymbols, mangled};

fn unsupported(what: &str, span: Option<&Span>) -> Box<Diagnostic> {
    Box::new(
        Diagnostic::error(
            "native-unsupported",
            format!("native code does not support {what} yet"),
        )
        .at_optional(span.cloned()),
    )
}

/// Where a variable is in the function being lowered.
#[derive(Clone, Copy, Debug)]
enum Place {
    Local(Slot),
    Captured(usize),
    Member(FunctionId),
}

/// The variables of the function being lowered, and its next free slot.  A slot is never
/// reused, so the slots a function needs are the slots it has handed out.
#[derive(Clone, Debug, Default)]
struct Scope {
    places: imbl::HashMap<VariableId, Place>,
    next: Slot,
}

impl Scope {
    /// The scope of a function: its captured values, then its parameters in its first slots.
    fn function(
        captures: &[VariableId],
        members: &[(VariableId, FunctionId)],
        arity: usize,
    ) -> Self {
        let captured = captures
            .iter()
            .enumerate()
            .map(|(index, id)| (*id, Place::Captured(index)));
        let members = members
            .iter()
            .map(|(id, function)| (*id, Place::Member(*function)));
        Self {
            places: captured.chain(members).collect(),
            next: arity,
        }
    }

    fn fresh(&self) -> (Slot, Scope) {
        (
            self.next,
            Scope {
                next: self.next + 1,
                ..self.clone()
            },
        )
    }

    fn bind(&self, id: VariableId, slot: Slot) -> Scope {
        Scope {
            places: self.places.update(id, Place::Local(slot)),
            ..self.clone()
        }
    }

    /// This scope's variables with the slots another scope has handed out since.
    fn advanced_to(&self, later: &Scope) -> Scope {
        Scope {
            next: later.next,
            ..self.clone()
        }
    }

    fn code(&self, id: VariableId, name: &str, span: Option<&Span>) -> Outcome<Code> {
        match self.places.get(&id) {
            Some(Place::Local(slot)) => Ok(Code::Local(*slot)),
            Some(Place::Captured(index)) => Ok(Code::Captured(*index)),
            Some(Place::Member(function)) => Ok(Code::Member(*function)),
            None => Err(Box::new(
                Diagnostic::error(
                    "internal",
                    format!("lowering found `{name}` outside every scope"),
                )
                .at_optional(span.cloned()),
            )),
        }
    }
}

/// What lowering has built so far: the functions, with a place reserved for each function
/// whose body is still being lowered, the constructor descriptors and the record shapes.
#[derive(Clone, Debug)]
struct Output {
    functions: Vector<Option<Function>>,
    constructors: Vector<Constructor>,
    descriptors: OrdMap<ConstructorId, usize>,
    shapes: Vector<Vec<Symbol>>,
    /// The global of every top-level definition lowered so far, which later modules use the
    /// way the interpreter's table of globals lets them
    globals: OrdMap<VariableId, usize>,
    /// The function and arity of every variable bound to a function of a recursive group,
    /// which a call with as many arguments calls directly
    known: OrdMap<VariableId, (FunctionId, usize)>,
}

impl Output {
    fn new() -> Self {
        let kernel = |constructor: KernelConstructor| {
            let info = ConstructorInfo::kernel(constructor);
            Constructor {
                name: info.name.clone(),
                arity: info.arity,
                index: info.index,
            }
        };
        Self {
            functions: Vector::new(),
            constructors: [
                kernel(KernelConstructor::Nil),
                kernel(KernelConstructor::Cons),
            ]
            .into_iter()
            .collect(),
            descriptors: [
                (ConstructorId::Kernel(KernelConstructor::Nil), 0_usize),
                (ConstructorId::Kernel(KernelConstructor::Cons), 1_usize),
            ]
            .into_iter()
            .collect(),
            shapes: Vector::new(),
            globals: OrdMap::new(),
            known: OrdMap::new(),
        }
    }

    fn global(self, id: VariableId) -> (usize, Output) {
        let index = self.globals.len();
        (
            index,
            Output {
                globals: self.globals.update(id, index),
                ..self
            },
        )
    }

    /// A variable's code: its place in the function, or the global of a top-level definition.
    fn variable(
        &self,
        scope: &Scope,
        id: VariableId,
        name: &str,
        span: Option<&Span>,
    ) -> Outcome<Code> {
        match (scope.places.contains_key(&id), self.globals.get(&id)) {
            (false, Some(global)) => Ok(Code::Global(*global)),
            _ => scope.code(id, name, span),
        }
    }

    /// Records that a variable is bound to a function of `arity` parameters.
    fn know(self, id: VariableId, function: FunctionId, arity: usize) -> Output {
        Output {
            known: self.known.update(id, (function, arity)),
            ..self
        }
    }

    fn reserve(self) -> (FunctionId, Output) {
        let id = self.functions.len();
        (
            id,
            Output {
                functions: self.functions + Vector::unit(None),
                ..self
            },
        )
    }

    fn define(self, id: FunctionId, function: Function) -> Output {
        Output {
            functions: self.functions.update(id, Some(function)),
            ..self
        }
    }

    /// The descriptor of a constructor, registering it the first time it is seen.
    fn descriptor(self, info: &ConstructorInfo, _span: Option<&Span>) -> Outcome<(usize, Output)> {
        match self.descriptors.get(&info.id) {
            Some(index) => Ok((*index, self)),
            None => {
                let index = self.constructors.len();
                let constructor = Constructor {
                    name: info.name.clone(),
                    arity: info.arity,
                    index: info.index,
                };
                Ok((
                    index,
                    Output {
                        constructors: self.constructors + Vector::unit(constructor),
                        descriptors: self.descriptors.update(info.id, index),
                        ..self
                    },
                ))
            }
        }
    }

    fn shape(self, labels: Vec<Symbol>) -> (usize, Output) {
        match self.shapes.iter().position(|shape| *shape == labels) {
            Some(index) => (index, self),
            None => (
                self.shapes.len(),
                Output {
                    shapes: self.shapes + Vector::unit(labels),
                    ..self
                },
            ),
        }
    }
}

/// The variables a term refers to that it does not bind itself.
fn free_variables(term: &Term) -> BTreeSet<VariableId> {
    let union = |sets: Vec<BTreeSet<VariableId>>| sets.into_iter().flatten().collect();
    match term {
        Term::Variable { id, .. } => BTreeSet::from([*id]),
        Term::Constructor(..)
        | Term::Primitive(..)
        | Term::PrimitiveRecord(_)
        | Term::Module(_)
        | Term::Literal(..) => BTreeSet::new(),
        Term::Apply {
            function,
            arguments,
            ..
        } => union(
            std::iter::once(free_variables(function))
                .chain(arguments.iter().map(free_variables))
                .collect(),
        ),
        Term::Lambda(lambda) => lambda_free_variables(lambda),
        Term::Let { groups, body } => {
            let bound = groups
                .iter()
                .flat_map(|group| group.functions.iter().chain(&group.values))
                .map(|definition| definition.id)
                .collect::<BTreeSet<_>>();
            union(
                std::iter::once(free_variables(body))
                    .chain(
                        groups
                            .iter()
                            .flat_map(|group| group.functions.iter().chain(&group.values))
                            .map(|definition| free_variables(&definition.value)),
                    )
                    .collect(),
            )
            .difference(&bound)
            .copied()
            .collect()
        }
        Term::Record { fields, .. } => union(
            fields
                .iter()
                .map(|(_, value)| free_variables(value))
                .collect(),
        ),
        Term::Field { record, .. } => free_variables(record),
        Term::Update { record, fields, .. } => union(
            std::iter::once(free_variables(record))
                .chain(fields.iter().map(|(_, value)| free_variables(value)))
                .collect(),
        ),
        Term::Annotate { term, .. } => free_variables(term),
        Term::Quote { splices, .. } => union(splices.iter().map(free_variables).collect()),
        Term::Delay(inner) | Term::Force(inner) => free_variables(inner),
    }
}

fn clause_free_variables(clause: &ResolvedClause) -> BTreeSet<VariableId> {
    let bound = clause
        .patterns
        .iter()
        .chain(clause.guard.iter().map(|guard| &guard.pattern))
        .flat_map(ResolvedPattern::variables)
        .map(|(_, id)| id)
        .collect::<BTreeSet<_>>();
    std::iter::once(free_variables(&clause.body))
        .chain(
            clause
                .guard
                .iter()
                .map(|guard| free_variables(&guard.expression)),
        )
        .flatten()
        .filter(|id| !bound.contains(id))
        .collect()
}

fn lambda_free_variables(lambda: &Lambda) -> BTreeSet<VariableId> {
    lambda
        .clauses
        .iter()
        .flat_map(clause_free_variables)
        .collect()
}

/// Whether a term is a literal, a constructor or a lambda, whose value is computed without
/// effects and is never a lazy value.
fn is_constant(term: &Term) -> bool {
    match term {
        Term::Literal(..) | Term::Constructor(..) | Term::Lambda(_) => true,
        Term::Annotate { term, .. } => is_constant(term),
        _ => false,
    }
}

/// The lambda a definition of a recursive group's function holds.
fn member_lambda(term: &Term) -> Option<&Lambda> {
    match term {
        Term::Lambda(lambda) => Some(lambda),
        Term::Annotate { term, .. } => member_lambda(term),
        _ => None,
    }
}

/// A binding that a block makes before its body.
enum Binder {
    Group {
        environment: Slot,
        captures: Vec<Code>,
        members: Vec<(Slot, FunctionId)>,
    },
    Let {
        slot: Slot,
        value: Code,
    },
    Fill {
        environment: Slot,
        index: usize,
        slot: Slot,
    },
    SetGlobal {
        global: usize,
        slot: Slot,
    },
}

struct Lowering<'program> {
    modules: &'program HashMap<meta_lisp_kernel::ModuleId, usize>,
}

/// Whether a block is a module's top level, whose definitions are globals.
#[derive(Clone, Copy, PartialEq, Eq)]
enum Level {
    Top,
    Inner,
}

/// Lowers a program: its modules in the order they are initialized, every import before the
/// modules that import it, and the index of the module whose `main` it prints.
pub fn lower(modules: &[&ResolvedModule], main: usize) -> Outcome<Program> {
    let indices = modules
        .iter()
        .enumerate()
        .map(|(index, module)| (module.id.clone(), index))
        .collect::<HashMap<_, _>>();
    let lowering = Lowering { modules: &indices };
    let (lowered, output) = modules.iter().try_fold(
        (Vec::new(), Output::new()),
        |(lowered, output), module| -> Outcome<_> {
            let (body, scope, output) = lowering.block(
                &module.groups,
                &module.body,
                Level::Top,
                Scope::default(),
                false,
                output,
            )?;
            Ok((
                lowered
                    .into_iter()
                    .chain([Module {
                        id: module.id.clone(),
                        slots: scope.next,
                        body,
                    }])
                    .collect::<Vec<_>>(),
                output,
            ))
        },
    )?;
    let globals = output.globals.len();
    let functions = output
        .functions
        .into_iter()
        .map(|function| {
            function.ok_or_else(|| {
                Box::new(Diagnostic::error(
                    "internal",
                    "lowering reserved a function it never defined",
                ))
            })
        })
        .collect::<Outcome<Vec<_>>>()?;
    Ok(Program {
        functions,
        modules: lowered,
        constructors: output.constructors.into_iter().collect(),
        shapes: output.shapes.into_iter().collect(),
        main,
        globals,
    })
}

impl Lowering<'_> {
    fn terms(
        &self,
        terms: &[Term],
        scope: Scope,
        output: Output,
    ) -> Outcome<(Vec<Code>, Scope, Output)> {
        terms.iter().try_fold(
            (Vec::new(), scope, output),
            |(codes, scope, output), term| {
                let (code, scope, output) = self.term(term, scope, false, output)?;
                Ok((codes.into_iter().chain([code]).collect(), scope, output))
            },
        )
    }

    /// A term's code.  The scope it returns has the slots the term handed out, and the
    /// variables of the scope it was given.
    fn term(
        &self,
        term: &Term,
        scope: Scope,
        tail: bool,
        output: Output,
    ) -> Outcome<(Code, Scope, Output)> {
        match term {
            Term::Variable { id, name, span } => Ok((
                output.variable(&scope, *id, name, span.as_ref())?,
                scope,
                output,
            )),
            Term::Constructor(info, span) => {
                let (descriptor, output) = output.descriptor(info, span.as_ref())?;
                let code = if info.arity == 0 {
                    Code::Nullary(descriptor)
                } else {
                    Code::ConstructorValue(descriptor)
                };
                Ok((code, scope, output))
            }
            Term::Primitive(primitive, _) => Ok((Code::PrimitiveValue(*primitive), scope, output)),
            Term::PrimitiveRecord(record) => {
                let fields = Primitive::of_record(*record)
                    .map(|(primitive, field)| (Symbol::from(field), primitive))
                    .collect::<std::collections::BTreeMap<_, _>>();
                let (shape, output) = output.shape(fields.keys().cloned().collect());
                let values = fields
                    .values()
                    .map(|primitive| Code::PrimitiveValue(*primitive))
                    .collect();
                Ok((Code::Record { shape, values }, scope, output))
            }
            Term::Module(id) => match self.modules.get(id) {
                Some(index) => Ok((Code::ModuleValue(*index), scope, output)),
                None => Err(Box::new(Diagnostic::error(
                    "internal",
                    format!("the module `{id}` is not part of the program"),
                ))),
            },
            Term::Literal(literal, _) => Ok((
                match literal {
                    Literal::Integer(value) => Code::Integer((**value).clone()),
                    Literal::Float(value) => Code::Float(*value),
                    Literal::Text(value) => Code::Text(value.to_string()),
                },
                scope,
                output,
            )),
            Term::Apply {
                function,
                arguments,
                ..
            } => self.application(function, arguments, scope, tail, output),
            Term::Lambda(lambda) => {
                let (function, captures, scope, output) =
                    self.closure(lambda, "lambda", scope, output)?;
                Ok((Code::Closure { function, captures }, scope, output))
            }
            Term::Let { groups, body } => {
                self.block(groups, body, Level::Inner, scope, tail, output)
            }

            Term::Record { fields, .. } => {
                // Fields are computed in the order they are written, as in the interpreter,
                // and stored in the order of their labels
                let (values, scope, output) = self.terms(
                    &fields
                        .iter()
                        .map(|(_, value)| value.clone())
                        .collect::<Vec<_>>(),
                    scope,
                    output,
                )?;
                let (slots, scope) =
                    values
                        .iter()
                        .fold((Vec::new(), scope), |(slots, scope), _| {
                            let (slot, scope) = scope.fresh();
                            (slots.into_iter().chain([slot]).collect::<Vec<_>>(), scope)
                        });
                let order = fields
                    .iter()
                    .zip(&slots)
                    .map(|((label, _), slot)| (label.clone(), *slot))
                    .collect::<std::collections::BTreeMap<_, _>>();
                let (shape, output) = output.shape(order.keys().cloned().collect());
                let record = Code::Record {
                    shape,
                    values: order.values().map(|slot| Code::Local(*slot)).collect(),
                };
                let code = slots
                    .iter()
                    .zip(values)
                    .rev()
                    .fold(record, |body, (slot, value)| Code::Let {
                        slot: *slot,
                        value: Box::new(value),
                        body: Box::new(body),
                    });
                Ok((code, scope, output))
            }
            Term::Field { record, label, .. } => match &**record {
                Term::PrimitiveRecord(kernel) => Primitive::of_record(*kernel)
                    .find(|(_, field)| **field == **label)
                    .map(|(primitive, _)| {
                        (
                            Code::PrimitiveValue(primitive),
                            scope.clone(),
                            output.clone(),
                        )
                    })
                    .ok_or_else(|| {
                        Box::new(Diagnostic::error(
                            "internal",
                            format!("`{label}` is not a field of the kernel record"),
                        ))
                    }),
                _ => {
                    let (record, scope, output) = self.term(record, scope, false, output)?;
                    Ok((
                        Code::Field {
                            record: Box::new(record),
                            label: label.clone(),
                        },
                        scope,
                        output,
                    ))
                }
            },
            Term::Update { record, fields, .. } => {
                let (record, scope, output) = self.term(record, scope, false, output)?;
                let (values, scope, output) = self.terms(
                    &fields
                        .iter()
                        .map(|(_, value)| value.clone())
                        .collect::<Vec<_>>(),
                    scope,
                    output,
                )?;
                Ok((
                    Code::Update {
                        record: Box::new(record),
                        fields: fields
                            .iter()
                            .map(|(label, _)| label.clone())
                            .zip(values)
                            .collect(),
                    },
                    scope,
                    output,
                ))
            }
            Term::Annotate { term, .. } => self.term(term, scope, tail, output),
            // The library defines functions on syntax trees for macros, which run in the
            // interpreter, so a quotation in native code only fails if it runs
            Term::Quote { .. } => Ok((
                Code::Unsupported("native code does not support quotations yet".to_owned()),
                scope,
                output,
            )),
            // A lazy constant needs no thunk, since forcing a value that is not a thunk gives
            // the value itself
            Term::Delay(inner) if is_constant(inner) => self.term(inner, scope, false, output),
            Term::Delay(inner) => {
                let free = free_variables(inner)
                    .into_iter()
                    .filter(|id| scope.places.contains_key(id))
                    .collect::<Vec<_>>();
                let captures = free
                    .iter()
                    .map(|id| scope.code(*id, "a captured value", None))
                    .collect::<Outcome<Vec<_>>>()?;
                let (function, output) = output.reserve();
                let (body, inner_scope, output) =
                    self.term(inner, Scope::function(&free, &[], 0), true, output)?;
                let output = output.define(
                    function,
                    Function {
                        name: "thunk".to_owned(),
                        arity: 0,
                        slots: inner_scope.next,
                        body,
                    },
                );
                Ok((Code::Thunk { function, captures }, scope, output))
            }
            Term::Force(inner) => {
                let (inner, scope, output) = self.term(inner, scope, false, output)?;
                Ok((Code::Force(Box::new(inner)), scope, output))
            }
        }
    }

    /// A block: its groups in order, then its body.
    fn block(
        &self,
        groups: &[Group],
        body: &Term,
        level: Level,
        scope: Scope,
        tail: bool,
        output: Output,
    ) -> Outcome<(Code, Scope, Output)> {
        let (binders, inner, output) = groups.iter().try_fold(
            (Vec::new(), scope.clone(), output),
            |(binders, scope, output), group| {
                let (more, scope, output) = self.group(group, level, scope, output)?;
                Ok::<_, Box<Diagnostic>>((
                    binders.into_iter().chain(more).collect::<Vec<_>>(),
                    scope,
                    output,
                ))
            },
        )?;
        let (body, inner, output) = self.term(body, inner, tail, output)?;
        let code = binders
            .into_iter()
            .rev()
            .fold(body, |body, binder| match binder {
                Binder::Group {
                    environment,
                    captures,
                    members,
                } => Code::Group {
                    environment,
                    captures,
                    members,
                    body: Box::new(body),
                },
                Binder::Let { slot, value } => Code::Let {
                    slot,
                    value: Box::new(value),
                    body: Box::new(body),
                },
                Binder::Fill {
                    environment,
                    index,
                    slot,
                } => Code::Fill {
                    environment,
                    index,
                    slot,
                    body: Box::new(body),
                },
                Binder::SetGlobal { global, slot } => Code::SetGlobal {
                    global,
                    slot,
                    body: Box::new(body),
                },
            });
        Ok((code, scope.advanced_to(&inner), output))
    }

    fn application(
        &self,
        function: &Term,
        arguments: &[Term],
        scope: Scope,
        tail: bool,
        output: Output,
    ) -> Outcome<(Code, Scope, Output)> {
        // A call of more arguments than the calling convention passes applies the result of
        // the first ones to the rest
        if arguments.len() > MOST_PARAMETERS {
            let (first, rest) = arguments.split_at(MOST_PARAMETERS);
            let (inner, scope, output) = self.application(function, first, scope, false, output)?;
            let (rest, scope, output) = self.terms(rest, scope, output)?;
            return Ok((
                Code::Apply {
                    function: Box::new(inner),
                    arguments: rest,
                    tail,
                },
                scope,
                output,
            ));
        }
        let saturated_primitive = match function {
            Term::Primitive(primitive, _) if primitive.arity() == arguments.len() => {
                Some(*primitive)
            }
            Term::Field { record, label, .. } => match &**record {
                Term::PrimitiveRecord(kernel) => Primitive::of_record(*kernel)
                    .find(|(_, field)| **field == **label)
                    .map(|(primitive, _)| primitive)
                    .filter(|primitive| primitive.arity() == arguments.len()),
                _ => None,
            },
            _ => None,
        };
        if let Some(primitive) = saturated_primitive {
            let (arguments, scope, output) = self.terms(arguments, scope, output)?;
            return Ok((Code::Primitive(primitive, arguments), scope, output));
        }
        // A function of a recursive group is called directly, and a member of the running
        // function's own group with the running function's closure, which shares its
        // environment
        if let Term::Variable { id, name, span } = function
            && let Some(&(known, arity)) = output.known.get(id)
            && arity == arguments.len()
        {
            let closure = match scope.places.get(id) {
                Some(Place::Member(_)) => Code::OwnClosure,
                _ => output.variable(&scope, *id, name, span.as_ref())?,
            };
            let (arguments, scope, output) = self.terms(arguments, scope, output)?;
            return Ok((
                Code::Call {
                    function: known,
                    closure: Box::new(closure),
                    arguments,
                    tail,
                },
                scope,
                output,
            ));
        }
        if let Term::Constructor(info, span) = function
            && info.arity == arguments.len()
            && info.arity > 0
        {
            let (descriptor, output) = output.descriptor(info, span.as_ref())?;
            let (arguments, scope, output) = self.terms(arguments, scope, output)?;
            return Ok((Code::Construct(descriptor, arguments), scope, output));
        }
        let (function, scope, output) = self.term(function, scope, false, output)?;
        let (arguments, scope, output) = self.terms(arguments, scope, output)?;
        Ok((
            Code::Apply {
                function: Box::new(function),
                arguments,
                tail,
            },
            scope,
            output,
        ))
    }

    /// A closure of a lambda: its function and the values it captures from the scope.
    fn closure(
        &self,
        lambda: &Lambda,
        name: &str,
        scope: Scope,
        output: Output,
    ) -> Outcome<(FunctionId, Vec<Code>, Scope, Output)> {
        let free = lambda_free_variables(lambda)
            .into_iter()
            .filter(|id| scope.places.contains_key(id))
            .collect::<Vec<_>>();
        let captures = free
            .iter()
            .map(|id| scope.code(*id, "a captured value", None))
            .collect::<Outcome<Vec<_>>>()?;
        let (function, output) = output.reserve();
        let output = self.function(
            function,
            name,
            &lambda.clauses,
            lambda.arity,
            &free,
            &[],
            0,
            output,
        )?;
        Ok((function, captures, scope, output))
    }

    /// Defines the reserved function `id` for clauses of `arity` parameters.  A lambda of more
    /// parameters than the calling convention passes is split: the function takes the first
    /// ones and returns a closure of the next function, which captures this one's captured
    /// values, its recursive group's functions as values, and the parameters so far.
    /// `earlier` parameters were taken that way by outer functions, and come after the
    /// captured values.
    #[allow(clippy::too_many_arguments)]
    fn function(
        &self,
        id: FunctionId,
        name: &str,
        clauses: &[ResolvedClause],
        arity: usize,
        captures: &[VariableId],
        members: &[(VariableId, FunctionId)],
        earlier: usize,
        output: Output,
    ) -> Outcome<Output> {
        let here = arity.min(MOST_PARAMETERS);
        let scope = Scope::function(captures, members, here);
        let (body, scope, output) = if arity > MOST_PARAMETERS {
            // The next function does not share the group's environment, so the group's
            // functions become captured values for it
            let inner_captures = captures
                .iter()
                .copied()
                .chain(members.iter().map(|(id, _)| *id))
                .collect::<Vec<_>>();
            let (inner, output) = output.reserve();
            let output = self.function(
                inner,
                name,
                clauses,
                arity - here,
                &inner_captures,
                &[],
                earlier + here,
                output,
            )?;
            let captured = (0..captures.len())
                .map(Code::Captured)
                .chain(members.iter().map(|(_, function)| Code::Member(*function)))
                .chain((0..earlier).map(|index| Code::Captured(captures.len() + index)))
                .chain((0..here).map(Code::Local))
                .collect();
            (
                Code::Closure {
                    function: inner,
                    captures: captured,
                },
                scope,
                output,
            )
        } else {
            let scrutinees = (0..earlier)
                .map(|index| Code::Captured(captures.len() + index))
                .chain((0..here).map(Code::Local))
                .collect();
            let (clauses, scope, output) = self.clauses(clauses, scope, output)?;
            (
                Code::Match {
                    scrutinees,
                    clauses,
                    tail: true,
                },
                scope,
                output,
            )
        };
        Ok(output.define(
            id,
            Function {
                name: name.to_owned(),
                arity: here,
                slots: scope.next,
                body,
            },
        ))
    }

    fn clauses(
        &self,
        clauses: &[ResolvedClause],
        scope: Scope,
        output: Output,
    ) -> Outcome<(Vec<Clause>, Scope, Output)> {
        clauses.iter().try_fold(
            (Vec::new(), scope, output),
            |(lowered, scope, output), clause| {
                let (patterns, inner) = clause.patterns.iter().try_fold(
                    (Vec::new(), scope.clone()),
                    |(patterns, inner), pattern| {
                        let (pattern, inner) = self.pattern(pattern, inner, false)?;
                        Ok::<_, Box<Diagnostic>>((
                            patterns.into_iter().chain([pattern]).collect::<Vec<_>>(),
                            inner,
                        ))
                    },
                )?;
                let (patterns, inner, output) = patterns.into_iter().try_fold(
                    (Vec::new(), inner, output),
                    |(patterns, inner, output), pattern| {
                        let (pattern, output) = self.descriptors(pattern, output)?;
                        Ok::<_, Box<Diagnostic>>((
                            patterns.into_iter().chain([pattern]).collect::<Vec<_>>(),
                            inner,
                            output,
                        ))
                    },
                )?;
                let (guard, inner, output) = match &clause.guard {
                    None => (None, inner, output),
                    Some(guard) => {
                        let (expression, inner, output) =
                            self.term(&guard.expression, inner, false, output)?;
                        let (pattern, inner) = self.pattern(&guard.pattern, inner, false)?;
                        let (pattern, output) = self.descriptors(pattern, output)?;
                        (Some((expression, pattern)), inner, output)
                    }
                };
                let (body, inner, output) = self.term(&clause.body, inner, true, output)?;
                Ok((
                    lowered
                        .into_iter()
                        .chain([Clause {
                            patterns,
                            guard,
                            body,
                        }])
                        .collect::<Vec<_>>(),
                    scope.advanced_to(&inner),
                    output,
                ))
            },
        )
    }

    /// A pattern, with a slot for each variable it binds.  The alternatives of an or-pattern
    /// bind the same variables, so the later ones reuse the slots of the first.
    fn pattern(
        &self,
        pattern: &ResolvedPattern,
        scope: Scope,
        reuse: bool,
    ) -> Outcome<(PendingPattern, Scope)> {
        let bind = |id: VariableId, scope: Scope| match (reuse, scope.places.get(&id)) {
            (true, Some(Place::Local(slot))) => (*slot, scope),
            _ => {
                let (slot, scope) = scope.fresh();
                (slot, scope.bind(id, slot))
            }
        };
        match pattern {
            ResolvedPattern::Variable { id, .. } => {
                let (slot, scope) = bind(*id, scope);
                Ok((PendingPattern::Ready(Pattern::Bind(slot)), scope))
            }
            ResolvedPattern::Wildcard(_) => Ok((PendingPattern::Ready(Pattern::Wildcard), scope)),
            ResolvedPattern::Literal(literal, _) => Ok((
                PendingPattern::Ready(match literal {
                    Literal::Integer(value) => Pattern::Integer((**value).clone()),
                    Literal::Float(value) => Pattern::Float(*value),
                    Literal::Text(value) => Pattern::Text(value.to_string()),
                }),
                scope,
            )),
            ResolvedPattern::Constructor {
                info,
                arguments,
                span,
            } => {
                let (arguments, scope) = arguments.iter().try_fold(
                    (Vec::new(), scope),
                    |(arguments, scope), argument| {
                        let (argument, scope) = self.pattern(argument, scope, reuse)?;
                        Ok::<_, Box<Diagnostic>>((
                            arguments.into_iter().chain([argument]).collect::<Vec<_>>(),
                            scope,
                        ))
                    },
                )?;
                Ok((
                    PendingPattern::Constructor {
                        info: info.clone(),
                        span: span.clone(),
                        arguments,
                    },
                    scope,
                ))
            }
            ResolvedPattern::As { id, pattern, .. } => {
                let (slot, scope) = bind(*id, scope);
                let (inner, scope) = self.pattern(pattern, scope, reuse)?;
                Ok((PendingPattern::As(slot, Box::new(inner)), scope))
            }
            ResolvedPattern::Or { alternatives, .. } => {
                let (alternatives, scope) = alternatives.iter().enumerate().try_fold(
                    (Vec::new(), scope),
                    |(alternatives, scope), (index, alternative)| {
                        let (alternative, scope) =
                            self.pattern(alternative, scope, reuse || index > 0)?;
                        Ok::<_, Box<Diagnostic>>((
                            alternatives
                                .into_iter()
                                .chain([alternative])
                                .collect::<Vec<_>>(),
                            scope,
                        ))
                    },
                )?;
                Ok((PendingPattern::Or(alternatives), scope))
            }
            ResolvedPattern::Annotated { pattern, .. } => self.pattern(pattern, scope, reuse),
        }
    }

    /// A pattern with the descriptors of its constructors registered.
    fn descriptors(&self, pattern: PendingPattern, output: Output) -> Outcome<(Pattern, Output)> {
        match pattern {
            PendingPattern::Ready(pattern) => Ok((pattern, output)),
            PendingPattern::Constructor {
                info,
                span,
                arguments,
            } => {
                let (descriptor, output) = output.descriptor(&info, span.as_ref())?;
                let (arguments, output) = arguments.into_iter().try_fold(
                    (Vec::new(), output),
                    |(arguments, output), argument| {
                        let (argument, output) = self.descriptors(argument, output)?;
                        Ok::<_, Box<Diagnostic>>((
                            arguments.into_iter().chain([argument]).collect::<Vec<_>>(),
                            output,
                        ))
                    },
                )?;
                Ok((
                    Pattern::Constructor {
                        descriptor,
                        arguments,
                    },
                    output,
                ))
            }
            PendingPattern::As(slot, inner) => {
                let (inner, output) = self.descriptors(*inner, output)?;
                Ok((Pattern::As(slot, Box::new(inner)), output))
            }
            PendingPattern::Or(alternatives) => {
                let (alternatives, output) = alternatives.into_iter().try_fold(
                    (Vec::new(), output),
                    |(alternatives, output), alternative| {
                        let (alternative, output) = self.descriptors(alternative, output)?;
                        Ok::<_, Box<Diagnostic>>((
                            alternatives
                                .into_iter()
                                .chain([alternative])
                                .collect::<Vec<_>>(),
                            output,
                        ))
                    },
                )?;
                Ok((Pattern::Or(alternatives), output))
            }
        }
    }

    /// The bindings of one recursive group: its functions, which share an environment, and
    /// then its other values in order.  The functions may use the group's values, as the
    /// interpreter's group cells allow, so the environment has a place for each such value,
    /// filled once the value is computed.
    fn group(
        &self,
        group: &Group,
        level: Level,
        scope: Scope,
        output: Output,
    ) -> Outcome<(Vec<Binder>, Scope, Output)> {
        let (functions, output) =
            group
                .functions
                .iter()
                .fold((Vec::new(), output), |(functions, output), definition| {
                    let (id, output) = output.reserve();
                    (
                        functions
                            .into_iter()
                            .chain([(definition, id)])
                            .collect::<Vec<_>>(),
                        output,
                    )
                });
        let members = functions
            .iter()
            .map(|(definition, id)| (definition.id, *id))
            .collect::<Vec<_>>();
        let member_ids = members.iter().map(|(id, _)| *id).collect::<BTreeSet<_>>();
        let value_ids = group
            .values
            .iter()
            .map(|definition| definition.id)
            .collect::<BTreeSet<_>>();
        let lambdas = functions
            .iter()
            .map(|(definition, _)| {
                member_lambda(&definition.value).ok_or_else(|| {
                    unsupported(
                        "a recursive group whose function is not a lambda",
                        definition.span.as_ref(),
                    )
                })
            })
            .collect::<Outcome<Vec<_>>>()?;
        let output = functions.iter().zip(&lambdas).fold(
            output,
            |output, ((definition, function), lambda)| {
                if (1..=MOST_PARAMETERS).contains(&lambda.arity) {
                    output.know(definition.id, *function, lambda.arity)
                } else {
                    output
                }
            },
        );
        let free = lambdas
            .iter()
            .flat_map(|lambda| lambda_free_variables(lambda))
            .filter(|id| {
                !member_ids.contains(id)
                    && (value_ids.contains(id) || scope.places.contains_key(id))
            })
            .collect::<BTreeSet<_>>()
            .into_iter()
            .collect::<Vec<_>>();
        let captures = free
            .iter()
            .map(|id| {
                if value_ids.contains(id) {
                    Ok(Code::Unfilled)
                } else {
                    scope.code(*id, "a captured value", None)
                }
            })
            .collect::<Outcome<Vec<_>>>()?;
        let output = functions.iter().zip(&lambdas).try_fold(
            output,
            |output, ((definition, id), lambda)| {
                self.function(
                    *id,
                    &definition.name,
                    &lambda.clauses,
                    lambda.arity,
                    &free,
                    &members,
                    0,
                    output,
                )
            },
        )?;
        let (environment, scope) = scope.fresh();
        let (slots, scope) =
            members
                .iter()
                .fold((Vec::new(), scope), |(slots, scope), (id, function)| {
                    let (slot, scope) = scope.fresh();
                    (
                        slots
                            .into_iter()
                            .chain([(slot, *function)])
                            .collect::<Vec<_>>(),
                        scope.bind(*id, slot),
                    )
                });
        let has_functions = !slots.is_empty();
        let (member_globals, output) = if level == Level::Top {
            members.iter().zip(&slots).fold(
                (Vec::new(), output),
                |(binders, output), ((id, _), (slot, _))| {
                    let (global, output) = output.global(*id);
                    (
                        binders
                            .into_iter()
                            .chain([Binder::SetGlobal {
                                global,
                                slot: *slot,
                            }])
                            .collect::<Vec<_>>(),
                        output,
                    )
                },
            )
        } else {
            (Vec::new(), output)
        };
        let group_binder = has_functions
            .then_some(Binder::Group {
                environment,
                captures,
                members: slots,
            })
            .into_iter()
            .chain(member_globals)
            .collect::<Vec<_>>();
        let (values, scope, output) = group.values.iter().try_fold(
            (Vec::new(), scope, output),
            |(values, scope, output), definition| {
                let (value, scope, output) = self.term(&definition.value, scope, false, output)?;
                let (slot, scope) = scope.fresh();
                let fill = free
                    .iter()
                    .position(|id| *id == definition.id)
                    .filter(|_| has_functions)
                    .map(|index| Binder::Fill {
                        environment,
                        index,
                        slot,
                    });
                let (global, output) = if level == Level::Top {
                    let (global, output) = output.global(definition.id);
                    (Some(Binder::SetGlobal { global, slot }), output)
                } else {
                    (None, output)
                };
                Ok::<_, Box<Diagnostic>>((
                    values
                        .into_iter()
                        .chain([Binder::Let { slot, value }])
                        .chain(fill)
                        .chain(global)
                        .collect::<Vec<_>>(),
                    scope.bind(definition.id, slot),
                    output,
                ))
            },
        )?;
        Ok((
            group_binder.into_iter().chain(values).collect(),
            scope,
            output,
        ))
    }
}

/// A pattern whose constructors still need descriptors.
enum PendingPattern {
    Ready(Pattern),
    Constructor {
        info: std::sync::Arc<ConstructorInfo>,
        span: Option<Span>,
        arguments: Vec<PendingPattern>,
    },
    As(Slot, Box<PendingPattern>),
    Or(Vec<PendingPattern>),
}
