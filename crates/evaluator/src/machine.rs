// SPDX-FileCopyrightText: 2026 Yiyu Zhou <yiyu@yiyuzhou.io>
//
// SPDX-License-Identifier: GPL-3.0-or-later

//! A CEK-style abstract machine.  Its continuation is a persistent linked list of frames on the
//! heap, so recursion that is not a tail call grows the heap rather than the Rust stack, and a
//! call in tail position pushes no frame at all.

use std::{
    fmt,
    ops::ControlFlow,
    sync::{
        Arc, OnceLock,
        atomic::{AtomicUsize, Ordering},
    },
};

use imbl::{HashMap, OrdMap};
use meta_lisp_diagnostics::Span;
use meta_lisp_kernel::{
    ConstructorId, ConstructorInfo, KernelConstructor, KernelType, Literal, ModuleId, Primitive,
};
use meta_lisp_resolver::{Group, Lambda, Pattern, Term};
use meta_lisp_tree::{Integer, ScopeSet, Symbol, Syntax, SyntaxKind};

use crate::{
    environment::{Environment, GroupInstance},
    primitives::{self, Failure},
    value::{Function, Thunk, Value, compare},
};

/// Why evaluation stopped without a value.  Nothing in a program can catch it.
#[derive(Clone, Debug)]
pub struct Abort {
    pub message: String,
    pub span: Option<Span>,
}

/// What every evaluation can reach besides its environment: the records of compiled modules and
/// the top-level values of every module, which templates from one module may refer to, and,
/// while a macro runs, the scope at its call.
#[derive(Clone, Debug, Default)]
pub struct Context {
    pub modules: HashMap<ModuleId, Value>,
    pub globals: Environment,
    pub call_site: Option<Arc<dyn CallSite>>,
    /// When present, each evaluation raises it to the most frames that its continuation held at
    /// once, so that a test can check that tail calls take no frames
    pub deepest_continuation: Option<Arc<AtomicUsize>>,
}

impl Context {
    /// Records how deep the continuation of one evaluation grew, when someone asked.
    fn record_depth(&self, deepest: usize) {
        if let Some(recorded) = &self.deepest_continuation {
            recorded.fetch_max(deepest, Ordering::Relaxed);
        }
    }
}

/// The scope at a macro call, which answers what names mean there.  The driver gives it to the
/// evaluation of a macro, and the primitives on a `Context` ask it.
pub trait CallSite: fmt::Debug + Send + Sync {
    /// Whether the name resolves at the call
    fn is_bound(&self, name: &Syntax) -> bool;
    /// Whether the name resolves to a constructor at the call
    fn is_constructor(&self, name: &Syntax) -> bool;
    /// Whether both names resolve to the same binding at the call
    fn same_binding(&self, first: &Syntax, second: &Syntax) -> bool;
}

/// A primitive that asks the scope at the macro call, which only a running macro has.
fn call_site_primitive(
    primitive: Primitive,
    arguments: &[Value],
    context: &Context,
) -> Option<Result<Value, Failure>> {
    let answer = |holds: bool| Ok(Value::Integer(Arc::new(Integer::from(u8::from(holds)))));
    let call_site = || {
        context.call_site.as_ref().ok_or_else(|| {
            Failure::Abort(format!(
                "`{}` describes a macro call, so it only works while a macro runs",
                primitive.name()
            ))
        })
    };
    match (primitive, arguments) {
        (Primitive::IsBound, [_, Value::Syntax(name)]) => {
            Some(call_site().and_then(|site| answer(site.is_bound(name))))
        }
        (Primitive::IsConstructor, [_, Value::Syntax(name)]) => {
            Some(call_site().and_then(|site| answer(site.is_constructor(name))))
        }
        (Primitive::SameBinding, [_, Value::Syntax(first), Value::Syntax(second)]) => {
            Some(call_site().and_then(|site| answer(site.same_binding(first, second))))
        }
        _ => None,
    }
}

#[derive(Clone)]
enum Frame {
    /// The function is evaluated; its arguments come next
    Function {
        arguments: Arc<[Term]>,
        environment: Environment,
        span: Option<Span>,
    },
    /// Some arguments are evaluated
    Arguments {
        function: Value,
        values: Vec<Value>,
        arguments: Arc<[Term]>,
        environment: Environment,
        span: Option<Span>,
    },
    /// A call used only some of its arguments; the result takes the rest
    Rest {
        arguments: Vec<Value>,
        span: Option<Span>,
    },
    /// A clause's guard is being evaluated
    Guard {
        lambda: Arc<Lambda>,
        base: Environment,
        bound: Environment,
        arguments: Arc<[Value]>,
        clause: usize,
        span: Option<Span>,
    },
    /// A value of a recursive group is being evaluated
    Value {
        groups: Arc<[Group]>,
        group: usize,
        value: usize,
        instance: Arc<GroupInstance>,
        environment: Environment,
        body: Arc<Term>,
    },
    Record {
        fields: Arc<[(Symbol, Term)]>,
        values: OrdMap<Symbol, Value>,
        environment: Environment,
    },
    Field {
        label: Symbol,
        span: Option<Span>,
    },
    /// Splices of a quote, evaluated in order
    Splices {
        template: Syntax,
        splices: Arc<[Term]>,
        values: Vec<Value>,
        environment: Environment,
    },
    /// A value to force when it is a thunk
    Force,
    /// A thunk being computed, which remembers its value
    Memoize(Arc<Thunk>),
    UpdateRecord {
        fields: Arc<[(Symbol, Term)]>,
        environment: Environment,
        span: Option<Span>,
    },
    UpdateField {
        record: OrdMap<Symbol, Value>,
        fields: Arc<[(Symbol, Term)]>,
        done: usize,
        environment: Environment,
        span: Option<Span>,
    },
}

/// The continuation: frames to return through, as a persistent list, and how many it holds.
#[derive(Clone)]
struct Continuation {
    frames: Option<Arc<(Frame, Continuation)>>,
    depth: usize,
}

impl Continuation {
    fn empty() -> Self {
        Self {
            frames: None,
            depth: 0,
        }
    }

    fn push(&self, frame: Frame) -> Self {
        Self {
            frames: Some(Arc::new((frame, self.clone()))),
            depth: self.depth + 1,
        }
    }

    fn pop(&self) -> Option<(Frame, Continuation)> {
        self.frames
            .as_ref()
            .map(|link| (link.0.clone(), link.1.clone()))
    }
}

enum Control {
    Evaluate(Term, Environment),
    Return(Value),
    Apply {
        function: Value,
        arguments: Vec<Value>,
        span: Option<Span>,
    },
    Match {
        lambda: Arc<Lambda>,
        base: Environment,
        arguments: Arc<[Value]>,
        clause: usize,
        span: Option<Span>,
    },
}

struct Machine {
    control: Control,
    continuation: Continuation,
}

fn abort(message: impl Into<String>, span: Option<&Span>) -> Abort {
    Abort {
        message: message.into(),
        span: span.cloned(),
    }
}

fn internal(message: impl Into<String>, span: Option<&Span>) -> Abort {
    abort(format!("internal error: {}", message.into()), span)
}

/// Evaluates a term to a value.
pub fn run(term: &Term, environment: Environment, context: &Context) -> Result<Value, Abort> {
    let start = Machine {
        control: Control::Evaluate(term.clone(), environment),
        continuation: Continuation::empty(),
    };
    drive(start, context, std::iter::repeat(()))
        .break_value()
        .expect("an endless fold only stops by breaking")
}

/// Steps a machine until it finishes or the budget runs out, one step for each item of the
/// budget, and records in the context the most frames that its continuation held at once.  It
/// gives the result, or the machine as it was when the budget ran out.
fn drive(
    start: Machine,
    context: &Context,
    budget: impl IntoIterator,
) -> ControlFlow<Result<Value, Abort>, Machine> {
    let stopped = budget
        .into_iter()
        .try_fold((start, 0), |(machine, deepest), _| {
            let deepest = machine.continuation.depth.max(deepest);
            match step(machine, context) {
                Ok(Step::Continue(next)) => ControlFlow::Continue((next, deepest)),
                Ok(Step::Done(value)) => ControlFlow::Break((Ok(value), deepest)),
                Err(error) => ControlFlow::Break((Err(error), deepest)),
            }
        });
    let (stopped, deepest) = match stopped {
        ControlFlow::Break((result, deepest)) => (ControlFlow::Break(result), deepest),
        ControlFlow::Continue((machine, deepest)) => (ControlFlow::Continue(machine), deepest),
    };
    context.record_depth(deepest);
    stopped
}

/// Evaluates the groups of a block in order, and returns the environment they build.
pub fn run_groups(
    groups: &[Group],
    environment: Environment,
    context: &Context,
) -> Result<Environment, Abort> {
    groups.iter().try_fold(environment, |environment, group| {
        let instance = instance(group, environment);
        group.values.iter().enumerate().try_fold(
            instance.environment(),
            |environment, (index, definition)| {
                let value = run(&definition.value, environment.clone(), context)?;
                let _ = instance.values[index].1.set(value.clone());
                Ok(environment.update(definition.id, value))
            },
        )
    })
}

fn instance(group: &Group, environment: Environment) -> Arc<GroupInstance> {
    GroupInstance::new(
        environment,
        group
            .functions
            .iter()
            .map(|definition| match definition.value.lambda() {
                Some(lambda) => (definition.id, lambda.clone()),
                None => unreachable!("the resolver puts only lambdas among a group's functions"),
            })
            .collect(),
        group
            .values
            .iter()
            .map(|definition| (definition.id, OnceLock::new()))
            .collect(),
    )
}

enum Step {
    Continue(Machine),
    Done(Value),
}

fn evaluate(term: Term, environment: Environment, continuation: Continuation) -> Step {
    Step::Continue(Machine {
        control: Control::Evaluate(term, environment),
        continuation,
    })
}

fn give(value: Value, continuation: Continuation) -> Step {
    Step::Continue(Machine {
        control: Control::Return(value),
        continuation,
    })
}

fn step(machine: Machine, context: &Context) -> Result<Step, Abort> {
    let continuation = machine.continuation;
    match machine.control {
        Control::Evaluate(term, environment) => {
            evaluate_term(term, environment, continuation, context)
        }
        Control::Return(value) => match continuation.pop() {
            None => Ok(Step::Done(value)),
            Some((frame, rest)) => resume(frame, value, rest),
        },
        Control::Apply {
            function,
            arguments,
            span,
        } => apply(function, arguments, span, continuation, context),
        Control::Match {
            lambda,
            base,
            arguments,
            clause,
            span,
        } => select_clause(lambda, base, arguments, clause, span, continuation),
    }
}

fn evaluate_term(
    term: Term,
    environment: Environment,
    continuation: Continuation,
    context: &Context,
) -> Result<Step, Abort> {
    match term {
        Term::Variable { id, name, span } => environment
            .get(&id)
            .or_else(|| context.globals.get(&id))
            .map(|value| give(value, continuation.clone()))
            // The resolver computes each value of a group after every value that it can reach,
            // so no well-formed program reads a value before it is computed
            .ok_or_else(|| {
                internal(
                    format!("`{name}` is used before its value is computed"),
                    span.as_ref(),
                )
            }),
        Term::Constructor(info, _) => {
            let value = if info.arity == 0 {
                Value::constructed(info, Vec::new())
            } else {
                Value::Function(Arc::new(Function::Constructor(info)))
            };
            Ok(give(value, continuation))
        }
        Term::Primitive(primitive, _) => Ok(give(
            Value::Function(Arc::new(Function::Primitive(primitive))),
            continuation,
        )),
        Term::PrimitiveRecord(record) => Ok(give(primitive_record(record), continuation)),
        Term::Module(id) => context
            .modules
            .get(&id)
            .cloned()
            .map(|value| give(value, continuation.clone()))
            .ok_or_else(|| internal(format!("the module `{id}` has no value"), None)),
        Term::Literal(literal, _) => Ok(give(
            match literal {
                Literal::Integer(value) => Value::Integer(value),
                Literal::Float(value) => Value::Float(value),
                Literal::Text(value) => Value::Text(value),
            },
            continuation,
        )),
        Term::Apply {
            function,
            arguments,
            span,
        } => Ok(evaluate(
            (*function).clone(),
            environment.clone(),
            continuation.push(Frame::Function {
                arguments,
                environment,
                span,
            }),
        )),
        Term::Lambda(lambda) => Ok(give(
            Value::Function(Arc::new(Function::Closure {
                lambda,
                environment,
            })),
            continuation,
        )),
        Term::Let { groups, body } => Ok(start_group(groups, 0, environment, body, continuation)),
        Term::Record { fields, .. } => Ok(record_field(
            fields,
            OrdMap::new(),
            environment,
            continuation,
        )),
        Term::Field {
            record,
            label,
            span,
        } => Ok(evaluate(
            (*record).clone(),
            environment,
            continuation.push(Frame::Field { label, span }),
        )),
        Term::Update {
            record,
            fields,
            span,
        } => Ok(evaluate(
            (*record).clone(),
            environment.clone(),
            continuation.push(Frame::UpdateRecord {
                fields,
                environment,
                span,
            }),
        )),
        Term::Annotate { term, .. } => Ok(evaluate((*term).clone(), environment, continuation)),
        Term::Quote {
            template, splices, ..
        } => Ok(splice(
            template,
            splices,
            Vec::new(),
            environment,
            continuation,
        )),
        // Constant is its own value, as native code passes it without a thunk
        Term::Delay(term) if term.is_constant() => {
            Ok(evaluate((*term).clone(), environment, continuation))
        }
        Term::Delay(term) => Ok(give(
            Value::Thunk(Arc::new(Thunk {
                term: (*term).clone(),
                environment,
                value: OnceLock::new(),
            })),
            continuation,
        )),
        Term::Force(term) => Ok(evaluate(
            (*term).clone(),
            environment,
            continuation.push(Frame::Force),
        )),
    }
}

/// Starts the group at `index`, or the body once every group is done.
fn start_group(
    groups: Arc<[Group]>,
    index: usize,
    environment: Environment,
    body: Arc<Term>,
    continuation: Continuation,
) -> Step {
    match groups.get(index) {
        None => evaluate((*body).clone(), environment, continuation),
        Some(group) => {
            let instance = instance(group, environment);
            let environment = instance.environment();
            next_value(groups, index, 0, instance, environment, body, continuation)
        }
    }
}

fn next_value(
    groups: Arc<[Group]>,
    group: usize,
    value: usize,
    instance: Arc<GroupInstance>,
    environment: Environment,
    body: Arc<Term>,
    continuation: Continuation,
) -> Step {
    match groups[group].values.get(value) {
        None => start_group(groups, group + 1, environment, body, continuation),
        Some(definition) => evaluate(
            definition.value.clone(),
            environment.clone(),
            continuation.push(Frame::Value {
                groups: groups.clone(),
                group,
                value,
                instance,
                environment,
                body,
            }),
        ),
    }
}

fn record_field(
    fields: Arc<[(Symbol, Term)]>,
    values: OrdMap<Symbol, Value>,
    environment: Environment,
    continuation: Continuation,
) -> Step {
    match fields.get(values.len()) {
        None => give(Value::Record(Arc::new(values)), continuation),
        Some((_, term)) => evaluate(
            term.clone(),
            environment.clone(),
            continuation.push(Frame::Record {
                fields: fields.clone(),
                values,
                environment,
            }),
        ),
    }
}

fn update_field(
    record: OrdMap<Symbol, Value>,
    fields: Arc<[(Symbol, Term)]>,
    done: usize,
    environment: Environment,
    span: Option<Span>,
    continuation: Continuation,
) -> Step {
    match fields.get(done) {
        None => give(Value::Record(Arc::new(record)), continuation),
        Some((_, term)) => evaluate(
            term.clone(),
            environment.clone(),
            continuation.push(Frame::UpdateField {
                record,
                fields: fields.clone(),
                done,
                environment,
                span,
            }),
        ),
    }
}

fn resume(frame: Frame, value: Value, continuation: Continuation) -> Result<Step, Abort> {
    match frame {
        Frame::Function {
            arguments,
            environment,
            span,
        } => Ok(evaluate(
            arguments[0].clone(),
            environment.clone(),
            continuation.push(Frame::Arguments {
                function: value,
                values: Vec::new(),
                arguments,
                environment,
                span,
            }),
        )),
        Frame::Arguments {
            function,
            values,
            arguments,
            environment,
            span,
        } => {
            let values: Vec<Value> = values.into_iter().chain([value]).collect();
            match arguments.get(values.len()) {
                None => Ok(Step::Continue(Machine {
                    control: Control::Apply {
                        function,
                        arguments: values,
                        span,
                    },
                    continuation,
                })),
                Some(next) => Ok(evaluate(
                    next.clone(),
                    environment.clone(),
                    continuation.push(Frame::Arguments {
                        function,
                        values,
                        arguments,
                        environment,
                        span,
                    }),
                )),
            }
        }
        Frame::Rest { arguments, span } => Ok(Step::Continue(Machine {
            control: Control::Apply {
                function: value,
                arguments,
                span,
            },
            continuation,
        })),
        Frame::Guard {
            lambda,
            base,
            bound,
            arguments,
            clause,
            span,
        } => {
            let guard = lambda.clauses[clause]
                .guard
                .as_ref()
                .expect("a guard frame belongs to a clause with a guard");
            match bind(&guard.pattern, &value, bound) {
                Some(environment) => Ok(evaluate(
                    (*lambda.clauses[clause].body).clone(),
                    environment,
                    continuation,
                )),
                None => Ok(Step::Continue(Machine {
                    control: Control::Match {
                        lambda,
                        base,
                        arguments,
                        clause: clause + 1,
                        span,
                    },
                    continuation,
                })),
            }
        }
        Frame::Value {
            groups,
            group,
            value: index,
            instance,
            environment,
            body,
        } => {
            let _ = instance.values[index].1.set(value.clone());
            let id = groups[group].values[index].id;
            let environment = environment.update(id, value);
            Ok(next_value(
                groups,
                group,
                index + 1,
                instance,
                environment,
                body,
                continuation,
            ))
        }
        Frame::Record {
            fields,
            values,
            environment,
        } => {
            let label = fields[values.len()].0.clone();
            Ok(record_field(
                fields,
                values.update(label, value),
                environment,
                continuation,
            ))
        }
        Frame::Field { label, span } => match &value {
            Value::Record(record) => record
                .get(&label)
                .cloned()
                .map(|field| give(field, continuation.clone()))
                .ok_or_else(|| {
                    internal(format!("the record has no field `{label}`"), span.as_ref())
                }),
            _ => Err(internal(
                format!("`.{label}` of a value that is not a record"),
                span.as_ref(),
            )),
        },
        Frame::Splices {
            template,
            splices,
            values,
            environment,
        } => Ok(splice(
            template,
            splices,
            values.into_iter().chain([value]).collect(),
            environment,
            continuation,
        )),
        Frame::Force => match value {
            Value::Thunk(thunk) => match thunk.value.get() {
                Some(remembered) => Ok(give(remembered.clone(), continuation)),
                None => Ok(evaluate(
                    thunk.term.clone(),
                    thunk.environment.clone(),
                    continuation.push(Frame::Memoize(thunk.clone())),
                )),
            },
            other => Ok(give(other, continuation)),
        },
        Frame::Memoize(thunk) => {
            let _ = thunk.value.set(value.clone());
            Ok(give(value, continuation))
        }
        Frame::UpdateRecord {
            fields,
            environment,
            span,
        } => match value {
            Value::Record(record) => Ok(update_field(
                (*record).clone(),
                fields,
                0,
                environment,
                span,
                continuation,
            )),
            _ => Err(internal(
                "an update of a value that is not a record",
                span.as_ref(),
            )),
        },
        Frame::UpdateField {
            record,
            fields,
            done,
            environment,
            span,
        } => {
            let label = fields[done].0.clone();
            if !record.contains_key(&label) {
                return Err(internal(
                    format!("the record has no field `{label}` to update"),
                    span.as_ref(),
                ));
            }
            Ok(update_field(
                record.update(label, value),
                fields,
                done + 1,
                environment,
                span,
                continuation,
            ))
        }
    }
}

fn apply(
    function: Value,
    arguments: Vec<Value>,
    span: Option<Span>,
    continuation: Continuation,
    context: &Context,
) -> Result<Step, Abort> {
    let Value::Function(function) = function else {
        return Err(internal(
            "applied a value that is not a function",
            span.as_ref(),
        ));
    };
    let arity = function.arity();
    if arguments.len() < arity {
        return Ok(give(
            Value::Function(Arc::new(Function::Partial {
                function,
                arguments: arguments.into(),
            })),
            continuation,
        ));
    }
    let (now, later) = arguments.split_at(arity);
    let continuation = if later.is_empty() {
        continuation
    } else {
        continuation.push(Frame::Rest {
            arguments: later.to_vec(),
            span: span.clone(),
        })
    };
    saturated(&function, now.to_vec(), span, continuation, context)
}

/// Applies a function to exactly as many arguments as it takes.
fn saturated(
    function: &Arc<Function>,
    arguments: Vec<Value>,
    span: Option<Span>,
    continuation: Continuation,
    context: &Context,
) -> Result<Step, Abort> {
    match &**function {
        Function::Closure {
            lambda,
            environment,
        } => Ok(Step::Continue(Machine {
            control: Control::Match {
                lambda: lambda.clone(),
                base: environment.clone(),
                arguments: arguments.into(),
                clause: 0,
                span,
            },
            continuation,
        })),
        Function::Member { group, index } => Ok(Step::Continue(Machine {
            control: Control::Match {
                lambda: group.functions[*index].1.clone(),
                base: group.environment(),
                arguments: arguments.into(),
                clause: 0,
                span,
            },
            continuation,
        })),
        Function::Primitive(primitive) => call_site_primitive(*primitive, &arguments, context)
            .unwrap_or_else(|| primitives::apply(*primitive, &arguments))
            .map(|value| give(value, continuation))
            .map_err(|failure| match failure {
                Failure::Abort(message) => abort(message, span.as_ref()),
                Failure::Type(message) => internal(message, span.as_ref()),
            }),
        Function::Constructor(info) => match tree_constructor(info, &arguments) {
            Some(tree) => Ok(give(tree, continuation)),
            None => Ok(give(
                Value::constructed(info.clone(), arguments),
                continuation,
            )),
        },
        Function::Partial {
            function: inner,
            arguments: earlier,
        } => saturated(
            inner,
            earlier.iter().cloned().chain(arguments).collect(),
            span,
            continuation,
            context,
        ),
    }
}

fn select_clause(
    lambda: Arc<Lambda>,
    base: Environment,
    arguments: Arc<[Value]>,
    clause: usize,
    span: Option<Span>,
    continuation: Continuation,
) -> Result<Step, Abort> {
    let Some(candidate) = lambda.clauses.get(clause) else {
        return Err(abort(
            "no clause of this function matches its arguments",
            lambda.span.as_ref().or(span.as_ref()),
        ));
    };
    let bound = candidate
        .patterns
        .iter()
        .zip(arguments.iter())
        .try_fold(base.clone(), |environment, (pattern, argument)| {
            bind(pattern, argument, environment)
        });
    match (bound, &candidate.guard) {
        (None, _) => Ok(Step::Continue(Machine {
            control: Control::Match {
                lambda,
                base,
                arguments,
                clause: clause + 1,
                span,
            },
            continuation,
        })),
        (Some(environment), None) => Ok(evaluate(
            (*candidate.body).clone(),
            environment,
            continuation,
        )),
        (Some(environment), Some(guard)) => Ok(evaluate(
            guard.expression.clone(),
            environment.clone(),
            continuation.push(Frame::Guard {
                lambda: lambda.clone(),
                base,
                bound: environment,
                arguments,
                clause,
                span,
            }),
        )),
    }
}

/// The environment with a pattern's variables bound, when the value matches the pattern.
fn bind(pattern: &Pattern, value: &Value, environment: Environment) -> Option<Environment> {
    match pattern {
        Pattern::Variable { id, .. } => Some(environment.update(*id, value.clone())),
        Pattern::Wildcard(_) => Some(environment),
        Pattern::Literal(literal, _) => {
            let expected = match literal {
                Literal::Integer(integer) => Value::Integer(integer.clone()),
                Literal::Float(float) => Value::Float(*float),
                Literal::Text(text) => Value::Text(text.clone()),
            };
            (compare(&expected, value) == Ok(std::cmp::Ordering::Equal)).then_some(environment)
        }
        Pattern::Constructor {
            info, arguments, ..
        } => match value {
            Value::Constructed(constructed) if constructed.info.id == info.id => arguments
                .iter()
                .zip(constructed.fields.iter())
                .try_fold(environment, |environment, (pattern, field)| {
                    bind(pattern, field, environment)
                }),
            Value::Syntax(syntax) => tree_fields(syntax, info.id).and_then(|fields| {
                arguments
                    .iter()
                    .zip(fields.iter())
                    .try_fold(environment, |environment, (pattern, field)| {
                        bind(pattern, field, environment)
                    })
            }),
            _ => None,
        },
        Pattern::As { id, pattern, .. } => bind(pattern, value, environment)
            .map(|environment| environment.update(*id, value.clone())),
        Pattern::Or { alternatives, .. } => alternatives
            .iter()
            .find_map(|alternative| bind(alternative, value, environment.clone())),
        Pattern::Annotated { pattern, .. } => bind(pattern, value, environment),
    }
}

/// `%integer`, `%float` or `%string` as the record of their primitives.
fn primitive_record(record: KernelType) -> Value {
    let fields: OrdMap<Symbol, Value> = Primitive::of_record(record)
        .map(|(primitive, field)| {
            (
                Symbol::from(field),
                Value::Function(Arc::new(Function::Primitive(primitive))),
            )
        })
        .collect();
    Value::Record(Arc::new(fields))
}

/// Evaluates a quote's next splice, or builds the tree once every splice has a value.
fn splice(
    template: Syntax,
    splices: Arc<[Term]>,
    values: Vec<Value>,
    environment: Environment,
    continuation: Continuation,
) -> Step {
    match splices.get(values.len()) {
        Some(term) => evaluate(
            term.clone(),
            environment.clone(),
            continuation.push(Frame::Splices {
                template,
                splices: splices.clone(),
                values,
                environment,
            }),
        ),
        None => give(Value::Syntax(filled(&template, &values)), continuation),
    }
}

/// The splice that a placeholder `(%splice n)` or `(%spliceList n)` refers to, and whether
/// it is a list of trees.
fn placeholder<'values>(
    template: &Syntax,
    values: &'values [Value],
) -> Option<(&'values Value, bool)> {
    match template.as_group()? {
        [
            head,
            Syntax {
                kind: SyntaxKind::Integer(index),
                ..
            },
        ] if head.is_name("%splice") || head.is_name("%spliceList") => usize::try_from(&**index)
            .ok()
            .and_then(|index| values.get(index))
            .map(|value| (value, head.is_name("%spliceList"))),
        _ => None,
    }
}

/// A template with its `(%splice n)` placeholders replaced by the trees the splices built,
/// and its `(%spliceList n)` placeholders by the trees of the lists they built, among the
/// items of the group around each.
fn filled(template: &Syntax, values: &[Value]) -> Syntax {
    match (placeholder(template, values), &template.kind) {
        (Some((value, false)), _) => as_tree(value),
        (None, SyntaxKind::Group(items)) => Syntax {
            kind: SyntaxKind::Group(
                items
                    .iter()
                    .flat_map(|item| match placeholder(item, values) {
                        Some((list, true)) => list
                            .list_elements()
                            .map(|elements| elements.iter().map(as_tree).collect())
                            .unwrap_or_else(|| vec![item.clone()]),
                        _ => vec![filled(item, values)],
                    })
                    .collect(),
            ),
            ..template.clone()
        },
        _ => template.clone(),
    }
}

/// A value as a syntax tree: trees as they are, and literals as literal trees, so that a
/// macro can splice a number it computed.
fn as_tree(value: &Value) -> Syntax {
    let literal = |kind: SyntaxKind| Syntax::new(kind, None, ScopeSet::empty());
    match value {
        Value::Syntax(syntax) => syntax.clone(),
        Value::Integer(integer) => literal(SyntaxKind::Integer(integer.clone())),
        Value::Float(float) => literal(SyntaxKind::Float(*float)),
        Value::Text(text) => literal(SyntaxKind::Text(text.clone())),
        other => literal(SyntaxKind::Text(Arc::from(other.to_string()))),
    }
}

/// A tree that a syntax tree constructor builds from its arguments.
fn tree_constructor(info: &ConstructorInfo, arguments: &[Value]) -> Option<Value> {
    let literal =
        |kind: SyntaxKind| Some(Value::Syntax(Syntax::new(kind, None, ScopeSet::empty())));
    match (info.id, arguments) {
        (ConstructorId::Kernel(KernelConstructor::Name), [Value::Text(text)]) => Some(
            Value::Syntax(Syntax::name(&**text, None, ScopeSet::empty())),
        ),
        (ConstructorId::Kernel(KernelConstructor::IntegerLiteral), [Value::Integer(integer)]) => {
            literal(SyntaxKind::Integer(integer.clone()))
        }
        (ConstructorId::Kernel(KernelConstructor::FloatLiteral), [Value::Float(float)]) => {
            literal(SyntaxKind::Float(*float))
        }
        (ConstructorId::Kernel(KernelConstructor::TextLiteral), [Value::Text(text)]) => {
            literal(SyntaxKind::Text(text.clone()))
        }
        (ConstructorId::Kernel(KernelConstructor::Group), [list]) => list
            .list_elements()
            .map(|items| Value::Syntax(Syntax::group(items.iter().map(as_tree), None))),
        _ => None,
    }
}

/// The fields a syntax tree has when it is seen as the constructor of a tree pattern.
fn tree_fields(syntax: &Syntax, constructor: ConstructorId) -> Option<Vec<Value>> {
    match (constructor, &syntax.kind) {
        (ConstructorId::Kernel(KernelConstructor::Name), SyntaxKind::Name(name)) => {
            Some(vec![Value::Text(Arc::from(&**name))])
        }
        (
            ConstructorId::Kernel(KernelConstructor::IntegerLiteral),
            SyntaxKind::Integer(integer),
        ) => Some(vec![Value::Integer(integer.clone())]),
        (ConstructorId::Kernel(KernelConstructor::FloatLiteral), SyntaxKind::Float(float)) => {
            Some(vec![Value::Float(*float)])
        }
        (ConstructorId::Kernel(KernelConstructor::TextLiteral), SyntaxKind::Text(text)) => {
            Some(vec![Value::Text(text.clone())])
        }
        (ConstructorId::Kernel(KernelConstructor::Group), SyntaxKind::Group(items)) => {
            let nil = Value::kernel(KernelConstructor::Nil, Vec::new());
            Some(vec![items.iter().rev().fold(nil, |rest, item| {
                Value::kernel(
                    KernelConstructor::Cons,
                    vec![Value::Syntax(item.clone()), rest],
                )
            })])
        }
        _ => None,
    }
}

/// Why an evaluation with a step limit ended without a value.
#[derive(Clone, Debug)]
pub enum Stopped {
    Aborted(Abort),
    /// The evaluation took this many steps without finishing
    OutOfSteps(u64),
}

/// Applies a function value to arguments, as the driver does to run a macro, for at most
/// `limit` steps of the machine, or without a limit.
pub fn apply_value(
    function: Value,
    arguments: Vec<Value>,
    context: &Context,
    limit: Option<u64>,
) -> Result<Value, Stopped> {
    let start = Machine {
        control: Control::Apply {
            function,
            arguments,
            span: None,
        },
        continuation: Continuation::empty(),
    };
    let steps = limit.unwrap_or(u64::MAX);
    match drive(start, context, 0..steps) {
        ControlFlow::Break(result) => result.map_err(Stopped::Aborted),
        ControlFlow::Continue(_) => Err(Stopped::OutOfSteps(steps)),
    }
}
