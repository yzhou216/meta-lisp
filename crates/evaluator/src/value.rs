// SPDX-FileCopyrightText: 2026 Yiyu Zhou <yiyu@yiyuzhou.io>
//
// SPDX-License-Identifier: GPL-3.0-or-later

//! Runtime values, their structural comparison, and their printing in the standard surface's
//! literal notation.

use std::{
    cell::RefCell,
    cmp::Ordering,
    fmt,
    sync::{Arc, OnceLock},
};

use imbl::{HashMap, OrdMap};
use malachite::Integer;
use meta_lisp_kernel::{ConstructorId, ConstructorInfo, KernelConstructor, Primitive, VariableId};
use meta_lisp_resolver::Lambda;
use meta_lisp_tree::{Symbol, float_literal, text_literal};

pub type Environment = HashMap<VariableId, Value>;

#[derive(Clone)]
pub enum Value {
    Integer(Arc<Integer>),
    Float(f64),
    Text(Arc<str>),
    Constructed(Arc<Constructed>),
    Record(Arc<OrdMap<Symbol, Value>>),
    Function(Arc<Function>),
    /// An argument of a lazy parameter, computed when first forced and then remembered
    Thunk(Arc<Thunk>),
    /// A syntax tree, with the hygiene scopes of its names, as `%quote` builds it and macros
    /// take it apart
    Syntax(meta_lisp_tree::Syntax),
}

/// A delayed computation.  Memoizing it is the evaluator's only mutation of a value, and no
/// program can observe it, since evaluation is pure.
pub struct Thunk {
    pub term: meta_lisp_resolver::Term,
    pub environment: Environment,
    pub value: OnceLock<Value>,
}

/// Dropping a thunk drops its environment, which can hold the thunk before it, and so on down
/// a chain as long as the loop that built it, so the parts are released without recursion.
impl Drop for Thunk {
    fn drop(&mut self) {
        release([
            Part::Environment(std::mem::take(&mut self.environment)),
            Part::Value(self.value.take()),
        ]);
    }
}

/// Part of a thunk, closure or group whose dropping is put off.
#[allow(dead_code, reason = "a part is only held until it is dropped")]
enum Part {
    Environment(Environment),
    Value(Option<Value>),
    Arguments(Arc<[Value]>),
}

thread_local! {
    /// The parts that drops nested in an outer one have put off, while that outer drop takes
    /// them apart one at a time, or `None` when no such drop is running
    static DEFERRED: RefCell<Option<Vec<Part>>> = const { RefCell::new(None) };

    /// The arguments that a dropped partial application is left with, shared so that dropping
    /// one allocates nothing
    static NO_ARGUMENTS: Arc<[Value]> = Arc::from([]);
}

/// Drops the parts of a thunk, closure or group.  A drop nested in another one only records
/// its parts, and the outermost drop releases them in a loop, so a chain of environments, each
/// holding a thunk or closure that holds the next, is freed without recursing once per link
/// and overflowing the stack.
fn release<const COUNT: usize>(parts: [Part; COUNT]) {
    let outermost = DEFERRED
        .try_with(|deferred| {
            let mut deferred = deferred.borrow_mut();
            match deferred.as_mut() {
                Some(pending) => {
                    pending.extend(parts);
                    None
                }
                None => {
                    *deferred = Some(Vec::new());
                    Some(parts)
                }
            }
        })
        // While the thread exits the list is gone, and the parts are dropped as they are
        .unwrap_or_else(|_| None);
    if let Some(parts) = outermost {
        drop(parts);
        let next = || DEFERRED.with(|deferred| deferred.borrow_mut().as_mut().and_then(Vec::pop));
        std::iter::from_fn(next).for_each(drop);
        DEFERRED.with(|deferred| *deferred.borrow_mut() = None);
    }
}

/// A value built by a constructor.
pub struct Constructed {
    pub info: Arc<ConstructorInfo>,
    pub fields: Vec<Value>,
}

/// Dropping a long list would otherwise recurse once per element and overflow the stack, so
/// uniquely owned children are taken apart with a work list.
impl Drop for Constructed {
    fn drop(&mut self) {
        fn children(fields: &mut Vec<Value>) -> Vec<Arc<Constructed>> {
            std::mem::take(fields)
                .into_iter()
                .filter_map(|field| match field {
                    Value::Constructed(child) => Some(child),
                    _ => None,
                })
                .collect()
        }
        let mut pending = children(&mut self.fields);
        while let Some(node) = pending.pop() {
            if let Some(mut owned) = Arc::into_inner(node) {
                pending.extend(children(&mut owned.fields));
            }
        }
    }
}

pub enum Function {
    Closure {
        lambda: Arc<Lambda>,
        environment: Environment,
    },
    /// A function of a recursive group, which finds the group's other members through the
    /// group instead of holding them, so that no closure holds itself
    Member {
        group: Arc<GroupInstance>,
        index: usize,
    },
    Primitive(Primitive),
    Constructor(Arc<ConstructorInfo>),
    Partial {
        function: Arc<Function>,
        arguments: Arc<[Value]>,
    },
}

/// A closure's environment, and a partial application's arguments, can hold the function built
/// before it, as a thunk's environment can.
impl Drop for Function {
    fn drop(&mut self) {
        match self {
            Function::Closure { environment, .. } => {
                release([Part::Environment(std::mem::take(environment))]);
            }
            Function::Partial { arguments, .. } => {
                let empty = NO_ARGUMENTS
                    .try_with(Arc::clone)
                    .unwrap_or_else(|_| Arc::from([]));
                release([Part::Arguments(std::mem::replace(arguments, empty))]);
            }
            _ => {}
        }
    }
}

impl Function {
    pub fn arity(&self) -> usize {
        match self {
            Function::Closure { lambda, .. } => lambda.arity,
            Function::Member { group, index } => group.functions[*index].1.arity,
            Function::Primitive(primitive) => primitive.arity(),
            Function::Constructor(info) => info.arity,
            Function::Partial {
                function,
                arguments,
            } => function.arity() - arguments.len(),
        }
    }
}

/// One evaluation of a recursive group.
pub struct GroupInstance {
    pub environment: Environment,
    pub functions: Arc<[(VariableId, Arc<Lambda>)]>,
    pub values: Arc<[(VariableId, OnceLock<Value>)]>,
}

/// A group's surroundings can hold the group evaluated before it, as a thunk's can.
impl Drop for GroupInstance {
    fn drop(&mut self) {
        release([Part::Environment(std::mem::take(&mut self.environment))]);
    }
}

impl GroupInstance {
    /// The environment a member's body runs in: the group's surroundings, its functions, and
    /// whichever of its values are already computed.
    pub fn environment(self: &Arc<Self>) -> Environment {
        let functions = self.functions.iter().enumerate().map(|(index, (id, _))| {
            (
                *id,
                Value::Function(Arc::new(Function::Member {
                    group: self.clone(),
                    index,
                })),
            )
        });
        let values = self
            .values
            .iter()
            .filter_map(|(id, slot)| slot.get().map(|value| (*id, value.clone())));
        functions
            .chain(values)
            .fold(self.environment.clone(), |environment, (id, value)| {
                environment.update(id, value)
            })
    }
}

impl Value {
    pub fn unit() -> Self {
        Value::Record(Arc::new(OrdMap::new()))
    }

    pub fn constructed(info: Arc<ConstructorInfo>, fields: Vec<Value>) -> Self {
        Value::Constructed(Arc::new(Constructed { info, fields }))
    }

    pub fn kernel(constructor: KernelConstructor, fields: Vec<Value>) -> Self {
        Value::constructed(Arc::new(ConstructorInfo::kernel(constructor)), fields)
    }

    /// The elements of a kernel list, or `None` when the value is not one.
    pub fn list_elements(&self) -> Option<Vec<Value>> {
        let cells = std::iter::successors(Some(self.clone()), |cell| match cell {
            Value::Constructed(constructed)
                if constructed.info.id == ConstructorId::Kernel(KernelConstructor::Cons) =>
            {
                constructed.fields.get(1).cloned()
            }
            _ => None,
        });
        let cells: Vec<Value> = cells.collect();
        let ends_in_nil = matches!(
            cells.last(),
            Some(Value::Constructed(constructed)) if constructed.info.id == ConstructorId::Kernel(KernelConstructor::Nil)
        );
        ends_in_nil.then(|| {
            cells
                .iter()
                .filter_map(|cell| match cell {
                    Value::Constructed(constructed) if !constructed.fields.is_empty() => {
                        Some(constructed.fields[0].clone())
                    }
                    _ => None,
                })
                .collect()
        })
    }
}

/// Structural comparison.  Constructors compare by declaration order and then by fields,
/// records by label and then value, strings by code point, and floats by the IEEE 754 total
/// order.  Functions cannot be compared, which the type checker rules out.
pub fn compare(first: &Value, second: &Value) -> Result<Ordering, String> {
    let mut pending: Vec<(Value, Value)> = vec![(first.clone(), second.clone())];
    while let Some((left, right)) = pending.pop() {
        let ordering = match (&left, &right) {
            (Value::Integer(left), Value::Integer(right)) => left.cmp(right),
            (Value::Float(left), Value::Float(right)) => left.total_cmp(right),
            (Value::Text(left), Value::Text(right)) => left.cmp(right),
            (Value::Constructed(left), Value::Constructed(right)) => {
                match left.info.index.cmp(&right.info.index) {
                    Ordering::Equal => {
                        pending.extend(
                            left.fields
                                .iter()
                                .cloned()
                                .zip(right.fields.iter().cloned())
                                .rev(),
                        );
                        Ordering::Equal
                    }
                    other => other,
                }
            }
            (Value::Record(left), Value::Record(right)) => match left.keys().cmp(right.keys()) {
                Ordering::Equal => {
                    pending.extend(left.values().cloned().zip(right.values().cloned()).rev());
                    Ordering::Equal
                }
                other => other,
            },
            // Trees compare by their structure, whatever scopes their names carry
            (Value::Syntax(left), Value::Syntax(right)) => left.to_string().cmp(&right.to_string()),
            (Value::Thunk(_), _) | (_, Value::Thunk(_)) => {
                return Err("lazy values cannot be compared".to_owned());
            }
            (Value::Function(_), _) | (_, Value::Function(_)) => {
                return Err("functions cannot be compared".to_owned());
            }
            _ => return Err("values of different types cannot be compared".to_owned()),
        };
        if ordering != Ordering::Equal {
            return Ok(ordering);
        }
    }
    Ok(Ordering::Equal)
}

fn is_mixfix_pair(name: &str) -> bool {
    name == "_,_"
}

/// Whether a value needs parentheses when it is a constructor's argument.
fn needs_parentheses(value: &Value) -> bool {
    match value {
        Value::Constructed(constructed) => {
            !constructed.fields.is_empty()
                && value.list_elements().is_none()
                && !is_mixfix_pair(&constructed.info.name)
        }
        Value::Integer(integer) => **integer < 0,
        Value::Float(float) => float.is_sign_negative(),
        _ => false,
    }
}

/// A value in the standard surface's literal notation, as `%show` and `mlisp run` print it.
pub fn show(value: &Value) -> String {
    match value {
        Value::Integer(integer) => integer.to_string(),
        Value::Float(float) => float_literal(*float),
        Value::Text(text) => text_literal(text),
        Value::Record(record) if record.is_empty() => "{}".to_owned(),
        Value::Record(record) => format!(
            "{{ {} }}",
            record
                .iter()
                .map(|(label, value)| format!("{label} = {}", show(value)))
                .collect::<Vec<_>>()
                .join(", ")
        ),
        Value::Function(_) => "<function>".to_owned(),
        Value::Syntax(syntax) => syntax.to_string(),
        Value::Thunk(thunk) => thunk.value.get().map_or_else(|| "<thunk>".to_owned(), show),
        Value::Constructed(constructed) => match value.list_elements() {
            Some(elements) => format!(
                "[{}]",
                elements.iter().map(show).collect::<Vec<_>>().join(", ")
            ),
            None => show_constructed(constructed),
        },
    }
}

fn show_constructed(constructed: &Constructed) -> String {
    let argument = |value: &Value| {
        if needs_parentheses(value) {
            format!("({})", show(value))
        } else {
            show(value)
        }
    };
    let name = &*constructed.info.name;
    match meta_lisp_tree::mixfix_elements(name) {
        Some(_) if is_mixfix_pair(name) && constructed.fields.len() == 2 => {
            format!(
                "({}, {})",
                show(&constructed.fields[0]),
                show(&constructed.fields[1])
            )
        }
        Some(elements)
            if constructed.fields.len()
                == elements
                    .iter()
                    .filter(|element| matches!(element, meta_lisp_tree::MixfixElement::Hole))
                    .count() =>
        {
            let mut fields = constructed.fields.iter();
            elements
                .iter()
                .map(|element| match element {
                    meta_lisp_tree::MixfixElement::Hole => {
                        fields.next().map(argument).unwrap_or_default()
                    }
                    meta_lisp_tree::MixfixElement::Part(part) => part.to_string(),
                })
                .collect::<Vec<_>>()
                .join(" ")
        }
        _ => std::iter::once(name.to_owned())
            .chain(constructed.fields.iter().map(argument))
            .collect::<Vec<_>>()
            .join(" "),
    }
}

impl fmt::Display for Value {
    fn fmt(&self, formatter: &mut fmt::Formatter<'_>) -> fmt::Result {
        formatter.write_str(&show(self))
    }
}

impl fmt::Debug for Value {
    fn fmt(&self, formatter: &mut fmt::Formatter<'_>) -> fmt::Result {
        formatter.write_str(&show(self))
    }
}

#[cfg(test)]
mod tests {
    use super::*;

    /// Links in each chain, far more than the stack could hold as nested drops.
    const LINKS: u64 = 1_000_000;

    #[test]
    fn long_chains_of_thunks_and_partial_applications_drop_without_recursion() {
        let thunks = (0..LINKS).fold(Value::Float(0.0), |previous, link| {
            Value::Thunk(Arc::new(Thunk {
                term: meta_lisp_resolver::Term::Primitive(Primitive::IntegerAdd, None),
                environment: Environment::unit(VariableId(link), previous),
                value: OnceLock::new(),
            }))
        });
        drop(thunks);
        let partials = (0..LINKS).fold(Value::Float(0.0), |previous, _| {
            Value::Function(Arc::new(Function::Partial {
                function: Arc::new(Function::Primitive(Primitive::IntegerAdd)),
                arguments: Arc::from([previous]),
            }))
        });
        drop(partials);
    }
}
