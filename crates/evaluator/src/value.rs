// SPDX-FileCopyrightText: 2026 Yiyu Zhou <yiyu@yiyuzhou.io>
//
// SPDX-License-Identifier: GPL-3.0-or-later

//! Runtime values, their structural comparison, and their printing in the standard surface's
//! literal notation.

use std::{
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
