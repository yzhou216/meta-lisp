// SPDX-FileCopyrightText: 2026 Yiyu Zhou <yiyu@yiyuzhou.io>
//
// SPDX-License-Identifier: GPL-3.0-or-later

//! The kernel types that generated programs use, and the data types that every program
//! declares.

/// The data types at the start of every program.  `Rose` and `Forest` are mutually recursive.
pub const DATA_TYPES: &str = "\
(%data Option (a) None (Some a))
(%data Shape () Dot (Circle %integer) (Labeled %string %integer) (Point %float %float))
(%data Tree () Leaf (Node Tree %integer Tree))
(%data Rose () (Bloom %integer Forest))
(%data Forest () Empty (Grove Rose Forest))
";

/// The data type with a lazy field, which programs with laziness declare after the others.
/// Its values never admit equality, so they are neither compared nor shown, and `main` never
/// prints one: a field that is not forced would print as `<thunk>`, which the model, which
/// evaluates lazy arguments eagerly, would print as its value.
pub const LAZY_DATA_TYPE: &str =
    "(%data Delayed () (Ready %integer) (Waiting %string (%lazy %integer)))\n";

/// A monomorphic kernel type.  Record fields are sorted by label, so that two spellings of one
/// record type compare equal.
#[derive(Clone, Debug, PartialEq, Eq)]
pub enum Type {
    Integer,
    Float,
    String,
    List(Box<Type>),
    Option(Box<Type>),
    Shape,
    Tree,
    Rose,
    Forest,
    Delayed,
    Record(Vec<(&'static str, Type)>),
    Function(Box<Type>, Box<Type>),
}

/// A constructor of a data type, instantiated at the type's arguments.
#[derive(Clone, Debug)]
pub struct Constructor {
    pub name: &'static str,
    pub fields: Vec<Type>,
    /// Which fields are lazy, empty when none is
    pub lazy: Vec<bool>,
    /// Whether the constructor holds two values of its own type, which could double a value at
    /// each step of a loop if both came from one local variable
    pub combining: bool,
}

impl Constructor {
    fn new(name: &'static str, fields: Vec<Type>) -> Self {
        Self {
            name,
            fields,
            lazy: Vec::new(),
            combining: false,
        }
    }

    fn combining(self) -> Self {
        Self {
            combining: true,
            ..self
        }
    }

    fn with_lazy(self, lazy: Vec<bool>) -> Self {
        Self { lazy, ..self }
    }

    /// Whether the field at `index` is lazy.
    pub fn is_lazy(&self, index: usize) -> bool {
        self.lazy.get(index).copied().unwrap_or(false)
    }
}

impl Type {
    pub fn list(element: Type) -> Self {
        Type::List(Box::new(element))
    }

    pub fn option(element: Type) -> Self {
        Type::Option(Box::new(element))
    }

    pub fn function(parameter: Type, result: Type) -> Self {
        Type::Function(Box::new(parameter), Box::new(result))
    }

    /// The curried function type that takes the parameters in order and returns the result.
    pub fn curried(parameters: &[Type], result: Type) -> Self {
        parameters.iter().rev().fold(result, |result, parameter| {
            Type::function(parameter.clone(), result)
        })
    }

    /// A record type with the fields sorted by label.
    pub fn record(fields: Vec<(&'static str, Type)>) -> Self {
        let mut sorted = fields;
        sorted.sort_by_key(|(label, _)| *label);
        Type::Record(sorted)
    }

    /// The kernel spelling of the type.
    pub fn spelling(&self) -> String {
        match self {
            Type::Integer => "%integer".to_owned(),
            Type::Float => "%float".to_owned(),
            Type::String => "%string".to_owned(),
            Type::List(element) => format!("(%list {})", element.spelling()),
            Type::Option(element) => format!("(Option {})", element.spelling()),
            Type::Shape => "Shape".to_owned(),
            Type::Tree => "Tree".to_owned(),
            Type::Rose => "Rose".to_owned(),
            Type::Forest => "Forest".to_owned(),
            Type::Delayed => "Delayed".to_owned(),
            Type::Record(fields) => format!(
                "(%record{})",
                fields
                    .iter()
                    .map(|(label, field)| format!(" ({label} {})", field.spelling()))
                    .collect::<String>()
            ),
            Type::Function(parameter, result) => {
                format!("(%arrow {} {})", parameter.spelling(), result.spelling())
            }
        }
    }

    /// Whether values of the type can be compared and shown, which holds when it contains no
    /// function and no lazy field.
    pub fn is_showable(&self) -> bool {
        match self {
            Type::Function(_, _) | Type::Delayed => false,
            Type::List(element) | Type::Option(element) => element.is_showable(),
            Type::Record(fields) => fields.iter().all(|(_, field)| field.is_showable()),
            _ => true,
        }
    }

    /// Whether a value of the type can hold a string, which `%show` would quote and escape.
    pub fn contains_string(&self) -> bool {
        match self {
            Type::String | Type::Shape | Type::Delayed => true,
            Type::List(element) | Type::Option(element) => element.contains_string(),
            Type::Record(fields) => fields.iter().any(|(_, field)| field.contains_string()),
            Type::Function(parameter, result) => {
                parameter.contains_string() || result.contains_string()
            }
            _ => false,
        }
    }

    /// Whether a value of the type can hold a list, tree or forest, whose size can grow with
    /// the values it is built from.
    pub fn contains_structure(&self) -> bool {
        match self {
            Type::List(_) | Type::Tree | Type::Rose | Type::Forest => true,
            Type::Option(element) => element.contains_structure(),
            Type::Record(fields) => fields.iter().any(|(_, field)| field.contains_structure()),
            Type::Function(parameter, result) => {
                parameter.contains_structure() || result.contains_structure()
            }
            Type::Integer | Type::Float | Type::String | Type::Shape | Type::Delayed => false,
        }
    }

    /// The parameters of a curried function type, and the type that remains after them.
    pub fn parameters(&self) -> (Vec<Type>, Type) {
        match self {
            Type::Function(parameter, result) => {
                let (rest, last) = result.parameters();
                (
                    std::iter::once(parameter.as_ref().clone())
                        .chain(rest)
                        .collect(),
                    last,
                )
            }
            other => (Vec::new(), other.clone()),
        }
    }

    /// The type of a function of this type after `count` arguments, if it takes that many.
    pub fn after(&self, count: usize) -> Option<&Type> {
        match (count, self) {
            (0, _) => Some(self),
            (_, Type::Function(_, result)) => result.after(count - 1),
            _ => None,
        }
    }

    /// The constructors of the type, empty for a type that has none.
    pub fn constructors(&self) -> Vec<Constructor> {
        match self {
            Type::List(element) => vec![
                Constructor::new("%nil", Vec::new()),
                Constructor::new(
                    "%cons",
                    vec![
                        element.as_ref().clone(),
                        Type::list(element.as_ref().clone()),
                    ],
                ),
            ],
            Type::Option(element) => vec![
                Constructor::new("None", Vec::new()),
                Constructor::new("Some", vec![element.as_ref().clone()]),
            ],
            Type::Shape => vec![
                Constructor::new("Dot", Vec::new()),
                Constructor::new("Circle", vec![Type::Integer]),
                Constructor::new("Labeled", vec![Type::String, Type::Integer]),
                Constructor::new("Point", vec![Type::Float, Type::Float]),
            ],
            Type::Tree => vec![
                Constructor::new("Leaf", Vec::new()),
                Constructor::new("Node", vec![Type::Tree, Type::Integer, Type::Tree]).combining(),
            ],
            Type::Rose => vec![Constructor::new("Bloom", vec![Type::Integer, Type::Forest])],
            Type::Delayed => vec![
                Constructor::new("Ready", vec![Type::Integer]),
                Constructor::new("Waiting", vec![Type::String, Type::Integer])
                    .with_lazy(vec![false, true]),
            ],
            Type::Forest => vec![
                Constructor::new("Empty", Vec::new()),
                Constructor::new("Grove", vec![Type::Rose, Type::Forest]).combining(),
            ],
            Type::Integer | Type::Float | Type::String | Type::Record(_) | Type::Function(_, _) => {
                Vec::new()
            }
        }
    }
}

#[cfg(test)]
mod tests {
    use super::*;

    #[test]
    fn curried_types_take_their_parameters_apart() {
        let function = Type::curried(&[Type::Integer, Type::String], Type::Tree);
        assert_eq!(
            function.spelling(),
            "(%arrow %integer (%arrow %string Tree))"
        );
        assert_eq!(
            function.parameters(),
            (vec![Type::Integer, Type::String], Type::Tree)
        );
        assert_eq!(
            function.after(1),
            Some(&Type::function(Type::String, Type::Tree))
        );
        assert_eq!(function.after(3), None);
    }

    #[test]
    fn records_sort_their_fields() {
        let record = Type::record(vec![("beta", Type::String), ("alpha", Type::Integer)]);
        assert_eq!(
            record.spelling(),
            "(%record (alpha %integer) (beta %string))"
        );
        assert!(record.is_showable() && record.contains_string());
    }
}
