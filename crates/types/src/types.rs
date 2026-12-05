// SPDX-FileCopyrightText: 2026 Yiyu Zhou <yiyu@yiyuzhou.io>
//
// SPDX-License-Identifier: GPL-3.0-or-later

//! Types, rows and type schemes.

use std::{collections::HashMap, fmt, sync::Arc};

use imbl::OrdMap;
use meta_lisp_kernel::TypeId;
use meta_lisp_tree::Symbol;
use serde::{Deserialize, Serialize};

/// A unification variable.  Row variables share the numbering.
#[derive(Clone, Copy, Debug, PartialEq, Eq, PartialOrd, Ord, Hash, Serialize, Deserialize)]
pub struct TypeVariable(pub u32);

/// A variable of a signature while the definition it belongs to is checked: it stands for
/// every type at once, so it unifies only with itself.
#[derive(Clone, Debug, PartialEq, Eq, Hash, Serialize, Deserialize)]
pub struct Rigid {
    pub id: u32,
    pub name: Symbol,
}

#[derive(Clone, Debug, PartialEq, Eq, Hash, Serialize, Deserialize)]
pub enum Constant {
    Integer,
    Float,
    String,
    List,
    Tree,
    Data(TypeId, Symbol),
}

#[derive(Clone, Debug, PartialEq, Serialize, Deserialize)]
pub enum Type {
    Variable(TypeVariable),
    Rigid(Rigid),
    Constant(Constant, Arc<[Type]>),
    Arrow(Arc<Type>, Arc<Type>),
    Lazy(Arc<Type>),
    Record(Arc<Row>),
}

/// The fields of a record type, and the variable that stands for the rest when the record is
/// open.
#[derive(Clone, Debug, PartialEq, Serialize, Deserialize)]
pub struct Row {
    pub fields: OrdMap<Symbol, Type>,
    pub rest: Option<TypeVariable>,
}

impl Type {
    pub fn constant(constant: Constant) -> Self {
        Type::Constant(constant, Arc::from([]))
    }

    pub fn integer() -> Self {
        Type::constant(Constant::Integer)
    }

    pub fn float() -> Self {
        Type::constant(Constant::Float)
    }

    pub fn string() -> Self {
        Type::constant(Constant::String)
    }

    pub fn tree() -> Self {
        Type::constant(Constant::Tree)
    }

    pub fn list(element: Type) -> Self {
        Type::Constant(Constant::List, Arc::from([element]))
    }

    pub fn arrow(parameter: Type, result: Type) -> Self {
        Type::Arrow(Arc::new(parameter), Arc::new(result))
    }

    /// A curried function type from its parameters and result.
    pub fn function(
        parameters: impl IntoIterator<Item = Type, IntoIter: DoubleEndedIterator>,
        result: Type,
    ) -> Self {
        parameters
            .into_iter()
            .rev()
            .fold(result, |result, parameter| Type::arrow(parameter, result))
    }

    pub fn record(
        fields: impl IntoIterator<Item = (Symbol, Type)>,
        rest: Option<TypeVariable>,
    ) -> Self {
        Type::Record(Arc::new(Row {
            fields: fields.into_iter().collect(),
            rest,
        }))
    }
}

/// A type with some variables quantified.  A quantified variable marked `true` admits only
/// types whose values can be compared, as Standard ML's equality type variables do.
#[derive(Clone, Debug, PartialEq, Serialize, Deserialize)]
pub struct Scheme {
    pub quantified: Arc<[(TypeVariable, bool)]>,
    pub body: Type,
}

impl Scheme {
    pub fn monomorphic(body: Type) -> Self {
        Self {
            quantified: Arc::from([]),
            body,
        }
    }

    /// The scheme with its variables numbered from 0 in the order they first appear in its
    /// body, so that two schemes that differ only in how inference happened to number their
    /// variables are equal.  Inference numbers variables across a whole module, so an edit to
    /// one definition renumbers the schemes of the definitions after it; the cache compares
    /// canonical schemes to tell whether the module's importers could see a change.
    pub fn canonical(&self) -> Scheme {
        let order = self.quantified.iter().fold(
            appearances(&self.body, Vec::new()),
            |order, (variable, _)| {
                if order.contains(variable) {
                    order
                } else {
                    order.into_iter().chain([*variable]).collect()
                }
            },
        );
        let numbers = order
            .iter()
            .zip(0..)
            .map(|(variable, number)| (*variable, TypeVariable(number)))
            .collect::<HashMap<_, _>>();
        let quantified = self
            .quantified
            .iter()
            .map(|(variable, equality)| (numbers[variable], *equality))
            .collect::<Vec<_>>();
        let mut sorted = quantified;
        sorted.sort();
        Scheme {
            quantified: sorted.into(),
            body: renumbered(&self.body, &numbers),
        }
    }
}

/// A type with its variables renumbered.
fn renumbered(type_: &Type, numbers: &HashMap<TypeVariable, TypeVariable>) -> Type {
    let number = |variable: &TypeVariable| numbers.get(variable).copied().unwrap_or(*variable);
    match type_ {
        Type::Variable(variable) => Type::Variable(number(variable)),
        Type::Rigid(rigid) => Type::Rigid(rigid.clone()),
        Type::Constant(constant, arguments) => Type::Constant(
            constant.clone(),
            arguments
                .iter()
                .map(|argument| renumbered(argument, numbers))
                .collect(),
        ),
        Type::Arrow(parameter, result) => {
            Type::arrow(renumbered(parameter, numbers), renumbered(result, numbers))
        }
        Type::Lazy(inner) => Type::Lazy(Arc::new(renumbered(inner, numbers))),
        Type::Record(row) => Type::Record(Arc::new(Row {
            fields: row
                .fields
                .iter()
                .map(|(label, field)| (label.clone(), renumbered(field, numbers)))
                .collect(),
            rest: row.rest.as_ref().map(number),
        })),
    }
}

/// Names for the variables of a type, for printing.  Type variables are named `a`, `b`, `c` and
/// so on, and row variables `rest`, `rest2`, `rest3` and so on, each in order of first
/// appearance, as the design's section on type variables asks.
struct Names(HashMap<TypeVariable, String>);

impl Names {
    fn of(types: &[&Type]) -> Self {
        let order = types
            .iter()
            .fold(Vec::new(), |order, type_| appearances(type_, order));
        let rows = types
            .iter()
            .fold(Vec::new(), |rows, type_| row_variables(type_, rows));
        let (row_order, type_order): (Vec<_>, Vec<_>) = order
            .into_iter()
            .partition(|variable| rows.contains(variable));
        Self(
            type_order
                .into_iter()
                .enumerate()
                .map(|(index, variable)| (variable, variable_name(index)))
                .chain(
                    row_order
                        .into_iter()
                        .enumerate()
                        .map(|(index, variable)| (variable, row_variable_name(index))),
                )
                .collect(),
        )
    }
}

/// The variables that end the rows of a type added to `found`.  Inference keeps row variables
/// apart from type variables, so a variable that ends a row never stands for a type.
fn row_variables(type_: &Type, found: Vec<TypeVariable>) -> Vec<TypeVariable> {
    match type_ {
        Type::Variable(_) | Type::Rigid(_) => found,
        Type::Constant(_, arguments) => arguments
            .iter()
            .fold(found, |found, argument| row_variables(argument, found)),
        Type::Arrow(parameter, result) => row_variables(result, row_variables(parameter, found)),
        Type::Lazy(inner) => row_variables(inner, found),
        Type::Record(row) => row
            .fields
            .values()
            .fold(found, |found, field| row_variables(field, found))
            .into_iter()
            .chain(row.rest)
            .collect(),
    }
}

/// The variables of a type added to `found` in order of first appearance.
fn appearances(type_: &Type, found: Vec<TypeVariable>) -> Vec<TypeVariable> {
    let noted = |found: Vec<TypeVariable>, variable: TypeVariable| {
        if found.contains(&variable) {
            found
        } else {
            found.into_iter().chain([variable]).collect()
        }
    };
    match type_ {
        Type::Variable(variable) => noted(found, *variable),
        Type::Rigid(_) => found,
        Type::Constant(_, arguments) => arguments
            .iter()
            .fold(found, |found, argument| appearances(argument, found)),
        Type::Arrow(parameter, result) => appearances(result, appearances(parameter, found)),
        Type::Lazy(inner) => appearances(inner, found),
        Type::Record(row) => {
            let found = row
                .fields
                .values()
                .fold(found, |found, field| appearances(field, found));
            match row.rest {
                Some(rest) => noted(found, rest),
                None => found,
            }
        }
    }
}

fn variable_name(index: usize) -> String {
    let letter = char::from(b'a' + u8::try_from(index % 26).unwrap_or(0));
    match index / 26 {
        0 => letter.to_string(),
        round => format!("{letter}{round}"),
    }
}

/// The name `rest` for the first row variable, then `rest2`, `rest3` and so on.
fn row_variable_name(index: usize) -> String {
    match index {
        0 => "rest".to_owned(),
        index => format!("rest{}", index + 1),
    }
}

fn constant_name(constant: &Constant) -> &str {
    match constant {
        Constant::Integer => "Integer",
        Constant::Float => "Float",
        Constant::String => "String",
        Constant::List => "List",
        Constant::Tree => "Syntax",
        Constant::Data(_, name) => name,
    }
}

fn written(type_: &Type, names: &Names, nested: bool) -> String {
    let wrap = |text: String| if nested { format!("({text})") } else { text };
    match type_ {
        Type::Variable(variable) => names
            .0
            .get(variable)
            .cloned()
            .unwrap_or_else(|| format!("t{}", variable.0)),
        Type::Rigid(rigid) => rigid.name.to_string(),
        Type::Constant(Constant::Data(_, name), arguments)
            if &**name == "_,_" || &**name == "Pair" && arguments.len() == 2 =>
        {
            format!(
                "({}, {})",
                written(&arguments[0], names, false),
                written(&arguments[1], names, false)
            )
        }
        Type::Constant(constant, arguments) if arguments.is_empty() => {
            constant_name(constant).to_owned()
        }
        Type::Constant(constant, arguments) => wrap(
            std::iter::once(constant_name(constant).to_owned())
                .chain(
                    arguments
                        .iter()
                        .map(|argument| written(argument, names, true)),
                )
                .collect::<Vec<_>>()
                .join(" "),
        ),
        Type::Arrow(parameter, result) => wrap(format!(
            "{} → {}",
            written(parameter, names, matches!(**parameter, Type::Arrow(..))),
            written(result, names, false)
        )),
        Type::Lazy(inner) => wrap(format!("Lazy {}", written(inner, names, true))),
        Type::Record(row) if row.fields.is_empty() && row.rest.is_none() => "{}".to_owned(),
        Type::Record(row) => {
            let fields = row
                .fields
                .iter()
                .map(|(label, field)| format!("{label} : {}", written(field, names, false)))
                .collect::<Vec<_>>()
                .join(", ");
            match row.rest {
                Some(rest) => format!(
                    "{{ {fields} | {} }}",
                    names
                        .0
                        .get(&rest)
                        .cloned()
                        .unwrap_or_else(|| format!("t{}", rest.0))
                ),
                None => format!("{{ {fields} }}"),
            }
        }
    }
}

/// Two types written with one naming of their variables, as an error message needs them.
pub fn written_pair(first: &Type, second: &Type) -> (String, String) {
    let names = Names::of(&[first, second]);
    (
        written(first, &names, false),
        written(second, &names, false),
    )
}

impl fmt::Display for Type {
    fn fmt(&self, formatter: &mut fmt::Formatter<'_>) -> fmt::Result {
        formatter.write_str(&written(self, &Names::of(&[self]), false))
    }
}

impl fmt::Display for Scheme {
    fn fmt(&self, formatter: &mut fmt::Formatter<'_>) -> fmt::Result {
        let names = Names::of(&[&self.body]);
        let equality: Vec<String> = self
            .quantified
            .iter()
            .filter(|(_, admits)| *admits)
            .filter_map(|(variable, _)| names.0.get(variable).cloned())
            .collect();
        let body = written(&self.body, &names, false);
        if equality.is_empty() {
            formatter.write_str(&body)
        } else {
            write!(formatter, "Equatable {} => {body}", equality.join(" "))
        }
    }
}

#[cfg(test)]
mod tests {
    use super::*;

    fn field(label: &str, type_: Type) -> (Symbol, Type) {
        (Symbol::from(label), type_)
    }

    #[test]
    fn row_variables_are_named_apart_from_type_variables() {
        let [first, second, row, other_row] = [0, 1, 2, 3].map(TypeVariable);
        let relabel = Type::function(
            [
                Type::Variable(first),
                Type::record([field("label", Type::Variable(second))], Some(row)),
            ],
            Type::record([field("label", Type::Variable(first))], Some(row)),
        );
        assert_eq!(
            relabel.to_string(),
            "a → { label : b | rest } → { label : a | rest }"
        );
        let both = Type::function(
            [
                Type::record([field("x", Type::Variable(second))], Some(other_row)),
                Type::record([field("y", Type::Variable(first))], Some(row)),
            ],
            Type::Variable(first),
        );
        assert_eq!(both.to_string(), "{ x : a | rest } → { y : b | rest2 } → b");
    }

    #[test]
    fn a_scheme_marks_its_equality_variables_by_their_printed_names() {
        let [element, row] = [5, 4].map(TypeVariable);
        let scheme = Scheme {
            quantified: Arc::from([(element, true), (row, true)]),
            body: Type::arrow(
                Type::record([field("key", Type::Variable(element))], Some(row)),
                Type::integer(),
            ),
        };
        assert_eq!(
            scheme.to_string(),
            "Equatable a rest => { key : a | rest } → Integer"
        );
    }
}
