// SPDX-FileCopyrightText: 2026 Yiyu Zhou <yiyu@yiyuzhou.io>
//
// SPDX-License-Identifier: GPL-3.0-or-later

//! The lowered program: first-order functions with numbered local slots, which the code
//! generator turns into LLVM IR.

use meta_lisp_kernel::{ModuleId, Primitive};
use meta_lisp_tree::{Integer, Symbol};

/// The most parameters a function takes in the uniform calling convention.  A lambda of more
/// parameters is lowered to nested functions, and a call of more arguments to nested calls.
pub const MOST_PARAMETERS: usize = 6;

pub type FunctionId = usize;
pub type Slot = usize;

/// A whole program: every function, the modules in the order they are initialized, and the
/// constant tables the code refers to.
#[derive(Clone, Debug)]
pub struct Program {
    pub functions: Vec<Function>,
    pub modules: Vec<Module>,
    pub constructors: Vec<Constructor>,
    /// Record shapes: the labels of a record, sorted
    pub shapes: Vec<Vec<Symbol>>,
    /// The module whose `main` the program prints
    pub main: usize,
    /// How many top-level definitions the program's modules make, each in a global
    pub globals: usize,
}

/// A module's initializer, which computes its record.
#[derive(Clone, Debug)]
pub struct Module {
    pub id: ModuleId,
    pub slots: usize,
    pub body: Code,
}

/// What the runtime knows of a constructor.  Descriptor 0 is `%nil` and 1 is `%cons`.
#[derive(Clone, Debug)]
pub struct Constructor {
    pub name: Symbol,
    pub arity: usize,
    /// Position among the constructors of its type, which orders values
    pub index: usize,
}

/// A function of the uniform calling convention.  Its parameters are its first slots, and it
/// reads what it captured through the closure it is called with.
#[derive(Clone, Debug)]
pub struct Function {
    pub name: String,
    pub arity: usize,
    pub slots: usize,
    pub body: Code,
}

#[derive(Clone, Debug)]
pub enum Code {
    Local(Slot),
    /// A value the running closure captured
    Captured(usize),
    /// Another function of the running closure's recursive group, sharing its environment
    Member(FunctionId),
    /// The closure the running function was called with.  The functions of a recursive group
    /// share one environment, so a member calls the others with its own closure.
    OwnClosure,
    /// The record of a module, which its initializer has computed
    ModuleValue(usize),
    /// A top-level definition of a module that an earlier initializer computed
    Global(usize),
    /// A top-level definition, computed into a slot, stored for the modules after it
    SetGlobal {
        global: usize,
        slot: Slot,
        body: Box<Code>,
    },
    Integer(Integer),
    Float(f64),
    Text(String),
    /// A constructor without fields
    Nullary(usize),
    Construct(usize, Vec<Code>),
    /// A constructor of fields as a function value
    ConstructorValue(usize),
    Primitive(Primitive, Vec<Code>),
    /// A primitive as a function value
    PrimitiveValue(Primitive),
    Closure {
        function: FunctionId,
        captures: Vec<Code>,
    },
    /// The functions of a recursive group, which share one environment, bound to slots.  The
    /// environment is also bound, so that the group's values can be filled in once computed.
    Group {
        environment: Slot,
        captures: Vec<Code>,
        members: Vec<(Slot, FunctionId)>,
        body: Box<Code>,
    },
    /// A recursive group's value, computed into a slot, stored in the group's environment for
    /// the group's functions to read
    Fill {
        environment: Slot,
        index: usize,
        slot: Slot,
        body: Box<Code>,
    },
    /// The place of a recursive group's value in its environment before the value is computed
    Unfilled,
    Let {
        slot: Slot,
        value: Box<Code>,
        body: Box<Code>,
    },
    Apply {
        function: Box<Code>,
        arguments: Vec<Code>,
        tail: bool,
    },
    /// A call of a known function with as many arguments as it takes, which needs none of the
    /// checks that `Apply` makes.  The function reads its captured values through `closure`.
    Call {
        function: FunctionId,
        closure: Box<Code>,
        arguments: Vec<Code>,
        tail: bool,
    },
    /// The first clause whose patterns match the scrutinees and whose guard holds
    Match {
        scrutinees: Vec<Code>,
        clauses: Vec<Clause>,
        tail: bool,
    },
    Record {
        shape: usize,
        values: Vec<Code>,
    },
    Field {
        record: Box<Code>,
        label: Symbol,
    },
    Update {
        record: Box<Code>,
        fields: Vec<(Symbol, Code)>,
    },
    /// A thunk whose function of no parameters computes the value
    Thunk {
        function: FunctionId,
        captures: Vec<Code>,
    },
    Force(Box<Code>),
    /// Something native code cannot do yet, which aborts with a message if it runs
    Unsupported(String),
}

#[derive(Clone, Debug)]
pub struct Clause {
    pub patterns: Vec<Pattern>,
    pub guard: Option<(Code, Pattern)>,
    pub body: Code,
}

#[derive(Clone, Debug)]
pub enum Pattern {
    Wildcard,
    Bind(Slot),
    Integer(Integer),
    Float(f64),
    Text(String),
    Constructor {
        descriptor: usize,
        arguments: Vec<Pattern>,
    },
    /// A pattern that also binds the whole value
    As(Slot, Box<Pattern>),
    /// Alternatives that bind the same slots
    Or(Vec<Pattern>),
}
