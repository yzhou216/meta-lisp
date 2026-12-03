// SPDX-FileCopyrightText: 2026 Yiyu Zhou <yiyu@yiyuzhou.io>
//
// SPDX-License-Identifier: GPL-3.0-or-later

//! The lowered program: first-order functions with numbered local slots, which the code
//! generator turns into LLVM IR.

use meta_lisp_kernel::Primitive;

use crate::symbols::Linkage;
use meta_lisp_tree::{Integer, Symbol};

/// The most parameters a function takes in the uniform calling convention.  A lambda of more
/// parameters is lowered to nested functions, and a call of more arguments to nested calls.
pub const MOST_PARAMETERS: usize = 6;

pub type FunctionId = usize;
pub type Slot = usize;

/// One module of a program, lowered on its own: its functions, the initializer that computes
/// its record, and the tables its code refers to by index.  Other modules are reached only
/// through symbols, so the module compiles to an object file of its own.
#[derive(Clone, Debug)]
pub struct LoweredModule {
    /// The part every symbol of the module starts with
    pub prefix: String,
    pub functions: Vec<Function>,
    /// The initializer's slots and body, which computes the module's record
    pub slots: usize,
    pub body: Code,
    pub constructors: Vec<Constructor>,
    /// Record shapes: the labels of a record, sorted
    pub shapes: Vec<Vec<Symbol>>,
    /// The top-level definitions the code reads or stores, the module's own and imported ones
    pub globals: Vec<Global>,
    /// The symbols of the globals that hold the records of the modules the code reads
    pub modules: Vec<String>,
}

/// A global that holds a top-level definition.
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct Global {
    pub symbol: String,
    pub linkage: Linkage,
}

/// What the runtime knows of a constructor.  Every module that uses a constructor emits the
/// same descriptor under the same symbol, and the linker keeps one of them, so a constructor
/// is identified by its descriptor's address.
#[derive(Clone, Debug)]
pub struct Constructor {
    pub name: Symbol,
    pub arity: usize,
    /// Position among the constructors of its type, which orders values and which a match
    /// tests
    pub index: usize,
    /// The symbol its descriptor is named by, before `$descriptor`
    pub symbol: String,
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
    /// The record of a module, which its initializer has computed, by its place among the
    /// module's `modules`
    ModuleValue(usize),
    /// A top-level definition, by its place among the module's `globals`: one of the module's
    /// own that an earlier group computed, or one of a module initialized before it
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
