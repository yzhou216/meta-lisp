// SPDX-FileCopyrightText: 2026 Yiyu Zhou <yiyu@yiyuzhou.io>
//
// SPDX-License-Identifier: GPL-3.0-or-later

//! Code generation: each lowered module as an LLVM IR module of its own, which `clang`
//! compiles to an object file, and a small entry module that initializes the modules in order
//! and runs the program, which `clang` links with the objects and the runtime library.
//!
//! A module defines its functions with internal linkage and its top-level definitions as
//! globals named by their symbols, and declares the globals of other modules that it reads.
//! What several modules need, the application helpers, the wrappers that make constructors and
//! primitives values, and the descriptors of constructors, every module emits with
//! `linkonce_odr` linkage under the same name, so the linker keeps one of each.  A constructor
//! is identified by the address of its descriptor, which is the same in every module.
//!
//! Every value is an `i64` word in the runtime's encoding.  Every function of a module uses
//! the uniform calling convention `tailcc i64 (i64 self, i64 x0, ..., i64 x5)`: `self` is the
//! closure being called, which holds what the function captured, and the unused parameters
//! are 0.  Calls go through the generated `ml_apply.N` functions, which handle exact, partial
//! and over-saturated application and use `tailcc` throughout, so a call in tail position is a
//! jump however many applications it passes through.  Local slots are `alloca`s, which LLVM
//! turns into registers.
//!
//! Values are reference counted, and the code follows the runtime's convention: a function
//! owns its arguments and its closure, and runtime operations consume what they are given.
//! Every read of a variable takes a new reference, and a function drops its owned slots and
//! its closure before it returns or makes a tail call.  Slots start at 0, which dropping
//! ignores, so a slot the path never bound costs nothing.  Variables that patterns bind borrow
//! from the value matched, which stays owned until the function ends.

use imbl::{HashMap, Vector};
use meta_lisp_diagnostics::{Diagnostic, Outcome};
use meta_lisp_kernel::Primitive;
use meta_lisp_lowering::{
    BUNDLED_PACKAGE, Clause, Code, Constructor, Decision, Linkage, LoweredModule, MOST_PARAMETERS,
    Occurrence, Pattern, Test, decision, mangled,
};

/// The runtime functions generated code calls, with their LLVM signatures.
const DECLARATIONS: &str = "\
declare i64 @ml_dup(i64)
declare void @ml_drop(i64)
declare i64 @ml_abort(i64)
declare i64 @ml_abort_literal(ptr)
declare i64 @ml_construct(ptr, ptr)
declare i64 @ml_constructor_index(i64)
declare i64 @ml_field(i64, i64)
declare i64 @ml_environment(i64, ptr)
declare i64 @ml_closure(ptr, i64, i64)
declare i64 @ml_closure_environment(i64)
declare i64 @ml_captured(i64, i64)
declare void @ml_environment_set(i64, i64, i64)
declare i64 @ml_function_kind(i64)
declare i64 @ml_arity(i64)
declare ptr @ml_code(i64)
declare i64 @ml_partial(i64, i64, ptr)
declare i64 @ml_partial_unpack(i64, ptr)
declare i64 @ml_partial_count(i64)
declare i64 @ml_thunk(i64)
declare i64 @ml_force_begin(i64)
declare i64 @ml_force_end(i64, i64)
declare i64 @ml_forced(i64)
declare i64 @ml_force_unshared(i64)
declare i64 @ml_float(double)
declare i64 @ml_integer_parse(ptr)
declare i64 @ml_integer_equal(i64, i64)
declare i64 @ml_float_equal(i64, i64)
declare i64 @ml_text(ptr, i64)
declare i64 @ml_text_equal(i64, i64)
declare i64 @ml_record(ptr, ptr)
declare i64 @ml_record_get(i64, ptr)
declare i64 @ml_record_update(i64, i64, ptr, ptr)
declare { i64, i1 } @llvm.sadd.with.overflow.i64(i64, i64)
declare { i64, i1 } @llvm.ssub.with.overflow.i64(i64, i64)
declare { i64, i1 } @llvm.smul.with.overflow.i64(i64, i64)
";

/// What a program hears when native code runs a primitive on syntax trees, which only macros
/// use and macros run in the interpreter.
const SYNTAX_AT_RUN_TIME: &str = "native code does not support syntax trees at run time yet";

/// A primitive that generated code computes inline when its arguments are words without
/// objects, leaving big integers, objects and overflow to the runtime.
#[derive(Clone, Copy, Debug)]
enum Inline {
    /// Arithmetic on small integers, through the LLVM intrinsic that reports overflow
    Add,
    Subtract,
    Multiply,
    /// Two small integers or constructors without fields, which are equal when their words are
    Equal,
    /// Two small integers, whose words are in the order of their values
    Compare,
}

fn inline(primitive: Primitive) -> Option<Inline> {
    match primitive {
        Primitive::IntegerAdd => Some(Inline::Add),
        Primitive::IntegerSubtract => Some(Inline::Subtract),
        Primitive::IntegerMultiply => Some(Inline::Multiply),
        Primitive::Equal => Some(Inline::Equal),
        Primitive::Compare => Some(Inline::Compare),
        _ => None,
    }
}

/// The runtime function that carries out a primitive, if native code supports it.
fn runtime_function(primitive: Primitive) -> Option<&'static str> {
    Some(match primitive {
        Primitive::IntegerAdd => "ml_integer_add",
        Primitive::IntegerSubtract => "ml_integer_subtract",
        Primitive::IntegerMultiply => "ml_integer_multiply",
        Primitive::IntegerDivide => "ml_integer_divide",
        Primitive::IntegerRemainder => "ml_integer_remainder",
        Primitive::IntegerToString => "ml_integer_to_string",
        Primitive::FloatAdd => "ml_float_add",
        Primitive::FloatSubtract => "ml_float_subtract",
        Primitive::FloatMultiply => "ml_float_multiply",
        Primitive::FloatDivide => "ml_float_divide",
        Primitive::FloatSquareRoot => "ml_float_square_root",
        Primitive::FloatFromInteger => "ml_float_from_integer",
        Primitive::FloatTruncate => "ml_float_truncate",
        Primitive::FloatToString => "ml_float_to_string",
        Primitive::StringAppend => "ml_string_append",
        Primitive::StringLength => "ml_string_length",
        Primitive::StringSlice => "ml_string_slice",
        Primitive::Equal => "ml_equal",
        Primitive::Compare => "ml_compare",
        Primitive::Show => "ml_show",
        Primitive::Abort => "ml_abort",
        Primitive::Introduce
        | Primitive::Render
        | Primitive::Location
        | Primitive::IsBound
        | Primitive::IsConstructor
        | Primitive::SameBinding => return None,
    })
}

/// The word of a small integer, when the integer fits in 63 bits.
fn small_integer(value: &meta_lisp_tree::Integer) -> Option<i64> {
    i64::try_from(value)
        .ok()
        .filter(|value| (-(1_i64 << 62)..(1_i64 << 62)).contains(value))
        .map(|value| ((value as u64) << 1 | 1) as i64)
}

/// A global's name in LLVM IR.  Symbols hold only letters, digits, `.`, `_` and `$`, which need
/// no quotes unless the symbol starts with a digit.
fn global(symbol: &str) -> String {
    if symbol.starts_with(|first: char| first.is_ascii_digit()) {
        format!("@\"{symbol}\"")
    } else {
        format!("@{symbol}")
    }
}

/// The global of a constructor's descriptor.
fn descriptor(constructor: &Constructor) -> String {
    global(&format!("{}$descriptor", constructor.symbol))
}

/// The word of a constructor without fields: its descriptor's address plus 2, as a constant.
fn nullary(constructor: &Constructor) -> String {
    format!(
        "ptrtoint (ptr getelementptr (i8, ptr {}, i64 2) to i64)",
        descriptor(constructor)
    )
}

/// The symbol of the function that lets a primitive be a value.
fn primitive_wrapper(primitive: Primitive) -> String {
    global(&format!(
        "{BUNDLED_PACKAGE}.kernel.{}$primitive",
        mangled(&primitive.name())
    ))
}

/// The symbol of the global that holds a module's record.
fn module_value(prefix: &str) -> String {
    global(&format!("{prefix}$module"))
}

/// The symbol of the function that computes a module's record.
fn initializer(prefix: &str) -> String {
    global(&format!("{prefix}$initialize"))
}

/// The symbol of the function that drops a module's globals, for the leak check.
fn releaser(prefix: &str) -> String {
    global(&format!("{prefix}$release"))
}

/// The message of an application of a value that is not a function, which every module's
/// application helpers share.
const NOT_A_FUNCTION: &str = "a value that is not a function was applied";

/// Bytes as the contents of an LLVM string constant.
fn escaped(bytes: &[u8]) -> String {
    bytes
        .iter()
        .map(|byte| match byte {
            b' '..=b'~' if *byte != b'"' && *byte != b'\\' => (*byte as char).to_string(),
            other => format!("\\{other:02X}"),
        })
        .collect()
}

/// The parameter list of the uniform calling convention.
fn parameters() -> String {
    std::iter::once("i64 %self".to_owned())
        .chain((0..MOST_PARAMETERS).map(|index| format!("i64 %p.{index}")))
        .collect::<Vec<_>>()
        .join(", ")
}

/// Arguments of the uniform calling convention, with 0 for the unused parameters.
fn uniform_arguments(closure: &str, arguments: &[String]) -> String {
    std::iter::once(format!("i64 {closure}"))
        .chain(
            (0..MOST_PARAMETERS)
                .map(|index| format!("i64 {}", arguments.get(index).map_or("0", String::as_str))),
        )
        .collect::<Vec<_>>()
        .join(", ")
}

/// A primitive of two arguments computed inline when both are small enough, and by the runtime
/// function `name` otherwise.  Words without objects need no references dropped, so the fast
/// path consumes its arguments by ignoring them, as the runtime function would.
fn inlined(inline: Inline, name: &str, left: &str, right: &str, body: Body) -> (String, Body) {
    let (result, body) = body.alloca("result", "i64");
    let (fast, body) = body.fresh("fast");
    let (slow, body) = body.fresh("slow");
    let (join, body) = body.fresh("join");
    let (applies, body) = match inline {
        Inline::Equal => {
            let (left_tag, body) = body.instruction("tag", format!("and i64 {left}, 3"));
            let (right_tag, body) = body.instruction("tag", format!("and i64 {right}, 3"));
            let (left_word, body) =
                body.instruction("immediate", format!("icmp ne i64 {left_tag}, 0"));
            let (right_word, body) =
                body.instruction("immediate", format!("icmp ne i64 {right_tag}, 0"));
            body.instruction("immediates", format!("and i1 {left_word}, {right_word}"))
        }
        Inline::Add | Inline::Subtract | Inline::Multiply | Inline::Compare => {
            let (both, body) = body.instruction("both", format!("and i64 {left}, {right}"));
            let (tag, body) = body.instruction("tag", format!("and i64 {both}, 1"));
            body.instruction("small", format!("icmp ne i64 {tag}, 0"))
        }
    };
    let body = body
        .line(format!("br i1 {applies}, label {fast}, label {slow}"))
        .label(&fast);
    let body = match inline {
        // With x and y the integers, (2x + 1) + 2y is 2(x + y) + 1, (2x + 1) - 2y is
        // 2(x - y) + 1, and 2x * y is 2xy, which overflow exactly when the result is not small
        Inline::Add | Inline::Subtract | Inline::Multiply => {
            let (intrinsic, scaled_left, scaled_right, body) = match inline {
                Inline::Multiply => {
                    let (doubled, body) = body.instruction("doubled", format!("sub i64 {left}, 1"));
                    let (value, body) = body.instruction("value", format!("ashr i64 {right}, 1"));
                    ("smul", doubled, value, body)
                }
                _ => {
                    let (doubled, body) =
                        body.instruction("doubled", format!("sub i64 {right}, 1"));
                    let intrinsic = if matches!(inline, Inline::Add) {
                        "sadd"
                    } else {
                        "ssub"
                    };
                    (intrinsic, left.to_owned(), doubled, body)
                }
            };
            let (pair, body) = body.instruction(
                "pair",
                format!(
                    "call {{ i64, i1 }} @llvm.{intrinsic}.with.overflow.i64(i64 {scaled_left}, i64 {scaled_right})"
                ),
            );
            let (value, body) =
                body.instruction("value", format!("extractvalue {{ i64, i1 }} {pair}, 0"));
            let (overflow, body) =
                body.instruction("overflow", format!("extractvalue {{ i64, i1 }} {pair}, 1"));
            let (value, body) = if matches!(inline, Inline::Multiply) {
                body.instruction("tagged", format!("or i64 {value}, 1"))
            } else {
                (value, body)
            };
            body.line(format!("store i64 {value}, ptr {result}"))
                .line(format!("br i1 {overflow}, label {slow}, label {join}"))
        }
        // The results are the small integers 1 and 0 for equality, and -1, 0 and 1 for order
        Inline::Equal => {
            let (same, body) = body.instruction("same", format!("icmp eq i64 {left}, {right}"));
            let (value, body) =
                body.instruction("equal", format!("select i1 {same}, i64 3, i64 1"));
            body.line(format!("store i64 {value}, ptr {result}"))
                .line(format!("br label {join}"))
        }
        Inline::Compare => {
            let (less, body) = body.instruction("less", format!("icmp slt i64 {left}, {right}"));
            let (greater, body) =
                body.instruction("greater", format!("icmp sgt i64 {left}, {right}"));
            let (not_less, body) =
                body.instruction("order", format!("select i1 {greater}, i64 3, i64 1"));
            let (value, body) =
                body.instruction("order", format!("select i1 {less}, i64 -1, i64 {not_less}"));
            body.line(format!("store i64 {value}, ptr {result}"))
                .line(format!("br label {join}"))
        }
    };
    let (called, body) = body.label(&slow).instruction(
        "called",
        format!("call i64 @{name}(i64 {left}, i64 {right})"),
    );
    let body = body
        .line(format!("store i64 {called}, ptr {result}"))
        .line(format!("br label {join}"))
        .label(&join);
    body.instruction("primitive", format!("load i64, ptr {result}"))
}

fn typed(arguments: &[String]) -> String {
    arguments
        .iter()
        .map(|argument| format!("i64 {argument}"))
        .collect::<Vec<_>>()
        .join(", ")
}

/// Constant data the functions refer to: strings, and arrays of labels for record updates.
#[derive(Clone, Debug, Default)]
struct Constants {
    strings: Vector<Vec<u8>>,
    interned: HashMap<Vec<u8>, usize>,
    label_arrays: Vector<Vec<usize>>,
}

impl Constants {
    /// The global of a string's bytes followed by a NUL.
    fn string(self, text: &str) -> (String, Constants) {
        let bytes = text.bytes().chain([0]).collect::<Vec<_>>();
        match self.interned.get(&bytes) {
            Some(index) => (format!("@str.{index}"), self),
            None => {
                let index = self.strings.len();
                (
                    format!("@str.{index}"),
                    Constants {
                        strings: self.strings + Vector::unit(bytes.clone()),
                        interned: self.interned.update(bytes, index),
                        ..self
                    },
                )
            }
        }
    }

    fn label_array(self, labels: &[meta_lisp_tree::Symbol]) -> (String, Constants) {
        let (indices, constants) =
            labels
                .iter()
                .fold((Vec::new(), self), |(indices, constants), label| {
                    let (global, constants) = constants.string(label);
                    let index = global
                        .trim_start_matches("@str.")
                        .parse::<usize>()
                        .unwrap_or_default();
                    (
                        indices.into_iter().chain([index]).collect::<Vec<_>>(),
                        constants,
                    )
                });
        let index = constants.label_arrays.len();
        (
            format!("@labels.{index}"),
            Constants {
                label_arrays: constants.label_arrays + Vector::unit(indices),
                ..constants
            },
        )
    }

    fn text(&self) -> String {
        let strings = self.strings.iter().enumerate().map(|(index, bytes)| {
            format!(
                "@str.{index} = private unnamed_addr constant [{} x i8] c\"{}\"\n",
                bytes.len(),
                escaped(bytes)
            )
        });
        let arrays = self.label_arrays.iter().enumerate().map(|(index, labels)| {
            format!(
                "@labels.{index} = private constant [{} x ptr] [{}]\n",
                labels.len(),
                labels
                    .iter()
                    .map(|label| format!("ptr @str.{label}"))
                    .collect::<Vec<_>>()
                    .join(", ")
            )
        });
        strings.chain(arrays).collect()
    }
}

/// The text of one function as it is built.  Emitting returns a new body, so the order of
/// instructions is the order of the calls that made them.
#[derive(Clone, Debug)]
struct Body {
    lines: Vector<String>,
    next: usize,
    /// `alloca`s for the entry block, found while emitting
    allocas: Vector<String>,
    constants: Constants,
    /// The slots the function owns, which it drops before it returns
    owned: Vector<String>,
    /// Whether the function has a closure of its own to drop
    has_self: bool,
}

impl Body {
    fn new(constants: Constants) -> Self {
        Self {
            lines: Vector::new(),
            next: 0,
            allocas: Vector::new(),
            constants,
            owned: Vector::new(),
            has_self: false,
        }
    }

    /// A body for a function that owns these slots, and its closure when `has_self` holds.
    fn owning(
        constants: Constants,
        owned: impl IntoIterator<Item = String>,
        has_self: bool,
    ) -> Self {
        Self {
            owned: owned.into_iter().collect(),
            has_self,
            ..Self::new(constants)
        }
    }

    /// An owned slot of the emitting code's own, for a value it computes and matches.
    fn temporary(self) -> (String, Body) {
        let (name, body) = self.alloca("temporary", "i64");
        let body = Body {
            allocas: body.allocas + Vector::unit(format!("  store i64 0, ptr {name}")),
            owned: body.owned + Vector::unit(name.clone()),
            ..body
        };
        (name, body)
    }

    /// Drops what the function owns, before it returns or makes a tail call.
    fn release(self) -> Body {
        let owned = self.owned.clone();
        let body = owned.iter().fold(self, |body, slot| {
            let (value, body) = body.instruction("owned", format!("load i64, ptr {slot}"));
            body.line(format!("call void @ml_drop(i64 {value})"))
        });
        if body.has_self {
            body.line("call void @ml_drop(i64 %self)".to_owned())
        } else {
            body
        }
    }

    /// A new reference to a word that is borrowed.  A constant word is a small integer, a
    /// constructor without fields or an empty place, never an object, so it needs none.
    fn duplicate(self, word: &str) -> (String, Body) {
        if word.starts_with('%') {
            self.instruction("duplicate", format!("call i64 @ml_dup(i64 {word})"))
        } else {
            (word.to_owned(), self)
        }
    }

    fn fresh(self, prefix: &str) -> (String, Body) {
        (
            format!("%{prefix}.{}", self.next),
            Body {
                next: self.next + 1,
                ..self
            },
        )
    }

    fn line(self, text: String) -> Body {
        Body {
            lines: self.lines + Vector::unit(format!("  {text}")),
            ..self
        }
    }

    fn label(self, name: &str) -> Body {
        Body {
            lines: self.lines + Vector::unit(format!("{}:", name.trim_start_matches('%'))),
            ..self
        }
    }

    /// An instruction with a result, and the result's name.
    fn instruction(self, prefix: &str, text: String) -> (String, Body) {
        let (name, body) = self.fresh(prefix);
        let body = body.line(format!("{name} = {text}"));
        (name, body)
    }

    fn alloca(self, prefix: &str, text: &str) -> (String, Body) {
        let (name, body) = self.fresh(prefix);
        let line = format!("  {name} = alloca {text}");
        (
            name,
            Body {
                allocas: body.allocas + Vector::unit(line),
                ..body
            },
        )
    }

    fn string(self, text: &str) -> (String, Body) {
        let (global, constants) = self.constants.string(text);
        (global, Body { constants, ..self })
    }

    /// The words stored in a new array, for a runtime function that takes a pointer and a
    /// count.  An empty array is a null pointer.
    fn array(self, values: &[String]) -> (String, Body) {
        if values.is_empty() {
            return ("null".to_owned(), self);
        }
        let (array, body) = self.alloca("array", &format!("[{} x i64]", values.len()));
        let body = values
            .iter()
            .enumerate()
            .fold(body, |body, (index, value)| {
                let (element, body) = body.instruction(
                    "element",
                    format!(
                        "getelementptr inbounds [{} x i64], ptr {array}, i64 0, i64 {index}",
                        values.len()
                    ),
                );
                body.line(format!("store i64 {value}, ptr {element}"))
            });
        (array, body)
    }

    /// A branch on a condition: the body continues in a new block where it holds, and jumps
    /// to `otherwise` where it does not.
    fn check(self, condition: &str, otherwise: &str) -> Body {
        let (ok, body) = self.fresh("ok");
        body.line(format!("br i1 {condition}, label {ok}, label {otherwise}"))
            .label(&ok)
    }

    fn finish(self, header: &str, entry: Vec<String>) -> (String, Constants) {
        let text = std::iter::once(format!("{header} {{\nentry:\n"))
            .chain(self.allocas.iter().map(|line| format!("{line}\n")))
            .chain(entry.into_iter().map(|line| format!("  {line}\n")))
            .chain(self.lines.iter().map(|line| format!("{line}\n")))
            .chain(["}\n\n".to_owned()])
            .collect();
        (text, self.constants)
    }
}

struct Generator<'module> {
    module: &'module LoweredModule,
}

/// A lowered module as LLVM IR text.
pub fn generate(module: &LoweredModule) -> Outcome<String> {
    let generator = Generator { module };
    let (functions, constants) = module.functions.iter().enumerate().try_fold(
        (String::new(), Constants::default()),
        |(text, constants), (index, function)| {
            let (function_text, constants) = generator.function(index, function, constants)?;
            Ok::<_, Box<Diagnostic>>((text + &function_text, constants))
        },
    )?;
    let (initializer, constants) = generator.initializer(constants)?;
    let (shapes, constants) = generator.shapes(constants);
    let applies = (1..=MOST_PARAMETERS)
        .map(apply_function)
        .collect::<String>();
    Ok([
        format!(
            "; The module {} of a Meta Lisp program, generated by the Meta Lisp compiler {}\n\n",
            module.prefix,
            env!("CARGO_PKG_VERSION")
        ),
        DECLARATIONS.to_owned(),
        primitive_declarations(),
        "\n".to_owned(),
        constants.text(),
        shared_constants(),
        generator.descriptors(),
        shapes,
        "\n".to_owned(),
        generator.globals(),
        functions,
        initializer,
        generator.release(),
        generator.wrappers(),
        applies,
        force_function(),
    ]
    .concat())
}

/// The entry module of a program whose modules, named by their prefixes, are initialized in
/// order, and whose module `main` the program prints.
pub fn generate_entry(modules: &[&str], main: usize) -> String {
    let declarations = modules
        .iter()
        .map(|prefix| {
            format!(
                "declare void {}()\ndeclare void {}()\n{} = external global i64\n",
                initializer(prefix),
                releaser(prefix),
                module_value(prefix)
            )
        })
        .collect::<String>();
    let initializers = modules
        .iter()
        .map(|prefix| format!("  call void {}()\n", initializer(prefix)))
        .collect::<String>();
    let releases = modules
        .iter()
        .map(|prefix| format!("  call void {}()\n", releaser(prefix)))
        .collect::<String>();
    let main_value = modules
        .get(main)
        .map_or_else(|| "0".to_owned(), |prefix| module_value(prefix));
    format!(
        "; The entry of a Meta Lisp program, generated by the Meta Lisp compiler {}\n\n\
         declare i32 @ml_run(ptr, ptr)\ndeclare i64 @ml_dup(i64)\n{declarations}\n\
         define i64 @ml_program() {{\nentry:\n{initializers}  %value = load i64, ptr {main_value}\n  %main = call i64 @ml_dup(i64 %value)\n  ret i64 %main\n}}\n\n\
         define void @ml_release() {{\nentry:\n{releases}  ret void\n}}\n\n\
         define i32 @main(i32 %count, ptr %arguments) {{\nentry:\n  %status = call i32 @ml_run(ptr @ml_program, ptr @ml_release)\n  ret i32 %status\n}}\n",
        env!("CARGO_PKG_VERSION")
    )
}

/// Constant data that the shared helpers refer to, which every module emits under one name.
fn shared_constants() -> String {
    [NOT_A_FUNCTION, SYNTAX_AT_RUN_TIME]
        .iter()
        .zip(["@ml_apply.message", "@ml_syntax.message"])
        .map(|(text, name)| {
            let bytes = text.bytes().chain([0]).collect::<Vec<_>>();
            format!(
                "{name} = linkonce_odr constant [{} x i8] c\"{}\"\n",
                bytes.len(),
                escaped(&bytes)
            )
        })
        .collect()
}

fn primitive_declarations() -> String {
    Primitive::ALL
        .iter()
        .filter_map(|primitive| runtime_function(*primitive).map(|name| (name, primitive.arity())))
        .filter(|(name, _)| *name != "ml_abort")
        .map(|(name, arity)| format!("declare i64 @{name}({})\n", vec!["i64"; arity].join(", ")))
        .collect()
}

/// `ml_apply.N`: a function value applied to N arguments.
fn apply_function(count: usize) -> String {
    let arguments = (0..count)
        .map(|index| format!("%a.{index}"))
        .collect::<Vec<_>>();
    let body = Body::new(Constants::default());
    let message = "@ml_apply.message";
    let (kind, body) = body.instruction("kind", "call i64 @ml_function_kind(i64 %f)".to_owned());
    let body = body.line(format!(
        "switch i64 {kind}, label %not.function [ i64 1, label %closure i64 2, label %partial ]"
    ));
    let body = body
        .label("not.function")
        .line(format!(
            "%never = call i64 @ml_abort_literal(ptr {message})"
        ))
        .line("ret i64 %never".to_owned());
    // Fewer arguments than the function takes make a partial application, and more apply the
    // result of the first ones to the rest
    let saturate = |body: Body, function: &str, arity: &str, exact: &dyn Fn(Body) -> Body| {
        let cases = (1..=MOST_PARAMETERS)
            .filter(|arity| *arity != count)
            .map(|arity| format!("i64 {arity}, label %{function}.arity.{arity}"))
            .collect::<Vec<_>>()
            .join(" ");
        let body = body.line(format!(
            "switch i64 {arity}, label %not.function [ i64 {count}, label %{function}.exact {cases} ]"
        ));
        let body = exact(body.label(&format!("{function}.exact")));
        (1..=MOST_PARAMETERS)
            .filter(|arity| *arity != count)
            .fold(body, |body, arity| {
                let body = body.label(&format!("{function}.arity.{arity}"));
                if arity > count {
                    let (array, body) = body.array(&arguments);
                    let (partial, body) = body.instruction(
                        "partial",
                        format!("call i64 @ml_partial(i64 %f, i64 {count}, ptr {array})"),
                    );
                    body.line(format!("ret i64 {partial}"))
                } else {
                    let (first, rest) = arguments.split_at(arity);
                    let (result, body) = body.instruction(
                        "result",
                        format!(
                            "call tailcc i64 @ml_apply.{arity}(i64 %f, {})",
                            typed(first)
                        ),
                    );
                    let (last, body) = body.instruction(
                        "result",
                        format!(
                            "tail call tailcc i64 @ml_apply.{}(i64 {result}, {})",
                            rest.len(),
                            typed(rest)
                        ),
                    );
                    body.line(format!("ret i64 {last}"))
                }
            })
    };
    let body = body.label("closure");
    let (arity, body) = body.instruction("arity", "call i64 @ml_arity(i64 %f)".to_owned());
    let body = saturate(body, "closure", &arity, &|body: Body| {
        let (code, body) = body.instruction("code", "call ptr @ml_code(i64 %f)".to_owned());
        let (result, body) = body.instruction(
            "result",
            format!(
                "tail call tailcc i64 {code}({})",
                uniform_arguments("%f", &arguments)
            ),
        );
        body.line(format!("ret i64 {result}"))
    });
    let body = body.label("partial");
    let (remaining, body) = body.instruction("remaining", "call i64 @ml_arity(i64 %f)".to_owned());
    let body = saturate(body, "partial", &remaining, &|body: Body| {
        // The partial application's arguments, then these, fill the target's parameters
        let (buffer, body) = body.alloca("buffer", &format!("[{} x i64]", 2 * MOST_PARAMETERS));
        let (held, body) =
            body.instruction("held", "call i64 @ml_partial_count(i64 %f)".to_owned());
        let (target, body) = body.instruction(
            "target",
            format!("call i64 @ml_partial_unpack(i64 %f, ptr {buffer})"),
        );
        let body = arguments
            .iter()
            .enumerate()
            .fold(body, |body, (index, argument)| {
                let (position, body) =
                    body.instruction("position", format!("add i64 {held}, {index}"));
                let (element, body) = body.instruction(
                    "element",
                    format!(
                        "getelementptr inbounds [{} x i64], ptr {buffer}, i64 0, i64 {position}",
                        2 * MOST_PARAMETERS
                    ),
                );
                body.line(format!("store i64 {argument}, ptr {element}"))
            });
        let (loaded, body) =
            (0..MOST_PARAMETERS).fold((Vec::new(), body), |(loaded, body), index| {
                let (element, body) = body.instruction(
                    "element",
                    format!(
                        "getelementptr inbounds [{} x i64], ptr {buffer}, i64 0, i64 {index}",
                        2 * MOST_PARAMETERS
                    ),
                );
                let (value, body) = body.instruction("value", format!("load i64, ptr {element}"));
                (loaded.into_iter().chain([value]).collect::<Vec<_>>(), body)
            });
        let (code, body) = body.instruction("code", format!("call ptr @ml_code(i64 {target})"));
        let (result, body) = body.instruction(
            "result",
            format!(
                "tail call tailcc i64 {code}({})",
                uniform_arguments(&target, &loaded)
            ),
        );
        body.line(format!("ret i64 {result}"))
    });
    body.finish(
        &format!(
            "define linkonce_odr tailcc i64 @ml_apply.{count}(i64 %f, {})",
            typed(&arguments)
        ),
        Vec::new(),
    )
    .0
}

/// `ml_force`: the value of a lazy value, computing and recording it the first time.
fn force_function() -> String {
    let body = Body::new(Constants::default())
        .line("%closure = call i64 @ml_force_begin(i64 %v)".to_owned())
        .line("%pending = icmp ne i64 %closure, 0".to_owned())
        .line("br i1 %pending, label %run, label %ready".to_owned())
        .label("run")
        .line("%self = call i64 @ml_dup(i64 %closure)".to_owned())
        .line("%code = call ptr @ml_code(i64 %self)".to_owned())
        .line(format!(
            "%result = call tailcc i64 %code({})",
            uniform_arguments("%self", &[])
        ))
        .line("%stored = call i64 @ml_force_end(i64 %v, i64 %result)".to_owned())
        .line("ret i64 %stored".to_owned())
        .label("ready")
        .line("%value = call i64 @ml_forced(i64 %v)".to_owned())
        .line("ret i64 %value".to_owned());
    body.finish(
        "define linkonce_odr tailcc i64 @ml_force(i64 %v)",
        Vec::new(),
    )
    .0
}

impl Generator<'_> {
    /// The module's own record and top-level definitions, defined here, and the records and
    /// definitions of other modules that it reads, declared.
    fn globals(&self) -> String {
        let own = format!("{} = global i64 0\n", module_value(&self.module.prefix));
        let records = self
            .module
            .modules
            .iter()
            .filter(|symbol| global(symbol) != module_value(&self.module.prefix))
            .map(|symbol| format!("{} = external global i64\n", global(symbol)));
        let definitions = self.module.globals.iter().map(|definition| {
            let name = global(&definition.symbol);
            match definition.linkage {
                Linkage::External => format!("{name} = global i64 0\n"),
                Linkage::Internal => format!("{name} = internal global i64 0\n"),
                Linkage::Imported => format!("{name} = external global i64\n"),
            }
        });
        std::iter::once(own)
            .chain(records)
            .chain(definitions)
            .chain(["\n".to_owned()])
            .collect()
    }

    /// The function that drops the module's record and its own globals, which the entry
    /// module calls at exit for the leak check.
    fn release(&self) -> String {
        let owned = std::iter::once(module_value(&self.module.prefix)).chain(
            self.module
                .globals
                .iter()
                .filter(|definition| definition.linkage != Linkage::Imported)
                .map(|definition| global(&definition.symbol)),
        );
        let releases = owned
            .enumerate()
            .map(|(index, name)| {
                format!("  %held.{index} = load i64, ptr {name}\n  call void @ml_drop(i64 %held.{index})\n")
            })
            .collect::<String>();
        format!(
            "define void {}() {{\nentry:\n{releases}  ret void\n}}\n\n",
            releaser(&self.module.prefix)
        )
    }

    /// The descriptors of the constructors the module uses, with their names.
    fn descriptors(&self) -> String {
        self.module
            .constructors
            .iter()
            .map(|constructor| {
                let name = global(&format!("{}$name", constructor.symbol));
                let bytes = constructor.name.bytes().chain([0]).collect::<Vec<_>>();
                format!(
                    "{name} = linkonce_odr constant [{} x i8] c\"{}\"\n{} = linkonce_odr constant {{ ptr, i64, i64 }} {{ ptr {name}, i64 {}, i64 {} }}, align 8\n",
                    bytes.len(),
                    escaped(&bytes),
                    descriptor(constructor),
                    constructor.arity,
                    constructor.index
                )
            })
            .collect()
    }

    fn shapes(&self, constants: Constants) -> (String, Constants) {
        self.module.shapes.iter().enumerate().fold(
            (String::new(), constants),
            |(text, constants), (index, labels)| {
                let (globals, constants) = labels.iter().fold(
                    (Vec::new(), constants),
                    |(globals, constants), label| {
                        let (global, constants) = constants.string(label);
                        (globals.into_iter().chain([format!("ptr {global}")]).collect::<Vec<_>>(), constants)
                    },
                );
                let array = if globals.is_empty() {
                    "zeroinitializer".to_owned()
                } else {
                    format!("[{}]", globals.join(", "))
                };
                (
                    text + &format!(
                        "@shape.{index} = private constant {{ i64, [{} x ptr] }} {{ i64 {}, [{} x ptr] {array} }}\n",
                        labels.len(),
                        labels.len(),
                        labels.len()
                    ),
                    constants,
                )
            },
        )
    }

    /// Functions that let constructors and primitives be values.
    fn wrappers(&self) -> String {
        let constructors = self
            .module
            .constructors
            .iter()
            .filter(|constructor| constructor.arity > 0)
            .map(|constructor| {
                let fields = (0..constructor.arity)
                    .map(|field| format!("%p.{field}"))
                    .collect::<Vec<_>>();
                let body = Body::new(Constants::default())
                    .line("call void @ml_drop(i64 %self)".to_owned());
                let (array, body) = body.array(&fields);
                let (value, body) = body.instruction(
                    "value",
                    format!(
                        "call i64 @ml_construct(ptr {}, ptr {array})",
                        descriptor(constructor)
                    ),
                );
                body.line(format!("ret i64 {value}"))
                    .finish(
                        &format!(
                            "define linkonce_odr tailcc i64 {}({})",
                            global(&format!("{}$constructor", constructor.symbol)),
                            parameters()
                        ),
                        Vec::new(),
                    )
                    .0
            });
        let primitives = Primitive::ALL.iter().map(|primitive| {
            let arguments = (0..primitive.arity())
                .map(|field| format!("%p.{field}"))
                .collect::<Vec<_>>();
            let call = match runtime_function(*primitive) {
                Some(name) => format!("call i64 @{name}({})", typed(&arguments)),
                None => "call i64 @ml_abort_literal(ptr @ml_syntax.message)".to_owned(),
            };
            format!(
                "define linkonce_odr tailcc i64 {}({}) {{\nentry:\n  call void @ml_drop(i64 %self)\n  %value = {call}\n  ret i64 %value\n}}\n\n",
                primitive_wrapper(*primitive),
                parameters(),
            )
        });
        constructors.chain(primitives).collect()
    }

    /// The module's initializer, which computes its record and stores it in the module's
    /// global.
    fn initializer(&self, constants: Constants) -> Outcome<(String, Constants)> {
        let module = self.module;
        let borrowed = borrowed_slots(&module.body);
        let owned = (0..module.slots)
            .filter(|slot| !borrowed.contains(slot))
            .map(|slot| format!("%slot.{slot}"));
        let body = Body::owning(constants, owned, false);
        let (value, body) = self.value(&module.body, body)?;
        let body = body
            .release()
            .line(format!(
                "store i64 {value}, ptr {}",
                module_value(&module.prefix)
            ))
            .line("ret void".to_owned());
        Ok(body.finish(
            &format!("define void {}()", initializer(&module.prefix)),
            slots(module.slots, 0),
        ))
    }

    fn function(
        &self,
        index: usize,
        function: &meta_lisp_lowering::Function,
        constants: Constants,
    ) -> Outcome<(String, Constants)> {
        let borrowed = borrowed_slots(&function.body);
        let owned = (0..function.slots)
            .filter(|slot| !borrowed.contains(slot))
            .map(|slot| format!("%slot.{slot}"));
        let body = self.tail(&function.body, Body::owning(constants, owned, true))?;
        let entry = slots(function.slots, function.arity)
            .into_iter()
            .chain((0..function.arity).map(|slot| format!("store i64 %p.{slot}, ptr %slot.{slot}")))
            .collect();
        Ok(body.finish(
            &format!(
                "; {}\ndefine internal tailcc i64 @function.{index}({})",
                function.name.replace('\n', " "),
                parameters()
            ),
            entry,
        ))
    }

    fn arity(&self, function: usize) -> usize {
        self.module.functions[function].arity
    }

    fn values(&self, codes: &[Code], body: Body) -> Outcome<(Vec<String>, Body)> {
        codes
            .iter()
            .try_fold((Vec::new(), body), |(values, body), code| {
                let (value, body) = self.value(code, body)?;
                Ok((values.into_iter().chain([value]).collect(), body))
            })
    }

    /// A closure of a function and the values it captures.
    fn closure(&self, function: usize, captures: &[String], body: Body) -> (String, Body) {
        let (environment, body) = if captures.is_empty() {
            ("0".to_owned(), body)
        } else {
            let (array, body) = body.array(captures);
            body.instruction(
                "environment",
                format!(
                    "call i64 @ml_environment(i64 {}, ptr {array})",
                    captures.len()
                ),
            )
        };
        body.instruction(
            "closure",
            format!(
                "call i64 @ml_closure(ptr @function.{function}, i64 {}, i64 {environment})",
                self.arity(function)
            ),
        )
    }

    /// Code in tail position, which ends its block.
    fn tail(&self, code: &Code, body: Body) -> Outcome<Body> {
        match code {
            Code::Apply {
                function,
                arguments,
                tail: true,
            } if !arguments.is_empty() => {
                let (function, body) = self.value(function, body)?;
                let (arguments, body) = self.values(arguments, body)?;
                let (result, body) = body.release().instruction(
                    "result",
                    format!(
                        "tail call tailcc i64 @ml_apply.{}(i64 {function}, {})",
                        arguments.len(),
                        typed(&arguments)
                    ),
                );
                Ok(body.line(format!("ret i64 {result}")))
            }
            Code::Call {
                function,
                closure,
                arguments,
                tail: true,
            } => {
                let (closure, body) = self.value(closure, body)?;
                let (arguments, body) = self.values(arguments, body)?;
                let (result, body) = body.release().instruction(
                    "result",
                    format!(
                        "tail call tailcc i64 @function.{function}({})",
                        uniform_arguments(&closure, &arguments)
                    ),
                );
                Ok(body.line(format!("ret i64 {result}")))
            }
            Code::Match {
                scrutinees,
                clauses,
                tail: true,
            } => self.matching(scrutinees, clauses, None, body),
            // A lazy value that nothing else refers to is computed by a tail call of its
            // closure, and any other is forced as usual
            Code::Force(inner) => {
                let (value, body) = self.value(inner, body)?;
                let body = body.release();
                let (closure, body) = body.instruction(
                    "closure",
                    format!("call i64 @ml_force_unshared(i64 {value})"),
                );
                let (unshared, body) =
                    body.instruction("unshared", format!("icmp ne i64 {closure}, 0"));
                let (direct, body) = body.fresh("direct");
                let (shared, body) = body.fresh("shared");
                let body = body
                    .line(format!("br i1 {unshared}, label {direct}, label {shared}"))
                    .label(&direct);
                let (code, body) =
                    body.instruction("code", format!("call ptr @ml_code(i64 {closure})"));
                let (result, body) = body.instruction(
                    "result",
                    format!(
                        "tail call tailcc i64 {code}({})",
                        uniform_arguments(&closure, &[])
                    ),
                );
                let body = body.line(format!("ret i64 {result}")).label(&shared);
                let (forced, body) = body.instruction(
                    "forced",
                    format!("tail call tailcc i64 @ml_force(i64 {value})"),
                );
                Ok(body.line(format!("ret i64 {forced}")))
            }
            Code::Let {
                slot,
                value,
                body: rest,
            } => {
                let (value, body) = self.value(value, body)?;
                self.tail(
                    rest,
                    body.line(format!("store i64 {value}, ptr %slot.{slot}")),
                )
            }
            Code::Group {
                environment,
                captures,
                members,
                body: rest,
            } => self.tail(rest, self.group(*environment, captures, members, body)?),
            Code::Fill {
                environment,
                index,
                slot,
                body: rest,
            } => self.tail(rest, self.fill(*environment, *index, *slot, body)),
            Code::SetGlobal {
                global,
                slot,
                body: rest,
            } => self.tail(rest, self.set_global(*global, *slot, body)),
            other => {
                let (value, body) = self.value(other, body)?;
                Ok(body.release().line(format!("ret i64 {value}")))
            }
        }
    }

    fn set_global(&self, index: usize, slot: usize, body: Body) -> Body {
        let (value, body) = body.instruction("value", format!("load i64, ptr %slot.{slot}"));
        let (value, body) = body.duplicate(&value);
        body.line(format!(
            "store i64 {value}, ptr {}",
            global(&self.module.globals[index].symbol)
        ))
    }

    fn fill(&self, environment: usize, index: usize, slot: usize, body: Body) -> Body {
        let (environment, body) =
            body.instruction("environment", format!("load i64, ptr %slot.{environment}"));
        let (value, body) = body.instruction("value", format!("load i64, ptr %slot.{slot}"));
        let (value, body) = body.duplicate(&value);
        body.line(format!(
            "call void @ml_environment_set(i64 {environment}, i64 {index}, i64 {value})"
        ))
    }

    fn group(
        &self,
        slot: usize,
        captures: &[Code],
        members: &[(usize, usize)],
        body: Body,
    ) -> Outcome<Body> {
        let (captured, body) = self.values(captures, body)?;
        let (environment, body) = if captured.is_empty() {
            ("0".to_owned(), body)
        } else {
            let (array, body) = body.array(&captured);
            body.instruction(
                "environment",
                format!(
                    "call i64 @ml_environment(i64 {}, ptr {array})",
                    captured.len()
                ),
            )
        };
        let body = body.line(format!("store i64 {environment}, ptr %slot.{slot}"));
        Ok(members.iter().fold(body, |body, (slot, function)| {
            let (environment, body) = body.duplicate(&environment);
            let (closure, body) = body.instruction(
                "closure",
                format!(
                    "call i64 @ml_closure(ptr @function.{function}, i64 {}, i64 {environment})",
                    self.arity(*function)
                ),
            );
            body.line(format!("store i64 {closure}, ptr %slot.{slot}"))
        }))
    }

    /// A word the code goes on borrowing: a slot or a captured value as it is, or anything else
    /// computed into a temporary slot that the function drops when it ends.
    fn borrowed(&self, code: &Code, body: Body) -> Outcome<(String, Body)> {
        match code {
            Code::Local(slot) => {
                Ok(body.instruction("local", format!("load i64, ptr %slot.{slot}")))
            }
            Code::Captured(index) => Ok(body.instruction(
                "captured",
                format!("call i64 @ml_captured(i64 %self, i64 {index})"),
            )),
            other => {
                let (value, body) = self.value(other, body)?;
                let (temporary, body) = body.temporary();
                let body = body.line(format!("store i64 {value}, ptr {temporary}"));
                Ok((value, body))
            }
        }
    }

    /// Code whose value, owned, the body goes on with, leaving its block open.
    fn value(&self, code: &Code, body: Body) -> Outcome<(String, Body)> {
        match code {
            Code::Local(_) | Code::Captured(_) => {
                let (word, body) = self.borrowed(code, body)?;
                Ok(body.duplicate(&word))
            }
            Code::Member(function) => {
                let (environment, body) = body.instruction(
                    "environment",
                    "call i64 @ml_closure_environment(i64 %self)".to_owned(),
                );
                let (environment, body) = body.duplicate(&environment);
                Ok(body.instruction(
                    "closure",
                    format!(
                        "call i64 @ml_closure(ptr @function.{function}, i64 {}, i64 {environment})",
                        self.arity(*function)
                    ),
                ))
            }
            Code::OwnClosure => Ok(body.duplicate("%self")),
            Code::ModuleValue(index) => {
                let (word, body) = body.instruction(
                    "module",
                    format!("load i64, ptr {}", global(&self.module.modules[*index])),
                );
                Ok(body.duplicate(&word))
            }
            Code::Global(index) => {
                let (word, body) = body.instruction(
                    "global",
                    format!(
                        "load i64, ptr {}",
                        global(&self.module.globals[*index].symbol)
                    ),
                );
                Ok(body.duplicate(&word))
            }
            Code::SetGlobal {
                global,
                slot,
                body: rest,
            } => self.value(rest, self.set_global(*global, *slot, body)),
            Code::Integer(value) => match small_integer(value) {
                Some(word) => Ok((word.to_string(), body)),
                None => {
                    let (digits, body) = body.string(&value.to_string());
                    Ok(body.instruction(
                        "integer",
                        format!("call i64 @ml_integer_parse(ptr {digits})"),
                    ))
                }
            },
            Code::Float(value) => Ok(body.instruction(
                "float",
                format!("call i64 @ml_float(double 0x{:016X})", value.to_bits()),
            )),
            Code::Text(text) => {
                let (bytes, body) = body.string(text);
                Ok(body.instruction(
                    "text",
                    format!("call i64 @ml_text(ptr {bytes}, i64 {})", text.len()),
                ))
            }
            Code::Nullary(index) => Ok((nullary(&self.module.constructors[*index]), body)),
            Code::Construct(index, fields) => {
                let (fields, body) = self.values(fields, body)?;
                let (array, body) = body.array(&fields);
                Ok(body.instruction(
                    "constructed",
                    format!(
                        "call i64 @ml_construct(ptr {}, ptr {array})",
                        descriptor(&self.module.constructors[*index])
                    ),
                ))
            }
            Code::ConstructorValue(index) => {
                let constructor = &self.module.constructors[*index];
                Ok(body.instruction(
                    "constructor",
                    format!(
                        "call i64 @ml_closure(ptr {}, i64 {}, i64 0)",
                        global(&format!("{}$constructor", constructor.symbol)),
                        constructor.arity
                    ),
                ))
            }
            Code::Primitive(primitive, arguments) => {
                let (arguments, body) = self.values(arguments, body)?;
                match (
                    runtime_function(*primitive),
                    inline(*primitive),
                    &arguments[..],
                ) {
                    (Some(name), Some(inline), [left, right]) => {
                        Ok(inlined(inline, name, left, right, body))
                    }
                    (Some(name), _, _) => Ok(body.instruction(
                        "primitive",
                        format!("call i64 @{name}({})", typed(&arguments)),
                    )),
                    (None, _, _) => {
                        self.value(&Code::Unsupported(SYNTAX_AT_RUN_TIME.to_owned()), body)
                    }
                }
            }
            Code::Unsupported(message) => {
                let (message, body) = body.string(message);
                Ok(body.instruction(
                    "never",
                    format!("call i64 @ml_abort_literal(ptr {message})"),
                ))
            }
            Code::PrimitiveValue(primitive) => Ok(body.instruction(
                "primitive",
                format!(
                    "call i64 @ml_closure(ptr {}, i64 {}, i64 0)",
                    primitive_wrapper(*primitive),
                    primitive.arity()
                ),
            )),
            Code::Closure { function, captures } => {
                let (captured, body) = self.values(captures, body)?;
                Ok(self.closure(*function, &captured, body))
            }
            Code::Thunk { function, captures } => {
                let (captured, body) = self.values(captures, body)?;
                let (closure, body) = self.closure(*function, &captured, body);
                Ok(body.instruction("thunk", format!("call i64 @ml_thunk(i64 {closure})")))
            }
            Code::Force(inner) => {
                let (inner, body) = self.value(inner, body)?;
                Ok(body.instruction("forced", format!("call tailcc i64 @ml_force(i64 {inner})")))
            }
            Code::Group {
                environment,
                captures,
                members,
                body: rest,
            } => self.value(rest, self.group(*environment, captures, members, body)?),
            Code::Fill {
                environment,
                index,
                slot,
                body: rest,
            } => self.value(rest, self.fill(*environment, *index, *slot, body)),
            Code::Unfilled => Ok(("0".to_owned(), body)),
            Code::Let {
                slot,
                value,
                body: rest,
            } => {
                let (value, body) = self.value(value, body)?;
                self.value(
                    rest,
                    body.line(format!("store i64 {value}, ptr %slot.{slot}")),
                )
            }
            Code::Apply {
                function,
                arguments,
                ..
            } => {
                let (function, body) = self.value(function, body)?;
                let (arguments, body) = self.values(arguments, body)?;
                if arguments.is_empty() {
                    return Ok((function, body));
                }
                Ok(body.instruction(
                    "result",
                    format!(
                        "call tailcc i64 @ml_apply.{}(i64 {function}, {})",
                        arguments.len(),
                        typed(&arguments)
                    ),
                ))
            }
            Code::Call {
                function,
                closure,
                arguments,
                ..
            } => {
                let (closure, body) = self.value(closure, body)?;
                let (arguments, body) = self.values(arguments, body)?;
                Ok(body.instruction(
                    "result",
                    format!(
                        "call tailcc i64 @function.{function}({})",
                        uniform_arguments(&closure, &arguments)
                    ),
                ))
            }
            Code::Match {
                scrutinees,
                clauses,
                ..
            } => {
                let (result, body) = body.alloca("result", "i64");
                let body = self.matching(scrutinees, clauses, Some(&result), body)?;
                Ok(body.instruction("matched", format!("load i64, ptr {result}")))
            }
            Code::Record { shape, values } => {
                let (values, body) = self.values(values, body)?;
                let (array, body) = body.array(&values);
                Ok(body.instruction(
                    "record",
                    format!("call i64 @ml_record(ptr @shape.{shape}, ptr {array})"),
                ))
            }
            Code::Field { record, label } => {
                let (record, body) = self.value(record, body)?;
                let (label, body) = body.string(label);
                Ok(body.instruction(
                    "field",
                    format!("call i64 @ml_record_get(i64 {record}, ptr {label})"),
                ))
            }
            Code::Update { record, fields } => {
                let (record, body) = self.value(record, body)?;
                let labels = fields
                    .iter()
                    .map(|(label, _)| label.clone())
                    .collect::<Vec<_>>();
                let values = fields
                    .iter()
                    .map(|(_, value)| value.clone())
                    .collect::<Vec<_>>();
                let (values, body) = self.values(&values, body)?;
                let (array, body) = body.array(&values);
                let (labels, constants) = body.constants.clone().label_array(&labels);
                let body = Body { constants, ..body };
                Ok(body.instruction(
                    "record",
                    format!(
                        "call i64 @ml_record_update(i64 {record}, i64 {}, ptr {labels}, ptr {array})",
                        values.len()
                    ),
                ))
            }
        }
    }

    /// The clauses of a match, through their decision tree.  The tree's leaves bind each
    /// clause's variables and jump to the clause's body, which appears once however many leaves
    /// reach it.  With a result slot, each body stores its value there and the code goes on
    /// after the match; without one, each body returns.
    fn matching(
        &self,
        scrutinees: &[Code],
        clauses: &[Clause],
        result: Option<&str>,
        body: Body,
    ) -> Outcome<Body> {
        let (subjects, body) =
            scrutinees
                .iter()
                .try_fold((Vec::new(), body), |(subjects, body), scrutinee| {
                    let (subject, body) = self.borrowed(scrutinee, body)?;
                    Ok::<_, Box<Diagnostic>>((
                        subjects.into_iter().chain([subject]).collect::<Vec<_>>(),
                        body,
                    ))
                })?;
        let tree = decision(clauses, scrutinees.len());
        let (label, body) = body.fresh("match");
        let label = label.trim_start_matches('%').to_owned();
        let found = subjects
            .into_iter()
            .enumerate()
            .map(|(index, subject)| (Occurrence::root(index), subject))
            .collect::<HashMap<_, _>>();
        let body = self.decide(&tree, &found, clauses, &label, body)?;
        let reached = reached_clauses(&tree);
        let body = reached.iter().try_fold(body, |body, clause| {
            let body = body.label(&format!("{label}.body.{clause}"));
            match result {
                None => self.tail(&clauses[*clause].body, body),
                Some(result) => {
                    let (value, body) = self.value(&clauses[*clause].body, body)?;
                    Ok::<_, Box<Diagnostic>>(
                        body.line(format!("store i64 {value}, ptr {result}"))
                            .line(format!("br label %{label}.done")),
                    )
                }
            }
        })?;
        Ok(match result {
            None => body,
            Some(_) => body.label(&format!("{label}.done")),
        })
    }

    /// A decision tree's tests.  `found` holds the occurrences found so far, borrowed.
    fn decide(
        &self,
        tree: &Decision,
        found: &HashMap<Occurrence, String>,
        clauses: &[Clause],
        label: &str,
        body: Body,
    ) -> Outcome<Body> {
        match tree {
            Decision::Fail => {
                let (message, body) =
                    body.string("no clause of this function matches its arguments");
                Ok(body
                    .line(format!("call i64 @ml_abort_literal(ptr {message})"))
                    .line("unreachable".to_owned()))
            }
            Decision::Leaf {
                clause,
                bindings,
                otherwise,
            } => {
                let body = bindings.iter().fold(body, |body, (slot, occurrence)| {
                    body.line(format!("store i64 {}, ptr %slot.{slot}", found[occurrence]))
                });
                let target = format!("br label %{label}.body.{clause}");
                match (&clauses[*clause].guard, otherwise) {
                    (Some((expression, pattern)), Some(otherwise)) => {
                        let (failed, body) = body.fresh("guard.failed");
                        let (value, body) = self.borrowed(expression, body)?;
                        let body = self.test(pattern, &value, &failed, body)?;
                        let body = body.line(target).label(&failed);
                        self.decide(otherwise, found, clauses, label, body)
                    }
                    _ => Ok(body.line(target)),
                }
            }
            Decision::Switch {
                occurrence,
                cases,
                default,
            } => {
                let subject = found[occurrence].clone();
                let (labels, body) = cases.iter().fold((Vec::new(), body), |(labels, body), _| {
                    let (case, body) = body.fresh("case");
                    (labels.into_iter().chain([case]).collect::<Vec<_>>(), body)
                });
                let (fallback, body) = body.fresh("default");
                let small = |test: &Test| match test {
                    Test::Integer(value) => small_integer(value),
                    _ => None,
                };
                let body = match cases.first().map(|(test, _)| test) {
                    // The constructors of one type differ in their positions in the type, which
                    // is what the switch tests
                    Some(Test::Constructor { .. }) => {
                        let (position, body) = body.instruction(
                            "constructor",
                            format!("call i64 @ml_constructor_index(i64 {subject})"),
                        );
                        let arms = cases
                            .iter()
                            .zip(&labels)
                            .map(|((test, _), case)| match test {
                                Test::Constructor { descriptor, .. } => format!(
                                    "i64 {}, label {case}",
                                    self.module.constructors[*descriptor].index
                                ),
                                _ => String::new(),
                            })
                            .collect::<Vec<_>>()
                            .join(" ");
                        body.line(format!(
                            "switch i64 {position}, label {fallback} [ {arms} ]"
                        ))
                    }
                    _ if cases.iter().all(|(test, _)| small(test).is_some()) => {
                        let arms = cases
                            .iter()
                            .zip(&labels)
                            .filter_map(|((test, _), case)| {
                                small(test).map(|word| format!("i64 {word}, label {case}"))
                            })
                            .collect::<Vec<_>>()
                            .join(" ");
                        body.line(format!("switch i64 {subject}, label {fallback} [ {arms} ]"))
                    }
                    // Big integers, floats and strings are compared one case after another
                    _ => cases
                        .iter()
                        .zip(&labels)
                        .try_fold(body, |body, ((test, _), case)| {
                            let (function, literal) = match test {
                                Test::Integer(value) => {
                                    ("ml_integer_equal", Code::Integer(value.clone()))
                                }
                                Test::Float(value) => ("ml_float_equal", Code::Float(*value)),
                                Test::Text(value) => ("ml_text_equal", Code::Text(value.clone())),
                                Test::Constructor { .. } => ("ml_integer_equal", Code::Unfilled),
                            };
                            let (literal, body) = self.value(&literal, body)?;
                            let (equal, body) = body.instruction(
                                "equal",
                                format!("call i64 @{function}(i64 {subject}, i64 {literal})"),
                            );
                            let body = body.line(format!("call void @ml_drop(i64 {literal})"));
                            let (condition, body) =
                                body.instruction("same", format!("icmp ne i64 {equal}, 0"));
                            let (next, body) = body.fresh("next");
                            Ok::<_, Box<Diagnostic>>(
                                body.line(format!("br i1 {condition}, label {case}, label {next}"))
                                    .label(&next),
                            )
                        })?
                        .line(format!("br label {fallback}")),
                };
                let body = cases.iter().zip(&labels).try_fold(
                    body,
                    |body, ((test, case_tree), case)| {
                        let body = body.label(case);
                        let arity = match test {
                            Test::Constructor { arity, .. } => *arity,
                            _ => 0,
                        };
                        let (found, body) =
                            (0..arity).fold((found.clone(), body), |(found, body), index| {
                                let (field, body) = body.instruction(
                                    "field",
                                    format!("call i64 @ml_field(i64 {subject}, i64 {index})"),
                                );
                                (found.update(occurrence.field(index), field), body)
                            });
                        self.decide(case_tree, &found, clauses, label, body)
                    },
                )?;
                self.decide(default, found, clauses, label, body.label(&fallback))
            }
        }
    }

    /// A test of a pattern against a value: the body continues where it matches, with its
    /// variables stored, and jumps to `otherwise` where it does not.
    fn test(&self, pattern: &Pattern, subject: &str, otherwise: &str, body: Body) -> Outcome<Body> {
        match pattern {
            Pattern::Wildcard => Ok(body),
            Pattern::Bind(slot) => Ok(body.line(format!("store i64 {subject}, ptr %slot.{slot}"))),
            Pattern::Integer(value) => match small_integer(value) {
                Some(word) => {
                    let (condition, body) =
                        body.instruction("same", format!("icmp eq i64 {subject}, {word}"));
                    Ok(body.check(&condition, otherwise))
                }
                None => {
                    let (literal, body) = self.value(&Code::Integer(value.clone()), body)?;
                    self.equality("ml_integer_equal", subject, &literal, otherwise, body)
                }
            },
            Pattern::Float(value) => {
                let (literal, body) = self.value(&Code::Float(*value), body)?;
                self.equality("ml_float_equal", subject, &literal, otherwise, body)
            }
            Pattern::Text(value) => {
                let (literal, body) = self.value(&Code::Text(value.clone()), body)?;
                self.equality("ml_text_equal", subject, &literal, otherwise, body)
            }
            Pattern::Constructor {
                descriptor,
                arguments,
            } => {
                let (found, body) = body.instruction(
                    "constructor",
                    format!("call i64 @ml_constructor_index(i64 {subject})"),
                );
                let (condition, body) = body.instruction(
                    "same",
                    format!(
                        "icmp eq i64 {found}, {}",
                        self.module.constructors[*descriptor].index
                    ),
                );
                let body = body.check(&condition, otherwise);
                arguments
                    .iter()
                    .enumerate()
                    .try_fold(body, |body, (index, argument)| {
                        let (field, body) = body.instruction(
                            "field",
                            format!("call i64 @ml_field(i64 {subject}, i64 {index})"),
                        );
                        self.test(argument, &field, otherwise, body)
                    })
            }
            Pattern::As(slot, inner) => self.test(
                inner,
                subject,
                otherwise,
                body.line(format!("store i64 {subject}, ptr %slot.{slot}")),
            ),
            Pattern::Or(alternatives) => {
                let (label, body) = body.fresh("alternative");
                let label = label.trim_start_matches('%').to_owned();
                let next = |index: usize| {
                    if index < alternatives.len() {
                        format!("%{label}.{index}")
                    } else {
                        otherwise.to_owned()
                    }
                };
                let body = alternatives.iter().enumerate().try_fold(
                    body,
                    |body, (index, alternative)| {
                        let body = if index == 0 {
                            body
                        } else {
                            body.label(&next(index))
                        };
                        let body = self.test(alternative, subject, &next(index + 1), body)?;
                        Ok::<_, Box<Diagnostic>>(body.line(format!("br label %{label}.matched")))
                    },
                )?;
                Ok(body.label(&format!("{label}.matched")))
            }
        }
    }

    fn equality(
        &self,
        function: &str,
        subject: &str,
        literal: &str,
        otherwise: &str,
        body: Body,
    ) -> Outcome<Body> {
        let (equal, body) = body.instruction(
            "equal",
            format!("call i64 @{function}(i64 {subject}, i64 {literal})"),
        );
        let body = body.line(format!("call void @ml_drop(i64 {literal})"));
        let (condition, body) = body.instruction("same", format!("icmp ne i64 {equal}, 0"));
        Ok(body.check(&condition, otherwise))
    }
}

/// The clauses a decision tree can reach, in order.
fn reached_clauses(tree: &Decision) -> std::collections::BTreeSet<usize> {
    match tree {
        Decision::Fail => std::collections::BTreeSet::new(),
        Decision::Leaf {
            clause, otherwise, ..
        } => std::iter::once(*clause)
            .chain(
                otherwise
                    .iter()
                    .flat_map(|otherwise| reached_clauses(otherwise)),
            )
            .collect(),
        Decision::Switch { cases, default, .. } => cases
            .iter()
            .flat_map(|(_, case)| reached_clauses(case))
            .chain(reached_clauses(default))
            .collect(),
    }
}

/// The `alloca`s of a function's slots, each 0 until it is bound, except its parameters.
fn slots(count: usize, parameters: usize) -> Vec<String> {
    (0..count)
        .flat_map(|slot| {
            std::iter::once(format!("%slot.{slot} = alloca i64"))
                .chain((slot >= parameters).then(|| format!("store i64 0, ptr %slot.{slot}")))
        })
        .collect()
}

/// The slots that patterns bind in a function's code, which borrow from the values matched.
fn borrowed_slots(code: &Code) -> std::collections::BTreeSet<usize> {
    fn pattern(pattern: &Pattern) -> Vec<usize> {
        match pattern {
            Pattern::Bind(slot) => vec![*slot],
            Pattern::As(slot, inner) => {
                std::iter::once(*slot).chain(pattern_slots(inner)).collect()
            }
            Pattern::Constructor { arguments, .. } => {
                arguments.iter().flat_map(pattern_slots).collect()
            }
            Pattern::Or(alternatives) => alternatives.iter().flat_map(pattern_slots).collect(),
            Pattern::Wildcard | Pattern::Integer(_) | Pattern::Float(_) | Pattern::Text(_) => {
                Vec::new()
            }
        }
    }
    fn pattern_slots(inner: &Pattern) -> Vec<usize> {
        pattern(inner)
    }
    let nested = |codes: Vec<&Code>| {
        codes
            .into_iter()
            .flat_map(borrowed_slots)
            .collect::<Vec<_>>()
    };
    match code {
        Code::Match {
            scrutinees,
            clauses,
            ..
        } => nested(scrutinees.iter().collect())
            .into_iter()
            .chain(clauses.iter().flat_map(|clause| {
                clause
                    .patterns
                    .iter()
                    .flat_map(pattern)
                    .chain(clause.guard.iter().flat_map(|(expression, guard)| {
                        borrowed_slots(expression).into_iter().chain(pattern(guard))
                    }))
                    .chain(borrowed_slots(&clause.body))
                    .collect::<Vec<_>>()
            }))
            .collect(),
        Code::Construct(_, codes) | Code::Primitive(_, codes) => {
            nested(codes.iter().collect()).into_iter().collect()
        }
        Code::Closure { captures, .. } | Code::Thunk { captures, .. } => {
            nested(captures.iter().collect()).into_iter().collect()
        }
        Code::Group { captures, body, .. } => nested(captures.iter().chain([&**body]).collect())
            .into_iter()
            .collect(),
        Code::Let { value, body, .. } => nested(vec![value, body]).into_iter().collect(),
        Code::Fill { body, .. } | Code::SetGlobal { body, .. } => borrowed_slots(body),
        Code::Apply {
            function,
            arguments,
            ..
        } => nested(std::iter::once(&**function).chain(arguments).collect())
            .into_iter()
            .collect(),
        Code::Call {
            closure, arguments, ..
        } => nested(std::iter::once(&**closure).chain(arguments).collect())
            .into_iter()
            .collect(),
        Code::Record { values, .. } => nested(values.iter().collect()).into_iter().collect(),
        Code::Field { record, .. } | Code::Force(record) => borrowed_slots(record),
        Code::Update { record, fields } => nested(
            std::iter::once(&**record)
                .chain(fields.iter().map(|(_, value)| value))
                .collect(),
        )
        .into_iter()
        .collect(),
        Code::Local(_)
        | Code::Captured(_)
        | Code::Member(_)
        | Code::OwnClosure
        | Code::ModuleValue(_)
        | Code::Global(_)
        | Code::Integer(_)
        | Code::Float(_)
        | Code::Text(_)
        | Code::Nullary(_)
        | Code::ConstructorValue(_)
        | Code::PrimitiveValue(_)
        | Code::Unfilled
        | Code::Unsupported(_) => std::collections::BTreeSet::new(),
    }
}
