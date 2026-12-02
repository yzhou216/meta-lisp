// SPDX-FileCopyrightText: 2026 Yiyu Zhou <yiyu@yiyuzhou.io>
//
// SPDX-License-Identifier: GPL-3.0-or-later

//! Code generation: a lowered program as LLVM IR text, which `clang` compiles and links with
//! the runtime library.
//!
//! Every value is an `i64` word in the runtime's encoding.  Every function of the program uses
//! the uniform calling convention `tailcc i64 (i64 self, i64 x0, ..., i64 x5)`: `self` is the
//! closure being called, which holds what the function captured, and the unused parameters
//! are 0.  Calls go through the generated `ml_apply.N` functions, which handle exact, partial
//! and over-saturated application and use `tailcc` throughout, so a call in tail position is a
//! jump however many applications it passes through.  Local slots are `alloca`s, which LLVM
//! turns into registers.

use imbl::{HashMap, Vector};
use meta_lisp_diagnostics::{Diagnostic, Outcome};
use meta_lisp_kernel::Primitive;
use meta_lisp_lowering::{Clause, Code, MOST_PARAMETERS, Pattern, Program};

/// The runtime functions generated code calls, with their LLVM signatures.
const DECLARATIONS: &str = "\
declare void @ml_init(ptr, i64)
declare i32 @ml_run(ptr)
declare i64 @ml_abort(i64)
declare i64 @ml_abort_literal(ptr)
declare i64 @ml_construct(i64, i64, ptr)
declare i64 @ml_descriptor(i64)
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
declare i64 @ml_partial_target(i64)
declare i64 @ml_partial_count(i64)
declare void @ml_partial_fill(i64, ptr)
declare i64 @ml_thunk(i64)
declare i64 @ml_force_begin(i64)
declare i64 @ml_force_end(i64, i64)
declare i64 @ml_forced(i64)
declare i64 @ml_float(double)
declare i64 @ml_integer_parse(ptr)
declare i64 @ml_integer_equal(i64, i64)
declare i64 @ml_float_equal(i64, i64)
declare i64 @ml_text(ptr, i64)
declare i64 @ml_text_equal(i64, i64)
declare i64 @ml_record(ptr, ptr)
declare i64 @ml_record_get(i64, ptr)
declare i64 @ml_record_update(i64, i64, ptr, ptr)
";

/// What a program hears when native code runs a primitive on syntax trees, which only macros
/// use and macros run in the interpreter.
const SYNTAX_AT_RUN_TIME: &str = "native code does not support syntax trees at run time yet";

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
        Primitive::Introduce | Primitive::Render => return None,
    })
}

/// The word of a small integer, when the integer fits in 63 bits.
fn small_integer(value: &meta_lisp_tree::Integer) -> Option<i64> {
    i64::try_from(value)
        .ok()
        .filter(|value| (-(1_i64 << 62)..(1_i64 << 62)).contains(value))
        .map(|value| ((value as u64) << 1 | 1) as i64)
}

/// The word of a constructor without fields.
fn nullary(descriptor: usize) -> i64 {
    ((descriptor as u64) << 2 | 2) as i64
}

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
}

impl Body {
    fn new(constants: Constants) -> Self {
        Self {
            lines: Vector::new(),
            next: 0,
            allocas: Vector::new(),
            constants,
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

struct Generator<'program> {
    program: &'program Program,
}

/// A lowered program as LLVM IR text.
pub fn generate(program: &Program) -> Outcome<String> {
    let generator = Generator { program };
    let (functions, constants) = program.functions.iter().enumerate().try_fold(
        (String::new(), Constants::default()),
        |(text, constants), (index, function)| {
            let (function_text, constants) = generator.function(index, function, constants)?;
            Ok::<_, Box<Diagnostic>>((text + &function_text, constants))
        },
    )?;
    let (modules, constants) = program.modules.iter().enumerate().try_fold(
        (String::new(), constants),
        |(text, constants), (index, module)| {
            let (module_text, constants) = generator.module(index, module, constants)?;
            Ok::<_, Box<Diagnostic>>((text + &module_text, constants))
        },
    )?;
    let (descriptors, constants) = generator.descriptors(constants);
    let (shapes, constants) = generator.shapes(constants);
    let (wrappers, constants) = generator.wrappers(constants);
    let (applies, constants) =
        (1..=MOST_PARAMETERS).fold((String::new(), constants), |(text, constants), count| {
            let (apply, constants) = apply_function(count, constants);
            (text + &apply, constants)
        });
    let (force, constants) = force_function(constants);
    Ok([
        "; Generated by the Meta Lisp compiler\n\n".to_owned(),
        DECLARATIONS.to_owned(),
        primitive_declarations(),
        "\n".to_owned(),
        constants.text(),
        descriptors,
        shapes,
        "\n".to_owned(),
        generator.globals(),
        functions,
        modules,
        wrappers,
        applies,
        force,
        generator.entry(),
    ]
    .concat())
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
fn apply_function(count: usize, constants: Constants) -> (String, Constants) {
    let arguments = (0..count)
        .map(|index| format!("%a.{index}"))
        .collect::<Vec<_>>();
    let body = Body::new(constants);
    let (message, body) = body.string("a value that is not a function was applied");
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
        let (target, body) =
            body.instruction("target", "call i64 @ml_partial_target(i64 %f)".to_owned());
        let (held, body) =
            body.instruction("held", "call i64 @ml_partial_count(i64 %f)".to_owned());
        let body = body.line(format!("call void @ml_partial_fill(i64 %f, ptr {buffer})"));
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
            "define internal tailcc i64 @ml_apply.{count}(i64 %f, {})",
            typed(&arguments)
        ),
        Vec::new(),
    )
}

/// `ml_force`: the value of a lazy value, computing and recording it the first time.
fn force_function(constants: Constants) -> (String, Constants) {
    let body = Body::new(constants)
        .line("%closure = call i64 @ml_force_begin(i64 %v)".to_owned())
        .line("%pending = icmp ne i64 %closure, 0".to_owned())
        .line("br i1 %pending, label %run, label %ready".to_owned())
        .label("run")
        .line("%code = call ptr @ml_code(i64 %closure)".to_owned())
        .line(format!(
            "%result = call tailcc i64 %code({})",
            uniform_arguments("%closure", &[])
        ))
        .line("%stored = call i64 @ml_force_end(i64 %v, i64 %result)".to_owned())
        .line("ret i64 %stored".to_owned())
        .label("ready")
        .line("%value = call i64 @ml_forced(i64 %v)".to_owned())
        .line("ret i64 %value".to_owned());
    body.finish("define internal tailcc i64 @ml_force(i64 %v)", Vec::new())
}

impl Generator<'_> {
    fn globals(&self) -> String {
        (0..self.program.modules.len())
            .map(|index| format!("@module.{index}.value = internal global i64 0\n"))
            .chain(
                (0..self.program.globals)
                    .map(|index| format!("@global.{index} = internal global i64 0\n")),
            )
            .chain(["\n".to_owned()])
            .collect()
    }

    fn entry(&self) -> String {
        let initializers = (0..self.program.modules.len())
            .map(|index| {
                format!(
                    "  %value.{index} = call i64 @module.{index}()\n  store i64 %value.{index}, ptr @module.{index}.value\n"
                )
            })
            .collect::<String>();
        format!(
            "define i64 @ml_program() {{\nentry:\n{initializers}  ret i64 %value.{}\n}}\n\n\
             define i32 @main(i32 %count, ptr %arguments) {{\nentry:\n  call void @ml_init(ptr @ml.descriptors, i64 {})\n  %status = call i32 @ml_run(ptr @ml_program)\n  ret i32 %status\n}}\n",
            self.program.main,
            self.program.constructors.len()
        )
    }

    fn descriptors(&self, constants: Constants) -> (String, Constants) {
        let (entries, constants) = self.program.constructors.iter().fold(
            (Vec::new(), constants),
            |(entries, constants), constructor| {
                let (name, constants) = constants.string(&constructor.name);
                (
                    entries
                        .into_iter()
                        .chain([format!(
                            "{{ ptr, i64, i64 }} {{ ptr {name}, i64 {}, i64 {} }}",
                            constructor.arity, constructor.index
                        )])
                        .collect::<Vec<_>>(),
                    constants,
                )
            },
        );
        (
            format!(
                "@ml.descriptors = private constant [{} x {{ ptr, i64, i64 }}] [{}]\n",
                entries.len(),
                entries.join(", ")
            ),
            constants,
        )
    }

    fn shapes(&self, constants: Constants) -> (String, Constants) {
        self.program.shapes.iter().enumerate().fold(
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
    fn wrappers(&self, constants: Constants) -> (String, Constants) {
        let constructors = self
            .program
            .constructors
            .iter()
            .enumerate()
            .filter(|(_, constructor)| constructor.arity > 0)
            .fold(
                (String::new(), constants),
                |(text, constants), (index, constructor)| {
                    let fields = (0..constructor.arity)
                        .map(|field| format!("%p.{field}"))
                        .collect::<Vec<_>>();
                    let body = Body::new(constants);
                    let (array, body) = body.array(&fields);
                    let (value, body) = body.instruction(
                        "value",
                        format!(
                            "call i64 @ml_construct(i64 {index}, i64 {}, ptr {array})",
                            constructor.arity
                        ),
                    );
                    let (function, constants) = body.line(format!("ret i64 {value}")).finish(
                        &format!(
                            "define internal tailcc i64 @constructor.{index}({})",
                            parameters()
                        ),
                        Vec::new(),
                    );
                    (text + &function, constants)
                },
            );
        let (constructors, constants) = constructors;
        let (unsupported, constants) = constants.string(SYNTAX_AT_RUN_TIME);
        let primitives = Primitive::ALL
            .iter()
            .enumerate()
            .map(|(index, primitive)| {
                let arguments = (0..primitive.arity()).map(|field| format!("%p.{field}")).collect::<Vec<_>>();
                let call = match runtime_function(*primitive) {
                    Some(name) => format!("call i64 @{name}({})", typed(&arguments)),
                    None => format!("call i64 @ml_abort_literal(ptr {unsupported})"),
                };
                format!(
                    "define internal tailcc i64 @primitive.{index}({}) {{\nentry:\n  %value = {call}\n  ret i64 %value\n}}\n\n",
                    parameters(),
                )
            })
            .collect::<String>();
        (constructors + &primitives, constants)
    }

    fn module(
        &self,
        index: usize,
        module: &meta_lisp_lowering::Module,
        constants: Constants,
    ) -> Outcome<(String, Constants)> {
        let body = Body::new(constants);
        let (value, body) = self.value(&module.body, body)?;
        let body = body.line(format!("ret i64 {value}"));
        Ok(body.finish(
            &format!("define internal i64 @module.{index}()"),
            slots(module.slots),
        ))
    }

    fn function(
        &self,
        index: usize,
        function: &meta_lisp_lowering::Function,
        constants: Constants,
    ) -> Outcome<(String, Constants)> {
        let body = self.tail(&function.body, Body::new(constants))?;
        let entry = slots(function.slots)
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
        self.program.functions[function].arity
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
                let (result, body) = body.instruction(
                    "result",
                    format!(
                        "tail call tailcc i64 @ml_apply.{}(i64 {function}, {})",
                        arguments.len(),
                        typed(&arguments)
                    ),
                );
                Ok(body.line(format!("ret i64 {result}")))
            }
            Code::Match {
                scrutinees,
                clauses,
                tail: true,
            } => self.matching(scrutinees, clauses, None, body),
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
                Ok(body.line(format!("ret i64 {value}")))
            }
        }
    }

    fn set_global(&self, global: usize, slot: usize, body: Body) -> Body {
        let (value, body) = body.instruction("value", format!("load i64, ptr %slot.{slot}"));
        body.line(format!("store i64 {value}, ptr @global.{global}"))
    }

    fn fill(&self, environment: usize, index: usize, slot: usize, body: Body) -> Body {
        let (environment, body) =
            body.instruction("environment", format!("load i64, ptr %slot.{environment}"));
        let (value, body) = body.instruction("value", format!("load i64, ptr %slot.{slot}"));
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

    /// Code whose value the body goes on with, leaving its block open.
    fn value(&self, code: &Code, body: Body) -> Outcome<(String, Body)> {
        match code {
            Code::Local(slot) => {
                Ok(body.instruction("local", format!("load i64, ptr %slot.{slot}")))
            }
            Code::Captured(index) => Ok(body.instruction(
                "captured",
                format!("call i64 @ml_captured(i64 %self, i64 {index})"),
            )),
            Code::Member(function) => {
                let (environment, body) = body.instruction(
                    "environment",
                    "call i64 @ml_closure_environment(i64 %self)".to_owned(),
                );
                Ok(body.instruction(
                    "closure",
                    format!(
                        "call i64 @ml_closure(ptr @function.{function}, i64 {}, i64 {environment})",
                        self.arity(*function)
                    ),
                ))
            }
            Code::ModuleValue(index) => {
                Ok(body.instruction("module", format!("load i64, ptr @module.{index}.value")))
            }
            Code::Global(index) => {
                Ok(body.instruction("global", format!("load i64, ptr @global.{index}")))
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
            Code::Nullary(descriptor) => Ok((nullary(*descriptor).to_string(), body)),
            Code::Construct(descriptor, fields) => {
                let (fields, body) = self.values(fields, body)?;
                let (array, body) = body.array(&fields);
                Ok(body.instruction(
                    "constructed",
                    format!(
                        "call i64 @ml_construct(i64 {descriptor}, i64 {}, ptr {array})",
                        fields.len()
                    ),
                ))
            }
            Code::ConstructorValue(descriptor) => Ok(body.instruction(
                "constructor",
                format!(
                    "call i64 @ml_closure(ptr @constructor.{descriptor}, i64 {}, i64 0)",
                    self.program.constructors[*descriptor].arity
                ),
            )),
            Code::Primitive(primitive, arguments) => {
                let (arguments, body) = self.values(arguments, body)?;
                match runtime_function(*primitive) {
                    Some(name) => Ok(body.instruction(
                        "primitive",
                        format!("call i64 @{name}({})", typed(&arguments)),
                    )),
                    None => self.value(&Code::Unsupported(SYNTAX_AT_RUN_TIME.to_owned()), body),
                }
            }
            Code::Unsupported(message) => {
                let (message, body) = body.string(message);
                Ok(body.instruction(
                    "never",
                    format!("call i64 @ml_abort_literal(ptr {message})"),
                ))
            }
            Code::PrimitiveValue(primitive) => {
                let index = Primitive::ALL
                    .iter()
                    .position(|candidate| candidate == primitive)
                    .unwrap_or_default();
                Ok(body.instruction(
                    "primitive",
                    format!(
                        "call i64 @ml_closure(ptr @primitive.{index}, i64 {}, i64 0)",
                        primitive.arity()
                    ),
                ))
            }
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

    /// The clauses of a match, tried in order.  With a result slot, each clause stores its
    /// value there and the body goes on after the match; without one, each clause returns.
    fn matching(
        &self,
        scrutinees: &[Code],
        clauses: &[Clause],
        result: Option<&str>,
        body: Body,
    ) -> Outcome<Body> {
        let (subjects, body) = self.values(scrutinees, body)?;
        let (label, body) = body.fresh("match");
        let label = label.trim_start_matches('%').to_owned();
        let clause_label = |index: usize| {
            if index < clauses.len() {
                format!("%{label}.clause.{index}")
            } else {
                format!("%{label}.none")
            }
        };
        let body = body.line(format!("br label {}", clause_label(0)));
        let body = clauses
            .iter()
            .enumerate()
            .try_fold(body, |body, (index, clause)| {
                let next = clause_label(index + 1);
                let body = body.label(&clause_label(index));
                let body = clause
                    .patterns
                    .iter()
                    .zip(&subjects)
                    .try_fold(body, |body, (pattern, subject)| {
                        self.test(pattern, subject, &next, body)
                    })?;
                let body = match &clause.guard {
                    None => body,
                    Some((expression, pattern)) => {
                        let (value, body) = self.value(expression, body)?;
                        self.test(pattern, &value, &next, body)?
                    }
                };
                match result {
                    None => self.tail(&clause.body, body),
                    Some(result) => {
                        let (value, body) = self.value(&clause.body, body)?;
                        Ok::<_, Box<Diagnostic>>(
                            body.line(format!("store i64 {value}, ptr {result}"))
                                .line(format!("br label %{label}.done")),
                        )
                    }
                }
            })?;
        let (message, body) = body.string("no clause of this function matches its arguments");
        let body = body
            .label(&clause_label(clauses.len()))
            .line(format!("call i64 @ml_abort_literal(ptr {message})"))
            .line("unreachable".to_owned());
        Ok(match result {
            None => body,
            Some(_) => body.label(&format!("{label}.done")),
        })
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
                    "descriptor",
                    format!("call i64 @ml_descriptor(i64 {subject})"),
                );
                let (condition, body) =
                    body.instruction("same", format!("icmp eq i64 {found}, {descriptor}"));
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
        let (condition, body) = body.instruction("same", format!("icmp ne i64 {equal}, 0"));
        Ok(body.check(&condition, otherwise))
    }
}

/// The `alloca`s of a function's slots.
fn slots(count: usize) -> Vec<String> {
    (0..count)
        .map(|slot| format!("%slot.{slot} = alloca i64"))
        .collect()
}
