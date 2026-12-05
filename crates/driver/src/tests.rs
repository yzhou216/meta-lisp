// SPDX-FileCopyrightText: 2026 Yiyu Zhou <yiyu@yiyuzhou.io>
//
// SPDX-License-Identifier: GPL-3.0-or-later

//! Whole programs in memory, from source text to the value of `main`.

use std::{
    collections::HashMap,
    path::Path,
    sync::atomic::{AtomicUsize, Ordering},
};

use meta_lisp_printer::{Surface, convert};

use super::*;

mod cache;
mod certificates;
mod expansions;
mod intermediate;
mod properties;

/// Source files held in memory.
#[derive(Default)]
struct Memory(HashMap<PathBuf, String>);

impl Sources for Memory {
    fn read(&self, path: &Path) -> Option<String> {
        self.0.get(path).cloned()
    }
}

/// Source text read from the repository.
struct Repository;

impl Sources for Repository {
    fn read(&self, path: &Path) -> Option<String> {
        std::fs::read_to_string(path).ok()
    }
}

/// The directory `tests/` at the root of the repository, which holds the programs that the
/// milestones name.
fn corpus() -> PathBuf {
    normalized(&Path::new(env!("CARGO_MANIFEST_DIR")).join("../../tests"))
}

/// The project a program belongs to, as the command-line tool finds it: the directory of the
/// nearest manifest, or the program's own directory.
fn project_of(program: &Path) -> (PathBuf, Manifest) {
    let directory = program.parent().map(Path::to_path_buf).unwrap_or_default();
    directory
        .ancestors()
        .take_while(|ancestor| ancestor.starts_with(corpus()))
        .find(|ancestor| ancestor.join("mlisp.toml").is_file())
        .map(|root| {
            let text = std::fs::read_to_string(root.join("mlisp.toml")).unwrap_or_default();
            let manifest =
                Manifest::parse(&text).unwrap_or_else(|error| panic!("{}", error.render()));
            (root.to_path_buf(), manifest)
        })
        .unwrap_or((directory, Manifest::default()))
}

fn kernel_only() -> Manifest {
    Manifest {
        prelude: PreludeChoice::None,
        ..Manifest::default()
    }
}

/// The value of `main` in a kernel-only program, or the rendered error.
fn kernel_program(text: &str) -> Result<String, String> {
    let memory = Memory::default();
    let session = Session::new("/project", kernel_only(), &memory);
    session
        .compile_text("main.mlisp", text)
        .map(|compiled| main_value(&compiled.value).to_string())
        .map_err(|diagnostic| format!("{}: {}", diagnostic.code, diagnostic.render()))
}

fn value(text: &str) -> String {
    kernel_program(text).unwrap_or_else(|error| panic!("{error}"))
}

fn error_code(text: &str) -> String {
    match kernel_program(text) {
        Ok(value) => panic!("expected an error, got {value}"),
        Err(error) => error.split(':').next().unwrap_or_default().to_owned(),
    }
}

#[test]
fn the_kernel_example_computes_a_mean() {
    let program = r#"(%token comment ";")
; A semicolon starts a comment from this line on.

(%data Sequence (element) Done (More element (Sequence element)))

(%signature sum (%arrow (Sequence %integer) %integer))
(%define sum
  (%lambda
    (%clause (Done) 0)
    (%clause ((More head tail)) (%integer.add head (sum tail)))))

(%define count
  (%lambda
    (%clause (Done) 0)
    (%clause ((More _ tail)) (%integer.add 1 (count tail)))))

; The integers from low to high, inclusive.
(%define range
  (%lambda
    (%clause (low high) (%when (%compare low high) 1) Done)
    (%clause (low high) (More low (range (%integer.add low 1) high)))))

(%define statistics
  (%lambda
    (%clause (numbers)
      (%let ((%define total (sum numbers))
             (%define size (count numbers)))
        (%record (total total) (size size) (mean (%integer.divide total size)))))))

(%define main (%field (statistics (range 1 10)) mean))
"#;
    assert_eq!(value(program), "5");
}

#[test]
fn integers_have_arbitrary_precision() {
    let program = "(%define factorial (%lambda (%clause (0) 1) (%clause (n) (%integer.multiply n (factorial (%integer.subtract n 1))))))
(%define main (factorial 30))";
    assert_eq!(value(program), "265252859812191058636308480000000");
}

/// The value of `main` in a kernel-only program, and the most frames that the continuation of
/// any evaluation held at once while it compiled.
fn value_and_deepest_continuation(text: &str) -> (String, usize) {
    let memory = Memory::default();
    let session = Session::new("/project", kernel_only(), &memory);
    let deepest = Arc::new(AtomicUsize::new(0));
    lock(&session.runtime).deepest_continuation = Some(deepest.clone());
    let value = session
        .compile_text("main.mlisp", text)
        .map(|compiled| main_value(&compiled.value).to_string())
        .unwrap_or_else(|diagnostic| panic!("{}", diagnostic.render()));
    (value, deepest.load(Ordering::Relaxed))
}

/// `tests/kernel/even-odd.mlisp` makes a chain of ten million mutually recursive tail calls, as
/// milestone M0 asks, and its continuation never holds more frames than it does for a chain of
/// ten.  A debug build, which runs the interpreter several times slower, makes a chain of a
/// hundred thousand instead.
#[test]
fn even_odd_makes_ten_million_tail_calls_in_a_constant_continuation() {
    let path = corpus().join("kernel").join("even-odd.mlisp");
    let program = std::fs::read_to_string(&path)
        .unwrap_or_else(|error| panic!("{} cannot be read: {error}", path.display()));
    let length = "10000000";
    assert_eq!(
        program.matches(length).count(),
        1,
        "even-odd.mlisp makes one chain of {length} calls"
    );
    let chain = |calls: &str| value_and_deepest_continuation(&program.replace(length, calls));
    let (value, deep) = chain(if cfg!(debug_assertions) {
        "100000"
    } else {
        length
    });
    let (_, shallow) = chain("10");
    assert_eq!(value, "[True, True, False]");
    assert_eq!(
        deep, shallow,
        "the continuation grew with the length of the chain"
    );
}

/// A call that is not in tail position keeps a frame until it returns, so the continuation of
/// a recursion that is not a tail call grows with its depth.
#[test]
fn a_recursion_that_is_not_a_tail_call_grows_the_continuation() {
    let deepest = |depth: usize| {
        value_and_deepest_continuation(&format!(
            "(%define count (%lambda (%clause (0) 0) (%clause (n) (%integer.add 1 (count (%integer.subtract n 1))))))
(%define main (count {depth}))"
        ))
    };
    let (value, deep) = deepest(1000);
    let (_, shallow) = deepest(10);
    assert_eq!(value, "1000");
    assert!(
        deep >= shallow + 990,
        "{deep} frames for 1000 calls, {shallow} for 10"
    );
}

#[test]
fn deep_recursion_and_long_lists_do_not_overflow() {
    let program = "(%define build (%lambda (%clause (0 list) list) (%clause (n list) (build (%integer.subtract n 1) (%cons n list)))))
(%define length (%lambda (%clause (%nil) 0) (%clause ((%cons _ rest)) (%integer.add 1 (length rest)))))
(%define main (length (build 200000 %nil)))";
    assert_eq!(value(program), "200000");
}

#[test]
fn a_clause_of_one_pattern_form_keeps_it_whole() {
    let program = "(%data Option (a) None (Some a))
(%define depth (%lambda (%clause ((%or None (Some None))) 0) (%clause ((%as whole (Some _))) 1)))
(%define first (%lambda (%clause ((%list x _)) x) (%clause (_) 0)))
(%define main (%list (depth None) (depth (Some None)) (depth (Some (Some 2))) (first (%list 7 8))))";
    assert_eq!(value(program), "[0, 0, 1, 7]");
}

#[test]
fn division_by_zero_aborts() {
    assert_eq!(error_code("(%define main (%integer.divide 1 0))"), "abort");
}

#[test]
fn comment_markers_can_change_in_the_middle_of_a_file() {
    let program = "(%token comment \"#\")
# A comment (with an unbalanced parenthesis
(%define first 1)
(%hide (%token comment \"#\"))
(%token comment \";\")
; Another comment ) here
(%define main (%integer.add first 1))";
    assert_eq!(value(program), "2");
}

#[test]
fn records_project_and_update() {
    let program = "(%define person (%record (name \"Ada\") (age 36)))
(%define older (%update person (age 37)))
(%define main (%record (name (%field older name)) (age (%field older age)) (was (%field person age))))";
    assert_eq!(value(program), "{ age = 37, name = \"Ada\", was = 36 }");
}

#[test]
fn lists_and_shown_values() {
    let program = "(%data Option (a) None (Some a))
(%define main (%list (Some (Some 1)) None (Some None)))";
    assert_eq!(value(program), "[Some (Some 1), None, Some None]");
    assert_eq!(value("(%define main (%show (%list 1 2)))"), "\"[1, 2]\"");
}

#[test]
fn a_block_line_without_parentheses_is_a_group() {
    let program = "%define double (%lambda (%clause (x) (%integer.add x x)))
%define main (double 21)";
    assert_eq!(value(program), "42");
}

#[test]
fn errors_name_the_problem() {
    assert_eq!(error_code("(%define main undefinedName)"), "unbound-name");
    assert_eq!(
        error_code("(%define main 1)\n(%integer.add 1 2)\n(%define other 2)"),
        "expression-before-end"
    );
    assert_eq!(
        error_code("(%define ones (%cons 1 ones))\n(%define main ones)"),
        "recursive-value"
    );
    assert_eq!(
        error_code(
            "(%define size (%lambda (%clause (x) x)))\n(%define other 1)\n(%define size (%lambda (%clause (y) y)))"
        ),
        "duplicate-definition"
    );
}

#[test]
fn imports_between_files() {
    let memory = Memory(HashMap::from([
        (
            PathBuf::from("/project/main.mlisp"),
            "(%define Helper (%import \"./helper\"))\n(%open Helper)\n(%define main (double (%field Helper base)))".to_owned(),
        ),
        (
            PathBuf::from("/project/helper.mlisp"),
            "(%define base 21)\n(%define double (%lambda (%clause (x) (%integer.add x x))))".to_owned(),
        ),
    ]));
    let session = Session::new("/project", kernel_only(), &memory);
    let compiled = session
        .compile_file(Path::new("main.mlisp"))
        .unwrap_or_else(|error| panic!("{}", error.render()));
    assert_eq!(main_value(&compiled.value).to_string(), "42");
}

#[test]
fn a_module_reached_through_a_field_opens() {
    let memory = Memory(HashMap::from([
        (
            PathBuf::from("/project/main.mlisp"),
            "Outer = import \"./outer\"\nopen Outer.Inner\nmain = (1 plus 2 plus 3, Outer.Inner.(triple 3))"
                .to_owned(),
        ),
        (
            PathBuf::from("/project/outer.mlisp"),
            "Inner = import \"./inner\"\nvalue = 1".to_owned(),
        ),
        (
            PathBuf::from("/project/inner.mlisp"),
            "infix left 6 _plus_\nx plus y = x + y\ntriple x = 3 * x".to_owned(),
        ),
    ]));
    let session = Session::new("/project", Manifest::default(), &memory);
    let compiled = session
        .compile_file(Path::new("main.mlisp"))
        .unwrap_or_else(|error| panic!("{}", error.render()));
    assert_eq!(main_value(&compiled.value).to_string(), "(6, 9)");
    let not_module = Memory(HashMap::from([
        (
            PathBuf::from("/project/main.mlisp"),
            "Outer = import \"./outer\"\nopen Outer.value\nmain = 1".to_owned(),
        ),
        (
            PathBuf::from("/project/outer.mlisp"),
            "value = 1".to_owned(),
        ),
    ]));
    let session = Session::new("/project", Manifest::default(), &not_module);
    let error = session
        .compile_file(Path::new("main.mlisp"))
        .expect_err("a value is not a module");
    assert_eq!(error.code, "not-a-module");
}

#[test]
fn import_cycles_are_errors() {
    let memory = Memory(HashMap::from([
        (
            PathBuf::from("/project/a.mlisp"),
            "(%define B (%import \"./b\"))\n(%define main 1)".to_owned(),
        ),
        (
            PathBuf::from("/project/b.mlisp"),
            "(%define A (%import \"./a\"))\n(%define other 1)".to_owned(),
        ),
    ]));
    let session = Session::new("/project", kernel_only(), &memory);
    let error = session
        .compile_file(Path::new("a.mlisp"))
        .expect_err("a cycle fails");
    assert_eq!(error.code, "import-cycle");
}

/// The value of `main` in a program written with the standard prelude, or the rendered error.
fn standard_program(text: &str) -> Result<String, String> {
    let memory = Memory::default();
    let session = Session::new("/project", Manifest::default(), &memory);
    session
        .compile_text("main.mlisp", text)
        .map(|compiled| main_value(&compiled.value).to_string())
        .map_err(|diagnostic| format!("{}: {}", diagnostic.code, diagnostic.render()))
}

fn standard(text: &str) -> String {
    standard_program(text).unwrap_or_else(|error| panic!("{error}"))
}

fn standard_error(text: &str) -> String {
    match standard_program(text) {
        Ok(value) => panic!("expected an error, got {value}"),
        Err(error) => error.split(':').next().unwrap_or_default().to_owned(),
    }
}

#[test]
fn operators_follow_the_prelude_table() {
    assert_eq!(standard("main = 1 + 2 * 3"), "7");
    assert_eq!(standard("main = 1 + 2 * 3 == 7"), "True");
    assert_eq!(standard("main = - 1 + 2"), "1");
    assert_eq!(standard("main = 10 - 3 - 2"), "5");
    assert_eq!(standard("main = 1 :: 2 :: Nil"), "[1, 2]");
    assert_eq!(standard("main = (1, \"one\")"), "(1, \"one\")");
    assert_eq!(
        standard("main = [1, 2, 3] |> map (x => x * 10)"),
        "[10, 20, 30]"
    );
    assert_eq!(standard_error("main = 1 == 2 == 3"), "parse");
}

#[test]
fn if_is_a_function_with_lazy_branches() {
    let program = "factorial n = if n == 0 then 1 else n * factorial (n - 1)
main = factorial 20";
    assert_eq!(standard(program), "2432902008176640000");
    assert_eq!(
        standard("main = if 1 < 2 then \"yes\" else abort \"never\""),
        "\"yes\""
    );
    assert_eq!(standard("main = False && abort \"never\""), "False");
    assert_eq!(
        standard("main = if 2 < 1 then 1 else if 3 < 2 then 2 else 3"),
        "3"
    );
}

#[test]
fn data_types_and_clauses() {
    let program = "type Tree a =
  | Leaf
  | Node (Tree a) a (Tree a)

insert x Leaf = Node Leaf x Leaf
insert x (Node left value right) =
  if x < value then Node (insert x left) value right
  else if x > value then Node left value (insert x right)
  else Node left value right

toList Leaf = Nil
toList (Node left value right) = append (toList left) (value :: toList right)

main = [5, 2, 8, 1, 5] |> foldLeft (tree x => insert x tree) Leaf |> toList";
    assert_eq!(standard(program), "[1, 2, 5, 8]");
}

#[test]
fn match_and_multi_clause_lambdas() {
    let program = "type Shape =
  | Circle Integer
  | Rectangle Integer Integer

area shape = match shape
  | Circle radius => 3 * radius * radius
  | Rectangle width height => width * height

describe =
  | 0 => \"none\"
  | 1 => \"one\"
  | n when n < 0 => \"negative\"
  | _ => \"many\"

main = (map area [Circle 1, Rectangle 2 3], map describe [0, 1, - 5, 7])";
    assert_eq!(
        standard(program),
        "([3, 6], [\"none\", \"one\", \"negative\", \"many\"])"
    );
}

#[test]
fn records_with_punning_updates_and_projection() {
    let program = "ada = { name = \"Ada\", age = 36 }
older = { ada with age = 37 }
summary person =
  name = person.name
  age = person.age
  { name, age }
main = (summary older, ada.age)";
    assert_eq!(standard(program), "({ age = 37, name = \"Ada\" }, 36)");
    assert_eq!(standard("main = {}"), "{}");
}

#[test]
fn where_binds_after_the_body() {
    let program = "sumOfSquares a b = square a + square b
  where square x = x * x

average numbers = total / size
  where
    total = sum numbers
    size = length numbers

main = (sumOfSquares 3 4, average [2, 4, 9])";
    assert_eq!(standard(program), "(25, 5)");
}

#[test]
fn a_block_that_ends_in_a_binding_is_a_nested_module() {
    let program = "Counting =
  type Count = | Zero | Next Count
  size Zero = 0
  size (Next count) = 1 + size count
  twice count = Next (Next count)
  helper = 7
  hide helper

main = (Counting.size (Counting.twice (Counting.Next Counting.Zero)), Counting.helper)";
    // A hidden name is not a field
    assert_eq!(standard_error(program), "record-fields");
    let program = "Counting =
  type Count = | Zero | Next Count
  size Zero = 0
  size (Next count) = 1 + size count
  twice count = Next (Next count)

main = Counting.size (Counting.twice (Counting.Next Counting.Zero))";
    assert_eq!(standard(program), "3");
}

#[test]
fn the_kernel_module_is_a_record() {
    let program = "Kernel = import \"kernel\"
three = Kernel.%integer.add 1 2
shown = (Kernel.%show (Kernel.%cons 1 Kernel.%nil) : String)

main = (three, shown, (import \"kernel\").%integer.multiply 2 3)";
    assert_eq!(standard(program), "(3, (\"[1]\", 6))");
    // The module as a value, as a block that opens it would pass it on
    let program = "Kernel = import \"kernel\"
add = Kernel.%integer.add
kernel = Kernel

main = (add 1 2, kernel.%string.length \"four\")";
    assert_eq!(standard(program), "(3, 4)");
}

#[test]
fn where_takes_no_notation_or_other_steps() {
    // Notation applies to the text after it, and the body of `where` comes before it
    let fixity = "weighted a b c = a + b * c
  where infix left 7 _+_

main = weighted 1 2 3";
    assert_eq!(standard_error(fixity), "misplaced-form");
    let open = "area r = pi * r * r
  where
    pi = 3.0
    open Float

main = area 2.0";
    assert_eq!(standard_error(open), "misplaced-form");
    // A local open in a `where` binding is a `%let` of its own, whose open comes first
    let local = "area r = Float.(pi * square)
  where square = Float.(r * r)

main = area 2.0";
    assert_eq!(standard(local), "12.566370614359172");
}

#[test]
fn blocks_are_nested_lets() {
    let program = "greet person =
  title = if person.formal then \"Dr. \" else \"\"
  name = title ++ person.name
  \"Hello, \" ++ name ++ \"!\"
main = greet { formal = True, name = \"Hopper\" }";
    assert_eq!(standard(program), "\"Hello, Dr. Hopper!\"");
}

#[test]
fn literal_tokens_are_contextual() {
    let program = "then = 3
ready = True
main = if ready then (then) else 0";
    assert_eq!(standard(program), "3");
}

#[test]
fn fixity_is_scoped_and_belongs_to_the_spelling() {
    let program = "leftToRight a b c =
  infix left 7 _+_
  a + b * c
main = (leftToRight 1 2 3, 1 + 2 * 3)";
    assert_eq!(standard(program), "(9, 7)");
    let shadowed = "joined a b =
  x + y = x ++ y
  a + b
main = joined \"con\" \"cat\"";
    assert_eq!(standard(shadowed), "\"concat\"");
}

#[test]
fn templates_keep_their_meaning_where_names_are_shadowed() {
    let program = "syntax expression \"unless\" condition:expression \"then\" body:expression \"else\" other:expression =
  if condition then other else body

check ready =
  if_then_else_ = 0
  unless ready then 1 else 2

main = (check True, check False)";
    assert_eq!(standard(program), "(2, 1)");
}

#[test]
fn template_binders_do_not_capture_use_site_names() {
    let program = "syntax expression \"withDefault\" option:expression \"or\" fallback:expression =
  match option
    | Some value => value
    | None => fallback

lookup value = withDefault None or value
main = lookup 42";
    assert_eq!(standard(program), "42");
}

#[test]
fn new_operators_with_lazy_signatures() {
    let program = "infix right 1 _?_:_
_?_:_ : Boolean -> Lazy a -> Lazy a -> a
True ? whenTrue : _ = whenTrue
False ? _ : whenFalse = whenFalse

safeDivide x y = y == 0 ? 0 : x / y
main = (safeDivide 10 2, safeDivide 1 0)";
    assert_eq!(standard(program), "(5, 0)");
}

#[test]
fn a_lazy_field_delays_its_argument_even_through_a_partial_application() {
    let program = "type Halves a = | Halves a (Lazy a)
firstHalf = Halves 1
main = match (firstHalf (abort \"never\")) | Halves first _ => first";
    assert_eq!(standard(program), "1");
    let forced = "type Later a = | Later (Lazy a)
main = match (Later (abort \"forced\")) | Later value => value";
    assert_eq!(standard_error(forced), "abort");
    let matched = "type Later a = | Later (Lazy a)
inner (Later (Some value)) = value
main = 1";
    assert_eq!(standard_error(matched), "lazy-pattern");
    let cyclic = "type Stream a = | End | More a (Lazy (Stream a))
ones = More 1 ones
main = 1";
    assert_eq!(standard_error(cyclic), "recursive-value");
}

#[test]
fn a_starting_scope_made_of_several_modules_is_made_once() {
    let memory = Memory::default();
    let session = Session::new("/project", Manifest::default(), &memory);
    let made = |id| {
        session
            .combined_starting(id)
            .unwrap_or_else(|error| panic!("{}", error.render()))
    };
    [
        STANDARD_STARTING,
        LISP_PRELUDE,
        LISP_STARTING,
        LIBRARY_STARTING,
    ]
    .into_iter()
    .for_each(|id| assert!(Arc::ptr_eq(&made(id), &made(id)), "{id} is made again"));
}

#[test]
fn a_value_is_computed_after_the_values_that_its_functions_read() {
    let early = "after x = (| _ => later)\nearly = after 0\nlater = 5\nmain = early {}";
    assert_eq!(standard(early), "5");
    let late = "after x = (| _ => later)\nlater = 5\nlate = after 0\nmain = late {}";
    assert_eq!(standard(late), "5");
    let cyclic = "after x = (| _ => early)\nearly = after 0\nmain = 1";
    assert_eq!(standard_error(cyclic), "recursive-value");
}

#[test]
fn a_lambda_takes_the_lazy_parameters_that_its_expected_type_gives() {
    let nested = "choose : Boolean -> Lazy String -> Lazy String -> String
choose = condition => whenTrue => whenFalse => if condition then whenTrue else whenFalse
main = choose False (abort \"never\") \"no\"";
    assert_eq!(standard(nested), "\"no\"");
    let argument = "firstOf : (Lazy String -> Lazy String -> String) -> String
firstOf choice = choice \"first\" (abort \"never\")
main = firstOf (whenTrue _ => whenTrue)";
    assert_eq!(standard(argument), "\"first\"");
    let annotated = "main = (whenTrue _ => whenTrue : Lazy String -> Lazy String -> String) \"first\" (abort \"never\")";
    assert_eq!(standard(annotated), "\"first\"");
}

#[test]
fn a_partial_application_keeps_its_lazy_parameters() {
    let program = "pick : Boolean -> Lazy String -> Lazy String -> String
pick condition whenTrue whenFalse = if condition then whenTrue else whenFalse
alsoPick = pick
pickFirst = alsoPick True
choices = { first = pickFirst }
main = (pickFirst \"one\" (abort \"never\"), choices.first \"two\" (abort \"never\"))";
    assert_eq!(standard(program), "(\"one\", \"two\")");
}

#[test]
fn laziness_that_the_types_do_not_carry_is_rejected() {
    // Function with lazy parameters where one that takes its arguments evaluated is expected,
    // and the other way around
    assert_eq!(
        standard_error("all list = foldLeft _&&_ True list\nmain = all [True]"),
        "lazy-type-variable"
    );
    assert_eq!(
        standard_error("type Later a = | Later (Lazy a)\nmain = map Later [1, 2]"),
        "lazy-type-variable"
    );
    assert_eq!(
        standard_error(
            "firstOf : (Lazy String -> String) -> String
firstOf choice = choice \"first\"
same x = x
main = firstOf same"
        ),
        "lazy-type-variable"
    );
    // Call of a function that its recursive group defines later, without a signature
    assert_eq!(
        error_code(
            "(%signature pick (%arrow %integer (%arrow (%lazy %string) %string)))
(%define pick (%lambda (%clause (_ text) text)))
(%define caller (%lambda (%clause (n) (later n (%abort \"never\")))))
(%define later (%lambda (%clause (n) (%let ((%define again caller)) (pick n)))))
(%define main (caller 1))"
        ),
        "lazy-type-variable"
    );
    // `Lazy` written where no value can be lazy
    assert_eq!(
        standard_error("result : Integer -> Lazy Integer\nresult x = x\nmain = 1"),
        "lazy-position"
    );
    assert_eq!(
        standard_error("type Box = | Box (List (Lazy Integer))\nmain = 1"),
        "lazy-position"
    );
    assert_eq!(standard_error("main = (1 : Lazy Integer)"), "lazy-position");
}

#[test]
fn opening_float_shadows_the_operators() {
    let program = "circleArea radius =
  open Float
  pi * radius * radius
main = circleArea 2.0";
    assert_eq!(standard(program), "12.566370614359172");
}

#[test]
fn lambdas_and_folds() {
    assert_eq!(
        standard(
            "main = foldLeft (total item => total + item.price) 0 [{ price = 3 }, { price = 4 }]"
        ),
        "7"
    );
    assert_eq!(
        standard("main = map (| Some x => x | None => 0) [Some 1, None]"),
        "[1, 0]"
    );
    assert_eq!(
        standard("main = range 1 5 |> filter (x => remainder x 2 == 1) |> reverse"),
        "[5, 3, 1]"
    );
    assert_eq!(standard("main = show [Some 1, None]"), "\"[Some 1, None]\"");
}

#[test]
fn missing_cases_and_unreachable_clauses_are_errors() {
    assert_eq!(
        standard_error(
            "type Color = | Red | Green | Blue\nname = | Red => \"red\" | Green => \"green\"\nmain = name Red"
        ),
        "non-exhaustive-match"
    );
    assert_eq!(
        standard_error(
            "value option = match option\n  | Nnoe => 0\n  | Some x => x\nmain = value None"
        ),
        "unreachable-clause"
    );
    assert_eq!(
        standard_error("first (x :: _) = x\nmain = first [1]"),
        "non-exhaustive-match"
    );
    assert_eq!(
        standard(
            "describe = | 0 => \"zero\" | n when n > 0 => \"positive\" | _ => \"negative\"\nmain = describe 5"
        ),
        "\"positive\""
    );
}

#[test]
fn the_missing_case_and_the_misspelling_are_named() {
    let error = standard_program(
        "type Color = | Red | Green | Blue\nname = | Red => 1 | Green => 2\nmain = name Red",
    )
    .expect_err("a case is missing");
    assert!(error.contains("no clause matches `Blue`"), "{error}");
    let error = standard_program(
        "value option = match option\n  | Nnoe => 0\n  | Some x => x\nmain = value None",
    )
    .expect_err("a clause is unreachable");
    assert!(error.contains("did you mean `None`?"), "{error}");
}

#[test]
fn type_errors_are_reported() {
    assert_eq!(standard_error("main = 1 + \"two\""), "type-mismatch");
    assert_eq!(
        standard_error("main = (x => x) == (y => y)"),
        "compare-functions"
    );
    assert_eq!(
        standard_error(
            "type Box = | Box (Integer -> Integer)\nmain = Box (x => x) == Box (x => x)"
        ),
        "compare-functions"
    );
    assert_eq!(
        standard_error("selfApply x = x x\nmain = 1"),
        "infinite-type"
    );
    assert_eq!(standard_error("main = { a = 1 }.b"), "record-fields");
    assert_eq!(
        standard_error("broken : a -> a\nbroken x = x + 1\nmain = broken 1"),
        "type-mismatch"
    );
    assert_eq!(standard_error("main = if 1 then 2 else 3"), "type-mismatch");
}

#[test]
fn polymorphism_rows_and_signatures() {
    let program = "getName person = person.name
pair = (getName { name = \"Ada\", age = 36 }, getName { name = \"Grace\" })
identity2 : a -> a
identity2 x = x
main = (pair, identity2 1, identity2 \"one\", map identity2 [True])";
    assert_eq!(
        standard(program),
        "((\"Ada\", \"Grace\"), (1, (\"one\", [True])))"
    );
    let polymorphic_recursion = "type Nested a = | Flat a | Deeper (Nested (List a))
depth : Nested a -> Integer
depth (Flat _) = 0
depth (Deeper inner) = 1 + depth inner
main = depth (Deeper (Deeper (Flat [[1]])))";
    assert_eq!(standard(polymorphic_recursion), "2");
}

fn lisp_program(text: &str) -> Result<String, String> {
    let memory = Memory::default();
    let manifest = Manifest {
        prelude: PreludeChoice::Lisp,
        ..Manifest::default()
    };
    let session = Session::new("/project", manifest, &memory);
    session
        .compile_text("main.mlisp", text)
        .map(|compiled| main_value(&compiled.value).to_string())
        .map_err(|diagnostic| format!("{}: {}", diagnostic.code, diagnostic.render()))
}

fn lisp(text: &str) -> String {
    lisp_program(text).unwrap_or_else(|error| panic!("{error}"))
}

#[test]
fn the_lisp_surface_reads_the_same_language() {
    let program = "; A tree in the Lisp surface
(type (Tree a) Leaf (Node (Tree a) a (Tree a)))

(signature insert (-> a (-> (Tree a) (Tree a))))
(define insert
  ([item Leaf] (Node Leaf item Leaf))
  ([item (Node left value right)]
     (cond
       ((< item value) (Node (insert item left) value right))
       ((> item value) (Node left value (insert item right)))
       (otherwise (Node left value right)))))

(define (toList tree)
  (match tree
    (Leaf Nil)
    ((Node left value right) (append (toList left) (:: value (toList right))))))

(define main (toList (foldLeft (lambda (tree x) (insert x tree)) Leaf (list 5 2 8 1 5))))";
    assert_eq!(lisp(program), "[1, 2, 5, 8]");
}

#[test]
fn lisp_conditions_bindings_and_records() {
    assert_eq!(
        lisp(
            "(define (factorial n) (if (== n 0) 1 (* n (factorial (- n 1)))))\n(define main (factorial 10))"
        ),
        "3628800"
    );
    assert_eq!(
        lisp("(define main (if (< 1 2) \"yes\" (abort \"never\")))"),
        "\"yes\""
    );
    assert_eq!(lisp("(define main (let ((x 1) (y 2)) (+ x y)))"), "3");
    assert_eq!(
        lisp(
            "(define ada (record (name \"Ada\") (age 36)))\n(define main (update ada (age (+ ada.age 1))))"
        ),
        "{ age = 37, name = \"Ada\" }"
    );
    assert_eq!(
        lisp(
            "(define describe (match-lambda (0 \"none\") (n (when (< n 0)) \"negative\") (_ \"many\")))\n(define main (map describe (list 0 (negate 3) 7)))"
        ),
        "[\"none\", \"negative\", \"many\"]"
    );
    assert_eq!(
        lisp(
            "(define (first list) (match list ((:: x _) x) (Nil 0)))\n(define main (first (list 4 5)))"
        ),
        "4"
    );
}

#[test]
fn surfaces_share_values_across_modules() {
    let memory = Memory(HashMap::from([
        (
            PathBuf::from("/project/geometry.mlisp"),
            "type Shape =\n  | Circle Integer\n  | Square Integer\n\narea = | Circle r => 3 * r * r | Square s => s * s\n".to_owned(),
        ),
        (
            PathBuf::from("/project/main.mlisp"),
            "open (import \"lisp/notation\")\n; From here on this file is read as Lisp\n(define Geometry (import \"./geometry\"))\n(define main (map Geometry.area (list (Geometry.Circle 1) (Geometry.Square 2))))\n".to_owned(),
        ),
    ]));
    let session = Session::new("/project", Manifest::default(), &memory);
    let error = session
        .compile_file(Path::new("main.mlisp"))
        .map(|compiled| main_value(&compiled.value).to_string());
    assert_eq!(
        error.unwrap_or_else(|error| panic!("{}", error.render())),
        "[3, 4]"
    );
}

fn with_macros(main: &str) -> Result<String, String> {
    let macros = "macro twice (expression : Syntax) : Syntax = quote (unquote expression + unquote expression)

macro withOne (body : Syntax) : Syntax = quote ((temporary => unquote body) 1)

macro bindTemporary (body : Syntax) : Syntax = quote ((temporary => unquote body) 100)

macro width (tree : Syntax) : Syntax = match tree
  | Group items => IntegerLiteral (length items)
  | _ => IntegerLiteral 1

macro count (items : List Syntax) : Syntax = IntegerLiteral (length items)

macro plusIt (context : Context) (value : Syntax) : Syntax =
  Group [Name \"_+_\", value, Syntax.introduceAtUseSite context (Name \"it\")]
";
    let memory = Memory(HashMap::from([
        (PathBuf::from("/project/macros.mlisp"), macros.to_owned()),
        (PathBuf::from("/project/main.mlisp"), main.to_owned()),
    ]));
    let session = Session::new("/project", Manifest::default(), &memory);
    session
        .compile_file(Path::new("main.mlisp"))
        .map(|compiled| main_value(&compiled.value).to_string())
        .map_err(|diagnostic| format!("{}: {}", diagnostic.code, diagnostic.render()))
}

#[test]
fn macros_run_at_compile_time() {
    assert_eq!(
        with_macros("open (import \"./macros\")\nmain = twice 21").unwrap(),
        "42"
    );
    assert_eq!(
        with_macros("open (import \"./macros\")\nmain = width (f x y)").unwrap(),
        "3"
    );
}

#[test]
fn macros_are_hygienic() {
    // The macro's own binder does not capture the caller's variable
    assert_eq!(
        with_macros("open (import \"./macros\")\ntemporary = 5\nmain = withOne temporary").unwrap(),
        "5"
    );
    // And the caller's binder does not capture the macro's use of the parameter it binds
    assert_eq!(
        with_macros("open (import \"./macros\")\nmain = (temporary => bindTemporary temporary) 7")
            .unwrap(),
        "7"
    );
}

#[test]
fn a_macro_cannot_be_used_where_it_is_defined() {
    let program = "macro identityMacro (tree : Syntax) : Syntax = tree\nmain = identityMacro 1";
    assert_eq!(standard_error(program), "macro-phase");
}

#[test]
fn quotes_are_values() {
    assert_eq!(standard("main = show (quote (x + 1))"), "\"(_+_ x 1)\"");
    assert_eq!(
        standard("main = match (quote (f a b)) | Group items => length items | _ => 0"),
        "3"
    );
}

/// A program in one surface, compiled with the prelude that reads that surface.
fn compiled_in(surface: Surface, text: &str) -> Arc<CompiledModule> {
    let memory = Memory::default();
    let prelude = match surface {
        Surface::Standard => PreludeChoice::Standard,
        Surface::Lisp => PreludeChoice::Lisp,
    };
    let manifest = Manifest {
        prelude,
        ..Manifest::default()
    };
    let session = Session::new("/project", manifest, &memory);
    session
        .compile_text("main.mlisp", text)
        .unwrap_or_else(|diagnostic| panic!("{}\n{text}", diagnostic.render()))
}

fn converted(module: &CompiledModule, surface: Surface) -> String {
    convert(&module.expanded, surface)
        .unwrap_or_else(|diagnostic| panic!("{}", diagnostic.render()))
}

/// Converts a program to the other surface and back.  Every version computes the same `main`,
/// and converting the converted program again gives the same text, so the printers reach a
/// fixed point after one conversion.
fn assert_round_trip(surface: Surface, text: &str) {
    let other = match surface {
        Surface::Standard => Surface::Lisp,
        Surface::Lisp => Surface::Standard,
    };
    let original = compiled_in(surface, text);
    let expected = main_value(&original.value).to_string();
    let there = converted(&original, other);
    let there_module = compiled_in(other, &there);
    assert_eq!(
        main_value(&there_module.value).to_string(),
        expected,
        "{there}"
    );
    let back = converted(&there_module, surface);
    let back_module = compiled_in(surface, &back);
    assert_eq!(
        main_value(&back_module.value).to_string(),
        expected,
        "{back}"
    );
    assert_eq!(converted(&back_module, other), there, "{back}");
}

#[test]
fn standard_programs_convert_to_lisp_and_back() {
    [
        "main = 1 + 2 * 3 == 7",
        "main = - 1 + 2",
        "main = 10 - 3 - 2",
        "main = 1 :: 2 :: Nil",
        "main = [1, 2, 3] |> map (x => x * 10)",
        "factorial n = if n == 0 then 1 else n * factorial (n - 1)\nmain = factorial 20",
        "main = if 2 < 1 then 1 else if 3 < 2 then 2 else 3",
        "main = False && abort \"never\"",
        "main = map (| Some x => x | None => 0) [Some 1, None]",
        "main = range 1 5 |> filter (x => remainder x 2 == 1) |> reverse",
        "main = foldLeft (total item => total + item.price) 0 [{ price = 3 }, { price = 4 }]",
        "main = foldLeft _+_ 0 [1, 2, 3]",
        "then = 3\nready = True\nmain = if ready then (then) else 0",
        "swap : (a, b) → (b, a)\nswap (x, y) = (y, x)\nmain = swap (1, True)",
        "size = | [] ⇒ 0 | [_] ⇒ 1 | [x, 0] ⇒ x | _ ⇒ 9\nmain = size [4, 0]",
    ]
    .iter()
    .for_each(|program| assert_round_trip(Surface::Standard, program));
}

#[test]
fn definitions_data_and_blocks_convert() {
    let tree = "type Tree a =
  | Leaf
  | Node (Tree a) a (Tree a)

insert : a -> Tree a -> Tree a
insert x Leaf = Node Leaf x Leaf
insert x (Node left value right) =
  if x < value then Node (insert x left) value right
  else if x > value then Node left value (insert x right)
  else Node left value right

toList Leaf = Nil
toList (Node left value right) = append (toList left) (value :: toList right)

main = [5, 2, 8, 1, 5] |> foldLeft (tree x => insert x tree) Leaf |> toList";
    let shapes = "type Shape =
  | Circle Integer
  | Rectangle Integer Integer

area shape = match shape
  | Circle radius => 3 * radius * radius
  | Rectangle width height => width * height

describe =
  | 0 => \"none\"
  | 1 => \"one\"
  | n when n < 0 => \"negative\"
  | _ => \"many\"

main = (map area [Circle 1, Rectangle 2 3], map describe [0, 1, - 5, 7])";
    let records = "ada = { name = \"Ada\", age = 36 }
older = { ada with age = 37 }
summary person =
  name = person.name
  age = person.age
  { name, age }
main = (summary older, ada.age, {})";
    let wheres = "sumOfSquares a b = square a + square b
  where square x = x * x

average numbers = total / size
  where
    total = sum numbers
    size = length numbers

main = (sumOfSquares 3 4, average [2, 4, 9], 10 * (x + y where x = 1) where y = 2)";
    let operators = "infix right 1 _?_:_
_?_:_ : Boolean -> Lazy a -> Lazy a -> a
True ? whenTrue : _ = whenTrue
False ? _ : whenFalse = whenFalse

safeDivide x y = y == 0 ? 0 : x / y
main = (safeDivide 10 2, safeDivide 1 0)";
    [tree, shapes, records, wheres, operators]
        .iter()
        .for_each(|program| assert_round_trip(Surface::Standard, program));
}

#[test]
fn a_program_that_defines_pair_keeps_the_pair_operator() {
    let program = "getName person = person.name
pair = (getName { name = \"Ada\", age = 36 }, getName { name = \"Grace\" })
main = (pair, map identity [True])";
    let lisp = converted(&compiled_in(Surface::Standard, program), Surface::Lisp);
    assert!(lisp.contains("(define pair (_,_ "), "{lisp}");
    assert_round_trip(Surface::Standard, program);
}

#[test]
fn lisp_programs_convert_to_standard_and_back() {
    let tree = "; A tree in the Lisp surface
(type (Tree a) Leaf (Node (Tree a) a (Tree a)))

(signature insert (-> a (-> (Tree a) (Tree a))))
(define insert
  ([item Leaf] (Node Leaf item Leaf))
  ([item (Node left value right)]
     (cond
       ((< item value) (Node (insert item left) value right))
       ((> item value) (Node left value (insert item right)))
       (otherwise (Node left value right)))))

(define (toList tree)
  (match tree
    (Leaf Nil)
    ((Node left value right) (append (toList left) (:: value (toList right))))))

(define main (toList (foldLeft (lambda (tree x) (insert x tree)) Leaf (list 5 2 8 1 5))))";
    [
        tree,
        "(define (factorial n) (if (== n 0) 1 (* n (factorial (- n 1)))))\n(define main (factorial 10))",
        "(define main (if (< 1 2) \"yes\" (abort \"never\")))",
        "(define main (let ((x 1) (y (+ x 1))) (+ x y)))",
        "(define ada (record (name \"Ada\") (age 36)))\n(define main (update ada (age (+ ada.age 1))))",
        "(define describe (match-lambda (0 \"none\") (n (when (< n 0)) \"negative\") (_ \"many\")))\n(define main (map describe (list 0 (negate 3) 7)))",
        "(define (first list) (match list ((:: x _) x) (Nil 0)))\n(define main (first (list 4 5)))",
        "(define (swap (pair x y)) (pair y x))\n(define main (swap (pair 1 (foldLeft _+_ 0 (list 1 2)))))",
        "(signature swap (→ (pair a b) (pair b a)))\n(define (swap (pair x y)) (pair y x))\n(define main (swap (pair 1 True)))",
        "(define (size l) (match l ((list) 0) ((list _) 1) ((list x 0) x) (_ 9)))\n(define main (size (list 4 0)))",
    ]
    .iter()
    .for_each(|program| assert_round_trip(Surface::Lisp, program));
}

#[test]
fn a_file_that_switches_to_lisp_converts_to_one_surface() {
    let memory = Memory(HashMap::from([
        (
            PathBuf::from("/project/geometry.mlisp"),
            "type Shape =\n  | Circle Integer\n  | Square Integer\n\narea = | Circle r => 3 * r * r | Square s => s * s\n".to_owned(),
        ),
        (
            PathBuf::from("/project/main.mlisp"),
            "open (import \"lisp/notation\")\n(define Geometry (import \"./geometry\"))\n(define main (map Geometry.area (list (Geometry.Circle 1) (Geometry.Square 2))))\n".to_owned(),
        ),
    ]));
    let session = Session::new("/project", Manifest::default(), &memory);
    let mixed = session
        .compile_file(Path::new("main.mlisp"))
        .unwrap_or_else(|diagnostic| panic!("{}", diagnostic.render()));
    let standard = converted(&mixed, Surface::Standard);
    assert_eq!(
        standard,
        "Geometry = import \"./geometry\"\nmain = map Geometry.area [Geometry.Circle 1, Geometry.Square 2]\n"
    );
    let memory = Memory(HashMap::from([
        (
            PathBuf::from("/project/geometry.mlisp"),
            "type Shape =\n  | Circle Integer\n  | Square Integer\n\narea = | Circle r => 3 * r * r | Square s => s * s\n".to_owned(),
        ),
        (PathBuf::from("/project/main.mlisp"), standard),
    ]));
    let session = Session::new("/project", Manifest::default(), &memory);
    let value = session
        .compile_file(Path::new("main.mlisp"))
        .map(|compiled| main_value(&compiled.value).to_string());
    assert_eq!(
        value.unwrap_or_else(|error| panic!("{}", error.render())),
        "[3, 4]"
    );
}

#[test]
fn constructs_without_a_spelling_are_reported() {
    let unconvertible = |surface: Surface, program: &str| {
        let module = compiled_in(Surface::Standard, program);
        convert(&module.expanded, surface)
            .map(|text| panic!("expected an error, got {text}"))
            .unwrap_or_else(|diagnostic| diagnostic.code)
    };
    assert_eq!(
        unconvertible(
            Surface::Lisp,
            "leftToRight a b c =\n  infix left 7 _+_\n  a + b * c\nmain = leftToRight 1 2 3"
        ),
        "unconvertible"
    );
    // The Lisp layer's syntax rule takes no level
    assert_eq!(
        unconvertible(
            Surface::Lisp,
            "syntax expression level 5 \"twice\" body:expression = body + body\nmain = twice 2"
        ),
        "unconvertible"
    );
    // The quoted line is a definition, which the standard rules build of the kernel's %define
    assert_eq!(
        unconvertible(Surface::Lisp, "main = show (quote (f x = 1))"),
        "unconvertible"
    );
    assert_eq!(
        unconvertible(Surface::Lisp, "list x = [x]\nmain = list 1"),
        "unconvertible"
    );
}

/// The path that `mlisp expand` prints for a module that the starting scope names, when it is
/// not one of the bundled library's, leads from the importing file's directory to the module.
#[test]
fn imports_are_relative_to_the_importing_file() {
    let root = Path::new("/project");
    let main = root.join("source").join("main.mlisp");
    assert_eq!(
        relative_import(&main, &root.join("source").join("helpers.mlisp")),
        Some("./helpers".to_owned())
    );
    assert_eq!(
        relative_import(
            &main,
            &root.join("library").join("tools").join("lists.mlisp")
        ),
        Some("../library/tools/lists".to_owned())
    );
}

/// A program's own syntax rule converts with its pieces as written and its template as a tree
/// that the other surface reads the same, and a use of it converts as its pieces, so that the
/// template's names still mean what they mean where the rule is defined.
#[test]
fn syntax_rules_and_their_uses_convert() {
    assert_round_trip(
        Surface::Standard,
        "syntax expression \"twice\" body:expression = body + body\nmain = ((twice 2), (twice (twice 1)))",
    );
    assert_round_trip(
        Surface::Lisp,
        "(syntax expression (\"single\" item:expression) (list item))\n(define main (single (single 3)))",
    );
    let lisp = converted(
        &compiled_in(
            Surface::Standard,
            "syntax expression \"twice\" body:expression = body + body\nmain = twice 2",
        ),
        Surface::Lisp,
    );
    assert_eq!(
        lisp,
        "(syntax expression (\"twice\" body:expression) (_+_ body body))\n(define main (twice 2))\n"
    );
}

/// A call of a program's own macro converts unexpanded, as its head and the trees its macro
/// received, so that the macro sees the same trees in the other surface.  A call on a line of
/// its own that the macro expanded to bindings converts as that line, and a call with a tree
/// that the other surface cannot write stays in its own surface inside a local open of its
/// notation.  The module of the macros stays in the standard surface, which a Lisp project
/// reads after it opens the standard notation.
#[test]
fn macro_calls_convert_unexpanded() {
    let macros = "macro debug (expression : Syntax) : Syntax =
  quote (unquote (Syntax.text (Syntax.render expression)) ⧺ \" = \" ⧺ show (unquote expression))

macro both (context : Context) (declaration : Syntax) : Syntax =
  name = Syntax.introduceAtUseSite context (Syntax.name \"declared\")
  quote
    unquote declaration
    unquote name = 1

macro swapped (function : Syntax) (first : Syntax) (second : Syntax) : Syntax =
  quote (unquote function unquote second unquote first)
";
    let main = "open (import \"macros\")

both
  type Color = | Red | Green (List Integer)

main = (debug (length [1, 2] * 2), swapped _-_ 1 10, declared, debug ((x ⇒ x) 3))
";
    let project = |surface: Surface, main: &str| {
        let manifest = Manifest {
            prelude: match surface {
                Surface::Standard => PreludeChoice::Standard,
                Surface::Lisp => PreludeChoice::Lisp,
            },
            ..Manifest::default()
        };
        let macros = match surface {
            Surface::Standard => macros.to_owned(),
            Surface::Lisp => format!("(open Standard.Notation)\n{macros}"),
        };
        let memory = Memory(HashMap::from([
            (PathBuf::from("/project/macros.mlisp"), macros),
            (PathBuf::from("/project/main.mlisp"), main.to_owned()),
        ]));
        let session = Session::new("/project", manifest, &memory);
        let value = session
            .compile_file(Path::new("main.mlisp"))
            .map(|compiled| main_value(&compiled.value).to_string())
            .unwrap_or_else(|diagnostic| panic!("{}\n{main}", diagnostic.render()));
        let expanded = session
            .expand_file(Path::new("main.mlisp"))
            .unwrap_or_else(|diagnostic| panic!("{}", diagnostic.render()));
        (value, expanded)
    };
    let (original, expanded) = project(Surface::Standard, main);
    let lisp = convert(&expanded, Surface::Lisp)
        .unwrap_or_else(|diagnostic| panic!("{}", diagnostic.render()));
    assert!(
        lisp.contains("(both (type (Color) Red (Green (List Integer))))")
            && lisp.contains("(debug (_*_ (length (list 1 2)) 2))")
            && lisp.contains("(swapped _-_ 1 10)")
            && lisp.contains("Standard.Notation.(debug ((x ⇒ x) 3))"),
        "{lisp}"
    );
    let (value, expanded) = project(Surface::Lisp, &lisp);
    assert_eq!(value, original, "{lisp}");
    let standard = convert(&expanded, Surface::Standard)
        .unwrap_or_else(|diagnostic| panic!("{}", diagnostic.render()));
    assert!(
        standard.contains("both\n  type Color = | Red | Green (List Integer)")
            && standard.contains("debug ((length [1, 2]) * 2)")
            && standard.contains(", (debug ((x ⇒ x) 3)))"),
        "{standard}"
    );
    let (value, expanded) = project(Surface::Standard, &standard);
    assert_eq!(value, original, "{standard}");
    assert_eq!(
        convert(&expanded, Surface::Lisp)
            .unwrap_or_else(|diagnostic| panic!("{}", diagnostic.render())),
        lisp
    );
}

/// A call of another module's macro inside a macro's function converts unexpanded too, since a
/// conversion prints a macro definition from that function.
#[test]
fn macro_calls_in_macro_definitions_convert_unexpanded() {
    let memory = Memory(HashMap::from([
        (
            PathBuf::from("/project/inner.mlisp"),
            "macro treeOf (tree : Syntax) : Syntax = quote (quote (unquote tree))\n".to_owned(),
        ),
        (
            PathBuf::from("/project/outer.mlisp"),
            "open (import \"inner\")\n\nmacro answer (ignored : Syntax) : Syntax = treeOf 42\n"
                .to_owned(),
        ),
    ]));
    let session = Session::new("/project", Manifest::default(), &memory);
    let expanded = session
        .expand_file(Path::new("outer.mlisp"))
        .unwrap_or_else(|diagnostic| panic!("{}", diagnostic.render()));
    let lisp = convert(&expanded, Surface::Lisp)
        .unwrap_or_else(|diagnostic| panic!("{}", diagnostic.render()));
    assert!(
        lisp.contains("(macro (answer ignored) (treeOf 42))"),
        "{lisp}"
    );
}

/// The Lisp layer's `-` and `negate` name the prelude's `_-_` and `-_`, so a conversion writes
/// them only where the operators mean the prelude's, and not for a program's own `_-_` or for
/// `Float`'s inside a local open.
#[test]
fn the_lisp_layers_aliases_are_written_only_for_what_they_name() {
    assert_round_trip(Surface::Standard, "x - y = x + y\nmain = (3 - 1, - 2)");
    assert_round_trip(
        Surface::Standard,
        "main = Float.(truncate (2.5 - 1.0 + - 0.5))",
    );
    assert_round_trip(
        Surface::Lisp,
        "(define main Float.(truncate (+ (_-_ 2.5 1.0) (-_ 0.5))))",
    );
    // The standard surface binds neither alias, so it has no way to name the integers' `_-_`
    // where `Float`'s is open
    let module = compiled_in(
        Surface::Lisp,
        "(define main Float.(truncate (fromInteger (- 3 (negate 1)))))",
    );
    assert_eq!(
        convert(&module.expanded, Surface::Standard)
            .map(|text| panic!("expected an error, got {text}"))
            .unwrap_or_else(|diagnostic| diagnostic.code),
        "unconvertible"
    );
}

/// A quotation converts when the other surface reads its tree as the same tree, so that every
/// version shows the same tree.
#[test]
fn quotations_convert_as_the_same_trees() {
    assert_round_trip(Surface::Standard, "main = show (quote (x + f (g y) 1))");
    assert_round_trip(Surface::Lisp, "(define main (show '(f (g x) \"text\")))");
    // The names of a quoted tree are not references, so a `let` of several bindings that
    // quotes the name of a later one is written as `where` lines
    assert_round_trip(
        Surface::Lisp,
        "(define main (let ((tree '(f count ,(quote g))) (count 2)) (if (== tree '(f count g)) count 0)))",
    );
    let lisp = converted(
        &compiled_in(Surface::Standard, "main = show (quote (x + 1))"),
        Surface::Lisp,
    );
    assert_eq!(lisp, "(define main (show (quote (_+_ x 1))))\n");
}

#[test]
fn operators_are_parenthesized_where_precedence_needs_it() {
    let standard_of = |lisp: &str| {
        converted(&compiled_in(Surface::Lisp, lisp), Surface::Standard)
            .trim_end()
            .to_owned()
    };
    [
        ("(define main (* (+ 1 2) 3))", "main = (1 + 2) * 3"),
        ("(define main (+ 1 (* 2 3)))", "main = 1 + 2 * 3"),
        ("(define main (- 10 (- 3 2)))", "main = 10 - (3 - 2)"),
        ("(define main (- (- 10 3) 2))", "main = 10 - 3 - 2"),
        ("(define main (:: 1 (:: 2 (list 3))))", "main = 1 ∷ 2 ∷ [3]"),
        ("(define main (+ (negate 1) 2))", "main = - 1 + 2"),
        ("(define main (negate (+ 1 2)))", "main = - (1 + 2)"),
        (
            "(define main (+ 1 (if True 1 2)))",
            "main = 1 + if True then 1 else 2",
        ),
        (
            "(define main (+ (if True 1 2) 1))",
            "main = (if True then 1 else 2) + 1",
        ),
        (
            "(define main (pair (if True 1 2) (pair 3 4)))",
            "main = ((if True then 1 else 2), 3, 4)",
        ),
        ("(define main (pair (pair 1 2) 3))", "main = ((1, 2), 3)"),
        ("(define main (== (+ 1 1) 2))", "main = 1 + 1 == 2"),
        (
            "(define main (== (== 1 1) True))",
            "main = (1 == 1) == True",
        ),
        (
            "(define main (map (lambda (x) (+ x 1)) (list 1)))",
            "main = map (x ⇒ x + 1) [1]",
        ),
        (
            "(define (_<+>_ a b) (+ a b))\n(define main (<+> 1 2))",
            "_<+>_ a b = a + b\nmain = _<+>_ 1 2",
        ),
    ]
    .iter()
    .for_each(|(lisp, standard)| {
        assert_eq!(standard_of(lisp), *standard, "{lisp}");
        assert_round_trip(Surface::Lisp, lisp);
    });
}

#[test]
fn comments_follow_the_code_into_the_other_surface() {
    let program = "-- Squares\nsquare x = x * x -- the square\n\n-- The answer\nmain = square 3\n";
    let lisp = converted(&compiled_in(Surface::Standard, program), Surface::Lisp);
    assert_eq!(
        lisp,
        "; Squares\n(define (square x) (* x x)) ; the square\n\n; The answer\n(define main (square 3))\n"
    );
    assert_eq!(
        converted(&compiled_in(Surface::Lisp, &lisp), Surface::Standard),
        program
    );
}

/// A file formatted in a project whose prelude reads a surface.
fn formatted_in(surface: Surface, text: &str) -> String {
    let prelude = match surface {
        Surface::Standard => PreludeChoice::Standard,
        Surface::Lisp => PreludeChoice::Lisp,
    };
    let memory = Memory(HashMap::from([(
        PathBuf::from("/project/main.mlisp"),
        text.to_owned(),
    )]));
    let manifest = Manifest {
        prelude,
        ..Manifest::default()
    };
    Session::new("/project", manifest, &memory)
        .format_file(Path::new("main.mlisp"))
        .unwrap_or_else(|diagnostic| panic!("{}\n{text}", diagnostic.render()))
}

/// Formatting keeps the meaning, which `format_file` checks, and formatting the result again
/// changes nothing.
fn assert_formats(surface: Surface, text: &str) -> String {
    let once = formatted_in(surface, text);
    assert_eq!(formatted_in(surface, &once), once, "{text}");
    once
}

#[test]
fn formatting_keeps_meaning_and_is_idempotent() {
    let commented = "-- A file header

-- Binary search trees

type Tree a = | Leaf | Node (Tree a) a (Tree a)

-- Insertion keeps the tree ordered
insert : a → Tree a → Tree a
insert item Leaf = Node Leaf item Leaf -- a new leaf
-- An existing node
insert item (Node left value right) =
  if item < value then Node (insert item left) value right
  else if item > value then Node left value (insert item right)
  else Node left value right

statistics numbers =
  -- The sum first
  total = sum numbers
  size = length numbers -- never zero here

  -- Then the record
  { total, size, mean = total / size }
  -- end of statistics

main = statistics [1, 2, 3] -- the answer

-- The end
";
    assert_eq!(assert_formats(Surface::Standard, commented), commented);
    let reformatted = assert_formats(
        Surface::Standard,
        "describe =\n  | 0 => \"none\"\n  -- negative numbers\n  | n when n < 0 => \"negative\"\n  | _ => \"many\"\nmain   =   describe (1  +  2)\n",
    );
    assert_eq!(
        reformatted,
        "describe =\n  | 0 ⇒ \"none\"\n  -- negative numbers\n  | n when n < 0 ⇒ \"negative\"\n  | _ ⇒ \"many\"\nmain = describe (1 + 2)\n"
    );
    [
        "syntax expression \"twice\" body:expression = body + body\nmain = twice 2",
        "main = show (quote (x + 1))",
        "circleArea radius =\n  open Float\n  pi * radius * radius\nmain = circleArea 2.0",
        "open (import \"lisp/notation\")\n; Lisp from here on\n(define main (+ 1 2))",
    ]
    .iter()
    .for_each(|program| {
        assert_formats(Surface::Standard, program);
    });
    [
        "; A comment\n(define (square x) (* x x))\n\n(define main (square 3)) ; nine",
        "(define describe (match-lambda (0 \"none\") (n (when (< n 0)) \"negative\") (_ \"many\")))\n(define main (map describe (list 0 (negate 3) 7)))",
    ]
    .iter()
    .for_each(|program| {
        assert_formats(Surface::Lisp, program);
    });
}

/// The patterns of a `|` clause are read in a row and grouped by the constructor that leads
/// them, so formatting writes an operator pattern of an operator pattern in mixfix form, and
/// keeps a pattern written in parentheses in them.
#[test]
fn clause_patterns_format_as_written() {
    let program = "nested = | x ∷ y ∷ rest ⇒ x + y | _ ⇒ 0
literal = | 0 ∷ 0 ∷ Nil ⇒ 1 | Some (x ∷ y ∷ z) ⇒ 2 | _ ⇒ 3
grouped = | (x ∷ rest) ⇒ x | _ ⇒ 0
main = (nested [1, 2], grouped [3])
";
    assert_eq!(assert_formats(Surface::Standard, program), program);
}

/// Every module of the bundled library is formatted, and formatting it again changes nothing.
#[test]
fn the_library_formats() {
    let memory = Memory::default();
    let session = Session::new("/project", Manifest::default(), &memory);
    let modules = [
        ("standard/boolean", Surface::Standard),
        ("standard/notation", Surface::Standard),
        ("standard/prelude", Surface::Standard),
        ("standard/packages", Surface::Standard),
        ("standard/float", Surface::Standard),
        ("standard/syntax", Surface::Standard),
        ("standard/form", Surface::Standard),
        ("standard/symbols", Surface::Standard),
        ("lisp/variadic", Surface::Standard),
        ("lisp/notation", Surface::Lisp),
        ("lisp/lisp", Surface::Lisp),
    ];
    let missing = BUNDLED
        .iter()
        .filter(|(bundled, _)| !modules.iter().any(|(name, _)| name == bundled))
        .map(|(bundled, _)| *bundled)
        .collect::<Vec<_>>();
    assert!(missing.is_empty(), "the test does not format {missing:?}");
    modules.iter().for_each(|(name, surface)| {
        let id = Symbol::from(*name);
        let origin = Origin::Bundled(name);
        let once = session
            .formatted(&id, &origin, *surface)
            .unwrap_or_else(|diagnostic| panic!("{}", diagnostic.render()));
        let twice = session
            .formatted_source(
                &id,
                &origin,
                SourceFile::new(*name, once.as_str()),
                *surface,
            )
            .unwrap_or_else(|diagnostic| panic!("{}\n{once}", diagnostic.render()));
        assert_eq!(twice, once, "{name}");
        // The library is written the way the formatter writes it
        assert_eq!(once, bundled(name).unwrap_or_default(), "{name}");
    });
}

#[test]
fn formatting_writes_lf_line_endings() {
    let program = "-- Squares\r\nsquare x =\r\n  x * x -- the square\r\n\r\nmain = square 3\r\n";
    let formatted = assert_formats(Surface::Standard, program);
    assert_eq!(
        formatted,
        "-- Squares\nsquare x = x * x -- the square\n\nmain = square 3\n"
    );
}

#[test]
fn data_declarations_keep_their_lines() {
    let broken = "type Shape =\n  | Circle Integer\n  | Square Integer\n\nmain = Circle 1\n";
    assert_eq!(assert_formats(Surface::Standard, broken), broken);
    let flat = "type Shape = | Circle Integer | Square Integer\n\nmain = Circle 1\n";
    assert_eq!(assert_formats(Surface::Standard, flat), flat);
}

/// A `where` and a local open stay as written instead of becoming blocks, and a `where` that
/// the source puts on the line of its expression stays there.
#[test]
fn where_and_local_opens_keep_their_form() {
    let program = "sumOfSquares a b = square a + square b
  where square x = x * x

short a = double a where double x = x + x

cost order = subtotal + shipping -- the total
  where
    subtotal = foldLeft _+_ 0 order.prices
    -- Free above 100
    shipping = if subtotal > 100 then 0 else 10

longer someArgument anotherArgument =
  someArgument + anotherArgument + helperFunction someArgument
    where helperFunction x = x * x * x * x

circleArea radius = Float.(pi * radius * radius)

main = (sumOfSquares 3 4, short 2, cost { prices = [60, 50] }, longer 1 2, circleArea 1.0)
";
    assert_eq!(assert_formats(Surface::Standard, program), program);
    assert_eq!(
        assert_formats(
            Surface::Standard,
            "single x = y\n  where\n    y = x\nmain = single 1\n"
        ),
        "single x = y\n  where y = x\nmain = single 1\n"
    );
    assert_round_trip(Surface::Standard, program);
    let lisp = converted(
        &compiled_in(
            Surface::Lisp,
            "(define (circleArea radius) Float.(* pi radius radius))\n(define (single x) (let ((y x)) y))\n(define main (pair (circleArea 1.0) (single 1)))\n",
        ),
        Surface::Standard,
    );
    assert_eq!(
        lisp,
        "circleArea radius = Float.(pi * radius * radius)\nsingle x =\n  y = x\n  y\nmain = (circleArea 1.0, single 1)\n"
    );
}

/// A Lisp `cond` formats as written, `otherwise` included, and converts to the standard
/// surface as the `if` chain it means, which converts back to the `cond`.
#[test]
fn lisp_cond_formats_as_written_and_converts_to_an_if_chain() {
    let program = "(define (sign n) (cond ((< n 0) (negate 1)) ((== n 0) 0) (otherwise 1)))
(define (grade score)
  (cond
    ((< score 50) \"fail\")
    ((< score 90) \"pass with a grade of good or better, but not quite excellent yet\")))
(define main (pair (map sign (list (negate 5) 0 5)) (grade 70)))
";
    assert_eq!(assert_formats(Surface::Lisp, program), program);
    let standard = converted(&compiled_in(Surface::Lisp, program), Surface::Standard);
    assert_eq!(
        standard,
        "sign n = if n < 0 then - 1 else if n == 0 then 0 else 1
grade score =
  if score < 50 then \"fail\"
  else if score < 90 then \"pass with a grade of good or better, but not quite excellent yet\"
  else abort \"no clause of this cond applies\"
main = (map sign [- 5, 0, 5], grade 70)
"
    );
    // An `if` chain of several conditions converts to the Lisp surface as a `cond`
    assert_eq!(
        converted(&compiled_in(Surface::Standard, &standard), Surface::Lisp),
        program
    );
    assert_round_trip(Surface::Lisp, program);
}

/// Formatting keeps each name as written, since the aliases it was written with are in scope
/// where it is printed again, while a conversion spells a name by what it refers to.
#[test]
fn formatting_keeps_aliases_as_written() {
    let program = "alias Yes True\nalias plus _+_\nmain = (Yes, plus 1 2)\n";
    assert_eq!(assert_formats(Surface::Standard, program), program);
    assert_eq!(
        converted(&compiled_in(Surface::Standard, program), Surface::Lisp),
        "(alias Yes True)\n(alias plus _+_)\n(define main (pair True (+ 1 2)))\n"
    );
}

/// Parentheses around one pattern only group it, so a conversion to the Lisp surface leaves
/// out those of a parameter that the standard surface writes as `(then)`.
#[test]
fn a_parenthesized_parameter_converts_to_lisp_without_its_parentheses() {
    let lisp = "(define (choose flag then) (if flag then 0))\n(define main (choose True 1))\n";
    let standard = converted(&compiled_in(Surface::Lisp, lisp), Surface::Standard);
    assert_eq!(
        standard,
        "choose flag (then) = if flag then (then) else 0\nmain = choose True 1\n"
    );
    assert_eq!(
        converted(&compiled_in(Surface::Standard, &standard), Surface::Lisp),
        lisp
    );
}

/// The pair type and the function types of a type alias are written in each surface's own
/// spelling.
#[test]
fn type_aliases_keep_their_spelling() {
    let standard = "type Table key value = List (key, value)
type Triple a = (a, a, a)
type Binary a = a → a → a
main = 1
";
    assert_eq!(assert_formats(Surface::Standard, standard), standard);
    let lisp = "(type-alias (Binary a) (→ a a a))\n(type-alias (Nested a) (→ a (→ a a)))\n(define main 1)\n";
    assert_eq!(assert_formats(Surface::Lisp, lisp), lisp);
    assert_eq!(
        converted(&compiled_in(Surface::Lisp, lisp), Surface::Standard),
        "type Binary a = a → a → a\ntype Nested a = a → a → a\nmain = 1\n"
    );
    assert_eq!(
        converted(&compiled_in(Surface::Standard, standard), Surface::Lisp),
        "(type-alias (Table key value) (List (_,_ key value)))
(type-alias (Triple a) (_,_ a (_,_ a a)))
(type-alias (Binary a) (→ a a a))
(define main 1)
"
    );
}

#[test]
fn lisp_arithmetic_and_logic_are_variadic() {
    assert_eq!(
        lisp("(define main (pair (+) (pair (+ 7) (pair (+ 1 2 3) (pair (*) (* 2 3 4))))))"),
        "(0, (7, (6, (1, 24))))"
    );
    assert_eq!(lisp("(define main (++ \"a\" \"b\" \"c\"))"), "\"abc\"");
    assert_eq!(
        lisp(
            "(define main (pair (and) (pair (or) (pair (and True True False) (or False False True)))))"
        ),
        "(True, (False, (False, True)))"
    );
    // `and` keeps the laziness of `_&&_`
    assert_eq!(lisp("(define main (and False (== (/ 1 0) 1)))"), "False");
    // The operator resolves at the call, so opening Float makes `+` add floats
    assert_eq!(lisp("(open Float)\n(define main (+ 1.5 2.5 3.0))"), "7.0");
    let error = |program: &str| lisp_program(program).expect_err("the program is rejected");
    assert!(error("(define main (++))").starts_with("macro-abort"));
    assert!(error("(define main (foldLeft + 0 (list 1 2)))").starts_with("macro-as-value"));
}

#[test]
fn variadic_calls_convert_both_ways() {
    let program = "(define (total a b c) (+ a b c))\n(define main (pair (total 1 2 3) (foldLeft _+_ 0 (list (* 2 3) ((_+_ 1) 2)))))\n";
    let standard = converted(&compiled_in(Surface::Lisp, program), Surface::Standard);
    assert_eq!(
        standard,
        "total a b c = a + b + c\nmain = (total 1 2 3, foldLeft _+_ 0 [2 * 3, (_+_ 1) 2])\n"
    );
    assert_eq!(
        converted(&compiled_in(Surface::Standard, &standard), Surface::Lisp),
        program
    );
    assert_round_trip(Surface::Lisp, program);
    // A conversion spells an alias of an operator by the operator, which the Lisp layer writes
    // as the macro
    let aliased = "alias plus _+_\nmain = plus (plus 1 2) 3\n";
    assert_eq!(
        converted(&compiled_in(Surface::Standard, aliased), Surface::Lisp),
        "(alias plus _+_)\n(define main (+ 1 2 3))\n"
    );
    assert_round_trip(Surface::Standard, aliased);
}

#[test]
fn macro_parameters_follow_their_annotations() {
    // A final `List Syntax` parameter takes the remaining arguments, unevaluated
    assert_eq!(
        with_macros("open (import \"./macros\")\nmain = ((count), count a b c)").unwrap(),
        "(0, 3)"
    );
    // A name introduced at the use site refers to the caller's binding
    assert_eq!(
        with_macros("open (import \"./macros\")\nit = 41\nmain = plusIt 1").unwrap(),
        "42"
    );
    let error = with_macros("open (import \"./macros\")\nmain = twice 1 2").unwrap_err();
    assert!(error.starts_with("macro-arity"), "{error}");
}

#[test]
fn a_local_open_reads_its_group_with_the_module_notation() {
    let standard_text = "row = Lisp.Notation.((list 1 2 3))
rates = Lisp.Notation.(
  list
    (pair \"low\" 0.5)
    (pair \"high\" 2.0))

main = (row, rates)";
    assert_eq!(
        standard(standard_text),
        "([1, 2, 3], [(\"low\", 0.5), (\"high\", 2.0)])"
    );
    let lisp_text = "(define (scaled values) Standard.Notation.(map (x ⇒ x * 10) values))
(define (sumOfSquares a b) Standard.Notation.(square a + square b where square x = x * x))
(define main (pair (scaled (list 1 2)) (sumOfSquares 3 4)))";
    assert_eq!(lisp(lisp_text), "([10, 20], 25)");
    // The module's fixities apply inside the group too
    let memory = Memory(HashMap::from([
        (
            PathBuf::from("/project/main.mlisp"),
            "Tight = import \"./tight\"\nmain = (1 + 2 * 3, Tight.(1 + 2 * 3))".to_owned(),
        ),
        (
            PathBuf::from("/project/tight.mlisp"),
            "infix left 8 _+_\nx + y = Standard.(x + y)".to_owned(),
        ),
    ]));
    let session = Session::new("/project", Manifest::default(), &memory);
    let compiled = session
        .compile_file(Path::new("main.mlisp"))
        .unwrap_or_else(|error| panic!("{}", error.render()));
    assert_eq!(main_value(&compiled.value).to_string(), "(7, 9)");
}

#[test]
fn a_local_open_group_must_end_where_its_line_ended() {
    // The Lisp line closes the group at the first parenthesis, and the standard notation reads
    // that parenthesis as part of a comment
    let program = "(define x
  (list Standard.Notation.(1 -- )
  2))
(define main x)";
    let error = lisp_program(program).expect_err("the readings differ");
    assert!(error.starts_with("local-open-group"), "{error}");
}

#[test]
fn local_open_brings_a_module_into_one_expression() {
    assert_eq!(
        standard("area r = Float.(pi * r * r)\nmain = (area 2.0, 1 + 2)"),
        "(12.566370614359172, 3)"
    );
    assert_eq!(
        lisp("(define (area r) Float.(* pi r r))\n(define main (pair (area 2.0) (+ 1 2)))"),
        "(12.566370614359172, 3)"
    );
    // Outside the parentheses the integer operators are back
    assert_eq!(standard_error("main = Float.(pi) + 1"), "type-mismatch");
    let lisp_text = converted(
        &compiled_in(
            Surface::Standard,
            "area r = Float.(2.0 * pi * r)\nmain = area 1.0\n",
        ),
        Surface::Lisp,
    );
    assert_eq!(
        lisp_text,
        "(define (area r) Float.(* 2.0 pi r))\n(define main (area 1.0))\n"
    );
    assert_round_trip(
        Surface::Standard,
        "area r = Float.(pi * r * r)\nmain = area 2.0",
    );
}

#[test]
fn the_lisp_layer_has_every_form_of_the_design() {
    // A classifier from the surfaces document, with a variadic function type
    let classify = "; Classify a reading.  Readings above the limit are reported.
(signature classify (-> Integer Integer (Option String) (Option String)))
(define (classify reading limit then)
  (cond
    ((> reading limit) (Some (++ \"high: \" (show reading))))
    ((< reading 0) (Some \"negative\"))
    (otherwise then)))
(define main (map (lambda (reading) (classify reading 100 None)) (list 150 (negate 1) 5)))";
    assert_eq!(
        lisp(classify),
        "[Some \"high: 150\", Some \"negative\", None]"
    );
    assert_eq!(lisp("(define main (Cons 1 (Cons 2 Nil)))"), "[1, 2]");
    assert_eq!(
        lisp(
            "(syntax expression (\"unless\" condition:expression otherwise:expression then:expression) (if condition then otherwise))\n(define main (unless False 1 2))"
        ),
        "1"
    );
    assert_eq!(
        lisp("(hide _>>_)\n(define main (show (quote (f x))))"),
        "\"(f x)\""
    );
    let macros = "(macro (twice expression) (quote (pair (unquote expression) (unquote expression))))
(macro (count (rest items)) (IntegerLiteral (length items)))
(macro (plusIt (context site) value) (Group (list (Name \"_+_\") value (Syntax.introduceAtUseSite site (Name \"it\")))))
";
    let memory = Memory(HashMap::from([
        (PathBuf::from("/project/macros.mlisp"), macros.to_owned()),
        (
            PathBuf::from("/project/main.mlisp"),
            "(open (import \"./macros\"))\n(define it 41)\n(define main (pair (twice 1) (pair (count a b c) (plusIt 1))))\n".to_owned(),
        ),
    ]));
    let manifest = Manifest {
        prelude: PreludeChoice::Lisp,
        ..Manifest::default()
    };
    let session = Session::new("/project", manifest, &memory);
    let value = session
        .compile_file(Path::new("main.mlisp"))
        .map(|compiled| main_value(&compiled.value).to_string())
        .unwrap_or_else(|diagnostic| panic!("{}", diagnostic.render()));
    assert_eq!(value, "((1, 1), (3, 42))");
}

/// The value of `main.mlisp` next to a module of macros, under a manifest.
fn with_macro_module(manifest: Manifest, macros: &str, main: &str) -> Result<String, String> {
    let memory = Memory(HashMap::from([
        (PathBuf::from("/project/macros.mlisp"), macros.to_owned()),
        (PathBuf::from("/project/main.mlisp"), main.to_owned()),
    ]));
    Session::new("/project", manifest, &memory)
        .compile_file(Path::new("main.mlisp"))
        .map(|compiled| main_value(&compiled.value).to_string())
        .map_err(|diagnostic| format!("{}: {}", diagnostic.code, diagnostic.render()))
}

#[test]
fn the_debug_macro_shows_its_source_text() {
    let debugging = "macro debug (expression : Syntax) : Syntax =
  quote (unquote (Syntax.render expression |> Syntax.text) ++ \" = \" ++ show (unquote expression))
";
    let value = |main: &str| {
        with_macro_module(Manifest::default(), debugging, main)
            .unwrap_or_else(|error| panic!("{error}"))
    };
    assert_eq!(
        value("open (import \"./macros\")\nmain = debug (1 + 2)"),
        "\"1 + 2 = 3\""
    );
    assert_eq!(
        value("open (import \"./macros\")\nmain = debug ((1 + 2) * 3 :: [4])"),
        "\"((1 + 2) * 3) ∷ [4] = [9, 4]\""
    );
}

#[test]
fn runaway_macros_stop_at_the_expansion_limits() {
    let macros = "macro forever (tree : Syntax) : Syntax = quote (forever (unquote tree))

spin n = spin (n + 1)

macro stuck (tree : Syntax) : Syntax = spin 0
";
    let error = with_macro_module(
        Manifest::default(),
        macros,
        "open (import \"./macros\")\nmain = forever 1",
    )
    .expect_err("the expansion never ends");
    assert!(error.starts_with("expansion-limit"), "{error}");
    assert!(
        error.contains("the last expansions were `forever`"),
        "{error}"
    );
    let small = Manifest {
        expansion: ExpansionLimits {
            steps: Some(10_000),
            ..ExpansionLimits::default()
        },
        ..Manifest::default()
    };
    let error = with_macro_module(small, macros, "open (import \"./macros\")\nmain = stuck 1")
        .expect_err("the macro never returns");
    assert!(error.contains("10000 evaluator steps"), "{error}");
}

#[test]
fn the_manifest_sets_the_expansion_limits() {
    let manifest = Manifest::parse("[expansion]\ndepth-limit = 0\nstep-limit = 500\n")
        .unwrap_or_else(|diagnostic| panic!("{}", diagnostic.render()));
    assert_eq!(
        manifest.expansion,
        ExpansionLimits {
            depth: None,
            steps: Some(500)
        }
    );
    assert_eq!(
        Manifest::parse("")
            .unwrap_or_else(|diagnostic| panic!("{}", diagnostic.render()))
            .expansion,
        ExpansionLimits::default()
    );
}

#[test]
fn ascii_shorthands_read_as_the_main_unicode_spellings() {
    assert_eq!(
        standard("main = (1 <= 2, 0 :: [1], (x => x ++ \"!\") \"a\", True && False || True)"),
        standard("main = (1 ≤ 2, 0 ∷ [1], (x ⇒ x ⧺ \"!\") \"a\", True ∧ False ∨ True)")
    );
    assert_eq!(standard("main = foldLeft _<=_ True [False]"), "False");
    assert_eq!(
        lisp(
            "(signature twice (-> Integer Integer))\n(define (twice x) (+ x x))\n(define main (pair (<= 1 2) (|> 2 twice)))"
        ),
        "(True, 4)"
    );
}

/// The formatter writes the main Unicode spelling of each symbol, unless the manifest turns
/// that off, and then it keeps each spelling as the source wrote it.
#[test]
fn formatting_writes_unicode_symbols_unless_told_not_to() {
    let program = "main = (1 <= 2, \"<= in a string\", 0 :: [1], (x ⇒ x) 3)\n";
    assert_eq!(
        formatted_in(Surface::Standard, program),
        "main = (1 ≤ 2, \"<= in a string\", 0 ∷ [1], (x ⇒ x) 3)\n"
    );
    let memory = Memory(HashMap::from([(
        PathBuf::from("/project/main.mlisp"),
        program.to_owned(),
    )]));
    let manifest = Manifest {
        format: Manifest::default().format.unicode_symbols(false),
        ..Manifest::default()
    };
    let kept = Session::new("/project", manifest, &memory)
        .format_file(Path::new("main.mlisp"))
        .unwrap_or_else(|diagnostic| panic!("{}", diagnostic.render()));
    assert_eq!(kept, program);
}

/// An operator that a Lisp file writes by its first part stays that operator when formatted,
/// rather than becoming the variadic macro of the same meaning, which expands to another term.
#[test]
fn lisp_operators_written_by_their_first_part_format_as_written() {
    assert_eq!(
        assert_formats(
            Surface::Lisp,
            "(define main (pair (|| False True) (&& True False)))\n"
        ),
        "(define main (pair (∨ False True) (∧ True False)))\n"
    );
    assert_eq!(
        assert_formats(
            Surface::Lisp,
            "(define main (pair (or False True) (and True False)))\n"
        ),
        "(define main (pair (or False True) (and True False)))\n"
    );
}
