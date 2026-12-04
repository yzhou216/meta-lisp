// SPDX-FileCopyrightText: 2026 Yiyu Zhou <yiyu@yiyuzhou.io>
//
// SPDX-License-Identifier: GPL-3.0-or-later

//! Native code against the interpreter: each program built with `mlisp build` prints the same
//! output, exits with the same status and aborts with the same message as under `mlisp run`,
//! and a program that finishes leaves no object alive once its globals are released.  A second build reuses the object
//! files of the modules whose code did not change, and an importer read from the interface
//! cache links to the new code of a module whose interface stayed the same.
//!
//! The tests need `clang`, or the compiler `MLISP_CLANG` names, and the runtime library next to
//! the `mlisp` that cargo built for them, which a build of the whole workspace makes.

#![cfg(unix)]

mod common;

use std::{
    collections::BTreeMap,
    os::unix::fs::MetadataExt,
    path::{Path, PathBuf},
    process::Output,
};

use common::{built, corpus, mlisp, observed, shown};

/// A directory of its own for one test.
fn directory(name: &str) -> PathBuf {
    let directory =
        std::env::temp_dir().join(format!("mlisp-native-{}-{name}", std::process::id()));
    std::fs::create_dir_all(&directory).expect("the temporary directory can be made");
    directory
}

/// Builds a program and runs it with the leak check, returning its output.
fn native(directory: &Path, name: &str, program: &str) -> Output {
    let source = directory.join(format!("{name}.mlisp"));
    std::fs::write(&source, program).expect("the program can be written");
    built(&source, &directory.join(name))
}

/// Runs a program in the interpreter and natively, and compares what they print and how they
/// exit.
fn agrees(name: &str, program: &str) {
    let directory = directory(name);
    agrees_in(&directory, name, program);
    let _ = std::fs::remove_dir_all(&directory);
}

/// Compares a program as `agrees` does, in a directory that may hold a manifest.
fn agrees_in(directory: &Path, name: &str, program: &str) {
    let source = directory.join(format!("{name}.mlisp"));
    std::fs::write(&source, program).expect("the program can be written");
    let interpreted = mlisp()
        .arg("run")
        .arg(&source)
        .output()
        .expect("mlisp runs");
    let compiled = native(directory, name, program);
    assert_eq!(
        observed(&interpreted),
        observed(&compiled),
        "{name}:\ninterpreted: {}\nnative: {}",
        shown(&interpreted),
        shown(&compiled)
    );
}

#[test]
fn integers_lists_and_data_agree() {
    agrees(
        "edges",
        "largest = 4611686018427387903
smallest = - 4611686018427387904
huge = largest * largest
main =
  ( (largest + 1, largest + 1 - 1, smallest - 1, smallest - 1 + 1)
  , (3037000499 * 3037000499, - 3037000499 * 3037000499, largest * 2, smallest * - 1)
  , (compare 5 huge, compare huge 5, compare (- 3) 2, compare 2 2, huge == huge, 7 == 7, 7 == 8)
  , (None == None, Some 1 == None, None == Some 1, [] == [1], (huge - huge) == 0) )
",
    );
    agrees(
        "factorial",
        "factorial n = if n == 0 then 1 else n * factorial (n - 1)\nmain = (factorial 20, factorial 30, - 7 / 2, remainder (- 7) 2)\n",
    );
    agrees(
        "tree",
        "type Tree a =
  | Leaf
  | Node (Tree a) a (Tree a)

insert x Leaf = Node Leaf x Leaf
insert x (Node left value right) =
  if x < value then Node (insert x left) value right
  else if x > value then Node left value (insert x right)
  else Node left value right

toList Leaf = Nil
toList (Node left value right) = append (toList left) (value :: toList right)

main = [5, 2, 8, 1, 5] |> foldLeft (tree x => insert x tree) Leaf |> toList
",
    );
    agrees(
        "shapes",
        "type Shape =
  | Circle Integer
  | Rectangle Integer Integer

area shape = match shape
  | Circle radius => 3 * radius * radius
  | Rectangle width height => width * height

describe =
  | 0 => \"none\"
  | n when n < 0 => \"negative\"
  | _ => \"many\"

main = (map area [Circle 1, Rectangle 2 3], map describe [0, - 5, 7], show [Some 1, None])
",
    );
}

#[test]
fn records_strings_floats_and_laziness_agree() {
    agrees(
        "records",
        "ada = { name = \"Ada\", age = 36 }\nolder = { ada with age = 37 }\nmain = (older, ada.age, {}, older.name ++ \"!\")\n",
    );
    agrees(
        "floats",
        "area r = Float.(pi * r * r)\nmain = (area 2.0, Float.truncate 7.9, Float.toString 0.1, Float.(1.0 / 0.0))\n",
    );
    agrees(
        "lazy",
        "infix right 1 _?_:_
_?_:_ : Boolean -> Lazy a -> Lazy a -> a
True ? whenTrue : _ = whenTrue
False ? _ : whenFalse = whenFalse
safeDivide x y = y == 0 ? 0 : x / y
main = (safeDivide 10 2, safeDivide 1 0, False && abort \"never\")
",
    );
}

#[test]
fn functions_and_patterns_agree() {
    agrees(
        "partial",
        "add3 a b c = a + b + c\napply f x = f x\nmain = (map (add3 1 2) [10, 20], apply (add3 1) 2 3, foldLeft _+_ 0 [1, 2, 3], map (_::_ 0) [[1], []])\n",
    );
    agrees(
        "patterns",
        "swap (x, y) = (y, x)\nfirst3 = | [a, b, c] => a + b + c | _ => 0\nmain = (swap (1, \"a\"), first3 [1, 2, 3], first3 [1], compare 2 3, (1, 2) < (1, 3))\n",
    );
    agrees(
        "seven",
        "seven a b c d e f g = a + b + c + d + e + f + g\ncount n a b c d e f = if n == 0 then a + b + c + d + e + f else count (n - 1) b c d e f a\nmain = (seven 1 2 3 4 5 6 7, (seven 1 2 3 4 5 6) 0, count 5 1 2 3 4 5 6, map (seven 1 2 3 4 5 6) [0, 1])\n",
    );
}

#[test]
fn matches_agree() {
    agrees(
        "matching",
        "type Shape =
  | Circle Integer
  | Square Integer
  | Triangle Integer Integer Integer

classify =
  | Circle 0 => \"dot\"
  | Circle r when r > 100 => \"big circle\"
  | Circle _ => \"circle\"
  | Square s => \"square \" ++ show s
  | Triangle a b c when a == b && b == c => \"equilateral\"
  | Triangle _ _ _ => \"triangle\"

zip =
  | (x :: xs) (y :: ys) => (x, y) :: zip xs ys
  | _ _ => Nil

greet = | \"Ada\" => 1 | \"Grace\" => 2 | _ => 0
huge = | 100000000000000000000 => \"huge\" | 0 => \"zero\" | _ => \"other\"
nested = | Some (Some x) => x | Some None => 1 | None => 0
lastTwo = | [a, b] => a + b | (_ :: rest) => lastTwo rest | [] => 0

main =
  ( map classify [Circle 0, Circle 500, Circle 3, Square 4, Triangle 2 2 2, Triangle 1 2 3]
  , zip [1, 2, 3] [\"a\", \"b\"]
  , map greet [\"Ada\", \"Grace\", \"x\"]
  , map huge [100000000000000000000, 0, 7]
  , map nested [Some (Some 5), Some None, None]
  , lastTwo [1, 2, 3, 4] )
",
    );
}

#[test]
fn aborts_exit_with_status_2() {
    agrees("division", "main = 1 / 0\n");
    agrees("explicit", "main = (1, abort \"stop here\")\n");
}

#[test]
fn tail_calls_and_deep_recursion_need_no_stack() {
    let directory = directory("deep");
    // Ten million mutually recursive tail calls, and a million-element list built by a
    // function that is not tail recursive
    let even_odd = native(
        &directory,
        "evenodd",
        "isEven n = if n == 0 then True else isOdd (n - 1)\nisOdd n = if n == 0 then False else isEven (n - 1)\nmain = isEven 10000000\n",
    );
    assert_eq!(
        String::from_utf8_lossy(&even_odd.stdout),
        "True\n",
        "{}",
        shown(&even_odd)
    );
    let long = native(&directory, "long", "main = length (range 1 1000000)\n");
    assert_eq!(
        String::from_utf8_lossy(&long.stdout),
        "1000000\n",
        "{}",
        shown(&long)
    );
    let _ = std::fs::remove_dir_all(&directory);
}

/// `tests/kernel/even-odd.mlisp` natively, with a chain of a hundred million mutually recursive
/// tail calls instead of its ten million.  The runtime runs a program on a stack of 1 GiB, and
/// a call that is not a tail call keeps at least 16 bytes of it on x86-64 and AArch64, its
/// return address and the alignment that both keep, so the stack could hold fewer than 68
/// million such calls.  The chain finishes only because each call replaces the one before it,
/// on every target that the test runs on.
#[test]
fn even_odd_makes_more_tail_calls_than_the_stack_could_hold() {
    let directory = directory("even-odd");
    let kernel = corpus().join("kernel");
    std::fs::copy(kernel.join("mlisp.toml"), directory.join("mlisp.toml"))
        .expect("the kernel's manifest can be copied");
    let program =
        std::fs::read_to_string(kernel.join("even-odd.mlisp")).expect("even-odd.mlisp can be read");
    let length = "10000000";
    assert_eq!(
        program.matches(length).count(),
        1,
        "even-odd.mlisp makes one chain of {length} calls"
    );
    let output = native(
        &directory,
        "even-odd",
        &program.replace(length, "100000000"),
    );
    assert_eq!(
        String::from_utf8_lossy(&output.stdout),
        "[True, True, False]\n",
        "{}",
        shown(&output)
    );
    let _ = std::fs::remove_dir_all(&directory);
}

#[test]
fn the_lisp_surface_builds_too() {
    let directory = directory("lisp");
    std::fs::write(
        directory.join("mlisp.toml"),
        "[package]\nprelude = \"lisp\"\n",
    )
    .expect("the manifest can be written");
    let output = native(
        &directory,
        "sum",
        "(define (square x) (* x x))\n(define main (+ (square 3) (square 4) 1))\n",
    );
    assert_eq!(
        String::from_utf8_lossy(&output.stdout),
        "26\n",
        "{}",
        shown(&output)
    );
    agrees_in(
        &directory,
        "alternatives",
        "(define describe
  ([(as whole (or (list x) (list x _)))] (+ x (length whole)))
  ([(or (Cons 0 _) Nil)] 0)
  ([_] 100))
(define main (map describe (list (list 5) (list 7 8) (list 0 1 2) (list) (list 3 4 5))))
",
    );
    let _ = std::fs::remove_dir_all(&directory);
}

/// Each object file under a build directory, by its path in it, with its inode and the time it
/// was last changed.  Compiling a module again replaces its object with a new file, which
/// changes both.
fn objects(build: &Path) -> BTreeMap<PathBuf, (u64, i64, i64)> {
    fn walk(directory: &Path, build: &Path) -> Vec<(PathBuf, (u64, i64, i64))> {
        std::fs::read_dir(directory)
            .expect("the build directory can be read")
            .map(|entry| entry.expect("the build directory can be read").path())
            .flat_map(|path| {
                if path.is_dir() {
                    walk(&path, build)
                } else if path.extension().is_some_and(|extension| extension == "o") {
                    let metadata = std::fs::metadata(&path).expect("an object has metadata");
                    let relative = path.strip_prefix(build).unwrap_or(&path).to_path_buf();
                    vec![(
                        relative,
                        (metadata.ino(), metadata.mtime(), metadata.mtime_nsec()),
                    )]
                } else {
                    Vec::new()
                }
            })
            .collect()
    }
    walk(build, build).into_iter().collect()
}

/// The objects that differ between two looks at a build directory.
fn changed(
    before: &BTreeMap<PathBuf, (u64, i64, i64)>,
    after: &BTreeMap<PathBuf, (u64, i64, i64)>,
) -> Vec<String> {
    after
        .iter()
        .filter(|(path, identity)| before.get(*path) != Some(identity))
        .map(|(path, _)| path.display().to_string())
        .collect()
}

#[test]
fn builds_reuse_the_objects_of_unchanged_modules() {
    let directory = directory("cache");
    std::fs::write(
        directory.join("mlisp.toml"),
        "[package]\nname = \"cache\"\n",
    )
    .expect("the manifest can be written");
    let shapes = |circle: &str, extra: &str| {
        format!(
            "type Shape =\n{extra}  | Circle Integer\n  | Square Integer\n\narea =\n  | Circle r => {circle} * r * r\n  | Square s => s * s\n{}",
            if extra.is_empty() {
                ""
            } else {
                "  | Dot => 0\n"
            }
        )
    };
    let main = directory.join("main.mlisp");
    std::fs::write(
        &main,
        "open (import \"shapes\")\n\nmain = map area [Circle 1, Square 2]\n",
    )
    .expect("the program can be written");
    std::fs::write(directory.join("shapes.mlisp"), shapes("3", ""))
        .expect("the module can be written");
    let executable = directory.join("main");
    let build = directory.join("build");
    let run = |expected: &str| {
        let output = built(&main, &executable);
        assert_eq!(
            String::from_utf8_lossy(&output.stdout),
            expected,
            "{}",
            shown(&output)
        );
    };

    run("[3, 4]\n");
    let first = objects(&build);
    assert!(
        first.contains_key(Path::new("bundled/standard/prelude.o"))
            && first.contains_key(Path::new("main.o"))
            && first.contains_key(Path::new("shapes.o"))
            && first.contains_key(Path::new("main.entry.o")),
        "{first:?}"
    );

    // Nothing changed, so nothing is compiled again
    run("[3, 4]\n");
    let second = objects(&build);
    assert_eq!(changed(&first, &second), Vec::<String>::new());

    // A function's body changed, which only its own module's code holds
    std::fs::write(directory.join("shapes.mlisp"), shapes("4", ""))
        .expect("the module can be written");
    run("[4, 4]\n");
    let third = objects(&build);
    assert_eq!(changed(&second, &third), ["shapes.o"]);

    // A new constructor moves the others in their type, which the importer's code tests
    std::fs::write(directory.join("shapes.mlisp"), shapes("4", "  | Dot\n"))
        .expect("the module can be written");
    run("[4, 4]\n");
    let fourth = objects(&build);
    assert_eq!(changed(&third, &fourth), ["main.o", "shapes.o"]);
    let _ = std::fs::remove_dir_all(&directory);
}

#[test]
fn an_importer_from_the_interface_cache_links_to_the_new_code_of_its_import() {
    let directory = directory("cutoff");
    std::fs::write(
        directory.join("mlisp.toml"),
        "[package]\nname = \"cutoff\"\n",
    )
    .expect("the manifest can be written");
    let write = |name: &str, text: &str| {
        std::fs::write(directory.join(name), text).expect("a module can be written")
    };
    write(
        "main.mlisp",
        "Middle = import \"middle\"\n\nmain = Middle.value\n",
    );
    write(
        "middle.mlisp",
        "Helper = import \"helper\"\n\nvalue = Helper.twice 21\n",
    );
    write(
        "helper.mlisp",
        "twice : Integer → Integer\ntwice x = x + x\n",
    );
    let main = directory.join("main.mlisp");
    let executable = directory.join("main");
    let build = directory.join("build");
    let run = |expected: &str| {
        let output = built(&main, &executable);
        assert_eq!(
            String::from_utf8_lossy(&output.stdout),
            expected,
            "{}",
            shown(&output)
        );
    };
    run("42\n");
    let first = objects(&build);
    let interface = std::fs::metadata(build.join("middle.interface"))
        .expect("the importer's interface was written")
        .ino();

    // The body changes and the scheme does not, so `middle` comes from the interface cache,
    // and its code, which names `twice` by its symbol, calls the new definition
    write(
        "helper.mlisp",
        "-- One more than double\ntwice : Integer → Integer\ntwice x = 2 * x + 1\n",
    );
    run("43\n");
    let second = objects(&build);
    assert_eq!(changed(&first, &second), ["helper.o"]);
    assert_eq!(
        std::fs::metadata(build.join("middle.interface"))
            .expect("the importer's interface is still there")
            .ino(),
        interface,
        "the importer was compiled again"
    );
    let _ = std::fs::remove_dir_all(&directory);
}
