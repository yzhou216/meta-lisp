// SPDX-FileCopyrightText: 2026 Yiyu Zhou <yiyu@yiyuzhou.io>
//
// SPDX-License-Identifier: GPL-3.0-or-later

//! Benchmarks of the front end, which guard the speed of parsing with scoped notation.  Two
//! read and expand a generated file of 10,000 lines, one in each surface, with the prelude
//! compiled before the measurement starts, and one checks the standard surface's file as
//! `mlisp check` does, which also resolves, type checks and runs it.  Two check a generated
//! project of 100 modules, once against an empty cache and once against a cache that a first
//! check filled, so that every imported module is loaded from its interface.  Five compile
//! programs of one long or deeply nested line each, whose time once grew faster than their
//! length.
//!
//! `cargo bench --package meta-lisp-driver` runs them; `cargo test` leaves them out.

use std::{
    collections::BTreeMap,
    hint::black_box,
    path::{Path, PathBuf},
    sync::{Mutex, PoisonError},
    time::Duration,
};

use criterion::{BatchSize, Criterion, criterion_group};
use meta_lisp_driver::{Cache, Manifest, PreludeChoice, Session, Sources, with_large_stack};

/// Lines in each generated file that the reading benchmarks expand.
const LINES: usize = 10_000;

/// Modules in the generated project that the checking benchmarks check.
const MODULES: usize = 100;

/// One group of definitions in the standard surface, with `#` where its number goes.  It
/// declares a data type, matches on it and on lists, chains `if`, builds and updates records
/// and lists, and uses `|` clauses and `where`.
const STANDARD_GROUP: &str = "-- Definitions of group #
type Shape# =
  | Circle# Integer
  | Rectangle# Integer Integer

area# : Shape# → Integer
area# shape = match shape
  | Circle# radius ⇒ 3 * radius * radius
  | Rectangle# width height ⇒ width * height

total# shapes = match shapes
  | [] ⇒ 0
  | first ∷ rest ⇒ area# first + total# rest

grade# score =
  if score ≥ 90 then \"A\"
  else if score ≥ 80 then \"B\"
  else \"C\"

point# = { x = #, y = 2 }

moved# = { point# with x = point#.x + 1 }

shapes# = [Circle# 1, Rectangle# 2 3, Circle# 4]

scaled# = map (| Circle# radius ⇒ Circle# (radius * 2) | other ⇒ other) shapes#

summary# = (total# shapes#, grade# (total# scaled#), moved#.x)
  where
    unused = 1

";

/// The same group in the Lisp surface, as `mlisp convert --to lisp` prints it.
const LISP_GROUP: &str = "; Definitions of group #
(type Shape# (Circle# Integer) (Rectangle# Integer Integer))

(signature area# (→ Shape# Integer))
(define (area# shape)
  (match shape
    ((Circle# radius) (* 3 radius radius))
    ((Rectangle# width height) (* width height))))

(define (total# shapes)
  (match shapes (Nil 0) ((Cons first rest) (+ (area# first) (total# rest)))))

(define (grade# score) (if (≥ score 90) \"A\" (if (≥ score 80) \"B\" \"C\")))

(define point# (record (x #) (y 2)))

(define moved# (update point# (x (+ point#.x 1))))

(define shapes# (list (Circle# 1) (Rectangle# 2 3) (Circle# 4)))

(define scaled#
  (map (match-lambda ((Circle# radius) (Circle# (* radius 2))) (other other)) shapes#))

(define summary#
  (let ((unused 1)) (pair (total# shapes#) (pair (grade# (total# scaled#)) moved#.x))))

";

/// Groups numbered from zero until the text has at least `lines` lines.
fn generated(group: &str, lines: usize) -> String {
    let group_lines = group.lines().count();
    (0..lines.div_ceil(group_lines))
        .map(|number| group.replace('#', &number.to_string()))
        .collect()
}

/// Source files held in memory, by absolute path.
struct Memory(BTreeMap<PathBuf, String>);

impl Sources for Memory {
    fn read(&self, path: &Path) -> Option<String> {
        self.0.get(path).cloned()
    }
}

impl Memory {
    fn project(files: impl IntoIterator<Item = (String, String)>) -> Self {
        Self(
            files
                .into_iter()
                .map(|(name, text)| (Path::new("/project").join(name), text))
                .collect(),
        )
    }
}

/// Cache files held in memory, as `mlisp` keeps them under `build/`.
#[derive(Default)]
struct Store(Mutex<BTreeMap<PathBuf, Vec<u8>>>);

impl Cache for Store {
    fn read(&self, path: &Path) -> Option<Vec<u8>> {
        self.0
            .lock()
            .unwrap_or_else(PoisonError::into_inner)
            .get(path)
            .cloned()
    }
}

impl Store {
    /// The store with the files a session wrote added, as `mlisp` writes them after a command.
    fn keeping(self, session: &Session) -> Self {
        self.0
            .lock()
            .unwrap_or_else(PoisonError::into_inner)
            .extend(
                session
                    .cache_files()
                    .into_iter()
                    .map(|file| (file.path, file.bytes)),
            );
        self
    }
}

fn manifest(prelude: PreludeChoice) -> Manifest {
    Manifest {
        prelude,
        ..Manifest::default()
    }
}

/// Expands the generated file of one surface, with the prelude compiled beforehand.
fn reading(criterion: &mut Criterion, name: &str, prelude: PreludeChoice, group: &str) {
    let text = generated(group, LINES);
    let memory = Memory::project([("main.mlisp".to_owned(), text)]);
    let session = Session::new("/project", manifest(prelude), &memory);
    let path = Path::new("main.mlisp");
    let expanded = session
        .expand_file(path)
        .unwrap_or_else(|diagnostic| panic!("the generated file expands: {}", diagnostic.render()));
    let lines = expanded.source.text().lines().count();
    assert!(lines >= LINES, "the generated file has only {lines} lines");
    criterion.bench_function(name, |bencher| {
        bencher.iter(|| black_box(session.expand_file(black_box(path))))
    });
}

fn read_standard(criterion: &mut Criterion) {
    reading(
        criterion,
        "read and expand 10,000 lines of the standard surface",
        PreludeChoice::Standard,
        STANDARD_GROUP,
    );
}

fn read_lisp(criterion: &mut Criterion) {
    reading(
        criterion,
        "read and expand 10,000 lines of the Lisp surface",
        PreludeChoice::Lisp,
        LISP_GROUP,
    );
}

/// Checks the generated file of the standard surface, with the prelude compiled beforehand.
/// Its definitions form one recursive group, whose functions the evaluator once found by making
/// the whole group's environment again at each call, which took time that grew with the
/// square of the file's length.
fn check_standard(criterion: &mut Criterion) {
    let text = generated(STANDARD_GROUP, LINES);
    let memory = Memory::project([]);
    let session = Session::new("/project", manifest(PreludeChoice::Standard), &memory);
    if let Err(diagnostic) = session.compile_text("main", &text) {
        panic!("the generated file checks: {}", diagnostic.render());
    }
    criterion.bench_function("check 10,000 lines of the standard surface", |bencher| {
        bencher.iter(|| black_box(session.compile_text("main", black_box(&text))))
    });
}

/// A project of `MODULES` modules under `source/` and a `main.mlisp` that imports the last.
/// Each module after the first imports the one before it and the one at half its number, so
/// the imports form a graph with shared modules rather than a chain alone, and adds its own
/// group of definitions to what it imports.
fn project() -> Memory {
    let module = |number: usize| {
        let imports = match number {
            0 => "base = 0\n\n".to_owned(),
            _ => format!(
                "Previous = import \"module{}\"\nHalf = import \"module{}\"\n\nbase = Previous.chain + Half.chain\n\n",
                number - 1,
                number / 2
            ),
        };
        let chain = format!("chain = base + total{number} shapes{number}\n");
        (
            format!("source/module{number}.mlisp"),
            imports + &STANDARD_GROUP.replace('#', &number.to_string()) + &chain,
        )
    };
    let main = (
        "main.mlisp".to_owned(),
        format!(
            "Last = import \"module{}\"\n\nmain = Last.chain\n",
            MODULES - 1
        ),
    );
    Memory::project((0..MODULES).map(module).chain([main]))
}

/// Checks the project's main module, which compiles or loads every module it imports, and
/// returns the session for the files it wrote.
fn check<'sources>(memory: &'sources Memory, store: &'sources Store) -> Session<'sources> {
    let session = Session::new("/project", Manifest::default(), memory).with_cache(store);
    let compiled = session.compile_files(&[PathBuf::from("main.mlisp")]);
    compiled.iter().for_each(|(_, compiled)| {
        if let Err(diagnostic) = compiled {
            panic!("the generated project checks: {}", diagnostic.render());
        }
    });
    session
}

fn check_project(criterion: &mut Criterion) {
    let memory = project();
    let warm = Store::default().keeping(&check(&memory, &Store::default()));
    let mut group = criterion.benchmark_group("check 100 modules");
    group.bench_function("cold", |bencher| {
        bencher.iter_batched(
            Store::default,
            |store| black_box(check(&memory, &store).cache_files().len()),
            BatchSize::PerIteration,
        )
    });
    group.bench_function("warm interface cache", |bencher| {
        bencher.iter(|| black_box(check(&memory, &warm).cache_report()))
    });
    group.finish();
}

/// A sum, a list, nested parentheses, an else-if chain and nested Lisp macro calls, each of a
/// size that the code before they were made quick still compiled in under a second.
fn long_programs() -> [(&'static str, PreludeChoice, String); 5] {
    let terms = |count: usize| vec!["1"; count];
    let chain: Vec<String> = std::iter::once("  if score ≥ 250 then 250".to_owned())
        .chain(
            (1..250)
                .rev()
                .map(|branch| format!("  else if score ≥ {branch} then {branch}")),
        )
        .chain(["  else 0".to_owned()])
        .collect();
    [
        (
            "sum of 10,000 terms",
            PreludeChoice::Standard,
            format!("main = {}\n", terms(10_000).join(" + ")),
        ),
        (
            "list of 10,000 elements",
            PreludeChoice::Standard,
            format!("main = {} ∷ []\n", terms(10_000).join(" ∷ ")),
        ),
        (
            "10,000 nested parentheses",
            PreludeChoice::Standard,
            format!("main = {}1{}\n", "(".repeat(10_000), ")".repeat(10_000)),
        ),
        (
            "else-if chain of 250 branches",
            PreludeChoice::Standard,
            format!("grade score =\n{}\n\nmain = grade 5\n", chain.join("\n")),
        ),
        (
            "1,000 nested Lisp macro calls",
            PreludeChoice::Lisp,
            format!(
                "(define main {}0{})\n",
                "(+ 1 ".repeat(1_000),
                ")".repeat(1_000)
            ),
        ),
    ]
}

/// Compiles each long program, with the prelude compiled beforehand.
fn compile_long_programs(criterion: &mut Criterion) {
    let memory = Memory::project([]);
    let mut group = criterion.benchmark_group("compile one long line");
    long_programs()
        .into_iter()
        .for_each(|(name, prelude, text)| {
            let session = Session::new("/project", manifest(prelude), &memory);
            if let Err(diagnostic) = session.compile_text("main", &text) {
                panic!("the program `{name}` compiles: {}", diagnostic.render());
            }
            group.bench_function(name, |bencher| {
                bencher.iter(|| black_box(session.compile_text("main", black_box(&text))))
            });
        });
    group.finish();
}

/// Few samples over a long time, since one iteration takes a large part of a second.
fn configured() -> Criterion {
    Criterion::default()
        .sample_size(10)
        .measurement_time(Duration::from_secs(20))
        .warm_up_time(Duration::from_secs(3))
}

criterion_group! {
    name = benchmarks;
    config = configured();
    targets = read_standard, read_lisp, check_standard, check_project, compile_long_programs
}

/// The benchmarks run on a thread with the stack the tool gives its command, which the deeply
/// nested programs need: the main thread's overflows at about 2,000 levels.
fn main() {
    with_large_stack(|| {
        benchmarks();
        Criterion::default().configure_from_args().final_summary();
    })
    .expect("the benchmark thread starts");
}
