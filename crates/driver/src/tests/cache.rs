// SPDX-FileCopyrightText: 2026 Yiyu Zhou <yiyu@yiyuzhou.io>
//
// SPDX-License-Identifier: GPL-3.0-or-later

//! The cache of compiled modules: a second session loads the modules a first one compiled, an
//! edit recompiles the edited module and only those importers that could see the change, a
//! damaged file is compiled again, and every program under `tests/` gives the same results
//! cold and warm.

use std::{
    collections::BTreeMap,
    path::{Path, PathBuf},
    sync::Mutex,
};

use super::*;

/// Cache files held in memory, as a session's `Cache` and the place its files are kept.
#[derive(Default)]
struct Store(Mutex<BTreeMap<PathBuf, Vec<u8>>>);

impl Cache for Store {
    fn read(&self, path: &Path) -> Option<Vec<u8>> {
        self.files().get(path).cloned()
    }
}

impl Store {
    fn files(&self) -> std::sync::MutexGuard<'_, BTreeMap<PathBuf, Vec<u8>>> {
        lock(&self.0)
    }

    /// Keeps the files a session produced, as the command-line tool writes them.
    fn keep(&self, session: &Session) {
        self.files().extend(
            session
                .cache_files()
                .into_iter()
                .map(|file| (file.path, file.bytes)),
        );
    }

    /// Changes the bytes of every kept file whose path ends with a suffix.
    fn damage(&self, suffix: &str, change: impl Fn(&[u8]) -> Vec<u8>) {
        let mut files = self.files();
        let damaged = files
            .iter()
            .filter(|(path, _)| path.to_string_lossy().ends_with(suffix))
            .map(|(path, bytes)| (path.clone(), change(bytes)))
            .collect::<Vec<_>>();
        assert!(!damaged.is_empty(), "no cached file ends with {suffix}");
        files.extend(damaged);
    }
}

/// Compiles a project's `main.mlisp` against the store, keeps the files the session wrote,
/// and returns the value of `main` with what the cache did.
fn run_with_cache(memory: &Memory, store: &Store) -> (String, CacheReport) {
    let session = Session::new("/project", Manifest::default(), memory).with_cache(store);
    let value = session
        .compile_file(Path::new("main.mlisp"))
        .map(|compiled| main_value(&compiled.value).to_string())
        .unwrap_or_else(|error| panic!("{}", error.render()));
    store.keep(&session);
    (value, session.cache_report())
}

fn project(files: &[(&str, &str)]) -> Memory {
    Memory(
        files
            .iter()
            .map(|(name, text)| (Path::new("/project").join(name), (*text).to_owned()))
            .collect(),
    )
}

fn names(modules: &[ModuleId]) -> Vec<String> {
    modules.iter().map(name).collect()
}

/// A module's path below the project, by components and joined with slashes, since Windows
/// writes backslashes.
fn name(module: &ModuleId) -> String {
    Path::new(&**module).strip_prefix("/project").map_or_else(
        |_| module.to_string(),
        |path| {
            path.components()
                .map(|component| component.as_os_str().to_string_lossy().into_owned())
                .collect::<Vec<_>>()
                .join("/")
        },
    )
}

/// A program whose modules import each other: `main` imports `top` and `side`, `top`
/// imports `middle`, and `middle` imports `bottom`, which defines a macro and a syntax rule.
fn layered(middle: &str) -> Memory {
    project(&[
        (
            "main.mlisp",
            "Top = import \"./top\"\nSide = import \"./side\"\nmain = (Top.value, Side.value)\n",
        ),
        (
            "top.mlisp",
            "Middle = import \"./middle\"\nvalue = Middle.value + 1\n",
        ),
        ("middle.mlisp", middle),
        (
            "bottom.mlisp",
            "macro twice (expression : Syntax) : Syntax = quote (unquote expression + unquote expression)\n\nsyntax expression \"double\" operand:expression = operand * 2\n",
        ),
        ("side.mlisp", "value = 7\n"),
    ])
}

const MIDDLE: &str = "open (import \"./bottom\")\nvalue = twice (double 5)\n";

#[test]
fn a_second_session_loads_every_import_from_the_cache() {
    let memory = layered(MIDDLE);
    let store = Store::default();
    let (cold, first) = run_with_cache(&memory, &store);
    assert!(first.loaded.is_empty(), "{first:?}");
    assert!(names(&first.compiled).contains(&"middle.mlisp".to_owned()));
    let (warm, second) = run_with_cache(&memory, &store);
    assert_eq!(cold, "(21, 7)");
    assert_eq!(warm, cold);
    assert_eq!(names(&second.compiled), ["main.mlisp"]);
    assert_eq!(
        names(&second.loaded),
        [
            "bottom.mlisp",
            "middle.mlisp",
            "side.mlisp",
            "top.mlisp",
            "lisp/lisp",
            "lisp/notation",
            "lisp/variadic",
            "standard/boolean",
            "standard/float",
            "standard/form",
            "standard/notation",
            "standard/packages",
            "standard/prelude",
            "standard/symbols",
            "standard/syntax"
        ]
    );
}

#[test]
fn an_edit_that_keeps_the_interface_recompiles_only_the_module() {
    let store = Store::default();
    run_with_cache(&layered(MIDDLE), &store);
    let edited = "open (import \"./bottom\")\nvalue = twice (double 6)\n";
    let (value, report) = run_with_cache(&layered(edited), &store);
    // `top` adds 1 to the new value when its code runs against the new `middle`
    assert_eq!(value, "(25, 7)");
    assert_eq!(names(&report.compiled), ["main.mlisp", "middle.mlisp"]);
    assert_eq!(
        names(&report.loaded),
        [
            "bottom.mlisp",
            "side.mlisp",
            "top.mlisp",
            "lisp/lisp",
            "lisp/notation",
            "lisp/variadic",
            "standard/boolean",
            "standard/float",
            "standard/form",
            "standard/notation",
            "standard/packages",
            "standard/prelude",
            "standard/symbols",
            "standard/syntax"
        ]
    );
    let (_, again) = run_with_cache(&layered(edited), &store);
    assert_eq!(names(&again.compiled), ["main.mlisp"]);
}

/// A program whose `user` module imports `library`: an exported function and a hidden helper
/// it calls, a polymorphic function, and a syntax rule.
fn library_program(library: &str) -> Memory {
    project(&[
        (
            "main.mlisp",
            "User = import \"./user\"\nmain = User.value\n",
        ),
        (
            "user.mlisp",
            "open (import \"./library\")\nvalue = ((twice (helper 20)), identity 1)\n",
        ),
        ("library.mlisp", library),
    ])
}

const LIBRARY: &str = "\
helper : Integer → Integer
helper x = secret x + 1
secret x = x + 0
hide secret
identity x = x
syntax expression \"twice\" operand:expression = operand * 2
";

/// The modules compiled and loaded after `library.mlisp` changes from `LIBRARY` to `edited`,
/// with the program's value then.
fn after_library_edit(edited: &str) -> (String, Vec<String>, Vec<String>) {
    let store = Store::default();
    let (before, _) = run_with_cache(&library_program(LIBRARY), &store);
    assert_eq!(before, "(42, 1)");
    let (value, report) = run_with_cache(&library_program(edited), &store);
    (value, names(&report.compiled), names(&report.loaded))
}

#[test]
fn a_comment_or_whitespace_edit_recompiles_only_the_module() {
    let edited = "\
-- A comment before everything, which moves every later line

helper : Integer → Integer
helper x =   secret x +  1   -- and one after a definition
secret x = x + 0

hide secret
identity x = x
syntax expression \"twice\" operand:expression = operand * 2
";
    let (value, compiled, loaded) = after_library_edit(edited);
    assert_eq!(value, "(42, 1)");
    assert_eq!(compiled, ["library.mlisp", "main.mlisp"]);
    assert!(loaded.contains(&"user.mlisp".to_owned()), "{loaded:?}");
}

#[test]
fn an_edit_to_a_hidden_function_body_recompiles_only_the_module() {
    // The new body binds a name of its own, and inference numbers the variables of every later
    // scheme differently, which no importer can see
    let edited = LIBRARY.replace(
        "secret x = x + 0\n",
        "secret x =\n  shifted = x + 5\n  shifted\n",
    );
    let (value, compiled, loaded) = after_library_edit(&edited);
    assert_eq!(value, "(52, 1)");
    assert_eq!(compiled, ["library.mlisp", "main.mlisp"]);
    assert!(loaded.contains(&"user.mlisp".to_owned()), "{loaded:?}");
}

#[test]
fn a_removed_line_that_keeps_every_scheme_recompiles_only_the_module() {
    // Definitions are named by their names, so the lines after the signature keep theirs
    let edited = LIBRARY.replace("helper : Integer → Integer\n", "");
    let (value, compiled, loaded) = after_library_edit(&edited);
    assert_eq!(value, "(42, 1)");
    assert_eq!(compiled, ["library.mlisp", "main.mlisp"]);
    assert!(loaded.contains(&"user.mlisp".to_owned()), "{loaded:?}");
}

#[test]
fn a_changed_scheme_recompiles_the_importers() {
    let edited = LIBRARY.replace("identity x = x\n", "identity x = x + 0\n");
    let (value, compiled, _) = after_library_edit(&edited);
    assert_eq!(value, "(42, 1)");
    assert_eq!(compiled, ["library.mlisp", "main.mlisp", "user.mlisp"]);
}

#[test]
fn a_changed_hidden_scheme_recompiles_the_importers() {
    // A template may call a hidden helper, so its scheme is part of what importers see
    let edited = LIBRARY.replace("secret x = x + 0\n", "secret x = x\n");
    let (value, compiled, _) = after_library_edit(&edited);
    assert_eq!(value, "(42, 1)");
    assert_eq!(compiled, ["library.mlisp", "main.mlisp", "user.mlisp"]);
}

#[test]
fn a_changed_notation_recompiles_the_importers() {
    let edited = LIBRARY.replace("operand * 2", "operand * 3");
    let (value, compiled, _) = after_library_edit(&edited);
    assert_eq!(value, "(63, 1)");
    assert_eq!(compiled, ["library.mlisp", "main.mlisp", "user.mlisp"]);
}

#[test]
fn a_changed_macro_reaches_the_modules_that_use_it() {
    let store = Store::default();
    run_with_cache(&layered(MIDDLE), &store);
    // The new body has the same length, so every span and name stays where it was
    let bottom = "macro twice (expression : Syntax) : Syntax = quote (unquote expression * unquote expression)\n\nsyntax expression \"double\" operand:expression = operand * 2\n";
    let memory = Memory(
        layered(MIDDLE)
            .0
            .into_iter()
            .map(|(path, text)| {
                if path.ends_with("bottom.mlisp") {
                    (path, bottom.to_owned())
                } else {
                    (path, text)
                }
            })
            .collect(),
    );
    let (value, report) = run_with_cache(&memory, &store);
    assert_eq!(value, "(101, 7)");
    assert!(names(&report.compiled).contains(&"middle.mlisp".to_owned()));
}

#[test]
fn an_importer_loaded_from_the_cache_reports_places_in_the_edited_module() {
    let program = |library: &str| {
        project(&[
            (
                "main.mlisp",
                "User = import \"./user\"\nmain = User.value\n",
            ),
            (
                "user.mlisp",
                "Library = import \"./library\"\nvalue = Library.check 1\n",
            ),
            ("library.mlisp", library),
        ])
    };
    let store = Store::default();
    run_with_cache(&program("check : Integer → Integer\ncheck x = x\n"), &store);
    // The definition moves down and now aborts, but keeps its scheme, so `user` is loaded from
    // the cache and runs against the new code, which reports the abort where it now is
    let edited = "-- A comment that moves the definition\n\ncheck : Integer → Integer\ncheck x = abort \"checked\"\n";
    let memory = program(edited);
    let session = Session::new("/project", Manifest::default(), &memory).with_cache(&store);
    let error = session
        .compile_file(Path::new("main.mlisp"))
        .expect_err("the edited definition aborts");
    let span = error.span.as_ref().expect("the abort has a place");
    assert_eq!(span.source().path(), "library.mlisp");
    assert_eq!(span.location().line, 4);
    assert!(span.text().contains("abort"), "{}", span.text());
    assert_eq!(names(&session.cache_report().compiled), ["library.mlisp"]);
}

/// A program whose `user` calls a macro of `macros`, which builds its result with a function of
/// `choices`.  The tree the macro returns is one of its arguments, so it holds no place in the
/// files of either module.
fn macro_program(choices: &str) -> Memory {
    project(&[
        (
            "main.mlisp",
            "User = import \"./user\"\nmain = User.value\n",
        ),
        (
            "user.mlisp",
            "open (import \"./macros\")\nvalue = choose 1 2\n",
        ),
        (
            "macros.mlisp",
            "Choices = import \"./choices\"\n\nmacro choose (first : Syntax) (second : Syntax) : Syntax = Choices.pick first second\n",
        ),
        ("choices.mlisp", choices),
    ])
}

#[test]
fn a_change_to_code_a_macro_runs_recompiles_the_modules_that_ran_it() {
    let store = Store::default();
    let choices = "pick : Syntax → Syntax → Syntax\npick first second = second\n";
    let (before, _) = run_with_cache(&macro_program(choices), &store);
    assert_eq!(before, "2");
    // The function keeps its scheme, so no interface changes, but the macro builds another tree
    let edited = choices.replace("= second", "= first");
    let (after, report) = run_with_cache(&macro_program(&edited), &store);
    assert_eq!(after, "1");
    assert_eq!(
        names(&report.compiled),
        ["choices.mlisp", "main.mlisp", "user.mlisp"]
    );
    assert!(names(&report.loaded).contains(&"macros.mlisp".to_owned()));
}

#[test]
fn a_path_that_leads_to_another_file_recompiles_its_importer() {
    let files = [
        (
            "main.mlisp",
            "Library = import \"./library\"\nmain = Library.value\n",
        ),
        (
            "library.mlisp",
            "Helper = import \"helper\"\nvalue = Helper.name\n",
        ),
        ("source/helper.mlisp", "name = \"in source\"\n"),
    ];
    let store = Store::default();
    let (first, _) = run_with_cache(&project(&files), &store);
    assert_eq!(first, "\"in source\"");
    // The manifest's directory comes before `source/`, so the new file wins
    let shadowed = files
        .into_iter()
        .chain([("helper.mlisp", "name = \"beside the manifest\"\n")])
        .collect::<Vec<_>>();
    let (second, report) = run_with_cache(&project(&shadowed), &store);
    assert_eq!(second, "\"beside the manifest\"");
    assert!(names(&report.compiled).contains(&"library.mlisp".to_owned()));
}

/// A way to damage a file's bytes.
type Damage = fn(&[u8]) -> Vec<u8>;

/// A project of `count` modules under `source/`, each after the first importing the one before
/// it and the one at half its number, as the benchmarks' project does, and a `main.mlisp` that
/// imports the last.
fn chain(count: usize) -> Memory {
    let module = |number: usize| {
        let text = match number {
            0 => "value = 1\n".to_owned(),
            _ => format!(
                "Previous = import \"module{}\"\nHalf = import \"module{}\"\n\nvalue = Previous.value + Half.value\n",
                number - 1,
                number / 2
            ),
        };
        (format!("source/module{number}.mlisp"), text)
    };
    let main = (
        "main.mlisp".to_owned(),
        format!("Last = import \"module{}\"\nmain = Last.value\n", count - 1),
    );
    Memory(
        (0..count)
            .map(module)
            .chain([main])
            .map(|(name, text)| (Path::new("/project").join(name), text))
            .collect(),
    )
}

/// Each module's importers resolve against the tables of every module below it, so making that
/// table anew for each module would take time that grows with the square of the number of
/// modules.  A warm session loads every module and compiles only the file it names, and each
/// module of the chain starts from the table of the module before it, which covers all of its
/// imports.
#[test]
fn each_module_of_a_chain_starts_from_the_table_of_the_one_before() {
    // Each import is compiled inside the expansion of its importer, which a debug build's
    // default stack holds only a few levels of
    with_large_stack(warm_chain).expect("the thread starts");
}

fn warm_chain() {
    const MODULES: usize = 30;
    let memory = chain(MODULES);
    let store = Store::default();
    let (cold, _) = run_with_cache(&memory, &store);
    let session = Session::new("/project", Manifest::default(), &memory).with_cache(&store);
    let warm = session
        .compile_file(Path::new("main.mlisp"))
        .map(|compiled| main_value(&compiled.value).to_string())
        .unwrap_or_else(|error| panic!("{}", error.render()));
    let expected = (1..MODULES).fold(vec![1_u64], |values, number| {
        let value = values[number - 1] + values[number / 2];
        values.into_iter().chain([value]).collect()
    });
    assert_eq!(cold, expected[MODULES - 1].to_string());
    assert_eq!(warm, cold);
    let report = session.cache_report();
    assert_eq!(names(&report.compiled), ["main.mlisp"]);
    assert_eq!(
        names(&report.loaded)
            .iter()
            .filter(|name| name.starts_with("source/"))
            .count(),
        MODULES
    );
    (1..MODULES).for_each(|number| {
        // Found by its name, since the platform decides the separators of its path
        let module = format!("source/module{number}.mlisp");
        let id = report
            .loaded
            .iter()
            .find(|id| name(id) == module)
            .expect("the module is loaded");
        let loaded = session.done(id).expect("the module is loaded");
        let included = loaded
            .included
            .iter()
            .map(|id| session.done(id).expect("an included module is loaded"))
            .collect::<Vec<_>>();
        let (made, _) = crate::cache::made_beginning(&included);
        assert_eq!(made, included.len(), "module {number} joins tables anew");
    });
}

#[test]
fn damaged_files_are_compiled_again() {
    let damages: [(&str, Damage); 5] = [
        ("emptied", |_| Vec::new()),
        ("truncated", |bytes| bytes[..bytes.len() / 2].to_vec()),
        ("one byte changed", |bytes| {
            let middle = bytes.len() / 2;
            bytes
                .iter()
                .enumerate()
                .map(|(index, byte)| if index == middle { byte ^ 1 } else { *byte })
                .collect()
        }),
        ("other header", |bytes| {
            b"mlisp-interface 0 0.0.0\n"
                .iter()
                .chain(bytes.iter().skip_while(|byte| **byte != b'\n').skip(1))
                .copied()
                .collect()
        }),
        ("garbage", |bytes| {
            bytes.iter().map(|byte| byte.wrapping_mul(31)).collect()
        }),
    ];
    ["middle.interface", "middle.code"].iter().for_each(|file| {
        damages.iter().for_each(|(damage, change)| {
            let store = Store::default();
            run_with_cache(&layered(MIDDLE), &store);
            store.damage(file, change);
            let (value, report) = run_with_cache(&layered(MIDDLE), &store);
            assert_eq!(value, "(21, 7)", "{file} {damage}");
            // Compiled again, the module gives the same interface as before, so the
            // modules that import it are still valid
            assert_eq!(
                names(&report.compiled),
                ["main.mlisp", "middle.mlisp"],
                "{file} {damage}"
            );
            assert!(names(&report.loaded).contains(&"top.mlisp".to_owned()));
            // The files written in its place are whole again
            let (_, repaired) = run_with_cache(&layered(MIDDLE), &store);
            assert_eq!(names(&repaired.compiled), ["main.mlisp"], "{file} {damage}");
        });
    });
}

#[test]
fn a_session_without_a_cache_writes_nothing() {
    let memory = layered(MIDDLE);
    let session = Session::new("/project", Manifest::default(), &memory);
    session
        .compile_file(Path::new("main.mlisp"))
        .unwrap_or_else(|error| panic!("{}", error.render()));
    assert!(session.cache_files().is_empty());
    assert!(session.cache_report().loaded.is_empty());
}

#[test]
fn equal_modules_give_equal_files() {
    let first = Store::default();
    let second = Store::default();
    run_with_cache(&layered(MIDDLE), &first);
    run_with_cache(&layered(MIDDLE), &second);
    assert_eq!(*first.files(), *second.files());
}

/// Source text read from the repository.
struct Repository;

impl Sources for Repository {
    fn read(&self, path: &Path) -> Option<String> {
        std::fs::read_to_string(path).ok()
    }
}

fn corpus() -> PathBuf {
    normalized(&Path::new(env!("CARGO_MANIFEST_DIR")).join("../../tests"))
}

/// Every program under `tests/`, a file of a suite or a directory's `main.mlisp`, except the
/// kernel's.  Those start from the kernel and import nothing, so the cache has nothing to load
/// for them, and some of them run for a long time.
fn corpus_programs() -> Vec<PathBuf> {
    let listing = |directory: &Path| {
        let mut entries = std::fs::read_dir(directory)
            .map(|listing| {
                listing
                    .filter_map(Result::ok)
                    .map(|entry| entry.path())
                    .collect::<Vec<_>>()
            })
            .unwrap_or_default();
        entries.sort();
        entries
    };
    listing(&corpus())
        .into_iter()
        .filter(|suite| suite.is_dir() && !suite.ends_with("kernel"))
        .flat_map(|suite| listing(&suite))
        .filter_map(|path| {
            if path
                .extension()
                .is_some_and(|extension| extension == "mlisp")
            {
                Some(path)
            } else {
                Some(path.join("main.mlisp")).filter(|main| main.is_file())
            }
        })
        .collect()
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

/// What one pass over a program found.
struct Observed {
    /// Everything the commands print: what `run` and `types` show, the warnings, the
    /// formatted text, the kernel terms and the LLVM IR of every module
    printed: Vec<String>,
    /// Whether the program compiled
    compiled: bool,
    report: CacheReport,
    files: Vec<CacheFile>,
}

fn observations(program: &Path, store: &Store) -> Observed {
    let (root, manifest) = project_of(program);
    let fresh = || Session::new(root.clone(), manifest.clone(), &Repository).with_cache(store);
    let shown = |result: Outcome<String>| result.unwrap_or_else(|error| error.render());
    let run = fresh();
    let compiled = run.compile_file(program);
    let value = shown(
        compiled
            .as_ref()
            .map(|compiled| main_value(&compiled.value).to_string())
            .map_err(Clone::clone),
    );
    let types = compiled.as_ref().map_or_else(
        |_| String::new(),
        |compiled| {
            compiled
                .types
                .record
                .iter()
                .map(|(name, scheme)| format!("{name} : {scheme}\n"))
                .collect()
        },
    );
    let warnings = run
        .warnings()
        .iter()
        .map(Diagnostic::render)
        .collect::<Vec<_>>()
        .join("\n");
    store.keep(&run);
    let report = run.cache_report();
    let files = run.cache_files();
    let formatted = shown(fresh().format_file(program));
    let expanded = shown(
        fresh()
            .expand_file(program)
            .map(|module| kernel_terms(&module)),
    );
    let native = fresh().native(program).map_or_else(
        |error| error.render(),
        |native| {
            native
                .modules
                .iter()
                .chain([&native.entry])
                .map(|module| module.code.as_str())
                .collect()
        },
    );
    Observed {
        printed: vec![value, types, warnings, formatted, expanded, native],
        compiled: compiled.is_ok(),
        report,
        files,
    }
}

/// Why a program's second pass differs from its first, if it does.
fn difference(program: &Path, cold: &Observed, warm: &Observed) -> Option<String> {
    let name = program.display();
    if cold.printed != warm.printed {
        Some(format!(
            "{name}:\ncold {:#?}\nwarm {:#?}",
            cold.printed, warm.printed
        ))
    } else if !warm.files.iter().all(|file| cold.files.contains(file)) {
        Some(format!("{name}: compiling again wrote different files"))
    } else if cold.compiled && warm.report.compiled.len() != 1 {
        Some(format!(
            "{name}: compiled {:?} again instead of loading them",
            warm.report.compiled
        ))
    } else {
        None
    }
}

#[test]
fn every_program_gives_the_same_results_cold_and_warm() {
    let programs = corpus_programs();
    assert!(
        programs.len() > 20,
        "the corpus holds {} programs",
        programs.len()
    );
    let failures = std::thread::scope(|scope| {
        let running = programs
            .iter()
            .map(|program| {
                std::thread::Builder::new()
                    .stack_size(1 << 28)
                    .spawn_scoped(scope, move || {
                        let store = Store::default();
                        let cold = observations(program, &store);
                        let warm = observations(program, &store);
                        difference(program, &cold, &warm)
                    })
                    .expect("a thread starts")
            })
            .collect::<Vec<_>>();
        running
            .into_iter()
            .filter_map(|handle| {
                handle
                    .join()
                    .unwrap_or_else(|panic| std::panic::resume_unwind(panic))
            })
            .collect::<Vec<_>>()
    });
    assert!(failures.is_empty(), "{}", failures.join("\n\n"));
}
