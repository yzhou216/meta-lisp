// SPDX-FileCopyrightText: 2026 Yiyu Zhou <yiyu@yiyuzhou.io>
//
// SPDX-License-Identifier: GPL-3.0-or-later

//! The cache of compiled modules: one interface file and one code file per module under the
//! `build` directory next to the manifest, such as `build/source/score.interface` and
//! `build/source/score.code`, with the bundled library under `build/bundled/`.
//!
//! Each file is a header line that names its kind, the format version and the compiler, then
//! the `blake3` hash of the rest, then a `postcard` encoding of a `serde` struct.  The
//! interface holds the cache key, the hash of the code file, the hash of what importers can
//! observe of the interface, and what importers need: the exports with the module's notation
//! and macros, its top-level bindings, its type schemes and the types it adds, the modules it
//! imports and its warnings.  The code file holds the resolved terms with the delays and
//! forces that type checking inserts, which the evaluator runs when the module is loaded, so
//! its macros can run in importers, and which `mlisp build` lowers.
//!
//! An importer's key records the observable hash of each module it was compiled against, so an
//! edit that leaves that hash alone, such as a comment or a new body for a function whose type
//! stays the same, recompiles the module and none of its importers (early cutoff).  The hash
//! leaves out every position and the code, and numbers the variables of each type scheme in
//! order, so it changes only when an importer could see the change.  The code a module's
//! macros run is what an importer sees of it only if it runs them, so an importer that ran a
//! macro records, beside the interfaces, the hash of the code that the macro's module and the
//! modules it imports hold.
//!
//! Spans refer to whole source files, so both files encode a span as a position in a table of
//! source files, each named by its path and the hash of its text, and decoding finds the files
//! among those the session has read.  Anything that does not decode, does not match, or names a
//! file the session has not read makes the module compile from source again.  A module loaded
//! from the cache therefore never holds a place in a file whose text changed; an importer whose
//! code holds places in another module's file, as the trees that module's macros build do, is
//! compiled again when that file changes.

use std::{
    collections::{HashMap, HashSet},
    path::{Path, PathBuf},
    sync::Arc,
};

use imbl::OrdMap;
use meta_lisp_diagnostics::{
    Diagnostic, SourceFile, decode_with_sources, encode_with_sources, encode_without_positions,
};
use meta_lisp_expander::{ModuleBinding, ModuleExports, Starting, module_table};
use meta_lisp_kernel::{BindingTable, ModuleId};
use meta_lisp_patterns::module_data;
use meta_lisp_resolver::{Group, ResolvedModule, Term};
use meta_lisp_tree::Symbol;
use meta_lisp_types::{Environment as TypeEnvironment, Scheme};
use serde::{Deserialize, Serialize, de::DeserializeOwned};

use crate::{
    Compilation, CompiledModule, Loaded, LoadedModule, Session, combined_parts, internal, lock,
};

/// Where cached files come from: the `build` directory next to the manifest.  The driver
/// only reads through it; the files to write are part of what a session produces.
pub trait Cache: Sync {
    /// The bytes of a cached file, by its whole path, or `None` when it cannot be read.
    fn read(&self, path: &Path) -> Option<Vec<u8>>;
}

/// A file of the cache that a session compiled and the command-line tool writes.
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct CacheFile {
    pub path: PathBuf,
    pub bytes: Vec<u8>,
}

/// Which modules a session loaded from the cache and which it compiled from source, each in
/// sorted order, so that tests can see what the cache did.
#[derive(Clone, Debug, Default, PartialEq, Eq)]
pub struct CacheReport {
    pub loaded: Vec<ModuleId>,
    pub compiled: Vec<ModuleId>,
}

/// The version of the file format, which changes whenever the encoded structs change.
const FORMAT_VERSION: u32 = 3;

/// The compiler that wrote a file: its version and a hash of the sources it was built from,
/// so that a compiler built from other sources never reads a file that it would read
/// differently.
const COMPILER: &str = concat!(
    env!("CARGO_PKG_VERSION"),
    "+",
    env!("MLISP_COMPILER_FINGERPRINT")
);

/// A `blake3` hash.
pub(crate) type Digest = [u8; 32];

pub(crate) fn digest(bytes: &[u8]) -> Digest {
    *blake3::hash(bytes).as_bytes()
}

/// The hash of several byte strings, each with its length first, so that no two lists of them
/// give the same input.
fn digest_of<'part>(parts: impl IntoIterator<Item = &'part [u8]>) -> Digest {
    let hasher = parts
        .into_iter()
        .fold(blake3::Hasher::new(), |hasher, part| {
            let mut hasher = hasher;
            hasher.update(&(part.len() as u64).to_le_bytes());
            hasher.update(part);
            hasher
        });
    *hasher.finalize().as_bytes()
}

/// The hash of several texts.
fn digest_of_texts(texts: &[&str]) -> Digest {
    digest_of(texts.iter().map(|text| text.as_bytes()))
}

/// What importers need from a compiled module.
#[derive(Debug, Serialize, Deserialize)]
pub(crate) struct Interface {
    /// The exports, whose binding table the cache leaves out
    pub(crate) exports: Arc<ModuleExports>,
    /// The bindings the module makes at its top level, which the tables of its importers are
    /// made from
    pub(crate) bindings: Vec<ModuleBinding>,
    /// The modules its expansion imported, the starting scope first, which the program
    /// initializes before it
    pub(crate) imports: Vec<ModuleId>,
    /// What the module adds to the type environment
    pub(crate) types: TypeEnvironment,
    /// The type scheme of each field of the module's record
    pub(crate) record: OrdMap<Symbol, Scheme>,
    /// Warnings about the module, reported again whenever it is loaded
    pub(crate) warnings: Vec<Diagnostic>,
}

/// What importers can observe of an interface: all of it but its warnings, which only the
/// module itself reports.
#[derive(Serialize)]
struct Observable<'interface> {
    exports: &'interface ModuleExports,
    bindings: &'interface [ModuleBinding],
    imports: &'interface [ModuleId],
    types: TypeEnvironment,
    record: OrdMap<Symbol, Scheme>,
}

impl Interface {
    /// The hash of what importers can observe of the interface, which their keys record, or
    /// `None` when it cannot be encoded.  Positions are left out, so text that only moved, as
    /// around a comment or a function body of another length, does not change it, and type
    /// schemes are canonical, so a renumbering of their variables does not either.  The hashes
    /// of the interfaces the module was compiled against come with it, since the tables of
    /// its importers hold their bindings and its own bindings hold their exports.
    fn observable(&self, dependencies: &[Dependency]) -> Option<Digest> {
        let observable = Observable {
            exports: &self.exports,
            bindings: &self.bindings,
            imports: &self.imports,
            types: self.types.canonical(),
            record: self
                .record
                .iter()
                .map(|(name, scheme)| (name.clone(), scheme.canonical()))
                .collect(),
        };
        let bytes = encode_without_positions(|| postcard::to_allocvec(&observable)).ok()?;
        Some(digest_of(std::iter::once(bytes.as_slice()).chain(
            dependencies.iter().flat_map(|dependency| {
                [
                    dependency.module.as_bytes(),
                    dependency.interface.as_slice(),
                ]
            }),
        )))
    }
}

/// A module's resolved terms, which the evaluator runs and native code is lowered from.
#[derive(Debug, Serialize, Deserialize)]
pub(crate) struct Code {
    pub(crate) groups: Arc<[Group]>,
    pub(crate) body: Term,
}

impl Code {
    pub(crate) fn of(resolved: &ResolvedModule) -> Self {
        Self {
            groups: resolved.groups.clone(),
            body: resolved.body.clone(),
        }
    }
}

/// One module a cached module was compiled against, and the observable hash of its interface
/// then.
#[derive(Clone, Debug, PartialEq, Eq, Serialize, Deserialize)]
pub(crate) struct Dependency {
    /// The path the module's expansion asked for, or `None` for a module of its starting
    /// scope
    pub(crate) path: Option<String>,
    pub(crate) module: ModuleId,
    pub(crate) interface: Digest,
}

/// A module whose macros a cached module's expansion ran, and the hash of the code those
/// macros could run then: the module's own and that of every module it imports.
#[derive(Clone, Debug, PartialEq, Eq, Serialize, Deserialize)]
pub(crate) struct MacroDependency {
    pub(crate) module: ModuleId,
    pub(crate) code: Digest,
}

/// What a cached module is valid for.  The module is loaded from the cache only when its
/// source, the manifest settings that affect it, the interface of every module it was compiled
/// against and the code of every macro it ran are what they were.
#[derive(Clone, Debug, PartialEq, Eq, Serialize, Deserialize)]
pub(crate) struct Key {
    /// The hash of the module's identifier, the path diagnostics show and its text
    pub(crate) source: Digest,
    pub(crate) settings: Digest,
    pub(crate) dependencies: Vec<Dependency>,
    pub(crate) macros: Vec<MacroDependency>,
}

/// A source file that encoded spans name by position: its path and the hash of its text.
#[derive(Debug, Serialize, Deserialize)]
struct SourceEntry {
    path: String,
    text: Digest,
}

/// A value encoded with the table of source files its spans refer to.
#[derive(Debug, Serialize, Deserialize)]
struct Encoded {
    sources: Vec<SourceEntry>,
    body: Vec<u8>,
}

/// The contents of an interface file after its header.
#[derive(Debug, Serialize, Deserialize)]
pub(crate) struct InterfaceFile {
    pub(crate) key: Key,
    /// The hashes the module is known by
    pub(crate) digests: Digests,
    interface: Encoded,
}

/// The hashes a compiled module is known by: what its importers can observe of its interface,
/// which their keys record, and its code file, which ties the code file to the interface and
/// names the code that its macros run.
#[derive(Clone, Copy, Debug, PartialEq, Eq, Serialize, Deserialize)]
pub(crate) struct Digests {
    pub(crate) observable: Digest,
    pub(crate) code: Digest,
}

/// The two kinds of cached file.
#[derive(Clone, Copy)]
enum Kind {
    Interface,
    Code,
}

impl Kind {
    fn header(self) -> String {
        let tag = match self {
            Kind::Interface => "mlisp-interface",
            Kind::Code => "mlisp-code",
        };
        format!("{tag} {FORMAT_VERSION} {COMPILER}\n")
    }
}

/// A file's bytes: the header, the hash of the payload, and the payload.
fn framed(kind: Kind, payload: &[u8]) -> Vec<u8> {
    kind.header()
        .into_bytes()
        .into_iter()
        .chain(digest(payload))
        .chain(payload.iter().copied())
        .collect()
}

/// The payload of a file whose header is this compiler's and whose hash matches, or `None`
/// for a file written by another compiler, truncated or damaged.
fn payload(kind: Kind, bytes: &[u8]) -> Option<&[u8]> {
    let rest = bytes.strip_prefix(kind.header().as_bytes())?;
    let (hash, payload) = rest.split_at_checked(32)?;
    (digest(payload) == hash).then_some(payload)
}

fn decode<T: DeserializeOwned>(bytes: &[u8]) -> Option<T> {
    postcard::from_bytes(bytes).ok()
}

/// A value encoded with its table of source files.
fn encoded<T: Serialize>(value: &T) -> Option<Encoded> {
    let (body, sources) = encode_with_sources(|| postcard::to_allocvec(value));
    Some(Encoded {
        sources: sources
            .iter()
            .map(|source| SourceEntry {
                path: source.path().to_owned(),
                text: digest(source.text().as_bytes()),
            })
            .collect(),
        body: body.ok()?,
    })
}

/// The files the session has read, which decoded spans refer to.
pub(crate) trait ReadSources {
    /// The file read at a path whose text has this hash.
    fn source(&self, path: &str, text: &Digest) -> Option<Arc<SourceFile>>;
}

impl Encoded {
    fn decode<T: DeserializeOwned>(&self, sources: &dyn ReadSources) -> Option<T> {
        let files = self
            .sources
            .iter()
            .map(|entry| sources.source(&entry.path, &entry.text))
            .collect::<Option<Vec<_>>>()?;
        decode_with_sources(&files, || decode(&self.body))
    }
}

/// A module's interface and code files, encoded, with the hashes the module is known by.
pub(crate) struct Written {
    pub(crate) interface: Vec<u8>,
    pub(crate) code: Vec<u8>,
    pub(crate) digests: Digests,
}

/// Encodes a module's two files, or gives `None` when a value cannot be encoded.
pub(crate) fn write(key: Key, interface: &Interface, code: &Code) -> Option<Written> {
    let code = framed(Kind::Code, &postcard::to_allocvec(&encoded(code)?).ok()?);
    let digests = Digests {
        observable: interface.observable(&key.dependencies)?,
        code: digest(&code),
    };
    let file = InterfaceFile {
        key,
        digests,
        interface: encoded(interface)?,
    };
    Some(Written {
        interface: framed(Kind::Interface, &postcard::to_allocvec(&file).ok()?),
        code,
        digests,
    })
}

/// The interface file in these bytes with its key, before anything that needs the files of
/// other modules is decoded.
pub(crate) fn read_interface(bytes: &[u8]) -> Option<InterfaceFile> {
    decode(payload(Kind::Interface, bytes)?)
}

impl InterfaceFile {
    /// The interface and the code in the code file's bytes, which must be the code this
    /// interface was written with.
    pub(crate) fn contents(
        &self,
        code: &[u8],
        sources: &dyn ReadSources,
    ) -> Option<(Interface, Code)> {
        (digest(code) == self.digests.code).then_some(())?;
        let code: Encoded = decode(payload(Kind::Code, code)?)?;
        Some((self.interface.decode(sources)?, code.decode(sources)?))
    }
}

/// The two files of a module whose cached files are named by `place`, such as
/// `build/source/score`.
pub(crate) fn files(place: &Path) -> (PathBuf, PathBuf) {
    (
        crate::native::extended(place, "interface"),
        crate::native::extended(place, "code"),
    )
}

/// What a session tracks for its cache.
#[derive(Default)]
pub(crate) struct CacheState {
    /// Modules compiled from source whatever the cache holds: the files a command names
    pub(crate) from_source: HashSet<ModuleId>,
    /// The imports each module's expansion asked for, by path, in order
    pub(crate) loads: HashMap<ModuleId, Vec<(String, ModuleId)>>,
    /// The modules whose macros each module's expansion ran, in the order it first ran one
    pub(crate) macros: HashMap<ModuleId, Vec<ModuleId>>,
    /// Every source file read so far, by the path diagnostics show, with the hash of its
    /// text, which spans read back from the cache refer to
    pub(crate) sources: HashMap<String, (Digest, Arc<SourceFile>)>,
    /// The files of every module compiled from source, for the command-line tool to write
    pub(crate) written: Vec<CacheFile>,
    pub(crate) report: CacheReport,
}

/// A module's interface and code read back from the cache, and the hashes it is known by.
pub(crate) struct Cached {
    interface: Interface,
    code: Code,
    digests: Digests,
}

impl Session<'_> {
    /// A module compiled from source, with its cache files kept for writing when the session
    /// keeps a cache.
    pub(crate) fn compile_and_keep(
        &self,
        id: &ModuleId,
        source: Arc<SourceFile>,
        starting: &Starting,
    ) -> Loaded {
        {
            let mut caching = self.caching();
            caching.loads.remove(id);
            caching.macros.remove(id);
        }
        let Compilation {
            compiled,
            interface,
            code,
        } = self.compile(id.clone(), source.clone(), starting)?;
        let digests = self.cache.and_then(|_| {
            let key = self.key(id, &source, starting)?;
            let written = write(key, &interface, &code)?;
            let (interface_file, code_file) = files(&self.cache_place(id));
            self.caching().written.extend([
                CacheFile {
                    path: interface_file,
                    bytes: written.interface,
                },
                CacheFile {
                    path: code_file,
                    bytes: written.code,
                },
            ]);
            Some(written.digests)
        });
        self.caching().report.compiled.push(id.clone());
        self.loaded_module(interface, code, digests, Some(compiled))
    }

    /// A module's interface and code from the cache, when its files there decode and its key
    /// matches the module's source, the manifest, the interfaces of the modules it was
    /// compiled against and the code of the macros it ran.  Checking the key loads those
    /// modules first, from the cache or from source, so the files that the cached spans refer
    /// to have all been read.
    pub(crate) fn cached(
        &self,
        cache: &dyn Cache,
        id: &ModuleId,
        source: &SourceFile,
        starting: &Starting,
    ) -> Option<Cached> {
        let (interface_file, code_file) = files(&self.cache_place(id));
        let file = read_interface(&cache.read(&interface_file)?)?;
        let fresh = file.key.source == source_digest(id, source)
            && file.key.settings == self.settings_digest()
            && self.dependencies_match(id, starting, &file.key.dependencies)
            && self.macros_match(&file.key.macros);
        fresh.then_some(())?;
        let (interface, code) = file.contents(&cache.read(&code_file)?, self)?;
        (interface.exports.id == *id).then_some(Cached {
            interface,
            code,
            digests: file.digests,
        })
    }

    /// Whether the modules a cached module was compiled against have the interfaces they had
    /// then.  The starting scope's modules are loaded already; each import is asked for again
    /// by the path the expansion asked for, so a path that now leads to another file does not
    /// match.
    fn dependencies_match(
        &self,
        id: &ModuleId,
        starting: &Starting,
        recorded: &[Dependency],
    ) -> bool {
        let starting_part = recorded
            .iter()
            .take_while(|dependency| dependency.path.is_none())
            .cloned()
            .collect::<Vec<_>>();
        self.starting_dependencies(starting).as_ref() == Some(&starting_part)
            && recorded.iter().skip(starting_part.len()).all(|dependency| {
                dependency.path.as_deref().is_some_and(|path| {
                    self.import(path, id, None).is_ok_and(|loaded| {
                        *loaded.id() == dependency.module
                            && loaded.observable == Some(dependency.interface)
                    })
                })
            })
    }

    /// Whether the macros a cached module ran could still run only the code they could run
    /// then.  Their modules are loaded already, since the modules the cached module was
    /// compiled against import them.
    fn macros_match(&self, recorded: &[MacroDependency]) -> bool {
        recorded.iter().all(|dependency| {
            self.done(&dependency.module)
                .is_some_and(|loaded| loaded.reachable_code == Some(dependency.code))
        })
    }

    /// The modules a starting scope is made of, with the observable hashes of their
    /// interfaces, or `None` when one has no hash.
    fn starting_dependencies(&self, starting: &Starting) -> Option<Vec<Dependency>> {
        starting_modules(starting)
            .into_iter()
            .map(|module| {
                Some(Dependency {
                    path: None,
                    interface: self.done(&module)?.observable?,
                    module,
                })
            })
            .collect()
    }

    /// The cache key of a module just compiled from source, or `None` when a module it was
    /// compiled against has no hash.
    fn key(&self, id: &ModuleId, source: &SourceFile, starting: &Starting) -> Option<Key> {
        let (loads, macros) = {
            let caching = self.caching();
            (
                caching.loads.get(id).cloned().unwrap_or_default(),
                caching.macros.get(id).cloned().unwrap_or_default(),
            )
        };
        let imports = loads
            .into_iter()
            .map(|(path, module)| {
                Some(Dependency {
                    path: Some(path),
                    interface: self.done(&module)?.observable?,
                    module,
                })
            })
            .collect::<Option<Vec<_>>>()?;
        let macros = macros
            .into_iter()
            .map(|module| {
                Some(MacroDependency {
                    code: self.done(&module)?.reachable_code?,
                    module,
                })
            })
            .collect::<Option<Vec<_>>>()?;
        Some(Key {
            source: source_digest(id, source),
            settings: self.settings_digest(),
            dependencies: self
                .starting_dependencies(starting)?
                .into_iter()
                .chain(imports)
                .collect(),
            macros,
        })
    }

    /// The module with this identifier, when it is done and compiled.
    pub(crate) fn done(&self, id: &ModuleId) -> Option<Arc<LoadedModule>> {
        lock(&self.modules).done(id).cloned()?.ok()
    }

    /// The hash of the manifest settings that can change what a module means: the prelude,
    /// the directories imports are found in, and the expansion limits.
    fn settings_digest(&self) -> Digest {
        digest_of_texts(&[
            &format!("{:?}", self.manifest.prelude),
            &format!("{:?}", self.manifest.source_directories),
            &format!("{:?}", self.manifest.expansion),
        ])
    }

    /// The place of a module's cached files under the `build` directory next to the
    /// manifest, without an extension.
    fn cache_place(&self, id: &ModuleId) -> PathBuf {
        self.root.join("build").join(self.native_place(id).1)
    }

    /// A module read back from the cache, added to the session as a module compiled from
    /// source would be: its types, data types and warnings are recorded and its code runs,
    /// which defines its macros' functions for its importers and links its code to the
    /// modules it imports by the variables their definitions are named by.
    pub(crate) fn install(&self, id: &ModuleId, cached: Cached) -> Loaded {
        let Cached {
            interface,
            code,
            digests,
        } = cached;
        {
            let mut environment = lock(&self.types);
            *environment = environment
                .union(&interface.types)
                .with_module(id.clone(), interface.record.clone());
        }
        self.evaluate(id, &code.groups, &code.body)?;
        let loaded = self.loaded_module(interface, code, Some(digests), None)?;
        {
            let mut universe = lock(&self.universe);
            *universe = universe.with_data(&module_data(&loaded.resolved()));
        }
        lock(&self.warnings).extend(loaded.interface.warnings.iter().cloned());
        self.caching().report.loaded.push(id.clone());
        Ok(loaded)
    }

    /// A module as its importers see it, compiled from source or read from the cache, which
    /// give it the same tables.  Its own table is made from its top-level bindings, and the
    /// table its importers resolve against from the own tables of the modules it imports, each
    /// once, and then its own.  The hash of the code its macros can run is its code file's
    /// with that of every module it imports.
    pub(crate) fn loaded_module(
        &self,
        interface: Interface,
        code: Code,
        digests: Option<Digests>,
        compiled: Option<Arc<CompiledModule>>,
    ) -> Loaded {
        let id = interface.exports.id.clone();
        let table = module_table(&interface.bindings, &|module| self.exports_by_id(module))
            .ok_or_else(|| {
                internal(format!(
                    "the module `{id}` opens a module whose exports are not known"
                ))
            })?;
        let included = interface
            .imports
            .iter()
            .try_fold(Vec::new(), |order, import| {
                self.initialization_order(import, order)
            })?;
        let (made, start) = made_beginning(&included);
        let bindings = included[made..]
            .iter()
            .fold(start, |bindings, loaded| bindings.union(&loaded.table))
            .union(&table);
        let reachable_code = digests.and_then(|digests| {
            let imported = included
                .iter()
                .map(|loaded| loaded.reachable_code)
                .collect::<Option<Vec<_>>>()?;
            Some(digest_of(
                std::iter::once(digests.code.as_slice())
                    .chain(imported.iter().map(|code| code.as_slice())),
            ))
        });
        let exports = Arc::new(ModuleExports {
            bindings,
            ..(*interface.exports).clone()
        });
        Ok(Arc::new(LoadedModule {
            interface: Interface {
                exports,
                ..interface
            },
            code,
            table,
            observable: digests.map(|digests| digests.observable),
            reachable_code,
            included: included.iter().map(|loaded| loaded.id().clone()).collect(),
            compiled,
        }))
    }
}

/// The longest beginning of a module's included modules whose own tables some module has
/// joined already, as the number of modules it covers and the joined table.  The table its
/// importers resolve against is the own tables of its included modules joined in order, and
/// then its own, so a module whose included modules and itself begin the list has joined that
/// beginning in its importers' table.  Starting from that table, a module that imports the
/// module before it in a chain joins one table and its own, instead of one table for every
/// module below it.
pub(crate) fn made_beginning(included: &[Arc<LoadedModule>]) -> (usize, BindingTable) {
    (1..=included.len())
        .rev()
        .find_map(|length| {
            let (last, before) = included[..length]
                .split_last()
                .expect("the beginning is not empty");
            let begins = last.included.len() == before.len()
                && last
                    .included
                    .iter()
                    .zip(before)
                    .all(|(id, loaded)| id == loaded.id());
            begins.then(|| (length, last.exports().bindings.clone()))
        })
        .unwrap_or_default()
}

impl ReadSources for Session<'_> {
    fn source(&self, path: &str, text: &Digest) -> Option<Arc<SourceFile>> {
        self.caching()
            .sources
            .get(path)
            .filter(|(read, _)| read == text)
            .map(|(_, source)| source.clone())
    }
}

/// The hash that ties a cached module to its source: its identifier, the path diagnostics
/// show, and its text.
fn source_digest(id: &ModuleId, source: &SourceFile) -> Digest {
    digest_of_texts(&[id, source.path(), source.text()])
}

/// The modules a starting scope is made of: none for the kernel's, the parts of a combined
/// scope, or the prelude module.
fn starting_modules(starting: &Starting) -> Vec<ModuleId> {
    match starting {
        Starting::Kernel => Vec::new(),
        Starting::Prelude(exports) => combined_parts(&exports.id).map_or_else(
            || vec![exports.id.clone()],
            |parts| parts.iter().copied().map(Symbol::from).collect(),
        ),
    }
}
