// SPDX-FileCopyrightText: 2026 Yiyu Zhou <yiyu@yiyuzhou.io>
//
// SPDX-License-Identifier: GPL-3.0-or-later

//! The link-time symbols of a module's definitions, its record and its constructors.
//!
//! A symbol is built from the package, the module path and the name, joined by `.`, with every
//! character outside ASCII letters and digits written as `_`, its code point in lowercase
//! hexadecimal, and `_` again, so `foldLeft` in `standard/list` of the bundled library is
//! `metalisp.standard.list.foldLeft` and `_+_` is `_5f__2b__5f_`.  The escaped parts never hold
//! a `$`, so a `$` and a word after the name mark the symbols the compiler makes for a module or
//! a constructor: `metalisp.standard.list$module` holds the module's record, and
//! `metalisp.standard.prelude.Some$descriptor` describes a constructor.

use std::collections::BTreeSet;

use imbl::OrdMap;
use meta_lisp_kernel::{ConstructorId, ConstructorInfo, ModuleId, VariableId};
use meta_lisp_resolver::ResolvedModule;

/// The package of the library bundled with the compiler.
pub const BUNDLED_PACKAGE: &str = "metalisp";

/// A part of a symbol: ASCII letters and digits as they are, and every other character as `_`,
/// its code point in hexadecimal and `_`.
pub fn mangled(part: &str) -> String {
    part.chars()
        .map(|character| {
            if character.is_ascii_alphanumeric() {
                character.to_string()
            } else {
                format!("_{:x}_", u32::from(character))
            }
        })
        .collect()
}

/// Where a module sits among the program's packages: its package and its path in it, which
/// together name its symbols.
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct ModuleName {
    package: String,
    path: Vec<String>,
}

impl ModuleName {
    pub fn new(package: &str, path: impl IntoIterator<Item = impl Into<String>>) -> Self {
        Self {
            package: package.to_owned(),
            path: path.into_iter().map(Into::into).collect(),
        }
    }

    /// The part every symbol of the module starts with, such as `metalisp.standard.list`.
    pub fn prefix(&self) -> String {
        std::iter::once(&self.package)
            .chain(&self.path)
            .map(|part| mangled(part))
            .collect::<Vec<_>>()
            .join(".")
    }
}

/// The symbol of a kernel constructor's descriptor, which no module declares.
fn kernel_constructor(info: &ConstructorInfo) -> String {
    format!("{BUNDLED_PACKAGE}.kernel.{}", mangled(&info.name))
}

/// What other modules may see of a top-level definition.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum Linkage {
    /// Defined here, with a symbol that other modules link to
    External,
    /// Defined here and seen by no other module
    Internal,
    /// Defined by another module and declared here
    Imported,
}

/// The symbols of one module: its prefix, the symbol and linkage of each top-level definition,
/// and the symbol of each constructor its top level declares.
///
/// A definition that the module exports has external linkage, and so does every top-level
/// definition of a module that exports syntax rules or macros, since their expansions in an
/// importer may name definitions the module hides.  Any other definition is internal.  Names
/// that two top-level definitions or constructors share get `$2`, `$3` and so on after the
/// first, in the order the module defines them.
#[derive(Clone, Debug)]
pub struct ModuleSymbols {
    id: ModuleId,
    prefix: String,
    definitions: OrdMap<VariableId, (String, Linkage)>,
    constructors: OrdMap<ConstructorId, String>,
}

/// Symbols for names in the order they are defined, with `$2`, `$3` and so on after a name
/// that is already taken.
fn numbered<'name>(prefix: &str, names: impl IntoIterator<Item = &'name str>) -> Vec<String> {
    names
        .into_iter()
        .scan(OrdMap::<String, usize>::new(), |seen, name| {
            let base = format!("{prefix}.{}", mangled(name));
            let count = seen.get(&base).copied().unwrap_or(0) + 1;
            *seen = seen.update(base.clone(), count);
            Some(if count == 1 {
                base
            } else {
                format!("{base}${count}")
            })
        })
        .collect()
}

impl ModuleSymbols {
    /// The symbols of a module whose definitions are all internal until `exporting` or
    /// `sharing_hidden` says otherwise.
    pub fn new(module: &ResolvedModule, name: &ModuleName) -> Self {
        let prefix = name.prefix();
        let definitions = module
            .groups
            .iter()
            .flat_map(|group| group.functions.iter().chain(&group.values))
            .collect::<Vec<_>>();
        let definition_symbols = numbered(
            &prefix,
            definitions.iter().map(|definition| &*definition.name),
        );
        let constructors = module
            .groups
            .iter()
            .flat_map(|group| &group.data)
            .flat_map(|data| data.constructors.iter())
            .collect::<Vec<_>>();
        let constructor_symbols = numbered(
            &prefix,
            constructors
                .iter()
                .map(|constructor| &*constructor.info.name),
        );
        Self {
            id: module.id.clone(),
            prefix,
            definitions: definitions
                .iter()
                .zip(definition_symbols)
                .map(|(definition, symbol)| (definition.id, (symbol, Linkage::Internal)))
                .collect(),
            constructors: constructors
                .iter()
                .zip(constructor_symbols)
                .map(|(constructor, symbol)| (constructor.info.id, symbol))
                .collect(),
        }
    }

    /// These symbols with the definitions the module exports linked externally.
    pub fn exporting(self, exported: &BTreeSet<VariableId>) -> Self {
        Self {
            definitions: self
                .definitions
                .into_iter()
                .map(|(id, (symbol, linkage))| {
                    let linkage = if exported.contains(&id) {
                        Linkage::External
                    } else {
                        linkage
                    };
                    (id, (symbol, linkage))
                })
                .collect(),
            ..self
        }
    }

    /// These symbols with every definition linked externally when `shared` holds, as a module
    /// whose syntax rules or macros may expand to its hidden definitions needs.
    pub fn sharing_hidden(self, shared: bool) -> Self {
        if !shared {
            return self;
        }
        Self {
            definitions: self
                .definitions
                .into_iter()
                .map(|(id, (symbol, _))| (id, (symbol, Linkage::External)))
                .collect(),
            ..self
        }
    }

    pub fn id(&self) -> &ModuleId {
        &self.id
    }

    pub fn prefix(&self) -> &str {
        &self.prefix
    }

    /// The symbol of the global that holds the module's record.
    pub fn module_value(&self) -> String {
        format!("{}$module", self.prefix)
    }

    /// The symbol and linkage of a top-level definition of this module.
    pub fn definition(&self, id: VariableId) -> Option<&(String, Linkage)> {
        self.definitions.get(&id)
    }

    /// The symbol of a constructor that this module's top level declares.
    pub fn constructor(&self, id: ConstructorId) -> Option<&String> {
        self.constructors.get(&id)
    }

    /// The symbol that a constructor used by this module names its descriptor by, before its
    /// `$descriptor`: the kernel's own for a kernel constructor, the declaring module's for one
    /// declared at the top level of this module or of a module among `earlier`, and otherwise
    /// one of this module with the constructor's identity after it, since only the module that
    /// declares a type in a block can name its constructors.
    pub fn descriptor(&self, info: &ConstructorInfo, earlier: &[&ModuleSymbols]) -> String {
        match info.id {
            ConstructorId::Kernel(_) => kernel_constructor(info),
            ConstructorId::Declared(identity) => std::iter::once(self)
                .chain(earlier.iter().copied())
                .find_map(|symbols| symbols.constructor(info.id).cloned())
                .unwrap_or_else(|| format!("{}.{}${identity:x}", self.prefix, mangled(&info.name))),
        }
    }
}

#[cfg(test)]
mod tests {
    use super::*;

    #[test]
    fn symbols_spell_other_characters_as_code_points() {
        assert_eq!(
            format!(
                "{}.{}",
                ModuleName::new(BUNDLED_PACKAGE, ["standard", "list"]).prefix(),
                mangled("foldLeft")
            ),
            "metalisp.standard.list.foldLeft"
        );
        assert_eq!(mangled("_+_"), "_5f__2b__5f_");
        assert_eq!(mangled("≤"), "_2264_");
        assert_eq!(
            ModuleName::new("my-game", ["source", "score"]).prefix(),
            "my_2d_game.source.score"
        );
    }

    #[test]
    fn repeated_names_are_numbered() {
        assert_eq!(
            numbered("p", ["a", "b", "a", "a"]),
            ["p.a", "p.b", "p.a$2", "p.a$3"]
        );
    }
}
