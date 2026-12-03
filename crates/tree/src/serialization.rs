// SPDX-FileCopyrightText: 2026 Yiyu Zhou <yiyu@yiyuzhou.io>
//
// SPDX-License-Identifier: GPL-3.0-or-later

//! Serialization helpers for the cache of compiled modules, which every crate whose data an
//! interface holds uses in `#[serde(with = ...)]` attributes.  Equal modules must encode to
//! equal bytes, since an importer's cache key holds the hash of each interface it read, so
//! hash maps, whose iteration order depends on their hasher, encode their entries sorted.

use std::{hash::Hash, sync::Arc};

use imbl::HashMap;
use malachite::Integer;
use serde::{Deserialize, Deserializer, Serialize, Serializer, de};

/// A persistent hash map encoded as its entries in key order.
pub mod sorted_map {
    use super::*;

    pub fn serialize<K, V, S>(map: &HashMap<K, V>, serializer: S) -> Result<S::Ok, S::Error>
    where
        K: Serialize + Ord + Hash + Eq + Clone,
        V: Serialize + Clone,
        S: Serializer,
    {
        let entries = map.iter().collect::<Vec<_>>();
        let mut sorted = entries;
        sorted.sort_by_key(|(key, _)| *key);
        serializer.collect_seq(sorted)
    }

    pub fn deserialize<'de, K, V, D>(deserializer: D) -> Result<HashMap<K, V>, D::Error>
    where
        K: Deserialize<'de> + Hash + Eq + Clone,
        V: Deserialize<'de> + Clone,
        D: Deserializer<'de>,
    {
        Vec::<(K, V)>::deserialize(deserializer).map(|entries| entries.into_iter().collect())
    }
}

/// An arbitrary-precision integer encoded as its decimal digits.
pub mod integer {
    use super::*;

    pub fn serialize<S: Serializer>(
        value: &Arc<Integer>,
        serializer: S,
    ) -> Result<S::Ok, S::Error> {
        serializer.serialize_str(&value.to_string())
    }

    pub fn deserialize<'de, D: Deserializer<'de>>(
        deserializer: D,
    ) -> Result<Arc<Integer>, D::Error> {
        let digits = String::deserialize(deserializer)?;
        digits
            .parse::<Integer>()
            .map(Arc::new)
            .map_err(|_| de::Error::custom("an integer is not written in decimal digits"))
    }
}
