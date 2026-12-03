#!/usr/bin/env bash
# SPDX-FileCopyrightText: 2026 Yiyu Zhou <yiyu@yiyuzhou.io>
#
# SPDX-License-Identifier: GPL-3.0-or-later

# Writes the seed corpus of every fuzz target into fuzz/corpus/<target>: each program under
# tests/ and library/, and each haskell and scheme block of the documents under doc/, one file
# each.  The fuzzers add what they find to the same directories, which git ignores.

set -euo pipefail

root=$(cd "$(dirname "${BASH_SOURCE[0]}")/.." && pwd)
seeds=$(mktemp -d)
trap 'rm -rf "$seeds"' EXIT

# Programs, named after their paths
find "$root/tests" "$root/library" -name '*.mlisp' -print0 |
  while IFS= read -r -d '' program; do
    relative=${program#"$root"/}
    cp "$program" "$seeds/${relative//\//-}"
  done

# Code blocks of the documents, without the indentation of their fence
for document in "$root"/doc/*.md; do
  name=$(basename "$document" .md)
  awk -v directory="$seeds" -v name="$name" '
    !inside && match($0, /^ *```(haskell|scheme) *$/) {
      inside = 1
      count += 1
      indentation = index($0, "`") - 1
      file = sprintf("%s/doc-%s-%03d.mlisp", directory, name, count)
      printf "" > file
      next
    }
    inside && $0 ~ /^ *``` *$/ {
      inside = 0
      close(file)
      next
    }
    inside { print substr($0, indentation + 1) > file }
  ' "$document"
done

for target in "$root"/fuzz/fuzz_targets/*.rs; do
  corpus="$root/fuzz/corpus/$(basename "$target" .rs)"
  mkdir -p "$corpus"
  cp "$seeds"/* "$corpus/"
done

echo "$(find "$seeds" -type f | wc -l) seeds in each corpus under $root/fuzz/corpus"
