#!/usr/bin/env bash
# SPDX-FileCopyrightText: 2026 Yiyu Zhou <yiyu@yiyuzhou.io>
#
# SPDX-License-Identifier: GPL-3.0-or-later

# Certificate checking.  Every module under `tests/` and `library/` in the repository is
# printed by `mlisp expand --typed` as explicitly typed kernel terms, and the model type checks
# them.  A module that the model finds ill typed fails the check.  A module that `mlisp`
# rejects, as the corpus's error tests are meant to be, and a module that uses something
# outside the model's typed core, are not checked; the outcome of each such module must match
# its line in the expected file, so a change in what is checked shows up in review.  A library
# module is printed from the copy bundled into `mlisp`, by its name.  `mlisp` and `model` must
# be on the path.

set -euo pipefail

root=${1:?usage: certificates.sh REPOSITORY EXPECTED}
expected=${2:?usage: certificates.sh REPOSITORY EXPECTED}
expected=$(realpath "$expected")
work=$(mktemp -d)
trap 'rm -rf "$work"' EXIT
cd "$root"

failures=0
checked=0
: >"$work/outcomes"
while IFS= read -r module; do
	certificate="$work/certificate"
	case $module in
	library/*)
		name=${module#library/}
		printed=0
		mlisp expand --typed --library "${name%.mlisp}" >"$certificate" 2>"$work/mlisp.err" ||
			printed=$?
		;;
	*)
		printed=0
		mlisp expand --typed "$module" >"$certificate" 2>"$work/mlisp.err" || printed=$?
		;;
	esac
	if ((printed != 0)); then
		echo "$module: rejected by mlisp" >>"$work/outcomes"
		echo "$module: rejected by mlisp: $(head -n 1 "$work/mlisp.err")"
		continue
	fi
	status=0
	model --typed "$certificate" >"$work/model.out" 2>"$work/model.err" || status=$?
	case $status in
	0)
		checked=$((checked + 1))
		echo "$module: checked"
		;;
	5)
		echo "$module: $(head -n 1 "$work/model.out")" >>"$work/outcomes"
		echo "$module: $(head -n 1 "$work/model.out")"
		;;
	*)
		failures=$((failures + 1))
		echo "$module: FAILED, status $status: $(head -n 1 "$work/model.err")"
		;;
	esac
done < <(find tests library -name '*.mlisp' | LC_ALL=C sort)

echo "$checked modules checked"
if ((failures > 0)); then
	echo "$failures modules have certificates that do not check"
	exit 1
fi
{ grep -v -e '^#' -e '^$' "$expected" || true; } | LC_ALL=C sort >"$work/expected"
LC_ALL=C sort "$work/outcomes" >"$work/found"
if ! diff -u "$work/expected" "$work/found"; then
	echo "the modules that are not checked differ from $expected; update it with the lines above"
	exit 1
fi
