#!/usr/bin/env bash
# SPDX-FileCopyrightText: 2026 Yiyu Zhou <yiyu@yiyuzhou.io>
#
# SPDX-License-Identifier: GPL-3.0-or-later

# Differential testing of the model against the interpreter and native code.  Each kernel
# program in the directory runs under `mlisp run`, as the executable `mlisp build` makes of it,
# and, from what `mlisp expand` prints for it, in the model's evaluator.  All three must print
# the same value and exit with the same status, and an abort must give the same message.  A
# program that the optional list of skipped programs names, as `name.mlisp: reason`, is not run
# in the model, and the interpreter and native code must still agree on it; every program the
# list names must exist, so the list stays current.  `mlisp` and `model` must be on the path,
# and `mlisp build` must find clang and the runtime.

set -euo pipefail

directory=${1:?usage: differential.sh DIRECTORY [SKIPPED]}
skipped=$(realpath "${2:-/dev/null}")
work=$(mktemp -d)
trap 'rm -rf "$work"' EXIT
# Copy of the programs, since building writes caches next to the manifest
cp -r "$directory" "$work/programs"
chmod -R u+w "$work/programs"
cd "$work/programs"

# The message of an abort in what a run printed on standard error: the first line that holds
# `evaluation aborted:`, from those words on, without trailing spaces, which a drawn diagnostic
# leaves out.  `mlisp run` prints it at the head of a diagnostic, and native code and the model
# print it as a line of its own.  Nothing for a run that did not abort.
abort_message() {
	{ grep -m 1 -o 'evaluation aborted: .*' "$1" || true; } | sed 's/[[:space:]]*$//'
}

# Runs a command, recording its output, its abort message and its status under the given prefix
record() {
	local prefix=$1
	shift
	local status=0
	"$@" >"$prefix.out" 2>"$prefix.err" || status=$?
	echo "$status" >"$prefix.status"
	abort_message "$prefix.err" >"$prefix.message"
}

# Whether two recorded runs agree: the same status and output, and the same message on an abort
agree() {
	cmp -s "$1.status" "$2.status" && cmp -s "$1.out" "$2.out" &&
		{ [[ $(cat "$1.status") != 2 ]] || cmp -s "$1.message" "$2.message"; }
}

# One line describing a recorded run
describe() {
	echo "  $2, status $(cat "$1.status"): $(cat "$1.out") $(cat "$1.message")"
}

# The reason the model does not run a program, or nothing when it does
skip_reason() {
	{ grep -v -e '^#' -e '^$' "$skipped" || true; } | sed -n "s/^${1//./\\.}: //p"
}

failures=0
while IFS= read -r listed; do
	if [[ ! -f $listed ]]; then
		failures=$((failures + 1))
		echo "$listed: listed as skipped, but there is no such program"
	fi
done < <({ grep -v -e '^#' -e '^$' "$skipped" || true; } | sed 's/:.*//')

for program in *.mlisp; do
	name=${program%.mlisp}
	base=$work/$name
	mlisp expand "$program" >"$base.kernel"
	record "$base.interpreted" mlisp run "$program"
	if [[ -z $(skip_reason "$program") ]]; then
		record "$base.modeled" model "$base.kernel"
	else
		echo 0 >"$base.modeled.status"
		: >"$base.modeled.out"
		: >"$base.modeled.message"
	fi
	if mlisp build "$program" -o "$base.executable" 2>"$base.build.err"; then
		record "$base.native" "$base.executable"
	else
		echo 1 >"$base.native.status"
		: >"$base.native.out"
		grep -m 1 -o 'error: .*' "$base.build.err" >"$base.native.message" || true
	fi
	reason=$(skip_reason "$program")
	if [[ -n $reason ]] && agree "$base.interpreted" "$base.native"; then
		echo "$program: the interpreter and native code agree, status $(cat "$base.interpreted.status"); the model does not run it: $reason"
	elif [[ -z $reason ]] && agree "$base.interpreted" "$base.modeled" &&
		agree "$base.interpreted" "$base.native"; then
		echo "$program: agrees, status $(cat "$base.interpreted.status")"
	else
		failures=$((failures + 1))
		echo "$program: the interpreter, the model and native code disagree"
		describe "$base.interpreted" interpreter
		describe "$base.modeled" model
		describe "$base.native" "native code"
	fi
done

if ((failures > 0)); then
	echo "$failures programs disagree"
	exit 1
fi
