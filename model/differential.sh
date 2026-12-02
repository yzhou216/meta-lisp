#!/usr/bin/env bash
# SPDX-FileCopyrightText: 2026 Yiyu Zhou <yiyu@yiyuzhou.io>
#
# SPDX-License-Identifier: GPL-3.0-or-later

# Differential testing of the model against the interpreter.  Each kernel program in the
# directory runs under `mlisp run` and, from what `mlisp expand` prints for it, in the model's
# evaluator.  The two must print the same value and exit with the same status, and an abort
# must give the same message.  `mlisp` and `model` must be on the path.

set -euo pipefail

directory=${1:?usage: differential.sh DIRECTORY}
work=$(mktemp -d)
trap 'rm -rf "$work"' EXIT
cd "$directory"

# The first line of a diagnostic, which names an abort's message
first_line() {
	head -n 1 "$1"
}

failures=0
for program in *.mlisp; do
	name=${program%.mlisp}
	mlisp expand "$program" >"$work/$name.kernel"
	interpreted=0
	mlisp run "$program" >"$work/$name.interpreted" 2>"$work/$name.interpreted.err" ||
		interpreted=$?
	modeled=0
	model "$work/$name.kernel" >"$work/$name.modeled" 2>"$work/$name.modeled.err" ||
		modeled=$?
	if [[ $interpreted != "$modeled" ]] ||
		! cmp -s "$work/$name.interpreted" "$work/$name.modeled" ||
		{ [[ $interpreted == 2 ]] &&
			[[ $(first_line "$work/$name.interpreted.err") != $(first_line "$work/$name.modeled.err") ]]; }; then
		failures=$((failures + 1))
		echo "$program: the interpreter and the model disagree"
		echo "  interpreter, status $interpreted: $(cat "$work/$name.interpreted")" \
			"$(first_line "$work/$name.interpreted.err")"
		echo "  model, status $modeled: $(cat "$work/$name.modeled")" \
			"$(first_line "$work/$name.modeled.err")"
	else
		echo "$program: agrees, status $interpreted"
	fi
done

if ((failures > 0)); then
	echo "$failures programs disagree"
	exit 1
fi
