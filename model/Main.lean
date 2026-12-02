/-
SPDX-FileCopyrightText: 2026 Yiyu Zhou <yiyu@yiyuzhou.io>

SPDX-License-Identifier: GPL-3.0-or-later
-/

import Model

/-!
The model's evaluator as a program.  It reads the kernel terms that `mlisp expand` prints for a
module, evaluates the module, and prints its `main` as `mlisp run` does, or the abort on
standard error with exit status 2.
-/

def main (arguments : List String) : IO UInt32 := do
  match arguments with
  | [path] =>
    let text ← IO.FS.readFile path
    match Model.Sexp.read text >>= Model.Syntax.module with
    | .error message =>
      IO.eprintln s!"error: {message}"
      pure 3
    | .ok module =>
      match Model.run module with
      | .ok value =>
        IO.println (Model.display value)
        pure 0
      | .error (.abort message) =>
        IO.eprintln s!"error: evaluation aborted: {message}"
        pure 2
      | .error (.stuck message) =>
        IO.eprintln s!"error: the model is stuck: {message}"
        pure 3
      | .error .outOfFuel =>
        IO.eprintln "error: the model ran out of fuel"
        pure 4
  | _ =>
    IO.eprintln "usage: model FILE, where FILE holds what `mlisp expand` prints for a module"
    pure 64
