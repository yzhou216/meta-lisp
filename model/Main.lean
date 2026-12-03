/-
SPDX-FileCopyrightText: 2026 Yiyu Zhou <yiyu@yiyuzhou.io>

SPDX-License-Identifier: GPL-3.0-or-later
-/

import Model

/-!
The model as a program.  Given a file of the kernel terms that `mlisp expand` prints for a
module, it evaluates the module and prints its `main` as `mlisp run` does, or the abort on
standard error with exit status 2.

With `--typed`, the file holds the explicitly typed terms that `mlisp expand --typed` prints,
and the model type checks them.  It prints `checked`, with exit status 0; `skipped` and the
reason when the module uses something outside the typed core, with exit status 5; or the
failure on standard error, with exit status 1.
-/

/-- Type checks the certificate in a file. -/
def checkCertificate (path : String) : IO UInt32 := do
  let text ← IO.FS.readFile path
  match Model.Typed.Certificate.check text with
  | .checked _ =>
    IO.println "checked"
    pure 0
  | .skipped reason =>
    IO.println s!"skipped: {reason}"
    pure 5
  | .failed message =>
    IO.eprintln s!"error: the certificate does not check: {message}"
    pure 1
  | .malformed message =>
    IO.eprintln s!"error: the certificate cannot be read: {message}"
    pure 3

def main (arguments : List String) : IO UInt32 := do
  match arguments with
  | ["--typed", path] => checkCertificate path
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
    IO.eprintln "usage: model [--typed] FILE, where FILE holds what `mlisp expand` prints for a module, or with --typed what `mlisp expand --typed` prints"
    pure 64
