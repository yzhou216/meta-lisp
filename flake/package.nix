# SPDX-FileCopyrightText: 2026 Yiyu Zhou <yiyu@yiyuzhou.io>
#
# SPDX-License-Identifier: GPL-3.0-or-later

{
  perSystem =
    {
      lib,
      rustPlatform,
      workspace,
      ...
    }:
    let
      # Sources that the build reads, so that edits to the documents or the
      # flake rebuild nothing
      src = lib.fileset.toSource {
        root = ../.;
        fileset = lib.fileset.unions [
          ../Cargo.toml
          ../Cargo.lock
          ../crates
          ../library
          (lib.fileset.maybeMissing ../tests)
        ];
      };
      mlisp = rustPlatform.buildRustPackage {
        pname = "mlisp";
        inherit (workspace) version;
        inherit src;
        cargoLock.lockFile = ../Cargo.lock;
        cargoBuildFlags = [
          "--package"
          "meta-lisp-command-line"
        ];
        # Tests of every crate in the workspace, run in parallel by cargo
        cargoTestFlags = [ "--workspace" ];
        meta = {
          description = "Compiler and interpreter for Meta Lisp";
          license = lib.licenses.gpl3Plus;
          mainProgram = "mlisp";
        };
      };
      # Lints of every crate and target, denied so that a warning fails
      clippy = mlisp.overrideAttrs {
        pname = "mlisp-clippy";
        buildPhase = ''
          runHook preBuild
          cargo clippy --offline --workspace --all-targets -- --deny warnings
          runHook postBuild
        '';
        doCheck = false;
        installPhase = ''
          touch "$out"
        '';
      };
    in
    {
      _module.args = { inherit clippy; };
      packages = {
        default = mlisp;
        inherit mlisp;
      };
    };
}
