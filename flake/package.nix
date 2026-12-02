# SPDX-FileCopyrightText: 2026 Yiyu Zhou <yiyu@yiyuzhou.io>
#
# SPDX-License-Identifier: GPL-3.0-or-later

{
  perSystem =
    {
      lib,
      pkgs,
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
        # The tool, and the runtime library that native programs link against
        cargoBuildFlags = [
          "--package"
          "meta-lisp-command-line"
          "--package"
          "meta-lisp-runtime"
        ];
        # Tests of every crate in the workspace, run in parallel by cargo; the
        # native tests compile programs with clang
        cargoTestFlags = [ "--workspace" ];
        nativeBuildInputs = [ pkgs.makeWrapper ];
        nativeCheckInputs = [ pkgs.clang ];
        # mlisp build finds the runtime library in the lib directory beside
        # bin, and compiles with this clang unless MLISP_CLANG names another
        postInstall = ''
          mkdir -p "$out/lib"
          find target -name libmeta_lisp_runtime.a -path '*/release/*' \
            -not -path '*/deps/*' -exec cp {} "$out/lib/" \; -quit
          test -f "$out/lib/libmeta_lisp_runtime.a"
          wrapProgram "$out/bin/mlisp" --set-default MLISP_CLANG ${pkgs.clang}/bin/clang
        '';
        meta = {
          description = "Compiler and interpreter for Meta Lisp";
          # The tool, and the library it embeds
          license = with lib.licenses; [
            gpl3Plus
            lgpl3Plus
          ];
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
