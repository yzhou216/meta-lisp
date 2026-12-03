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
      sourceDateEpoch,
      ...
    }:
    let
      # Sources that the build reads, so that edits to the flake change
      # nothing that it builds from.  The design documents are among them
      # because a test compiles their examples, so an edit to them builds and
      # tests the package again.
      src = lib.fileset.toSource {
        root = ../.;
        fileset = lib.fileset.unions [
          ../.cargo
          ../Cargo.toml
          ../Cargo.lock
          ../crates
          ../doc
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
        # scdoc renders mlisp.toml(5), which a build without it leaves out
        nativeBuildInputs = [
          pkgs.makeWrapper
          pkgs.scdoc
        ];
        nativeCheckInputs = [ pkgs.clang ];
        # The manual pages give the date of the latest commit, which rebuilds
        # the package with each commit
        env.SOURCE_DATE_EPOCH = sourceDateEpoch;
        # mlisp build finds the runtime library in the lib directory beside
        # bin, and compiles with this clang unless MLISP_CLANG names another.
        # The build laid out the manual pages and the completions in
        # target/share, as the share directory of a prefix holds them.
        postInstall = ''
          mkdir -p "$out/lib" "$out/share"
          find target -name libmeta_lisp_runtime.a -path '*/release/*' \
            -not -path '*/deps/*' -exec cp {} "$out/lib/" \; -quit
          test -f "$out/lib/libmeta_lisp_runtime.a"
          cp -r target/share/. "$out/share"
          test -f "$out/share/man/man1/mlisp.1"
          test -f "$out/share/man/man5/mlisp.toml.5"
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
      # Lints of every crate and target, denied so that a warning fails, without
      # the date of the latest commit, which nothing that they check gives
      clippy = mlisp.overrideAttrs (old: {
        pname = "mlisp-clippy";
        env = removeAttrs old.env [ "SOURCE_DATE_EPOCH" ];
        buildPhase = ''
          runHook preBuild
          cargo clippy --offline --workspace --all-targets -- --deny warnings
          runHook postBuild
        '';
        doCheck = false;
        installPhase = ''
          touch "$out"
        '';
      });
    in
    {
      _module.args = { inherit clippy; };
      packages = {
        default = mlisp;
        inherit mlisp;
      };
    };
}
