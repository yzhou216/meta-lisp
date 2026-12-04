# SPDX-FileCopyrightText: 2026 Yiyu Zhou <yiyu@yiyuzhou.io>
#
# SPDX-License-Identifier: GPL-3.0-or-later

# The kernel model in Lean, its differential check against the interpreter and native code on
# the programs under tests/kernel and on generated ones, and certificate checking of every module
# under tests/ and library/
{
  perSystem =
    {
      config,
      lib,
      pkgs,
      rustPlatform,
      workspace,
      ...
    }:
    let
      model = pkgs.stdenv.mkDerivation {
        pname = "meta-lisp-model";
        version = "0.1.0";
        src = lib.fileset.toSource {
          root = ../model;
          fileset = lib.fileset.unions [
            ../model/lakefile.toml
            ../model/lake-manifest.json
            ../model/lean-toolchain
            ../model/Main.lean
            ../model/Model.lean
            ../model/Model
          ];
        };
        nativeBuildInputs = [ pkgs.lean4 ];
        buildPhase = ''
          runHook preBuild
          export HOME="$TMPDIR"
          lake build
          runHook postBuild
        '';
        installPhase = ''
          runHook preInstall
          install -D .lake/build/bin/model "$out/bin/model"
          runHook postInstall
        '';
        meta = {
          description = "Executable model of the Meta Lisp kernel";
          license = lib.licenses.gpl3Plus;
          mainProgram = "model";
        };
      };
      # The writer of generated kernel programs, built alone, whose tests run with the workspace's
      # in the mlisp package
      generator = rustPlatform.buildRustPackage {
        pname = "meta-lisp-generator";
        inherit (workspace) version;
        src = lib.fileset.toSource {
          root = ../.;
          fileset = lib.fileset.unions [
            ../Cargo.toml
            ../Cargo.lock
            ../crates
          ];
        };
        cargoLock.lockFile = ../Cargo.lock;
        cargoBuildFlags = [
          "--package"
          "meta-lisp-generator"
        ];
        doCheck = false;
        meta = {
          description = "Writer of random well-typed Meta Lisp kernel programs";
          license = lib.licenses.gpl3Plus;
          mainProgram = "generate-kernel-programs";
        };
      };
      kernelPrograms = lib.fileset.toSource {
        root = ../tests/kernel;
        fileset = ../tests/kernel;
      };
      modules = lib.fileset.toSource {
        root = ../.;
        fileset = lib.fileset.unions [
          ../tests
          ../library
        ];
      };
    in
    {
      packages.model = model;
      # The model, the interpreter and native code agree on every program under tests/kernel,
      # but for the few that model/differential.skipped keeps out of the model, and on 40
      # generated ones, the same on every run, and the model type checks what
      # `mlisp expand --typed` prints for every module it covers
      checks.model =
        pkgs.runCommand "model-differential"
          {
            nativeBuildInputs = [
              config.packages.mlisp
              generator
              model
            ];
          }
          ''
            bash ${../model/differential.sh} ${kernelPrograms} ${../model/differential.skipped}
            generate-kernel-programs --seed 0 --count 40 generated
            bash ${../model/differential.sh} generated
            bash ${../model/certificates.sh} ${modules} ${../model/certificates.expected}
            touch "$out"
          '';
    };
}
