# SPDX-FileCopyrightText: 2026 Yiyu Zhou <yiyu@yiyuzhou.io>
#
# SPDX-License-Identifier: GPL-3.0-or-later

# The kernel model in Lean, its differential check against the interpreter and native code, and
# certificate checking of every module under tests/ and library/
{
  perSystem =
    {
      config,
      lib,
      pkgs,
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
      # and the model type checks what `mlisp expand --typed` prints for every module it covers
      checks.model =
        pkgs.runCommand "model-differential"
          {
            nativeBuildInputs = [
              config.packages.mlisp
              model
            ];
          }
          ''
            bash ${../model/differential.sh} ${kernelPrograms}
            bash ${../model/certificates.sh} ${modules} ${../model/certificates.expected}
            touch "$out"
          '';
    };
}
