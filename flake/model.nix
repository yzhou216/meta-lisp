# SPDX-FileCopyrightText: 2026 Yiyu Zhou <yiyu@yiyuzhou.io>
#
# SPDX-License-Identifier: GPL-3.0-or-later

# The kernel model in Lean, and its differential check against the interpreter and native code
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
    in
    {
      packages.model = model;
      # The model, the interpreter and native code agree on every program under tests/kernel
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
            touch "$out"
          '';
    };
}
