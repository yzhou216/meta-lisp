# SPDX-FileCopyrightText: 2026 Yiyu Zhou <yiyu@yiyuzhou.io>
#
# SPDX-License-Identifier: GPL-3.0-or-later

# The fuzz targets under fuzz/: nix run .#fuzz -- <target> [option ...] seeds the corpora when
# they are missing and fuzzes one target with cargo-fuzz and nightly Rust, and
# nix develop .#fuzz gives a shell with the same tools.  The check builds the targets with
# stable Rust and runs each over the seed corpus, so they keep compiling as the crates change.
{ inputs, ... }:
{
  perSystem =
    {
      lib,
      pkgs,
      rustPlatform,
      ...
    }:
    let
      # The nightly Rust that the rust-overlay input pins, which the sanitizer and coverage
      # flags of cargo-fuzz need
      nightly = (inputs.rust-overlay.lib.mkRustBin { } pkgs).selectLatestNightlyWith (
        toolchain: toolchain.minimal
      );
      tools = [
        nightly
        pkgs.cargo-fuzz
        pkgs.stdenv.cc # Builds libFuzzer and links the targets
      ];
      fuzz = pkgs.writeShellApplication {
        name = "fuzz";
        runtimeInputs = tools ++ [
          pkgs.coreutils
          pkgs.findutils
          pkgs.gawk
          pkgs.git
        ];
        text = ''
          cd "$(git rev-parse --show-toplevel)"
          if [ "$#" -eq 0 ]; then
            echo 'usage: nix run .#fuzz -- <target> [libFuzzer option ...]' >&2
            echo "targets: $(cargo fuzz list | tr '\n' ' ')" >&2
            exit 1
          fi
          target=$1
          shift
          if [ ! -d "fuzz/corpus/$target" ]; then
            bash fuzz/seed-corpus.sh
          fi
          # Without a sanitizer, since the crates forbid unsafe code, and with debug
          # assertions and overflow checks
          exec cargo fuzz run --release --debug-assertions --sanitizer none "$target" -- \
            -dict=fuzz/meta-lisp.dict -rss_limit_mb=2048 "$@"
        '';
      };
      # Every program, library module and document that the seed script reads
      sources = lib.fileset.toSource {
        root = ../.;
        fileset = lib.fileset.unions [
          ../.cargo
          ../Cargo.toml
          ../Cargo.lock
          ../crates
          ../doc
          ../fuzz/Cargo.toml
          ../fuzz/Cargo.lock
          ../fuzz/fuzz_targets
          ../fuzz/seed-corpus.sh
          ../fuzz/src
          ../library
          ../tests
        ];
      };
      targets = rustPlatform.buildRustPackage {
        pname = "meta-lisp-fuzz";
        version = "0.1.0";
        src = sources;
        cargoRoot = "fuzz";
        buildAndTestSubdir = "fuzz";
        cargoLock.lockFile = ../fuzz/Cargo.lock;
        nativeBuildInputs = [ pkgs.gawk ];
        doCheck = false;
        meta = {
          description = "Fuzz targets of Meta Lisp, built without coverage instrumentation";
          license = lib.licenses.gpl3Plus;
        };
      };
    in
    {
      devShells.fuzz = pkgs.mkShell { packages = tools; };
      apps.fuzz = {
        type = "app";
        program = lib.getExe fuzz;
        meta.description = "Fuzz a target under fuzz/ with cargo-fuzz and nightly Rust";
      };
      # Each target runs once over every seed and passes
      checks.fuzz =
        pkgs.runCommand "meta-lisp-fuzz-seeds"
          {
            nativeBuildInputs = [
              pkgs.gawk
              targets
            ];
          }
          ''
            cp -r ${sources} source
            chmod -R u+w source
            bash source/fuzz/seed-corpus.sh
            # Named one by one, libFuzzer runs each input once without fuzzing
            for corpus in source/fuzz/corpus/*; do
              "$(basename "$corpus")" "$corpus"/* 2> log || { tail -n 40 log; exit 1; }
            done
            touch "$out"
          '';
    };
}
