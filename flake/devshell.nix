# SPDX-FileCopyrightText: 2026 Yiyu Zhou <yiyu@yiyuzhou.io>
#
# SPDX-License-Identifier: GPL-3.0-or-later

{
  perSystem =
    {
      config,
      pkgs,
      rust,
      rustfmt,
      ...
    }:
    {
      devShells.default = pkgs.mkShell {
        inputsFrom = [ config.packages.mlisp ];

        packages = [
          rust
          rustfmt
        ]
        ++ (with pkgs; [
          actionlint
          cargo-insta
          clang
          lean4
          reuse
          rust-analyzer
        ]);
      };
    };
}
