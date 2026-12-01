# SPDX-FileCopyrightText: 2026 Yiyu Zhou <yiyu@yiyuzhou.io>
#
# SPDX-License-Identifier: GPL-3.0-or-later

{ inputs, ... }:
{
  perSystem =
    { lib, pkgs, ... }:
    let
      # Newest stable Rust, which malachite's rust-version asks for ahead of
      # the rustc in Nixpkgs
      rust = (inputs.rust-overlay.lib.mkRustBin { } pkgs).stable.latest.default.override {
        extensions = [
          "clippy"
          "rust-src"
        ];
      };
    in
    {
      _module.args = {
        inherit rust;
        # Workspace metadata, which every crate inherits
        workspace = (lib.importTOML ../Cargo.toml).workspace.package;
        rustPlatform = pkgs.makeRustPlatform {
          cargo = rust;
          rustc = rust;
        };
        # Rustfmt with the unstable settings of rustfmt.toml turned on
        rustfmt = pkgs.rustfmt.override { asNightly = true; };
      };
    };
}
