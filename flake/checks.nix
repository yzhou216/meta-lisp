# SPDX-FileCopyrightText: 2026 Yiyu Zhou <yiyu@yiyuzhou.io>
#
# SPDX-License-Identifier: GPL-3.0-or-later

{ inputs, ... }:
{
  imports = [ inputs.treefmt-nix.flakeModule ];

  perSystem =
    {
      config,
      pkgs,
      workspace,
      rustfmt,
      clippy,
      ...
    }:
    {
      checks = {
        mlisp = config.packages.mlisp; # Its build runs the tests
        inherit clippy;
        # Manual pages that groff draws without a warning, as man does with
        # --warnings, and that mandoc reads without an error
        manual =
          pkgs.runCommandLocal "mlisp-manual"
            {
              nativeBuildInputs = [
                pkgs.groff
                pkgs.mandoc
              ];
            }
            ''
              pages=(${config.packages.mlisp}/share/man/man*/*)
              test "''${#pages[@]}" -eq 2
              for page in "''${pages[@]}"; do
                mandoc -T lint -W error "$page"
                warnings=$(zcat -f "$page" | groff -man -K utf8 -T utf8 -ww -z 2>&1)
                if [ -n "$warnings" ]; then
                  echo "$page: $warnings"
                  exit 1
                fi
              done
              touch "$out"
            '';
        reuse = pkgs.runCommandLocal "reuse-lint" { nativeBuildInputs = [ pkgs.reuse ]; } ''
          reuse --root ${../.} lint
          touch "$out"
        '';
      };

      treefmt = {
        projectRootFile = "flake.nix";
        programs = {
          nixfmt.enable = true;
          rumdl-format.enable = true;
          rustfmt = {
            enable = true;
            package = rustfmt;
            inherit (workspace) edition;
          };
          taplo.enable = true;
          yamlfmt = {
            enable = true;
            settings.formatter.retain_line_breaks_single = true; # Blank line after the license
          };
        };
      };
    };
}
