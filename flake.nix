{
  description = "CRIS development environment";
  inputs = {
    nixpkgs.url = "github:NixOS/nixpkgs/nixos-unstable";
    Coqtail-mcp = {
      url = "github:park-sunho/Coqtail-mcp/main";
      inputs.nixpkgs.follows = "nixpkgs";
    };
  };

  outputs =
    {
      self,
      nixpkgs,
      Coqtail-mcp,
    }:
    let
      forAllSystems =
        function:
        nixpkgs.lib.genAttrs nixpkgs.lib.systems.flakeExposed (
          system: function system
        );
    in
    {
      devShells = forAllSystems (
        system:
        let
          pkgs = nixpkgs.legacyPackages.${system};
          rocq-core = pkgs.rocq-core_9_0;
          rocqPackages = pkgs.mkRocqPackages rocq-core;
          callPackage = pkgs.lib.callPackageWith (pkgs // params // set);
          params = {
            inherit (rocqPackages) mkRocqDerivation lib stdlib;
            inherit (rocqPackages) coq mkCoqDerivation;
          };
          set = {
            inherit rocq-core;
            paco = callPackage rocqPackages.paco.override { version = "4.2.3"; };
            ExtLib = callPackage rocqPackages.ExtLib.override { version = "0.13.0"; };
            Ordinal = callPackage rocqPackages.Ordinal.override { version = "0.5.6"; };
            stdpp = callPackage rocqPackages.stdpp.override { version = "1.12.0"; };
            iris = callPackage rocqPackages.iris.override { version = "4.4.0"; rocq-elpi = null; };
          };
        in
        {
          default = pkgs.mkShell {
            buildInputs = pkgs.lib.attrValues set ++ [
              rocqPackages.coq-lsp
              Coqtail-mcp.packages.${system}.coqtail-mcp
            ];
          };
        }
      );
    };
}
