import Lake
open Lake DSL

require VersoBlueprint from git "https://github.com/leanprover/verso-blueprint" @ "5de67d8877ee132b59156b7128b31878aa131d39"
require FirTalos from "../.deps/talos-434/project"

package FirBlueprint where
  precompileModules := false
  leanOptions := #[
    ⟨`experimental.module, true⟩,
    ⟨`weak.verso.blueprint.project, "FirBlueprint"⟩,
    ⟨`weak.verso.blueprint.externalCode.sourceLinkTemplate,
      "source/{module}.html#L{line}-L{endLine}"⟩]

@[default_target]
lean_lib FirBlueprint
