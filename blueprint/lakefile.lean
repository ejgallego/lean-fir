import Lake
open Lake DSL

require VersoBlueprint from git "https://github.com/leanprover/verso-blueprint" @ "8ea1184f422905dc2a52242dd238759bca7da505"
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
