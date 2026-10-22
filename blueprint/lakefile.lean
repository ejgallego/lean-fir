import Lake
open Lake DSL

require VersoBlueprint from git "https://github.com/leanprover/verso-blueprint" @ "19451b009e306e7436b82f4d9093c4d15f8cdfd8"
require mathlib from git "https://github.com/leanprover-community/mathlib4" @ "56a005855ea17e0b0958f73ec801ae140b0a1679"
require FirTalos from "../.deps/talos-434/project"

package FirBlueprint where
  precompileModules := false
  leanOptions := #[
    ⟨`experimental.module, true⟩,
    ⟨`weak.verso.blueprint.externalCode.sourceLinkTemplate,
      "source/{module}.html#L{line}-L{endLine}"⟩]

@[default_target]
lean_lib FirBlueprint
