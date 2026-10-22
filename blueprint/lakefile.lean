import Lake
open Lake DSL

require VersoBlueprint from git "https://github.com/leanprover/verso-blueprint" @ "7bd0c10f0b77d75ab81fe2a2005f6a6428983d27"
-- Final-release root overrides for VBP7bd's rc4 dependency declarations.
require verso from git "https://github.com/leanprover/verso" @ "304b8561790c50222551c937ce02928df0d5b445"
require «verso-slides» from git "https://github.com/leanprover/verso-slides" @ "b43d452d8023773b0731899b51bc6d373c17b111"
require subverso from git "https://github.com/leanprover/subverso" @ "892d6dc520270b5fb8c1291dd1b131e8c16255ed"
require proofwidgets from git "https://github.com/leanprover-community/ProofWidgets4" @ "df72b022e558978a1c50264cfc4d7fec86fa8e04"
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
