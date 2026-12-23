import Verso
import VersoManual
import VersoBlueprint
import FirBlueprint.Notation

open Verso.Genre Verso.Genre.Manual Informal

#doc (Manual) "Authors and proof groups" =>
%%%
tag := "blueprint-metadata"
%%%

Shared author and group metadata for the FIR v2 compiler correctness Blueprint.

:::author "root" (name := "FIR integration & direction")
:::
:::author "semantics" (name := "LCNF semantics & FRO boundary")
:::
:::author "wasm32" (name := "Pure Wasm32 & Talos proofs")
:::
:::author "native64" (name := "Future arm64 / x86_64 backends")
:::
:::author "vbp" (name := "VBP evaluation")
:::

:::group "foundations"
Word-size and type foundations
:::
:::group "semantics"
Final Impure LCNF semantics
:::
:::group "contract"
Behavioral refinement contract
:::
:::group "wasm32"
Pure Wasm32 and Talos refinement
:::
:::group "binary"
Binary round-trip and resident linking
:::
:::group "counterexamples"
Permanent counterexample and probe guards
:::
:::group "frontier"
Open parallel Codex frontier
:::
