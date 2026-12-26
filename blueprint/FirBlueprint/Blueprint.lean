import Verso
import VersoManual
import VersoBlueprint
import VersoBlueprint.Commands.Graph
import VersoBlueprint.Commands.Summary
import FirBlueprint.Chapters.Metadata
import FirBlueprint.Chapters.Introduction
import FirBlueprint.Chapters.ArchAndSemantics
import FirBlueprint.Chapters.ExecutionAndContract
import FirBlueprint.Chapters.WasmAndBinary
import FirBlueprint.Chapters.Counterexamples
import FirBlueprint.Chapters.UnifiedFrontier
import FirBlueprint.Chapters.Literature
import FirBlueprint.Chapters.ProofScope
import FirBlueprint.Chapters.Evaluation

open Verso.Genre Verso.Genre.Manual Informal

#doc (Manual) "FIR v2 compiler correctness Blueprint" =>

FIR verifies the back-end compiler from captured
{bpref "lcnf_phase_program"}[Final Impure LCNF] to executable target code:
completing the *Pure Wasm32 (`bits32`)* proof first while keeping the source
semantics, typing, and CompCert/CakeML behavioral refinement infrastructure
parametric in {bpref "word-size-arch"}[`WordSize`] for future *`arm64`* and
*`x86_64`* 64-bit targets.

At commit `9ac8611ab`, the hosted Tier 1 contract
({bpref "v2-hosted-unified-contract"}[]) covers 100% of `Accepted` compiled
exports under the provably irreducible `noGround` side-condition, and the
decoded-Wasm Tier 3 binary contract ({bpref "v2-binary-core-placed"}[],
{bpref "v2-binary-routed-constants"}[], {bpref "v2-binary-external-words"}[])
lifts `initializers = #[]` to cover all three entry classes (`.regular`,
`.closedLazy`, `.simpleGround`) with cold and warm constants, reduces hosted
compilation to Talos `.targetValidation` alone, and extends parametrically to
private word/scalar externals with narrow range guards and live argument
recovery.

Start with the {ref "compiler-argument"}[introduction and current verification status]
and {ref "literature"}[verified-compiler literature rationale], then follow the
bottom-up `autoDeps := true` formal chapters through
{ref "unified-frontier"}[the parallel Codex proof frontier].

{include 0 FirBlueprint.Chapters.Metadata}

{include 0 FirBlueprint.Chapters.Introduction}

{include 0 FirBlueprint.Chapters.ArchAndSemantics}

{include 0 FirBlueprint.Chapters.ExecutionAndContract}

{include 0 FirBlueprint.Chapters.WasmAndBinary}

{include 0 FirBlueprint.Chapters.Counterexamples}

{include 0 FirBlueprint.Chapters.UnifiedFrontier}

{include 0 FirBlueprint.Chapters.Literature}

{include 0 FirBlueprint.Chapters.ProofScope}

{include 0 FirBlueprint.Chapters.Evaluation}

{blueprint_graph (direction := "LR")}
{blueprint_summary}
