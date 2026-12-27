import Verso
import VersoManual
import VersoBlueprint
import VersoBlueprint.Commands.Graph
import VersoBlueprint.Commands.Summary
import FirBlueprint.Chapters.Metadata
import FirBlueprint.Chapters.Overview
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

At commit `68976fe37`, the hosted Tier 1 contract
({bpref "v2-hosted-unified-contract"}[]) covers 100% of `Accepted` compiled
exports under the provably irreducible `noGround` side-condition,
{bpref "v2-hosted-validate"}[`HostedValidate.artifacts_of_checked_binary`]
recovers hosted artifacts unconditionally from checked binaries (eliminating
`.targetValidation`), {bpref "v2-runtime-decrement-adapt"}[] derives checked-decrement
adaptations for all result shapes, and the Tier 3 binary contract covers all 15
core runtime families with warm/cold constants ({bpref "v2-binary-routed-constants"}[]),
unemitted `.reset`/`.reuse`/`.usizeProj`/`.usizeSet` ops ({bpref "v2-reset-reuse-placed"}[]),
fixed-width & `USize` externals with certified `compileWidth` ({bpref "v2-binary-fixed-width"}[]),
`Array.size` ({bpref "v2-binary-array-size"}[]), all 7 zero-position
`String`/`ByteArray` reads ({bpref "v2-binary-string-reads"}[]), `Nat`/`Int`
decision primitives ({bpref "v2-binary-nat-decisions"}[]), all 16 `Nat` ↔
fixed-width conversions ({bpref "v2-binary-fixed-width-nat"}[]), and Stages 1–3
of total compilation coverage ({bpref "v2-general-coverage"}[],
{bpref "v2-routed-coverage"}[], {bpref "v2-encode-coverage"}[]).

Start with the {ref "high-level-overview"}[High-Level Overview of FIR], then
read the {ref "compiler-argument"}[detailed architecture and roadmap] and
{ref "literature"}[verified-compiler literature rationale], and follow the
bottom-up `autoDeps := true` formal chapters through
{ref "unified-frontier"}[the parallel Codex proof frontier].

{include 0 FirBlueprint.Chapters.Metadata}

{include 0 FirBlueprint.Chapters.Overview}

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
