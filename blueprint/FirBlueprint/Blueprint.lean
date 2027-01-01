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

What is proved and what is open is computed from the Lean sources in the
{ref "high-level-overview"}[overview].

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
