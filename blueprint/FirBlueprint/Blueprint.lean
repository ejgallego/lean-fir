import Verso
import VersoManual
import VersoBlueprint
import VersoBlueprint.Commands.Graph
import VersoBlueprint.Commands.Summary
import FirBlueprint.Chapters.Introduction
import FirBlueprint.Chapters.SourceMachine
import FirBlueprint.Chapters.SourceExecution
import FirBlueprint.Chapters.Refinement
import FirBlueprint.Chapters.WorkedExamples
import FirBlueprint.Chapters.CompilerProof
import FirBlueprint.Chapters.SemanticResearch
import FirBlueprint.Chapters.W6
import FirBlueprint.Chapters.Experiment
import FirBlueprint.Chapters.Roadmap
import FirBlueprint.Chapters.AdmissionMap
import FirBlueprint.Chapters.Provenance
import FirBlueprint.Chapters.ExternalDomains
import FirBlueprint.Chapters.Frontier
import FirBlueprint.Chapters.HeapInvariant
import FirBlueprint.Chapters.Contribution
import FirBlueprint.Chapters.ProofScope

open Verso.Genre Verso.Genre.Manual Informal

#doc (Manual) "FIR compiler correctness Blueprint" =>

This paper develops a successful-return correctness argument for captured
final impure Lean Compiler Normal Form (LCNF) and generated Wasm. The
{ref "compiler-argument"}[introduction] states the guarantee and its scope.
Source specification, target representation and worked theorems lead to the
selected-program route and eventual general theorem; semantic research
questions follow the current proof architecture.

The appendices retain exact operation contracts, invariants, proof frontiers,
trust evidence and reproduction guidance. Checked declaration associations,
cited source results and proposed statements have distinct roles.

{include 0 FirBlueprint.Chapters.Introduction}

{include 0 FirBlueprint.Chapters.SourceMachine}

{include 0 FirBlueprint.Chapters.SourceExecution}

{include 0 FirBlueprint.Chapters.Refinement}

{include 0 FirBlueprint.Chapters.WorkedExamples}

{include 0 FirBlueprint.Chapters.CompilerProof}

{include 0 FirBlueprint.Chapters.SemanticResearch}

{include 0 FirBlueprint.Chapters.W6}

{include 0 FirBlueprint.Chapters.ProofScope}

{include 0 FirBlueprint.Chapters.HeapInvariant}

{include 0 FirBlueprint.Chapters.AdmissionMap}

{include 0 FirBlueprint.Chapters.Provenance}

{include 0 FirBlueprint.Chapters.ExternalDomains}

{include 0 FirBlueprint.Chapters.Roadmap}

{include 0 FirBlueprint.Chapters.Contribution}

{include 0 FirBlueprint.Chapters.Experiment}

{include 0 FirBlueprint.Chapters.Frontier}

{blueprint_graph (direction := "LR")}
{blueprint_summary}
