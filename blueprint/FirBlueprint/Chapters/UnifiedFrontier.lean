import Verso
import VersoManual
import VersoBlueprint
import FirBlueprint.Chapters.Frontier.Semantics
import FirBlueprint.Chapters.Frontier.Wasm32
import FirBlueprint.Chapters.Frontier.Tier1
import FirBlueprint.Chapters.Frontier.Linking
import FirBlueprint.Chapters.Frontier.Open

open Verso.Genre Verso.Genre.Manual Informal
open Verso.Genre.Manual.InlineLean

set_option verso.blueprint.autoDeps true

#doc (Manual) "Parallel Codex proof frontier" =>
%%%
tag := "unified-frontier"
%%%

This chapter defines the live, non-overlapping proof obligations leading to the
public FIR v2 compiler correctness theorem ({bpref "compiler-v2-refinement"}[]).
Each frontier node maps to one orthogonal work track with explicit upstream
dependencies so parallel Codex workers can discharge ready obligations cleanly
via `scripts/proof_swarm.py brief`.

{include 0 FirBlueprint.Chapters.Frontier.Semantics}

{include 0 FirBlueprint.Chapters.Frontier.Wasm32}

{include 0 FirBlueprint.Chapters.Frontier.Tier1}

{include 0 FirBlueprint.Chapters.Frontier.Linking}

{include 0 FirBlueprint.Chapters.Frontier.Open}

# Track E: Future 64-bit native ISA backends (`arm64` and `x86_64`)

:::theorem "native64-arm64-x86-64-backend" (parent := "frontier") (owner := "native64") (uses := "v2-source-preservation, artifact-refines, no-exhaustion-within-headroom, forward-oracle-to-backward, target-backend")
*Future track (Track E):* Instantiate `TargetBackend .bits64` against formal
Lean 4 `arm64` (Sail / LNSym) and `x86_64` (Sail) semantics via a shared native
CFG/RTL mid-end and `lean.h` runtime primitive contracts—reusing `Arch.lean`,
`Target.lean`, `TypedImpureProgram .bits64`, and FRO's upstream proof without
modifying the source semantics or top-level theorem.
:::

# Top-level FIR v2 public theorem

:::theorem "compiler-v2-refinement" (parent := "frontier") (owner := "root") (uses := "v2-compiler-goals, artifact-refines, no-exhaustion-within-headroom, target-backend")
*Open obligation.* Establish `CompilerV2Goal binaryModel callPrimitives`
(`Correct binaryModel callPrimitives ∧ Covers typedBinaryBackend ∧ SelfContained binaryModel ∧ BytesOnlyRuns binaryModel`).
`SelfContained binaryModel`, `BytesOnlyRuns binaryModel`, Tier 1
`hosted_wide_correct` ({bpref "tier1-core-refinement"}[]), the unified
`Joint.tableContract` and `Joint.correct_of_gaps` bridge
({bpref "v2-joint-table-contract"}[], {bpref "open-part3-bridge-to-correct"}[]),
the first goal `Joint.tableCorrect` ({bpref "v2-table-correct"}[]),
`FirTalos.Linking.warmUnchanged` ({bpref "open-part2-warm-unchanged"}[]), all
five registered Lean `v4.37.1` signatures ({bpref "v2-signature-gaps"}[]),
`Int.ofNat`, `Int.mul`, `Nat.shiftLeft`, `Nat.div`, `Nat.mod`, and `Nat.pow`
({bpref "open-part3-helper-int-of-nat"}[], {bpref "open-part3-helper-int-mul"}[],
{bpref "open-part3-helper-float-and-nat-staged"}[], {bpref "open-part3-helper-nat-div-mod"}[],
{bpref "open-part3-helper-wide-nat-div-mod-pow"}[]),
and `Covers typedBinaryBackend` ({bpref "open-covers-stage4-link"}[]) are
kernel-proved. The
{ref "high-level-overview"}[overview] lists the conditions that are still open,
computed from `Joint.goal_of_gaps_covered`. Closing the remaining
open obligations ({bpref "open-part1-unrefined-lowering"}[],
{bpref "open-part1-public-report-boundary"}[],
{bpref "open-part3-helper-container-writes"}[], and
{bpref "open-part3-public-io-and-privacy"}[]) completes the goal.
:::

:::proof "compiler-v2-refinement" (uses := "v2-source-preservation, wasm32-sticky-rc-runtime, wasm32-lower-correctness, bits32-vertical-slice, tier1-core-refinement, tier1-coverage, tier2-boxed-closure-refinement, tier3-wasm-host-elimination, tier3-binary-end-to-end, v2-joint-table-contract, v2-table-correct, v2-main-theorem-facade, open-part1-unrefined-lowering, open-part1-public-report-boundary, open-part2-warm-unchanged, open-part3-helper-int-of-nat, open-part3-helper-wide-nat-div-mod-pow, open-part3-helper-nat-div-mod, open-part3-helper-int-mul, open-part3-helper-float-and-nat-staged, open-part3-helper-container-writes, open-part3-bridge-to-correct, open-part3-imports-covered, open-part3-public-io-and-privacy, open-covers-stage4-link, behavior-refines-trans")
Assemble source preservation, Pure Wasm32 lowering and sticky RC, Tier 1 hosted
simulation ({bpref "tier1-core-refinement"}[]), the unified joint-table binary
contract ({bpref "v2-joint-table-contract"}[]), and `Covers`
({bpref "open-covers-stage4-link"}[]) with the tagged five-count open
obligations to discharge `CompilerV2Goal`.
:::
