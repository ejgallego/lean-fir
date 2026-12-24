import Verso
import VersoManual
import VersoBlueprint
import FirBlueprint.Chapters.Counterexamples
import Fir.LeanIR.Spec
import Fir.Compiler.Contract
import Fir.Wasm.Bits32
import Fir.Wasm.Concrete.ReferenceCountCorrectness
import FirTalos.ConcreteResidentRelease
import FirTalos.VerticalSliceBits32
import FirTalos.ControlReusePreservedScalar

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

# Track A: Executable typing and revised source semantics

:::definition "typed-impure-program-checker" (parent := "frontier") (owner := "semantics") (lean := "Fir.LeanIR.Spec.TypedImpureProgram, Fir.LeanIR.Spec.checkTypedImpureProgram, Fir.LeanIR.Spec.checkTypedImpureProgram_sound, Fir.LeanIR.Spec.Module.WF, Fir.LeanIR.Spec.checkModule, Fir.LeanIR.Spec.checkModule_sound")
Module-level `TypedImpureProgram` and `Module.WF` paired with sound executable
checkers (`checkTypedImpureProgram`, `checkModule`) verified on 443/443 corpus
captures and 23,612/23,612 declarations across 130 Lean/Std modules at both
`bits32` and `bits64`: finite 12-way `ImpureType.ofExpr?`, lexical non-recursive
`jp`, raw `reset`/`reuse` rejected, saturated `.fap`, boxed-ABI `.pap`,
non-empty `.fvar`, justified `persistent` RC flags, normalized `cases`,
heap-only `isShared`, and `ObjectLayoutLimits.leanC`.
:::

:::theorem "v2-step-accounting" (parent := "frontier") (owner := "semantics") (lean := "Fir.LeanIR.Spec.step_ownership, Fir.LeanIR.Spec.step_preserves, Fir.LeanIR.Spec.external_let_preserves, Fir.LeanIR.Spec.publicBehavior, Fir.LeanIR.Spec.publicBehavior_reacts, Fir.LeanIR.Spec.publicBehavior_silent")
Conditional step-accounting and public-behavior projection proved at both
`bits32` and `bits64` (Track A2/A2.1): given `Module.WF`, admissible leaf
external oracles (including borrowed array reads and mandatory out-of-bounds
reports), pre-ownership, and local share-transfer permissions (`StepUse`),
every nonterminal `step` preserves `Ownership` and `HeapWF` (without post-step
RC, acyclicity, or globals premises), and `publicBehavior` projects infinite
private-primitive loops to `silentDiverges`.
:::

:::theorem "v2-source-execution" (parent := "frontier") (owner := "semantics") (lean := "Fir.LeanIR.Spec.Executes, Fir.LeanIR.Spec.runs_total, Fir.LeanIR.Spec.executes_unique")
Total operational run-to-`Behavior` semantics for `Fir.LeanIR.Spec` (Track A3):
for every module, word size, fixed exclusivity policy, external oracle, entry,
arguments, and empty-trace runtime, `executes_unique` proves existence and
uniqueness of the public `Fir.Compiler.Behavior` (covering returns, refusals,
`goesWrong`, reactive infinite streams, and hidden private loops projected to
`silentDiverges`), ready for `ArtifactRefines.SourceBehaves`.
:::

:::theorem "v2-ownership-soundness" (parent := "frontier") (owner := "semantics") (lean := "Fir.LeanIR.Spec.WellOwned, Fir.LeanIR.Spec.Instruction.progress, Fir.LeanIR.Spec.Guided.stepUse, Fir.LeanIR.Spec.WellOwned.guided, Fir.LeanIR.Spec.WellOwned.safe")
Code-and-environment-indexed live ownership soundness (Track A3): given
`Module.WF`, an admissible leaf oracle, initial ownership, and a `WellOwned`
control invariant over the covered instruction forms, `WellOwned.safe` and
`Guided.stepUse` discharge both progress and `StepUse`/`HeapWF` safety
unconditionally along the execution path.
:::

:::theorem "v2-ownership-checker" (parent := "frontier") (owner := "semantics") (lean := "Fir.LeanIR.Spec.checkOwnership, Fir.LeanIR.Spec.checkOwnership_sound, Fir.LeanIR.Spec.source_preservation, Fir.LeanIR.Spec.checked_executes")
The strict checker constructs the control invariant. Given `EntryArgs`,
`Owned` at the start with host-held shares `base`, and an admissible leaf
oracle, `source_preservation` and `checked_executes` yield step permissions
and a unique safe public behavior. At the A6 checkpoint the checker accepts
326 of 443 entries and 560 of 725 cases at both word sizes.
:::

:::theorem "v2-source-preservation" (parent := "frontier") (owner := "semantics") (lean := "Fir.LeanIR.Spec.checkTier1Ownership, Fir.LeanIR.Spec.Preserved, Fir.LeanIR.Spec.tier1_preservation, Fir.LeanIR.Spec.tier1_safe")
For every entry accepted by `checkTier1Ownership`, supply canonical entry
arguments, initial ownership and an admissible oracle. For any exclusivity
policy, `tier1_preservation` gives one sequence of ownership cuts for the
whole run. Each reachable state is owned, every continuing step has
`StepUse`, and a step to `goesWrong` implies a `ShapeGuard` at that state.
Ruling out those guards gives `tier1_safe`. The producer still owes the
data-shape facts, including exact constructor arity for erased `del`.

At A6 the checker accepts 383 of 443 entries and 629 of 725 cases at
both word sizes. It tracks loans by parent and field, preserves caller
loans through read-only recursion, and checks lexical jumps using the
remaining register context. An owned recursive call during an unfinished
destructive update remains a separate obligation.
:::

# Track B: Pure Wasm32 migration (retiring `wasm32-lean64`)

:::definition "wasm32-layout-without-promoted-tag" (parent := "frontier") (owner := "wasm32") (uses := "word-size-arch, scalar-boxing-policy, object-layout-limits, wasm-total-lower")
*Open obligation (Track B4 — B0/B1/B2/B3 landed):* Pure Wasm32 word size
(`USize = .i32`, 4-byte `objectSlotBytes`, `System.Platform.numBits = 65`,
`target.name = "wasm32-lean32"`, keeping the private 32-byte runtime header)
and sticky RC (`m_rc > 2^31 - 1`) are landed and verified across Concrete,
Emit, FirTalos, and JS hosts (B0–B3). Remaining B4 step: retire `PromotedTag`,
always heap-box `UInt32`, and narrow small `Int` to `[-2^30, 2^30 - 1]`.
:::

:::theorem "wasm32-sticky-rc-runtime" (parent := "frontier") (owner := "wasm32") (lean := "Fir.Wasm.Bits32.RcWordRefines, Fir.Wasm.Bits32.incWord_refines, Fir.Wasm.Bits32.decWord_refines, Fir.Wasm.Bits32.frozen_absorbing, Fir.Wasm.Concrete.incrementReference_freezes, Fir.Wasm.Concrete.decrementReferenceOnce_frozen, FirTalos.Concrete.ResidentRelease.wp_liveReleaseProgram_frozen, FirTalos.Concrete.ResidentRelease.wp_decrementOnceProgram_frozen")
Sticky-frozen 32-bit header RC (`m_rc > 2^31 - 1`, canonical `0x80000000`,
leaving `flags` untouched) proved across `Fir.Wasm.Bits32.StickyRC`,
`Fir.Wasm.Concrete` (`incrementReference_freezes`, `decrementReferenceOnce_frozen`),
all four resident decrement sites plus `ResidentReferenceCount`, and `FirTalos`
(`wp_liveReleaseProgram_frozen`, `wp_decrementOnceProgram_frozen`).
:::

:::theorem "wasm32-lower-correctness" (parent := "frontier") (owner := "wasm32") (uses := "wasm32-layout-without-promoted-tag, wasm-validator-laws, wasm-private-validator-laws")
*Open obligation (Track B):* Prove lowering soundness and symbolic validation
acceptance for `TypedImpureProgram .bits32` using total `Fir.Wasm.Lower` (zero
`partial def`s) and `ValidateLaws` without brittle `cbv` blowups.
:::

# Track C: Vertical slice and Tier 1 unified refinement

:::theorem "bits32-vertical-slice" (parent := "frontier") (owner := "wasm32") (tags := "program-instance, retain-control") (lean := "Fir.Compiler.VerticalSliceBits32.sliceWasmModule_lowered, FirTalos.VerticalSliceBits32.sliceAdaptedModule_adapted, FirTalos.VerticalSliceBits32.sliceCompiledArtifact, FirTalos.VerticalSliceBits32.slice_artifactRefines, FirTalos.VerticalSliceBits32.slice_noExhaustionWithinHeadroom, FirTalos.VerticalSliceBits32.sliceValidCut_sound, FirTalos.VerticalSliceBits32.slice_witness_return, FirTalos.VerticalSliceBits32.slice_witness_silent_loop, FirTalos.VerticalSliceBits32.slice_witness_reactive_io, FirTalos.VerticalSliceBits32.slice_witness_external_refusal, FirTalos.VerticalSliceBits32.slice_witness_heap_exhaustion, FirTalos.VerticalSliceBits32.slice_witness_headroom_non_vacuous")
End-to-end `bits32` vertical slice (Track C1/C1.1 landed, wired into
`FirTalos.lean`): compiles the real Lean entry `sliceEntry` through
`Fir.Compiler.Lcnf.compileEntry`, `Spec.checkModule .bits32`, `Fir.Wasm.lower`,
`Fir.Wasm.validateModule`, and `FirTalos.adapt`, instantiating both
`ArtifactRefines` (via `artifactRefines_of_forward_oracle`) and
`NoExhaustionWithinHeadroom` with concrete non-vacuous witnesses for all five
behaviors (normal return, silent loop, infinite reactive host I/O, external
refusal, and concrete `.heapMemory` exhaustion with `SliceValidCut` tied to the
failing `call 2` allocation step proving `requested = 40` and `available < 40`).
*Target model limits (explicitly narrowed in Tier 1 / Tier 3):* (1) Talos
models an unbounded call stack (`TailCall.eliminateDirectSelfCalls` is not yet
run before `adapt`, so `spinSilent`/`pulseLoop` overflow finite JS engine call
stacks); (2) `inc`/`dec`/alloc/tag/projection are Concrete-hosted runtime
imports over `Concrete.MemoryState` with `memory := none` (prior to Tier 3
resident linking); (3) the verified pipeline stops at `lower` followed by
`adapt` (prior to Tier 3 resident linking and binary encoding).
:::

:::theorem "control-reuse-preserved-scalar" (parent := "frontier") (owner := "wasm32") (tags := "program-instance, retain-control") (lean := "Fir.Compiler.ControlReusePreservedScalar.reuseProgram_has_isShared, Fir.Compiler.ControlReusePreservedScalar.reuseProgram_omits_self_oset, Fir.Compiler.ControlReusePreservedScalar.reuseExclusive_omits_alloc_and_preserved_writes, Fir.Compiler.ControlReusePreservedScalar.reuseCommonJoin_writes_only_modS, Fir.Compiler.ControlReusePreservedScalar.reuseShared_allocates_copies_and_decs, Fir.Compiler.ControlReusePreservedScalar.reuseWasmModule_lowered, FirTalos.ControlReusePreservedScalar.reuseAdaptedModule_adapted, FirTalos.ControlReusePreservedScalar.reuseCompiledArtifact, FirTalos.ControlReusePreservedScalar.reuse_artifactRefines, FirTalos.ControlReusePreservedScalar.reuse_noExhaustionWithinHeadroom, FirTalos.ControlReusePreservedScalar.reuseValidCut_sound, FirTalos.ControlReusePreservedScalar.reuse_witness_exclusive_inplace, FirTalos.ControlReusePreservedScalar.reuse_witness_shared_alloc, FirTalos.ControlReusePreservedScalar.reuse_witness_frozen_shared, FirTalos.ControlReusePreservedScalar.reuse_witness_shared_exhausted, FirTalos.ControlReusePreservedScalar.reuse_witness_headroom_non_vacuous")
End-to-end `bits32` `ExpandResetReuse` proof control (Track C2 landed, wired
into `FirTalos.lean`): compiles the real Lean record updater `updateReuseBox`
through `Fir.Compiler.Lcnf.compileEntry`, `Spec.checkModule .bits32`,
`Fir.Wasm.lower`, `Fir.Wasm.validateModule`, and `FirTalos.adapt`, verifying
that the captured LCNF emits `isShared`, omits self-`oset` on slot 0, omits
unchanged `uset`/`sset` in the exclusive reuse arm, and updates only `modS` in
the common join. Proves `ArtifactRefines`, `NoExhaustionWithinHeadroom` (0
extra bytes exclusive, 48 bytes shared/sticky-frozen), strict
`reuseValidCut_sound` (`requested = 48 ∧ available < 48` tied to `.call 6` and
fixed `reuseCtorInfo`), and five non-vacuous witnesses (exclusive in-place,
shared allocation, sticky-frozen `0x80000000` shared, shared heap exhaustion,
and headroom non-vacuity). *(Separate differential check on a similar
`MixedReuseRecord` lives in `integration/lcnf-c-wasm/check-expand-reset-reuse.sh`.)*
*Target and input limits:* (1) same `lower` → `adapt` Concrete-hosted runtime
model (`memory := none`, no resident linking or binary encoding) as
`bits32-vertical-slice`; (2) `ReuseLegalInput` admits constructor-only heaps
whose `obj` field holds small `Nat` immediates or constructors of small
immediates (no big `Nat` or `String` cells in the heap).
:::

## Wasm32 compiler contract

:::definition "v2-call-boundary" (parent := "contract") (owner := "root") (lean := "Fir.Compiler.Contract.LegalInput, Fir.Compiler.Contract.RelatedStart, Fir.Compiler.Contract.GenuineCaches, Fir.Compiler.Contract.Same, Fir.Compiler.Contract.ResultRel")
The host supplies arguments and keeps a list of shares. One address map
relates the heap, cached constants, and those shares to the target instance.
Each cache entry must come from a genuine evaluation. At return, the host
keeps its addresses, and the result and held objects have the same contents,
including captured values. The representing runtime must be well owned.
:::

:::theorem "v2-call-again" (parent := "contract") (owner := "root") (lean := "Fir.Compiler.Contract.ResultRel.legalNext")
If every filled cache has a slot in the artifact, the result relation gives
a runtime for the next call. The next arguments must satisfy the entry ABI
and ownership requirements. An exported constant with a slot reads that
slot. A constant without a slot is evaluated on each call.
:::

:::definition "v2-target-model" (parent := "contract") (owner := "root") (lean := "Fir.Compiler.Contract.Primitives, Fir.Compiler.Contract.Hosts, Fir.Compiler.Contract.SmallRun, Fir.Compiler.Contract.Frugal, Fir.Compiler.Contract.TargetModel, Fir.Compiler.ValidCutIsReal")
A fixed table interprets private primitives. The public host remains
arbitrary subject to the host relation. A target model supplies the
artifact's heap representation, ABI, runs and resource cuts. Its laws
require totality, determinism, cache slots, representation of small known
heaps and headroom for small runs with a frugal host. The current thresholds
are 1 MiB of charged heap, 1,000 frames and 64 KiB of report records.
:::

:::definition "v2-compiler-goals" (parent := "contract") (owner := "root") (lean := "Fir.Compiler.Contract.Accepted, Fir.Compiler.Contract.PublicImported, Fir.Compiler.Contract.MeetsContract, Fir.Compiler.Contract.Correct, Fir.Compiler.Contract.Covers, Fir.Compiler.Contract.SelfContained, Fir.Compiler.Contract.Tier1Goal, Fir.Compiler.Contract.CompilerV2Goal")
`Tier1Goal` combines correctness of hosted Wasm32 with compilation coverage.
`CompilerV2Goal` adds the requirement that the decoded binary have no
private imports. Both goals still require concrete models and proofs.
For each compiled entry with consistent public-import metadata and related
hosts, `MeetsContract` requires behavioral refinement, no exhaustion inside
headroom and an actual run witnessing each allowed cut.
:::

:::theorem "v2-upstream-composition" (parent := "contract") (owner := "root") (lean := "Fir.Compiler.Contract.SameIO, Fir.Compiler.Contract.UpstreamRefines, Fir.Compiler.Contract.Correct.compose")
Given a compiler correctness proof and the upstream refinement, the
composition preserves public I/O in order. Earlier Lean optimizations may
remove a panic report. FIR preserves each report that reaches Final Impure
LCNF. A reactive execution with only reports after a finite prefix becomes
silent when those reports are hidden.
:::

:::theorem "tier1-core-refinement" (parent := "frontier") (owner := "wasm32") (uses := "v2-compiler-goals, v2-source-preservation")
*Open obligation (Track C).* Prove `Correct` for the actual hosted Talos
model. Lift instruction simulations through the checker cuts, including
silent and reactive divergence, sticky reference counts, reset and reuse,
public I/O and the fixed primitive table. The {bpref "bits32-vertical-slice"}[vertical slice]
tests several behaviors on one compiled entry.
:::

:::theorem "tier1-coverage" (parent := "frontier") (owner := "wasm32") (uses := "v2-compiler-goals, wasm32-lower-correctness, target-backend")
*Open obligation (Track C).* Prove `Covers` for the concrete adapter and
export lookup. An accepted entry in a supported export set must compile
to a `CompiledArtifact` with a fixed export and ABI. The separate
`PublicImported` premise of correctness requires every declaration marked
as public I/O, apart from the designated panic operation, to remain imported.
:::

# Track D: Tier 2 closures and Tier 3 binary & resident linking

:::theorem "tier2-boxed-closure-refinement" (parent := "frontier") (owner := "wasm32") (uses := "tier1-core-refinement")
*Open obligation (Track D):* Extend `tier1-core-refinement` to `.pap` and
`.fvar` under-, exact-, and over-application using CakeML `closLang`-style local
boxed-ABI `HeapWF` invariants (keeping static dispatch tables purely inside
Wasm32 lowering).
:::

:::theorem "tier3-wasm-host-elimination" (parent := "frontier") (owner := "wasm32") (uses := "tier2-boxed-closure-refinement, resident-link-facts")
*Open obligation (Track D):* Prove Wasm-level resident host-import elimination
for private runtime primitives over arbitrary valid Talos Wasm modules,
including shared heap/global framing for re-entrant helpers (`lean_apply_n`,
recursive `lean_dec`), `elem` table remapping, and eliminating remaining
`partial def`s in `Fir/Wasm/Emit/Resident*.lean`.
:::

:::theorem "tier3-binary-end-to-end" (parent := "frontier") (owner := "wasm32") (uses := "tier3-wasm-host-elimination, wasm-binary-roundtrip, wasm-binary-transport")
*Open obligation (Track D):* Compose resident linking, `Binary/RoundTrip`,
`ClosedBinary`, and `Binary/Transport` to transport `ArtifactRefines` and
`NoExhaustionWithinHeadroom` all the way to emitted/decoded zero-import Wasm32
bytes (for private-primitive programs or explicit visible I/O channels).
:::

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
*Open obligation.* Establish `CompilerV2Goal` for the decoded Wasm32 binary
and the fixed private primitives. This requires the three clauses of
`MeetsContract` under the hypotheses of `Correct`, compilation coverage for
the supported domain and `SelfContained`. A proof for a single artifact
supplies evidence only for that artifact.
:::

:::proof "compiler-v2-refinement" (uses := "v2-source-preservation, wasm32-sticky-rc-runtime, wasm32-lower-correctness, bits32-vertical-slice, tier1-core-refinement, tier1-coverage, tier2-boxed-closure-refinement, tier3-wasm-host-elimination, tier3-binary-end-to-end, behavior-refines-trans")
Assemble Track A (source semantics and `HeapWF` preservation), Track B (Pure
Wasm32 layout, sticky RC, and total lowering), Track C (vertical slice, Tier 1
core refinement, and concrete coverage), and Track D (Tier 2 boxed closures and
Tier 3 Wasm-level host elimination + binary round-trip/transport), composing
passes via `Behavior.Refines.trans`.
:::
