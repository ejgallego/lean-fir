import Verso
import VersoManual
import VersoBlueprint
import FirBlueprint.Chapters.Counterexamples
import Fir.LeanIR.Spec
import Fir.Compiler.Contract
import Fir.Compiler.Simulation.Ranked
import Fir.Compiler.GeneralCoverage
import Fir.Compiler.RoutedCoverage
import Fir.Compiler.EncodeCoverage
import Fir.Compiler.LinkCoverage
import Fir.Compiler.LinkCoverageGeneral
import Fir.Wasm.LowerInversion
import Fir.Compiler.HeapHeadroom
import Fir.Compiler.HeapResult
import Fir.Compiler.DirectResult
import Fir.Compiler.CacheCalls
import Fir.Compiler.CacheArity
import Fir.Compiler.EmptyStart
import Fir.Compiler.HeapBoxes
import Fir.Compiler.HeapConstructors
import Fir.Compiler.HeapPartialApply
import Fir.Compiler.PrimitiveString
import Fir.Compiler.LeafPrimitives
import Fir.Compiler.PrimitiveTable
import Fir.Compiler.PrimitiveHeap
import Fir.Compiler.PrimitiveHost
import Fir.Compiler.LiveBoundary
import Fir.Wasm.Concrete.SpecHeapRead
import FirTalos.Binary.CompilerImports
import FirTalos.Binary.CompilerExports
import FirTalos.Binary.CompiledDecode
import FirTalos.Binary.CompiledTransport
import FirTalos.Binary.CompiledAbi
import FirTalos.Binary.HelperExports
import FirTalos.Binary.CompiledEntry
import FirTalos.HostedBackend
import FirTalos.HostedSteps
import FirTalos.HostedAllocation
import FirTalos.HostedAllocateStep
import FirTalos.HostedBindings
import FirTalos.HostedConstants
import FirTalos.HostedConstructors
import FirTalos.HostedReads
import FirTalos.HostedTrace
import FirTalos.HostedContinuation
import FirTalos.HostedReturn
import FirTalos.HostedEntry
import FirTalos.HostedScalarPrefix
import FirTalos.HostedScalarModule
import FirTalos.HostedScalarNullary
import FirTalos.HostedNullaryContract
import FirTalos.HostedDirect
import FirTalos.HostedAdapterCoverage
import FirTalos.HostedBoxes
import FirTalos.HostedRuntimeLaws
import FirTalos.HostedExecution
import FirTalos.HostedCacheState
import FirTalos.HostedSlotted
import FirTalos.HostedModel
import FirTalos.HostedVoidEntry
import FirTalos.HostedUnslottedLazy
import FirTalos.HostedSimpleGround
import FirTalos.HostedWideContract
import FirTalos.Binary.LinkerGlobals
import FirTalos.Binary.MarkerLoopRuns
import FirTalos.Binary.ClosureEntry
import FirTalos.Binary.JointAll
import FirTalos.Binary.JointTheorem
import FirTalos.Binary.JointCorrect
import FirTalos.Binary.JointCheck
import FirTalos.Binary.SignatureGaps
import FirTalos.Binary.MainTheorem
import FirTalos.ReturnShape
import FirTalos.HostedReturnTypes
import FirTalos.HostedReturnInterface
import FirTalos.HostedReturnValidator
import FirTalos.HostedReturnCoverage
import FirTalos.HostedScalarCoverage
import FirTalos.HostedReadContract
import FirTalos.HostedReadResolver
import FirTalos.HostedReadModule
import FirTalos.HostedOracleBridge
import FirTalos.HostedOracleRelated
import FirTalos.HostedOracleTraps
import FirTalos.HostedImportSequence
import FirTalos.HostedIncrement
import FirTalos.HostedCases
import FirTalos.HostedCaseDefault
import FirTalos.HostedCaseParameter
import FirTalos.HostedCaseLowering
import FirTalos.HostedCaseContract
import FirTalos.HostedOperands
import FirTalos.HostedSegments
import FirTalos.Simulation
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
and a unique safe public behavior.
:::

:::theorem "v2-source-preservation" (parent := "frontier") (owner := "semantics") (lean := "Fir.LeanIR.Spec.checkTier1Ownership, Fir.LeanIR.Spec.Preserved, Fir.LeanIR.Spec.tier1_preservation, Fir.LeanIR.Spec.tier1_safe, Fir.LeanIR.Spec.RC.Report, Fir.LeanIR.Spec.RC.reports")
For every entry accepted by `checkTier1Ownership`, supply canonical entry
arguments, initial ownership and an admissible oracle. For any exclusivity
policy, `tier1_preservation` gives one sequence of ownership cuts for the
whole run. Each reachable state is owned, every continuing step has
`StepUse`, and a step to `goesWrong` implies a `ShapeGuard` at that state.
Ruling out those guards gives `tier1_safe`. The producer still owes the
data-shape facts, including exact constructor arity for erased `del`.

A call of `panicCore` is an ordinary step (`RC.reports`): it consumes the
message and returns the default with a share of its own. A message that is no
live string is a `ShapeGuard`. The check rejects a `del` of an object whose
number of fields it does not know.
:::

:::theorem "v2-ownership-loans" (parent := "frontier") (owner := "semantics") (lean := "Fir.LeanIR.Spec.RC.Anchored, Fir.LeanIR.Spec.RC.Here, Fir.LeanIR.Spec.RC.Body, Fir.LeanIR.Spec.RC.steady_anchored, Fir.LeanIR.Spec.RC.Stack.lift, Fir.LeanIR.Spec.RC.lend, Fir.LeanIR.Spec.RC.openField, Fir.LeanIR.Spec.RC.storeField, Fir.LeanIR.Spec.RC.delete, Fir.LeanIR.Spec.RC.passToken, Fir.LeanIR.Spec.RC.jumpConstant")
One invariant for a function body (`Body`, with `Here` for the current state)
covers borrowed values, open fields and calls. Every borrowed location has a
path from a held share through fields that are not open (`Anchored`).
`steady_anchored` keeps the loans of a step from facts that the checker
records about names, and `Stack.lift` keeps the loans of the callers.

Rules for single instructions build on it: a borrowed result of an import
(`lend`), taking a field out of an exclusive object and storing it back
(`openField`, `storeField`), freeing an object with a known number of fields
(`delete`), and passing a reset token or a constant to a join point
(`passToken`, `jumpConstant`).
:::

:::theorem "v2-ownership-closure-rules" (parent := "frontier") (owner := "semantics") (lean := "Fir.LeanIR.Spec.applyClosure_outcome, Fir.LeanIR.Spec.RC.PendingClosures, Fir.LeanIR.Spec.RC.closure_rules")
Ownership judgement rules for partial application and closure application
(`OwnershipClosure`): `applyClosure_outcome` classifies partial, exact, and
excess closure application at `.apply`, while `PendingClosures` and
`closure_rules` track shares held in pending application stacks across
recursive closure entries.
:::

:::theorem "v2-ownership-closures" (parent := "frontier") (owner := "semantics") (lean := "Fir.LeanIR.Spec.checkTier1Closures, Fir.LeanIR.Spec.checkTier1Closures_of_ownership, Fir.LeanIR.Spec.closures_preservation, Fir.LeanIR.Spec.checkTier1Wide, Fir.LeanIR.Spec.checkTier1Wide_of_closures, Fir.LeanIR.Spec.wide_preservation, Fir.LeanIR.Spec.checkTier1Erased, Fir.LeanIR.Spec.checkTier1Erased_of_wide, Fir.LeanIR.Spec.erased_preservation")
Extended Tier 1 ownership checkers (`OwnershipCheck`): `checkTier1Closures`
extends `checkTier1Ownership` to bodies building and applying closures
(`closures_preservation`); `checkTier1Wide` uses case-scrutinee representations
in wider checks (`wide_preservation`); and `checkTier1Erased` permits passing
local values at erased parameters (`erased_preservation`), all proved
parametrically at `bits32` and `bits64`.
:::

# Track B: Pure Wasm32 migration (retiring `wasm32-lean64`)

:::definition "wasm32-layout-without-promoted-tag" (parent := "frontier") (owner := "wasm32") (lean := "Fir.Wasm.Concrete.encodeTagged, Fir.Wasm.Concrete.allocateNatural, Fir.Wasm.Concrete.boxScalar, Fir.Wasm.Concrete.allocateConstructor")
Wasm32 uses four-byte object slots, a 32-byte runtime header and an i32
`USize`. Immediate naturals and nullary tags fit in 31 bits. Larger
naturals use counted limb arrays. `UInt32` always uses a heap box, and
small signed integers range from −2³⁰ through 2³⁰−1. The allocator rejects
oversized nullary tags. Legacy readers can still recognize old markers.
:::

:::theorem "wasm32-sticky-rc-runtime" (parent := "frontier") (owner := "wasm32") (lean := "Fir.Wasm.Bits32.RcWordRefines, Fir.Wasm.Bits32.incWord_refines, Fir.Wasm.Bits32.decWord_refines, Fir.Wasm.Bits32.frozen_absorbing, Fir.Wasm.Concrete.incrementReference_freezes, Fir.Wasm.Concrete.decrementReferenceOnce_frozen, FirTalos.Concrete.ResidentRelease.wp_liveReleaseProgram_frozen, FirTalos.Concrete.ResidentRelease.wp_decrementOnceProgram_frozen")
Sticky-frozen 32-bit header RC (`m_rc > 2^31 - 1`, canonical `0x80000000`,
leaving `flags` untouched) proved across `Fir.Wasm.Bits32.StickyRC`,
`Fir.Wasm.Concrete` (`incrementReference_freezes`, `decrementReferenceOnce_frozen`),
all four resident decrement sites plus `ResidentReferenceCount`, and `FirTalos`
(`wp_liveReleaseProgram_frozen`, `wp_decrementOnceProgram_frozen`).
:::

:::theorem "wasm32-lower-correctness" (parent := "frontier") (owner := "wasm32") (uses := "wasm32-layout-without-promoted-tag, wasm-validator-laws, wasm-private-validator-laws, v2-general-coverage")
*Largely discharged (Track B).* {bpref "v2-general-coverage"}[]
(`Fir.Compiler.GeneralCoverage`) proves total lowering, symbolic validation,
and direct self-tail elimination (`lower_ok_of_supported`,
`validateModule_ok_of_lower`, `lowerWithTailCalls_ok_of_accepted`, including
generated `apply_n` dispatchers) under explicit admission side-conditions
(`NoErasedCachedCalls`, `DirectErasedJumpsProgram`, `NoApplyNameCollision`),
leaving only resolution of those admission boundaries
({bpref "probe-general-coverage-admissions"}[]).
:::

:::theorem "v2-general-coverage" (parent := "frontier") (owner := "wasm32") (lean := "Fir.Compiler.GeneralCoverage.lower_ok_of_supported, Fir.Compiler.GeneralCoverage.validateModule_ok_of_lower, Fir.Compiler.GeneralCoverage.lowerWithTailCalls_ok_of_supported, Fir.Compiler.GeneralCoverage.lowerWithTailCalls_ok_of_accepted")
*Stage 1 of `Covers` (`GeneralCoverage`):* Proves that every supported
(and every accepted, under `NoErasedCachedCalls`, `DirectErasedJumpsProgram`,
and `NoApplyNameCollision`) Final Impure LCNF module lowers cleanly through
`Fir.Wasm.lower` (including generated `apply_n` dispatchers), passes
`validateModule`, and succeeds through `lowerWithTailCalls` without `cbv`
unfolding. The necessity of the three admission guards is witnessed in
{bpref "probe-general-coverage-admissions"}[].
:::

:::theorem "v2-routed-coverage" (parent := "frontier") (owner := "wasm32") (lean := "Fir.Compiler.RoutedCoverage.validateModule_of_route, Fir.Compiler.RoutedCoverage.route_ok_of_lowerWithTailCalls, Fir.Compiler.RoutedCoverage.routed_ok_of_supported, Fir.Compiler.RoutedCoverage.routed_ok_of_accepted, Fir.Compiler.RoutedCoverage.routed_entry_export_ready_of_accepted")
*Stage 2 of `Covers` (`RoutedCoverage`):* Proves that `CachedExport.route`
succeeds on every lowered/tail-eliminated module from Stage 1, preserves
symbolic `validateModule` and closure/initializer metadata, and leaves every
requested accepted entry export-ready (`routed_entry_export_ready_of_accepted`).
:::

:::theorem "v2-encode-coverage" (parent := "frontier") (owner := "wasm32") (lean := "Fir.Compiler.EncodeCoverage.encode_ok_of_validateModule, Fir.Compiler.EncodeCoverage.encode_ok_of_validated_closed, Fir.Compiler.EncodeCoverage.prepare_preserves_validateModule, Fir.Compiler.EncodeCoverage.routed_then_prepared_ok_of_accepted, Fir.Compiler.EncodeCoverage.prepared_then_routed_ok_of_accepted, Fir.Compiler.EncodeCoverage.compileBinaryArtifact_of_linked_valid")
*Stage 3 of `Covers` (`EncodeCoverage`):* Proves `BinaryNames.prepare`
preserves symbolic validation and cache guards in either order with export
routing (`routed_then_prepared_ok_of_accepted`,
`prepared_then_routed_ok_of_accepted`), proves `Fir.Wasm.Emit.encode` succeeds
on every validated closed module (`encode_ok_of_validated_closed`), and reduces
`compileBinaryArtifact` coverage directly to Stage 4 resident linking validity
(`compileBinaryArtifact_of_linked_valid`).
:::

## Mixed heaps and captured arguments

:::theorem "v2-heap-representation" (parent := "frontier") (owner := "wasm32") (lean := "Fir.Wasm.Concrete.SpecHeap.HeapRel.pack, Fir.Wasm.Concrete.SpecHeap.HeapRel.represents, Fir.Wasm.Concrete.SpecHeap.represents_module, Fir.Wasm.Concrete.SpecHeap.HeapRel.roomy_start")
An owned, closed heap with known layouts and at most one MiB of charged
storage has a concrete image. Packing bounds the cursor by the reserved
prefix plus the source charge. For a legal input on a small run this gives
a related start within the heap budget. The call stack and report buffer
still need their own bounds.
:::

:::theorem "v2-mixed-heap-steps" (parent := "frontier") (owner := "wasm32") (lean := "Fir.Wasm.Concrete.SpecHeap.HeapRel.inc, Fir.Wasm.Concrete.SpecHeap.HeapRel.dec, Fir.Wasm.Concrete.SpecHeap.HeapRel.read_string, Fir.Wasm.Concrete.SpecHeap.HeapRel.read_integer, Fir.Wasm.Concrete.SpecHeap.HeapRel.read_natural, Fir.Wasm.Concrete.SpecHeap.HeapRel.unbox, Fir.Wasm.Concrete.SpecHeap.HeapRel.oproj")
The same heap relation supports reads of strings, integers, naturals,
boxed scalars and constructor fields. Reference counting follows owned
fields in source order, including closure captures. A frozen count stays
frozen. These facts concern concrete operations on related cells.
:::

:::theorem "v2-heap-allocation" (parent := "frontier") (owner := "wasm32") (lean := "Fir.Wasm.Concrete.SpecHeap.Payload.progress, Fir.Wasm.Concrete.SpecHeap.Payload.cut_iff, Fir.Wasm.Concrete.SpecHeap.Payload.run_of_small, Fir.Wasm.Concrete.SpecHeap.HeapRel.ctor_of_charge")
A payload allocation succeeds, reaches a local heap cut, or overflows a
header field. The cut records the actual operation and remaining space.
For a charged allocation within the small-run bound the cursor has room.
The machine must still reach the allocation and classify the trap.
:::

:::theorem "v2-runtime-index" (parent := "frontier") (owner := "wasm32") (lean := "Fir.Compiler.Coverage.collectRuntimeOps_indexed, Fir.Compiler.Coverage.lowerWithTailCalls_indexed, Fir.Compiler.Coverage.lowerWithTailCalls_closure_tables, Fir.Compiler.Coverage.validateModule_of_lowerWithTailCalls_success")
Every runtime call in a fragment of a lowered function occurs in the
module's ordered table, including calls inside loops and either branch.
The self-tail-call pass preserves that table and the closure metadata.
Successful checked lowering gives a validated output. Proving success for
every supported input remains part of coverage.
:::

:::theorem "v2-closure-transfer" (parent := "frontier") (owner := "wasm32") (lean := "Fir.Wasm.Concrete.SpecHeap.ReadsLocals.arguments, Fir.Wasm.Concrete.SpecHeap.compiled_capture_operands, Fir.Wasm.Concrete.SpecHeap.HeapRel.step_pap, Fir.Wasm.Concrete.SpecHeap.HeapRel.step_apply")
For a partial application in a lowered body, related live locals supply
the captured words in the exact order of the emitted loads. The
{bpref "v2-runtime-index"}[operation table] supplies the descriptor lookup.
Allocation preserves the mixed heap relation under explicit bounds on
table size and heap use. For an application step, the concrete snapshot
transfers the captures before the source either allocates another closure
or calls the function, saving excess arguments in a frame. Execution of
the full generated dispatch sequence is still open.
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

:::definition "v2-target-model" (parent := "contract") (owner := "root") (lean := "Fir.Compiler.Contract.Primitives, Fir.Compiler.Contract.Interprets, Fir.Compiler.Contract.Hosts, Fir.Compiler.Contract.SmallRun, Fir.Compiler.Contract.Frugal, Fir.Compiler.Contract.TargetModel, Fir.Compiler.ValidCutIsReal")
A fixed table interprets private primitives (`Interprets`). The public host
remains arbitrary subject to the host relation (`Hosts`). A target model
supplies the artifact's heap representation, ABI, runs and resource cuts. Its
laws require totality, determinism, cache slots, representation of small known
heaps and headroom for small runs with a frugal host. The current thresholds
are 1 MiB of charged heap, 1,000 frames and 64 KiB of report records.
:::

:::definition "v2-compiler-goals" (parent := "contract") (owner := "root") (lean := "Fir.Compiler.Contract.Accepted, Fir.Compiler.Contract.PublicImported, Fir.Compiler.Contract.MeetsContract, Fir.Compiler.Contract.Correct, Fir.Compiler.Contract.Covers, Fir.Compiler.Contract.SelfContained, Fir.Compiler.Contract.BytesOnlyRuns, Fir.Compiler.Contract.Tier1Goal, Fir.Compiler.Contract.CompilerV2Goal")
`Tier1Goal` combines `Correct` for hosted Wasm32 with compilation coverage
(`Covers`). `CompilerV2Goal` requires `Correct`, `Covers` (allowing
`binaryTooLargeError` above `maxBinaryBytes = 256 MiB`), `SelfContained` (no
private imports in the decoded binary), and `BytesOnlyRuns` (target runs depend
only on `art.bytes` and `T.slots`, with `T.slots a = T.slots b` preserving warm
cache-slot names). For each compiled entry with consistent public-import
metadata and related hosts, `MeetsContract` requires behavioral refinement, no
exhaustion inside headroom, and an actual run witnessing each allowed cut.
:::

:::theorem "v2-upstream-composition" (parent := "contract") (owner := "root") (lean := "Fir.Compiler.Contract.SameIO, Fir.Compiler.Contract.UpstreamRefines, Fir.Compiler.Contract.Correct.compose")
Given a compiler correctness proof and the upstream refinement, the
composition preserves public I/O in order. Earlier Lean optimizations may
remove a panic report. FIR preserves each report that reaches Final Impure
LCNF. A reactive execution with only reports after a finite prefix becomes
silent when those reports are hidden.
:::

## From checked instructions to target behaviors

:::theorem "v2-direct-return" (parent := "frontier") (owner := "wasm32") (lean := "Fir.Wasm.validateFunction_ok_of_nodup, Fir.Compiler.Coverage.lowerDecl_supported_return_validated, Fir.Compiler.Coverage.lower_success_supported_return_checked")
A supported direct return lowers to a function accepted by the
production validator in every surrounding module. The proof establishes
identifier and label uniqueness against the original duplicate scan.
If the module lowers, that exact function occurs in its table. General
lowering and module-wide validation remain open.
:::

:::theorem "v2-scalar-chain" (parent := "frontier") (owner := "wasm32") (lean := "Fir.Compiler.Coverage.compileCode_let_checkInstructions, Fir.Compiler.Coverage.compileCode_scalarLiteralChain_checked, Fir.Compiler.Coverage.validateFunction_scalarLiteralLetChain, Fir.Compiler.Coverage.lowerDecl_code_success_fields, Fir.Compiler.Coverage.lowerDecl_supported_code_localIds_nodup, Fir.Compiler.Coverage.validateFunction_loweredScalarLiteralLetChain, Fir.Compiler.Coverage.validateFunction_loweredScalarLiteralLetChain_fromTables")
For any list of inline scalar bindings, the emitted constants, stores
and return pass the function validator given successful lowering,
literal emission and a compatible return lookup. Supported declaration
hygiene makes physical identifiers unique. The effective local table
then supplies each binding's slot in the production validator.
:::

:::theorem "v2-cache-route" (parent := "frontier") (owner := "wasm32") (lean := "Fir.Compiler.Coverage.cacheSet_fragment_of_compileLetValue, Fir.Compiler.Coverage.compileCode_cachedLet_fragment, Fir.Compiler.Coverage.lowerWithTailCalls_cacheSet_of_fragment, Fir.Wasm.Emit.CachedExport.route_success_of_guard, FirTalos.hostedBackend_route_success_of_lower_guard, FirTalos.hostedBackend_compiles_and_resolves_of_lower_guard")
Supported entries supply the function rows for export routing after
successful lowering. Routing succeeds if matching initializer rows each
have a singleton result and a registered cache store of that kind.
A compiled cached call supplies such a store in its enclosing function.
Extending this argument to every initializer and proving adaptation
success remain open.
:::

:::theorem "v2-unreachable" (parent := "frontier") (owner := "wasm32") (lean := "Fir.Wasm.checkInstruction_fallthrough_some_of_simple, Fir.Wasm.checkInstruction_fallthrough_none_of_unreachable, Fir.Wasm.checkInstructions_fallthrough_none_of_unreachable")
An ordinary instruction that validates from a live stack has a successor.
Checking an instruction or a list from an unreachable stack preserves
unreachability, including through structured control flow. Full validation
preservation under tail-call rewriting is discharged by
{bpref "v2-tailcall-validation"}[].
:::

:::theorem "v2-hosted-literals" (parent := "frontier") (owner := "wasm32") (lean := "Fir.Wasm.Concrete.SpecHeap.HeapRel.literal_call, FirTalos.HostedSteps.resolved_call, FirTalos.HostedSteps.all_literals, FirTalos.HostedSteps.LocalImage.assign, FirTalos.HostedSteps.literal_segment")
Each of the seven literal forms in a reachable small run takes two
target steps. The machine loads an immediate or calls the selected
runtime import, then writes the destination local. The proof supplies
an indexed segment with a related continuation, preserving the other
local bindings, operand stack, trace and world. It assumes successful
compilation, adaptation, host resolution, an aligned local frame, the
heap invariant and the stepper's observation law.
:::

:::theorem "v2-structured-runs" (parent := "frontier") (owner := "wasm32") (lean := "FirTalos.GenericTargetMachine.TraceRuns.total, FirTalos.GenericTargetMachine.TraceRuns.unique, FirTalos.GenericTargetMachine.completeWithTerminal, FirTalos.GenericTargetMachine.cut_is_real_or_wrong_with_terminal, FirTalos.GenericTargetMachine.cut_is_real_with_terminal")
The structured stepper has a unique behavior under an append-only trace
law that keeps the world fixed on silent steps. On an infinite path the
visible trace stabilizes or supplies every position of a reactive stream.
Every structured transition is executed or reports undefined behavior.
A reached import trap gives the classifier's result if no earlier step
went wrong. The classifier must identify an actual resource failure to
justify exhaustion.
:::

:::theorem "v2-public-paths" (parent := "frontier") (owner := "wasm32") (lean := "Fir.LeanIR.Spec.step_private_world, Fir.Compiler.Simulation.cofinalTracePath_behavior_refines, Fir.Compiler.Simulation.tier1Evidence_of_check, Fir.Compiler.Simulation.Tier1TraceSegmentSimulation.liftFiniteOutcome, Fir.Compiler.Simulation.Tier1PublicTraceSegmentSimulation.liftPath_public_behavior_refines, FirTalos.Simulation.publicSegmentPath_runsWithTraceOutcomeWithTerminal, FirTalos.Simulation.validCut_refines_publicSourcePath, FirTalos.HostedSteps.advanceOfTime")
One source step may span several target instructions. A successful local
execution gives a segment at any absolute machine index. Given related
endpoints and a nonempty segment for each step, concatenating the segments
constructs an infinite path. The public proof compares projected traces.
A private event can disappear while the next report remains visible.
Additional step, terminal and trap cases are needed for a complete simulation.
:::

:::theorem "v2-hosted-abi" (parent := "frontier") (owner := "wasm32") (lean := "FirTalos.hostedLookupExport_of_adapted_function, FirTalos.hostedCompiled_origin, FirTalos.hostedBackend_abi, FirTalos.hostedBackend_compiles_and_resolves_of_successful_stages")
For every successfully compiled hosted artifact, the source module check
implies that its exported ABI matches the declaration. The proof follows
the numeric lookup through the source map, cached export routing, tail-call
rewriting and the original declaration. Conversely, for supported entries,
successful lowering, routing and adaptation suffice to construct a compiled
artifact. All requested export lookups then follow from the function table.
:::

:::theorem "v2-export-body" (parent := "frontier") (owner := "wasm32") (lean := "Fir.Wasm.Emit.CachedExport.route_preserves_functionShape, FirTalos.HostedSteps.route_uncached")
Cache routing preserves the parameter and result types of each original
function. For names outside the cache list, the entire rewritten function
remains at its original index. The hosted lookup proof uses both results
to recover the source declaration and the lowered body.
:::

:::theorem "v2-binary-imports" (parent := "frontier") (owner := "wasm32") (lean := "FirTalos.Binary.CompilerImports.compileBinary_success_has_closed_encoded_module, FirTalos.Binary.CompilerImports.decodeWasmModule_imports_empty_of_encoded_closed, FirTalos.Binary.CompilerImports.compileBinary_success_decodedImportNames_empty, FirTalos.Binary.CompilerImports.binaryBackend_selfContained, FirTalos.Binary.CompilerImports.compileBinary_success_decodes_closed_of_roundTrip")
Successful binary compilation produces an encoded module with memory and
zero imports. Every successful decode of those bytes has zero imports.
The import projection returns an empty list on a decoding error. This
proves self-containment for a model using that projection. Positive
decoding for compiled binaries up to `maxBytes` is discharged by
{bpref "v2-compiled-decode"}[]; compilation coverage remains open.
:::

:::theorem "v2-hosted-constructor" (parent := "frontier") (owner := "wasm32") (lean := "Fir.Wasm.Concrete.SpecHeap.constructor_operands, FirTalos.HostedOperands.load_segment, FirTalos.HostedSteps.constructor_segment, FirTalos.HostedSteps.constructor_exhaustion")
For a checked reference constructor, the source fields determine the
actual sequence of operand loads. In a small run, one load per field
and two steps for the call and write reach a related continuation.
The proof uses successful lowering and host resolution, the local and
heap invariants and the target observation law. On a strict shortage
the same prefix reaches the actual failing import. A matched prefix to
the first load suffices to exclude earlier undefined behavior.
:::

:::theorem "v2-ranked-public-paths" (parent := "frontier") (owner := "wasm32") (lean := "Fir.Compiler.Simulation.RankedAdvance.ofSegment, Fir.Compiler.Simulation.RankedAdvance.append, Fir.Compiler.Simulation.cofinal_of_rank, Fir.Compiler.Simulation.path_of_intervals, Fir.Compiler.Simulation.tier1_ranked_public_refinement")
A source instruction can disappear during lowering. The simulation may
then repeat a target state at the same time if a natural number assigned
to the source strictly decreases. An infinite source path still reaches
every target time. Matching the public observations at the endpoints
suffices for both silent and reactive behavior. This argument needs an
advance proof for every running step of the source path.
:::

:::theorem "v2-hosted-observation" (parent := "frontier") (owner := "wasm32") (lean := "FirTalos.HostedTrace.targetStepWithTerminal_sound, FirTalos.HostedTrace.targetTraceStepLaw, FirTalos.HostedTrace.hostedTraceRuns_total, FirTalos.HostedTrace.hostedTraceRuns_unique")
For the hosted atomic operations, the structured control and frame
transitions preserve the host observations. If successful imported calls
extend the target trace and keep the world fixed when no event appears,
the stepper has a unique behavior. The next result supplies this
condition for a family of resolved imports.
:::

:::theorem "v2-hosted-import-law" (parent := "frontier") (owner := "wasm32") (lean := "FirTalos.HostedTrace.externalFn_return_law, FirTalos.HostedTrace.localControlRuntimeReturnLaw, FirTalos.HostedTrace.resolvedHostReturnLaw_of_localControlRuntimeOps, FirTalos.HostedTrace.resolvedImportedCallObservationLaw, FirTalos.HostedTrace.resolvedTargetTraceStepLaw, FirTalos.HostedTrace.resolvedHostedTraceRuns_total")
For modules whose runtime imports are all in the covered family, the
adapter and resolver identify the selected function for every call.
Successful external calls append their response. Literal, constructor,
projection, unbox and sharing operations keep the trace and world.
The resolved step law then gives a total run. Other runtime keys still
require their own return laws.
:::

:::theorem "v2-hosted-reads" (parent := "frontier") (owner := "wasm32") (lean := "FirTalos.HostedSteps.ReadAfter, FirTalos.HostedSteps.object_projection_segment, FirTalos.HostedSteps.usize_projection_segment, FirTalos.HostedSteps.scalar_projection_segment, FirTalos.HostedSteps.unbox_segment, FirTalos.HostedSteps.isShared_segment")
Object, word and scalar field projections, unboxing and the sticky
reference-count test each execute three instructions (`ReadAfter` captures the
post-read machine state). The proof connects the source read to the local
load, resolved host call and destination write. It needs a represented
receiver and successful compilation and adaptation. Object projection also
requires a value-producing destination.
:::

:::theorem "v2-hosted-prefix" (parent := "frontier") (owner := "wasm32") (lean := "Fir.Wasm.compileCode_let_inv, FirTalos.HostedSteps.CodeImage.advance_let, FirTalos.HostedSteps.CodeImage.elided, FirTalos.HostedSteps.CodeImage.advance_prefix")
Any nonempty finite sequence of the covered bindings and persistent
increments or decrements preserves the relation to the compiled suffix.
The initial relation supplies the lowered and adapted body, represented
locals, heap, addresses and observations. The proof recovers each
instruction split and its intermediate machine state. It uses a checked
small run, host resolution and the imported-call observation condition.
Persistent updates consume no instructions and decrease the source code size.
:::

:::theorem "v2-owned-return" (parent := "frontier") (owner := "wasm32") (lean := "Fir.Compiler.Contract.Same.of_live, Fir.Compiler.Contract.ResultRel.of_owned_return, Fir.Compiler.Contract.source_of_owned_return, Fir.Compiler.Contract.closed_final_of_no_owned, Fir.Compiler.Contract.owned_return_refines")
A reached return with closed ownership supplies the source termination
and the full result comparison. The ranking on live fields also covers
closure captures. Caller addresses survive through the address map.
This step needs the concrete heap and value relations and genuine,
matching cache contents. A final cut without owned roots is closed.
:::

:::theorem "v2-hosted-return" (parent := "frontier") (owner := "wasm32") (lean := "FirTalos.HostedSteps.returnedLane_physical, FirTalos.HostedSteps.CodeImage.return_at, FirTalos.HostedSteps.CodeImage.return_refines, FirTalos.HostedSteps.CodeImage.local_return_refines")
From a matched code boundary, the covered prefix can be followed by a
top-level return. Loading the local, returning, halting and reading the
result take four more steps. The combined proof covers immediate results,
empty caller shares, no cached constants, an empty target stack and no
enclosing frame. It assumes a kept result, successful source steps,
small-run bounds, successful adaptation and host resolution, and the
imported-call observation condition.
:::

:::theorem "v2-hosted-entry" (parent := "frontier") (owner := "wasm32") (lean := "FirTalos.HostedSteps.entry_locals, FirTalos.HostedSteps.regular_entry, FirTalos.HostedSteps.scalar_return, FirTalos.HostedSteps.compiled_function, FirTalos.HostedSteps.compiled_scalar_return")
For a compiled regular declaration whose export still has its directly
lowered body, the actual Talos lookup supplies the callee. Arguments
match the numeric slots and the source enters the body in two steps.
Given a covered prefix ending in a scalar return, the result guard is
impossible. A charged related start exists and every such start refines.
This uses the small-run bound, a legal input without caches or caller
shares, host resolution and the imported-call observation law. Arbitrary
initial cursors, transformed bodies and nested calls still need proofs.
:::

:::theorem "v2-string-live" (parent := "frontier") (owner := "wasm32") (lean := "Fir.Compiler.Primitives.stringDecEqLiveAgreement, Fir.Compiler.Primitives.liveMappedStringHeap_exists, Fir.Compiler.Primitives.stringDecEqOracleRel, Fir.Compiler.Primitives.StringDecEqSignature.domain, Fir.Compiler.Primitives.StringDecEqSignature.hosts")
The heap relation can map a dead location and a live string to the same
address. The host law therefore covers requests whose arguments reach live
objects only. A two-borrowed-object declaration then yields an admissible,
frugal host pair for the
String equality table. Composition across the full leaf primitive table is
discharged by {bpref "v2-leaf-primitive-table"}[] and
{bpref "v2-leaf-primitive-host"}[]; non-leaf primitives (such as arrays)
remain open.
:::

:::theorem "v2-live-boundary" (parent := "frontier") (owner := "wasm32") (lean := "Fir.Compiler.Primitives.HeapRel.restrictAtClosed, Fir.Compiler.Primitives.live_start_iff, Fir.Compiler.Primitives.live_roomy_start, Fir.Compiler.Contract.Accepted.externalCall")
At a closed call or return boundary, restricting a map to live locations
keeps every heap field, cache value and caller address represented.
Legal inputs and related target starts stay the same. This does not hold
inside a run: a live object can have an open field at an external call.
The host law therefore speaks about live arguments, and every external
call of an accepted program has them.
:::

:::theorem "v2-closed-runtime" (parent := "frontier") (owner := "wasm32") (lean := "Fir.Compiler.Contract.owned_return_noSlots_of_covered_roots, Fir.Compiler.Contract.owned_scalar_return")
When the runtime is unchanged and entry roots cover the returned roots,
the preserved ownership balance allows every field slot to close.
A scalar result adds no heap root. Caller shares can therefore remain
in the ownership accounting throughout a scalar call.
:::

:::theorem "v2-scalar-execution" (parent := "frontier") (owner := "wasm32") (lean := "FirTalos.HostedSteps.ScalarBody, FirTalos.HostedSteps.ScalarBody.unchanged, FirTalos.HostedSteps.ScalarBody.run, FirTalos.HostedSteps.direct_lowered, FirTalos.HostedSteps.direct_execution, FirTalos.HostedSteps.localBehaves, FirTalos.HostedSteps.direct_behavior")
A sequence of inline scalar literal bindings can return a parameter or
any earlier local. Tail-call rewriting leaves the function intact.
From entry into the body each binding takes one source step and two
target steps. Return and readout take one more source step and four
more target steps. The resolved, uncached export produces the same
scalar at every related start, without a small-run bound.
:::

:::theorem "v2-scalar-module" (parent := "frontier") (owner := "wasm32") (lean := "FirTalos.HostedSteps.ScalarProgram, FirTalos.HostedSteps.ScalarProgram.compiled, FirTalos.HostedSteps.cutAt, FirTalos.HostedSteps.localCut, FirTalos.HostedSteps.localCut.outcome, FirTalos.HostedSteps.direct_artifact_refines, FirTalos.HostedSteps.ScalarProgram.refines")
In a compiled module of scalar chains the actual import and initializer
tables are empty. For any accepted regular entry with a scalar result
and any admissible oracle, the structured Talos execution satisfies all
three fixed-artifact obligations. It returns at every initial cursor,
leaving the heap and cache unchanged. An exhaustion cut would require
a path to a trapped import or an earlier failed step. Both contradict
the computed return. Compilation success and the semantics of cache
updates remain separate obligations.
:::

:::theorem "v2-adapt-checked" (parent := "frontier") (owner := "wasm32") (lean := "FirTalos.HostedSteps.function_of_checked, FirTalos.HostedSteps.functions_of_checked, FirTalos.HostedSteps.adapt_of_checked, FirTalos.HostedSteps.adapt_or_targetError, FirTalos.HostedSteps.uncached_artifact_or_targetError, FirTalos.HostedSteps.ScalarProgram.artifacts_or_targetError")
The symbolic checker resolves locals, calls and labels even on unreachable
paths. Every validated function translates, including branches nested
under anonymous conditional frames. The adapter can still fail at the
Talos validator. For a supported export set without cached calls, that
is the only possible failure after successful lowering.
:::

:::theorem "v2-runtime-laws" (parent := "frontier") (owner := "wasm32") (lean := "FirTalos.HostedRuntimeLaws.runtimeHostReturnLaws, FirTalos.HostedRuntimeLaws.resolvedHostReturnLaw, FirTalos.HostedRuntimeLaws.resolvedTargetTraceStepLaw, FirTalos.HostedRuntimeLaws.resolvedHostedTraceRuns_total")
Every runtime function that the concrete resolver selects preserves the
trace and world on success. The external-call law handles visible
extensions. Every adapted module with a resolved environment therefore
has a maximal trace run from each machine state. This statement does
not require all possible runtime keys to have an implementation.
:::

:::theorem "v2-hosted-box" (parent := "frontier") (owner := "wasm32") (lean := "Fir.Wasm.Concrete.SpecHeap.BoxOutputFits.not_erased_void, Fir.Wasm.Concrete.SpecHeap.step_box, Fir.Wasm.Concrete.SpecHeap.compiled_box, FirTalos.HostedSteps.box_segment")
For a successful scalar boxing step, the source type constraint excludes
erased and void destinations. A local read, a resolved runtime call and
a local write reach the related continuation. This uses the source
annotation, charged heap, small run, operand image and observation law.
:::

:::theorem "v2-hosted-execution" (parent := "frontier") (owner := "wasm32") (lean := "FirTalos.HostedSteps.HostServices, FirTalos.HostedSteps.rawAt, FirTalos.HostedSteps.rawAt_total, FirTalos.HostedSteps.rawAt_unique, FirTalos.HostedSteps.rawAt_iff_local, FirTalos.HostedSteps.chargedBudgetIn.roomy")
The hosted machine has a unique maximal behavior for each export and
initial state. A missing function row or unresolved import gets stuck
before the first event. For a resolved row the machine uses the actual
entry frame. A small run and a frugal related host give a related start
within the heap charge under either `Hosting` mode (`chargedBudgetIn.roomy`).
:::

:::theorem "v2-decoded-exports" (parent := "frontier") (owner := "wasm32") (lean := "FirTalos.Binary.CompilerExports.compileBinary_success_has_linked_output, FirTalos.Binary.CompilerExports.decodeWasmModule_exports_eq_of_encode_success, FirTalos.Binary.CompilerExports.compileBinary_success_decoded_lookup_all_requested, FirTalos.Binary.CompilerExports.binaryBackend_decodedWasmLookup_compile_of_success, FirTalos.Binary.CompilerExports.decodedArtifact_iff")
For each requested entry, the backend with index lookup supplies an
artifact exactly when compilation produces bytes and Talos decodes them.
Decoding success forces the encoded export names and indices to fit.
The lookup returns a physical index and carries no signature evidence.
Bounded binary decoding and typed resident ABI preservation are discharged by
{bpref "v2-compiled-decode"}[] and {bpref "v2-compiled-binary-abi"}[];
binary compilation coverage remains open.
:::

:::theorem "v2-hosted-instance" (parent := "frontier") (owner := "wasm32") (lean := "FirTalos.HostedSteps.initializeInstance, FirTalos.HostedSteps.readInstance, FirTalos.HostedSteps.initializeInstance_empty, FirTalos.HostedSteps.readInstance_empty, FirTalos.HostedSteps.readInstance_slotted, FirTalos.HostedSteps.returnMachine_slotted, FirTalos.HostedSteps.instanceRuns, FirTalos.HostedSteps.instanceRuns_slotted")
Initialization restores filled slots in the host table and the Wasm
flag and value globals. A failed installation stops the call. Reading
the final store returns only declared cache names when all input names
are declared. An empty initializer table preserves the caller's cache
list and yields the ordinary entry store.
:::

:::theorem "v2-hosted-model" (parent := "frontier") (owner := "wasm32") (lean := "FirTalos.HostedSteps.reachedPrefix, FirTalos.HostedSteps.instanceCut, FirTalos.HostedSteps.hostedModel, FirTalos.HostedSteps.hostedModel.cut_real")
A choice of external callbacks, event interpretation and trap policy
determines a hosted target model. Live address maps implement the heap
boundary. Every valid cut has a structured path and a machine prefix
that reaches its final step. The failed import then produces exactly
the reported exhaustion. This result applies to arbitrary exports.
:::

:::theorem "v2-scalar-contract" (parent := "frontier") (owner := "wasm32") (lean := "FirTalos.HostedSteps.hostedModel.behaves_empty, FirTalos.HostedSteps.ScalarProgram.meetsContract")
For any compiled scalar module, an accepted regular entry with a scalar
result satisfies `MeetsContract` for every
admissible source oracle and every hosted service policy. No import is
called. The separate proof of general compiler correctness must relate
the physical callbacks to the target oracle, including public I/O,
private events and panic reports.
:::

:::theorem "v2-unary-input" (parent := "frontier") (owner := "wasm32") (lean := "Fir.Compiler.emptyInput_legal_and_relatedStart, Fir.Compiler.regularUnaryScalarInput_legal_and_relatedStart, FirTalos.HostedSteps.ScalarProgram.unary_terminates")
Empty memory supplies a related start for a nullary call with a matching
ABI. Regular entries require parameters. For a unary scalar signature
every matching scalar value supplies a legal input and a physical lane.
An accepted regular entry in a compiled scalar module then terminates
with a concrete result, empty trace and unchanged initial memory.
:::

:::theorem "v2-regular-cache" (parent := "frontier") (owner := "wasm32") (lean := "Fir.Compiler.CacheArity.regular_not_cached")
Regular declarations have at least one parameter. A checked application
uses exactly that many arguments. Even inside join points and case
alternatives, the nullary call collector therefore skips the regular
entry. Its compiled body survives cache routing in a mixed module.
:::

:::theorem "v2-return-validation" (parent := "frontier") (owner := "wasm32") (lean := "Fir.Compiler.Coverage.validateReturnTable, FirTalos.HostedSteps.checkReturnInterface, FirTalos.HostedSteps.checkReturnTypes, FirTalos.HostedSteps.validateReturns")
The symbolic validator accepts a closed table of independently valid
functions with unique names and no runtime operations. Injective export
spelling preserves uniqueness and every function index is in range.
For a parameter read followed by return, the Talos stack checker accepts
the selected physical type. The module validator checks every such row.
:::

:::theorem "v2-return-coverage" (parent := "frontier") (owner := "wasm32") (lean := "FirTalos.HostedSteps.ReturnProgram, FirTalos.HostedSteps.ReturnProgram.scalar, FirTalos.HostedSteps.ReturnProgram.regular, FirTalos.HostedSteps.ReturnProgram.lowered, FirTalos.HostedSteps.ReturnProgram.covers")
Suppose every declaration returns a parameter directly. Each declaration
lowers to one function and the checked tail-call pass leaves it unchanged.
The adapter resolves the physical parameter and result lanes, and Talos
accepts the generated module. Every accepted entry in a supported export
set therefore gets a compiled artifact. The result allows any number of
declarations and any supported choice of return parameter.
:::

:::theorem "v2-return-contract" (parent := "frontier") (owner := "wasm32") (lean := "FirTalos.HostedSteps.ReturnProgram.compile_meetsContract")
For an accepted entry returning a scalar in a supported direct-return
module, compilation supplies one artifact satisfying the public import
condition and `MeetsContract`. The artifact works for every hosted service
policy, admissible source oracle and target oracle. The proof derives the
regular entry classification from the checked metadata and the empty
initialization schedule.
:::

:::theorem "v2-scalar-coverage" (parent := "frontier") (owner := "wasm32") (lean := "Fir.Compiler.Coverage.scalarLocalLookup, Fir.Compiler.Coverage.lowerDecl_supportedScalarLiteralLetChain_row, FirTalos.HostedSteps.PhysicalScalar, FirTalos.HostedSteps.translatedScalar, FirTalos.HostedSteps.validateScalars, FirTalos.HostedSteps.ScalarProgram.lowered_of_rows, FirTalos.HostedSteps.ScalarProgram.lowered, FirTalos.HostedSteps.ScalarProgram.covers")
Every declaration may bind any number of inline scalar literals before
returning a local or parameter. Source support supplies both the lookup
in the final local table and the instructions for each binding. These
same facts prove symbolic validation and identify the code checked by
Talos. Every accepted entry in a supported export set compiles and resolves.
:::

:::theorem "v2-scalar-compiled-contract" (parent := "frontier") (owner := "wasm32") (lean := "FirTalos.HostedSteps.ScalarProgram.compile_meetsContract")
For a regular scalar entry, the artifact supplied by scalar coverage
satisfies the public import condition and the behavioral contract for
every hosted service policy, admissible source oracle and target oracle.
:::

:::theorem "v2-read-execution" (parent := "frontier") (owner := "wasm32") (lean := "FirTalos.HostedSteps.forward_step, FirTalos.HostedSteps.enum_step, FirTalos.HostedSteps.ReadBody, FirTalos.HostedSteps.ReadBody.run, FirTalos.HostedSteps.ReadBody.behavior")
A read-only body may mix literals, immediate constructor tags, field
projections, unboxing, sharing tests, persistent reference counts and
a jump passing one value to a local join. Each operation preserves the
same heap and the local correspondence needed by its continuation.
The final result is scalar or tagged.
:::

:::theorem "v2-read-contract" (parent := "frontier") (owner := "wasm32") (lean := "FirTalos.HostedSteps.OrdinaryTraps, FirTalos.HostedSteps.ReadBody.noExhaustion, FirTalos.HostedSteps.ReadBody.meetsContract")
In a compiled module with resolved imports and no initializer slots,
a regular read-only entry satisfies the contract for every legal input
when the fallback trap handler cannot report exhaustion. If a source
data guard fails, the wrong-prefix rule applies. An independent argument
excludes exhaustion on the physical path even in that case.
:::

:::theorem "v2-oracle-public-step" (parent := "frontier") (owner := "wasm32") (lean := "FirTalos.HostedSteps.externalImplOfOracle, FirTalos.HostedSteps.externalImport_execOne_success, FirTalos.HostedSteps.externalImport_targetStep_success, FirTalos.HostedSteps.externalImport_targetStep_publicStable_success")
For public replies that preserve heap and world, the selected import
calls the oracle adapter, returns the physical result, and records the
concrete event. Identifying that event with the source observation
requires the stated observer law. Each event records the response world,
so the observer can recover that value after subsequent calls.
:::

:::theorem "v2-tailcall-validation" (parent := "frontier") (owner := "wasm32") (lean := "Fir.Wasm.validateModule_replaceFunctions, Fir.Wasm.Emit.TailCall.validateFunction_rewriteFunction, Fir.Wasm.Emit.TailCall.eliminateDirectSelfCalls_total, Fir.Compiler.Coverage.lowerWithTailCalls_eq_of_valid, Fir.Compiler.Coverage.lowerWithTailCalls_success_iff")
For every module accepted by the symbolic validator, both modes of
the tail-call optimizer succeed with the same validated module.
Rewriting either tail position preserves normal control flow and can
add branches only to the fresh restart loop. The rewritten functions
retain their signatures, runtime operations and initializer tables.
Thus the checked compiler stage succeeds exactly when lowering succeeds
and its result passes symbolic validation.
:::

:::theorem "v2-hosted-case-arms" (parent := "frontier") (owner := "wasm32") (lean := "FirTalos.HostedSteps.CodeImage.scalarUInt8_twoCase_shape, FirTalos.HostedSteps.CodeImage.scalarUInt8_twoCase_first_segment, FirTalos.HostedSteps.CodeImage.scalarUInt8_twoCase_second_segment, FirTalos.HostedSteps.CodeImage.case_branch_return_one_label, FirTalos.HostedSteps.CodeImage.case_branch_return_two_labels, FirTalos.HostedSteps.CodeImage.scalarUInt8_twoCase_first_directReturn, FirTalos.HostedSteps.CodeImage.scalarUInt8_twoCase_second_directReturn")
From a matched two-constructor UInt8 case, the adapted comparisons
reach the selected arm. Given a successful source return step there,
the first arm reaches the target terminal after nine steps and the second
after fourteen. Both return the physical image of the source value.
:::

:::theorem "v2-related-oracle-step" (parent := "frontier") (owner := "wasm32") (lean := "FirTalos.HostedSteps.externalImport_targetStep_of_related, FirTalos.HostedSteps.ExternalOracleTrapLaw, FirTalos.HostedSteps.externalImport_targetStep_oracle_refusal, FirTalos.HostedSteps.externalImport_targetStep_oracle_panic, FirTalos.HostedSteps.externalImport_targetStep_of_oracleRel_refusal, FirTalos.HostedSteps.externalImport_targetStep_of_oracleRel_panic")
A successful public or reported call to related frugal oracles preserves
the heap relation and allocation bound, extends the address map and
updates the world. A local observation law identifies the event appended
by the hosted machine. Under a trap policy that recognizes the adapter's
errors, refusal and panic preserve the pre-call trace and world.
These statements concern a single selected import.
:::

:::theorem "v2-read-module-contract" (parent := "frontier") (owner := "wasm32") (lean := "FirTalos.Concrete.validatedResolverShapes_unconditional, FirTalos.Concrete.resolveHosts_ok_of_validated, FirTalos.HostedSteps.ReadProgram, FirTalos.HostedSteps.ReadProgram.meetsContract")
Symbolic validation fixes the runtime import prefix and external import
resolver shapes (covering both zero-result `void` and single-result externals),
allowing `resolveHosts_ok_of_validated` to instantiate concrete hosts whenever
each used runtime operation is supported. Every compiled `ReadProgram`
therefore resolves its hosts, has empty initializers, and satisfies
`MeetsContract` on every accepted regular read-only entry.
:::

:::theorem "v2-scalar-case-contract" (parent := "frontier") (owner := "wasm32") (lean := "FirTalos.HostedSteps.caseDefault_run, FirTalos.HostedSteps.caseDefault_lowered, FirTalos.HostedSteps.caseDefault_meetsContract, FirTalos.HostedSteps.ScalarCaseProgram, FirTalos.HostedSteps.ScalarCaseProgram.meetsContract")
A two-arm `UInt8` scalar `cases` with a default arm lowers cleanly to a
comparison and branch over parameters without imports or heap allocation.
`ScalarCaseProgram.meetsContract` proves `MeetsContract` for every accepted
regular entry in an import-free scalar-case module across every admissible
oracle and hosted service policy.
:::

:::theorem "v2-scalar-any-arity" (parent := "frontier") (owner := "wasm32") (lean := "FirTalos.HostedSteps.ScalarBody.run_frame, FirTalos.HostedSteps.ScalarProgram.meetsContract_nullary, FirTalos.HostedSteps.ScalarProgram.compile_meetsContract_anyArity")
Extends scalar-chain execution across ground and lazy nullary exports as well
as regular entries of arbitrary arity: `ScalarBody.run_frame` preserves
surrounding source frames (`.cache`), and
`ScalarProgram.compile_meetsContract_anyArity` discharges `MeetsContract`
and `PublicImported` for every compiled scalar export regardless of arity.
:::

:::theorem "v2-hosted-alloc-return" (parent := "frontier") (owner := "wasm32") (lean := "FirTalos.HostedSteps.CodeImage.advance_referenceConstructor, FirTalos.HostedSteps.CodeImage.referenceConstructor_return")
Lifts reference-constructor allocation into the `CodeImage` simulation at an
arbitrary matched code boundary: `advance_referenceConstructor` executes the
exact operand loads, allocation import, and destination write on the caller's
target clock, extending the heap relation and address map, and
`referenceConstructor_return` composes allocation with immediate return.
:::

:::theorem "v2-hosted-import-sequence" (parent := "frontier") (owner := "wasm32") (lean := "FirTalos.HostedSteps.PublicCalls, FirTalos.HostedSteps.PublicCalls.run")
Composes arbitrary finite sequences of returning public external imports where
each call consumes its predecessor's result, threading the evolving heap,
address map, world, and public observations through the hosted Wasm machine
while preserving the operand stack below the argument.
:::

:::theorem "v2-hosted-increment" (parent := "frontier") (owner := "wasm32") (lean := "FirTalos.HostedSteps.incrementStep_of_objectRel, FirTalos.HostedSteps.incrementStep_of_heapRel, FirTalos.HostedSteps.CodeImage.inc_hostInvocation_of_nonScalar, FirTalos.HostedSteps.CodeImage.inc_hostInvocation")
Connects nonpersistent reference-count `inc` instructions to the generated
hosted increment function for both object and checked erased (word-zero)
operands, preserving the heap relation at the same address map and frontier
within `CodeImage`.
:::

:::theorem "v2-leaf-primitive-table" (parent := "frontier") (owner := "wasm32") (lean := "Fir.Compiler.Primitives.leafMeaning, Fir.Compiler.Primitives.leafPrimitives, Fir.Compiler.Contract.Primitives.select, Fir.Compiler.Primitives.leafTable, Fir.Compiler.Primitives.scalarPrimitives, Fir.Compiler.Primitives.scalar_stringDecEq")
Constructs the private leaf-primitive table (`leafTable`, `scalarPrimitives`)
from Lean's own definitions over value contents (scalars, immediates, and
non-recursive leaf heap objects across `Nat`, `Int`, `UInt8`–`UInt64`, 32-bit
`USize`, `Char`, `String`, and `ByteArray`), discharging the `Primitives`
ownership, equivariance, and purity laws generically via `leafPrimitives`,
supporting table composition with `Primitives.select`, and agreeing with
`String.decEq`.
:::

:::theorem "v2-leaf-primitive-host" (parent := "frontier") (owner := "wasm32") (lean := "Fir.Compiler.Primitives.readObject_eq, Fir.Compiler.Primitives.allocateLeaf_placed, Fir.Compiler.Primitives.leafHost, Fir.Compiler.Primitives.leafHost_agrees, Fir.Compiler.Primitives.leafHost_room, Fir.Compiler.Primitives.leaf_hosts, Fir.Compiler.Primitives.scalar_hosts")
Implements a generic Wasm32 `TargetOracle` (`leafHost`) for any leaf-primitive
table by decoding declared argument types from linear memory (`readObject_eq`)
and allocating fresh leaf results within charged heap bounds
(`allocateLeaf_placed`, `leafHost_room`). `leaf_hosts` and `scalar_hosts`
prove `Hosts` for every module and public host without extra signature
assumptions.
:::

:::theorem "v2-hosted-void-entry" (parent := "frontier") (owner := "wasm32") (lean := "FirTalos.HostedSteps.mkInitialSimState_of_void_row, FirTalos.HostedSteps.slotted_implies_nonvoid, FirTalos.HostedSteps.compiled_meetsContract_of_void_regular, FirTalos.HostedSteps.compiled_meetsContract_of_protocol")
Eliminates the non-void ABI restriction (`(art.abi : HostedAbi).results ≠ []`)
from the hosted protocol contract: proves `slotted_implies_nonvoid` (slotted
cache initializers always return a singleton value) and
`compiled_meetsContract_of_void_regular` for `.void`-returning regular exports,
unifying regular (void and non-void) and requested slotted `closedLazy` exports
across export routing, self-tail elimination, and both `Hosting` modes.
:::

:::theorem "v2-hosted-unslotted-lazy" (parent := "frontier") (owner := "wasm32") (lean := "FirTalos.HostedSteps.persistAt_preserves_content, FirTalos.HostedSteps.same_of_persistAt, FirTalos.HostedSteps.mkInitialSimState_of_unslotted_lazy, FirTalos.HostedSteps.compiled_meetsContract_of_closedLazy_unslotted, FirTalos.HostedSteps.compiled_meetsContract_of_all_nonGround")
Eliminates `entry ∈ instanceSlots art.artifact` from the hosted protocol
contract (closing `FIR-BUG-wasm-none-unslotted-closed-lazy-persist`): proves
`Spec.persistAt` preserves cell liveness and payloads (`persistAt_preserves_content`,
`same_of_persistAt`), so a pre-persist target return (`rc = 1`) satisfies
`Contract.ResultRel` against the persisted source runtime (`rc = 0`).
`compiled_meetsContract_of_all_nonGround` covers every regular and every
`closedLazy` export (void or non-void, slotted or unslotted, warm or cold,
both `Hosting` modes).
:::

:::theorem "v2-hosted-unified-contract" (parent := "frontier") (owner := "wasm32") (lean := "FirTalos.HostedSteps.owned_groundReturn_of_accepted, FirTalos.HostedSteps.mkInitialSimState_of_simpleGround, FirTalos.HostedSteps.compiled_meetsContract_of_simpleGround, FirTalos.HostedSteps.compiled_meetsContract_hosted, FirTalos.HostedSteps.compiled_meetsContract_of_noInternalGround")
*Unconditional Tier 1 hosted contract (`compiled_meetsContract_hosted`):*
Covers *100% of `Accepted` (`checkTier1Wide ∧ Unrefined`) compiled exports* of
`FirTalos.hostedBackend`—`.regular`, `.closedLazy` (slotted and unslotted, warm
and cold), and `.simpleGround`; both valued and `.void`; with or without direct
self-tail rewrites; across both `Hosting` modes (`.frontier` and `.lists guard`)—
with zero `noGround` side-condition.
:::

:::theorem "tier1-core-refinement" (parent := "frontier") (owner := "wasm32") (tags := "count-1-steps") (lean := "FirTalos.HostedSteps.hosted_wide_correct")
*Discharged for `hostedModelIn` (completed witness for `count-1-steps`).*
`hosted_wide_correct` (consuming `OpenStepObligations` in
`HostedProtocolCold.lean:1928`, `ClosureShapes.Serves` instances in
`HostedClosureShapes.lean:59-63`, and {bpref "v2-hosted-unified-contract"}[])
proves all three clauses of `MeetsContract` for every `Accepted`
(`checkTier1Wide ∧ Unrefined`) compiled export of `FirTalos.hostedBackend`,
including closures and all three entry classes. Broadening `Accepted` by
removing `Unrefined` and resolving the public-report observer boundary are
tracked separately in {bpref "open-part1-unrefined-lowering"}[] and
{bpref "open-part1-public-report-boundary"}[].
:::

:::theorem "v2-link-coverage-partial" (parent := "frontier") (owner := "wasm32") (lean := "Fir.Compiler.LinkCoverage.reserveLocals_ok_of_prepared, Fir.Compiler.LinkCoverage.pruneToExports_ok_of_closed_noInit, Fir.Compiler.LinkCoverage.reserveRange_ok_of_linked_noBounds, Fir.Compiler.LinkCoverage.constructorField_helpers, Fir.Compiler.LinkCoverage.compileBinaryArtifact_ok_of_closed_scalar_accepted")
*Partial Stage 4 `Covers` (`LinkCoverage`):* Proves call-site scratch-local
reservation (`reserveLocals_ok_of_prepared`), dead-code pruning preservation
(`pruneToExports_ok_of_closed_noInit`), panic-report range reservation
(`reserveRange_ok_of_linked_noBounds`), constructor-field helper coverage, and
constructive end-to-end binary compilation for closed scalar `Accepted`
programs (`compileBinaryArtifact_ok_of_closed_scalar_accepted`).
:::

:::theorem "v2-link-coverage-general" (parent := "frontier") (owner := "wasm32") (lean := "Fir.Compiler.LinkCoverageGeneral.link_ok_of_general_core_accepted, Fir.Compiler.LinkCoverageGeneral.compileBinaryArtifact_ok_of_general_core_accepted, Fir.Compiler.LinkCoverageGeneral.generalCoreWitness_compiles")
*General core + closures Stage 4 `Covers` (`LinkCoverageGeneral`):* Proves that
every extern-free `Accepted` and `SupportedEntries` program with core-linkable
lowered operations links cleanly through `ResidentPanicReport.link` (including
cached constants, partial application and closure dispatch, constructors,
projections, and RC helpers), passes `validateModule`, has empty imports and
empty residual runtime operations, exports every requested entry, and yields
the exact success-or-`binaryTooLargeError` disjunction of
`compileBinaryArtifact` (`compileBinaryArtifact_ok_of_general_core_accepted`),
with positive non-vacuity witness `generalCoreWitness_compiles`.
:::

:::theorem "tier1-coverage" (parent := "frontier") (owner := "wasm32") (uses := "v2-compiler-goals, wasm32-lower-correctness, target-backend")
*Stages 1–3 and general core Stage 4 proved; external-family Stage 4 open.*
Stages 1–3 of total compilation coverage ({bpref "v2-general-coverage"}[],
{bpref "v2-routed-coverage"}[], {bpref "v2-encode-coverage"}[]) are
unconditional, {bpref "v2-hosted-validate"}[] closes `.targetValidation`
unconditionally from any checked binary, and
{bpref "v2-link-coverage-general"}[] closes general core + closures Stage 4
coverage. External-family Stage 4 `LinkCoverage` is tracked in
{bpref "open-covers-stage4-link"}[].
:::

:::proof "tier1-coverage" (uses := "v2-runtime-index, v2-direct-return, v2-scalar-chain, v2-hosted-abi, v2-export-body, v2-cache-route, v2-unreachable, v2-adapt-checked, v2-return-validation, v2-return-coverage, v2-scalar-coverage, v2-tailcall-validation, v2-general-coverage, v2-routed-coverage, v2-encode-coverage, v2-link-coverage-partial, v2-link-coverage-general, v2-hosted-validate, open-covers-stage4-link")
Combine Stages 1–3 (`GeneralCoverage`, `RoutedCoverage`, `EncodeCoverage`),
unconditional Talos physical validation ({bpref "v2-hosted-validate"}[]),
general core + closures Stage 4 ({bpref "v2-link-coverage-general"}[]), and
the open external-family Stage 4 obligation ({bpref "open-covers-stage4-link"}[])
to establish total coverage.
:::

# Track D: Tier 2 closures and Tier 3 binary & resident linking

:::theorem "v2-joint-closure-operations" (parent := "frontier") (owner := "wasm32") (lean := "FirTalos.Linking.Joint.ClosureEntry.pair, FirTalos.Linking.Joint.closurePair_take_operation, FirTalos.Linking.Joint.closurePair_project_operation, FirTalos.Linking.Joint.shared_begin, FirTalos.Linking.Joint.exclusive_begin, FirTalos.Linking.closureRetain_fold, FirTalos.Linking.compiled_match_take_row_increments")
For any external host, `ClosureEntry.pair` implements `closureMatches` and
`closureProj` under the joint table interface. The operation proofs recover
the helper rows from the compiled artifact. They require a joint site, the
helper store relation and permission to update the two application cells.
The idle and pending states record when the next projection can run.

On a shared hit the helper retains every owned capture in order, even when
several slots point to one child. A zero word is skipped. Erased slots count
toward ownership but contribute no projections. On an exclusive hit the last
projection returns the block to the recycler. The match does this immediately
if no projection is due. Misses and persistent hits use the same interface.
:::

:::theorem "tier2-boxed-closure-refinement" (parent := "frontier") (owner := "wasm32") (uses := "tier1-core-refinement")
The reusing host and the linked match and projection operations now agree
under the joint interface ({bpref "v2-joint-closure-operations"}[]).
The stale-global counterexample ({bpref "probe-closure-matches-obstructions"}[])
still applies to a store relation that leaves the two cells unconstrained.
The whole-program proof must carry the application state across the generated
dispatchers ({bpref "wasm-generated-apply-n"}[]) and all intervening calls.
:::

:::proof "tier2-boxed-closure-refinement" (uses := "v2-closure-transfer, probe-closure-matches-obstructions, v2-joint-closure-operations")
Compose the joint entry and the other helper operations in `JointContract`.
Establish the idle state at entry and when returning to ordinary helpers,
and preserve the pending region through the last projection.
:::

:::theorem "v2-binary-target-model" (parent := "frontier") (owner := "wasm32") (lean := "FirTalos.Binary.BinaryModel.typedBinaryBackend, FirTalos.Binary.BinaryModel.binarySlots, FirTalos.Binary.BinaryModel.binaryModel, FirTalos.Binary.BinaryModel.bytesOnly_binaryRuns, FirTalos.Binary.BinaryModel.binary_selfContained, FirTalos.Binary.BinaryModel.binaryModel_validCutIsReal, FirTalos.Binary.BinaryModel.compileBinaryArtifact_decodes, FirTalos.Binary.BinaryModel.binaryRuns_eq_translated")
Instantiates the concrete decoded-Wasm Tier 3 `TargetModel typedBinaryBackend`
(`binaryModel`): decodes `.wasm` bytes directly (`compileBinaryArtifact_decodes`),
implements D1 Option B warm cache-slot installation and pruned-slot readback
(`binarySlots`, closing `FIR-BUG-wasm-none-binary-model-warm-cache` and
`FIR-BUG-wasm-none-warm-cache-returned-list`), proves
`BytesOnlyRuns binaryModel` (`bytesOnly_binaryRuns`, for equal bytes and equal
`T.slots`), `SelfContained binaryModel` (`binary_selfContained`), unconditional
`ValidCutIsReal` (`binaryModel_validCutIsReal`), and exact execution transport
to `CompiledTransport.translated art.linked rows` (`binaryRuns_eq_translated`).
:::

:::theorem "v2-core-helpers-ship" (parent := "frontier") (owner := "wasm32") (lean := "FirTalos.Binary.CoreHelperStays.PureCoreHelper, FirTalos.Binary.CoreHelperStays.CoreHelper, FirTalos.Binary.CoreHelperStays.compiled_core_ships")
Proves that for every artifact produced by `compileBinaryArtifact`, all 15
proved core resident helper families—allocator, release/recycling helpers,
`incrementOnce`, `getTag`, `isShared`, read projections, setters, tag setters,
increments, constructors, partial applications, natural literals, scalar boxes
and unboxes, float boxes and unboxes, and UTF-8 string literals—satisfy
`PureCoreHelper`/`CoreHelper` and ship unchanged (up to `HelperStays.Same`)
in `art.linked.functions` (`compiled_core_ships`).
:::

:::theorem "v2-linker-live-globals" (parent := "frontier") (owner := "wasm32") (lean := "FirTalos.Linking.Table, FirTalos.Linker.Places, FirTalos.Linker.prune_ends, FirTalos.Linker.globalsOf, FirTalos.Linker.code_globals")
Tracks surviving globals (`Table.live`) and cache-slot remapping through
`ResidentDeadCode.pruneToExports`: `prune_ends` proves every surviving slot
keeps its constant and runtime globals remain contiguous behind surviving slots,
while `code_globals` proves validated code references only in-bounds module
globals.
:::

:::theorem "v2-binary-cache-marker" (parent := "frontier") (owner := "wasm32") (lean := "FirTalos.MarkerLoop.owned_loop, FirTalos.MarkerLoop.live_loop, FirTalos.Linking.Marking, FirTalos.Binary.HelperStays.MarkerShips, FirTalos.Linking.shipped_runs, FirTalos.Linking.marking_of_ships, FirTalos.Linking.marker_shipped, FirTalos.Linking.operation_cacheSet_object_placed, FirTalos.Linking.compiled_cacheSet_object")
Proves that the permanent-marking helper `markPersistentFunction` marks graphs
correctly in every form the linker can ship—including after direct self-tail
rewriting into a loop (`owned_loop`, `live_loop`, `shipped_runs`)—proves
`MarkerShips` for every compiled binary (`marker_shipped`), and discharges the
`floating` floor invariant for object-constant `cacheSet` operations
(`operation_cacheSet_object_placed`, `compiled_cacheSet_object`). Consumed by
{bpref "v2-binary-routed-constants"}[] to lift `initializers = #[]`.
:::

:::theorem "v2-binary-core-placed" (parent := "frontier") (owner := "wasm32") (lean := "FirTalos.Linker.GetTagCallersClean, FirTalos.Linking.operation_usizeProj_core, FirTalos.Linking.operation_usizeSet_core, FirTalos.Binary.NonAllocatingCoreContract.binaryMeetsContract_regular_nonAllocating, FirTalos.Binary.HelperStays.link_all_core, FirTalos.Linking.binaryMeetsContract_regular_or_ground_placed, FirTalos.Linking.binaryMeetsContract_regular_placed, FirTalos.Linking.placed_front_operations, FirTalos.Linking.binary_regular_placed_front")
*Cache-free decoded-Wasm 3-clause binary contract (`binaryMeetsContract_regular_or_ground_placed`):*
Combines all 13 non-allocating core ops and all 4 allocating core families
(`link_all_core`) with inline `getTag` scratch-local cleanliness
(`GetTagCallersClean`) to establish full 3-clause `MeetsContract binaryModel`
directly over decoded `.wasm` bytes for regular and `.simpleGround` entries
(both valued and `.void`) arbitrarily mixing all 17 core runtime families, with
zero `Layout`, `CoreOpSpec`, `ResidentOperations`, `NoReservedGetTagLocals`, or
`abi.results ≠ []` premises (under `initializers = #[]` and `unchanged`
checked-`.dec`). `binary_regular_placed_front` drops `unchanged` checked-`.dec`
using post-specialization import indices and void-inclusive headroom, leaving
only the 3 front-adaptation/tagged premises from `RuntimeDecrementBridge` (and
non-void result for the refinement clause).
:::

:::theorem "v2-binary-routed-constants" (parent := "frontier") (owner := "wasm32") (lean := "FirTalos.HostedSteps.validated_route_of_binary, FirTalos.HostedSteps.artifacts_of_binary_or_targetError, FirTalos.Linking.binaryMeetsContract_constants_compiled, FirTalos.Linking.binaryMeetsContract_constants_or_targetError")
*All-entry-classes binary contract with warm and cold constants (`binaryMeetsContract_constants_compiled`, `binaryMeetsContract_constants_or_targetError`):*
Lifts `initializers = #[]` completely by combining `MarkerShips`, the
`floating` floor invariant, warm `HostedStoreRel`, routed layout, and the
2-global-per-initializer emitter (`071aa7772`). Covers `.regular`,
`.closedLazy`, and `.simpleGround` entries (valued and `.void`) with cold and
caller-supplied warm object, scalar, and pruned constants under `noGround` and
`unchanged` checked-`.dec`. `HostedSteps.validated_route_of_binary` derives
routed symbolic validation directly from `compileBinaryArtifact`, and
`binaryMeetsContract_constants_or_targetError` eliminates the hosted
compilation premise down to a single Talos `.targetValidation` rejection
alternative.
:::

:::theorem "v2-binary-live-external-guard" (parent := "frontier") (owner := "wasm32") (lean := "FirTalos.Binary.ExternalOracleBridge.LiveCall, FirTalos.Binary.ExternalOracleBridge.liveTarget, FirTalos.Binary.ExternalOracleBridge.live_of_return")
Restricts the intermediate hosted proof machine to argument vectors backed by
a live source heap (`LiveCall`, `liveTarget`) while keeping binary execution
and public headroom on the unmodified scalar oracle: `live_of_return` recovers
live source argument evidence directly from the pre-call memory and decoded
lanes at every returning hosted call, preparing linked `Array.size` and
numeric helper proofs.
:::

:::theorem "v2-binary-external-words" (parent := "frontier") (owner := "wasm32") (lean := "FirTalos.Linking.binaryMeetsContract_regular_or_ground_with_externals, FirTalos.Linking.binaryMeetsContract_constants_words_via, FirTalos.Linking.binaryMeetsContract_constants_words, FirTalos.Linking.WordRuntimeImports, FirTalos.Linking.binaryMeetsContract_words_of_imports, FirTalos.Linking.binaryMeetsContract_words_of_bounds")
*Parametric private word/scalar external binary contract:* Extends
`MeetsContract binaryModel` beyond `RuntimeOnly` to modules mixing all 17 core
runtime families, cold and warm constants, and private non-allocating
word/scalar externals across all three entry classes.
`binaryMeetsContract_words_of_imports` derives `WarmUnchanged` from the absence
of checked-decrement imports and uses `scalarPrimitives.meaning`;
`binaryMeetsContract_words_of_bounds` discharges narrow `UInt8`/`UInt16`
argument range guards from declared source types while keeping headroom on
`scalarExternalTarget`; `binaryMeetsContract_constants_words_via` factors the
simulation through guarded or live-argument hosted oracles. Concrete
`HelperFacts` and `Installs` for fixed-width / `USize` (`LinkerFixedWidth`),
`Nat`/`Int` decisions (pending mirror/operand canonicality), `String`, and
`Array` remain open.
:::

:::theorem "v2-hosted-validate" (parent := "frontier") (owner := "wasm32") (lean := "FirTalos.HostedValidate.strictFlow_of_checked_binary, FirTalos.HostedValidate.artifacts_of_checked_binary, FirTalos.Linking.binaryMeetsContract_constants_of_binary")
*Unconditional hosted artifact recovery (`HostedValidate`):* Proves strict
physical stack flow across closure dispatch, generated `apply_n` fallbacks,
export routing, and tail rewriting (`strictFlow_of_checked_binary`),
eliminating the `.targetValidation` branch unconditionally
(`artifacts_of_checked_binary`). `binaryMeetsContract_constants_of_binary`
establishes full 3-clause `MeetsContract binaryModel` across all three entry
classes and warm/cold constants directly from the binary artifact alone.
:::

:::theorem "v2-runtime-decrement-adapt" (parent := "frontier") (owner := "wasm32") (lean := "FirTalos.Binary.RuntimeDecrementAdapt.front_adaptations_of_checked_binary, FirTalos.Binary.RuntimeDecrementAdapt.taggedKinds_id_of_smallRun, FirTalos.Binary.RuntimeDecrementAdapt.entry_taggedLocalsSmall_of_legal_related, FirTalos.Binary.RuntimeDecrementAdapt.taggedKinds_id_of_noTaggedSlots, FirTalos.Linking.binary_regular_placed_of_smallRun_allResults")
*Checked-decrement adaptation for all result shapes (`RuntimeDecrementAdapt`,
`RuntimeDecrementContract`):* Derives both pre- and post-release front
adaptations (`front_adaptations_of_checked_binary`) and initial-frame
tagged-local bounds (`entry_taggedLocalsSmall_of_legal_related`) directly from
the checked binary, covering both valued and `.void` results
(`binary_regular_placed_of_smallRun_allResults`). Only the dynamic
`DecrementPass.SmallRun` obligation remains when the release pass is active.
:::

:::theorem "v2-reset-reuse-placed" (parent := "frontier") (owner := "wasm32") (lean := "FirTalos.Binary.HelperStays.IsResetReuse, FirTalos.Binary.HelperStays.link_resetReuse, FirTalos.Binary.HelperStays.link_all_core_and_resetReuse, FirTalos.Linking.residentLinker_does_not_emit_reset, FirTalos.Linking.residentLinker_does_not_emit_reuse, FirTalos.Linking.binaryMeetsContract_regular_or_ground_placed_with_resetReuse, FirTalos.Linking.binary_regular_placed_front_with_resetReuse")
*Raw reset and reuse in closed code.* The linker leaves these two calls
unchanged. A surviving call would need an import slot in the closed module.
This excludes the call even when a pruned function introduced the import.

USize field reads and writes follow the non-allocating path in
{bpref "v2-binary-core-placed"}[]. The placement proof supplies real
helpers. The operation proofs check how each one runs on the related stores.
:::

:::theorem "v2-binary-fixed-width" (parent := "frontier") (owner := "wasm32") (lean := "FirTalos.Binary.LinkerFixedWidth.fixedWidth_scalarHelperOperation, FirTalos.Binary.LinkerFixedWidth.fixedWidth_known, FirTalos.Linking.binaryMeetsContract_fixedWidth_of_imports, FirTalos.Linking.binaryMeetsContract_fixedWidth_of_binary, FirTalos.Binary.ExternalWords.CheckedWidth, FirTalos.Binary.ExternalWords.checkedWidth_sound, FirTalos.Binary.ExternalWords.compileWidth")
*Concrete fixed-width & `USize` external binary contract (`LinkerFixedWidth`,
`ExternalFixedWidthContract`, `ExternalWidthAdmission`):* Proves helper
refinement and `ResidentLinker` placement for fixed-width and `USize` scalar
externals, establishes `MeetsContract binaryModel` directly from the checked
binary (`binaryMeetsContract_fixedWidth_of_binary`), and packages an executable
certified compiler `compileWidth : ... → Option (CheckedWidth ...)` returning a
`.wasm` artifact paired with its kernel-checked contract proof (exercised by
`widen_from_binary` and `CapturedWidth.combine`).
:::

:::theorem "v2-binary-array-size" (parent := "frontier") (owner := "wasm32") (lean := "FirTalos.Linking.arraySize_operation, FirTalos.Linking.size_helper_operation, FirTalos.Linking.sizeImport_of_source")
*`Array.size` binary helper linkage (`ExternalArraySize`):* Relates successful
private `Array.size` imports directly to the installed resident binary helper
(`arraySize_operation`, `size_helper_operation`, `sizeImport_of_source`).
:::

:::theorem "v2-binary-string-reads" (parent := "frontier") (owner := "wasm32") (lean := "FirTalos.Binary.LinkerStringRead.byteArrayRead_helperFacts, FirTalos.Binary.LinkerStringRead.byteArrayRead_installs, FirTalos.Binary.LinkerStringRead.stringRead_step_installs, FirTalos.Binary.StringReadContract.byteArrayRead_meetsContract, FirTalos.Binary.StringReadContractAll.ZeroPosReadDecl, FirTalos.Binary.StringReadContractAll.zeroPosRead_mixedPlacement, FirTalos.Binary.StringReadContractAll.zeroPosRead_meetsContract")
*All 7 zero-position `String` & `ByteArray` read externals (`LinkerStringRead`,
`StringReadContract`, `StringReadContractAll`):* Proves multi-helper `Rooted`
placement and universally quantified 3-clause `MeetsContract binaryModel` for
all seven non-allocating zero-position reads (`ByteArray.size`,
`ByteArray.uget`, `String.compare`, `String.decEq`, `String.decidableLT`,
`String.utf8ByteSize`, `String.length`) with zero `HelperFacts`, `Installs`,
`MixedPlacement`, or `Kept` hypotheses (`zeroPosRead_meetsContract`, plus
closed controls `ugetControl_meetsContract` and `stringEqControl_meetsContract`).
:::

:::theorem "v2-binary-nat-decisions" (parent := "frontier") (owner := "wasm32") (lean := "FirTalos.Linking.NatDecision.compiled_natDecision_ships, FirTalos.Binary.NatDecisionContract.CanonicalArgsAt, FirTalos.Binary.NatDecisionContract.binaryArtifactRefines_constants_natDecision, FirTalos.Binary.NatDecisionContract.binaryMeetsContract_natDecision_of_imports, FirTalos.Binary.NatDecisionContract.binaryMeetsContract_natDecision_canonical, FirTalos.Binary.NatDecisionContract.binaryMeetsContract_natDecision_immediate")
*`Nat` & `Int` decision primitives in binary modules (`LinkerNatDecision`,
`NatDecisionContract`):* Proves the resident `Nat`/`Int` decision helper group
ships unchanged (`compiled_natDecision_ships`) and discharges end-to-end
`MeetsContract binaryModel` across warm/cold constants under canonical
(`binaryMeetsContract_natDecision_canonical`) or immediate
(`binaryMeetsContract_natDecision_immediate`) operand representations.
:::

:::theorem "v2-binary-fixed-width-nat" (parent := "frontier") (owner := "wasm32") (lean := "FirTalos.Linking.FixedWidthNat.makeNatural_immediate, FirTalos.Linking.FixedWidthNat.makeNatural_large_of_oneLimb, FirTalos.Linking.FixedWidthNat.uint32ToNat_high_of_makeNatural, FirTalos.Linking.FixedWidthNat.usizeToNat_high_of_makeNatural, FirTalos.Linking.FixedWidthNat.uint64ToNat_of_makeNatural, FirTalos.Linking.FixedWidthNat.fixedWidthNat_mixedPlacement, FirTalos.Linking.FixedWidthNat.binaryMeetsContract_regular_or_ground_fixedWidthNat, FirTalos.Linking.Joint.OfBitVec.entry")
*`Nat` ↔ fixed-width conversions (`LinkerFixedWidthNat`,
`FixedWidthNatContract`, `JointOfBitVec`):* Proves immediate and one-limb heap
natural allocation (`makeNatural_immediate`, `makeNatural_large_of_oneLimb`) and
end-to-end `MeetsContract binaryModel` across the 12 borrowing `Nat` ↔
fixed-width conversions (`binaryMeetsContract_regular_or_ground_fixedWidthNat`),
together with `FirTalos.Linking.Joint.OfBitVec.entry` covering the 3
owned-argument `UInt{8,32,64}.ofBitVec` conversions with `ResidentRelease`
decrement. The repair and joint operation proof for `USize.repr` are recorded in
{bpref "probe-usize-repr-capacity-mismatch"}[].
:::

:::theorem "tier3-wasm-host-elimination" (parent := "frontier") (owner := "wasm32") (uses := "tier2-boxed-closure-refinement, resident-link-facts")
*Substantially discharged (Track D).* All 17 core `RuntimeOnly` helper
families, warm/cold object/scalar/pruned `cacheSet` constants, unconditional
hosted artifact recovery ({bpref "v2-hosted-validate"}[]), checked-decrement
front adaptation ({bpref "v2-runtime-decrement-adapt"}[]), unemitted
`.reset`/`.reuse` ops ({bpref "v2-reset-reuse-placed"}[]),
fixed-width & `USize` externals ({bpref "v2-binary-fixed-width"}[]),
`Array.size` ({bpref "v2-binary-array-size"}[]), all 7 zero-position
`String`/`ByteArray` reads ({bpref "v2-binary-string-reads"}[]), `Nat`/`Int`
decisions ({bpref "v2-binary-nat-decisions"}[]), and all 16 `Nat` ↔
fixed-width conversions ({bpref "v2-binary-fixed-width-nat"}[]) are proved
end-to-end in `binaryModel`.
Remaining open work: (1) dynamic `DecrementPass.SmallRun` for active release
specialization; (2) allocating `Nat`/`Int` arithmetic, multi-limb `String`
position ops and `Array` mutation helpers, plus whole-program composition of the
joint entries, including `USize.repr`; (3) preserve the joint closure
state across program control flow ({bpref "v2-joint-closure-operations"}[]).
:::

:::theorem "v2-compiled-decode" (parent := "frontier") (owner := "wasm32") (lean := "FirTalos.Binary.CompiledDecode.maxBytes, FirTalos.Binary.CompiledDecode.decodes_of_encoded, FirTalos.Binary.CompiledDecode.compileBinary_decodes, FirTalos.Binary.CompiledDecode.artifact_of_compileBinary, FirTalos.Binary.CompiledDecode.typedExportLookup, FirTalos.Binary.CompiledDecode.entry_resolves, FirTalos.Binary.CompiledDecode.typedArtifact_of_compileBinary")
Bounds source table sizes and instruction encodings by the emitted byte
length so every compiled binary up to `maxBytes` (256 MiB) decodes cleanly
(`compileBinary_decodes`), yielding both index-resolved and typed decoded
exports (`typedExportLookup`, `entry_resolves`,
`typedArtifact_of_compileBinary`).
:::

:::theorem "v2-compiled-transport" (parent := "frontier") (owner := "wasm32") (lean := "FirTalos.Binary.CompiledTransport.SameLookups, FirTalos.Binary.CompiledTransport.translated, FirTalos.Binary.CompiledTransport.agreement, FirTalos.Binary.CompiledTransport.initialStore_eq, FirTalos.Binary.CompiledTransport.run_eq, FirTalos.Binary.CompiledTransport.compileBinary_runs")
Shows that the adapter and binary encoder compute identical symbolic
validator control flow (`SameLookups`), establishing module agreement,
identical initial Talos stores (`initialStore_eq`), and exact execution
transport (`run_eq`, `compileBinary_runs`) from translated linked modules to
decoded binary bytes.
:::

:::theorem "v2-compiled-binary-abi" (parent := "frontier") (owner := "wasm32") (lean := "FirTalos.Binary.CompiledAbi.linkModule_keeps, FirTalos.Binary.CompiledAbi.requested_of_resolved, FirTalos.Binary.HelperExports.linkModule_available, FirTalos.Binary.CompiledEntry.entry_defined, FirTalos.Binary.CompiledEntry.binary_abi")
Proves that resident linking keeps every source function header intact
(`linkModule_keeps`), adds only `fir_`-prefixed helpers
(`linkModule_available`), guarantees every resolved requested entry has a
lowered body (`entry_defined`), and preserves the exact source-level ABI on
decoded binary exports (`binary_abi`).
:::

:::theorem "tier3-binary-end-to-end" (parent := "frontier") (owner := "wasm32") (uses := "tier3-wasm-host-elimination, wasm-binary-roundtrip, wasm-binary-transport")
*Substantially discharged (Track D).* {bpref "v2-binary-target-model"}[]
discharges `BytesOnlyRuns binaryModel` and `SelfContained binaryModel`;
{bpref "v2-hosted-validate"}[] closes `.targetValidation` unconditionally;
{bpref "v2-binary-routed-constants"}[], {bpref "v2-runtime-decrement-adapt"}[],
{bpref "v2-reset-reuse-placed"}[], {bpref "v2-binary-fixed-width"}[],
{bpref "v2-binary-array-size"}[], {bpref "v2-binary-string-reads"}[],
{bpref "v2-binary-nat-decisions"}[], and {bpref "v2-binary-fixed-width-nat"}[]
cover all 17 core runtime families, warm/cold constants, unemitted core ops,
and major concrete external families directly in `binaryModel`; and Stages 1–3
of `Covers` ({bpref "v2-general-coverage"}[], {bpref "v2-routed-coverage"}[],
{bpref "v2-encode-coverage"}[]) reduce total binary compilation coverage to
Stage 4 `LinkCoverage`. Remaining open work: Stage 4 `LinkCoverage`, dynamic
`SmallRun` checked-`.dec`, remaining allocating external families (`Nat`/`Int`
arithmetic, `String` position ops and `Array` mutation), composition of the
joint entries and the linked closure globals.
:::

:::proof "tier3-binary-end-to-end" (uses := "v2-binary-imports, v2-decoded-exports, v2-compiled-decode, v2-compiled-transport, v2-compiled-binary-abi, v2-binary-target-model, v2-core-helpers-ship, v2-linker-live-globals, v2-binary-cache-marker, v2-binary-core-placed, v2-binary-routed-constants, v2-binary-live-external-guard, v2-binary-external-words, v2-hosted-validate, v2-runtime-decrement-adapt, v2-reset-reuse-placed, v2-binary-fixed-width, v2-binary-array-size, v2-binary-string-reads, v2-binary-nat-decisions, v2-binary-fixed-width-nat, v2-general-coverage, v2-routed-coverage, v2-encode-coverage")
Compose import closure, bounded decoding, execution transport, preserved binary
export ABI, the concrete `binaryModel`, unconditional hosted artifact recovery,
all-entry-classes warm/cold constant linking, checked-decrement adaptation,
unemitted core op closure, concrete external helper contracts (fixed-width,
`Array.size`, 7 zero-position `String`/`ByteArray` reads, `Nat`/`Int`
decisions, 16 `Nat` ↔ fixed-width conversions), and Stages 1–3 of `Covers`
with the remaining Stage 4 `LinkCoverage`, dynamic `SmallRun`, allocating
external helper, and closure obligations.
:::

:::theorem "v2-joint-table-contract" (parent := "frontier") (owner := "wasm32") (lean := "FirTalos.Linking.Joint.All.entry, FirTalos.Linking.Joint.tableContract, FirTalos.Linking.Joint.Check.covers?, FirTalos.Linking.Joint.Check.Covered, FirTalos.Linking.Joint.Check.tableContract?, FirTalos.Linking.Joint.private_of_publicImported")
*Unified joint-table binary contract with closures (`JointAll`, `JointTheorem`,
`JointCheck`, `JointCorrect`):* `All.entry` unites unconditional `HelperEntry`
families—100% of pure fixed-width ops (including `UInt8.toNat`,
`UInt8.toBitVec`, and `UInt16.toNat`) plus `UInt32.decEq` (100% of
`word32Table`), all 16 IEEE-754 `Float` ops, 12 borrowing `Nat ↔ FixedWidth`
conversions plus all 3 owned-argument `UInt{8,32,64}.ofBitVec` conversions
(`JointOfBitVec`), 6 `Nat`/`Int` decisions, `Nat.{add, sub, mul, log2, land, lor,
shiftRight}`, 6 `Int` ops (`natAbs, neg, add, sub, negSucc, ofNat`), 6 `Array`
read ops plus `Array.{mkEmpty, emptyWithCapacity, push}` (growth, reuse,
reference updates, and marked OOM), `String.{compare, decEq, decidableLT,
utf8ByteSize, length, getUTF8Byte}`, `ByteArray.{size, uget, get,
emptyWithCapacity, push, copySlice}` (closing all 14/14 externs of real-world
`lean-zip:deflateStored` under `Joint.Check.tableContract? = .ok`, with
`SharesPaid` discharged unconditionally from `CallState`), all 5
`String.Pos.Raw.{get, isValid, next, prev, extract}`, and `USize.repr`—together with
`ClosureEntry.pair` and warm/cold caches in one extensible theorem
(`Joint.tableContract`) over `callPrimitives` and `callHost`, paired with
diagnostic probe `Joint.Check.tableContract?` (premises checked by execution,
not a general proof). `Joint.correct_of_gaps` bridges `Joint.tableContract` to
`Correct binaryModel callPrimitives` across arbitrary related hosts,
discharging `PrivatePrimitives` via `private_of_publicImported` and
`WarmUnchanged` via `FirTalos.Linking.warmUnchanged`. The import proof
({bpref "open-part3-imports-covered"}[]) leaves only external helper
coverage and the name condition in `FirTalos.Linking.Joint.Gaps`
({bpref "open-part3-public-io-and-privacy"}[]).
:::

:::theorem "v2-table-correct" (parent := "frontier") (owner := "wasm32") (lean := "FirTalos.Linking.Joint.tableCorrect, FirTalos.Linking.Joint.correct_of_tableCorrect, FirTalos.Linking.Joint.goal_of_gaps") (uses := "v2-joint-table-contract, open-part2-warm-unchanged, open-part3-bridge-to-correct")
*First goal, proved (`Joint.tableCorrect`):* the bytes behave like the source
for every accepted program that uses only proved helpers, for every entry and
every pair of related hosts. The only premise beyond those of `Correct` is
`Joint.Gaps`. The table must cover external declarations reachable from the
entry or a constant, plus any others called in a routed function. Every
external import must have a hierarchical name. The program sweep measures
how many programs satisfy `Accepted` and `Gaps`. `Joint.goal_of_gaps` derives `CompilerV2Goal` from `Gaps` for all
accepted programs and `Covers typedBinaryBackend`.
:::

:::theorem "v2-signature-gaps" (parent := "frontier") (owner := "wasm32") (lean := "FirTalos.Linking.Joint.SignatureGaps.utf8ByteSize, FirTalos.Linking.Joint.SignatureGaps.length, FirTalos.Linking.Joint.SignatureGaps.byteArraySize, FirTalos.Linking.Joint.SignatureGaps.getUTF8Byte, FirTalos.Linking.Joint.SignatureGaps.intNegSucc, FirTalos.Linking.Joint.SignatureGaps.uint8OfBitVec, FirTalos.Linking.Joint.SignatureGaps.uint32OfBitVec, FirTalos.Linking.Joint.SignatureGaps.uint64OfBitVec, FirTalos.Linking.Joint.SignatureGaps.byteArrayEmpty, FirTalos.Linking.Joint.SignatureGaps.byteArrayPush, FirTalos.Linking.Joint.SignatureGaps.byteArrayCopySlice")
*Lean `v4.37.1` signature coverage (`SignatureGaps`):* `All.entry` covers
the registered declarations at Lean's actual signatures, in every module
that declares them: the `.tagged` results of `String.utf8ByteSize`,
`String.length` and `ByteArray.size`, and the owned arguments of
`String.getUTF8Byte`, `Int.negSucc`, `UInt{8,32,64}.ofBitVec`, and
`ByteArray.{emptyWithCapacity, push, copySlice}`. Each has a
regression check through Lean's pipeline (`SignatureGaps.Pipeline`). `Int.ofNat`
is also proved at Lean's owned signature and wired into `All.entry`
({bpref "open-part3-helper-int-of-nat"}[]).
:::

:::theorem "v2-main-theorem-facade" (parent := "frontier") (owner := "wasm32") (lean := "FirTalos.Binary.MainTheorem.selfContained_binaryModel, FirTalos.Binary.MainTheorem.bytesOnlyRuns_binaryModel, FirTalos.Binary.MainTheorem.hosted_correct_unconditional, FirTalos.Binary.MainTheorem.covers_stage1_lowering, FirTalos.Binary.MainTheorem.covers_stage2_routing, FirTalos.Binary.MainTheorem.covers_stage3_prepare_encode, FirTalos.Binary.MainTheorem.covers_stage3_post_link_encode, FirTalos.Binary.MainTheorem.binary_constants_meetsContract, FirTalos.Binary.MainTheorem.binary_decrement_allResults_meetsContract, FirTalos.Binary.MainTheorem.binary_core_and_unemitted_meetsContract, FirTalos.Binary.MainTheorem.binary_fixedWidth_meetsContract, FirTalos.Binary.MainTheorem.binary_fixedWidthNat_meetsContract, FirTalos.Binary.MainTheorem.binary_stringRead_meetsContract, FirTalos.Binary.MainTheorem.binary_natDecision_meetsContract, FirTalos.Binary.MainTheorem.binary_natDecision_immediate_meetsContract, FirTalos.Binary.MainTheorem.binary_natLog2_mixedPlacement")
*Public facade toward `CompilerV2Goal binaryModel scalarPrimitives`
(`MainTheorem`):* Re-exports the proved top-level theorems with zero
hosted-artifact witness, zero `noGround` premise, and strictly standard Lean
kernel axioms (`[propext, Classical.choice, Quot.sound]`).
:::

# Open proof-strategy obligations (live five-count frontier)

Each open node below carries one strategy-count tag from
`docs/proof-strategy.md` (`count-1-steps` — witnessed complete by
{bpref "tier1-core-refinement"}[] — `count-1-hypotheses`, `count-2-passes`,
`count-3-helpers`, `count-3-hypotheses`, `count-covers`). Query live counts
directly from the built Blueprint via
`python3 scripts/proof_swarm.py counts --with-totals` or
`lake -d blueprint exe vbp query frontier compiler-v2-refinement`.

:::theorem "open-part1-unrefined-lowering" (parent := "frontier") (owner := "semantics") (tags := "count-1-hypotheses") (uses := "tier1-core-refinement")
*Part 1 domain widening (`count-1-hypotheses`):* `Unrefined` is currently inside
`Accepted` (`Fir/Compiler/Contract.lean:673`). Removing it broadens `Accepted`
by repairing erased-parameter lowering, replaying the same domain, and adding a
positive regression for erased references.
:::

:::theorem "open-part1-public-report-boundary" (parent := "frontier") (owner := "semantics") (tags := "count-1-hypotheses") (uses := "tier1-core-refinement")
*Part 1 statement boundary (`count-1-hypotheses`):* Resolve or scope the
public-report observer collision (`FIR-BUG-wasm-none-public-report-collision`)
for any public-I/O consumer path by carrying the observation from the reply.
:::

:::theorem "open-part2-warm-unchanged" (parent := "frontier") (owner := "wasm32") (tags := "count-2-passes") (lean := "FirTalos.Linking.warmUnchanged") (uses := "v2-joint-table-contract, v2-runtime-decrement-adapt")
*Part 2 pass refinement (`count-2-passes`, closed for Theorem B):* By maintainer
decision, `ResidentRelease.droppableKinds` was made empty for the proof of
{bpref "v2-table-correct"}[], so `specializeCheckedDecrementFunction` leaves every function unchanged
and `FirTalos.Linking.warmUnchanged` discharges `Gaps.unchanged`
unconditionally for every binary artifact. Re-enabling the `tagged`-local
decrement optimization later requires its semantic refinement proof.
:::

:::theorem "open-part3-helper-int-of-nat" (parent := "frontier") (owner := "wasm32") (tags := "count-3-helpers") (lean := "FirTalos.Linking.Joint.IntOfNat.entry") (uses := "v2-signature-gaps")
*Part 3 helper family (`count-3-helpers`, closed):*
`FirTalos.Linking.Joint.IntOfNat.entry` proves unconditional `All.entry`
membership of `Int.ofNat` at Lean's owned signature (`(x : tobject) → tobject`,
`borrow = false`) across immediate, one-limb, and multi-limb `Nat` operands
with free-list reuse, bump allocation, and marked OOM in both observing and
bounded runs.
:::

:::theorem "open-part3-helper-wide-nat-div-mod-pow" (parent := "frontier") (owner := "wasm32") (tags := "count-3-helpers") (uses := "v2-joint-table-contract")
*Part 3 helper family (`count-3-helpers`):* Resolve tight-margin headroom for
wide `Nat.div`, `Nat.mod`, and `Nat.pow` (production selection with private
workspace vs. headroom charge) and prove linked `All.entry` membership with
room and exhaustion bounds.
:::

:::theorem "open-part3-helper-int-mul" (parent := "frontier") (owner := "wasm32") (tags := "count-3-helpers") (lean := "FirTalos.Linking.Joint.IntMul.entry") (uses := "v2-joint-table-contract")
*Part 3 helper family (`count-3-helpers`, closed):*
`ResidentNatMultiplication.integerFunction` multiplies signed integers directly
(word-product fast path + Comba wide path with zero boxed `Nat` intermediates,
resolving the `Int.mul (-2^30) 1` transient frontier bump), and
`FirTalos.Linking.Joint.IntMul.entry` proves unconditional `All.entry`
membership across immediate, 1-limb, and multi-limb `Int` operands with
free-list reuse, bump allocation, and marked OOM in both observing and bounded
runs.
:::

:::theorem "open-part3-helper-float-and-nat-staged" (parent := "frontier") (owner := "wasm32") (tags := "count-3-helpers") (lean := "FirTalos.Linking.Joint.NatShiftLeft.entry") (uses := "v2-joint-table-contract")
*Part 3 helper families (`count-3-helpers`, closed):*
`ResidentNatArithmetic.shiftLeftFunction` shifts directly into a single
exact-size allocation without materializing `2^right`, and
`FirTalos.Linking.Joint.NatShiftLeft.entry` integrates arbitrary-precision
`Nat.shiftLeft` unconditionally into `All.entry` across zero, immediate,
1-limb, multi-limb, and `≥ 2^35` overflow-cap OOM cases (completing all staged
helper families alongside all 16/16 IEEE-754 `Float` ops, Comba `Nat.mul`,
`Nat.{log2, land, lor, shiftRight}`, `String.Pos.Raw.{next, prev, extract}`,
and `USize.repr`).
:::

:::theorem "open-part3-helper-container-writes" (parent := "frontier") (owner := "wasm32") (tags := "count-3-helpers") (uses := "v2-joint-table-contract")
*Part 3 helper families (`count-3-helpers`):* `Array.{mkEmpty,
emptyWithCapacity, push}` and `ByteArray.{emptyWithCapacity, push, copySlice}`
(source/host semantics, `< 2^31` cap + tail-zeroing/overlap proofs, and linked
`HelperEntry` coverage in `All.entry` including growth, reuse, ref updates, and
marked OOM, covering 14/14 externs of `lean-zip:deflateStored`) are landed.
Remaining work wires the remaining `Array` (`set`, `uset`, `pop`, `swap`, `mk`,
`replicate`, `toList`), `String`, and `ByteArray` constructor/write helpers
into `All.entry`, plus any additional resident externals prioritized by the
real-program sweep.
:::

:::theorem "open-part3-bridge-to-correct" (parent := "frontier") (owner := "wasm32") (tags := "count-3-hypotheses") (lean := "FirTalos.Linking.Joint.meetsContract_of_gaps, FirTalos.Linking.Joint.correct_of_gaps") (uses := "v2-joint-table-contract, v2-binary-target-model")
*Part 3 top-level bridge (`count-3-hypotheses`, closed):*
`Joint.meetsContract_of_gaps` and `Joint.correct_of_gaps` bridge
`Joint.tableContract` directly to `Correct binaryModel callPrimitives` across
arbitrary related hosts. With `FitsHeadroom` keyed to the source host, the
memory certificate no longer depends on the target host and `Gaps.certificate`
is eliminated.
:::

:::theorem "open-part3-imports-covered" (parent := "frontier") (owner := "wasm32") (tags := "count-3-hypotheses") (lean := "FirTalos.Linking.CheckedRuntime.allowed_of_lower, FirTalos.Linking.Joint.runtimeImport_covered, FirTalos.Linking.Joint.importsCovered_iff, FirTalos.Linking.Joint.Gaps.imports") (uses := "v2-joint-table-contract")
*Part 3 import coverage is proved from external coverage.*
For every accepted program that compiles, `Joint.runtimeImport_covered`
classifies every runtime row as a core operation, a cache write or a closure
operation. The proof follows checked code and generated apply functions
through lowering. It needs no `Supported` premise. Given reachable external
coverage, `Joint.importsCovered_iff` reduces `ImportsCovered` exactly to
`Gaps.outside`. The theorem `Gaps.imports` supplies this result to
`Joint.meetsContract_of_gaps`.
:::

:::theorem "open-part3-public-io-and-privacy" (parent := "frontier") (owner := "wasm32") (tags := "count-3-hypotheses") (uses := "v2-joint-table-contract")
*Part 3 external coverage & public I/O (`count-3-hypotheses`,
`Gaps.externals` and `Gaps.outside`):* `Joint.private_of_publicImported` derives
`PrivatePrimitives` from `PublicImported` and `SelfContained` for every
compiled binary artifact. `Gaps.externals` requires hierarchical names for
all external imports and table entries for the declarations in `CanEnter`.
`Gaps.outside` requires a helper for any other external import called by a
routed function, even in code unreachable from the chosen entry. An import
outside `CanEnter` with no such call needs no helper. For reached `panicCore` calls,
`Joint.application_refines` now derives hosted trap replay from source
`.unreach` or earlier exhaustion via `HostedFailure.hosted_unreach` (other
wrong-shape faults remain excluded per
`bugs/FIR-BUG-contract-report-before-wrong-shape.md`),
`PanicCoreService.observing_operations` (`PanicCoreOperation`) supplies
guarded observing-mode reporting rows for both closure modes, and
`PanicCoreService.binary_unreachable_of_reports` (`PanicCoreReplay`) consumes
them to establish `MatchesWrongPrefix` on the actual binary. Remaining steps
for `tableCorrect` inclusion: proving the `ReportArgs` guard on reached calls,
bounded-mode report accounting, and wiring into `tableCorrect`. Also open: a
table entry for every external that an accepted program can enter (the
`count-3-helpers` nodes), and the host relation for public I/O imports beyond
self-contained binaries.
:::

:::theorem "open-covers-stage4-link" (parent := "frontier") (owner := "wasm32") (tags := "count-covers") (uses := "v2-encode-coverage, v2-link-coverage-partial, v2-link-coverage-general")
*Coverage Stage 4 (`count-covers`):* General core + closures Stage 4 `Covers`
is proved in {bpref "v2-link-coverage-general"}[]
(`Fir.Compiler.LinkCoverageGeneral.compileBinaryArtifact_ok_of_general_core_accepted`,
covering cached constants, closures, constructors, projections, and RC
helpers). Remaining work extends Stage 4 `LinkCoverage` to programs with
resident external primitive declarations (`All.entry`), yielding the full
success-or-`binaryTooLargeError` disjunction in `Covers typedBinaryBackend`.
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
*Open obligation.* Establish `CompilerV2Goal binaryModel callPrimitives`
(`Correct binaryModel callPrimitives ∧ Covers typedBinaryBackend ∧ SelfContained binaryModel ∧ BytesOnlyRuns binaryModel`).
`SelfContained binaryModel`, `BytesOnlyRuns binaryModel`, Tier 1
`hosted_wide_correct` ({bpref "tier1-core-refinement"}[]), the unified
`Joint.tableContract` and `Joint.correct_of_gaps` bridge
({bpref "v2-joint-table-contract"}[], {bpref "open-part3-bridge-to-correct"}[]),
the first goal `Joint.tableCorrect` ({bpref "v2-table-correct"}[]),
`FirTalos.Linking.warmUnchanged` ({bpref "open-part2-warm-unchanged"}[]), all
five registered Lean `v4.37.1` signatures ({bpref "v2-signature-gaps"}[]),
`Int.ofNat`, `Int.mul`, and `Nat.shiftLeft` ({bpref "open-part3-helper-int-of-nat"}[],
{bpref "open-part3-helper-int-mul"}[], {bpref "open-part3-helper-float-and-nat-staged"}[]),
and Stages 1–3 + closed-scalar Stage 4 `Covers` ({bpref "v2-main-theorem-facade"}[],
{bpref "v2-link-coverage-partial"}[]) are kernel-proved. Until Verso Blueprint
computes open conditions directly from Lean, `FirTalos.Linking.Joint.Gaps` is
the authoritative reference for open linking conditions. Closing the remaining
open obligations ({bpref "open-part1-unrefined-lowering"}[],
{bpref "open-part1-public-report-boundary"}[],
{bpref "open-part3-helper-wide-nat-div-mod-pow"}[],
{bpref "open-part3-helper-container-writes"}[],
{bpref "open-part3-public-io-and-privacy"}[], and
{bpref "open-covers-stage4-link"}[]) completes the goal.
:::

:::proof "compiler-v2-refinement" (uses := "v2-source-preservation, wasm32-sticky-rc-runtime, wasm32-lower-correctness, bits32-vertical-slice, tier1-core-refinement, tier1-coverage, tier2-boxed-closure-refinement, tier3-wasm-host-elimination, tier3-binary-end-to-end, v2-joint-table-contract, v2-table-correct, v2-main-theorem-facade, open-part1-unrefined-lowering, open-part1-public-report-boundary, open-part2-warm-unchanged, open-part3-helper-int-of-nat, open-part3-helper-wide-nat-div-mod-pow, open-part3-helper-int-mul, open-part3-helper-float-and-nat-staged, open-part3-helper-container-writes, open-part3-bridge-to-correct, open-part3-imports-covered, open-part3-public-io-and-privacy, open-covers-stage4-link, behavior-refines-trans")
Assemble source preservation, Pure Wasm32 lowering and sticky RC, Tier 1 hosted
simulation ({bpref "tier1-core-refinement"}[]), the unified joint-table binary
contract ({bpref "v2-joint-table-contract"}[]), and Stages 1–3 `Covers`
({bpref "v2-main-theorem-facade"}[]) with the tagged five-count open
obligations to discharge `CompilerV2Goal`.
:::
