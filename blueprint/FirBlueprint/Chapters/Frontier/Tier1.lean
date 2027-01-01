import Verso
import VersoManual
import VersoBlueprint
import FirBlueprint.Chapters.Frontier.Wasm32

open Verso.Genre Verso.Genre.Manual Informal
open Verso.Genre.Manual.InlineLean

set_option verso.blueprint.autoDeps true

#doc (Manual) "Track C: Vertical slice and Tier 1 unified refinement" =>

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

# Wasm32 compiler contract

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

:::definition "v2-compiler-goals" (parent := "contract") (owner := "root") (lean := "Fir.Compiler.Contract.Accepted, Fir.Compiler.Contract.PublicImported, Fir.Compiler.Contract.MeetsContract, Fir.Compiler.Contract.Correct, Fir.Compiler.Contract.Covers, Fir.Compiler.Contract.BinaryHonesty, Fir.Compiler.Contract.SelfContained, Fir.Compiler.Contract.BytesOnlyRuns, Fir.Compiler.Contract.Tier1Goal, Fir.Compiler.Contract.CompilerV2Goal")
`Tier1Goal` combines `Correct` for hosted Wasm32 with compilation coverage
(`Covers`). `CompilerV2Goal` requires `Correct`, `Covers` (allowing typed size
errors, such as a binary above `maxBinaryBytes = 256 MiB`), `SelfContained` (no
private imports in the decoded binary), and `BytesOnlyRuns` (target runs depend
only on `art.bytes` and `T.slots`, with `T.slots a = T.slots b` preserving warm
cache-slot names). For each compiled entry with consistent public-import
metadata and related hosts, `MeetsContract` requires behavioral refinement, no
exhaustion inside headroom, and an actual run witnessing each allowed cut.
`BinaryHonesty` is a separate statement about the size errors that `Covers`
allows: each one reports a limit that is really exceeded.
:::

:::theorem "v2-upstream-composition" (parent := "contract") (owner := "root") (lean := "Fir.Compiler.Contract.SameIO, Fir.Compiler.Contract.UpstreamRefines, Fir.Compiler.Contract.Correct.compose")
Given a compiler correctness proof and the upstream refinement, the
composition preserves public I/O in order. Earlier Lean optimizations may
remove a panic report. FIR preserves each report that reaches Final Impure
LCNF. A reactive execution with only reports after a finite prefix becomes
silent when those reports are hidden.
:::

# From checked instructions to target behaviors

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
In a compiled module of scalar chains the only emitted imports are declared
`.cacheSet` runtime operations for any nullary constants (none when every
declaration is parameterized), and the concrete host table always resolves.
For any accepted regular entry with a scalar result and any admissible oracle,
the structured Talos execution satisfies all three fixed-artifact obligations.
It returns at every initial cursor, leaving the heap and cache unchanged. An
exhaustion cut would require a path to a trapped import or an earlier failed
step. Both contradict the computed return. Compilation success and the
semantics of cache updates remain separate obligations.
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

:::theorem "v2-hosted-model" (parent := "frontier") (owner := "wasm32") (lean := "FirTalos.HostedSteps.reachedPrefix, FirTalos.HostedSteps.instanceCut, FirTalos.HostedSteps.hostedModel, FirTalos.HostedSteps.hostedModel.cut_real, FirTalos.HostedSteps.hostedModel.behaves_empty")
A choice of external callbacks, event interpretation and trap policy
determines a hosted target model. Live address maps implement the heap
boundary. Every valid cut has a structured path and a machine prefix
that reaches its final step. The failed import then produces exactly
the reported exhaustion. This result applies to arbitrary exports.
:::

:::theorem "v2-scalar-contract" (parent := "frontier") (owner := "wasm32") (lean := "FirTalos.HostedSteps.ScalarProgram.meetsContract")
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
Extends scalar-chain execution across cached ground and lazy nullary exports
as well as regular entries of arbitrary arity: every nullary non-void
non-erased scalar constant receives a dedicated cache slot and is routed
through `CachedExport.route`, `ScalarBody.run_frame` preserves surrounding
source `.cache` frames, and `ScalarProgram.meetsContract_nullary` and
`ScalarProgram.compile_meetsContract_anyArity` discharge `MeetsContract`
(for both warm cache hits and cold cache misses, non-vacuously witnessed on
`nullaryAnswerProgram`) and `PublicImported` for every compiled scalar export
regardless of arity.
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
*All four stages proved for the binary backend.*
Stages 1–3 of total compilation coverage ({bpref "v2-general-coverage"}[],
{bpref "v2-routed-coverage"}[], {bpref "v2-encode-coverage"}[]) are
unconditional, {bpref "v2-hosted-validate"}[] closes `.targetValidation`
unconditionally from any checked binary, and
{bpref "v2-link-coverage-general"}[] closes general core + closures Stage 4
coverage. {bpref "open-covers-stage4-link"}[] proves Stage 4 with external
primitives, and with it `Covers typedBinaryBackend`.
:::

:::proof "tier1-coverage" (uses := "v2-runtime-index, v2-direct-return, v2-scalar-chain, v2-hosted-abi, v2-export-body, v2-cache-route, v2-unreachable, v2-adapt-checked, v2-return-validation, v2-return-coverage, v2-scalar-coverage, v2-tailcall-validation, v2-general-coverage, v2-routed-coverage, v2-encode-coverage, v2-link-coverage-partial, v2-link-coverage-general, v2-hosted-validate, open-covers-stage4-link")
Combine Stages 1–3 (`GeneralCoverage`, `RoutedCoverage`, `EncodeCoverage`),
unconditional Talos physical validation ({bpref "v2-hosted-validate"}[]),
general core + closures Stage 4 ({bpref "v2-link-coverage-general"}[]), and
Stage 4 with external primitives ({bpref "open-covers-stage4-link"}[])
to establish total coverage.
:::
