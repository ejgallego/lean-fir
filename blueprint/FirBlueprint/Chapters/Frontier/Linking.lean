import Verso
import VersoManual
import VersoBlueprint
import FirBlueprint.Chapters.Frontier.Tier1

open Verso.Genre Verso.Genre.Manual Informal
open Verso.Genre.Manual.InlineLean

set_option verso.blueprint.autoDeps true

#doc (Manual) "Track D: Tier 2 closures and Tier 3 binary & resident linking" =>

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
Stage 4, which {bpref "open-covers-stage4-link"}[] proves. Remaining open work: dynamic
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
decisions, 16 `Nat` ↔ fixed-width conversions), and `Covers`
with the remaining dynamic `SmallRun`, allocating
external helper, and closure obligations.
:::

:::theorem "v2-joint-table-contract" (parent := "frontier") (owner := "wasm32") (lean := "FirTalos.Linking.Joint.All.entry, FirTalos.Linking.Joint.tableContract, FirTalos.Linking.Joint.Check.covers?, FirTalos.Linking.Joint.Check.Covered, FirTalos.Linking.Joint.Check.tableContract?, FirTalos.Linking.Joint.private_of_publicImported")
*Unified joint-table binary contract with closures (`JointAll`, `JointTheorem`,
`JointCheck`, `JointCorrect`):* `All.entry` unites the proved helper families.
The {ref "high-level-overview"}[overview] lists the operations that it covers,
computed from Lean. `SharesPaid` follows from `CallState`. The table joins
`ClosureEntry.pair` and warm/cold caches in one extensible theorem
(`Joint.tableContract`) over `callPrimitives` and `callHost`, paired with
diagnostic probe `Joint.Check.tableContract?` (premises checked by execution,
not a general proof). `Joint.correct_of_gaps` bridges `Joint.tableContract` to
`Correct binaryModel callPrimitives` across arbitrary related hosts,
discharging `PrivatePrimitives` via `private_of_publicImported` and
`WarmUnchanged` via `FirTalos.Linking.warmUnchanged`. The outside-call and
import proofs ({bpref "open-part3-imports-covered"}[]) leave only reachable
external helper coverage (`SourceFailure.Reaches (All.entry.scope m) m entry`)
in `FirTalos.Linking.Joint.Gaps` ({bpref "open-part3-public-io-and-privacy"}[]).
:::

:::theorem "v2-table-correct" (parent := "frontier") (owner := "wasm32") (lean := "FirTalos.Linking.Joint.tableCorrect, FirTalos.Linking.Joint.correct_of_tableCorrect, FirTalos.Linking.Joint.goal_of_gaps, FirTalos.Linking.Joint.goal_of_gaps_covered") (uses := "v2-joint-table-contract, open-part2-warm-unchanged, open-part3-bridge-to-correct")
*First goal, proved (`Joint.tableCorrect`):* the bytes behave like the source
for every accepted program that uses only proved helpers, for every entry and
every pair of related hosts. The only premise beyond those of `Correct` is
`Joint.Gaps`, which requires only that the table cover external declarations
reachable from the entry or a constant (`SourceFailure.Reaches`). Unreachable
external calls and unselected dead imports need no helper and carry no global
naming restriction. The program sweep measures how many programs satisfy
`Accepted` and `Gaps`. `Joint.goal_of_gaps` derives `CompilerV2Goal` from
`Gaps` for all accepted programs and `Covers typedBinaryBackend`.
`Joint.goal_of_gaps_covered` supplies the proof of `Covers`
({bpref "open-covers-stage4-link"}[]), so only `Gaps` is left.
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
