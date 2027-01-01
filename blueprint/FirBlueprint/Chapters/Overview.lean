import Verso
import VersoManual
import VersoBlueprint
import FirBlueprint.Chapters.Metadata

open Verso.Genre Verso.Genre.Manual Informal

#doc (Manual) "High-Level Overview of FIR" =>
%%%
tag := "high-level-overview"
%%%

FIR is a verified compiler backend from Lean 4's captured
{bpref "lcnf_phase_program"}[Final Impure Lean Compiler Normal Form (LCNF)] to
self-contained, executable Pure Wasm32 (`.wasm`) binaries. Every proof is
checked by the Lean `v4.37.1` kernel using strictly the three standard kernel
axioms (`propext`, `Classical.choice`, `Quot.sound`), while keeping the source
operational semantics, executable static checker, and CompCert/CakeML
behavioral refinement algebra parametric in {bpref "word-size-arch"}[`WordSize`]
(`bits32` and `bits64`) so future `arm64` and `x86_64` backends reuse the exact
same specification and upstream composition theorem.

This chapter gives a self-contained overview of the compiler pipeline, top-level
specification, three-tier proof architecture, four-stage coverage architecture,
trusted computing base (TCB), and the single-source *Five-Count Proof Strategy
Scorecard* (synced at commit `ddbbbb2d9`, queryable via
`python3 scripts/proof_swarm.py counts` and `lake -d blueprint exe vbp query`).

# Compiler pipeline (`Final Impure LCNF → .wasm ≤ 256 MiB`)

The production binary compiler `Fir.Compiler.Contract.compileBinaryArtifact`
transforms a checked {bpref "lcnf_phase_program"}[`ImpureProgram`] and requested
export list into a self-contained `.wasm` binary (rejecting outputs above
`maxBinaryBytes = 256 MiB` with `binaryTooLargeError`) in six verified stages:

```
Final Impure LCNF (Spec.checkModule / Spec.checkTier1Ownership)
  │
  ▼  1. Fir.Wasm.lower (+ generated apply_n dispatchers)
Symbolic Wasm32 module (zero partial defs, validated)
  │
  ▼  2. TailCall.eliminateDirectSelfCalls
Direct self-tail calls rewritten to constant-stack loops
  │
  ▼  3. BinaryNames.prepare
Source symbols escaped from fir_* resident helper namespace
  │
  ▼  4. CachedExport.route  +  ResidentPanicReport.link
        (ResidentLinker.linkModule + ResidentDeadCode.pruneToExports)
Exported constants routed through 2-global cache slots; private runtime
& primitive imports replaced by resident helpers; panic ring buffer
installed; dead functions & globals pruned
  │
  ▼  5. Binary.encode (Fir.Wasm.Emit.encode, ≤ 256 MiB)
Self-contained .wasm ByteArray (zero private imports)
```

:::table +header
*
  * Stage
  * Lean implementation
  * Verified properties & Blueprint nodes
*
  * 0. Capture & static check
  * `Fir.LeanIR.Spec.checkModule`, `Spec.checkTier1Ownership`
  * Executable typing on 443/443 corpus entries ({bpref "typed-impure-program-checker"}[]), ownership & field-loan preservation ({bpref "v2-source-preservation"}[], {bpref "v2-ownership-loans"}[], {bpref "v2-ownership-closures"}[]).
*
  * 1. Lowering & `apply_n`
  * `Fir.Wasm.lower`, `Fir.Wasm.applyFunctions`
  * Total lowering with zero `partial def`s ({bpref "wasm-total-lower"}[]), synthesized `fir_apply.<n>` closure dispatchers ({bpref "wasm-generated-apply-n"}[]), symbolic validation laws ({bpref "wasm-validator-laws"}[]).
*
  * 2. Tail-call elimination
  * `Fir.Wasm.Emit.TailCall.eliminateDirectSelfCalls`
  * Total on symbolically validated modules; preserves signatures, runtime tables, and closure tables ({bpref "v2-tailcall-validation"}[], {bpref "v2-general-coverage"}[]).
*
  * 3. Binary name prep
  * `Fir.Wasm.Emit.BinaryNames.prepare`
  * Protects source identifiers from colliding with `fir_*` resident helpers while preserving wire export names and symbolic validation ({bpref "v2-encode-coverage"}[]).
*
  * 4. Routing & resident linking
  * `CachedExport.route`, `ResidentPanicReport.link` (`ResidentLinker`, `ResidentDeadCode`)
  * Routes exported constants through 2-global cache slots ({bpref "v2-cache-route"}[], {bpref "v2-routed-coverage"}[]); installs resident memory, allocator, RC, primitive helpers, and panic ring buffer; prunes dead code ({bpref "resident-link-facts"}[], {bpref "v2-core-helpers-ship"}[], {bpref "v2-linker-live-globals"}[]).
*
  * 5. Binary encoding
  * `Fir.Wasm.Emit.encode` (`Binary.encode`)
  * Emits `.wasm` bytes ≤ 256 MiB with exact byte-level round-trip decoding and execution transport into Talos ({bpref "wasm-binary-roundtrip"}[], {bpref "v2-compiled-decode"}[], {bpref "v2-compiled-transport"}[], {bpref "v2-encode-coverage"}[]).
:::

# Specification and main theorem

The public verification goal is {bpref "compiler-v2-refinement"}[], stating
`CompilerV2Goal binaryModel callPrimitives` ({bpref "v2-compiler-goals"}[])—a
four-way conjunction over the decoded-bytes target model `binaryModel`
({bpref "v2-binary-target-model"}[]) and the ownership-aware primitive table
`callPrimitives` (`Fir/Compiler/OwnedArguments.lean`, extending
`scalarPrimitives` in `Fir/Compiler/PrimitiveTable.lean` via `callRoute` to
also answer consuming `Array.push` and lent `Array.{mkEmpty,
emptyWithCapacity}`, {bpref "v2-leaf-primitive-table"}[]):

```
CompilerV2Goal binaryModel callPrimitives  :=
    Correct       binaryModel callPrimitives
  ∧ Covers        typedBinaryBackend
  ∧ SelfContained binaryModel
  ∧ BytesOnlyRuns binaryModel
```

* *`Correct binaryModel callPrimitives`:* For every `Accepted` module entry,
  consistent `PublicImported` metadata, and related source/target hosts,
  `MeetsContract` holds: (1) CompCert/CakeML 5+1 backward behavioral refinement
  ({bpref "artifact-refines"}[]: `terminates`, `definedFail`, exact
  `silentDiverges`, pointwise `reacts` streams, `goesWrong` retaining the
  pre-UB visible trace prefix, and run-evidenced `exhausted`);
  (2) {bpref "no-exhaustion-within-headroom"}[] for legal inputs on small runs
  (≤ 1 MiB charged heap, ≤ 1,000 frames, ≤ 64 KiB report buffer) with a frugal
  host; and (3) `ValidCutIsReal` ensuring every permitted exhaustion cut is
  backed by an actual machine prefix reaching a trapping resource check.
* *`Covers typedBinaryBackend`:* Every `Supported` module compiles to a binary
  artifact resolving all requested entries (allowing only `binaryTooLargeError`
  when the encoded `.wasm` exceeds 256 MiB).
* *`SelfContained binaryModel`:* Every decoded binary artifact has zero private
  imports (`decodedImportNames = []`).
* *`BytesOnlyRuns binaryModel`:* Target execution depends strictly on the
  decoded `art.bytes` and cache-slot table `T.slots` (with
  `T.slots a = T.slots b`), never on companion symbolic modules or proofs.
* *Upstream composition ({bpref "v2-upstream-composition"}[]):* Given an
  upstream `Lean → Final Impure LCNF` proof `UpstreamRefines` (owned by FRO
  colleagues), `Correct.compose` composes via heterogeneous transitivity
  ({bpref "behavior-refines-trans"}[]) to yield `SameIO`—preserving every
  public I/O interaction in order from Lean source to decoded Wasm32 execution.
* *Leaf primitive specification ({bpref "v2-leaf-primitive-table"}[],
  {bpref "v2-leaf-primitive-host"}[]):* `scalarPrimitives`
  (`Fir/Compiler/PrimitiveTable.lean`) defines Lean's private leaf primitives
  (`Nat`, `Int`, `UInt8`–`UInt64`, 32-bit `USize`, `Char`, `String`,
  `ByteArray`) directly from Lean's own operations and pairs them with a
  generic Wasm32 `leafHost` oracle.

# Three-tier proof architecture

FIR decomposes whole-compiler verification into three cleanly separated tiers
so lowering semantics, low-level Wasm helper correctness, and linker/binary
transport never tangle in one monolithic simulation:

:::table +header
*
  * Tier
  * Abstraction boundary & key invariants
  * What it proves
*
  * *Tier 1: Hosted compiler simulation*
  * `Fir.LeanIR.Spec.step` simulated against `FirTalos.hostedBackend` over an ideal Concrete-hosted runtime (`Hosting.frontier` or free-list-aware `Hosting.lists CallGuard.strict`).
  * Proves all 3 clauses of `MeetsContract` for 100% of `Accepted` compiled exports (`.regular`, slotted/unslotted `.closedLazy`, `.simpleGround`, valued and `.void`, with or without self-tail rewriting) under `noGround` ({bpref "v2-hosted-unified-contract"}[]), and recovers hosted artifacts unconditionally from checked binaries ({bpref "v2-hosted-validate"}[]).
*
  * *Tier 2: Resident helper refinement*
  * `HostedStoreRel` (relating hosted Talos stores, report ring buffers, and surviving cache globals) paired with free-list-aware `MemRel` (`Fir/Compiler/ReuseBoundary.lean`, tracking canonical headers, free lists, and allocation cursors).
  * Proves each resident Wasm helper refines its ideal hosted runtime operation or leaf primitive: allocator, recycling release, sticky-frozen RC, constructors, scalars, strings, numbers, cache-marking loops ({bpref "v2-binary-cache-marker"}[]), checked-decrement adaptation ({bpref "v2-runtime-decrement-adapt"}[]), and resident primitive families ({bpref "v2-binary-fixed-width"}[], {bpref "v2-binary-string-reads"}[], {bpref "v2-binary-nat-decisions"}[], {bpref "v2-binary-fixed-width-nat"}[]).
*
  * *Tier 3: Binary linking, placement & transport*
  * `Maker` / `Known` / `Rooted` placement discipline (`OperationCode.lean`, `HelperStays.lean`), `Table.live` global tracking, `BinaryRoundTrip`, `CompiledDecode`, and `CompiledTransport`.
  * Proves resident helpers ship unchanged through `ResidentLinker` steps and `ResidentDeadCode.pruneToExports` ({bpref "v2-core-helpers-ship"}[], {bpref "v2-linker-live-globals"}[]), proves compiled binaries ≤ 256 MiB decode cleanly with matching ABI ({bpref "v2-compiled-decode"}[], {bpref "v2-compiled-binary-abi"}[]), and transports linked execution directly to decoded `.wasm` bytes in `binaryModel` ({bpref "v2-binary-target-model"}[]).
:::

# Four-stage `Covers` architecture

Total compilation coverage (`Covers typedBinaryBackend`) is factored into four
composable stages matching the production pipeline:

:::table +header
*
  * Stage
  * Module & Blueprint node
  * Status at `68976fe37`
  * Proved theorem surface
*
  * Stage 1
  * `Fir/Compiler/GeneralCoverage.lean` ({bpref "v2-general-coverage"}[])
  * *Proved*
  * `lower_ok_of_supported`, `validateModule_ok_of_lower`, `lowerWithTailCalls_ok_of_supported`, `lowerWithTailCalls_ok_of_accepted` (covering generated `apply_n` functions), plus 3 kernel-checked admission counterexamples ({bpref "probe-general-coverage-admissions"}[]).
*
  * Stage 2
  * `Fir/Compiler/RoutedCoverage.lean` ({bpref "v2-routed-coverage"}[])
  * *Proved*
  * `validateModule_of_route`, `route_ok_of_lowerWithTailCalls`, `routed_ok_of_supported`, `routed_ok_of_accepted`, `routed_entry_export_ready_of_accepted`.
*
  * Stage 3
  * `Fir/Compiler/EncodeCoverage.lean` ({bpref "v2-encode-coverage"}[])
  * *Proved*
  * `prepare_preserves_validateModule`, `routed_then_prepared_ok_of_accepted`, `prepared_then_routed_ok_of_accepted`, `encode_ok_of_validated_closed`, `compileBinaryArtifact_of_linked_valid`.
*
  * Stage 4
  * `Fir/Compiler/LinkCoverageGeneral.lean` ({bpref "v2-link-coverage-general"}[], {bpref "open-covers-stage4-link"}[])
  * *General core + closures proved; externals open*
  * `link_ok_of_general_core_accepted`, `compileBinaryArtifact_ok_of_general_core_accepted`, `generalCoreWitness_compiles` prove `ResidentPanicReport.link` + validation + encoding for extern-free `Accepted` core+closures modules; external-family Stage 4 `Covers` remains open.
:::

# Trusted Computing Base (TCB)

FIR enforces a strict boundary between what is mechanically verified by the
Lean kernel and what remains in the TCB ({ref "proof-scope"}[]):

## Kernel-proved (outside the TCB)

* Checked in Lean `v4.37.1` with *strictly* the three standard kernel axioms
  `[propext, Classical.choice, Quot.sound]` ({bpref "v2-core-axiom-audit"}[],
  verified by `make check`, `make talos-check`, and `make blueprint-targets`).
* *Zero* `sorry`, `admit`, `native_decide`, or `ofReduceBool` across `Fir/`,
  `integration/talos/FirTalos/`, and all non-draft Blueprint target modules.
* Covers executable module & ownership checking, total lowering and `apply_n`
  synthesis, direct self-tail-call rewriting, binary name preparation, cached
  export routing, resident helper implementations and linking, dead-code
  pruning, `.wasm` binary encoding, and byte-level decoding transport into
  `binaryModel`.

## Trusted assumptions (inside the TCB)

1. *Lean 4 kernel and upstream `Lean → Final Impure LCNF` compiler:* Upstream
   compilation from Lean source to captured Final Impure LCNF is owned by FRO
   colleagues and connects to FIR via {bpref "v2-upstream-composition"}[`UpstreamRefines`]
   and `Correct.compose`.
2. *Source semantics and primitive table:* `Fir/LeanIR/Spec/` operational
   semantics and `Fir/Compiler/PrimitiveTable.lean` (`scalarPrimitives`) define
   the meaning of Final Impure LCNF and leaf primitives; they are audited
   against Lean `v4.37.1` (`EmitC.lean`, `lean.h`), 443/443 corpus captures,
   and the `integration/lcnf-c-wasm/` `bits32` differential oracle.
3. *Talos Wasm32 operational model and binary decoder:* `Interpreter.Wasm` and
   `WasmBinaryDecoder` formalize core WebAssembly 1.0 execution and decoding.
   Finite engine call-stack depth is an explicit boundary on Tiers 1–2.
4. *Host Wasm engine (V8 / browser) and public I/O callbacks:* Execution of the
   emitted `.wasm` bytes on a real host engine and any non-private public I/O
   host imports lie outside the closed-module proof.

# Five-Count Proof Strategy Scorecard

This Blueprint tracks FIR's five proof-strategy counts defined in
`docs/proof-strategy.md` (plus `Covers` apart). Until Verso Blueprint computes
open conditions directly from Lean (`docs/blueprint-requirements.md`),
`FirTalos.Linking.Joint.Gaps` (`integration/talos/FirTalos/Binary/JointCorrect.lean`)
is the authoritative reference for open linking conditions rather than
`scripts/proof_swarm.py counts`, and every commit changing `Gaps` or
`All.entry` updates its Blueprint entry in the same landing.

:::table +header
*
  * Strategy count (`docs/proof-strategy.md`)
  * `vbp` tag
  * Current proved baseline
  * Tagged Blueprint node(s)
*
  * Part 1: Open fields of `OpenStepObligations`
  * `count-1-steps`
  * 100% of `Code`/`LetValue`/frame return cases proved (`HostedProtocolCold`, `HostedClosureShapes`, {bpref "v2-hosted-unified-contract"}[])
  * Completed witness: {bpref "tier1-core-refinement"}[]
*
  * Part 1: Simulation domain & boundary obligations
  * `count-1-hypotheses`
  * Zero `noGround` premise; wide ownership (`checkTier1Wide`) with closures proved (`Unrefined` is inside `Accepted`)
  * {bpref "open-part1-unrefined-lowering"}[], {bpref "open-part1-public-report-boundary"}[]
*
  * Part 2: Passes without a general refinement theorem
  * `count-2-passes`
  * Direct self-tail calls, `BinaryNames.prepare`, `CachedExport.route`, and `warmUnchanged` (`ResidentRelease.droppableKinds = []`) proved
  * Completed witness: {bpref "open-part2-warm-unchanged"}[]
*
  * Part 3: Runtime / primitive helper families open
  * `count-3-helpers`
  * Core runtime ops, closures (`ClosureEntry.pair`), `All.entry` (covering 100% of pure fixed-width ops including `UInt8.toNat`, `UInt8.toBitVec`, `UInt16.toNat`, plus `UInt32.decEq` (100% of `word32Table`), all 16 IEEE-754 `Float` ops, 15 `Nat ↔ FixedWidth` including owned `UInt{8,32,64}.ofBitVec`, 6 `Nat`/`Int` decisions, `Nat.{add, sub, mul, log2, land, lor, shiftLeft, shiftRight}`, 7 `Int` ops including `Int.ofNat` and direct Comba `Int.mul`, 6 `Array` reads plus `Array.{mkEmpty, emptyWithCapacity, push}`, 6 `String` ops, 6 `ByteArray` ops including `ByteArray.{emptyWithCapacity, push, copySlice}` closing 14/14 externs of `lean-zip:deflateStored`, all 5 `String.Pos.Raw.*`, `USize.repr`), and registered Lean `v4.37.1` signatures ({bpref "v2-joint-table-contract"}[], {bpref "v2-signature-gaps"}[], {bpref "open-part3-helper-int-of-nat"}[], {bpref "open-part3-helper-int-mul"}[], {bpref "open-part3-helper-float-and-nat-staged"}[] closed)
  * {bpref "open-part3-helper-wide-nat-div-mod-pow"}[], {bpref "open-part3-helper-container-writes"}[]
*
  * Part 3: Linking theorem bridge & hypotheses beyond helpers
  * `count-3-hypotheses`
  * `Joint.tableContract`, `Joint.tableCorrect`, `Joint.correct_of_gaps`, `Joint.private_of_publicImported`, `SelfContained`, `BytesOnlyRuns` proved ({bpref "v2-table-correct"}[], {bpref "v2-joint-table-contract"}[], {bpref "open-part3-bridge-to-correct"}[]). `Gaps.imports` follows from external coverage ({bpref "open-part3-imports-covered"}[]).
  * External helpers and names in `Joint.Gaps` ({bpref "open-part3-public-io-and-privacy"}[])
*
  * Coverage (`Covers`, counted apart)
  * `count-covers`
  * Stages 1–3 unconditional ({bpref "v2-main-theorem-facade"}[]); general core + closures Stage 4 proved ({bpref "v2-link-coverage-general"}[], {bpref "v2-link-coverage-partial"}[])
  * {bpref "open-covers-stage4-link"}[]
:::

# Component status by `CompilerV2Goal` subsystem

Every entry below points directly to kernel-checked Lean declarations via
`strictResolve := true` Blueprint nodes:

:::table +header
*
  * `CompilerV2Goal` component / subsystem
  * Status
  * Lean declarations
  * Blueprint node
*
  * `SelfContained binaryModel` & `BytesOnlyRuns binaryModel`
  * *Proved (100%)*
  * `MainTheorem.selfContained_binaryModel`, `MainTheorem.bytesOnlyRuns_binaryModel`
  * {bpref "v2-binary-target-model"}[], {bpref "v2-main-theorem-facade"}[]
*
  * Tier 1 hosted `Correct` (closures + all 3 entry classes)
  * *Proved (zero `noGround`)*
  * `HostedSteps.hosted_wide_correct`, `HostedSteps.compiled_meetsContract_hosted`, `MainTheorem.hosted_correct_unconditional`
  * {bpref "tier1-core-refinement"}[], {bpref "v2-hosted-unified-contract"}[]
*
  * Unified joint-table binary contract & bridge to `Correct`
  * *Proved (`Joint.tableCorrect` for programs that use only proved helpers, `Joint.correct_of_gaps`, `private_of_publicImported`, `warmUnchanged`; remaining open fields in `Joint.Gaps`)*
  * `Joint.All.entry`, `Joint.tableContract`, `Joint.tableCorrect`, `Joint.correct_of_gaps`, `Joint.private_of_publicImported`, `Joint.ClosureEntry.pair`
  * {bpref "v2-table-correct"}[], {bpref "v2-joint-table-contract"}[], {bpref "open-part3-bridge-to-correct"}[], {bpref "v2-joint-closure-operations"}[]
*
  * Lean `v4.37.1` signature coverage
  * *Registered signatures + `Int.ofNat` + `UInt{8,32,64}.ofBitVec` + `ByteArray.{emptyWithCapacity, push, copySlice}` proved*
  * `Joint.SignatureGaps.{utf8ByteSize, length, byteArraySize, getUTF8Byte, intNegSucc, uint8OfBitVec, uint32OfBitVec, uint64OfBitVec, byteArrayEmpty, byteArrayPush, byteArrayCopySlice}`, `Joint.IntOfNat.entry`
  * {bpref "v2-signature-gaps"}[], {bpref "open-part3-helper-int-of-nat"}[]
*
  * Binary constants & checked-decrement adaptation
  * *Proved (`warmUnchanged` holds unconditionally with `droppableKinds = []`)*
  * `ExternalWarmLayout.warmUnchanged`, `MainTheorem.binary_constants_meetsContract`, `MainTheorem.binary_decrement_allResults_meetsContract`
  * {bpref "open-part2-warm-unchanged"}[], {bpref "v2-main-theorem-facade"}[]
*
  * Core runtime families, warm/cold constants & unemitted `.reset`/`.reuse`
  * *Proved (zero `noGround`)*
  * `CoreHelperStays.compiled_core_ships`, `MainTheorem.binary_core_and_unemitted_meetsContract`
  * {bpref "v2-core-helpers-ship"}[], {bpref "v2-reset-reuse-placed"}[]
*
  * Per-family checked-binary contracts & certified `compileWidth`
  * *Proved*
  * `MainTheorem.binary_fixedWidth_meetsContract`, `binary_fixedWidthNat_meetsContract`, `binary_stringRead_meetsContract`, `binary_natDecision_meetsContract`
  * {bpref "v2-binary-fixed-width"}[], {bpref "v2-binary-fixed-width-nat"}[], {bpref "v2-binary-string-reads"}[], {bpref "v2-binary-nat-decisions"}[]
*
  * `Covers` Stages 1–3 + general core Stage 4
  * *Stages 1–3 unconditional; general core + closures Stage 4 proved; external-family Stage 4 open*
  * `MainTheorem.covers_stage1_lowering`, `covers_stage2_routing`, `covers_stage3_prepare_encode`, `covers_stage3_post_link_encode`, `LinkCoverageGeneral.compileBinaryArtifact_ok_of_general_core_accepted`
  * {bpref "v2-main-theorem-facade"}[], {bpref "v2-link-coverage-general"}[], {bpref "open-covers-stage4-link"}[]
:::
