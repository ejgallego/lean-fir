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
trusted computing base (TCB), and live `CompilerV2Goal` scorecard at commit
`68976fe37`.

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
`CompilerV2Goal binaryModel scalarPrimitives` ({bpref "v2-compiler-goals"}[])—a
four-way conjunction over the decoded-bytes target model `binaryModel`
({bpref "v2-binary-target-model"}[]) and Lean's leaf primitive table
`scalarPrimitives` (`Fir/Compiler/PrimitiveTable.lean`,
{bpref "v2-leaf-primitive-table"}[]):

```
CompilerV2Goal binaryModel scalarPrimitives  :=
    Correct       binaryModel scalarPrimitives
  ∧ Covers        typedBinaryBackend
  ∧ SelfContained binaryModel
  ∧ BytesOnlyRuns binaryModel
```

* *`Correct binaryModel scalarPrimitives`:* For every `Accepted` module entry,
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
  * `LinkCoverage` ({bpref "tier1-coverage"}[], {bpref "tier3-binary-end-to-end"}[])
  * *In progress*
  * Proves `ResidentPanicReport.link` (`ResidentLinker` + `ResidentDeadCode`) succeeds and yields a valid closed memory-equipped module from Stage 3's prepared/routed module, discharging `compileBinaryArtifact_of_linked_valid` into `Covers typedBinaryBackend`.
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

# Live `CompilerV2Goal` scorecard (at `68976fe37`)

Every entry below points directly to real, kernel-checked Lean declarations on
commit `68976fe37` via their `strictResolve := true` Blueprint nodes:

:::table +header
*
  * `CompilerV2Goal` component / subsystem
  * Status at `68976fe37`
  * Lean declarations on `68976fe37`
  * Blueprint node
*
  * `SelfContained binaryModel`
  * *Proved*
  * `FirTalos.Binary.BinaryModel.binary_selfContained`
  * {bpref "v2-binary-target-model"}[]
*
  * `BytesOnlyRuns binaryModel`
  * *Proved*
  * `FirTalos.Binary.BinaryModel.bytesOnly_binaryRuns`
  * {bpref "v2-binary-target-model"}[]
*
  * Tier 1 hosted contract (all 3 entry classes)
  * *Proved* (under `noGround`)
  * `FirTalos.HostedSteps.compiled_meetsContract_of_simpleGround`, `compiled_meetsContract_of_noInternalGround` (`HostedSimpleGround.lean`)
  * {bpref "v2-hosted-unified-contract"}[]
*
  * Hosted artifact recovery from checked binary
  * *Proved* (unconditional)
  * `FirTalos.HostedValidate.artifacts_of_checked_binary`, `FirTalos.Linking.binaryMeetsContract_constants_of_binary`
  * {bpref "v2-hosted-validate"}[]
*
  * Checked-decrement adaptation (all result shapes)
  * *Proved* (up to dynamic `SmallRun`)
  * `FirTalos.Linking.binary_regular_placed_of_smallRun_allResults` (`RuntimeDecrementContract.lean`), `RuntimeDecrementAdapt.front_adaptations_of_checked_binary`
  * {bpref "v2-runtime-decrement-adapt"}[]
*
  * Core 15 runtime families + warm/cold constants
  * *Proved* (under `noGround`)
  * `CoreHelperStays.compiled_core_ships`, `binaryMeetsContract_constants_of_binary`
  * {bpref "v2-core-helpers-ship"}[], {bpref "v2-binary-routed-constants"}[], {bpref "v2-hosted-validate"}[]
*
  * Unemitted core ops (`.reset`, `.reuse`, `.usizeProj`, `.usizeSet`)
  * *Proved*
  * `ResetReuseOpsPlaced.link_all_core_and_unemitted`, `LinkerResetReuse.binaryMeetsContract_regular_or_ground_placed_with_unemitted`
  * {bpref "v2-reset-reuse-placed"}[]
*
  * Fixed-width & `USize` scalar externals
  * *Proved* (+ certified `compileWidth`)
  * `ExternalFixedWidthContract.lean` (`binaryMeetsContract_fixedWidth_of_binary`, `ExternalWords.compileWidth`, `LinkerFixedWidth.fixedWidth_scalarHelperOperation`)
  * {bpref "v2-binary-fixed-width"}[]
*
  * `Array.size` external helper link
  * *Proved* (helper op & import link)
  * `ExternalArraySize.arraySize_operation`, `size_helper_operation`, `sizeImport_of_source`
  * {bpref "v2-binary-array-size"}[]
*
  * All 7 zero-position `String` / `ByteArray` reads
  * *Proved*
  * `LinkerStringRead`, `StringReadContract.byteArrayRead_meetsContract`, `StringReadContractAll.zeroPosRead_meetsContract`
  * {bpref "v2-binary-string-reads"}[]
*
  * `Nat` / `Int` decision primitives
  * *Proved* (canonical / immediate args)
  * `LinkerNatDecision.compiled_natDecision_ships`, `NatDecisionContract.binaryMeetsContract_natDecision_canonical`, `binaryMeetsContract_natDecision_immediate`
  * {bpref "v2-binary-nat-decisions"}[]
*
  * All 16 `Nat` ↔ fixed-width conversions
  * *Proved*
  * `LinkerFixedWidthNat` (`makeNatural_large_of_oneLimb`, `uint64ToNat_of_makeNatural`), `FixedWidthNatContract.binaryMeetsContract_regular_or_ground_fixedWidthNat`
  * {bpref "v2-binary-fixed-width-nat"}[]
*
  * `Covers` Stages 1–3 (`lower` → `route` → `prepare` → `encode`)
  * *Proved* (Stages 1–3); Stage 4 open
  * `GeneralCoverage.lowerWithTailCalls_ok_of_accepted`, `RoutedCoverage.routed_ok_of_accepted`, `EncodeCoverage.compileBinaryArtifact_of_linked_valid`
  * {bpref "v2-general-coverage"}[], {bpref "v2-routed-coverage"}[], {bpref "v2-encode-coverage"}[]
*
  * Remaining open obligations
  * *In progress*
  * Stage 4 `LinkCoverage`; allocating `Nat`/`Int`/`String`/`Array` arithmetic & mutation helpers; closure stale-globals (`HostedClosureMatches`); dynamic `SmallRun` checked-`.dec`; `noGround` & public-report boundaries
  * {ref "unified-frontier"}[]
:::
