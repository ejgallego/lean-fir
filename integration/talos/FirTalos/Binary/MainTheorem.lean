import Fir.Compiler.EncodeCoverage
import FirTalos.HostedSimpleGround
import FirTalos.HostedValidate.Artifact
import FirTalos.Binary.RuntimeDecrementContract
import FirTalos.Binary.LinkerResetReuse
import FirTalos.Binary.ExternalFixedWidthContract
import FirTalos.Binary.ExternalWidthAdmission
import FirTalos.Binary.FixedWidthNatContract
import FirTalos.Binary.StringReadContractAll
import FirTalos.Binary.NatDecisionContract
import FirTalos.Binary.NatLog2Contract

/-!
# Unified Public Facade toward `CompilerV2Goal binaryModel scalarPrimitives`

This module presents, on a single screen, the exact proven components of
`Fir.Compiler.Contract.CompilerV2Goal binaryModel scalarPrimitives` across the
Pure Wasm32 compiler (`Fir`), hosted simulation (`FirTalos.HostedSteps`), and
self-contained resident binary linker (`FirTalos.Binary`).

Every binary `MeetsContract` theorem in this facade:
- requires **no** `h : CompiledArtifact FirTalos.hostedBackend ...` witness
  (derived internally from `HostedValidate.artifacts_of_checked_binary`),
- requires **no** `noGround` restriction (ground constants evaluate once and
  cache under `.cache f`, unified with non-eager `closedLazy`), and
- depends exclusively on the three standard Lean axioms
  `[propext, Classical.choice, Quot.sound]`.

## Proven Status by `CompilerV2Goal` Component

1. **`SelfContained binaryModel` & `BytesOnlyRuns binaryModel` (100% proved):**
   `selfContained_binaryModel` and `bytesOnlyRuns_binaryModel`.
2. **Hosted `Correct` (100% proved):**
   `hosted_correct_unconditional` covers every `Accepted`, requested export of
   `FirTalos.hostedBackend` (`.regular`, `.closedLazy`, and `.simpleGround`;
   void and non-void; slotted and unslotted; warm and cold; with or without
   self-tail rewrites; across both `.frontier` and `.lists guard` allocators)
   with zero extra side-conditions beyond `Contract.Correct`.
3. **Compilation `Covers` Stages 1–3 (proved for pure `Fir`):**
   `covers_stage1_lowering`, `covers_stage2_routing`,
   `covers_stage3_prepare_encode`, and `covers_stage3_post_link_encode`.
4. **Checked-Binary `MeetsContract binaryModel` Families (zero `h`, zero `noGround`):**
   - `binary_constants_meetsContract`: all 3 entry classes, warm & cold caches,
     core + `cacheSet` runtime ops.
   - `binary_decrement_allResults_meetsContract`: void & non-void regular entries
     with derived checked-`.dec` front/back adaptation.
   - `binary_core_and_unemitted_meetsContract`: 19 core + unemitted runtime ops
     (20/23 `RuntimeOp`s alongside `cacheSet`).
   - `binary_fixedWidth_meetsContract`: 40+ private fixed-width scalar ops.
   - `binary_fixedWidthNat_meetsContract`: 11 single-call `Nat → FixedWidth`
     conversions (`UInt8/16/32/64/USize`).
   - `binary_stringRead_meetsContract`: all 7 zero-position non-allocating
     `String`/`ByteArray` read primitives.
   - `binary_natDecision_meetsContract` &
     `binary_natDecision_immediate_meetsContract`: all 6 `Nat`/`Int` decision
     primitives with cached constants.
   - `binary_natLog2_mixedPlacement`: `Nat.log2` resident placement over
     `natLog2DomTarget`.
5. **Executable Non-Vacuity Controls (`program-instance`, `retain-control`):**
   `control_uget_meetsContract`, `control_stringEq_meetsContract`,
   `control_widen_meetsContract`, and `control_compileWidth_sound`.

## Exact Remaining Delta to Full `CompilerV2Goal binaryModel scalarPrimitives`

- **3 closure runtime operations** (`.allocClosure`, `.apply`, `.papExtend`)
  out of 23 `RuntimeOp`s in the resident binary linker.
- **Lifting `DecrementPass.SmallRun`** in `binary_decrement_allResults_meetsContract`
  so checked-decrement specialization is unconditional for arbitrary legal runs.
- **Stage 4 `LinkCoverage`**: proving `ResidentPanicReport.link` succeeds and
  preserves `validateModule` on every `SupportedEntries` prepared module.
- **Integrating the remaining scalar primitive families** (in-flight `Nat`/`Int`
  arithmetic and `String.Pos.Raw` branches) into one unified binary dispatcher.
-/

set_option autoImplicit false

namespace FirTalos.Binary.MainTheorem

open Lean Fir.LeanIR Fir.Compiler Fir.Compiler.Contract Fir.Compiler.Primitives
open Fir.Wasm Fir.Wasm.Concrete Fir.Wasm.Concrete.SpecHeap Fir.Wasm.Emit
open Fir.Wasm.Emit.BinaryNames (prepare)
open Fir.Wasm.Emit.ResidentRelease (specializeCheckedDecrementFunction)
open Fir.Wasm.Symbol (binaryName)
open FirTalos.Concrete FirTalos.Correctness FirTalos.GenericTargetMachine
open FirTalos.HostedSteps FirTalos.HostedTrace FirTalos.HostedValidate
open FirTalos.Linking
open FirTalos.Binary.BinaryModel FirTalos.Binary.CompiledDecode
open FirTalos.Binary.ExternalOracleBridge FirTalos.Binary.ExternalSlots
open FirTalos.Binary.ExternalWords FirTalos.Binary.HelperStays
open FirTalos.Binary.LinkerStringRead
open FirTalos.Binary.NonAllocatingCoreContract
open FirTalos.Binary.StringReadContract
open FirTalos.Binary.StringReadContractAll
open FirTalos.Binary.NatDecisionContract
open FirTalos.Binary.NatLog2Contract
open FirTalos.Linking.FixedWidthNat
open FirTalos.Linking.Headroom

open private isTailCallStep applyStep from Fir.Wasm.Emit.ResidentLinker

/-! ## 1. Top-Level `CompilerV2Goal` Components Already Proved -/

/-- `SelfContained binaryModel`: every compiled binary artifact has zero
unresolved imports, a defined memory, and no runtime-operation placeholders. -/
theorem selfContained_binaryModel : SelfContained binaryModel :=
  binary_selfContained

/-- `BytesOnlyRuns binaryModel`: binary execution depends solely on the emitted
`.wasm` bytes, exported function index, and initial slot names. -/
theorem bytesOnlyRuns_binaryModel : BytesOnlyRuns binaryModel :=
  bytesOnly_binaryRuns

/-- **100% Hosted `Correct` (`hosted_correct_unconditional`):**
Every `Accepted`, requested export of `FirTalos.hostedBackend` satisfies
`MeetsContract` across `.regular`, `.closedLazy`, and `.simpleGround` entries,
void and non-void, slotted and unslotted, warm and cold, with or without
self-tail rewrites, under both `.frontier` and `.lists guard` allocators, with
zero side-conditions beyond `Contract.Correct`. -/
theorem hosted_correct_unconditional {reuse : FirTalos.Concrete.Hosting}
    {mod : Spec.Module} {entries : Array Name} {entry : Name}
    (art : CompiledArtifact FirTalos.hostedBackend mod.program entries entry)
    (src : Spec.ExternalOracle .bits32) (tgt : TargetOracle)
    (accepted : Accepted mod entry)
    (request : entry ∈ entries)
    (admissible : Spec.ExternalOracle.Admissible mod src)
    (relatedHost : OracleRel mod
      (MemRel reuse (ClosureTables.ofModule art.artifact.symbolic)) src tgt) :
    MeetsContract (hostedModelIn reuse hostedServices) art src tgt :=
  compiled_meetsContract_hosted art src tgt accepted request admissible relatedHost

/-- **Stage 1 `Covers` (Lowering & Checked Tail-Call Elimination):**
Every `Accepted`, `SupportedEntries` module satisfying the three symbolic
hygiene guards lowers and passes checked self-tail elimination with
`validateModule` preserved at each step. -/
theorem covers_stage1_lowering
    {m : Spec.Module} {entry : Name} {entries : Array Name}
    (hAcc : Accepted m entry)
    (hSup : SupportedEntries m.program entries)
    (hNoErased : GeneralCoverage.NoErasedCachedCalls m.program)
    (hDirect : GeneralCoverage.DirectErasedJumpsProgram m.program)
    (hNoApply : GeneralCoverage.NoApplyNameCollision m.program) :
    ∃ raw lowered,
      Fir.Wasm.lower m.program = .ok raw ∧
      Fir.Wasm.validateModule raw = .ok () ∧
      Fir.Compiler.Contract.lowerWithTailCalls m.program = .ok lowered ∧
      Fir.Wasm.validateModule lowered = .ok () :=
  GeneralCoverage.lowerWithTailCalls_ok_of_accepted hAcc hSup hNoErased hDirect hNoApply

/-- **Stage 2 `Covers` (Cached Export Routing):**
Every `Accepted`, `SupportedEntries` module lowers, passes checked tail-call
elimination, routes all requested exports through `CachedExport.route`, and
validates with duplicate-free exports containing `entry` and every `e ∈ entries`. -/
theorem covers_stage2_routing
    {m : Spec.Module} {entry : Name} {entries : Array Name}
    (hAcc : Accepted m entry)
    (hSup : SupportedEntries m.program entries)
    (hEntry : entry ∈ entries)
    (hNoErased : GeneralCoverage.NoErasedCachedCalls m.program)
    (hDirect : GeneralCoverage.DirectErasedJumpsProgram m.program)
    (hNoApply : GeneralCoverage.NoApplyNameCollision m.program) :
    ∃ raw lowered routed,
      Fir.Wasm.lower m.program = .ok raw ∧
      Fir.Compiler.Contract.lowerWithTailCalls m.program = .ok lowered ∧
      Fir.Wasm.Emit.CachedExport.route lowered entries = .ok routed ∧
      Fir.Wasm.validateModule routed = .ok () ∧
      routed.exports.toList.Nodup ∧
      entry ∈ routed.exports ∧
      (∃ fn ∈ routed.functions, fn.name = entry) ∧
      (∀ e ∈ entries, e ∈ routed.exports ∧ ∃ fn ∈ routed.functions, fn.name = e) :=
  RoutedCoverage.routed_entry_export_ready_of_accepted hAcc hSup hEntry hNoErased hDirect hNoApply

/-- **Stage 3A `Covers` (Wire-Name Preparation, Routing, and Encoding):**
Every `Accepted`, `SupportedEntries` module whose externals are resident
prepares, routes under `binaryName`, validates, and encodes cleanly to Wasm bytes. -/
theorem covers_stage3_prepare_encode
    {m : Spec.Module} {entry : Name} {entries : Array Name}
    (hAcc : Accepted m entry)
    (hSup : SupportedEntries m.program entries)
    (hResExt : ∀ d ∈ m.program.decls, ∀ attr, d.value = .extern attr →
      Fir.Compiler.Contract.residentExtern d = true)
    (hNoErased : GeneralCoverage.NoErasedCachedCalls m.program)
    (hDirect : GeneralCoverage.DirectErasedJumpsProgram m.program)
    (hNoApply : GeneralCoverage.NoApplyNameCollision m.program) :
    ∃ raw lowered routed,
      Fir.Wasm.lower m.program = .ok raw ∧
      Fir.Compiler.Contract.lowerWithTailCalls m.program = .ok lowered ∧
      let prepared := BinaryNames.prepare lowered
      Fir.Wasm.validateModule prepared = .ok () ∧
      RoutedCoverage.AllInitializersHaveCacheGuard prepared ∧
      Fir.Wasm.Emit.CachedExport.route prepared (entries.map binaryName) = .ok routed ∧
      Fir.Wasm.validateModule routed = .ok () ∧
      (∀ e ∈ entries,
        binaryName e ∈ routed.exports ∧
        ∃ fn ∈ routed.functions, fn.name = binaryName e) ∧
      ∃ bytes, Fir.Wasm.Emit.encode routed = .ok bytes ∧
        Fir.Wasm.Emit.encodeValidated routed = .ok bytes :=
  EncodeCoverage.prepared_then_routed_ok_of_accepted hAcc hSup hResExt hNoErased hDirect hNoApply

/-- **Stage 3B `Covers` (Post-Link Encoding & Size Gate):**
Any validated closed linked module produced by `ResidentPanicReport.link`
encodes without error in `compileBinaryArtifact`, returning either a
`BinaryArtifact` within `maxBinaryBytes` or the allowed `binaryTooLargeError`. -/
theorem covers_stage3_post_link_encode
    {program : ImpureProgram} {entries : Array Name}
    {source linked : Fir.Wasm.Module}
    {report : Fir.Wasm.Emit.ResidentPanicReport.Descriptor}
    (hTail : Fir.Compiler.Contract.lowerWithTailCalls program = .ok source)
    (hLink : Fir.Wasm.Emit.ResidentPanicReport.link
        { capacity := Fir.Compiler.Contract.floorReportBytes }
        (Fir.Wasm.Emit.ResidentLinker.closedApplicationAvailablePolicy
          (BinaryNames.prepare source) (entries.map binaryName))
        (BinaryNames.prepare source) = .ok (linked, report))
    (hValid : Fir.Wasm.validateModule linked = .ok ())
    (hMem : linked.memory.isSome = true)
    (hOps : linked.runtimeOperations.isEmpty = true)
    (hImps : linked.imports.all (·.operation?.isNone) = true) :
    (∃ art : Fir.Compiler.Contract.BinaryArtifact,
      Fir.Compiler.Contract.compileBinaryArtifact program entries = .ok art ∧
      art.linked = linked ∧
      art.source = source ∧
      art.bytes.size ≤ Fir.Compiler.Contract.maxBinaryBytes) ∨
    Fir.Compiler.Contract.compileBinaryArtifact program entries =
      .error Fir.Compiler.Contract.binaryTooLargeError :=
  EncodeCoverage.compileBinaryArtifact_of_linked_valid hTail hLink hValid hMem hOps hImps

/-! ## 2. Checked-Binary `MeetsContract binaryModel` Theorems (Zero `h`, Zero `noGround`) -/

/-- Derive `h : CompiledArtifact FirTalos.hostedBackend ...` together with
import-table and closure-table equality against `artifact.artifact.source`. -/
private theorem hosted_of_checked_binary
    {mod : Spec.Module} {entries : Array Name} {entry : Name}
    (artifact : CompiledArtifact typedBinaryBackend mod.program entries entry)
    (accepted : Accepted mod entry) :
    ∃ h : CompiledArtifact FirTalos.hostedBackend mod.program entries entry,
      entry ∈ entries ∧
      h.artifact.symbolic.imports = artifact.artifact.source.imports ∧
      ClosureTables.ofModule h.artifact.symbolic =
        ClosureTables.ofModule artifact.artifact.source := by
  obtain ⟨compiled, bytes⟩ := Binary.CompilerImports.binaryBackend_compile_ok_decomp
    typedExportLookup artifact.compiled
  have request : entry ∈ entries := Binary.CompiledAbi.requested_of_resolved bytes artifact.exported
  obtain ⟨h⟩ := HostedValidate.artifacts_of_checked_binary compiled
    (accepted_start accepted).1 entry request
  obtain ⟨_, _, _, _, _, hSymEq, _⟩ := FirTalos.Routed.routed_rows compiled h.compiled
  refine ⟨h, request, ?_, ?_⟩
  · simpa using congrArg Fir.Wasm.Module.imports hSymEq
  · have hDisp : h.artifact.symbolic.closureDispatch = artifact.artifact.source.closureDispatch := by
      simpa using congrArg Fir.Wasm.Module.closureDispatch hSymEq
    have hDesc : h.artifact.symbolic.closureDescriptors = artifact.artifact.source.closureDescriptors := by
      simpa using congrArg Fir.Wasm.Module.closureDescriptors hSymEq
    simp [ClosureTables.ofModule, hDisp, hDesc]

/-- Source-level predicate matching `OrdinaryExternalImport` without naming a
separate `HostedArtifact`. -/
def OrdinarySourceExternalImport (source : Fir.Wasm.Module) (l : Nat) (name : Name) : Prop :=
  (∀ s, source.imports[l]? = some s → s.key = .external name →
    s.signature.results.size = 1) ∧
  (∀ s ts, source.imports[l]? = some s → s.key = .external name →
    s.externalTypes? = some ts → ts.isPanicCore = false)

private theorem ordinaryExternalImport_of_source
    {hosted : HostedArtifact} {source : Fir.Wasm.Module}
    (hImps : hosted.symbolic.imports = source.imports)
    {l : Nat} {name : Name}
    (hOrd : OrdinarySourceExternalImport source l name) :
    OrdinaryExternalImport hosted l name := by
  unfold OrdinaryExternalImport
  rw [hImps]
  exact hOrd

/-- **1. All entry classes with warm & cold caches (`binary_constants_meetsContract`):**
Covers `.regular`, `.closedLazy`, and `.simpleGround` exports (void or non-void,
slotted or unslotted, warm or cold) for binaries whose runtime imports are core
or `cacheSet` operations. -/
theorem binary_constants_meetsContract
    {mod : Spec.Module} {entries : Array Name} {entry : Name}
    {src : Spec.ExternalOracle .bits32} {tgt : TargetOracle}
    (artifact : CompiledArtifact typedBinaryBackend mod.program entries entry)
    (accepted : Accepted mod entry)
    (ops : ∀ i ∈ artifact.artifact.source.imports, ∃ op, i.key = .runtime op ∧
      ((NonAllocatingOps op ∨ AllocatingOps op) ∨ IsCacheSet op))
    (unchanged : ∀ f ∈ (prepare artifact.artifact.source).functions,
      specializeCheckedDecrementFunction f = f) :
    MeetsContract binaryModel artifact src tgt :=
  binaryMeetsContract_constants_of_binary artifact accepted ops unchanged

/-- **2. Checked-decrement specialization across void & non-void results
(`binary_decrement_allResults_meetsContract`):**
Discharges all front/back adaptation obligations from the checked binary; only
the hosted `DecrementPass.SmallRun` obligation remains when the release pass is active. -/
theorem binary_decrement_allResults_meetsContract
    {mod : Spec.Module} {entries : Array Name} {entry : Name}
    {src : Spec.ExternalOracle .bits32} {tgt : TargetOracle}
    (artifact : CompiledArtifact typedBinaryBackend mod.program entries entry)
    (accepted : Accepted mod entry)
    (empty : artifact.artifact.source.initializers = #[])
    (ops : ∀ i ∈ artifact.artifact.source.imports,
      ∃ op, i.key = .runtime op ∧ (NonAllocatingOps op ∨ AllocatingOps op))
    (regular : (mod.metaOf entry).initClass = .regular) :
    let art := artifact.artifact
    let policy := Linker.artifactFrontPolicy art entries
    let legal := LegalInput mod entry (binarySlots art) src (binaryHeapRel art) HostedAbiMatches
    let starts := RelatedStart (binaryHeapRel art) artifact
    (∀ h : CompiledArtifact FirTalos.hostedBackend mod.program entries entry,
      policy.steps.contains .releases = true →
      ∀ (hostsSrc : FirTalos.Concrete.ResolvedHosts),
        resolveHostsIn (.lists CallGuard.strict) h.artifact.symbolic = .ok hostsSrc →
        ∀ rows decoded, Decoded art.linked art.bytes rows decoded →
        ∀ input init, legal artifact.abi input → starts input init →
        ∀ blocks, RelatedStart (BinaryBlocks art blocks) artifact input init →
        let initial := binaryHostedInit art rows blocks init
        ∀ f w, h.artifact.symbolic.functions[h.exportSymbol.sourceIndex]? = some f →
          h.artifact.adapted.wasmModule.funcs[h.exportSymbol.sourceIndex]? = some w →
          DecrementPass.SmallRun h.artifact.symbolic h.artifact.adapted.wasmModule
            (returnMachine (readInstance h.artifact initial)
              (fun _ a => .goesWrong a.host.runtime.trace)
              h.artifact.adapted.wasmModule hostsSrc.env)
            (entryFrame (entryStore h.artifact initial (hostedServices.externals tgt)) w initial) f) →
    NoExhaustionWithinHeadroom artifact legal (RelatedStart (binaryHeapRel art))
      (binaryModel.FitsHeadroom art tgt mod entry) (binaryModel.Behaves tgt) ∧
    MeetsContract binaryModel artifact src tgt :=
  binary_regular_placed_of_smallRun_allResults artifact accepted empty ops regular

/-- **3. Core + unemitted runtime operations (20/23 `RuntimeOp`s alongside `cacheSet`)
(`binary_core_and_unemitted_meetsContract`):**
Covers `.regular` and `.simpleGround` entries whose source imports are drawn from
all 15 core runtime ops plus the 4 unemitted core ops (`.reset`, `.reuse`,
`.usizeProj`, `.usizeSet`), with no `h` witness. -/
theorem binary_core_and_unemitted_meetsContract
    {mod : Spec.Module} {entries : Array Name} {entry : Name}
    {src : Spec.ExternalOracle .bits32} {tgt : TargetOracle}
    (artifact : CompiledArtifact typedBinaryBackend mod.program entries entry)
    (accepted : Accepted mod entry)
    (empty : artifact.artifact.source.initializers = #[])
    (ops : ∀ i ∈ artifact.artifact.source.imports,
      ∃ op, i.key = .runtime op ∧
        (NonAllocatingOps op ∨ AllocatingOps op ∨ IsUnemittedCoreOp op))
    (unchanged : ∀ f ∈ (prepare artifact.artifact.source).functions,
      specializeCheckedDecrementFunction f = f)
    (kind : (mod.metaOf entry).initClass = .regular ∨ (mod.metaOf entry).initClass = .simpleGround) :
    MeetsContract binaryModel artifact src tgt := by
  obtain ⟨h, _, _, _⟩ := hosted_of_checked_binary artifact accepted
  exact binaryMeetsContract_regular_or_ground_placed_with_unemitted
    artifact h accepted empty ops unchanged kind

/-- **4. Private fixed-width scalar operations (40+ ops)
(`binary_fixedWidth_meetsContract`):**
Covers all entry classes with warm/cold caches and private fixed-width scalar
externals on `WordRuntimeImports`, with no `h` witness and no `noGround`. -/
theorem binary_fixedWidth_meetsContract
    {mod : Spec.Module} {entries : Array Name} {entry : Name}
    (artifact : CompiledArtifact typedBinaryBackend mod.program entries entry)
    (accepted : Accepted mod entry)
    (privateImports : PrivateScalarImports mod)
    (typed : TypedWords mod)
    (ops : WordRuntimeImports artifact.artifact.source) :
    MeetsContract binaryModel artifact scalarPrimitives.meaning (scalarExternalTarget mod) :=
  binaryMeetsContract_fixedWidth_of_binary artifact accepted privateImports typed ops

/-- **5. Single-call `Nat → FixedWidth` conversions (11 ops)
(`binary_fixedWidthNat_meetsContract`):**
Covers `UInt8.{ofBitVec, ofNat, ofNatLT}`, `UInt16.{ofBitVec, ofNat}`,
`UInt32.{ofBitVec, ofNat, ofNatLT}`, `UInt64.{ofBitVec, ofNat, ofNatLT}`, and
`USize.ofNatLT` alongside core runtime ops, stated purely in terms of
`artifact.artifact.source` with no `h` witness. -/
theorem binary_fixedWidthNat_meetsContract
    {mod : Spec.Module} {entries : Array Name} {entry : Name}
    {src : Spec.ExternalOracle .bits32}
    (artifact : CompiledArtifact typedBinaryBackend mod.program entries entry)
    (accepted : Accepted mod entry)
    (empty : artifact.artifact.source.initializers = #[])
    (kind : (mod.metaOf entry).initClass = .regular ∨ (mod.metaOf entry).initClass = .simpleGround)
    (privateImports : PrivateScalarImports mod)
    (admissible : Spec.ExternalOracle.Admissible mod src)
    (agrees : Interprets mod scalarPrimitives src)
    (typed : SingleCallNatConvDecls mod)
    (ops : ∀ i ∈ artifact.artifact.source.imports, ∀ op, i.key = .runtime op →
      NonAllocatingOps op ∨ AllocatingOps op)
    (sigCheck : ∀ (k : NonAllocNatConv) (l : Nat) (srcImp : Fir.Wasm.Import),
      artifact.artifact.source.imports[l]? = some srcImp →
      srcImp.key = .external k.declName →
      srcImp.signature.params = (if k.hasProof then #[.tobject, .erased] else #[.tobject]) ∧
      srcImp.signature.results.size = 1)
    (unchanged : Unchanged artifact.artifact entries)
    (otherSteps : ∀ s, s ≠ .cacheSets → s ≠ .bigNumeric → s ≠ .fixedWidthAvailable →
      s ≠ .usizeAvailable → isTailCallStep s = false → ∀ n, ExternalDecl mod n →
      ∀ m out, applyStep false s m = .ok out → Slots n n m.functions out.functions)
    (canonicalRel : OracleRel mod (MemRel true (ClosureTables.ofModule artifact.artifact.source)) src
      (canonicalNatTarget mod (ClosureTables.ofModule artifact.artifact.source)
        (scalarExternalTarget mod)))
    (canonicalFrugal : Frugal mod (MemRel true (ClosureTables.ofModule artifact.artifact.source)) src
      (canonicalNatTarget mod (ClosureTables.ofModule artifact.artifact.source)
        (scalarExternalTarget mod)))
    (handled : ∀ input, LegalInput mod entry (binarySlots artifact.artifact) src
      (binaryHeapRel artifact.artifact) HostedAbiMatches artifact.abi input →
      ScalarHandled mod src entry input)
    (transfer : ∀ input init,
      LegalInput mod entry (binarySlots artifact.artifact) src
        (binaryHeapRel artifact.artifact) HostedAbiMatches artifact.abi input →
      RelatedStart (binaryHeapRel artifact.artifact) artifact input init →
      (∃ base : Nat, base + floorBytes < wordModulus ∧
        init.state.mem.heapCursor ≤ base + heapBytes input.rt.heap) →
      ∀ prims other,
        Hosts mod prims (binaryHeapRel artifact.artifact) other
          (canonicalNatTarget mod (ClosureTables.ofModule artifact.artifact.source)
            (scalarExternalTarget mod)) →
        Frugal mod (binaryHeapRel artifact.artifact) other
          (canonicalNatTarget mod (ClosureTables.ofModule artifact.artifact.source)
            (scalarExternalTarget mod)) →
        SmallRun mod other entry input → SmallRun mod src entry input) :
    MeetsContract binaryModel artifact src
      (canonicalNatTarget mod (ClosureTables.ofModule artifact.artifact.source)
        (scalarExternalTarget mod)) := by
  obtain ⟨h, _, _, hTables⟩ := hosted_of_checked_binary artifact accepted
  rw [← hTables] at canonicalRel canonicalFrugal transfer ⊢
  exact binaryMeetsContract_regular_or_ground_fixedWidthNat
    artifact h accepted empty kind privateImports admissible agrees typed ops sigCheck
    unchanged otherSteps canonicalRel canonicalFrugal handled transfer

/-- **6. All 7 zero-position non-allocating `String` & `ByteArray` read ops
(`binary_stringRead_meetsContract`):**
Covers `ByteArray.size`, `ByteArray.uget`, `String.compare`, `String.decEq`,
`String.decidableLT`, `String.utf8ByteSize`, and `String.length` with zero
`HelperFacts`, `Installs`, `MixedPlacement`, `Kept`, or `h` hypotheses. -/
theorem binary_stringRead_meetsContract {Ext : Name → Prop}
    (hSub : ∀ n, Ext n → ZeroPosReadDecl n)
    {mod : Spec.Module} {entries : Array Name} {entry : Name} {src : Spec.ExternalOracle .bits32}
    (artifact : CompiledArtifact typedBinaryBackend mod.program entries entry)
    (accepted : Accepted mod entry)
    (empty : artifact.artifact.source.initializers = #[])
    (kind : (mod.metaOf entry).initClass = .regular ∨ (mod.metaOf entry).initClass = .simpleGround)
    (privateImports : PrivateScalarImports mod)
    (admissible : Spec.ExternalOracle.Admissible mod src)
    (agrees : Interprets mod scalarPrimitives src)
    (regExtern : ∀ f d, mod.program.findDecl? f = some d → ∀ attr, d.value = .extern attr →
      (mod.metaOf f).initClass = .regular)
    (covered : ∀ f d, mod.program.findDecl? f = some d → ∀ attr, d.value = .extern attr → Ext f)
    (hOps : ∀ i ∈ artifact.artifact.source.imports, ∀ op, i.key = .runtime op →
      (NonAllocatingOps op ∨ AllocatingOps op) ∧ ∀ a o, op ≠ .dec a true o)
    (hTyBASize : ExternalDecl mod ``ByteArray.size →
      ((mod.program.findDecl? ``ByteArray.size).map (·.type)).bind ImpureType.ofExpr? = some .tagged)
    (hTyUtf8 : ExternalDecl mod ``String.utf8ByteSize →
      ((mod.program.findDecl? ``String.utf8ByteSize).map (·.type)).bind ImpureType.ofExpr? = some .tagged)
    (hTyLen : ExternalDecl mod ``String.length →
      ((mod.program.findDecl? ``String.length).map (·.type)).bind ImpureType.ofExpr? = some .tagged)
    (hOrd : ∀ n, ExternalDecl mod n → ∀ k, OrdinarySourceExternalImport artifact.artifact.source k n)
    (handled : ∀ input, LegalInput mod entry (binarySlots artifact.artifact) src
      (binaryHeapRel artifact.artifact) HostedAbiMatches artifact.abi input →
      TypedScalarHandled mod src entry input)
    (transfer : ScalarWitnessTransfer artifact src) :
    MeetsContract binaryModel artifact src (scalarExternalTarget mod) := by
  obtain ⟨h, _, hImps, _⟩ := hosted_of_checked_binary artifact accepted
  exact zeroPosRead_meetsContract hSub artifact h accepted empty kind privateImports admissible
    agrees regExtern covered hOps hTyBASize hTyUtf8 hTyLen
    (fun n ext k => ordinaryExternalImport_of_source hImps (hOrd n ext k))
    handled transfer

/-- **7A. All 6 `Nat`/`Int` decision primitives with cached constants — general
multi-limb canonical form (`binary_natDecision_meetsContract`):**
Covers `Nat.decEq`, `Nat.decLt`, `Nat.decLe`, `Int.decEq`, `Int.decLt`, and
`Int.decLe` across arbitrary immediate and multi-limb heap operands, all entry
classes, and cached constants, with no `h` witness and no `noGround`. -/
theorem binary_natDecision_meetsContract
    {mod : Spec.Module} {entries : Array Name} {entry : Name}
    (artifact : CompiledArtifact typedBinaryBackend mod.program entries entry)
    (accepted : Accepted mod entry)
    (privateImports : PrivateScalarImports mod)
    (typed : NatDecisionDeclarations mod)
    (ops : WordRuntimeImports artifact.artifact.source)
    (canon : CanonicalArgsAt mod (ClosureTables.ofModule artifact.artifact.source)
      (linkedReportFinish artifact.artifact.linked))
    (frame : ∀ {prims : Primitives} {other : Spec.ExternalOracle .bits32},
      Hosts mod prims (binaryHeapRel artifact.artifact) other (scalarExternalTarget mod) →
      ∀ (q : Spec.Request .bits32) (hp : Spec.Heap .bits32) (w : Nat)
        (b : UInt8) (k' : Spec.Heap .bits32),
        IsNatDecisionDecl q.name →
        other q hp w = .ok (.scalar (.uint8 b)) k' w none →
        hp.size ≤ k'.size ∧ ∀ i, i < hp.size → k'[i]? = hp[i]?) :
    MeetsContract binaryModel artifact scalarPrimitives.meaning (scalarExternalTarget mod) := by
  obtain ⟨h, _, _, hTables⟩ := hosted_of_checked_binary artifact accepted
  exact binaryMeetsContract_natDecision_canonical artifact h accepted privateImports typed ops
    (hTables.symm ▸ canon) frame

/-- **7B. All 6 `Nat`/`Int` decision primitives with cached constants — immediate
operands (`binary_natDecision_immediate_meetsContract`):**
Zero transfer, zero frame, zero canonicality, zero `h`, and zero `noGround`
hypotheses for immediate tagged `Nat`/`Int` operands. -/
theorem binary_natDecision_immediate_meetsContract
    {mod : Spec.Module} {entries : Array Name} {entry : Name}
    (artifact : CompiledArtifact typedBinaryBackend mod.program entries entry)
    (accepted : Accepted mod entry)
    (privateImports : PrivateScalarImports mod)
    (typed : NatDecisionDeclarations mod)
    (ops : WordRuntimeImports artifact.artifact.source)
    (imm : ∀ (q : Spec.Request .bits32) (hp : Spec.Heap .bits32),
      q.wellFormed mod → q.typed hp = true →
      ∀ v ∈ q.args, ∃ n bound, v = .object (.tagged n bound)) :
    MeetsContract binaryModel artifact scalarPrimitives.meaning (scalarExternalTarget mod) := by
  obtain ⟨h, _, _, _⟩ := hosted_of_checked_binary artifact accepted
  exact binaryMeetsContract_natDecision_immediate artifact h accepted privateImports typed ops imm

/-- **8. `Nat.log2` resident placement (`binary_natLog2_mixedPlacement`):**
Derives `HostedArtifact` from the checked binary and discharges full
`MixedPlacement` for `Nat.log2` over `natLog2DomTarget` from `compileBinaryArtifact`. -/
theorem binary_natLog2_mixedPlacement
    {mod : Spec.Module} {entries : Array Name} {entry : Name}
    (artifact : CompiledArtifact typedBinaryBackend mod.program entries entry)
    (accepted : Accepted mod entry)
    (hOrd : ∀ k, OrdinarySourceExternalImport artifact.artifact.source k ``Nat.log2)
    (hDecl : ∃ d attr, mod.program.findDecl? ``Nat.log2 = some d ∧ d.value = .extern attr)
    (unchanged : Unchanged artifact.artifact entries) :
    ∃ h : CompiledArtifact FirTalos.hostedBackend mod.program entries entry,
      MixedPlacement (fun n => n = ``Nat.log2) entries artifact.artifact h.artifact
        (natLog2DomTarget mod (ClosureTables.ofModule artifact.artifact.source)
          (scalarExternalTarget mod)) := by
  obtain ⟨compiled, _⟩ := Binary.CompilerImports.binaryBackend_compile_ok_decomp
    typedExportLookup artifact.compiled
  obtain ⟨h, _, hImps, hTables⟩ := hosted_of_checked_binary artifact accepted
  refine ⟨h, ?_⟩
  rw [← hTables]
  exact natLog2_mixedPlacement compiled
    (fun k => ordinaryExternalImport_of_source hImps (hOrd k)) hDecl unchanged

/-! ## 3. Closed Executable Non-Vacuity Controls (`program-instance`, `retain-control`) -/

/-- Closed compiled `.wasm` control for `ByteArray.uget`, with `h` derived
automatically from `ugetChecks`. -/
theorem control_uget_meetsContract
    (checked : ugetChecks = true)
    (artifact : CompiledArtifact typedBinaryBackend ugetMod.program #[`zero] `zero) :
    MeetsContract binaryModel artifact scalarPrimitives.meaning (scalarExternalTarget ugetMod) := by
  have hAcc : Accepted ugetMod `zero := by
    unfold ugetChecks at checked
    simp only [Bool.and_eq_true] at checked
    unfold Accepted
    cases hRun : Spec.checkTier1Ownership .bits32 ugetMod `zero with
    | ok _ => rfl
    | error _ => rw [hRun] at checked; simp [Except.isOk, Except.toBool] at checked
  obtain ⟨h, _, _, _⟩ := hosted_of_checked_binary artifact hAcc
  exact ugetControl_meetsContract checked artifact h

/-- Closed compiled `.wasm` control for `String.decEq`, with `h` derived
automatically from `stringEqChecks`. -/
theorem control_stringEq_meetsContract
    (checked : stringEqChecks = true)
    (artifact : CompiledArtifact typedBinaryBackend stringEqMod.program #[`eqStr] `eqStr) :
    MeetsContract binaryModel artifact scalarPrimitives.meaning (scalarExternalTarget stringEqMod) := by
  have hAcc : Accepted stringEqMod `eqStr := by
    unfold stringEqChecks at checked
    simp only [Bool.and_eq_true] at checked
    unfold Accepted
    cases hRun : Spec.checkTier1Ownership .bits32 stringEqMod `eqStr with
    | ok _ => rfl
    | error _ => rw [hRun] at checked; simp [Except.isOk, Except.toBool] at checked
  obtain ⟨h, _, _, _⟩ := hosted_of_checked_binary artifact hAcc
  exact stringEqControl_meetsContract checked artifact h

section WidenControl
open private mod checks from FirTalos.Binary.ExternalByteControl

/-- Closed compiled `.wasm` control for `UInt8.toUInt32` widening. -/
theorem control_widen_meetsContract
    (checked : checks = true)
    (artifact : CompiledArtifact typedBinaryBackend mod.program #[`zero] `zero) :
    MeetsContract binaryModel artifact scalarPrimitives.meaning
      (scalarExternalTarget mod) :=
  FirTalos.Binary.ExternalByteControl.widen_from_binary checked artifact

end WidenControl

/-- Soundness of the executable fixed-width compiler wrapper `compileWidth`
(exercised on live Lean-compiled `combine` in `ExternalFixedWidthControl`). -/
theorem control_compileWidth_sound
    {m : Spec.Module} {entries : Array Name} {entry : Name}
    (a : CompiledArtifact typedBinaryBackend m.program entries entry)
    (source : checkSource m entry = true)
    (imports : wordRuntimeImports a.artifact.source = true) :
    MeetsContract binaryModel a scalarPrimitives.meaning (scalarExternalTarget m) :=
  checkedWidth_sound a source imports

end FirTalos.Binary.MainTheorem
