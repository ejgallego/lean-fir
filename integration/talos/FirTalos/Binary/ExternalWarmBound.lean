module

public import FirTalos.Binary.RuntimeHeadroomStore
public import FirTalos.Binary.ExternalWarmPinned
public import FirTalos.Binary.KindsKept
import all FirTalos.Binary.HostedStoreRuns
import all FirTalos.Binary.HostedStoreStart

/-!
# Bounded binary runs with pinned warm operations

The warm headroom argument only needs the operation premise to preserve the
initial external implementation. The linked relation carries that equality
alongside the sized room store. -/

@[expose] public section

set_option autoImplicit false

open Lean Wasm Fir.LeanIR Fir.Compiler Fir.Compiler.Contract Fir.Compiler.Primitives Fir.Wasm.Concrete
open Fir.Wasm.Emit.ResidentAllocator FirTalos.Resident.Reuse
open FirTalos.Concrete FirTalos.Correctness FirTalos.Binary.BinaryModel
open FirTalos.HostedSteps FirTalos.HostedTrace
open FirTalos.GenericTargetMachine FirTalos.Binary.Endless
open FirTalos.Binary.HelperStays (FloorLinked)
open FirTalos.Binary.CompiledDecode FirTalos.Binary.CompiledTransport FirTalos.Binary.BinaryPureBridge
open Fir.Wasm.Emit Fir.Wasm.Emit.ResidentPanicReport
open Fir.Wasm.Emit.BinaryNames (prepare)
open private rows_of_decoded from FirTalos.Binary.HostedStoreRuns
open private reportDescriptor_translated_eq from FirTalos.Binary.HostedStoreStart

namespace FirTalos.Linking.Headroom

variable {entry : Name} {entries : Array Name} {program : ImpureProgram}
  {art : BinaryArtifact} {hosted : HostedArtifact} {sym : HostedExport}
  {dsc : ResidentPanicReport.Descriptor} {code : Linker.Code} {ρ : Nat → Nat}
  {tgt : TargetOracle} {init : TargetInit}
  {rows : List Wasm.Function} {decoded : Wasm.Module} {hosts : FirTalos.Concrete.ResolvedHosts}

/-- A warm bounded binary run with operations that preserve the selected
external implementation. -/
theorem pinned_binary_excludes_warm_at {before : Linker.Mod}
    {blocks : ReleasedBlockIndex} {heap : Spec.Heap .bits32} {am : AddrMap}
    {k : Nat} {f : Wasm.Function} {out : RawTargetBehavior}
    (compiled : compileBinaryArtifact program entries = .ok art)
    (d : Decoded art.linked art.bytes rows decoded)
    (beforeRows : Linker.Rows before hosted.adapted.wasmModule)
    (layout : Linker.Layout before art.linked code ρ)
    (resolved : resolveHostsIn (.lists CallGuard.strict) hosted.symbolic = .ok hosts)
    (related : BinaryBlocks art blocks heap init.state.mem am)
    (localFn : hosted.adapted.wasmModule.imports[k]? = none)
    (row : hosted.adapted.wasmModule.funcs[k - hosted.adapted.wasmModule.imports.length]? = some f)
    (args : init.args.size = f.numParams)
    (ready : (initializeInstance hosted (binaryHostedInit art rows blocks init)
      (hostedServices.externals tgt)).host.failure? = none)
    (ops : PinnedRoomOperationsWarmAt before art hosted code ρ rows hosts tgt init (binarySlots art)) :
    let m := hosted.adapted.wasmModule
    let T := Linker.table before art.linked code ρ
    let gs := (m.initialStore : Store Host).globals.globals
    let input := binaryHostedInit art rows blocks init
    let initial := initializeInstance hosted input (hostedServices.externals tgt)
    T.kept k →
    SlotPlaces T ((cacheDeclarations hosted.symbolic).map Prod.fst) (binarySlots art) →
    (∀ i v, T.live i → gs[i]? = some v →
      ((translated art.linked rows).initialStore : Store Unit).globals.globals[T.global i]? = some v) →
    (∀ i j, T.live i → T.live j → i < gs.length → j < gs.length → T.global i = T.global j → i = j) →
    (∀ g, Linker.HeapStart art.linked g → ∀ i, T.live i → i < gs.length → T.global i ≠ g) →
    (∀ i, Bounded (atTime
      (returnMachine (readInstance hosted input) (hostedServices.trap tgt) m hosts.env)
      (hostedCall k initial init) i)) →
    binaryRuns tgt art (T.func k) init out →
    ∀ tr w ev, out ≠ .exhausted tr w ev := by
  intro m T gs input initial kept places globals distinct sep bound run
  let n := translated art.linked rows
  let start := linkedReportFinish art.linked
  let slots := binarySlots art
  obtain ⟨g, startG, rel⟩ := compiled_hostedStoreRel_warm (hosted := hosted) (input := input)
    (externals := hostedServices.externals tgt) (observe := hostedServices.observe tgt) (T := T) (init := init)
    (slots := slots) compiled d related rfl rfl rfl ready places globals distinct sep
  obtain ⟨_, setter, base⟩ := Linker.compiled_frontierSetter compiled d
  obtain ⟨used, flag⟩ := binaryInitialStore_reportHeader (init := init) d setter base.data base.memory related
  have room := roomStore_of_hostedStoreRel rel
    (binaryInitialStore_roomCap (init := init) d setter base.data base.memory related)
    used flag (initializeInstance_trace _ _ _)
  have sized : Sized (RoomStore n T start g init.world (closureDispatch hosted.symbolic)
      (closureDescriptors hosted.symbolic)) gs.length (art.linked.cacheGlobalKinds.size + art.linked.globals.size)
      initial (binaryInitialStore n slots init) :=
    ⟨room, initializeInstance_globals_length ready, compiled_start_globals_length compiled d related slots⟩
  have pinned : Pinned (hostedServices.externals tgt)
      (Sized (RoomStore n T start g init.world (closureDispatch hosted.symbolic)
        (closureDescriptors hosted.symbolic)) gs.length
        (art.linked.cacheGlobalKinds.size + art.linked.globals.size))
      initial (binaryInitialStore n slots init) :=
    ⟨sized, initializeInstance_externals hosted input (hostedServices.externals tgt)⟩
  have fits : start ≤ UInt32.size := rel.startLe.trans (Nat.le_of_lt rel.store.lists.fits)
  have reportBounds := FirTalos.Binary.BinaryModel.translatedReportDescriptor_bounds d
  have first : heapBase ≤ (reportDescriptor n).start := reportBounds.1
  have last : (reportDescriptor n).finish ≤ start := by
    rw [reportBounds.2]
  have header : Fir.Wasm.Emit.ResidentPanicReport.reportHeaderBytes ≤ (reportDescriptor n).byteLength := by
    rw [(reportDescriptor_translated_eq d base.data).2.1]
    decide
  have linked := Linker.linked_of_layout layout beforeRows (rows_of_decoded d)
    (ops g startG roomReading.sized
      (roomWriting rel.startBase first header last fits).sized
      (roomAllocating_slots rel.startBase first header last fits).sized)
    (fun i v alive r at_ => roomGlobalGet i v alive r.1.rel at_)
    (fun i v _ alive r at_ =>
      ⟨⟨roomGlobalSet i v alive r.1.rel at_,
        (List.length_set ..).trans r.1.size,
        (List.length_set ..).trans r.1.size'⟩, r.2⟩)
  have enough := supplied_of_hosted_topCall_run (store := initial) (args := binaryEntryArgs init)
    (cache := readInstance hosted input) (fallback := hostedServices.trap tgt)
    (art := hosted) resolved localFn row (by simp [binaryEntryArgs, args])
  refine bounded_no_exhaust (hosted := hosted) (tgt := tgt) (cache := readInstance hosted input)
    (o := observer n slots init) resolved linked (translated_emitted d)
    (hostedCall_related localFn kept pinned init) (Observer.start_fits _ _ _) ?_ ?_ enough bound
    ((binaryRuns_eq_translated d tgt _ init out).mp run)
  · intro a b r
    have clear := roomReportOpen r.1.rel last
    rintro ⟨_, full⟩
    cases clear.symm.trans full
  · intro a b vs tr w ev r
    exact roomReturned_ne_exhausted_slots r.1.rel last vs tr w ev

/-- The compiled warm theorem with its live-global premise discharged by the
constant placement contract. -/
theorem compiled_pinned_binary_excludes_warm_kept {hosted : HostedArtifact} {sym : HostedExport}
    {entry : Name} {before : Fir.Wasm.Module}
    {rows : List Wasm.Function} {decoded : Wasm.Module} {tgt : TargetOracle} {init : TargetInit}
    {hosts : FirTalos.Concrete.ResolvedHosts}
    {blocks : ReleasedBlockIndex} {heap : Fir.LeanIR.Spec.Heap .bits32} {am : AddrMap}
    {f : Wasm.Function} {out : RawTargetBehavior}
    (compiled : compileBinaryArtifact program entries = .ok art)
    (d : Decoded art.linked art.bytes rows decoded)
    (link : InstanceLinkAt before art entry hosted sym)
    (layout : Linker.Layout before art.linked code ρ)
    (linked : FloorLinked (prepare art.source) art.linked dsc code ρ)
    (same : hosted.symbolic.initializers = art.source.initializers)
    (bare : hosted.symbolic.globals = #[])
    (constants : ConstantsKept art hosted)
    (resolved : resolveHostsIn (.lists CallGuard.strict) hosted.symbolic = .ok hosts)
    (related : BinaryBlocks art blocks heap init.state.mem am)
    (localFn : hosted.adapted.wasmModule.imports[sym.functionIndex]? = none)
    (row : hosted.adapted.wasmModule.funcs[sym.functionIndex -
      hosted.adapted.wasmModule.imports.length]? = some f)
    (args : init.args.size = f.numParams)
    (ready : (initializeInstance hosted (binaryHostedInit art rows blocks init)
      (hostedServices.externals tgt)).host.failure? = none)
    (ops : PinnedRoomOperationsWarmAt before art hosted code ρ rows hosts tgt init (binarySlots art)) :
    let m := hosted.adapted.wasmModule
    let T := Linker.table before art.linked code ρ
    let input := binaryHostedInit art rows blocks init
    let initial := initializeInstance hosted input (hostedServices.externals tgt)
    T.kept sym.functionIndex →
    (∀ i, Bounded (atTime
      (returnMachine (readInstance hosted input) (hostedServices.trap tgt) m hosts.env)
      (hostedCall sym.functionIndex initial init) i)) →
    binaryRuns tgt art (T.func sym.functionIndex) init out →
    ∀ tr w ev, out ≠ .exhausted tr w ev := by
  intro m T input initial kept
  obtain ⟨distinct, sep⟩ := compiled_hosted_apart compiled d linked same bare before
  exact pinned_binary_excludes_warm_at (hosted := hosted) (init := init) (tgt := tgt)
    compiled d link.rows layout resolved related localFn row args ready ops kept
    (compiled_hostedPlaces compiled linked before same)
    (compiled_hosted_globals compiled d linked same bare constants before)
    distinct sep

end FirTalos.Linking.Headroom
