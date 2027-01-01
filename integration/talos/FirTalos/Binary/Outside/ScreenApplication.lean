import FirTalos.Binary.Outside.ScreenPlacement
import FirTalos.Binary.Outside.ScreenObservation
import FirTalos.Binary.Outside.ScreenBound

/-!
# Comparing decoded entry calls on a clean trace

Both comparisons use the existing placement, closure cells and initial
store relation. The only change is the environment of the internal
simulation.
-/

set_option autoImplicit false
namespace FirTalos.Linking.Joint

open Lean Wasm Fir.LeanIR Fir.Compiler Fir.Compiler.Contract Fir.Compiler.Primitives
open Fir.Wasm Fir.Wasm.Concrete Fir.Wasm.Concrete.SpecHeap Fir.Wasm.Emit
open Fir.Wasm.Emit.ResidentAllocator FirTalos.Resident.Reuse
open FirTalos.Concrete FirTalos.Correctness FirTalos.HostedSteps FirTalos.HostedTrace
open FirTalos.GenericTargetMachine FirTalos.Binary.Endless
open FirTalos.Binary FirTalos.Binary.BinaryModel FirTalos.Binary.ExternalOracleBridge
open FirTalos.Binary.CompiledDecode FirTalos.Binary.CompiledTransport FirTalos.Binary.BinaryPureBridge
open FirTalos.Binary.HelperStays (FloorLinked ClosureOps)
open Fir.Wasm.Emit.ResidentPanicReport
open Fir.Wasm.Emit.BinaryNames (prepare reference)
open FirTalos.HostedValidate
open Headroom
open private rows_of_decoded from FirTalos.Binary.HostedStoreRuns
open private reportDescriptor_translated_eq from FirTalos.Binary.HostedStoreStart

variable {prims : Primitives} {host : TableHost}
open private start_related idle_with_cells appEnv_guard from FirTalos.Binary.JointApplication

variable {K : ClosureEntry host} {program : ImpureProgram} {entries : Array Name} {art : BinaryArtifact}
  {hosted : HostedArtifact} {rows : List Wasm.Function} {decoded : Wasm.Module} {dsc : ResidentPanicReport.Descriptor}
  {c : Linker.Code} {ρ : Nat → Nat} {before : FwModule} {blocks : ReleasedBlockIndex} {heap : Spec.Heap .bits32}
  {am : AddrMap} {tgt : TargetOracle} {init : TargetInit} {hosts : FirTalos.Concrete.ResolvedHosts}
  {k : Nat} {f : Wasm.Function} {out : RawTargetBehavior} {tight : CallGuard}
  {hosts' : FirTalos.Concrete.ResolvedHosts}

/-- Safe hosted execution refines through the original decoded binary. -/
theorem screened_binaryRuns {entry : Name} {sym : HostedExport} {exp : Nat} {binaryAbi : HostedAbi}
    {raw : RawTargetBehavior}
    (compiled : compileBinaryArtifact program entries = .ok art) (d : Decoded art.linked art.bytes rows decoded)
    (link : InstanceLinkAt before art entry hosted sym)
    (binary : typedExportLookup art.bytes (Fir.Wasm.Symbol.binaryName entry) = some (exp, binaryAbi))
    (layout : Linker.Layout before art.linked c ρ) (linked : FloorLinked (prepare art.source) art.linked dsc c ρ)
    (same : hosted.symbolic.initializers = art.source.initializers) (bare : hosted.symbolic.globals = #[])
    (constants : ConstantsKept art hosted) (related : BinaryBlocks art blocks heap init.state.mem am)
    (resolved : resolveHostsIn (.lists CallGuard.strict) hosted.symbolic = .ok hosts)
    (tighter : Tighter tight .strict) (guarded : resolveHostsIn (.lists tight) hosted.symbolic = .ok hosts')
    (args : init.args.size = sym.symbolicFunction.params.size)
    (operations : ∀ g, Linker.HeapStart art.linked g → ∃ cells,
      AppCells K art.linked (translated art.linked rows) ρ art.source.cacheGlobalCount g cells ∧
      ScreenOperations K before art hosted c ρ rows hosts tgt init (binarySlots art) g cells)
    (idle : ∀ {f}, hosted.adapted.wasmModule.funcs[sym.sourceIndex]? = some f → ∀ fallback,
      IdleRun hosted.adapted.wasmModule hosts'.env (Ordinary K art hosted)
        (readInstance hosted (binaryHostedInit art rows blocks init)) fallback
        (entryFrame (initializeInstance hosted (binaryHostedInit art rows blocks init) (hostedServices.externals tgt)) f
          (binaryHostedInit art rows blocks init)))
    (clean : ∀ {f}, hosted.adapted.wasmModule.funcs[sym.sourceIndex]? = some f → init.args.size = f.numParams →
      CleanRun hosted.adapted.wasmModule hosts'.env (readInstance hosted (binaryHostedInit art rows blocks init))
        (hostedServices.trap tgt)
        (entryFrame (initializeInstance hosted (binaryHostedInit art rows blocks init) (hostedServices.externals tgt)) f
          (binaryHostedInit art rows blocks init)))
    (run : instanceRunsIn (.lists tight) hostedServices tgt hosted sym (binaryHostedInit art rows blocks init) raw)
    (can : raw.isSafe ∧ ∀ tr w err, raw ≠ .definedFail tr w err)
    (exec : binaryRuns tgt art exp init out) :
    Behavior.Refines Eq (LinkedResult (linkedReportFinish art.linked)) (binaryValidCut tgt art exp init) out
      (atWorld init.world raw) := by
  let input := binaryHostedInit art rows blocks init
  let initial := initializeInstance hosted input (hostedServices.externals tgt)
  let slots := binarySlots art
  have requested := Binary.CompiledAbi.requested_of_resolved (compileBinary_eq_ok_iff.mpr ⟨art, compiled, rfl⟩) binary
  obtain ⟨kept, target, localFn, offset, f, row, params, _⟩ :=
    requested_instance (code := c) (ρ := ρ) compiled d requested link binary
  have ready : initial.host.failure? = none := instance_ready_of_safe run can.1
  obtain ⟨g, cells, startG, known, sized, state⟩ := start_related (K := K) (before := before) (tgt := tgt) (init := init)
    compiled d linked same bare constants related ready operations
  have places := compiled_hostedPlaces (hosted := hosted) compiled linked before same
  have joined := linked_observing d layout link.rows known.1
  subst target
  exact screened_entry_refines (blocks := blocks) d joined resolved tighter guarded
    (FrontierExport.compiled compiled d startG) localFn offset row (args.trans params.symm)
    (fun r => hostedStoreRel_observerView r.1.1.rel fun _ => returnedCaches_readInstance
      (hosted := hosted) (slots := slots) (input := input) r.1.1.rel places (r.1.1.size ▸ hosted_slots_range hosted))
    (hostedCall_related localFn kept ⟨⟨sized, initializeInstance_externals hosted input _⟩, state⟩ init)
    (fun fallback => idle_with_cells cells (idle row fallback)) (clean row (args.trans params.symm)) ready run can exec

/-- The headroom guarantee also passes through the screened table. -/
theorem screened_excludes
    (compiled : compileBinaryArtifact program entries = .ok art) (d : Decoded art.linked art.bytes rows decoded)
    (beforeRows : Linker.Rows before hosted.adapted.wasmModule)
    (layout : Linker.Layout before art.linked c ρ) (linked : FloorLinked (prepare art.source) art.linked dsc c ρ)
    (same : hosted.symbolic.initializers = art.source.initializers) (bare : hosted.symbolic.globals = #[])
    (constants : ConstantsKept art hosted) (related : BinaryBlocks art blocks heap init.state.mem am)
    (resolved : resolveHostsIn (.lists CallGuard.strict) hosted.symbolic = .ok hosts)
    (tighter : Tighter tight .strict) (guarded : resolveHostsIn (.lists tight) hosted.symbolic = .ok hosts')
    (localFn : hosted.adapted.wasmModule.imports[k]? = none)
    (row : hosted.adapted.wasmModule.funcs[k - hosted.adapted.wasmModule.imports.length]? = some f)
    (args : init.args.size = f.numParams)
    (operations : ∀ g, Linker.HeapStart art.linked g → ∃ cells,
      AppCells K art.linked (translated art.linked rows) ρ art.source.cacheGlobalCount g cells ∧
      ScreenOperations K before art hosted c ρ rows hosts tgt init (binarySlots art) g cells)
    (kept : (Linker.table before art.linked c ρ).kept k) :
    let input := binaryHostedInit art rows blocks init
    let initial := initializeInstance hosted input (hostedServices.externals tgt)
    initial.host.failure? = none →
    IdleRun hosted.adapted.wasmModule hosts'.env (Ordinary K art hosted) (readInstance hosted input)
      (hostedServices.trap tgt) (entryFrame initial f input) →
    CleanRun hosted.adapted.wasmModule hosts'.env (readInstance hosted input)
      (hostedServices.trap tgt) (entryFrame initial f input) →
    (∀ i, Bounded (atTime (returnMachine (readInstance hosted input) (hostedServices.trap tgt)
      hosted.adapted.wasmModule hosts'.env) (hostedCall k initial init) i)) →
    binaryRuns tgt art ((Linker.table before art.linked c ρ).func k) init out → ∀ tr w ev, out ≠ .exhausted tr w ev := by
  intro input initial ready idle clean bound run
  let n := translated art.linked rows
  let T := Linker.table before art.linked c ρ
  let start := linkedReportFinish art.linked
  let slots := binarySlots art
  obtain ⟨g, cells, startG, known, sized, state⟩ := start_related (K := K) (before := before) (tgt := tgt) (init := init)
    compiled d linked same bare constants related ready operations
  have rel := sized.rel
  obtain ⟨_, setter, base⟩ := Linker.compiled_frontierSetter compiled d
  obtain ⟨used, flag⟩ := binaryInitialStore_reportHeader (init := init) d setter base.data base.memory related
  have room := roomStore_of_hostedStoreRel rel
    (binaryInitialStore_roomCap (init := init) d setter base.data base.memory related) used flag (initializeInstance_trace _ _ _)
  have last := (translatedReportDescriptor_bounds d).2.le
  have header : reportHeaderBytes ≤ (reportDescriptor n).byteLength := by
    rw [(reportDescriptor_translated_eq d base.data).2.1]
    decide
  have joined := Linker.linked_of_layout layout beforeRows (rows_of_decoded d) known.2
    (fun i v alive r at_ => roomGlobalGet i v alive r.1.1.rel at_)
    (fun i v _ alive r at_ =>
      ⟨⟨⟨roomGlobalSet i v alive r.1.1.rel at_, (List.length_set ..).trans r.1.1.size,
        (List.length_set ..).trans r.1.1.size'⟩, r.1.2⟩,
        r.2.globalSet v alive (List.getElem?_eq_some_iff.mp at_).1⟩)
  rw [appEnv_guard] at joined
  have refuses := resolved_refuses tighter guarded resolved
  have unused := Unrefused.of_bounded bound
  refine bounded_no_exhaust_screen (hosted := hosted) (tgt := tgt) (cache := readInstance hosted input)
    (o := observer n slots init) resolved joined (translated_emitted d)
    (hostedCall_related localFn kept
      ⟨⟨⟨room, sized.size, sized.size'⟩, initializeInstance_externals hosted input _⟩, state⟩ init)
    (Observer.start_fits _ _ _) ?_ ?_
    (supplied_of_hosted_topCall_run (store := initial) (args := binaryEntryArgs init) (art := hosted) resolved localFn
      row (by simp [binaryEntryArgs, args]))
    (fun i => atTime_guard refuses unused i ▸ bound i)
    ((IdleRun.outer (init := init) localFn row args (idle_with_cells cells idle)).guard refuses unused)
    ((CleanRun.outer (init := init) localFn row args clean).guard refuses unused)
    ((binaryRuns_eq_translated d tgt _ init out).mp run)
  · intro a b r
    have clear := roomReportOpen r.1.1.rel last
    rintro ⟨_, full⟩
    cases clear.symm.trans full
  · intro a b vs tr w ev r
    exact roomReturned_ne_exhausted_slots r.1.1.rel last vs tr w ev

end FirTalos.Linking.Joint
