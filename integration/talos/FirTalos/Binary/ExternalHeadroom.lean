import FirTalos.Binary.ExternalGrowth
import FirTalos.Binary.ExternalEntry
import FirTalos.Binary.ExternalPinned
import FirTalos.Binary.ExternalEntryBound
import FirTalos.Binary.RuntimeHeadroomEntry

/-!
# Headroom for binary runs with a fixed external host

Preserve the external handler from entry through the room-sensitive table.
-/

set_option autoImplicit false

open Lean Wasm Fir.LeanIR Fir.Compiler Fir.Compiler.Contract Fir.Compiler.Primitives Fir.Wasm.Concrete
open Fir.Wasm.Emit.ResidentAllocator FirTalos.Resident.Reuse
open FirTalos.Concrete FirTalos.Correctness FirTalos.Binary.BinaryModel
open FirTalos.HostedSteps
open FirTalos.Binary.CompiledDecode FirTalos.Binary.CompiledTransport FirTalos.Binary.BinaryPureBridge
open Fir.Wasm.Emit Fir.Wasm.Emit.ResidentPanicReport

open private reportDescriptor_translated_eq from FirTalos.Binary.HostedStoreStart

namespace FirTalos.Linking.Headroom

open Lean Wasm Fir.LeanIR Fir.Wasm.Concrete Fir.Wasm.Concrete.SpecHeap Fir.Compiler Fir.Compiler.Contract
open FirTalos.Concrete FirTalos.Correctness FirTalos.HostedSteps FirTalos.HostedTrace
open FirTalos.GenericTargetMachine FirTalos.ExecSteps FirTalos.Binary.Endless
open FirTalos.Binary.BinaryModel FirTalos.Binary.CompiledDecode FirTalos.Binary.CompiledTransport
open Fir.Wasm.Emit.BinaryNames (prepare)
open private rows_of_decoded from FirTalos.Binary.HostedStoreRuns
open private no_slots from FirTalos.Binary.HostedInstanceRuns

variable {entry : Name} {entries : Array Name} {program : ImpureProgram}
  {art : BinaryArtifact} {hosted : HostedArtifact} {sym : HostedExport}
  {code : Linker.Code} {ρ : Nat → Nat} {tgt : TargetOracle} {init : TargetInit}
  {rows : List Wasm.Function} {decoded : Wasm.Module} {hosts : FirTalos.Concrete.ResolvedHosts}

/-- Rule out all exhausted outcomes once the hosted cursor is bounded. -/
theorem pinned_binary_excludes {blocks : ReleasedBlockIndex} {heap : Spec.Heap .bits32} {am : AddrMap}
    {f : Wasm.Function} {out : RawTargetBehavior}
    (compiled : compileBinaryArtifact program entries = .ok art)
    (d : Decoded art.linked art.bytes rows decoded)
    (link : EntryLink art entry hosted sym)
    (layout : Linker.Layout (prepare art.source) art.linked code ρ)
    (resolved : resolveHostsIn (.lists CallGuard.strict) hosted.symbolic = .ok hosts)
    (related : BinaryBlocks art blocks heap init.state.mem am)
    (localFn : hosted.adapted.wasmModule.imports[sym.functionIndex]? = none)
    (row : hosted.adapted.wasmModule.funcs[sym.functionIndex -
      hosted.adapted.wasmModule.imports.length]? = some f)
    (args : init.args.size = f.numParams)
    (ops : PinnedRoomOperations art hosted code ρ rows hosts tgt init)
    (noSlots : binarySlots art = []) :
    let m := hosted.adapted.wasmModule
    let T := Linker.table (prepare art.source) art.linked code ρ
    let input := binaryHostedInit art rows blocks init
    let initial := entryStore hosted input (hostedServices.externals tgt)
    T.kept sym.functionIndex →
    (∀ i, Bounded (atTime
      (returnMachine (readInstance hosted input) (hostedServices.trap tgt) m hosts.env)
      (hostedCall sym.functionIndex initial init) i)) →
    binaryRuns tgt art (T.func sym.functionIndex) init out →
    ∀ tr w ev, out ≠ .exhausted tr w ev := by
  intro m T input initial kept bound run
  let n := translated art.linked rows
  let start := linkedReportFinish art.linked
  have initialSlots : initial.globals.globals = [] := no_slots link
  obtain ⟨g, startG, rel⟩ := compiled_hostedStoreRel_start (a₀ := initial)
    (dispatch := closureDispatch hosted.symbolic) (descriptors := closureDescriptors hosted.symbolic)
    (observe := hostedServices.observe tgt) (T := T) (init := init) compiled d related
    rfl rfl rfl rfl rfl rfl (by simp [initialSlots]) (by simp [initialSlots])
    (by simp [initialSlots])
  obtain ⟨_, setter, base⟩ := Linker.compiled_frontierSetter compiled d
  obtain ⟨used, flag⟩ := binaryInitialStore_reportHeader (init := init) d setter base.data base.memory related
  have ready := roomStore_of_hostedStoreRel rel
    (binaryInitialStore_roomCap (init := init) d setter base.data base.memory related)
    used flag
  have fits : start ≤ UInt32.size := rel.startLe.trans (Nat.le_of_lt rel.store.lists.fits)
  have desc : reportDescriptor decoded = reportDescriptor n := (binary_transport_step d).2.1
  have first : heapBase ≤ (reportDescriptor n).start := by
    rw [← desc, (reportDescriptor_eq_linked d).1]
    exact linkedReportStart_ge_heapBase _
  have last : (reportDescriptor n).finish ≤ start := by
    rw [← desc, (reportDescriptor_eq_linked d).2]
  have header : Fir.Wasm.Emit.ResidentPanicReport.reportHeaderBytes ≤ (reportDescriptor n).byteLength := by
    rw [(reportDescriptor_translated_eq d base.data).2.1]
    decide
  have pinned : Pinned (hostedServices.externals tgt) (RoomStore n T start g init.world
      (closureDispatch hosted.symbolic) (closureDescriptors hosted.symbolic)) initial
      (binaryInitialStore n [] init) := ⟨ready, rfl⟩
  have linked := Linker.linked_of_layout layout link.rows (rows_of_decoded d)
    (ops g startG roomReading (roomWriting rel.startBase first header last fits)
      (roomAllocating rel.startBase first header last fits)) (fun {_ _} i v live h => roomGlobalGet i v live h.1)
      (fun {_ _} i v {_} live h found => ⟨roomGlobalSet i v live h.1 found, h.2⟩)
  have enough := supplied_of_hosted_topCall_run (store := initial) (args := binaryEntryArgs init)
    (cache := readInstance hosted input) (fallback := hostedServices.trap tgt)
    (art := hosted) resolved localFn row (by simp [binaryEntryArgs, args])
  refine bounded_no_exhaust (hosted := hosted) (tgt := tgt) (cache := readInstance hosted input)
    (o := observer n [] init) resolved linked (translated_emitted d)
    (hostedCall_related localFn kept pinned init) (Observer.start_fits _ _ _) ?_ ?_ enough bound
    (noSlots ▸ (binaryRuns_eq_translated d tgt _ init out).mp run)
  · intro a b r
    have clear : readPanicReports b.mem (reportDescriptor n) = .ok (#[], false) := roomReportOpen r.1 header last
    simp [observer, clear]
  · intro a b vs tr w ev r
    exact roomReturned_ne_exhausted r.1 header last vs tr w ev

end FirTalos.Linking.Headroom

namespace FirTalos.Linking.Headroom

open Lean Fir.LeanIR Fir.Compiler Fir.Compiler.Contract
open Fir.Wasm.Concrete Fir.Wasm.Concrete.SpecHeap FirTalos.HostedSteps
open FirTalos.Concrete FirTalos.HostedTrace FirTalos.GenericTargetMachine FirTalos.Correctness
open FirTalos.Binary.Endless
open FirTalos.Binary.BinaryModel

variable {tgt : TargetOracle} {cache : CacheProjection}
  {init : TargetInit} {k : Nat} {f : Wasm.Function} {a : Wasm.Store Host}

open private underCall underCall_store time_under from FirTalos.Binary.HostedEntryRuns

open FirTalos.Binary.RuntimeDecrementBridge (marker_empty_in)

/-- The outer call preserves the bound. On the finite return path the
initial handler is recovered at every intermediate state. -/
theorem hostedCall_bounded_external {reuse : FirTalos.Concrete.Hosting}
    {hosted : HostedArtifact} {hosts : FirTalos.Concrete.ResolvedHosts}
    (resolved : resolveHostsIn reuse hosted.symbolic = .ok hosts)
    (localFn : hosted.adapted.wasmModule.imports[k]? = none)
    (row : hosted.adapted.wasmModule.funcs[k - hosted.adapted.wasmModule.imports.length]? = some f)
    (args : init.args.size = f.numParams)
    (clear : a.host.failure? = none)
    (grow : GrowingAt hosted.adapted.wasmModule hosts.env a.host.externals)
    (body : ∀ i, Bounded (atTime
      (returnMachine cache (hostedServices.trap tgt) hosted.adapted.wasmModule hosts.env)
      (entryFrame a f init) i)) :
    ∀ i, Bounded (atTime
      (returnMachine cache (hostedServices.trap tgt) hosted.adapted.wasmModule hosts.env)
      (hostedCall k a init) i) := by
  let m := hosted.adapted.wasmModule
  let env := hosts.env
  intro i
  cases i with
  | zero =>
    simpa [Bounded, entryFrame, hostedCall] using body 0
  | succ i =>
    cases sourceAt : atTime (returnMachine cache (hostedServices.trap tgt) m env)
        (entryFrame a f init) i with
    | inr s =>
      have sourceBound := body i
      rw [sourceAt] at sourceBound
      have shifted := time_under (cache := cache) (fallback := hostedServices.trap tgt)
        (m := m) (env := env) (init := init) (k := k) (a := a) (f := f)
        localFn row args sourceAt
      rw [shifted]
      change (underCall f.results.length init s).store.host.runtime.heap.heapCursor < wordModulus
      rw [underCall_store]
      exact sourceBound
    | inl c =>
      have sourceBound := body i
      rw [sourceAt] at sourceBound
      cases c with
      | terminates tr w result =>
        have resultBound : result.final.mem.heapCursor < wordModulus := sourceBound
        have bodyRun : TraceRuns
            (returnMachine cache (hostedServices.trap tgt) m env) hostedTrace hostedWorld
            (entryFrame a f init) (.terminates tr w result) :=
          .finite sourceAt
        have unused : ∀ n st,
            .terminates tr w result ≠ hostedServices.trap tgt n st := by
          intro n st
          exact (hostedServices.failed tgt n st tr w result).symm
        have bodyRunWrong := run_without_fallback
          (fallback' := fun _ st => .goesWrong st.host.runtime.trace) bodyRun unused
        have callRunWrong := hostedCall_runs_adapted (hosted := hosted) (cache := cache)
          (fallback := fun _ st => .goesWrong st.host.runtime.trace)
          (init := init) (k := k) (f := f) (a := a)
          resolved localFn row args unsafeTrapFallback_goesWrong bodyRunWrong (by trivial)
        have callRun := run_without_fallback
          (fallback := fun _ st => .goesWrong st.host.runtime.trace)
          (fallback' := hostedServices.trap tgt) callRunWrong (by
            intro n st eq
            cases eq)
        have stopExists : ∃ n, atTime
            (returnMachine cache (hostedServices.trap tgt) m env) (hostedCall k a init) n =
            .inl (.terminates tr w result) := by
          cases callRun with
          | finite stop => exact ⟨_, stop⟩
          | @infinite states _ path outcome => cases outcome
        obtain ⟨stopIndex, stop⟩ := stopExists
        have stopBound : Bounded (GenericTargetMachine.atTime
            (returnMachine cache (hostedServices.trap tgt) m env) (hostedCall k a init) stopIndex) := by
          rw [stop]
          exact resultBound
        rcases le_total (i+1) stopIndex with earlier | later
        · refine bounded_earlier_of_growingAt (m := m) (env := env) (cache := cache) (tgt := tgt)
            grow ?_ earlier stopBound
          intro j state atState
          exact (marker_empty_in (start := hostedCall k a init) hosted.adaptedFromSource
            resolved clear j atState).2
        · have endAt := GenericTargetMachine.stopped stop later
          rw [endAt]
          exact resultBound
      | definedFail trace world failure => cases sourceBound
      | silentDiverges trace world => cases sourceBound
      | reacts events => cases sourceBound
      | goesWrong trace => cases sourceBound
      | exhausted trace world witness => cases sourceBound

end FirTalos.Linking.Headroom

namespace FirTalos.Linking

open Lean Lean.Compiler Fir.LeanIR Fir.Compiler Fir.Compiler.Contract Fir.Compiler.Primitives
open Fir.Wasm.Concrete Fir.Wasm.Concrete.SpecHeap
open FirTalos.Concrete FirTalos.Correctness FirTalos.GenericTargetMachine
open FirTalos.HostedSteps FirTalos.HostedTrace FirTalos.Resident.Reuse
open FirTalos.Binary.BinaryModel FirTalos.Binary.CompiledDecode
open Fir.Wasm.Emit.BinaryNames (prepare)
open Headroom FirTalos.TailCallRefinement FirTalos.ExportRoutingRefinement
open private compiled_code_entry from FirTalos.HostedVoidEntry

variable {mod : Spec.Module} {entries : Array Name} {entry : Name}
  {src : Spec.ExternalOracle .bits32} {tgt : TargetOracle}
  {code : Linker.Code} {ρ : Nat → Nat}

set_option maxHeartbeats 1100000 in
/-- Resource safety for a fixed host. The small run in the binary budget
can use another source oracle, so the transfer to the simulated oracle
is required only for an actual headroom witness and a legal start. -/
theorem external_headroom {Ext : Name → Prop}
    (artifact : CompiledArtifact typedBinaryBackend mod.program entries entry)
    (h : CompiledArtifact FirTalos.hostedBackend mod.program entries entry)
    (accepted : Accepted mod entry)
    (empty : artifact.artifact.source.initializers = #[])
    (imports : SupportedExternalKeys Ext artifact.artifact.source)
    (admissible : Spec.ExternalOracle.Admissible mod src)
    (oracleRel : OracleRel mod (MemRel true (ClosureTables.ofModule h.artifact.symbolic)) src tgt)
    (frugal : Frugal mod (MemRel true (ClosureTables.ofModule h.artifact.symbolic)) src tgt)
    (grows : ExternalCallCursorGrow Ext (hostedServices.externals tgt))
    (layout : Linker.Layout (prepare artifact.artifact.source) artifact.artifact.linked code ρ)
    (kind : (mod.metaOf entry).initClass = .regular ∨ (mod.metaOf entry).initClass = .simpleGround) :
    let art := artifact.artifact
    let legal := LegalInput mod entry (binarySlots art) src (binaryHeapRel art) HostedAbiMatches
    let starts := RelatedStart (binaryHeapRel art) artifact
    (∀ input, legal artifact.abi input → ∀ n tr world why,
      Spec.atTime mod (Spec.stickyRcPolicy .bits32) src
        (Spec.start mod entry input.args input.rt) n ≠ .inl (.definedFail tr world why)) →
    (∀ input init, legal artifact.abi input → starts input init →
      (∃ base : Nat, base + floorBytes < wordModulus ∧
        init.state.mem.heapCursor ≤ base + heapBytes input.rt.heap) →
      ∀ prims other, Hosts mod prims (binaryHostRel art) other tgt →
      Frugal mod (binaryHostRel art) other tgt →
      SmallRun mod other entry input → SmallRun mod src entry input) →
    (h.artifact.symbolic = art.source →
      Renaming.Tables art.source (prepare art.source) (Fir.Wasm.Emit.BinaryNames.reference art.source) →
      ∀ hosts, resolveHostsIn (.lists CallGuard.strict) h.artifact.symbolic = .ok hosts →
      ∀ rows decoded, Decoded art.linked art.bytes rows decoded → ∀ input init,
      legal artifact.abi input → starts input init →
      PinnedRoomOperations art h.artifact code ρ rows hosts tgt init) →
    NoExhaustionWithinHeadroom artifact legal (RelatedStart (binaryHeapRel art))
      (binaryModel.FitsHeadroom art tgt mod entry) (binaryModel.Behaves tgt) := by
  intro art legal starts noFail transfer ops input init valid start room tr w ev behavior
  obtain ⟨out, run, matchOut⟩ := behavior
  cases out <;> cases matchOut
  obtain ⟨compiled, bytes⟩ := Binary.CompilerImports.binaryBackend_compile_ok_decomp
    typedExportLookup artifact.compiled
  obtain ⟨rows, decoded, d⟩ := compileBinaryArtifact_decodes compiled
  obtain ⟨link, same, tables⟩ := EntryLink.compiled compiled h empty
  obtain ⟨_, resolve⟩ := HostedCompileResolves.resolveHosts_of_hostedBackend_accepted accepted h
  obtain ⟨hosts, resolved⟩ := resolveHosts_reuse (reuse := .lists CallGuard.strict) resolve
  have importsH : SupportedExternalKeys Ext h.artifact.symbolic := same.symm ▸ imports
  have route : RoutedEntryGrowth h hosts tgt := by
    intro m n r mid order adapted resolution
    have resolvedN : resolveHostsIn (.lists CallGuard.strict) n = .ok hosts := by
      rwa [order.output, resolveHostsIn_eliminateDirectSelfCalls _ order.elim] at resolution
    have importsN : SupportedExternalKeys Ext n := by
      obtain ⟨_, _, moduleEq⟩ := eliminateDirectSelfCalls_module_eq order.elim
      unfold SupportedExternalKeys at importsH
      rw [order.output, moduleEq] at importsH
      exact importsH
    intro c trap i s t fixed step
    exact growingAt_of_importedCallsGrowAt
      (importedCallsGrowAt_of_resolved_externalImports adapted resolvedN importsN grows) fixed step
  obtain ⟨bound, prims, oracle, host, cost, small⟩ := room
  have smallSrc := transfer input init valid start bound prims oracle host cost small
  have operations := ops same tables hosts resolved rows decoded d input init valid start
  obtain ⟨_, _, _, found, isCode, repr⟩ := compiled_code_entry h accepted.wide
  have requested := Binary.CompiledAbi.requested_of_resolved bytes artifact.exported
  obtain ⟨live, target, localFn, offset, f, row, params, _⟩ :=
    requested_entry (code := code) (ρ := ρ) compiled d requested link artifact.exported
  obtain ⟨world, am, state, args⟩ := start
  obtain ⟨blocks, related⟩ := state.heap
  let initial := binaryHostedInit art rows blocks init
  have startH := binaryHostedInit_related (blocks := blocks) (input := input) (init := init)
    artifact h same d ⟨world, am, ⟨related, state.caches, state.host⟩, args⟩
  have count : init.args.size = f.numParams :=
    args.1.trans ((binary_entry_arity compiled link artifact.exported valid).trans params.symm)
  have body := entry_bounded_with_externals (init := initial) (tgt := tgt) h accepted link.empty
    found kind isCode repr valid (by rw [binarySlots_empty empty]; simp) startH resolved row count
    bound admissible oracleRel frugal smallSrc (noFail input valid) route
  have realRow := offset.symm ▸ row
  have growth : GrowingAt h.artifact.adapted.wasmModule hosts.env (hostedServices.externals tgt) :=
    growingAt_of_importedCallsGrowAt (importedCallsGrowAt_of_resolved_externalImports
      h.artifact.adaptedFromSource resolved importsH grows)
  have outer := hostedCall_bounded_external (hosted := h.artifact) (tgt := tgt)
    (a := entryStore h.artifact initial (hostedServices.externals tgt))
    resolved localFn realRow count rfl growth body
  exact pinned_binary_excludes (init := init) (tgt := tgt) compiled d link layout resolved related
    localFn realRow count operations (binarySlots_empty empty) live outer (target.symm ▸ run) tr w ev rfl

end FirTalos.Linking
