import FirTalos.Binary.ExternalPinned

/-!
# Binary runs with a fixed scalar host

The store relation carries the oracle used by the hosted entry through
the linker. The report projection only observes public events. The source
outcome condition accounts for the world and the initial fault prefix.
-/

set_option autoImplicit false
namespace FirTalos.Linking

open Wasm Fir.Wasm.Concrete Fir.Wasm.Concrete.SpecHeap Fir.Compiler Fir.Compiler.Contract
open Fir.Compiler.Primitives FirTalos.Concrete FirTalos.Correctness FirTalos.HostedSteps
open FirTalos.HostedTrace FirTalos.GenericTargetMachine FirTalos.Binary.Endless
open FirTalos.Binary.BinaryModel FirTalos.Binary.CompiledDecode FirTalos.Binary.CompiledTransport
open FirTalos.Resident.Reuse

open FirTalos.ExecSteps
open Fir.Wasm.Emit.BinaryNames (prepare)
open private rows_of_decoded from FirTalos.Binary.HostedStoreRuns
open private no_slots service_unused replay_closed from FirTalos.Binary.HostedInstanceRuns

variable {hosted : HostedArtifact} {art : BinaryArtifact}
  {sym : HostedExport} {entry : Lean.Name} {entries : Array Lean.Name}
  {program : Fir.LeanIR.ImpureProgram}
  {code : Linker.Code} {ρ : Nat → Nat}
  {rows : List Wasm.Function} {decoded : Wasm.Module}
  {init : TargetInit} {tgt : TargetOracle}

set_option maxHeartbeats 900000 in
/-- The linker sees the same external implementation as the initialized
host. The ordinary calls and the final observation use the same stores. -/
theorem pinned_instance_binaryRuns {exp : Nat} {binaryAbi : HostedAbi}
    {blocks : ReleasedBlockIndex} {h : Fir.LeanIR.Spec.Heap .bits32} {addrMap : AddrMap}
    {hosts : FirTalos.Concrete.ResolvedHosts} {raw out : RawTargetBehavior}
    (compiled : compileBinaryArtifact program entries = .ok art)
    (d : Decoded art.linked art.bytes rows decoded)
    (link : EntryLink art entry hosted sym)
    (binary : typedExportLookup art.bytes (Fir.Wasm.Symbol.binaryName entry) = some (exp, binaryAbi))
    (layout : Linker.Layout (prepare art.source) art.linked code ρ)
    (resolved : resolveHostsIn (.lists CallGuard.strict) hosted.symbolic = .ok hosts)
    (related : BinaryBlocks art blocks h init.state.mem addrMap)
    (args : init.args.size = sym.symbolicFunction.params.size)
    (noSlots : binarySlots art = []) :
    PinnedResidentOperations art hosted code ρ rows hosts tgt init →
    instanceRunsIn (.lists CallGuard.strict) hostedServices tgt hosted sym
      (binaryHostedInit art rows blocks init) raw →
    raw.isSafe → (∀ tr w err, raw ≠ .definedFail tr w err) →
    binaryRuns tgt art exp init out →
    Behavior.Refines Eq (LinkedResult (linkedReportFinish art.linked)) (binaryValidCut tgt art exp init) out (atWorld init.world raw) := by
  intro ops run safe noFail exec
  have compiledBytes : compileBinary program entries = .ok art.bytes :=
    compileBinary_eq_ok_iff.mpr ⟨art, compiled, rfl⟩
  have requested := Binary.CompiledAbi.requested_of_resolved compiledBytes binary
  obtain ⟨kept, target, localFn, offset, f, row, params, _⟩ :=
    requested_entry (code := code) (ρ := ρ) compiled d requested link binary
  have bare := link.empty
  have slots := no_slots link
  let input := binaryHostedInit art rows blocks init
  have ready : (entryStore hosted input (hostedServices.externals tgt)).host.failure? = none := rfl
  unfold instanceRunsIn at run
  dsimp only at run
  rw [initializeInstance_empty bare] at run
  rw [show (entryStore hosted (binaryHostedInit art rows blocks init)
    (hostedServices.externals tgt)).host.failure? = none from ready] at run
  simp only [Option.isSome_none, Bool.false_eq_true, ↓reduceIte, rawAtIn, resolved, row] at run
  obtain ⟨c, trace, rfl⟩ := run
  have clean : c.isSafe := by
    cases c <;> trivial
  have replay := run_without_fallback (fallback' := fun _ a => .goesWrong a.host.runtime.trace)
    trace (service_unused (tgt := tgt) safe noFail)
  let n := translated art.linked rows
  let m := hosted.adapted.wasmModule
  let T := Linker.table (prepare art.source) art.linked code ρ
  let start := linkedReportFinish art.linked
  let observe := hostedServices.observe tgt
  let initial := entryStore hosted input (hostedServices.externals tgt)
  let cache := readInstance hosted input
  have initialSlots : initial.globals.globals = [] := slots
  obtain ⟨g, hStart, rel⟩ := compiled_hostedStoreRel_start (a₀ := initial)
    (dispatch := closureDispatch hosted.symbolic) (descriptors := closureDescriptors hosted.symbolic)
    (observe := observe) (T := T) (init := init) compiled d related
    rfl rfl rfl rfl rfl rfl (by simp [initialSlots]) (by simp [initialSlots]) (by simp [initialSlots])
  let R := Pinned (hostedServices.externals tgt) (HostedStoreRel n T start g init.world
    (closureDispatch hosted.symbolic) (closureDescriptors hosted.symbolic) (ReportImage n observe))
  have ready : R initial (binaryInitialStore n [] init) := ⟨rel, rfl⟩
  have fits : start ≤ UInt32.size := rel.startLe.trans (Nat.le_of_lt rel.store.lists.fits)
  have desc : reportDescriptor decoded = reportDescriptor n := (binary_transport_step d).2.1
  have first : heapBase ≤ (reportDescriptor n).start := by
    rw [← desc, (reportDescriptor_eq_linked d).1]
    exact linkedReportStart_ge_heapBase _
  have last : (reportDescriptor n).finish ≤ start := by
    rw [← desc, (reportDescriptor_eq_linked d).2]
  have linked : Linked T m n hosts.env R (shows (observer n [] init)) (ReadableMarked n g)
      HostedExhausted :=
    Linker.linked_of_layout layout link.rows (rows_of_decoded d)
      (ops g hStart hostedStoreRel_reading
        (hostedStoreRel_writing rel.startBase (reportImage_lowCongr first last fits))
        (hostedStoreRel_allocating_observer rel.startBase first last fits))
      (fun {_ _} i v live h => hostedStoreRel_globalGet i v live h.1)
      (fun {_ _} i v {_} live h found => ⟨hostedStoreRel_globalSet i v live h.1 found, h.2⟩)
  have cuts : binaryValidCut tgt art exp init = moduleValidCut n [] exp init := by
    funext tr world ev
    apply propext
    unfold binaryValidCut moduleValidCut
    rw [d.parsed, noSlots]
    exact moduleRuns_eq_translated d _ exp init _
  have rowAt := offset.symm ▸ row
  have arity := args.trans params.symm
  have enough := supplied_of_hosted_topCall_run (store := initial) (args := binaryEntryArgs init)
    (cache := cache) (fallback := fun _ st => .goesWrong st.host.runtime.trace)
    (art := hosted) resolved localFn rowAt (by simp [binaryEntryArgs, arity])
  have binaryRun := (binaryRuns_eq_translated d tgt exp init out).mp exec
  rw [noSlots, ← target] at binaryRun
  rw [cuts, ← target]
  apply afterEntryCall_refines
  exact linked.hosted_runs (cache := cache) (observe := observe) resolved
    (fun h => hostedStoreRel_observerView h.1 (fun _ => by
      unfold cache
      rw [readInstance_empty bare, returnedCaches_nil]; exact fun _ mem => mem))
    (FrontierExport.compiled compiled d hStart) last unsafeTrapFallback_goesWrong
    (translated_emitted d) (hostedCall_related localFn kept ready init) enough
    (hostedCall_runs_adapted (hosted := hosted) (a := initial) (init := init)
      resolved localFn rowAt arity unsafeTrapFallback_goesWrong replay clean)
    (afterEntryCall_safe clean) binaryRun

open Fir.LeanIR

variable {mod : Spec.Module} {src : Spec.ExternalOracle .bits32}

/-- Transfer regular hosted refinement with pure externals. Only callbacks
at actual imports are needed. The compiled module supplies the host rows. -/
theorem binaryArtifactRefines_of_pinned
    (artifact : CompiledArtifact typedBinaryBackend mod.program entries entry)
    (h : CompiledArtifact FirTalos.hostedBackend mod.program entries entry)
    (accepted : Accepted mod entry)
    (empty : artifact.artifact.source.initializers = #[])
    (layout : Linker.Layout (prepare artifact.artifact.source) artifact.artifact.linked code ρ) :
    let art := artifact.artifact
    let legal := LegalInput mod entry (binarySlots art) src (binaryHeapRel art) HostedAbiMatches
    let starts := RelatedStart (binaryHeapRel art) artifact
    let source := SourceBehaves mod (Spec.stickyRcPolicy .bits32) src entry
    (h.artifact.symbolic = art.source →
      Renaming.Tables art.source (prepare art.source) (Fir.Wasm.Emit.BinaryNames.reference art.source) →
      ∀ hosts, resolveHostsIn (.lists CallGuard.strict) h.artifact.symbolic = .ok hosts →
      ∀ rows decoded, Decoded art.linked art.bytes rows decoded → ∀ input init,
      legal artifact.abi input → starts input init →
      PinnedResidentOperations art h.artifact code ρ rows hosts tgt init) →
    (∀ input, legal artifact.abi input →
      ∀ u, source input u → ClosedOutcome input.rt.world u ∨ u = .goesWrong #[]) →
    let T := hostedModelIn (.lists CallGuard.strict) hostedServices
    ArtifactRefines h Eq (ResultRel mod src (T.HeapRel h.artifact))
      (T.ValidCut tgt h.artifact h.exportSymbol)
      (LegalInput mod entry (T.slots h.artifact) src (T.HeapRel h.artifact) T.AbiMatches)
      (RelatedStart (T.HeapRel h.artifact)) source (T.Behaves tgt) →
    ArtifactRefines artifact Eq (ResultRel mod src (binaryHeapRel art))
      (binaryValidCut tgt art artifact.exportSymbol) legal (RelatedStart (binaryHeapRel art))
      source (binaryModel.Behaves tgt) := by
  intro art legal starts source ops closed T simulation
  have compiled := (Binary.CompilerImports.binaryBackend_compile_ok_decomp
    typedExportLookup artifact.compiled).1
  obtain ⟨link, same, tables⟩ := EntryLink.compiled compiled h empty
  obtain ⟨_, resolve⟩ := HostedCompileResolves.resolveHosts_of_hostedBackend_accepted accepted h
  obtain ⟨hosts, resolved⟩ := resolveHosts_reuse (reuse := .lists CallGuard.strict) resolve
  obtain ⟨rs, decoded, d⟩ := compileBinaryArtifact_decodes compiled
  refine ⟨fun input ok => binaryModel.startExists artifact input ok, ?_, ?_⟩
  · intro input init _ _
    obtain ⟨out, run⟩ := binaryRuns_total tgt art artifact.exportSymbol init
    exact ⟨_, out, run, rfl⟩
  intro input init ok start b behaves
  obtain ⟨out, binary, rfl⟩ := behaves
  have operations := ops same tables hosts resolved rs decoded d input init ok start
  obtain ⟨world, am, state, args⟩ := start
  obtain ⟨blocks, related⟩ := state.heap
  let initial := binaryHostedInit art rs blocks init
  obtain ⟨raw, run⟩ := T.total tgt h.artifact h.exportSymbol initial
  have hostedStart := binaryHostedInit_related (init := init) (blocks := blocks)
    (input := input) artifact h same d ⟨world, am, ⟨related, state.caches, state.host⟩, args⟩
  have checked : Spec.checkModule .bits32 mod = true := by
    unfold Accepted Spec.checkTier1Ownership Spec.checkWith at accepted
    cases eq : Spec.checkModule .bits32 mod with
    | false => simp [eq] at accepted
    | true => rfl
  have valid : LegalInput mod entry (instanceSlots h.artifact) src
      (MemRel true (ClosureTables.ofModule h.artifact.symbolic)) HostedAbiMatches h.abi input := by
    obtain ⟨_, am, state, _⟩ := hostedStart
    refine ⟨hostedBackend_abi h checked, ok.trace, ok.args, ok.owned, ok.caches, ?_, _, am, state.heap⟩
    unfold FirTalos.HostedSteps.instanceSlots
    rw [same]
    exact ok.entrySlot.imp id binarySlots_declared
  obtain ⟨u, behavior, result⟩ := simulation.allRelatedRefine input initial valid hostedStart
    (keepHost initial raw) ⟨raw, run, rfl⟩
  rcases closed input ok u behavior with silent | rfl
  · rw [← world] at silent
    obtain ⟨safe, noFail, replay⟩ := replay_closed silent result
    have linked := pinned_instance_binaryRuns (tgt := tgt) (init := init)
      compiled d link artifact.exported layout resolved related
      (args.1.trans (binary_entry_arity compiled link artifact.exported ok))
      (binarySlots_empty empty) operations run safe noFail binary
    change Behavior.Refines Eq (ResultRel mod src
      (MemRel true (ClosureTables.ofModule h.artifact.symbolic))) _ _ u at replay
    rw [same] at replay
    exact ⟨u, behavior, linked_refines_source rfl linked replay⟩
  · exact ⟨_, behavior, binary_refines_initial_fault binary⟩

end FirTalos.Linking
