module

public import FirTalos.Binary.HostedInstanceRuns
public import FirTalos.Binary.ExternalWarmPinned
import all FirTalos.Binary.HostedInstanceRuns
import all FirTalos.Binary.HostedStoreRuns

@[expose] public section

set_option autoImplicit false

namespace FirTalos.Linking

open Wasm Fir.Wasm Fir.Wasm.Concrete Fir.Compiler Fir.Compiler.Contract
open Fir.Compiler.Primitives FirTalos.Concrete FirTalos.Correctness FirTalos.HostedSteps
open FirTalos.HostedTrace FirTalos.GenericTargetMachine FirTalos.Binary.Endless
open FirTalos.Binary.BinaryModel FirTalos.Binary.CompiledDecode FirTalos.Binary.CompiledTransport
open Fir.Wasm.Concrete.SpecHeap
open FirTalos.Resident.Reuse
open Fir.Wasm.Emit.BinaryNames (prepare)
open private rows_of_decoded from FirTalos.Binary.HostedStoreRuns
open private service_unused replay_closed from FirTalos.Binary.HostedInstanceRuns

variable {program : Fir.LeanIR.ImpureProgram} {entries : Array Lean.Name}
  {art : BinaryArtifact} {hosted : HostedArtifact} {sym : HostedExport} {entry : Lean.Name}
  {code : Linker.Code} {ρ : Nat → Nat} {rows : List Wasm.Function} {decoded : Wasm.Module}
  {init : TargetInit} {tgt : TargetOracle}
  {m : Wasm.Module} {f : Wasm.Function} {k : Nat} {fallback : Nat → Store Host → HostedOutcome}
  {c : HostedOutcome}

private theorem Reading.pinned {E : ConcreteExternalImpl} {R : Store Host → Store Unit → Prop}
    {ends : Store Host → Prop} {start g : Nat}
    (reading : Reading R ends start g) : Reading (Pinned E R) ends start g where
  store rel := reading.store rel.1
  clear rel := by
    refine ⟨reading.clear rel.1, ?_⟩
    simpa [Pinned, FirTalos.Concrete.clearFailure] using rel.2
  refusal := reading.refusal

private theorem Writing.pinned {E : ConcreteExternalImpl} {R : Store Host → Store Unit → Prop}
    {ends : Store Host → Prop} {start g : Nat}
    (writing : Writing R ends start g) : Writing (Pinned E R) ends start g where
  toReading := writing.toReading.pinned
  base := writing.base
  replace rel quiet view := by
    refine ⟨writing.replace rel.1 quiet view, ?_⟩
    simpa [Pinned, FirTalos.Concrete.replaceHeap, FirTalos.Concrete.clearFailure] using rel.2

private theorem Allocating.pinned {E : ConcreteExternalImpl} {V : Type} {n : Wasm.Module}
    {R : Store Host → Store Unit → Prop} {view : Store Unit → V}
    {full : Store Unit → Prop} {ends : Store Host → Prop} {start g : Nat}
    (allocating : Allocating n R view full ends start g) :
    Allocating n (Pinned E R) view full ends start g where
  store rel := allocating.store rel.1
  startBase := allocating.startBase
  startLe rel := allocating.startLe rel.1
  releasedAbove rel := allocating.releasedAbove rel.1
  frontier rel := allocating.frontier rel.1
  pageAlign rel := allocating.pageAlign rel.1
  zeroTail rel := allocating.zeroTail rel.1
  cap rel := allocating.cap rel.1
  clear rel := by
    refine ⟨allocating.clear rel.1, ?_⟩
    simpa [Pinned, FirTalos.Concrete.clearFailure] using rel.2
  keep {a b b' heap blocks} rel view startLe released front align zero cap same size other bytes := by
    refine ⟨allocating.keep rel.1 view startLe released front align zero cap same size other bytes,
      ?_⟩
    simpa [Pinned, FirTalos.Concrete.setHeap, FirTalos.Concrete.replaceHeap,
      FirTalos.Concrete.clearFailure] using rel.2
  oom rel := allocating.oom rel.1
  endsIsOom := allocating.endsIsOom

private theorem pinnedHostedEntry_binaryRuns_all_warm {program : Fir.LeanIR.ImpureProgram}
    {entries : Array Lean.Name} {art : BinaryArtifact} {hosted : HostedArtifact}
    {rows : List Wasm.Function} {decoded : Wasm.Module} {code : Linker.Code} {ρ : Nat → Nat}
    {blocks : ReleasedBlockIndex} {h : Fir.LeanIR.Spec.Heap .bits32} {addrMap : AddrMap}
    {tgt : TargetOracle}
    {hosts : FirTalos.Concrete.ResolvedHosts}
    {out : RawTargetBehavior}
    (compiled : compileBinaryArtifact program entries = .ok art)
    (d : Decoded art.linked art.bytes rows decoded)
    {before : Fir.Wasm.Module}
    (beforeRows : Linker.Rows before hosted.adapted.wasmModule)
    (layout : Linker.Layout before art.linked code ρ)
    (resolved : resolveHostsIn (.lists CallGuard.strict) hosted.symbolic = .ok hosts)
    (bad : UnsafeTrapFallback fallback)
    (related : BinaryBlocks art blocks h init.state.mem addrMap)
    (localFn : hosted.adapted.wasmModule.imports[k]? = none)
    (row : hosted.adapted.wasmModule.funcs[k - hosted.adapted.wasmModule.imports.length]? = some f)
    (args : init.args.size = f.numParams)
    (ready : (initializeInstance hosted (binaryHostedInit art rows blocks init)
      (hostedServices.externals tgt)).host.failure? = none) :
    let n := translated art.linked rows
    let m := hosted.adapted.wasmModule
    let T := Linker.table before art.linked code ρ
    let start := linkedReportFinish art.linked
    let gs := (m.initialStore : Store Host).globals.globals
    let baseRel := fun g => HostedStoreRel n T start g init.world (closureDispatch hosted.symbolic)
      (closureDescriptors hosted.symbolic) (ReportImage n (hostedServices.observe tgt))
    let _sizedRel := fun g => Sized (baseRel g) gs.length
      (art.linked.cacheGlobalKinds.size + art.linked.globals.size)
    let input := binaryHostedInit art rows blocks init
    let slots := binarySlots art
    T.kept k →
    SlotPlaces T ((cacheDeclarations hosted.symbolic).map Prod.fst) slots →
    (∀ i v, T.live i → gs[i]? = some v → (n.initialStore : Store Unit).globals.globals[T.global i]? = some v) →
    (∀ i j, T.live i → T.live j → i < gs.length → j < gs.length → T.global i = T.global j → i = j) →
    (∀ g, Linker.HeapStart art.linked g → ∀ i, T.live i → i < gs.length → T.global i ≠ g) →
    PinnedInstanceOperationsAt before art hosted code ρ rows hosts tgt init slots →
    TraceRuns (returnMachine (readInstance hosted input) fallback m hosts.env) hostedTrace hostedWorld
      (entryFrame (initializeInstance hosted input (hostedServices.externals tgt)) f input) c →
    c.isSafe → binaryRuns tgt art (T.func k) init out →
    Behavior.Refines Eq (LinkedResult start) (binaryValidCut tgt art (T.func k) init)
      out (projectOutcome (hostedServices.observe tgt) init.world c) := by
  intro n m T start gs baseRel sizedRel input slots kept places globals distinct sep operations run safe binary
  let initial := initializeInstance hosted input (hostedServices.externals tgt)
  obtain ⟨g, hStart, rel⟩ := compiled_hostedStoreRel_warm (hosted := hosted) (input := input)
    (externals := hostedServices.externals tgt) (observe := hostedServices.observe tgt)
    (T := T) (init := init) (slots := slots)
    compiled d related rfl rfl rfl ready places globals distinct sep
  have sized : sizedRel g initial (binaryInitialStore n slots init) :=
    ⟨rel, initializeInstance_globals_length ready, compiled_start_globals_length compiled d related slots⟩
  have pinnedSized : Pinned (hostedServices.externals tgt) (sizedRel g)
      initial (binaryInitialStore n slots init) :=
    ⟨sized, by simpa [initial] using
      initializeInstance_externals hosted input (hostedServices.externals tgt)⟩
  have enough := supplied_of_hosted_topCall_run (store := initial) (args := binaryEntryArgs init)
    (cache := readInstance hosted input) (fallback := fallback) (art := hosted) resolved localFn row
    (by simp [binaryEntryArgs, args])
  have startBase : heapBase ≤ start := by
    change heapBase ≤ linkedReportFinish art.linked
    exact linkedReportFinish_ge_heapBase art.linked
  have reportBounds := FirTalos.Binary.BinaryModel.translatedReportDescriptor_bounds d
  have reportLow : heapBase ≤ (reportDescriptor n).start := reportBounds.1
  have reportHigh : (reportDescriptor n).finish ≤ start := by
    rw [reportBounds.2]
  have startFits : start ≤ UInt32.size := by
    change linkedReportFinish art.linked ≤ UInt32.size
    rw [hStart.finish]
    decide
  apply afterEntryCall_refines
  exact hostedStore_binaryRuns_over (hosted := hosted)
    (cache := readInstance hosted input)
    (R := Pinned (hostedServices.externals tgt) (sizedRel g)) d beforeRows layout resolved bad
    (fun rel => rel.1.rel)
    (fun reading => (reading.sized (count := gs.length)
      (count' := art.linked.cacheGlobalKinds.size + art.linked.globals.size)).pinned)
    (fun writing => (writing.sized (count := gs.length)
      (count' := art.linked.cacheGlobalKinds.size + art.linked.globals.size)).pinned)
    (fun allocating => (allocating.sized
      (count := gs.length) (count' := art.linked.cacheGlobalKinds.size + art.linked.globals.size)).pinned)
    (fun {a b} i v {old} alive rel at_ =>
      ⟨⟨hostedStoreRel_globalSet i v alive rel.1.rel at_,
        (List.length_set ..).trans rel.1.size, (List.length_set ..).trans rel.1.size'⟩,
        by simpa [Pinned] using rel.2⟩)
    (FrontierExport.compiled compiled d hStart)
    (fun _reading _writing _allocating j l imp q codeAt impAt => by
      simpa [sizedRel, baseRel, n, T, start, gs, slots] using operations g hStart
        (hostedStoreRel_reading.sized (count := gs.length)
          (count' := art.linked.cacheGlobalKinds.size + art.linked.globals.size))
        ((hostedStoreRel_writing startBase
          (reportImage_lowCongr reportLow reportHigh startFits)).sized
          (count := gs.length) (count' := art.linked.cacheGlobalKinds.size + art.linked.globals.size))
        ((hostedStoreRel_allocating_observer startBase reportLow reportHigh startFits).sized
          (count := gs.length) (count' := art.linked.cacheGlobalKinds.size + art.linked.globals.size))
        j l imp q codeAt impAt)
    (fun rel notFull => returnedCaches_readInstance
      (hosted := hosted) (slots := slots) (input := input) rel.1.rel places
      (rel.1.size ▸ hosted_slots_range hosted))
    (hostedCall_related localFn kept pinnedSized init) enough
    (hostedCall_runs_adapted (hosted := hosted) (a := initial) (init := init)
      resolved localFn row args bad run safe)
    (afterEntryCall_safe safe) binary

/-- Initialization failure is observable as an immediate fault. -/
theorem instance_ready_of_safe {reuse : Hosting} {raw : RawTargetBehavior}
    (run : instanceRunsIn reuse hostedServices tgt hosted sym init raw) (safe : raw.isSafe) :
    (initializeInstance hosted init (hostedServices.externals tgt)).host.failure? = none := by
  cases failed : (initializeInstance hosted init (hostedServices.externals tgt)).host.failure? with
  | none => rfl
  | some failure =>
    simp only [instanceRunsIn, failed, Option.isSome_some, ↓reduceIte] at run
    rw [run] at safe
    exact safe.elim

theorem pinned_hostedInstance_binaryRuns_warm {exp : Nat} {binaryAbi : HostedAbi}
    {before : Fir.Wasm.Module}
    {blocks : ReleasedBlockIndex} {h : Fir.LeanIR.Spec.Heap .bits32} {addrMap : AddrMap}
    {hosts : FirTalos.Concrete.ResolvedHosts} {raw out : RawTargetBehavior}
    (compiled : compileBinaryArtifact program entries = .ok art)
    (d : Decoded art.linked art.bytes rows decoded)
    (link : InstanceLinkAt before art entry hosted sym)
    (binary : typedExportLookup art.bytes (Fir.Wasm.Symbol.binaryName entry) = some (exp, binaryAbi))
    (layout : Linker.Layout before art.linked code ρ)
    (resolved : resolveHostsIn (.lists CallGuard.strict) hosted.symbolic = .ok hosts)
    (related : BinaryBlocks art blocks h init.state.mem addrMap)
    (args : init.args.size = sym.symbolicFunction.params.size) :
    let n := translated art.linked rows
    let T := Linker.table before art.linked code ρ
    let gs := (hosted.adapted.wasmModule.initialStore : Store Host).globals.globals
    SlotPlaces T ((cacheDeclarations hosted.symbolic).map Prod.fst) (binarySlots art) →
    (∀ i v, T.live i → gs[i]? = some v → (n.initialStore : Store Unit).globals.globals[T.global i]? = some v) →
    (∀ i j, T.live i → T.live j → i < gs.length → j < gs.length → T.global i = T.global j → i = j) →
    (∀ g, Linker.HeapStart art.linked g → ∀ i, T.live i → i < gs.length → T.global i ≠ g) →
    PinnedInstanceOperationsAt before art hosted code ρ rows hosts tgt init (binarySlots art) →
    instanceRunsIn (.lists CallGuard.strict) hostedServices tgt hosted sym
      (binaryHostedInit art rows blocks init) raw →
    raw.isSafe → (∀ tr w err, raw ≠ .definedFail tr w err) →
    binaryRuns tgt art exp init out →
    Behavior.Refines Eq (LinkedResult (linkedReportFinish art.linked)) (binaryValidCut tgt art exp init) out
      (atWorld init.world raw) := by
  intro n T gs places globals distinct sep operations run safe noFail exec
  have compiledBytes : compileBinary program entries = .ok art.bytes :=
    compileBinary_eq_ok_iff.mpr ⟨art, compiled, rfl⟩
  have requested := Binary.CompiledAbi.requested_of_resolved compiledBytes binary
  obtain ⟨keptFn, target, localFn, offset, f, row, params, _⟩ :=
    requested_instance (code := code) (ρ := ρ) compiled d requested link binary
  let input := binaryHostedInit art rows blocks init
  have ready := instance_ready_of_safe run safe
  simp only [instanceRunsIn, ready, Option.isSome_none, Bool.false_eq_true, ↓reduceIte,
    rawAtIn, resolved, row] at run
  obtain ⟨c, trace, rfl⟩ := run
  have clean : c.isSafe := by cases c <;> trivial
  have replay := run_without_fallback (fallback' := fun _ a => .goesWrong a.host.runtime.trace)
    trace (service_unused (tgt := tgt) safe noFail)
  have compare := pinnedHostedEntry_binaryRuns_all_warm (hosted := hosted) (init := init)
    (tgt := tgt) (out := out)
    (c := c) compiled d link.rows layout resolved
    unsafeTrapFallback_goesWrong related localFn (offset.symm ▸ row) (args.trans params.symm)
    ready keptFn places globals distinct sep operations replay clean (target.symm ▸ exec)
  rw [target] at compare
  exact compare

open Fir.LeanIR

variable {mod : Spec.Module} {src : Spec.ExternalOracle .bits32}

/-- A finite source outcome ends in the world of the caller. -/
def KeepsWorld (initial : Nat) : SourceBehavior → Prop
  | .terminates _ w _ | .silentDiverges _ w | .definedFail _ w _ => w = initial
  | _ => True

/-- These two hosted endpoints have no safe, failure-free replay. -/
def HostFault (raw : RawTargetBehavior) : Prop :=
  ∃ tr, raw = .goesWrong tr ∨ ∃ w err, raw = .definedFail tr w err

/-- Conditions for transfer from the hosted run. An empty source fault needs no
replay. A visible source fault requires replay of the matching prefix. -/
def Transferable (initial : Nat) (raw : RawTargetBehavior) (u : SourceBehavior) : Prop :=
  ClosedOutcome initial u ∨ u = .goesWrong #[] ∨
    ((∃ t w e, raw = .exhausted t w e) ∧ KeepsWorld initial u) ∨
    ∃ tr, u = .goesWrong tr ∧ raw.isSafe ∧ ∀ t w err, raw ≠ .definedFail t w err

theorem transferable_wrong_or_hostFault {initial : Nat} {u : SourceBehavior}
    (raw : RawTargetBehavior) {tr : Array Observed} (wrong : u = .goesWrong tr) :
    Transferable initial raw u ∨ HostFault raw := by
  subst u
  cases raw with
  | goesWrong _ => exact .inr ⟨_, .inl rfl⟩
  | definedFail _ _ _ => exact .inr ⟨_, .inr ⟨_, _, rfl⟩⟩
  | _ => exact .inl (.inr (.inr (.inr ⟨_, rfl, trivial, fun _ _ _ => nofun⟩)))

private theorem replay_exhausted {raw : RawTargetBehavior} {source : SourceBehavior}
    {input : TargetInit} {rel : TargetResult → SourceResult → Prop}
    {cut : Array Observed → Nat → ExhaustionWitness → Prop}
    (full : ∃ t w e, raw = .exhausted t w e) (world : KeepsWorld input.world source)
    (sim : Behavior.Refines Eq rel cut (keepHost input raw) source) :
    raw.isSafe ∧ (∀ tr w err, raw ≠ .definedFail tr w err) ∧
    Behavior.Refines Eq rel (fun t _ e => ∃ w, cut t w e)
      (keepHost input (atWorld input.world raw)) source := by
  obtain ⟨t, w, e, rfl⟩ := full
  refine ⟨trivial, nofun, ?_⟩
  cases source <;> simp only [KeepsWorld, keepHost, atWorld, Behavior.Refines,
    Behavior.MatchesWrongPrefix] at world sim ⊢
  all_goals first
    | exact ⟨⟨_, sim.1⟩, sim.2.1, fun _ => world.symm⟩
    | exact ⟨⟨_, sim.1⟩, sim.2⟩
    | exact Empty.elim (by assumption)

/-- A fault has no final world. Keep its exact trace and the cut witness,
including the direction of prefix agreement in case of exhaustion. -/
private theorem replay_wrong {raw : RawTargetBehavior} {tr : Array Observed}
    {input : TargetInit} {rel : TargetResult → SourceResult → Prop}
    {cut : Array Observed → Nat → ExhaustionWitness → Prop}
    (sim : Behavior.Refines Eq rel cut (keepHost input raw) (.goesWrong tr : SourceBehavior)) :
    Behavior.Refines Eq rel (fun t _ e => ∃ w, cut t w e)
      (keepHost input (atWorld input.world raw)) (.goesWrong tr : SourceBehavior) := by
  cases raw <;> simp only [keepHost, atWorld, Behavior.Refines,
    Behavior.MatchesWrongPrefix] at sim ⊢
  all_goals first | exact sim | exact ⟨⟨_, sim.1⟩, sim.2⟩

/-- A safe run without a defined failure can be replayed. A linker may also
supply an independent argument for a specific fault at this initial state. -/
def Replayable (raw : RawTargetBehavior) (fault : Prop) : Prop :=
  (raw.isSafe ∧ ∀ tr w err, raw ≠ .definedFail tr w err) ∨ fault

/-- Fault evidence can only extend transfer at a source fault. The binary
still has to prove agreement for that run and its actual visible trace. -/
def TransferableWithFault (initial : Nat) (raw : RawTargetBehavior) (u : SourceBehavior)
    (fault : Prop) : Prop :=
  Transferable initial raw u ∨ (∃ tr, u = .goesWrong tr) ∧ fault

/-- **Refinement of the source from the hosted run and one transfer.** The
same comparison handles every safe replay and each covered fault. -/
theorem binaryArtifactRefines_of_transfer {calls : CallGuard}
    (fault : TargetInit → Prop)
    (artifact : CompiledArtifact typedBinaryBackend mod.program entries entry)
    (arity : ∀ {input : SourceInput}, LegalInput mod entry (binarySlots artifact.artifact) src
      (binaryHeapRel artifact.artifact) HostedAbiMatches artifact.abi input →
      input.args.size = sym.symbolicFunction.params.size) :
    let art := artifact.artifact
    let legal := LegalInput mod entry (binarySlots art) src (binaryHeapRel art) HostedAbiMatches
    let starts := RelatedStart (binaryHeapRel art) artifact
    let source := SourceBehaves mod (Spec.stickyRcPolicy .bits32) src entry
    (∀ rows decoded, Decoded art.linked art.bytes rows decoded → ∀ input init,
      legal artifact.abi input → starts input init → ∀ blocks,
      RelatedStart (BinaryBlocks art blocks) artifact input init →
      init.args.size = sym.symbolicFunction.params.size → ∀ raw out,
      instanceRunsIn (.lists calls) hostedServices tgt hosted sym
        (binaryHostedInit art rows blocks init) raw →
      Replayable raw (fault (binaryHostedInit art rows blocks init)) →
      binaryRuns tgt art artifact.exportSymbol init out →
      Behavior.Refines Eq (LinkedResult (linkedReportFinish art.linked))
        (binaryValidCut tgt art artifact.exportSymbol init) out (atWorld init.world raw)) →
    (∀ rows decoded, Decoded art.linked art.bytes rows decoded → ∀ input init,
      legal artifact.abi input → starts input init → ∀ blocks,
      RelatedStart (BinaryBlocks art blocks) artifact input init →
      let initial := binaryHostedInit art rows blocks init
      ∀ b, instanceRunsIn (.lists calls) hostedServices tgt hosted sym initial b →
        ∃ u, source input u ∧ TransferableWithFault input.rt.world b u (fault initial) ∧
          Behavior.Refines Eq (ResultRel mod src (MemRel true (ClosureTables.ofModule art.source)))
            (instanceCutIn (.lists calls) hostedServices tgt hosted sym initial)
            (keepHost initial b) u) →
    ArtifactRefines artifact Eq (ResultRel mod src (binaryHeapRel art))
      (binaryValidCut tgt art artifact.exportSymbol) legal (RelatedStart (binaryHeapRel art))
      source (binaryModel.Behaves tgt) := by
  intro art legal starts source transfer simulation
  have compiled := (Binary.CompilerImports.binaryBackend_compile_ok_decomp
    typedExportLookup artifact.compiled).1
  obtain ⟨rs, decoded, d⟩ := compileBinaryArtifact_decodes compiled
  refine ⟨fun input ok => binaryModel.startExists artifact input ok, ?_, ?_⟩
  · intro input init _ _
    obtain ⟨out, run⟩ := binaryRuns_total tgt art artifact.exportSymbol init
    exact ⟨_, out, run, rfl⟩
  intro input init ok start b behaves
  obtain ⟨out, binary, rfl⟩ := behaves
  obtain ⟨world, am, state, args⟩ := start
  obtain ⟨blocks, related⟩ := state.heap
  let initial := binaryHostedInit art rs blocks init
  have blockStart : RelatedStart (BinaryBlocks art blocks) artifact input init :=
    ⟨world, am, ⟨related, state.caches, state.host⟩, args⟩
  obtain ⟨raw, run⟩ := (hostedModelIn (.lists calls) hostedServices).total
    tgt hosted sym initial
  obtain ⟨u, behavior, closed, sim⟩ := simulation rs decoded d input init ok
    ⟨world, am, state, args⟩ blocks blockStart raw run
  rcases closed with (closed | rfl | ⟨full, kept⟩ | ⟨tr, wrong, safe, noFail⟩) | ⟨⟨tr, wrong⟩, reached⟩
  case inl.inr.inl => exact ⟨_, behavior, binary_refines_initial_fault binary⟩
  all_goals
    first
      | rw [← world] at closed; obtain ⟨safe, noFail, replay⟩ := replay_closed closed sim
      | rw [← world] at kept; obtain ⟨safe, noFail, replay⟩ := replay_exhausted full kept sim
      | rw [wrong] at sim; have replay := replay_wrong sim; rw [← wrong] at replay
    have can : Replayable raw (fault initial) := by
      first | exact .inl ⟨safe, noFail⟩ | exact .inr reached
    exact ⟨u, behavior, linked_refines_source rfl (transfer rs decoded d input init ok ⟨world, am, state, args⟩ blocks
      blockStart (args.1.trans (arity ok)) raw out run can binary) replay⟩

theorem pinned_binaryArtifactRefines_of_hosted_warm
    {before : Fir.Wasm.Module}
    (artifact : CompiledArtifact typedBinaryBackend mod.program entries entry)
    {hosts : FirTalos.Concrete.ResolvedHosts}
    (link : InstanceLinkAt before artifact.artifact entry hosted sym)
    (layout : Linker.Layout before artifact.artifact.linked code ρ)
    (resolved : resolveHostsIn (.lists CallGuard.strict) hosted.symbolic = .ok hosts) :
    let art := artifact.artifact
    let legal := LegalInput mod entry (binarySlots art) src (binaryHeapRel art) HostedAbiMatches
    let starts := RelatedStart (binaryHeapRel art) artifact
    let source := SourceBehaves mod (Spec.stickyRcPolicy .bits32) src entry
    let T := Linker.table before art.linked code ρ
    let gs := (hosted.adapted.wasmModule.initialStore : Store Host).globals.globals
    SlotPlaces T ((cacheDeclarations hosted.symbolic).map Prod.fst) (binarySlots art) →
    (∀ rows decoded, Decoded art.linked art.bytes rows decoded → ∀ i v, T.live i → gs[i]? = some v →
      ((translated art.linked rows).initialStore : Store Unit).globals.globals[T.global i]? = some v) →
    (∀ i j, T.live i → T.live j → i < gs.length → j < gs.length → T.global i = T.global j → i = j) →
    (∀ g, Linker.HeapStart art.linked g → ∀ i, T.live i → i < gs.length → T.global i ≠ g) →
    (∀ rows decoded, Decoded art.linked art.bytes rows decoded → ∀ input init,
      legal artifact.abi input → starts input init →
      PinnedInstanceOperationsAt before art hosted code ρ rows hosts tgt init (binarySlots art)) →
    (∀ rows decoded, Decoded art.linked art.bytes rows decoded → ∀ input init,
      legal artifact.abi input → starts input init → ∀ blocks,
      RelatedStart (BinaryBlocks art blocks) artifact input init →
      let initial := binaryHostedInit art rows blocks init
      ∀ b, instanceRunsIn (.lists CallGuard.strict) hostedServices tgt hosted sym initial b →
        ∃ u, source input u ∧ Transferable input.rt.world b u ∧
          Behavior.Refines Eq (ResultRel mod src (MemRel true (ClosureTables.ofModule art.source)))
            (instanceCutIn (.lists CallGuard.strict) hostedServices tgt hosted sym initial)
            (keepHost initial b) u) →
    ArtifactRefines artifact Eq (ResultRel mod src (binaryHeapRel art))
      (binaryValidCut tgt art artifact.exportSymbol) legal (RelatedStart (binaryHeapRel art))
      source (binaryModel.Behaves tgt) := by
  intro art legal starts source T gs places globals distinct sep ops simulation
  have compiled := (Binary.CompilerImports.binaryBackend_compile_ok_decomp
    typedExportLookup artifact.compiled).1
  refine binaryArtifactRefines_of_transfer (hosted := hosted) (calls := CallGuard.strict)
    (fun _ => False) artifact
    (fun ok => binary_instance_arity compiled link artifact.exported ok) ?_ ?_
  · intro rows decoded d input init ok start blocks ⟨_, _, state, _⟩ args raw out run can binary
    obtain ⟨safe, noFail⟩ := can.resolve_right id
    exact pinned_hostedInstance_binaryRuns_warm (tgt := tgt) (init := init) compiled d
      link artifact.exported layout resolved state.heap args places (globals rows decoded d) distinct sep
      (ops rows decoded d input init ok start) run safe noFail binary
  · intro rows decoded d input init ok start blocks blockStart initial b run
    obtain ⟨u, behavior, closed, sim⟩ := simulation rows decoded d input init ok start blocks blockStart b run
    exact ⟨u, behavior, .inl closed, sim⟩

end FirTalos.Linking
