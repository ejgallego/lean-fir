import FirTalos.Binary.SlotsStart
import FirTalos.Binary.HostedInstanceRuns
import FirTalos.Binary.RuntimeHeadroomStore

/-!
# The warm start of a compiled binary

The caches of the caller go to the slots of the constants on the hosted side and to the slots of the binary on the other.
`compiled_slot_live` says where the linker puts the slots of the source, so the premise of the warm start on the places
of the slots holds for every compiled binary, and the places are apart and away from the frontier. What is left is that
the hosted module has the constants of the source and no other globals, that the places are those of `compiled_floor`
(`FloorLinked`), and that a kept constant starts with the same value on both sides.
-/

set_option autoImplicit false

namespace FirTalos.Linking

open Lean Wasm Fir.LeanIR Fir.Wasm Fir.Wasm.Concrete Fir.Wasm.Concrete.SpecHeap
open Fir.Compiler Fir.Compiler.Contract Fir.Compiler.Primitives
open FirTalos.Concrete FirTalos.Correctness FirTalos.HostedSteps FirTalos.HostedTrace FirTalos.Resident.Reuse
open FirTalos.GenericTargetMachine FirTalos.ExecSteps FirTalos.Binary.Endless
open FirTalos.Binary.BinaryModel FirTalos.Binary.CompiledTransport FirTalos.Binary.CompiledDecode
open FirTalos.Binary.HelperStays (FloorLinked compiled_slot_live compiled_slots_nodup valid_declarations compiled_valid
  valid_initializers binarySlots_kept)
open Fir.Wasm.Emit
open Fir.Wasm.Emit.BinaryNames (prepare)

variable {program : Fir.LeanIR.ImpureProgram} {entries : Array Name} {art : BinaryArtifact}
  {dsc : ResidentPanicReport.Descriptor} {code : Linker.Code} {ρ : Nat → Nat}

/-! ## Where the slots are -/

/-- **The slots of every compiled binary are placed.** For the places of `compiled_floor`, the constants of the source and
the slots of the binary are related as the warm start asks. The slots are constants of the source, each once
(`binarySlots_declared`, `compiled_slots_nodup`). -/
theorem compiled_slotPlaces (success : compileBinaryArtifact program entries = .ok art)
    (linked : FloorLinked (prepare art.source) art.linked dsc code ρ) (s : Fir.Wasm.Module) :
    SlotPlaces (Linker.table s art.linked code ρ) art.source.initializers.toList (binarySlots art) :=
  SlotPlaces.of_live
    (fun at_ => compiled_slot_live success linked s (by rw [← Array.getElem?_toList]; exact at_))
    (fun _ slot => valid_declarations (compiled_valid success).1 ▸ binarySlots_declared slot)
    (compiled_slots_nodup success)

/-- The same for a hosted module with the constants of the source. Every constant of an adapted module has a cache
declaration, because adaptation validates the module. -/
theorem compiled_hostedPlaces (success : compileBinaryArtifact program entries = .ok art)
    (linked : FloorLinked (prepare art.source) art.linked dsc code ρ) (s : Fir.Wasm.Module) {hosted : HostedArtifact}
    (same : hosted.symbolic.initializers = art.source.initializers) :
    SlotPlaces (Linker.table s art.linked code ρ) ((cacheDeclarations hosted.symbolic).map Prod.fst) (binarySlots art) := by
  rw [valid_declarations (FirTalos.Correctness.adapt_source_valid hosted.adaptedFromSource), same]
  exact compiled_slotPlaces success linked s

/-! ## The warm start of every compiled binary -/

/-- **The warm start of every compiled binary.** `compiled_hostedStoreRel_warm` for the linking table, with no premise on
the slots: `linked` is what `compiled_floor` gives, and `same` says that the hosted module has the constants of the
source. -/
theorem compiled_hostedStoreRel_warm_placed {hosted : HostedArtifact}
    {rows : List Wasm.Function} {decoded : Wasm.Module}
    {blocks : ReleasedBlockIndex} {h : Spec.Heap .bits32} {addrMap : AddrMap}
    {init input : TargetInit} {externals : ConcreteExternalImpl}
    {observe : ConcreteExternalEvent → Option Observed} {before : Fir.Wasm.Module}
    (success : compileBinaryArtifact program entries = .ok art)
    (d : Decoded art.linked art.bytes rows decoded)
    (linked : FloorLinked (prepare art.source) art.linked dsc code ρ)
    (same : hosted.symbolic.initializers = art.source.initializers)
    (related : BinaryBlocks art blocks h init.state.mem addrMap)
    (hHeap : input.state.mem =
      sanitizeStartHeap (linkedReportFinish art.linked) blocks init.state.mem
        (binaryInitialStore (translated art.linked rows) [] init).mem.pages)
    (hWorld : input.world = init.world) (hCaches : input.state.caches = init.state.caches)
    (ready : (initializeInstance hosted input externals).host.failure? = none) :
    let T := Linker.table before art.linked code ρ
    let gs := (hosted.adapted.wasmModule.initialStore : Store Host).globals.globals
    (∀ i v, T.live i → gs[i]? = some v →
      ((translated art.linked rows).initialStore : Store Unit).globals.globals[T.global i]? = some v) →
    (∀ i j, T.live i → T.live j → i < gs.length → j < gs.length → T.global i = T.global j → i = j) →
    (∀ k, Linker.HeapStart art.linked k → ∀ i, T.live i → i < gs.length → T.global i ≠ k) →
    ∃ k, Linker.HeapStart art.linked k ∧
      HostedStoreRel (translated art.linked rows) T (linkedReportFinish art.linked) k
        init.world (closureDispatch hosted.symbolic) (closureDescriptors hosted.symbolic)
        (ReportImage (translated art.linked rows) observe)
        (initializeInstance hosted input externals)
        (binaryInitialStore (translated art.linked rows) (binarySlots art) init) :=
  fun globals distinct sep => compiled_hostedStoreRel_warm success d related hHeap hWorld hCaches ready
    (compiled_hostedPlaces success linked before same) globals distinct sep

/-! ## The caches that come back -/

/-- **The caches that a compiled binary returns are caches of the hosted instance.** The stores are related by the store
relation of the linking table, and the hosted store has as many globals as its module, which no instruction changes.
Nothing is asked of the caches of the caller. -/
theorem compiled_returnedCaches_hosted {hosted : HostedArtifact} {before : Fir.Wasm.Module} {n : Wasm.Module}
    {start g world0 : Nat} {dispatch : ClosureDispatchTable} {descriptors : ClosureDescriptorTable}
    {lowInv : (Nat → UInt8) → Array ConcreteExternalEvent → Prop} {input : TargetInit} {a : Store Host} {b : Store Unit}
    (success : compileBinaryArtifact program entries = .ok art)
    (linked : FloorLinked (prepare art.source) art.linked dsc code ρ)
    (same : hosted.symbolic.initializers = art.source.initializers)
    (rel : HostedStoreRel n (Linker.table before art.linked code ρ) start g world0 dispatch descriptors lowInv a b)
    (size : a.globals.globals.length = (hosted.adapted.wasmModule.initialStore : Store Host).globals.globals.length) :
    ∀ c ∈ returnedCaches (binarySlots art) b, c ∈ readInstance hosted input a :=
  returnedCaches_readInstance rel (compiled_hostedPlaces success linked before same)
    (size ▸ hosted_slots_range hosted)

/-! ## The warm instance of every compiled binary -/

/-- The places of the globals of a hosted module that has the constants of the source and no other globals: they are
apart, and none is the frontier of the binary. -/
theorem compiled_hosted_apart {hosted : HostedArtifact} {rows : List Wasm.Function} {decoded : Wasm.Module}
    (success : compileBinaryArtifact program entries = .ok art)
    (d : Decoded art.linked art.bytes rows decoded)
    (linked : FloorLinked (prepare art.source) art.linked dsc code ρ)
    (same : hosted.symbolic.initializers = art.source.initializers)
    (bare : hosted.symbolic.globals = #[]) (before : Fir.Wasm.Module) :
    let T := Linker.table before art.linked code ρ
    let gs := (hosted.adapted.wasmModule.initialStore : Store Host).globals.globals
    (∀ i j, T.live i → T.live j → i < gs.length → j < gs.length → T.global i = T.global j → i = j) ∧
    (∀ g, Linker.HeapStart art.linked g → ∀ i, T.live i → i < gs.length → T.global i ≠ g) := by
  intro T gs
  have valid := FirTalos.Correctness.adapt_source_valid hosted.adaptedFromSource
  have places := compiled_hostedPlaces success linked before same
  have declared := valid_declarations valid
  have single : ((cacheDeclarations hosted.symbolic).map Prod.fst).Nodup := declared ▸ valid_initializers valid
  have count : gs.length = 2 * ((cacheDeclarations hosted.symbolic).map Prod.fst).length := by
    obtain ⟨_, _, layout⟩ := adapt_preserves_module_layout hosted.adaptedFromSource
    have kinds := cacheGlobalKinds_size valid
    show (hosted.adapted.wasmModule.initialStore : Store Host).globals.globals.length = _
    rw [layout, declared]
    simp only [Wasm.Module.initialStore, globalDecls, bare, List.length_map, List.length_append, Array.length_toList]
    omega
  refine ⟨fun i j li lj hi hj eq => places.distinct single li lj (count ▸ hi) (count ▸ hj) eq, fun g heap i alive hi eq => ?_⟩
  have inside : T.global i < 2 * (binarySlots art).length := places.inside alive (count ▸ hi)
  have kinds := cacheGlobalKinds_size d.valid
  have kept := congrArg List.length (binarySlots_kept success)
  simp only [List.length_map, Array.length_toList] at kept
  have own := heap.own
  omega

/-- **The warm instance of every compiled binary.** `hostedInstance_binaryRuns_warm` with no premise on the slots, on
the caches of the caller, or on the places being apart. `linked` is what `compiled_floor` gives for the code and the
places of the layout. `same` and `bare` say that the hosted module has the constants of the source and no other
globals. The premise that is left on the globals says that a kept constant starts with the same value on both sides. -/
theorem compiled_hostedInstance_binaryRuns_warm {hosted : HostedArtifact} {sym : HostedExport} {entry : Name}
    {rows : List Wasm.Function} {decoded : Wasm.Module} {tgt : TargetOracle} {init : TargetInit}
    {exp : Nat} {binaryAbi : HostedAbi}
    {blocks : ReleasedBlockIndex} {h : Fir.LeanIR.Spec.Heap .bits32} {addrMap : AddrMap}
    {hosts : FirTalos.Concrete.ResolvedHosts} {raw out : RawTargetBehavior}
    (compiled : compileBinaryArtifact program entries = .ok art)
    (d : Decoded art.linked art.bytes rows decoded)
    (link : InstanceLink art entry hosted sym)
    (binary : typedExportLookup art.bytes (Fir.Wasm.Symbol.binaryName entry) = some (exp, binaryAbi))
    (layout : Linker.Layout (prepare art.source) art.linked code ρ)
    (linked : FloorLinked (prepare art.source) art.linked dsc code ρ)
    (same : hosted.symbolic.initializers = art.source.initializers)
    (bare : hosted.symbolic.globals = #[])
    (resolved : resolveHostsIn (.lists CallGuard.strict) hosted.symbolic = .ok hosts)
    (related : BinaryBlocks art blocks h init.state.mem addrMap)
    (args : init.args.size = sym.symbolicFunction.params.size) :
    let n := translated art.linked rows
    let T := Linker.table (prepare art.source) art.linked code ρ
    let gs := (hosted.adapted.wasmModule.initialStore : Store Host).globals.globals
    (∀ i v, T.live i → gs[i]? = some v → (n.initialStore : Store Unit).globals.globals[T.global i]? = some v) →
    InstanceOperations art hosted code ρ rows hosts tgt init →
    instanceRunsIn (.lists CallGuard.strict) hostedServices tgt hosted sym
      (binaryHostedInit art rows blocks init) raw →
    raw.isSafe → (∀ tr w err, raw ≠ .definedFail tr w err) →
    binaryRuns tgt art exp init out →
    Behavior.Refines Eq (LinkedResult (linkedReportFinish art.linked)) (binaryValidCut tgt art exp init) out
      (atWorld init.world raw) := by
  intro n T gs globals
  obtain ⟨distinct, sep⟩ := compiled_hosted_apart compiled d linked same bare (prepare art.source)
  exact hostedInstance_binaryRuns_warm compiled d link binary layout resolved related args
    (compiled_hostedPlaces compiled linked (prepare art.source) same) globals distinct sep

/-! ## Closed calls on a warm instance of every compiled binary -/

/-- **Closed calls on a warm instance of every compiled binary.** `binaryArtifactRefines_of_hosted_warm` with no premise
on the slots or on the places being apart. `linked` is what `compiled_floor` gives for the code and the places of the
layout; `same` and `bare` say that the hosted module has the constants of the source and no other globals. -/
theorem compiled_binaryArtifactRefines_of_hosted_warm {mod : Fir.LeanIR.Spec.Module}
    {src : Fir.LeanIR.Spec.ExternalOracle .bits32} {entry : Name} {hosted : HostedArtifact} {sym : HostedExport}
    {tgt : TargetOracle}
    (artifact : CompiledArtifact typedBinaryBackend mod.program entries entry)
    {hosts : FirTalos.Concrete.ResolvedHosts}
    (link : InstanceLink artifact.artifact entry hosted sym)
    (layout : Linker.Layout (prepare artifact.artifact.source) artifact.artifact.linked code ρ)
    (linked : FloorLinked (prepare artifact.artifact.source) artifact.artifact.linked dsc code ρ)
    (same : hosted.symbolic.initializers = artifact.artifact.source.initializers)
    (bare : hosted.symbolic.globals = #[])
    (resolved : resolveHostsIn (.lists CallGuard.strict) hosted.symbolic = .ok hosts) :
    let art := artifact.artifact
    let legal := LegalInput mod entry (binarySlots art) src (binaryHeapRel art) HostedAbiMatches
    let starts := RelatedStart (binaryHeapRel art) artifact
    let source := SourceBehaves mod (Spec.stickyRcPolicy .bits32) src entry
    let T := Linker.table (prepare art.source) art.linked code ρ
    let gs := (hosted.adapted.wasmModule.initialStore : Store Host).globals.globals
    (∀ rows decoded, Decoded art.linked art.bytes rows decoded → ∀ i v, T.live i → gs[i]? = some v →
      ((translated art.linked rows).initialStore : Store Unit).globals.globals[T.global i]? = some v) →
    (∀ rows decoded, Decoded art.linked art.bytes rows decoded → ∀ input init,
      legal artifact.abi input → starts input init →
      InstanceOperations art hosted code ρ rows hosts tgt init) →
    (∀ rows decoded, Decoded art.linked art.bytes rows decoded → ∀ input init,
      legal artifact.abi input → starts input init → ∀ blocks,
      RelatedStart (BinaryBlocks art blocks) artifact input init →
      let initial := binaryHostedInit art rows blocks init
      ∀ b, instanceRunsIn (.lists CallGuard.strict) hostedServices tgt hosted sym initial b →
        ∃ u, source input u ∧ (ClosedOutcome input.rt.world u ∨ u = .goesWrong #[]) ∧
          Behavior.Refines Eq (ResultRel mod src (MemRel true (ClosureTables.ofModule art.source)))
            (instanceCutIn (.lists CallGuard.strict) hostedServices tgt hosted sym initial)
            (keepHost initial b) u) →
    ArtifactRefines artifact Eq (ResultRel mod src (binaryHeapRel art))
      (binaryValidCut tgt art artifact.exportSymbol) legal (RelatedStart (binaryHeapRel art))
      source (binaryModel.Behaves tgt) := by
  intro art legal starts source T gs globals
  have compiled := (Binary.CompilerImports.binaryBackend_compile_ok_decomp
    typedExportLookup artifact.compiled).1
  obtain ⟨rs, decoded, d⟩ := compileBinaryArtifact_decodes compiled
  obtain ⟨distinct, sep⟩ := compiled_hosted_apart compiled d linked same bare (prepare art.source)
  exact binaryArtifactRefines_of_hosted_warm artifact link layout resolved
    (compiled_hostedPlaces compiled linked (prepare art.source) same) globals distinct sep

/-! ## Headroom on a warm instance of every compiled binary -/

namespace Headroom

/-- **A bounded run of the warm hosted instance excludes exhaustion of every compiled binary.** `binary_excludes_warm`
with no premise on the slots or on the places being apart; `linked`, `same` and `bare` are as in
`compiled_hostedInstance_binaryRuns_warm`. -/
theorem compiled_binary_excludes_warm {hosted : HostedArtifact} {sym : HostedExport} {entry : Name}
    {rows : List Wasm.Function} {decoded : Wasm.Module} {tgt : TargetOracle} {init : TargetInit}
    {hosts : FirTalos.Concrete.ResolvedHosts}
    {blocks : ReleasedBlockIndex} {heap : Fir.LeanIR.Spec.Heap .bits32} {am : AddrMap}
    {f : Wasm.Function} {out : RawTargetBehavior}
    (compiled : compileBinaryArtifact program entries = .ok art)
    (d : Decoded art.linked art.bytes rows decoded)
    (link : InstanceLink art entry hosted sym)
    (layout : Linker.Layout (prepare art.source) art.linked code ρ)
    (linked : FloorLinked (prepare art.source) art.linked dsc code ρ)
    (same : hosted.symbolic.initializers = art.source.initializers)
    (bare : hosted.symbolic.globals = #[])
    (resolved : resolveHostsIn (.lists CallGuard.strict) hosted.symbolic = .ok hosts)
    (related : BinaryBlocks art blocks heap init.state.mem am)
    (localFn : hosted.adapted.wasmModule.imports[sym.functionIndex]? = none)
    (row : hosted.adapted.wasmModule.funcs[sym.functionIndex -
      hosted.adapted.wasmModule.imports.length]? = some f)
    (args : init.args.size = f.numParams)
    (ready : (initializeInstance hosted (binaryHostedInit art rows blocks init)
      (hostedServices.externals tgt)).host.failure? = none)
    (ops : RoomOperationsWarmAt (prepare art.source) art hosted code ρ rows hosts init) :
    let m := hosted.adapted.wasmModule
    let T := Linker.table (prepare art.source) art.linked code ρ
    let gs := (m.initialStore : Store Host).globals.globals
    let input := binaryHostedInit art rows blocks init
    let initial := initializeInstance hosted input (hostedServices.externals tgt)
    T.kept sym.functionIndex →
    (∀ i v, T.live i → gs[i]? = some v →
      ((translated art.linked rows).initialStore : Store Unit).globals.globals[T.global i]? = some v) →
    (∀ i, Bounded (atTime
      (returnMachine (readInstance hosted input) (hostedServices.trap tgt) m hosts.env)
      (hostedCall sym.functionIndex initial init) i)) →
    binaryRuns tgt art (T.func sym.functionIndex) init out →
    ∀ tr w ev, out ≠ .exhausted tr w ev := by
  intro m T gs input initial kept globals
  obtain ⟨distinct, sep⟩ := compiled_hosted_apart compiled d linked same bare (prepare art.source)
  exact binary_excludes_warm (init := init) (tgt := tgt) compiled d link layout resolved related localFn row args ready
    ops kept (compiled_hostedPlaces compiled linked (prepare art.source) same) globals distinct sep

end Headroom

end FirTalos.Linking
