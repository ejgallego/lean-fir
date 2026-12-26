import FirTalos.Binary.SlotsStart
import FirTalos.Binary.HostedInstanceRuns

/-!
# The warm start of a compiled binary

The caches of the caller go to the slots of the constants on the hosted side and to the slots of the binary on the other.
`compiled_slot_live` says where the linker puts the slots of the source, so the premise of the warm start on the places
of the slots holds for every compiled binary. What is left is that the hosted module has the constants of the source,
and the linker's facts for the places of the other globals.
-/

set_option autoImplicit false

namespace FirTalos.Linking

open Lean Wasm Fir.LeanIR Fir.Wasm Fir.Wasm.Concrete Fir.Wasm.Concrete.SpecHeap
open Fir.Compiler Fir.Compiler.Contract Fir.Compiler.Primitives
open FirTalos.Concrete FirTalos.Correctness FirTalos.HostedSteps FirTalos.HostedTrace FirTalos.Resident.Reuse
open FirTalos.GenericTargetMachine FirTalos.ExecSteps FirTalos.Binary.Endless
open FirTalos.Binary.BinaryModel FirTalos.Binary.CompiledTransport FirTalos.Binary.CompiledDecode
open FirTalos.Binary.HelperStays (FloorLinked compiled_slot_live compiled_slots_nodup valid_declarations compiled_valid
  start_globals initial_globals_length)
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

end FirTalos.Linking
