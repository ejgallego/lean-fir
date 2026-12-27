import FirTalos.Binary.ClosurePlacedHits
import FirTalos.Binary.ClosurePlacement
import FirTalos.Binary.ClosureSlots

/-! Placement of closure helpers when pruning can change the number of cache slots. -/
set_option autoImplicit false

namespace FirTalos.Binary.HelperStays
open Fir.Wasm Fir.Wasm.Emit
open FirTalos.Linker (Front)
open private lowerWithTailCalls_empty_storage from FirTalos.Binary.BinaryScalarContract
open private projection_known_at from FirTalos.Binary.ClosurePlacement
open Fir.Compiler.Contract (BinaryArtifact compileBinaryArtifact compileBinaryArtifact_source floorReportBytes)

/-- The linker inserts the pair after the input cache slots and allocator. -/
def AppSlots (source : Fir.Wasm.Module) (obj rem : Nat) : Prop :=
  obj = source.cacheGlobalCount + 1 ∧ rem = source.cacheGlobalCount + 2

def ClosurePairMaker (source : Fir.Wasm.Module) : Maker :=
  (ClosureProjsAt (AppSlots source)).or (ClosureMatches source.closureDispatch)

def ClosurePairReady (source : Fir.Wasm.Module) (ss : List ResidentLinker.Step)
    (m : Fir.Wasm.Module) : Prop :=
  AllocReady source ss m ∧ ClosureSlotReadyAt source.initializers ss m

theorem closurePairInvariant (src : Fir.Wasm.Module) : PlanInvariant (ClosurePairReady src) :=
  (allocReady_invariant src).and (closureSlotReadyAt_invariant src.initializers)

theorem closurePairKnown (src : Fir.Wasm.Module) (s : ResidentLinker.Step) :
    KnownUnder (ClosurePairReady src) (ClosurePairMaker src) ClosureOps s := by
  refine KnownUnder.or ?_ ((closureMatch_knownUnder src s).weaken (fun _ _ h => h.1))
  refine projection_known_at ?_ s
  intro ss m h
  have eq := h.2.here
  unfold AppSlots Fir.Wasm.Module.cacheGlobalCount
  unfold Fir.Wasm.Module.cacheGlobalCount at eq
  omega

private theorem pair_start_of_order {policy : ResidentLinker.Policy} {source p s : Fir.Wasm.Module}
    {d : ResidentPanicReport.Descriptor} {config : ResidentPanicReport.Config} (order : AllocatorOrder policy)
    (install : ResidentPanicReport.installFunctions config source = .ok (p, d))
    (front : Front { policy with publicExports := policy.publicExports.map (·.push ResidentPanicReport.resetName) } p s) :
    AllocReady source policy.steps.toList s :=
  allocReady_start (policy := policy) order.before install front

theorem closurePairStart {program : Fir.LeanIR.ImpureProgram} {entries : Array Lean.Name}
    {art : BinaryArtifact} {p s : Fir.Wasm.Module} {d : ResidentPanicReport.Descriptor}
    (ok : compileBinaryArtifact program entries = .ok art)
    (install : ResidentPanicReport.installFunctions { capacity := floorReportBytes }
      (BinaryNames.prepare art.source) = .ok (p, d))
    (front : Front (FirTalos.Linker.artifactFrontPolicy art entries) p s) :
    ClosurePairReady (BinaryNames.prepare art.source)
      (FirTalos.Linker.artifactFrontPolicy art entries).steps.toList s := by
  have empty := (lowerWithTailCalls_empty_storage (compileBinaryArtifact_source ok)).2.1
  have globals := (FirTalos.Binary.BinaryPureBridge.prepare_preserves_metadata art.source).2.1.trans empty
  have order := closed_before_allocator (BinaryNames.prepare art.source) (entries.map Fir.Wasm.Symbol.binaryName)
  have ready := pair_start_of_order order install front
  exact ⟨ready, closureSlotReadyAt_start
    (BinaryNames.prepare art.source) ((front_rest front).1.trans (install_rest install).1)
    ((front_rest front).2.trans ((install_rest install).2.trans globals))⟩

open FirTalos.Linker (Code HeapStart reserveRange_reserved)

/-- Runtime globals keep their offsets after pruning. No source cache
slot maps to an in-bounds runtime global. -/
theorem FloorLinked.runtime_slots {source out : Fir.Wasm.Module}
    {d : ResidentPanicReport.Descriptor} {c : Code} {ρ : Nat → Nat} {g : Nat}
    (linked : FloorLinked source out d c ρ) (heap : HeapStart out g) :
    g = out.cacheGlobalCount ∧
    (∀ k, ρ (source.cacheGlobalCount + k) = out.cacheGlobalCount + k) ∧
    (∀ k, k < out.globals.size → ∀ i, i < source.cacheGlobalCount →
      ρ i ≠ out.cacheGlobalCount + k) := by
  obtain ⟨_, x, at_, ends⟩ := linked
  have front := frontier_place at_ ends heap
  obtain ⟨l, last, valid, _, places⟩ := ends
  obtain ⟨_, reserved⟩ := reserveRange_reserved last
  have inits : out.initializers = l.initializers :=
    (congrArg Fir.Wasm.Module.initializers reserved.rest).trans (bounds_rest d l).1
  have globals : out.globals.size = l.globals.size :=
    reserved.globals.trans (congrArg Array.size (bounds_rest d l).2)
  have old : x.cacheGlobalCount = source.cacheGlobalCount := by
    unfold Fir.Wasm.Module.cacheGlobalCount
    rw [at_.1]
  have new : out.cacheGlobalCount = l.cacheGlobalCount := by
    unfold Fir.Wasm.Module.cacheGlobalCount
    rw [inits]
  have move : ∀ k, ρ (source.cacheGlobalCount + k) = out.cacheGlobalCount + k := by
    intro k
    rw [places.runtime _ (by omega), new, old, Nat.add_sub_cancel_left]
  refine ⟨front.symm.trans (move 0), move, ?_⟩
  intro k hk i hi eq
  have size := Fir.Wasm.Module.cacheGlobalKinds_size_of_validateModule valid
  obtain ⟨j, _, _, live, pos⟩ := places.slot i (by omega) (by omega)
  have lt : j < l.initializers.size := (Array.getElem?_eq_some_iff.mp live).1
  have count : l.cacheGlobalCount = 2 * l.initializers.size := rfl
  omega

open Fir.Compiler.Contract FirTalos.Binary.CompiledTransport FirTalos.Linking
open FirTalos.Binary.CompiledDecode FirTalos.Binary.BinaryModel
open Fir.Wasm.Emit.BinaryNames (prepare)

private theorem zero_slot {art : BinaryArtifact} {rows : List Wasm.Function}
    {decoded : Wasm.Module} (d : Decoded art.linked art.bytes rows decoded)
    {i : Nat} {kind : AbiKind} (decl : art.linked.globals[i]? = some ⟨kind, .i32 0⟩) :
    ((translated art.linked rows).initialStore : Wasm.Store Unit).globals.globals[
      art.linked.cacheGlobalCount + i]? = some (.i32 0) := by
  have count := Fir.Wasm.Module.cacheGlobalKinds_size_of_validateModule d.valid
  simp only [Wasm.Module.initialStore, translated, FirTalos.globalDecls, List.map_append, List.map_map]
  rw [List.getElem?_append_right (by simp [count])]
  simp [count, decl, FirTalos.globalValue]

theorem closure_cells_at {art : BinaryArtifact} {rows : List Wasm.Function}
    {decoded : Wasm.Module} {report : ResidentPanicReport.Descriptor}
    {c : Code} {ρ : Nat → Nat} {g : Nat}
    (d : Decoded art.linked art.bytes rows decoded)
    (floor : FloorLinked (prepare art.source) art.linked report c ρ)
    (heap : HeapStart art.linked g)
    (obj : art.linked.globals[1]? = some ⟨.tobject, .i32 0⟩)
    (rem : art.linked.globals[2]? = some ⟨.uint32, .i32 0⟩) :
    let a := art.linked.cacheGlobalCount + 1
    let r := art.linked.cacheGlobalCount + 2
    a ≠ r ∧ a ≠ g ∧ r ≠ g ∧
    (∀ i, i < art.source.cacheGlobalCount → ρ i ≠ a ∧ ρ i ≠ r) ∧
    ((translated art.linked rows).initialStore : Wasm.Store Unit).globals.globals[a]? = some (.i32 0) ∧
    ((translated art.linked rows).initialStore : Wasm.Store Unit).globals.globals[r]? = some (.i32 0) := by
  obtain ⟨eq, _, disjoint⟩ := floor.runtime_slots heap
  dsimp only
  refine ⟨by omega, by omega, by omega, ?_, zero_slot d obj, zero_slot d rem⟩
  intro i hi
  rw [prepare_count] at disjoint
  exact ⟨disjoint 1 (Array.getElem?_eq_some_iff.mp obj).1 i hi,
    disjoint 2 (Array.getElem?_eq_some_iff.mp rem).1 i hi⟩

end FirTalos.Binary.HelperStays
namespace FirTalos.Linking

open Lean Fir.Wasm Fir.Wasm.Emit Fir.Compiler.Contract
open FirTalos.Binary.BinaryModel FirTalos.Binary.CompiledDecode
open FirTalos.Binary.CompiledTransport FirTalos.Binary.HelperStays
open Fir.Wasm.Emit.BinaryNames (prepare)
open private ClosureApplicationGlobals ClosureApplicationGlobals.mk closureProjectionFunction
  from Fir.Wasm.Emit.ResidentRuntime

/-- A placed projection uses the same post-pruning slots as the initial cells. -/
theorem closureProj_cache_hit {art : BinaryArtifact} {before : Fir.Wasm.Module}
    {rows : List Wasm.Function} {decoded : Wasm.Module}
    {c : Linker.Code} {ρ : Nat → Nat} {frontier : Nat}
    {report : ResidentPanicReport.Descriptor}
    {fn : Name} {arity fixed index j k : Nat} {result : AbiKind} {q : Wasm.Program}
    {u : Fir.Wasm.Function}
    (d : Decoded art.linked art.bytes rows decoded)
    (floor : FloorLinked (prepare art.source) art.linked report c ρ)
    (heap : Linker.HeapStart art.linked frontier)
    (made : ClosurePairMaker (prepare art.source) (.closureProj fn arity fixed index result)
      (c (.runtime (.closureProj fn arity fixed index result))) u)
    (there : (∃ h ∈ art.linked.functions, h.name = u.name) →
      ∃ h ∈ art.linked.functions, Moved ρ u h)
    (target : FirTalos.callIndex? before (.runtime (.closureProj fn arity fixed index result)) = some k)
    (hit : (Linker.table before art.linked c ρ).code j k q) :
    ∃ i recycle f' g,
      q = [.call i] ∧
      closureProjectionFunction (ClosureApplicationGlobals.mk (art.linked.cacheGlobalCount + 1)
        (art.linked.cacheGlobalCount + 2)) true index result recycle = .ok f' ∧
      FirTalos.function art.linked f' = .ok g ∧
      (translated art.linked rows).funcs[i]? = some g := by
  have move := (floor.runtime_slots heap).2.1
  let op := RuntimeOp.closureProj fn arity fixed index result
  have resolved : Resolved (ClosureProjsAt (AppSlots (prepare art.source))) (· = op)
      art.linked c ρ := by
    rintro _ rfl
    rcases made with proj | ⟨_, _, _, eq, _⟩
    · refine .inr ⟨u, proj, ?_, there⟩
      change Calls _ (c (.runtime (.closureProj fn arity fixed index result)))
      rw [closureProj_calls (closureProjsAt_forget proj), Calls, CallsOne, Calls]
      exact ⟨rfl, trivial⟩
    · cases eq
  have row := closureProj_hit_at (obj := (prepare art.source).cacheGlobalCount + 1)
    (rem := (prepare art.source).cacheGlobalCount + 2) d resolved (show op = op from rfl) target hit
  rw [move, move] at row
  exact row

end FirTalos.Linking
