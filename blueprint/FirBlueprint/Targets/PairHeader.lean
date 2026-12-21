import FirBlueprint.Targets.ClosureHeader
import FirBlueprint.Targets.PairInvariant

open Lean Fir.LeanIR.Impure Fir.Wasm Fir.Wasm.Concrete

namespace FirBlueprint.Targets.UnifiedFragment.ReuseClosureExtension.PairProgram.Invocation

/-- Any heap refinement of `q.liveHeap n` maps location `0` to a concrete
address with a live `.closure` header whose reference count is `n`,
`persistent = false`, `aux2 = 1`, and whose `aux3` and witness allocation
descriptors agree on the 1-capture closure of `` `project `` with arity `2`. -/
theorem liveHeap_header
    (q : Invocation) (n : Nat) {heap : MemoryState} {w : RefinementWitness}
    (related : LiveHeapRel heap w (q.liveHeap n)) :
    ∃ address header kinds,
      w.locations.lookup? 0 = some address ∧
      heap.readLiveHeader address = .ok header ∧
      header.kind = .closure ∧
      header.refCount.toNat = n ∧
      header.persistent = false ∧
      header.aux2 = 1 ∧
      w.closureDescriptors.lookup? header.aux3 = some kinds ∧
      w.descriptors.lookup? address = some (.closure `project 2 kinds) ∧
      kinds.size = 1 := by
  obtain ⟨address, header, kinds, locLookup, headerRead, headerKind, refCount,
      persistent, fixedCount, descriptorLookup, descLookup, kindsSize⟩ :=
    liveClosureHeader_of_liveHeapRel related
      (loc := 0)
      (cell := { semanticClosureCell `project 2 #[q.left] with rc := n })
      (fn := `project) (arity := 2) (captures := #[q.left])
      (by simp [liveHeap, findCell?]) rfl rfl
  have aux2Eq : header.aux2 = 1 := by
    apply UInt32.toNat_inj.mp
    simpa using fixedCount
  exact ⟨address, header, kinds, locLookup, headerRead, headerKind, refCount,
    persistent, aux2Eq, descriptorLookup, descLookup, by simpa using kindsSize⟩

end FirBlueprint.Targets.UnifiedFragment.ReuseClosureExtension.PairProgram.Invocation
