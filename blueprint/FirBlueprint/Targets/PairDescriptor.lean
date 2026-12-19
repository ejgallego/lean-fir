import FirBlueprint.Targets.ClosureAddresses
import FirBlueprint.Targets.PairInvariant
import Fir.Wasm.Concrete.HeapRefinement

/-! Specializing the represented closure to `Invocation.liveHeap n` rules out
`ClosureAllocationsPersistent (initialWitness dispatch descriptors) w` for
every reference count `n`, without any separate descriptor premise. -/

open Lean Fir.LeanIR.Impure Fir.Wasm Fir.Wasm.Concrete

namespace FirBlueprint.Targets.UnifiedFragment.ReuseClosureExtension.PairProgram.Invocation

/-- Any heap refinement of `q.liveHeap n` maps location `0` to a concrete
closure descriptor for `` `project `` with arity `2` and one capture kind. -/
theorem liveHeap_closureDescriptor
    (q : Invocation) (n : Nat) {heap : MemoryState} {w : RefinementWitness}
    (related : LiveHeapRel heap w (q.liveHeap n)) :
    ∃ address kinds,
      w.locations.lookup? 0 = some address ∧
      w.descriptors.lookup? address = some (.closure `project 2 kinds) ∧
      kinds.size = 1 := by
  obtain ⟨address, kinds, mapped, obj⟩ := representedClosure related
    (loc := 0)
    (cell := { semanticClosureCell `project 2 #[q.left] with rc := n })
    (fn := `project) (arity := 2) (captures := #[q.left])
    (by simp [liveHeap, findCell?]) rfl rfl
  exact ⟨address, kinds, mapped, obj.descriptor, obj.captureKindsSize⟩

/-- No witness refining `q.liveHeap n` satisfies `ClosureAllocationsPersistent`
from `initialWitness dispatch descriptors`, for any `n` (since `q.liveHeap n`
already holds a live closure cell at location `0` while `initialWitness` has no
descriptors). -/
theorem liveHeap_not_closureAllocationsPersistent
    (q : Invocation) (n : Nat) {heap : MemoryState} {w : RefinementWitness}
    (dispatch : ClosureDispatchTable) (descriptors : ClosureDescriptorTable)
    (related : LiveHeapRel heap w (q.liveHeap n)) :
    ¬ ClosureAllocationsPersistent (initialWitness dispatch descriptors) w := by
  intro persistent
  obtain ⟨address, kinds, _, descLookup, _⟩ := q.liveHeap_closureDescriptor n related
  have initialLookup := persistent descLookup
  simp [initialWitness, RefinementWitness.withClosureTables,
    DescriptorMap.lookup?] at initialLookup

end FirBlueprint.Targets.UnifiedFragment.ReuseClosureExtension.PairProgram.Invocation
