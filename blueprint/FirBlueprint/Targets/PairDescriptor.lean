import FirBlueprint.Targets.PairInvariant
import Fir.Wasm.Concrete.HeapRefinement

/-! Any live semantic closure cell represented by `LiveHeapRel` exposes its
witness location mapping, its closure allocation descriptor, and the exact
capture-kind arity. Specializing to `Invocation.liveHeap n` rules out
`ClosureAllocationsPersistent (initialWitness dispatch descriptors) w` for
every reference count `n`, without any separate descriptor premise. -/

open Lean Fir.LeanIR.Impure Fir.Wasm Fir.Wasm.Concrete

namespace FirBlueprint.Targets.UnifiedFragment.ReuseClosureExtension.PairProgram.Invocation

/-- A live semantic closure cell in a `LiveHeapRel`-related heap has a mapped
concrete address whose proof descriptor records the same target function,
arity, and capture-kind count. -/
theorem liveClosureDescriptor_of_liveHeapRel
    {heap : MemoryState} {w : RefinementWitness} {runtime : RuntimeState}
    {loc : Location} {cell : HeapCell}
    {fn : Name} {arity : Nat} {captures : Array Value}
    (related : LiveHeapRel heap w runtime)
    (found : findCell? runtime.heap loc = some cell)
    (live : cell.live = true)
    (objectEq : cell.object = .closure fn arity captures) :
    ∃ address kinds,
      w.locations.lookup? loc = some address ∧
      w.descriptors.lookup? address = some (.closure fn arity kinds) ∧
      kinds.size = captures.size := by
  obtain ⟨address, locLookup, cellRel⟩ := related.semanticToConcrete loc cell found
  have liveRel : LiveCellRel heap w address cell := cellRel.live_of_eq_true live
  cases liveRel with
  | constructor _ storedEq _ _ _ _ _ _ =>
      rw [objectEq] at storedEq
      contradiction
  | boxed _ storedEq _ _ _ _ =>
      rw [objectEq] at storedEq
      contradiction
  | natural _ storedEq _ _ _ _ =>
      rw [objectEq] at storedEq
      contradiction
  | integer _ storedEq _ _ _ _ =>
      rw [objectEq] at storedEq
      contradiction
  | string _ storedEq _ _ _ _ =>
      rw [objectEq] at storedEq
      contradiction
  | array _ storedEq _ _ _ _ =>
      rw [objectEq] at storedEq
      contradiction
  | closure closureRel =>
      cases closureRel with
      | closure storedEq objectRel _ _ _ _ _ _ _ _ =>
          rw [objectEq] at storedEq
          injection storedEq with fnEq arityEq capturesEq
          subst fnEq arityEq capturesEq
          exact ⟨address, _, locLookup, objectRel.descriptor, objectRel.captureKindsSize⟩

/-- Any heap refinement of `q.liveHeap n` maps location `0` to a concrete
closure descriptor for `` `project `` with arity `2` and one capture kind. -/
theorem liveHeap_closureDescriptor
    (q : Invocation) (n : Nat) {heap : MemoryState} {w : RefinementWitness}
    (related : LiveHeapRel heap w (q.liveHeap n)) :
    ∃ address kinds,
      w.locations.lookup? 0 = some address ∧
      w.descriptors.lookup? address = some (.closure `project 2 kinds) ∧
      kinds.size = 1 := by
  simpa using liveClosureDescriptor_of_liveHeapRel related
    (loc := 0)
    (cell := { semanticClosureCell `project 2 #[q.left] with rc := n })
    (fn := `project) (arity := 2) (captures := #[q.left])
    (by simp [liveHeap, findCell?]) rfl rfl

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
