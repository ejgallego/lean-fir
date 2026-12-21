import Fir.Wasm.Concrete.HeapRefinement

open Lean Fir.LeanIR.Impure Fir.Wasm Fir.Wasm.Concrete

namespace FirBlueprint.Targets.UnifiedFragment.ReuseClosureExtension

/-- A live semantic closure cell in a `LiveHeapRel`-related heap has a mapped
concrete address whose live header records `.closure`, exact reference count,
persistence flag, fixed-capture count in `aux2`, and matching closure descriptor
table and allocation descriptor lookups. -/
theorem liveClosureHeader_of_liveHeapRel
    {heap : MemoryState} {w : RefinementWitness} {runtime : RuntimeState}
    {loc : Location} {cell : HeapCell}
    {fn : Name} {arity : Nat} {captures : Array Value}
    (related : LiveHeapRel heap w runtime)
    (found : findCell? runtime.heap loc = some cell)
    (live : cell.live = true)
    (objectEq : cell.object = .closure fn arity captures) :
    ∃ address header kinds,
      w.locations.lookup? loc = some address ∧
      heap.readLiveHeader address = .ok header ∧
      header.kind = .closure ∧
      header.refCount.toNat = cell.rc ∧
      header.persistent = cell.persistent ∧
      header.aux2.toNat = captures.size ∧
      w.closureDescriptors.lookup? header.aux3 = some kinds ∧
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
      | closure storedEq objectRel headerRead headerKind descriptorLookup
          fixedCount _ refCount persistent _ =>
          rw [objectEq] at storedEq
          injection storedEq with fnEq arityEq capturesEq
          subst fnEq arityEq capturesEq
          exact ⟨address, _, _, locLookup, headerRead, headerKind, refCount,
            persistent, fixedCount, descriptorLookup, objectRel.descriptor,
            objectRel.captureKindsSize⟩

end FirBlueprint.Targets.UnifiedFragment.ReuseClosureExtension
