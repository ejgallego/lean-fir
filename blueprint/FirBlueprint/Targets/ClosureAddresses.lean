import Fir.Wasm.Concrete.HeapRefinement

open Lean Fir.Wasm Fir.Wasm.Concrete Fir.LeanIR.Impure

namespace FirBlueprint.Targets.UnifiedFragment.ReuseClosureExtension

/-- A live source closure in a represented heap exposes both its allocation
descriptor and the decoder for every capture, including the erased slots. -/
theorem representedClosure
    {heap : MemoryState} {w : RefinementWitness} {runtime : RuntimeState}
    {loc : Location} {cell : HeapCell}
    {fn : Name} {arity : Nat} {captures : Array Value}
    (related : LiveHeapRel heap w runtime)
    (found : findCell? runtime.heap loc = some cell)
    (live : cell.live = true)
    (objectEq : cell.object = .closure fn arity captures) :
    ∃ address kinds, w.locations.lookup? loc = some address ∧
      ClosureObjectRel heap w w.closureDispatch w.closureDescriptors address fn arity kinds captures := by
  obtain ⟨address, mapped, cellRel⟩ := related.semanticToConcrete loc cell found
  cases cellRel.live_of_eq_true live with
  | closure closureRel =>
    cases closureRel with
    | closure storedEq objectRel _ _ _ _ _ _ _ _ =>
      rw [objectEq] at storedEq
      cases storedEq
      exact ⟨address, _, mapped, objectRel⟩
  | _ => simp_all

/-- Even a dead captured cell has a witness mapping. No heap capture in a
represented live closure can name the next allocation. -/
theorem closureCapturesBeforeNext
    {heap : MemoryState} {w : RefinementWitness} {runtime : RuntimeState}
    {loc : Location} {cell : HeapCell}
    {fn : Name} {arity : Nat} {captures : Array Value}
    (related : LiveHeapRel heap w runtime)
    (found : findCell? runtime.heap loc = some cell)
    (live : cell.live = true)
    (objectEq : cell.object = .closure fn arity captures) :
    ∀ l, Value.object (.heap l) ∈ captures.toList → l < runtime.nextLocation := by
  obtain ⟨_, kinds, _, obj⟩ := representedClosure related found live objectEq
  intro l mem
  obtain ⟨i, hi, eq⟩ := Array.mem_iff_getElem.mp (Array.mem_toList_iff.mp mem)
  have bound : i < kinds.size := obj.captureKindsSize.symm ▸ hi
  obtain ⟨lane, _, rel⟩ :=
    obj.captures i kinds[i] (.object (.heap l)) (by simp [bound]) (by simp [hi, eq])
  have mapped : ∃ a, w.locations.lookup? l = some a := by
    generalize kinds[i] = k at rel
    cases rel with
    | object h => cases h with | mapped h => exact ⟨_, h⟩
    | tobject h => cases h with | heap h => cases h with | mapped h => exact ⟨_, h⟩
  obtain ⟨a, atLoc⟩ := mapped
  obtain ⟨_, hit, _⟩ := related.concreteToSemantic l a atLoc
  exact related.locationsBeforeNext l _ hit

end FirBlueprint.Targets.UnifiedFragment.ReuseClosureExtension
