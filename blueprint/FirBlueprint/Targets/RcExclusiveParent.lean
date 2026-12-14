import Fir.LeanIR.Runtime

open Lean Fir.LeanIR.Impure

namespace FirBlueprint.Targets.UnifiedFragment.ReuseClosureExtension

/-- Taking an exclusive (`rc = 1`), live, nonpersistent closure cell marks it
dead with reference count `0`, preserves `nextLocation`, and leaves every other
heap cell unchanged. -/
theorem exclusiveParent_after_take
    {before after : RuntimeState} {l : Location} {cell : HeapCell}
    {fn : Name} {arity : Nat} {captures : Array Value}
    (found : findCell? before.heap l = some cell)
    (live : cell.live = true)
    (ordinary : cell.persistent = false)
    (exclusive : cell.rc = 1)
    (objectEq : cell.object = .closure fn arity captures)
    (taken : takeClosureApplication before l = .ok (after, fn, arity, captures)) :
    findCell? after.heap l = some { cell with rc := 0, live := false } ∧
      after.nextLocation = before.nextLocation ∧
      ∀ x, x ≠ l → findCell? after.heap x = findCell? before.heap x := by
  obtain ⟨mid, step, same, other, _, nextEq, _, _, _⟩ :=
    setCell_spec_of_find before l cell { cell with rc := 0, live := false } found
  have get : getLiveCell before l = .ok cell := by
    simp only [getLiveCell, found, live, ↓reduceIte]
  have updated : setCell before l
      { object := .closure fn arity captures, rc := 0, persistent := false, live := false } =
      .ok mid := by
    simpa only [objectEq, ordinary] using step
  simp only [takeClosureApplication, get, objectEq, ordinary, exclusive, Bool.false_eq_true,
    Nat.one_ne_zero, ↓reduceIte, updated, Bind.bind, Except.bind, pure, Except.pure] at taken
  cases Except.ok.inj taken
  exact ⟨same, nextEq, other⟩

end FirBlueprint.Targets.UnifiedFragment.ReuseClosureExtension
