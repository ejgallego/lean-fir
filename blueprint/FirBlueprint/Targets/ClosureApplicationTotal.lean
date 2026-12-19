import FirBlueprint.Targets.ClosureExactCount

open Fir.LeanIR.Impure

namespace FirBlueprint.Targets.UnifiedFragment.ReuseClosureExtension

/-- For a live closure there is one exact liveness condition on the row.
A shared ordinary receiver retains the captures. Persistent and exclusive
receivers can transfer control even when a captured address is dead. -/
theorem takeClosureApplication_iff
    {rt : RuntimeState} {loc : Location} {cell : HeapCell}
    {function : Lean.Name} {arity : Nat} {captures : Array Value}
    (found : findCell? rt.heap loc = some cell)
    (live : cell.live = true)
    (objectEq : cell.object = .closure function arity captures) :
    (∃ after, takeClosureApplication rt loc = .ok (after, function, arity, captures)) ↔
      (0 < cell.rc ∨ cell.persistent = true) ∧
      (cell.persistent = false → 1 < cell.rc → ∀ l, Value.object (.heap l) ∈ captures.toList →
        ∃ c, findCell? rt.heap l = some c ∧ c.live = true) := by
  unfold takeClosureApplication
  have get : getLiveCell rt loc = .ok cell := by
    simp [getLiveCell, found, live]
  simp only [get, objectEq, Bind.bind, Except.bind, pure, Except.pure]
  cases frozen : cell.persistent with
  | true => simp
  | false =>
    by_cases zero : cell.rc = 0
    · simp [zero, throw]
    by_cases one : cell.rc = 1
    · obtain ⟨_, write, _⟩ :=
        setCell_spec_of_find rt loc cell {cell with rc := 0, live := false} found
      simp only [objectEq, frozen] at write
      simp [one, write]
    have shared : 1 < cell.rc := by omega
    obtain ⟨middle, write, atLoc, frame, _⟩ :=
      setCell_spec_of_find rt loc cell {cell with rc := cell.rc - 1} found
    simp only [objectEq, frozen] at write
    have row := retainFold_iff (rt := middle) (values := captures.toList)
    have same (l) :
        (∃ c, findCell? middle.heap l = some c ∧ c.live = true) ↔
          ∃ c, findCell? rt.heap l = some c ∧ c.live = true := by
      by_cases eq : l = loc
      · subst l; simp [found, atLoc, live]
      · rw [frame _ eq]
    simp only [same] at row
    simp only [Bool.false_eq_true, zero, one, ↓reduceIte, write, ← Array.foldlM_toList]
    cases fold : captures.toList.foldlM retainOwnedValue middle <;>
      simpa [fold, shared, Nat.zero_lt_of_lt shared] using row

end FirBlueprint.Targets.UnifiedFragment.ReuseClosureExtension
