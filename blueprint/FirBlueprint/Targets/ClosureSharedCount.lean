import FirBlueprint.Targets.ClosureExactCount

open Lean Fir.LeanIR.Impure

namespace FirBlueprint.Targets.UnifiedFragment.ReuseClosureExtension

/-- A shared call consumes one reference to its parent, then increments
each live nonpersistent cell once per capture of that cell. This includes
a parent captured by its own closure. -/
theorem closureTake_shared_count
    {before after : RuntimeState} {location loc : Location} {parent cell : HeapCell}
    {fn : Name} {arity : Nat} {captures : Array Value}
    (found : findCell? before.heap location = some parent)
    (live : parent.live = true) (ordinary : parent.persistent = false)
    (shared : 1 < parent.rc)
    (objectEq : parent.object = .closure fn arity captures)
    (taken : Fir.LeanIR.Impure.takeClosureApplication before location = .ok (after, fn, arity, captures))
    (start : findCell? before.heap loc = some cell)
    (alive : cell.live = true) (mutableCell : cell.persistent = false) :
    findCell? after.heap loc = some { cell with
      rc := (if loc = location then cell.rc - 1 else cell.rc) +
        captures.toList.countP (fun v => match v with
          | .object (.heap l) => l == loc
          | _ => false) } := by
  obtain ⟨mid, step, same, other, _⟩ :=
    Fir.LeanIR.Impure.setCell_spec_of_find before location parent { parent with rc := parent.rc - 1 } found
  have get : getLiveCell before location = .ok parent := by
    simp only [getLiveCell, found, live, ↓reduceIte]
  have updated : setCell before location
      { object := .closure fn arity captures, rc := parent.rc - 1, live := parent.live } =
      .ok mid := by simpa only [objectEq, ordinary] using step
  have nz : parent.rc ≠ 0 := by omega
  have nonexclusive : parent.rc ≠ 1 := by omega
  simp only [Fir.LeanIR.Impure.takeClosureApplication, get, objectEq, ordinary, Bool.false_eq_true, nz,
    nonexclusive, ↓reduceIte, updated, Bind.bind, Except.bind, pure, Except.pure] at taken
  rw [← Array.foldlM_toList] at taken
  cases folded : captures.toList.foldlM (init := mid) retainOwnedValue with
  | error fault => rw [folded] at taken; contradiction
  | ok final =>
    rw [folded] at taken
    cases Except.ok.inj taken
    by_cases sameLoc : loc = location
    · subst loc
      rw [found] at start
      cases Option.some.inj start
      rw [ite_eq_left rfl]
      exact retainFold_exact_count folded same live ordinary
    · rw [ite_eq_right sameLoc]
      exact retainFold_exact_count folded ((other loc sameLoc).trans start) alive mutableCell


end FirBlueprint.Targets.UnifiedFragment.ReuseClosureExtension
