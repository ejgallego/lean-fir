import FirBlueprint.Targets.ClosureSharedCount

open Lean Fir.LeanIR.Impure

namespace FirBlueprint.Targets.UnifiedFragment.ReuseClosureExtension

/-- A single successful `retainOwnedValue` leaves any persistent heap cell
unchanged. -/
private theorem retainOwnedValue_persistent_cell
    {before after : RuntimeState} {value : Value} {loc : Location} {cell : HeapCell}
    (step : retainOwnedValue before value = .ok after)
    (found : findCell? before.heap loc = some cell)
    (persistent : cell.persistent = true) :
    findCell? after.heap loc = some cell := by
  cases value with
  | object ref =>
    cases ref with
    | tagged _ =>
      cases step
      exact found
    | heap l =>
      unfold retainOwnedValue incLocation getLiveCell at step
      cases hit : findCell? before.heap l with
      | none =>
        simp [hit, Bind.bind, Except.bind] at step
      | some c =>
        cases hLive : c.live with
        | false =>
          simp [hit, hLive, Bind.bind, Except.bind] at step
        | true =>
          cases hPers : c.persistent with
          | true =>
            simp [hit, hLive, hPers, Bind.bind, Except.bind, pure, Except.pure] at step
            subst step
            exact found
          | false =>
            simp only [hit, hLive, hPers, ↓reduceIte, Bool.false_eq_true,
              Bind.bind, Except.bind] at step
            obtain ⟨_, setEq, _, frameEq, _⟩ :=
              Fir.LeanIR.Impure.setCell_spec_of_find before l c { c with rc := c.rc + 1 } hit
            simp only [hLive, hPers] at setEq
            rw [setEq] at step
            cases Except.ok.inj step
            have hNe : loc ≠ l := by
              intro hEq
              subst hEq
              rw [hit] at found
              cases Option.some.inj found
              rw [hPers] at persistent
              cases persistent
            rw [frameEq loc hNe]
            exact found
  | usize _ | scalar _ | erased | reuseToken _ =>
    cases step
    exact found

/-- Folding `retainOwnedValue` over a list of values leaves any persistent heap
cell unchanged. -/
private theorem retainFold_persistent_cell
    {values : List Value} {before after : RuntimeState} {loc : Location} {cell : HeapCell}
    (folded : values.foldlM retainOwnedValue before = .ok after)
    (found : findCell? before.heap loc = some cell)
    (persistent : cell.persistent = true) :
    findCell? after.heap loc = some cell := by
  induction values generalizing before with
  | nil =>
    cases folded
    exact found
  | cons v rest ih =>
    simp only [List.foldlM_cons, Bind.bind, Except.bind] at folded
    cases step : retainOwnedValue before v with
    | error _ =>
      rw [step] at folded
      cases folded
    | ok mid =>
      rw [step] at folded
      exact ih folded (retainOwnedValue_persistent_cell step found persistent)

/-- After a shared `takeClosureApplication` on a live nonpersistent parent,
any other live cell (`loc ≠ location`) remains live at `loc`: persistent cells
are preserved unchanged, while nonpersistent cells have their reference count
increased by the exact number of heap references to `loc` in `captures`. -/
theorem sharedCaptured_after_take
    {before after : RuntimeState} {location loc : Location} {parent cell : HeapCell}
    {fn : Name} {arity : Nat} {captures : Array Value}
    (found : findCell? before.heap location = some parent)
    (live : parent.live = true)
    (ordinary : parent.persistent = false)
    (shared : 1 < parent.rc)
    (objectEq : parent.object = .closure fn arity captures)
    (taken : Fir.LeanIR.Impure.takeClosureApplication before location = .ok (after, fn, arity, captures))
    (otherLoc : loc ≠ location)
    (start : findCell? before.heap loc = some cell)
    (alive : cell.live = true) :
    if cell.persistent = true then
      findCell? after.heap loc = some cell
    else
      findCell? after.heap loc =
        some { cell with
          rc := cell.rc +
            captures.toList.countP (fun v => match v with
              | .object (.heap l) => l == loc
              | _ => false) } := by
  by_cases hPers : cell.persistent = true
  · rw [ite_eq_left hPers]
    obtain ⟨mid, step, _, other, _⟩ :=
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
    | error _ => rw [folded] at taken; contradiction
    | ok _ =>
      rw [folded] at taken
      cases Except.ok.inj taken
      exact retainFold_persistent_cell folded ((other loc otherLoc).trans start) hPers
  · rw [ite_eq_right hPers]
    have mutableCell : cell.persistent = false := Bool.eq_false_iff.mpr hPers
    have hCount :=
      closureTake_shared_count found live ordinary shared objectEq taken start alive mutableCell
    rw [ite_eq_right otherLoc] at hCount
    exact hCount

end FirBlueprint.Targets.UnifiedFragment.ReuseClosureExtension
