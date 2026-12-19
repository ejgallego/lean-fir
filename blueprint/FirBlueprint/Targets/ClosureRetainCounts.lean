import Fir.Wasm.Concrete.OwnershipFrameCorrectness

open Fir.LeanIR.Impure

namespace FirBlueprint.Targets.UnifiedFragment.ReuseClosureExtension

/-- A single successful `retainOwnedValue` preserves every cell's existence and
liveness while increasing the reference count at `loc` by at most `1` when the
retained value is a heap reference to `loc`, and by `0` otherwise. -/
private theorem retainOwnedValue_cell_bound
    {before after : RuntimeState} {value : Value} {loc : Location} {cell' : HeapCell}
    (step : retainOwnedValue before value = .ok after)
    (foundAfter : findCell? after.heap loc = some cell') :
    ∃ cell : HeapCell,
      findCell? before.heap loc = some cell ∧
      cell'.live = cell.live ∧
      cell'.rc ≤ cell.rc +
        (if (match value with | .object (.heap l) => l == loc | _ => false) then 1 else 0) := by
  cases value with
  | object ref =>
    cases ref with
    | tagged _ =>
      cases step
      exact ⟨cell', foundAfter, rfl, by simp⟩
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
            exact ⟨cell', foundAfter, rfl, Nat.le_add_right _ _⟩
          | false =>
            simp [hit, hLive, hPers, Bind.bind, Except.bind] at step
            obtain ⟨result, setEq, targetEq, frameEq, _⟩ :=
              Fir.LeanIR.Impure.setCell_spec_of_find before l c { c with rc := c.rc + 1 } hit
            simp only [hLive, hPers] at setEq targetEq
            rw [setEq] at step
            cases Except.ok.inj step
            by_cases hEq : loc = l
            · subst hEq
              rw [targetEq] at foundAfter
              cases Option.some.inj foundAfter
              exact ⟨c, hit, hLive.symm, by simp⟩
            · rw [frameEq loc hEq] at foundAfter
              exact ⟨cell', foundAfter, rfl, Nat.le_add_right _ _⟩
  | usize _ | scalar _ | erased | reuseToken _ =>
    cases step
    exact ⟨cell', foundAfter, rfl, by simp⟩

/-- Along any successful prefix of `retainOwnedValue`, every cell in the
resulting heap already existed with the same liveness in the starting heap, and
its reference count grew by at most the number of aliases to its location in
the prefix. -/
private theorem foldlM_retainOwnedValue_cell_bound
    {prior : List Value} {start after : RuntimeState} {loc : Location} {cell' : HeapCell}
    (folded : prior.foldlM (init := start) retainOwnedValue = .ok after)
    (foundAfter : findCell? after.heap loc = some cell') :
    ∃ cell : HeapCell,
      findCell? start.heap loc = some cell ∧
      cell'.live = cell.live ∧
      cell'.rc ≤ cell.rc +
        prior.countP (fun v => match v with | .object (.heap l) => l == loc | _ => false) := by
  induction prior generalizing start with
  | nil =>
    cases folded
    exact ⟨cell', foundAfter, rfl, by simp⟩
  | cons v rest ih =>
    simp only [List.foldlM_cons, Bind.bind, Except.bind] at folded
    cases step : retainOwnedValue start v with
    | error _ =>
      rw [step] at folded
      contradiction
    | ok mid =>
      rw [step] at folded
      obtain ⟨midCell, midFound, midLive, midRc⟩ := ih folded
      obtain ⟨cell, startFound, startLive, startRc⟩ := retainOwnedValue_cell_bound step midFound
      refine ⟨cell, startFound, midLive.trans startLive, ?_⟩
      cases hMatch : (match v with | .object (.heap l) => l == loc | _ => false) <;>
        simp [hMatch] at startRc ⊢ <;> omega

/-- Static alias-multiplicity bounds on live cells mentioned in the row suffice for
`ClosureRetainCapacity rt values`: each successful retain prefix increases a
location's reference count by at most the number of prior occurrences of that
location, leaving room for the current occurrence's increment. -/
theorem closureRetainCapacity_of_counts
    {rt : RuntimeState} {values : List Value}
    (bound : ∀ loc cell,
      Value.object (.heap loc) ∈ values →
      findCell? rt.heap loc = some cell →
      cell.live = true →
      cell.rc +
        values.countP (fun v => match v with | .object (.heap l) => l == loc | _ => false) <
          UInt32.size) :
    Fir.Wasm.Concrete.ClosureRetainCapacity rt values := by
  intro prior location suffix before cell' valuesEq folded foundBefore liveBefore
  obtain ⟨cell, foundStart, liveEq, rcLe⟩ := foldlM_retainOwnedValue_cell_bound folded foundBefore
  have liveStart : cell.live = true := liveEq ▸ liveBefore
  have member : Value.object (.heap location) ∈ values := by simp [valuesEq]
  have staticBound := bound location cell member foundStart liveStart
  have countSplit :
      values.countP (fun v => match v with | .object (.heap l) => l == location | _ => false) =
        prior.countP (fun v => match v with | .object (.heap l) => l == location | _ => false) +
          (suffix.countP (fun v => match v with | .object (.heap l) => l == location | _ => false) + 1) := by
    rw [valuesEq, List.countP_append, List.countP_cons]
    simp
  omega

end FirBlueprint.Targets.UnifiedFragment.ReuseClosureExtension
