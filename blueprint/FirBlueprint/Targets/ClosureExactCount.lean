import FirBlueprint.Targets.ClosureReadiness

open Fir.LeanIR.Impure

namespace FirBlueprint.Targets.UnifiedFragment.ReuseClosureExtension

/-- A single successful `retainOwnedValue` preserves a live non-persistent cell's
metadata and increases its reference count by `1` if and only if the retained
value is a heap reference to `loc`. -/
private theorem retainOwnedValue_exact_cell
    {before after : RuntimeState} {value : Value} {loc : Location} {cell : HeapCell}
    (step : retainOwnedValue before value = .ok after)
    (found : findCell? before.heap loc = some cell)
    (live : cell.live = true)
    (nonPersistent : cell.persistent = false) :
    findCell? after.heap loc =
      some { cell with
        rc := cell.rc +
          if (match value with | .object (.heap l) => l == loc | _ => false) then 1 else 0 } := by
  have cellAddZero : { cell with rc := cell.rc + 0 } = cell := by
    cases cell
    simp
  cases value with
  | object ref =>
    cases ref with
    | tagged _ =>
      cases step
      simpa [cellAddZero] using found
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
            have hNe : l ≠ loc := by
              intro hEq
              subst hEq
              rw [hit] at found
              cases Option.some.inj found
              rw [hPers] at nonPersistent
              cases nonPersistent
            simpa [hNe, cellAddZero] using found
          | false =>
            simp only [hit, hLive, hPers, ↓reduceIte, Bool.false_eq_true,
              Bind.bind, Except.bind] at step
            obtain ⟨result, setEq, targetEq, frameEq, _⟩ :=
              Fir.LeanIR.Impure.setCell_spec_of_find before l c { c with rc := c.rc + 1 } hit
            simp only [hLive, hPers] at setEq
            rw [setEq] at step
            cases Except.ok.inj step
            by_cases hEq : l = loc
            · subst hEq
              rw [hit] at found
              cases Option.some.inj found
              simpa using targetEq
            · rw [frameEq loc (Ne.symm hEq)]
              simpa [hEq, cellAddZero] using found
  | usize _ | scalar _ | erased | reuseToken _ =>
    cases step
    simpa [cellAddZero] using found

/-- Folding `retainOwnedValue` over a list of values increases a live
non-persistent cell's reference count by the exact number of heap references to
`loc` in `values`, without any uniqueness or disjointness assumptions. -/
theorem retainFold_exact_count
    {values : List Value} {before after : RuntimeState} {loc : Location} {cell : HeapCell}
    (folded : values.foldlM retainOwnedValue before = .ok after)
    (found : findCell? before.heap loc = some cell)
    (live : cell.live = true)
    (nonPersistent : cell.persistent = false) :
    findCell? after.heap loc =
      some { cell with
        rc := cell.rc +
          values.countP (fun v => match v with | .object (.heap l) => l == loc | _ => false) } := by
  induction values generalizing before cell with
  | nil =>
    cases folded
    have cellAddZero : { cell with rc := cell.rc + 0 } = cell := by
      cases cell
      simp
    simpa [cellAddZero] using found
  | cons v rest ih =>
    simp only [List.foldlM_cons, Bind.bind, Except.bind] at folded
    cases step : retainOwnedValue before v with
    | error _ =>
      rw [step] at folded
      cases folded
    | ok mid =>
      rw [step] at folded
      let delta := if (match v with | .object (.heap l) => l == loc | _ => false) then 1 else 0
      have midFound : findCell? mid.heap loc = some { cell with rc := cell.rc + delta } :=
        retainOwnedValue_exact_cell step found live nonPersistent
      have afterFound := ih folded midFound live nonPersistent
      have rcEq :
          cell.rc + delta +
              rest.countP (fun v => match v with | .object (.heap l) => l == loc | _ => false) =
            cell.rc +
              (v :: rest).countP
                (fun v => match v with | .object (.heap l) => l == loc | _ => false) := by
        simp only [delta, List.countP_cons]
        cases (match v with | .object (.heap l) => l == loc | _ => false) <;> simp
        omega
      simpa [rcEq] using afterFound

end FirBlueprint.Targets.UnifiedFragment.ReuseClosureExtension
