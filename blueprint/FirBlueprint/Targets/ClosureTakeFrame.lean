import FirBlueprint.Targets.ClosureReadiness

open Lean Fir.LeanIR.Impure

namespace FirBlueprint.Targets.UnifiedFragment.ReuseClosureExtension

/-- A single successful `retainOwnedValue` preserves `nextLocation` and keeps
every existing heap cell findable with unchanged `live`, `object`, and
`persistent` fields and non-decreasing reference count. -/
private theorem retainOwnedValue_frame
    {before after : RuntimeState} {value : Value}
    (step : retainOwnedValue before value = .ok after) :
    after.nextLocation = before.nextLocation ∧
    (∀ loc cell,
      findCell? before.heap loc = some cell →
      ∃ cell',
        findCell? after.heap loc = some cell' ∧
        cell'.live = cell.live ∧
        cell'.object = cell.object ∧
        cell'.persistent = cell.persistent ∧
        cell.rc ≤ cell'.rc) := by
  cases value with
  | object ref =>
    cases ref with
    | tagged _ =>
      cases step
      exact ⟨rfl, fun _ cell found => ⟨cell, found, rfl, rfl, rfl, Nat.le_refl _⟩⟩
    | heap target =>
      unfold retainOwnedValue incLocation getLiveCell at step
      cases hit : findCell? before.heap target with
      | none =>
        simp [hit, Bind.bind, Except.bind] at step
      | some targetCell =>
        cases hLive : targetCell.live with
        | false =>
          simp [hit, hLive, Bind.bind, Except.bind] at step
        | true =>
          cases hPers : targetCell.persistent with
          | true =>
            simp [hit, hLive, hPers, Bind.bind, Except.bind, pure, Except.pure] at step
            subst step
            exact ⟨rfl, fun _ cell found => ⟨cell, found, rfl, rfl, rfl, Nat.le_refl _⟩⟩
          | false =>
            simp [hit, hLive, hPers, Bind.bind, Except.bind] at step
            obtain ⟨result, setEq, targetEq, frameEq, _, nextLocEq, _⟩ :=
              Fir.LeanIR.Impure.setCell_spec_of_find before target targetCell
                { targetCell with rc := targetCell.rc + 1 } hit
            simp only [hLive, hPers] at setEq targetEq
            rw [setEq] at step
            cases Except.ok.inj step
            refine ⟨nextLocEq, ?_⟩
            intro loc cell found
            by_cases hEq : loc = target
            · subst hEq
              rw [hit] at found
              cases Option.some.inj found
              refine ⟨{ targetCell with rc := targetCell.rc + 1 }, ?_, rfl, rfl, rfl, Nat.le_succ _⟩
              simpa only [hLive, hPers] using targetEq
            · exact ⟨cell, (frameEq loc hEq).trans found, rfl, rfl, rfl, Nat.le_refl _⟩
  | usize _ | scalar _ | erased | reuseToken _ =>
    cases step
    exact ⟨rfl, fun _ cell found => ⟨cell, found, rfl, rfl, rfl, Nat.le_refl _⟩⟩

/-- Folding `retainOwnedValue` over a list preserves `nextLocation` and keeps
every existing heap cell findable with unchanged `live`, `object`, and
`persistent` fields and non-decreasing reference count. -/
private theorem foldlM_retainOwnedValue_frame
    {values : List Value} {start after : RuntimeState}
    (folded : values.foldlM (init := start) retainOwnedValue = .ok after) :
    after.nextLocation = start.nextLocation ∧
    (∀ loc cell,
      findCell? start.heap loc = some cell →
      ∃ cell',
        findCell? after.heap loc = some cell' ∧
        cell'.live = cell.live ∧
        cell'.object = cell.object ∧
        cell'.persistent = cell.persistent ∧
        cell.rc ≤ cell'.rc) := by
  induction values generalizing start with
  | nil =>
    cases folded
    exact ⟨rfl, fun _ cell found => ⟨cell, found, rfl, rfl, rfl, Nat.le_refl _⟩⟩
  | cons val rest ih =>
    simp only [List.foldlM_cons, Bind.bind, Except.bind] at folded
    cases step : retainOwnedValue start val with
    | error _ =>
      rw [step] at folded
      contradiction
    | ok mid =>
      rw [step] at folded
      obtain ⟨nextLoc1, cells1⟩ := retainOwnedValue_frame step
      obtain ⟨nextLoc2, cells2⟩ := ih folded
      refine ⟨nextLoc2.trans nextLoc1, ?_⟩
      intro loc cell found
      obtain ⟨midCell, midFound, midLive, midObj, midPers, midRc⟩ := cells1 loc cell found
      obtain ⟨afterCell, afterFound, afterLive, afterObj, afterPers, afterRc⟩ :=
        cells2 loc midCell midFound
      exact ⟨afterCell, afterFound, afterLive.trans midLive, afterObj.trans midObj,
        afterPers.trans midPers, Nat.le_trans midRc afterRc⟩

/-- Consuming a closure application preserves `nextLocation` and every live
heap cell at locations other than the consumed closure, keeping its object,
liveness, and persistence intact while never decreasing its reference count. -/
theorem closureTake_frame
    {before after : RuntimeState} {location : Location}
    {fn : Name} {arity : Nat} {captures : Array Value}
    (taken : Fir.LeanIR.Impure.takeClosureApplication before location =
      .ok (after, fn, arity, captures)) :
    after.nextLocation = before.nextLocation ∧
    (∀ loc cell,
      loc ≠ location →
      findCell? before.heap loc = some cell →
      cell.live = true →
      ∃ cell',
        findCell? after.heap loc = some cell' ∧
        cell'.live = true ∧
        cell'.object = cell.object ∧
        cell'.persistent = cell.persistent ∧
        cell.rc ≤ cell'.rc) := by
  unfold Fir.LeanIR.Impure.takeClosureApplication getLiveCell at taken
  cases hit : findCell? before.heap location with
  | none =>
    simp [hit, Bind.bind, Except.bind] at taken
  | some closureCell =>
    cases hLive : closureCell.live with
    | false =>
      simp [hit, hLive, Bind.bind, Except.bind] at taken
    | true =>
      cases hObj : closureCell.object with
      | ctor _ | boxed _ _ | string _ | natural _ | integer _ | byteArray _ | array _ _ | «opaque» _ =>
        simp [hit, hLive, hObj, Bind.bind, Except.bind, throw, throwThe, MonadExceptOf.throw] at taken
      | closure function arity' fixed =>
        simp only [hit, hLive, hObj, ↓reduceIte, Bind.bind, Except.bind] at taken
        cases hPers : closureCell.persistent with
        | true =>
          simp only [hPers, ↓reduceIte, pure, Except.pure] at taken
          cases Except.ok.inj taken
          exact ⟨rfl, fun _ cell _ found live => ⟨cell, found, live, rfl, rfl, Nat.le_refl _⟩⟩
        | false =>
          simp only [hPers, Bool.false_eq_true, ↓reduceIte] at taken
          by_cases hZero : closureCell.rc = 0
          · simp [hZero, throw, throwThe, MonadExceptOf.throw] at taken
          · simp only [hZero, ↓reduceIte] at taken
            by_cases hOne : closureCell.rc = 1
            · simp only [hOne, ↓reduceIte] at taken
              obtain ⟨result, setEq, _, frameEq, _, nextLocEq, _⟩ :=
                Fir.LeanIR.Impure.setCell_spec_of_find before location closureCell
                  { closureCell with rc := 0, live := false } hit
              have setEq' :
                  setCell before location
                    { object := .closure function arity' fixed, rc := 0, persistent := false, live := false } =
                      .ok result := by
                simpa only [hObj, hPers] using setEq
              rw [setEq'] at taken
              simp only [pure, Except.pure] at taken
              cases Except.ok.inj taken
              refine ⟨nextLocEq, ?_⟩
              intro loc cell hNe found live
              exact ⟨cell, (frameEq loc hNe).trans found, live, rfl, rfl, Nat.le_refl _⟩
            · simp only [hOne, ↓reduceIte] at taken
              obtain ⟨mid, setEq, _, frameEq, _, nextLocEq, _⟩ :=
                Fir.LeanIR.Impure.setCell_spec_of_find before location closureCell
                  { closureCell with rc := closureCell.rc - 1 } hit
              have setEq' :
                  setCell before location
                    { object := .closure function arity' fixed,
                      rc := closureCell.rc - 1,
                      persistent := false,
                      live := true } = .ok mid := by
                simpa only [hObj, hPers, hLive] using setEq
              simp only [setEq'] at taken
              cases hFold : fixed.foldlM (init := mid) retainOwnedValue with
              | error _ =>
                simp [hFold] at taken
              | ok final =>
                simp only [hFold, pure, Except.pure] at taken
                cases Except.ok.inj taken
                rw [← Array.foldlM_toList] at hFold
                obtain ⟨foldNextLoc, foldCells⟩ := foldlM_retainOwnedValue_frame hFold
                refine ⟨foldNextLoc.trans nextLocEq, ?_⟩
                intro loc cell hNe found live
                have midFound : findCell? mid.heap loc = some cell :=
                  (frameEq loc hNe).trans found
                obtain ⟨cell', afterFound, afterLive, afterObj, afterPers, afterRc⟩ :=
                  foldCells loc cell midFound
                exact ⟨cell', afterFound, afterLive.trans live, afterObj, afterPers, afterRc⟩

end FirBlueprint.Targets.UnifiedFragment.ReuseClosureExtension
