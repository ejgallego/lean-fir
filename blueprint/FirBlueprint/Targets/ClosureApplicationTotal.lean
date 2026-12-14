import Fir.LeanIR.Runtime

open Lean Fir.LeanIR.Impure

namespace FirBlueprint.Targets.UnifiedFragment.ReuseClosureExtension

/-- Retaining a single value succeeds whenever any referenced heap cell is live,
and preserves liveness of every live heap cell (including the retained cell itself). -/
theorem retainOwnedValue_exists
    {rt : RuntimeState} {value : Value}
    (liveValue : ∀ l, value = .object (.heap l) →
      ∃ c, findCell? rt.heap l = some c ∧ c.live = true) :
    ∃ next,
      retainOwnedValue rt value = .ok next ∧
      (∀ l c, findCell? rt.heap l = some c → c.live = true →
        ∃ c', findCell? next.heap l = some c' ∧ c'.live = true) := by
  cases value with
  | object ref =>
    cases ref with
    | tagged _ =>
      exact ⟨rt, rfl, fun _ c hf hl => ⟨c, hf, hl⟩⟩
    | heap loc =>
      obtain ⟨cell, found, live⟩ := liveValue loc rfl
      cases hPers : cell.persistent with
      | true =>
        refine ⟨rt, ?_, fun _ c hf hl => ⟨c, hf, hl⟩⟩
        simp only [retainOwnedValue, incLocation, getLiveCell, found, live, hPers, ↓reduceIte,
          Bind.bind, Except.bind, pure, Except.pure]
      | false =>
        obtain ⟨next, setOk, atLoc, frame, _⟩ :=
          setCell_spec_of_find rt loc cell { cell with rc := cell.rc + 1 } found
        refine ⟨next, ?_, ?_⟩
        · simp only [retainOwnedValue, incLocation, getLiveCell, found, live, hPers,
            Bool.false_eq_true, ↓reduceIte, Bind.bind, Except.bind]
          simpa only [hPers, live] using setOk
        · intro l c hf hl
          by_cases hEq : l = loc
          · subst hEq
            exact ⟨{ cell with rc := cell.rc + 1 }, atLoc, live⟩
          · exact ⟨c, (frame l hEq).trans hf, hl⟩
  | usize _ =>
    exact ⟨rt, rfl, fun _ c hf hl => ⟨c, hf, hl⟩⟩
  | scalar _ =>
    exact ⟨rt, rfl, fun _ c hf hl => ⟨c, hf, hl⟩⟩
  | erased =>
    exact ⟨rt, rfl, fun _ c hf hl => ⟨c, hf, hl⟩⟩
  | reuseToken _ =>
    exact ⟨rt, rfl, fun _ c hf hl => ⟨c, hf, hl⟩⟩

/-- Folding `retainOwnedValue` over a list of values succeeds whenever every
heap reference in the list initially points to a live cell, even when locations
alias across entries. Every initially live cell remains live afterward. -/
theorem foldlM_retainOwnedValue_exists
    {values : List Value} {rt : RuntimeState}
    (allLive : ∀ l, Value.object (.heap l) ∈ values →
      ∃ c, findCell? rt.heap l = some c ∧ c.live = true) :
    ∃ after,
      values.foldlM retainOwnedValue rt = .ok after ∧
      (∀ l c, findCell? rt.heap l = some c → c.live = true →
        ∃ c', findCell? after.heap l = some c' ∧ c'.live = true) := by
  induction values generalizing rt with
  | nil =>
    exact ⟨rt, rfl, fun _ c hf hl => ⟨c, hf, hl⟩⟩
  | cons val rest ih =>
    have headLive : ∀ l, val = .object (.heap l) →
        ∃ c, findCell? rt.heap l = some c ∧ c.live = true := by
      intro l hEq
      subst hEq
      exact allLive l (List.mem_cons_self ..)
    obtain ⟨middle, stepOk, pres1⟩ := retainOwnedValue_exists headLive
    have tailLive : ∀ l, Value.object (.heap l) ∈ rest →
        ∃ c, findCell? middle.heap l = some c ∧ c.live = true := by
      intro l hMem
      obtain ⟨c, hf, hl⟩ := allLive l (List.mem_cons_of_mem val hMem)
      exact pres1 l c hf hl
    obtain ⟨after, foldOk, pres2⟩ := ih tailLive
    refine ⟨after, ?_, ?_⟩
    · simp only [List.foldlM_cons, stepOk, Bind.bind, Except.bind, foldOk]
    · intro l c hf hl
      obtain ⟨c', hf', hl'⟩ := pres1 l c hf hl
      exact pres2 l c' hf' hl'

/-- Totality of semantic closure consumption: consuming a live semantic heap
closure with positive reference count (or persistent flag) and live heap-valued
captures always succeeds across the persistent, exclusive, and shared paths
(including self-aliasing and duplicate-capture aliasing). -/
theorem takeClosureApplication_exists
    {rt : RuntimeState} {loc : Location} {cell : HeapCell}
    {function : Name} {arity : Nat} {captures : Array Value}
    (found : findCell? rt.heap loc = some cell)
    (live : cell.live = true)
    (objectEq : cell.object = .closure function arity captures)
    (rcOrPersistent : 0 < cell.rc ∨ cell.persistent = true)
    (capturesLive : ∀ l, Value.object (.heap l) ∈ captures.toList →
      ∃ c, findCell? rt.heap l = some c ∧ c.live = true) :
    ∃ after,
      Fir.LeanIR.Impure.takeClosureApplication rt loc =
        .ok (after, function, arity, captures) := by
  unfold Fir.LeanIR.Impure.takeClosureApplication
  have hGet : getLiveCell rt loc = .ok cell := by
    simp only [getLiveCell, found, live, ↓reduceIte]
  simp only [hGet, objectEq, Bind.bind, Except.bind]
  cases hPers : cell.persistent with
  | true =>
    refine ⟨rt, ?_⟩
    simp only [↓reduceIte, pure, Except.pure]
  | false =>
    have hPos : 0 < cell.rc := by
      cases rcOrPersistent with
      | inl h => exact h
      | inr h => rw [hPers] at h; cases h
    have hNeZero : cell.rc ≠ 0 := Nat.ne_of_gt hPos
    simp only [Bool.false_eq_true, hNeZero, ↓reduceIte]
    by_cases hOne : cell.rc = 1
    · obtain ⟨after, setOk, _⟩ :=
        setCell_spec_of_find rt loc cell { cell with rc := 0, live := false } found
      have setOk' :
          setCell rt loc { object := .closure function arity captures, rc := 0, live := false } =
            .ok after := by
        simpa only [objectEq, hPers] using setOk
      refine ⟨after, ?_⟩
      simp only [hOne, ↓reduceIte, setOk', pure, Except.pure]
    · obtain ⟨middle, setOk, atLoc, frame, _⟩ :=
        setCell_spec_of_find rt loc cell { cell with rc := cell.rc - 1 } found
      have setOk' :
          setCell rt loc
            { object := .closure function arity captures, rc := cell.rc - 1, live := cell.live } =
              .ok middle := by
        simpa only [objectEq, hPers] using setOk
      have middleCapturesLive : ∀ l, Value.object (.heap l) ∈ captures.toList →
          ∃ c, findCell? middle.heap l = some c ∧ c.live = true := by
        intro l hMem
        by_cases hEq : l = loc
        · subst hEq
          exact ⟨{ cell with rc := cell.rc - 1 }, atLoc, live⟩
        · obtain ⟨c, hf, hl⟩ := capturesLive l hMem
          exact ⟨c, (frame l hEq).trans hf, hl⟩
      obtain ⟨after, foldOk, _⟩ := foldlM_retainOwnedValue_exists middleCapturesLive
      have arrayFoldOk :
          captures.foldlM (init := middle) retainOwnedValue = .ok after := by
        rw [← Array.foldlM_toList]
        exact foldOk
      refine ⟨after, ?_⟩
      simp only [hOne, ↓reduceIte, setOk', arrayFoldOk, pure, Except.pure]

end FirBlueprint.Targets.UnifiedFragment.ReuseClosureExtension
