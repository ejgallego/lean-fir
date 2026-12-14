import Fir.LeanIR.Runtime

open Lean Fir.LeanIR.Impure

namespace FirBlueprint.Targets.UnifiedFragment.ReuseClosureExtension

private theorem getLiveCell_ok {rt : RuntimeState} {loc : Location} {cell : HeapCell}
    (h : getLiveCell rt loc = .ok cell) :
    findCell? rt.heap loc = some cell ∧ cell.live = true := by
  unfold getLiveCell at h
  cases hFind : findCell? rt.heap loc with
  | none => simp [hFind] at h
  | some c =>
      rw [hFind] at h
      cases hLive : c.live with
      | false => simp [hLive] at h
      | true =>
          simp only [hLive, ↓reduceIte] at h
          cases h
          exact ⟨rfl, hLive⟩

/-- Successful `takeClosureApplication` locates a live closure cell and splits
into the three disjoint ownership-consumption cases: persistent (no-op),
unique (cell freed in place), or shared (reference count decremented and fixed
arguments retained). -/
theorem takeClosure_cases
    {rt after : RuntimeState} {loc : Location}
    {fn : Name} {arity : Nat} {fixed : Array Value}
    (ok : takeClosureApplication rt loc = .ok (after, fn, arity, fixed)) :
    ∃ cell,
      findCell? rt.heap loc = some cell ∧
      cell.live = true ∧
      cell.object = .closure fn arity fixed ∧
      ((cell.persistent = true ∧ after = rt) ∨
       (cell.persistent = false ∧ cell.rc = 1 ∧
         setCell rt loc { cell with rc := 0, live := false } = .ok after) ∨
       (cell.persistent = false ∧ 1 < cell.rc ∧
         ∃ middle,
           setCell rt loc { cell with rc := cell.rc - 1 } = .ok middle ∧
           fixed.foldlM (init := middle) retainOwnedValue = .ok after)) := by
  unfold takeClosureApplication at ok
  cases hCell : getLiveCell rt loc with
  | error _ =>
      simp [hCell, Bind.bind, Except.bind] at ok
  | ok cell =>
      obtain ⟨found, live⟩ := getLiveCell_ok hCell
      simp only [hCell, Bind.bind, Except.bind] at ok
      cases cell with
      | mk obj rc pers isLive =>
          cases obj with
          | closure fn' arity' fixed' =>
              cases pers with
              | true =>
                  simp only [↓reduceIte, Pure.pure, Except.pure] at ok
                  cases ok
                  exact ⟨_, found, live, rfl, Or.inl ⟨rfl, rfl⟩⟩
              | false =>
                  simp only [Bool.false_eq_true, ↓reduceIte] at ok
                  by_cases hZero : rc = 0
                  · simp only [hZero, ↓reduceIte, throw, MonadExcept.throw,
                      throwThe, MonadExceptOf.throw] at ok
                    cases ok
                  · simp only [hZero, ↓reduceIte] at ok
                    by_cases hOne : rc = 1
                    · simp only [hOne, ↓reduceIte] at ok
                      cases hSet : setCell rt loc
                          { object := .closure fn' arity' fixed', rc := 0, persistent := false, live := false } with
                      | error _ =>
                          simp [hSet] at ok
                      | ok mid =>
                          simp only [hSet, Pure.pure, Except.pure] at ok
                          cases ok
                          exact ⟨_, found, live, rfl, Or.inr (Or.inl ⟨rfl, hOne, hSet⟩)⟩
                    · simp only [hOne, ↓reduceIte] at ok
                      cases hSet : setCell rt loc
                          { object := .closure fn' arity' fixed', rc := rc - 1, persistent := false, live := isLive } with
                      | error _ =>
                          simp [hSet] at ok
                      | ok mid =>
                          simp only [hSet] at ok
                          cases hFold : fixed'.foldlM (init := mid) retainOwnedValue with
                          | error _ =>
                              simp [hFold] at ok
                          | ok final =>
                              simp only [hFold, Pure.pure, Except.pure] at ok
                              cases ok
                              exact ⟨_, found, live, rfl,
                                Or.inr (Or.inr ⟨rfl, show 1 < rc by omega, mid, hSet, hFold⟩)⟩
          | _ =>
              simp [throw, MonadExcept.throw, throwThe, MonadExceptOf.throw] at ok

/-- Inversion of successful `takeClosureApplication`: the target location holds
a live closure cell whose reference count is positive unless persistent. -/
theorem takeClosure_invert
    {rt after : RuntimeState} {loc : Location}
    {fn : Name} {arity : Nat} {fixed : Array Value}
    (ok : takeClosureApplication rt loc = .ok (after, fn, arity, fixed)) :
    ∃ cell,
      findCell? rt.heap loc = some cell ∧
      cell.live = true ∧
      cell.object = .closure fn arity fixed ∧
      (0 < cell.rc ∨ cell.persistent = true) := by
  obtain ⟨cell, found, live, hObj, hCases⟩ := takeClosure_cases ok
  refine ⟨cell, found, live, hObj, ?_⟩
  rcases hCases with ⟨hPers, _⟩ | ⟨_, hRc, _⟩ | ⟨_, hRc, _⟩
  · exact Or.inr hPers
  · exact Or.inl (by omega)
  · exact Or.inl (by omega)

end FirBlueprint.Targets.UnifiedFragment.ReuseClosureExtension
