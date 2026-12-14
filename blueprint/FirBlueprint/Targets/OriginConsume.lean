import FirBlueprint.Targets.OriginRetain

open Lean Lean.Compiler Fir.LeanIR.Impure

namespace FirBlueprint.Targets.UnifiedFragment.ReuseClosureExtension

theorem ClosureHeap.takeSafe
    {rule : ClosureRule} {rt after : RuntimeState} {l : Location}
    {fn : Name} {arity : Nat} {fixed : Array Value}
    (valid : ClosureHeap rule rt.heap)
    (ok : takeClosureApplication rt l = .ok (after, fn, arity, fixed)) :
    rule fn arity fixed ∧ ClosureHeap rule after.heap := by
  unfold takeClosureApplication at ok
  cases hCell : getLiveCell rt l with
  | error _ =>
      simp [hCell, Bind.bind, Except.bind] at ok
  | ok cell =>
      obtain ⟨found, live⟩ := liveCell_lookup hCell
      simp only [hCell, Bind.bind, Except.bind] at ok
      cases cell with
      | mk obj rc pers isLive =>
          cases obj with
          | closure fn' arity' fixed' =>
              have hRule : rule fn' arity' fixed' :=
                valid l { object := .closure fn' arity' fixed', rc, persistent := pers, live := isLive }
                  fn' arity' fixed' found live rfl
              cases pers with
              | true =>
                  simp only [↓reduceIte, Pure.pure, Except.pure] at ok
                  cases ok
                  exact ⟨hRule, valid⟩
              | false =>
                  simp only [Bool.false_eq_true, ↓reduceIte] at ok
                  by_cases hZero : rc = 0
                  · simp only [hZero, ↓reduceIte, throw, MonadExcept.throw,
                      throwThe, MonadExceptOf.throw] at ok
                    cases ok
                  · simp only [hZero, ↓reduceIte] at ok
                    by_cases hOne : rc = 1
                    · simp only [hOne, ↓reduceIte] at ok
                      cases hSet : setCell rt l
                          { object := .closure fn' arity' fixed', rc := 0, persistent := false, live := false } with
                      | error _ =>
                          simp [hSet] at ok
                      | ok mid =>
                          simp only [hSet, Pure.pure, Except.pure] at ok
                          cases ok
                          exact ⟨hRule, valid.metadata hCell hSet rfl⟩
                    · simp only [hOne, ↓reduceIte] at ok
                      cases hSet : setCell rt l
                          { object := .closure fn' arity' fixed', rc := rc - 1, persistent := false, live := isLive } with
                      | error _ =>
                          simp [hSet] at ok
                      | ok mid =>
                          simp only [hSet] at ok
                          have hMid : ClosureHeap rule mid.heap :=
                            valid.metadata hCell hSet rfl
                          cases hFold : fixed'.foldlM (init := mid) retainOwnedValue with
                          | error _ =>
                              simp [hFold] at ok
                          | ok final =>
                              simp only [hFold, Pure.pure, Except.pure] at ok
                              cases ok
                              exact ⟨hRule, hMid.retainAll hFold⟩
          | _ =>
              simp [throw, MonadExcept.throw, throwThe, MonadExceptOf.throw] at ok

end FirBlueprint.Targets.UnifiedFragment.ReuseClosureExtension
