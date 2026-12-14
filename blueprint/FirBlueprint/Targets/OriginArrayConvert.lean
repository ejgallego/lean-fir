import FirBlueprint.Targets.OriginHandler
import Fir.Validation.LCNF
import Batteries.Tactic.OpenPrivate

open Lean Lean.Compiler Fir.LeanIR.Impure
open private Fir.Validation.Lcnf.arrayMkExternal
  Fir.Validation.Lcnf.arrayToListExternal from Fir.Validation.LCNF

namespace FirBlueprint.Targets.UnifiedFragment.ReuseClosureExtension

private theorem foldrM_pair_safe {α β : Type} {rule : ClosureRule} {xs : List α}
    {f : α → RuntimeState × β → Except RuntimeFault (RuntimeState × β)}
    {rt after : RuntimeState} {init res : β}
    (valid : ClosureHeap rule rt.heap)
    (each : ∀ {s t : RuntimeState} x b b', ClosureHeap rule s.heap →
      f x (s, b) = .ok (t, b') → ClosureHeap rule t.heap)
    (ok : xs.foldrM f (rt, init) = .ok (after, res)) :
    ClosureHeap rule after.heap := by
  induction xs generalizing after res with
  | nil =>
    cases ok
    exact valid
  | cons x xs ih =>
    rw [List.foldrM_cons] at ok
    cases hTail : xs.foldrM f (rt, init) with
    | error _ =>
      rw [hTail] at ok
      cases ok
    | ok pair =>
      obtain ⟨mid, midVal⟩ := pair
      rw [hTail] at ok
      exact each x midVal res (ih hTail) ok

theorem arrayMkExternal_preserves :
    PreservesClosures Fir.Validation.Lcnf.arrayMkExternal := by
  intro rule req rt response valid ok
  unfold Fir.Validation.Lcnf.arrayMkExternal at ok
  simp only [Bind.bind, Except.bind, Pure.pure, Except.pure,
    throw, MonadExcept.throw, throwThe, MonadExceptOf.throw] at ok
  split at ok
  · split at ok
    · split at ok
      · cases ok
      · rename_i elements hList
        split at ok
        · cases ok
        · rename_i mid1 hFold
          have hMid1 : ClosureHeap rule mid1.heap := valid.retainAll hFold
          split at ok
          · cases ok
          · rename_i mid2 hDec
            have hMid2 : ClosureHeap rule mid2.heap := hMid1.decValueOnceSafe hDec
            cases ok
            exact hMid2.alloc (.array elements elements.size) false (fun _ _ _ h => nomatch h)
    · cases ok
  · cases ok

theorem arrayToListExternal_preserves :
    PreservesClosures Fir.Validation.Lcnf.arrayToListExternal := by
  intro rule req rt response valid ok
  unfold Fir.Validation.Lcnf.arrayToListExternal at ok
  simp only [Bind.bind, Except.bind, Pure.pure, Except.pure,
    throw, MonadExcept.throw, throwThe, MonadExceptOf.throw] at ok
  split at ok
  · split at ok
    · split at ok
      · cases ok
      · rename_i arrCell hArr
        split at ok
        · cases ok
        · rename_i pair hFold
          obtain ⟨mid1, list⟩ := pair
          rw [← Array.foldrM_toList] at hFold
          have hMid1 : ClosureHeap rule mid1.heap :=
            foldrM_pair_safe valid (fun element _ _ hs hStep => by
              split at hStep
              · cases hStep
              · rename_i midRet hRet
                cases hStep
                exact (hs.retainSafe hRet).alloc (.ctor _) false (fun _ _ _ h => nomatch h)) hFold
          split at ok
          · cases ok
          · rename_i mid2 hDec
            have hMid2 : ClosureHeap rule mid2.heap := hMid1.decValueOnceSafe hDec
            cases ok
            exact hMid2
    · cases ok
  · cases ok

end FirBlueprint.Targets.UnifiedFragment.ReuseClosureExtension
