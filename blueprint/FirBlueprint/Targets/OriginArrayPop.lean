import FirBlueprint.Targets.OriginHandler
import Fir.Validation.LCNF
import Batteries.Tactic.OpenPrivate

open Fir.LeanIR.Impure
open private arrayPopExternal from Fir.Validation.LCNF

namespace FirBlueprint.Targets.UnifiedFragment.ReuseClosureExtension

theorem arrayPopExternal_preserves : PreservesClosures arrayPopExternal := by
  intro rule req rt response valid ok
  unfold arrayPopExternal at ok
  simp only [Bind.bind, Except.bind, Pure.pure, Except.pure, throw, MonadExcept.throw,
    throwThe, MonadExceptOf.throw] at ok
  cases hArgs : req.args.toList with
  | nil =>
    simp [hArgs] at ok
  | cons typeArg rest =>
    cases rest with
    | nil =>
      simp [hArgs] at ok
    | cons array rest' =>
      cases rest' with
      | cons _ _ =>
        simp [hArgs] at ok
      | nil =>
        simp only [hArgs] at ok
        split at ok
        · split at ok
          · contradiction
          · rename_i res hArr
            rcases res with ⟨loc, cell, elements, capacity⟩
            dsimp only at ok
            split at ok
            · split at ok
              · rename_i removed hBack
                split at ok
                · contradiction
                · rename_i mid hSet
                  have hMid : ClosureHeap rule mid.heap :=
                    valid.setNonClosure hSet (fun _ _ _ _ h => nomatch h)
                  split at ok
                  · contradiction
                  · rename_i after hDec
                    cases ok
                    exact hMid.decValueOnceSafe hDec
              · cases ok
                exact valid
            · split at ok
              · contradiction
              · rename_i mid1 hFold
                have hMid1 : ClosureHeap rule mid1.heap := valid.retainAll hFold
                split at ok
                · cases ok
                  exact hMid1.alloc (.array elements.pop capacity) false
                    (fun _ _ _ h => nomatch h)
                · split at ok
                  · contradiction
                  · rename_i mid2 hDec
                    cases ok
                    exact (hMid1.decLocationSafe hDec).alloc (.array elements.pop capacity) false
                      (fun _ _ _ h => nomatch h)
        · contradiction

end FirBlueprint.Targets.UnifiedFragment.ReuseClosureExtension
