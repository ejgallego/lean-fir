import FirBlueprint.Targets.OriginHandler
import Fir.Validation.LCNF
import Batteries.Tactic.OpenPrivate

open Fir.LeanIR.Impure
open private Fir.Validation.Lcnf.arraySwapExternal from Fir.Validation.LCNF

namespace FirBlueprint.Targets.UnifiedFragment.ReuseClosureExtension

/-- `Array.swap` checks bounds, updates a unique array cell in place, or
retains elements, decrements a shared non-persistent cell, and allocates
a copied array cell; every successful path preserves `ClosureHeap`. -/
theorem arraySwapExternal_preserves :
    PreservesClosures Fir.Validation.Lcnf.arraySwapExternal := by
  intro rule req rt response valid ok
  unfold Fir.Validation.Lcnf.arraySwapExternal at ok
  simp only [Bind.bind, Except.bind, Pure.pure, Except.pure,
    throw, MonadExcept.throw, throwThe, MonadExceptOf.throw] at ok
  split at ok
  · split at ok
    · split at ok
      · contradiction
      · rename_i tuple _
        rcases tuple with ⟨location, cell, elements, capacity⟩
        dsimp only at ok
        split at ok
        · contradiction
        · split at ok
          · contradiction
          · split at ok
            · split at ok
              · split at ok
                · contradiction
                · rename_i rt1 hSet
                  cases ok
                  exact valid.setNonClosure hSet (fun _ _ _ _ h => nomatch h)
              · split at ok
                · contradiction
                · rename_i rt1 hRetain
                  have h1 : ClosureHeap rule rt1.heap := valid.retainAll hRetain
                  split at ok
                  · cases ok
                    exact h1.alloc _ false (fun _ _ _ h => nomatch h)
                  · split at ok
                    · contradiction
                    · rename_i rt2 hDec
                      cases ok
                      exact (h1.decLocationSafe hDec).alloc _ false (fun _ _ _ h => nomatch h)
            · contradiction
    · contradiction
  · contradiction

end FirBlueprint.Targets.UnifiedFragment.ReuseClosureExtension
