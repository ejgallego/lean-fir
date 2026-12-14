import FirBlueprint.Targets.OriginHandler
import Fir.Validation.LCNF
import Batteries.Tactic.OpenPrivate

open Lean Lean.Compiler Fir.LeanIR.Impure
open private natBinaryExternal natDecisionExternal recordEffectExternal
  recordByteArrayExternal byteArraySetExternal from Fir.Validation.LCNF

namespace FirBlueprint.Targets.UnifiedFragment.ReuseClosureExtension

theorem natBinaryExternal_preserves (op : Nat → Nat → Nat) :
    PreservesClosures (natBinaryExternal op) := by
  intro rule req rt response valid ok
  unfold natBinaryExternal at ok
  simp only [Bind.bind, Except.bind, Pure.pure, Except.pure, throw, throwThe,
    MonadExceptOf.throw] at ok
  split at ok
  · split at ok
    · cases ok
    · split at ok
      · cases ok
      · cases ok
        exact valid.literalSafe _
  · cases ok

theorem natDecisionExternal_preserves (op : Nat → Nat → Bool) :
    PreservesClosures (natDecisionExternal op) := by
  intro rule req rt response valid ok
  unfold natDecisionExternal at ok
  simp only [Bind.bind, Except.bind, Pure.pure, Except.pure, throw, throwThe,
    MonadExceptOf.throw] at ok
  split at ok
  · split at ok
    · cases ok
    · split at ok
      · cases ok
      · cases ok
        exact valid
  · cases ok

theorem recordEffectExternal_preserves :
    PreservesClosures recordEffectExternal := by
  intro rule req rt response valid ok
  unfold recordEffectExternal at ok
  simp only [Bind.bind, Except.bind, Pure.pure, Except.pure, throw, throwThe,
    MonadExceptOf.throw] at ok
  split at ok
  · split at ok
    · cases ok
    · cases ok
      exact valid.literalSafe _
  · cases ok

private theorem byteArraySet_preserves :
    PreservesClosures byteArraySetExternal := by
  intro rule req rt response valid ok
  unfold byteArraySetExternal at ok
  simp only [Bind.bind, Except.bind, Pure.pure, Except.pure, throw, throwThe,
    MonadExceptOf.throw] at ok
  split at ok
  · split at ok
    · cases ok
    · split at ok
      · cases ok
      · split at ok
        · cases ok
        · split at ok
          · cases ok
            exact valid
          · split at ok
            · split at ok
              · cases ok
              · cases ok
                exact valid.setNonClosure (by assumption) (fun _ _ _ _ h => by cases h)
            · split at ok
              · cases ok
                exact valid.alloc _ false (fun _ _ _ h => nomatch h)
              · split at ok
                · cases ok
                · cases ok
                  exact (valid.decLocationSafe (by assumption)).alloc _ false
                    (fun _ _ _ h => nomatch h)
  · cases ok

theorem recordByteArrayExternal_preserves :
    PreservesClosures recordByteArrayExternal := by
  intro rule req rt response valid ok
  unfold recordByteArrayExternal at ok
  simp only [Bind.bind, Except.bind, Pure.pure, Except.pure, throw, throwThe,
    MonadExceptOf.throw] at ok
  split at ok
  · split at ok
    · cases ok
    · split at ok
      · cases ok
      · cases ok
        dsimp only
        exact byteArraySet_preserves valid (by assumption)
  · cases ok

end FirBlueprint.Targets.UnifiedFragment.ReuseClosureExtension
