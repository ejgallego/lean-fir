import FirBlueprint.Targets.OriginHandler
import Fir.Validation.LCNF
import Batteries.Tactic.OpenPrivate

open Lean Lean.Compiler Fir.LeanIR.Impure

open private
  encodeIntValue
  intOfNatExternal
  intNegExternal
  intToNatExternal
  intBinaryExternal
  intNatBinaryExternal
  intDecisionExternal
  from Fir.Validation.LCNF

namespace FirBlueprint.Targets.UnifiedFragment.ReuseClosureExtension

theorem encodeIntValue_preserves {rule : ClosureRule} {rt : RuntimeState}
    (valid : ClosureHeap rule rt.heap) (value : Int) :
    ClosureHeap rule (encodeIntValue rt value).1.heap := by
  unfold encodeIntValue
  split
  · exact valid
  · exact valid.alloc (.integer value) false (fun _ _ _ h => nomatch h)

theorem intOfNatExternal_preserves : PreservesClosures intOfNatExternal := by
  intro rule req rt response valid ok
  unfold intOfNatExternal at ok
  simp only [Bind.bind, Except.bind, Pure.pure, Except.pure, throw, MonadExcept.throw,
    throwThe, MonadExceptOf.throw] at ok
  split at ok
  · split at ok
    · contradiction
    · cases ok
      exact encodeIntValue_preserves valid _
  · contradiction

theorem intNegExternal_preserves : PreservesClosures intNegExternal := by
  intro rule req rt response valid ok
  unfold intNegExternal at ok
  simp only [Bind.bind, Except.bind, Pure.pure, Except.pure, throw, MonadExcept.throw,
    throwThe, MonadExceptOf.throw] at ok
  split at ok
  · split at ok
    · contradiction
    · cases ok
      exact encodeIntValue_preserves valid _
  · contradiction

theorem intToNatExternal_preserves (op : Int → Nat) :
    PreservesClosures (intToNatExternal op) := by
  intro rule req rt response valid ok
  unfold intToNatExternal at ok
  simp only [Bind.bind, Except.bind, Pure.pure, Except.pure, throw, MonadExcept.throw,
    throwThe, MonadExceptOf.throw] at ok
  split at ok
  · split at ok
    · contradiction
    · cases ok
      exact valid.literalSafe _
  · contradiction

theorem intBinaryExternal_preserves (op : Int → Int → Int) :
    PreservesClosures (intBinaryExternal op) := by
  intro rule req rt response valid ok
  unfold intBinaryExternal at ok
  simp only [Bind.bind, Except.bind, Pure.pure, Except.pure, throw, MonadExcept.throw,
    throwThe, MonadExceptOf.throw] at ok
  split at ok
  · split at ok
    · contradiction
    · split at ok
      · contradiction
      · cases ok
        exact encodeIntValue_preserves valid _
  · contradiction

theorem intNatBinaryExternal_preserves (op : Int → Nat → Int) :
    PreservesClosures (intNatBinaryExternal op) := by
  intro rule req rt response valid ok
  unfold intNatBinaryExternal at ok
  simp only [Bind.bind, Except.bind, Pure.pure, Except.pure, throw, MonadExcept.throw,
    throwThe, MonadExceptOf.throw] at ok
  split at ok
  · split at ok
    · contradiction
    · split at ok
      · contradiction
      · cases ok
        exact encodeIntValue_preserves valid _
  · contradiction

theorem intDecisionExternal_preserves (op : Int → Int → Bool) :
    PreservesClosures (intDecisionExternal op) := by
  intro rule req rt response valid ok
  unfold intDecisionExternal at ok
  simp only [Bind.bind, Except.bind, Pure.pure, Except.pure, throw, MonadExcept.throw,
    throwThe, MonadExceptOf.throw] at ok
  split at ok
  · split at ok
    · contradiction
    · split at ok
      · contradiction
      · cases ok
        exact valid
  · contradiction

end FirBlueprint.Targets.UnifiedFragment.ReuseClosureExtension
