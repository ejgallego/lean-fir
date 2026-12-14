import FirBlueprint.Targets.OriginHandler
import Fir.Validation.LCNF
import Batteries.Tactic.OpenPrivate

open Lean Lean.Compiler Fir.LeanIR.Impure Fir.Validation.Lcnf

open private
  stringToNatExternal
  stringCharToNatExternal
  stringNatToNatExternal
  stringBinaryUInt8External
  stringExtractExternal
  from Fir.Validation.LCNF

namespace FirBlueprint.Targets.UnifiedFragment.ReuseClosureExtension

theorem stringToNatExternal_preserves (op : String → Nat) :
    PreservesClosures (stringToNatExternal op) := by
  intro rule req rt response valid ok
  simp only [stringToNatExternal, Bind.bind, Except.bind, Pure.pure, Except.pure,
    MonadExcept.throw, MonadExceptOf.throw, throw, throwThe] at ok
  split at ok
  · split at ok
    · contradiction
    · cases ok
      exact valid.literalSafe _
  · contradiction

theorem stringCharToNatExternal_preserves (op : String → Char → Nat) :
    PreservesClosures (stringCharToNatExternal op) := by
  intro rule req rt response valid ok
  simp only [stringCharToNatExternal, Bind.bind, Except.bind, Pure.pure, Except.pure,
    MonadExcept.throw, MonadExceptOf.throw, throw, throwThe] at ok
  split at ok
  · split at ok
    · contradiction
    · split at ok
      · contradiction
      · cases ok
        exact valid.literalSafe _
  · contradiction

theorem stringNatToNatExternal_preserves (op : String → Nat → Nat) :
    PreservesClosures (stringNatToNatExternal op) := by
  intro rule req rt response valid ok
  simp only [stringNatToNatExternal, Bind.bind, Except.bind, Pure.pure, Except.pure,
    MonadExcept.throw, MonadExceptOf.throw, throw, throwThe] at ok
  split at ok
  · split at ok
    · contradiction
    · split at ok
      · contradiction
      · cases ok
        exact valid.literalSafe _
  · contradiction

theorem stringBinaryUInt8External_preserves (op : String → String → UInt8) :
    PreservesClosures (stringBinaryUInt8External op) := by
  intro rule req rt response valid ok
  simp only [stringBinaryUInt8External, Bind.bind, Except.bind, Pure.pure, Except.pure,
    MonadExcept.throw, MonadExceptOf.throw, throw, throwThe] at ok
  split at ok
  · split at ok
    · contradiction
    · split at ok
      · contradiction
      · cases ok
        exact valid
  · contradiction

theorem stringExtractExternal_preserves :
    PreservesClosures stringExtractExternal := by
  intro rule req rt response valid ok
  simp only [stringExtractExternal, Bind.bind, Except.bind, Pure.pure, Except.pure,
    MonadExcept.throw, MonadExceptOf.throw, throw, throwThe] at ok
  split at ok
  · split at ok
    · contradiction
    · split at ok
      · contradiction
      · split at ok
        · contradiction
        · cases ok
          exact valid.alloc _ false (fun _ _ _ h => nomatch h)
  · contradiction

end FirBlueprint.Targets.UnifiedFragment.ReuseClosureExtension
