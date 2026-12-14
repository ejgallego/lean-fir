import FirBlueprint.Targets.OriginHandler
import Fir.Validation.LCNF
import Batteries.Tactic.OpenPrivate

open private arraySizeExternal arrayUSizeExternal inhabitedUInt8External inhabitedFloatExternal
  from Fir.Validation.LCNF

namespace FirBlueprint.Targets.UnifiedFragment.ReuseClosureExtension

theorem arraySizeExternal_preserves : PreservesClosures arraySizeExternal := by
  intro _ _ _ _ valid ok
  unfold arraySizeExternal at ok
  simp only [Bind.bind, Except.bind, Pure.pure, Except.pure, throw] at ok
  repeat' first | contradiction | split at ok
  cases ok
  exact valid.literalSafe _

theorem arrayUSizeExternal_preserves : PreservesClosures arrayUSizeExternal := by
  intro _ _ _ _ valid ok
  unfold arrayUSizeExternal at ok
  simp only [Bind.bind, Except.bind, Pure.pure, Except.pure, throw] at ok
  repeat' first | contradiction | split at ok
  cases ok
  exact valid

theorem inhabitedUInt8External_preserves : PreservesClosures inhabitedUInt8External := by
  intro _ _ _ _ valid ok
  unfold inhabitedUInt8External at ok
  simp only [Bind.bind, Except.bind, Pure.pure, Except.pure, throw] at ok
  repeat' first | contradiction | split at ok
  cases ok
  exact valid

theorem inhabitedFloatExternal_preserves : PreservesClosures inhabitedFloatExternal := by
  intro _ _ _ _ valid ok
  unfold inhabitedFloatExternal at ok
  simp only [Bind.bind, Except.bind, Pure.pure, Except.pure, throw] at ok
  repeat' first | contradiction | split at ok
  cases ok
  exact valid

end FirBlueprint.Targets.UnifiedFragment.ReuseClosureExtension
