import FirBlueprint.Targets.OriginIntHandler
import Fir.Validation.LCNF
import Batteries.Tactic.OpenPrivate

open Lean Lean.Compiler Fir.LeanIR.Impure

open private FixedWidthValueCodec
  natToFixedWidthExternal intToFixedWidthExternal
  fixedWidthToNatExternal fixedWidthToIntExternal from Fir.Validation.LCNF

namespace FirBlueprint.Targets.UnifiedFragment.ReuseClosureExtension

theorem natToFixedWidthExternal_preserves {α : Type}
    (codec : FixedWidthValueCodec α) (op : Nat → α) :
    PreservesClosures (natToFixedWidthExternal codec op) := by
  intro rule req rt response valid ok
  unfold natToFixedWidthExternal at ok
  simp only [Bind.bind, Except.bind, Pure.pure, Except.pure] at ok
  split at ok
  · split at ok
    · contradiction
    · cases ok
      exact valid
  · contradiction

theorem intToFixedWidthExternal_preserves {α : Type}
    (codec : FixedWidthValueCodec α) (op : Int → α) :
    PreservesClosures (intToFixedWidthExternal codec op) := by
  intro rule req rt response valid ok
  unfold intToFixedWidthExternal at ok
  simp only [Bind.bind, Except.bind, Pure.pure, Except.pure] at ok
  split at ok
  · split at ok
    · contradiction
    · cases ok
      exact valid
  · contradiction

theorem fixedWidthToNatExternal_preserves {α : Type}
    (codec : FixedWidthValueCodec α) (op : α → Nat) :
    PreservesClosures (fixedWidthToNatExternal codec op) := by
  intro rule req rt response valid ok
  unfold fixedWidthToNatExternal at ok
  simp only [Bind.bind, Except.bind, Pure.pure, Except.pure] at ok
  split at ok
  · split at ok
    · contradiction
    · rename_i val _
      cases ok
      exact valid.literalSafe (.nat (op val))
  · contradiction

theorem fixedWidthToIntExternal_preserves {α : Type}
    (codec : FixedWidthValueCodec α) (op : α → Int) :
    PreservesClosures (fixedWidthToIntExternal codec op) := by
  intro rule req rt response valid ok
  unfold fixedWidthToIntExternal at ok
  simp only [Bind.bind, Except.bind, Pure.pure, Except.pure] at ok
  split at ok
  · split at ok
    · contradiction
    · rename_i val _
      cases ok
      exact encodeIntValue_preserves valid (op val)
  · contradiction

end FirBlueprint.Targets.UnifiedFragment.ReuseClosureExtension
