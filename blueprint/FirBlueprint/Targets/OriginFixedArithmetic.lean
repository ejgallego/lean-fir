import FirBlueprint.Targets.OriginHandler
import Fir.Validation.LCNF
import Batteries.Tactic.OpenPrivate

open Lean Lean.Compiler Fir.LeanIR.Impure
open private
  FixedWidthValueCodec
  fixedWidthBinaryExternal
  fixedWidthUnaryExternal
  fixedWidthDecisionExternal
  fixedWidthConversionExternal
  from Fir.Validation.LCNF

namespace FirBlueprint.Targets.UnifiedFragment.ReuseClosureExtension

theorem fixedWidthBinaryExternal_preserves {α : Type}
    (codec : FixedWidthValueCodec α) (op : α → α → α) :
    PreservesClosures (fixedWidthBinaryExternal codec op) := by
  intro rule req rt response valid ok
  unfold fixedWidthBinaryExternal at ok
  simp only [Bind.bind, Except.bind, pure, Except.pure, throw, throwThe, MonadExceptOf.throw] at ok
  split at ok
  · split at ok
    · cases ok
    · split at ok
      · cases ok
      · cases ok
        exact valid
  · cases ok

theorem fixedWidthUnaryExternal_preserves {α : Type}
    (codec : FixedWidthValueCodec α) (op : α → α) :
    PreservesClosures (fixedWidthUnaryExternal codec op) := by
  intro rule req rt response valid ok
  unfold fixedWidthUnaryExternal at ok
  simp only [Bind.bind, Except.bind, pure, Except.pure, throw, throwThe, MonadExceptOf.throw] at ok
  split at ok
  · split at ok
    · cases ok
    · cases ok
      exact valid
  · cases ok

theorem fixedWidthDecisionExternal_preserves {α : Type}
    (codec : FixedWidthValueCodec α) (op : α → α → Bool) :
    PreservesClosures (fixedWidthDecisionExternal codec op) := by
  intro rule req rt response valid ok
  unfold fixedWidthDecisionExternal at ok
  simp only [Bind.bind, Except.bind, pure, Except.pure, throw, throwThe, MonadExceptOf.throw] at ok
  split at ok
  · split at ok
    · cases ok
    · split at ok
      · cases ok
      · cases ok
        exact valid
  · cases ok

theorem fixedWidthConversionExternal_preserves {α β : Type}
    (sourceCodec : FixedWidthValueCodec α) (targetCodec : FixedWidthValueCodec β)
    (op : α → β) :
    PreservesClosures (fixedWidthConversionExternal sourceCodec targetCodec op) := by
  intro rule req rt response valid ok
  unfold fixedWidthConversionExternal at ok
  simp only [Bind.bind, Except.bind, pure, Except.pure, throw, throwThe, MonadExceptOf.throw] at ok
  split at ok
  · split at ok
    · cases ok
    · cases ok
      exact valid
  · cases ok

end FirBlueprint.Targets.UnifiedFragment.ReuseClosureExtension
