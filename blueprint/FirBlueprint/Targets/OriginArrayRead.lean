import FirBlueprint.Targets.OriginHandler
import Fir.Validation.LCNF
import Batteries.Tactic.OpenPrivate

open Lean Lean.Compiler Fir.LeanIR.Impure

open private
  Fir.Validation.Lcnf.arrayGetBangExternal
  Fir.Validation.Lcnf.arrayGetBangBorrowedExternal
  Fir.Validation.Lcnf.arrayUGetExternal
  from Fir.Validation.LCNF

namespace FirBlueprint.Targets.UnifiedFragment.ReuseClosureExtension

theorem arrayGetBangExternal_preserves :
    PreservesClosures Fir.Validation.Lcnf.arrayGetBangExternal := by
  intro rule req rt response valid ok
  unfold Fir.Validation.Lcnf.arrayGetBangExternal at ok
  simp only [Bind.bind, Except.bind, Pure.pure, Except.pure,
    throw, throwThe, MonadExceptOf.throw] at ok
  repeat' first | contradiction | split at ok
  all_goals
    cases ok
    exact valid.incSafe (by assumption)

theorem arrayGetBangBorrowedExternal_preserves :
    PreservesClosures Fir.Validation.Lcnf.arrayGetBangBorrowedExternal := by
  intro rule req rt response valid ok
  unfold Fir.Validation.Lcnf.arrayGetBangBorrowedExternal at ok
  simp only [Bind.bind, Except.bind, Pure.pure, Except.pure,
    throw, throwThe, MonadExceptOf.throw] at ok
  repeat' first | contradiction | split at ok
  all_goals
    cases ok
    exact valid

theorem arrayUGetExternal_preserves (owned : Bool) :
    PreservesClosures (Fir.Validation.Lcnf.arrayUGetExternal owned) := by
  intro rule req rt response valid ok
  unfold Fir.Validation.Lcnf.arrayUGetExternal at ok
  simp only [Bind.bind, Except.bind, Pure.pure, Except.pure,
    throw, throwThe, MonadExceptOf.throw] at ok
  repeat' first | contradiction | split at ok
  all_goals
    cases ok
    first
    | exact valid
    | exact valid.incSafe (by assumption)

end FirBlueprint.Targets.UnifiedFragment.ReuseClosureExtension
