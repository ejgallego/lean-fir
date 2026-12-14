import FirBlueprint.Targets.OriginHandler
import Fir.Validation.LCNF
import Batteries.Tactic.OpenPrivate

open Fir.LeanIR.Impure

open private byteArraySizeExternal byteArrayGetExternal byteArraySetExternal from Fir.Validation.LCNF

namespace FirBlueprint.Targets.UnifiedFragment.ReuseClosureExtension

theorem byteArraySizeExternal_preserves :
    PreservesClosures byteArraySizeExternal := by
  intro rule req rt response valid ok
  unfold byteArraySizeExternal at ok
  simp only [Bind.bind, Except.bind, Pure.pure, Except.pure, throw, throwThe,
    MonadExceptOf.throw] at ok
  match hArgs : req.args.toList with
  | [value] =>
    simp only [hArgs] at ok
    split at ok
    · cases ok
    · rename_i bytes _
      cases ok
      exact valid.literalSafe (.nat bytes.size)
  | [] | _ :: _ :: _ =>
    simp only [hArgs] at ok
    cases ok

theorem byteArrayGetExternal_preserves :
    PreservesClosures byteArrayGetExternal := by
  intro rule req rt response valid ok
  unfold byteArrayGetExternal at ok
  simp only [Bind.bind, Except.bind, Pure.pure, Except.pure, throw, throwThe,
    MonadExceptOf.throw] at ok
  match hArgs : req.args.toList with
  | [value, index] =>
    simp only [hArgs] at ok
    split at ok
    · cases ok
    · split at ok
      · cases ok
      · cases ok
        exact valid
  | [] | [_] | _ :: _ :: _ :: _ =>
    simp only [hArgs] at ok
    cases ok

theorem byteArraySetExternal_preserves :
    PreservesClosures byteArraySetExternal := by
  intro rule req rt response valid ok
  unfold byteArraySetExternal at ok
  simp only [Bind.bind, Except.bind, Pure.pure, Except.pure, throw, throwThe,
    MonadExceptOf.throw] at ok
  match hArgs : req.args.toList with
  | [array, indexVal, byteVal] =>
    simp only [hArgs] at ok
    split at ok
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
              · rename_i after hSet
                cases ok
                exact valid.setNonClosure hSet (fun _ _ _ _ eq => nomatch eq)
            · split at ok
              · cases ok
                exact valid.alloc (.byteArray _) false (fun _ _ _ eq => nomatch eq)
              · split at ok
                · cases ok
                · rename_i mid hDec
                  cases ok
                  exact (valid.decLocationSafe hDec).alloc (.byteArray _) false
                    (fun _ _ _ eq => nomatch eq)
  | [] | [_] | [_, _] | _ :: _ :: _ :: _ :: _ =>
    simp only [hArgs] at ok
    cases ok

end FirBlueprint.Targets.UnifiedFragment.ReuseClosureExtension
