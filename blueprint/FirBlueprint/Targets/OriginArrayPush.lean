import FirBlueprint.Targets.OriginHandler
import Fir.Validation.LCNF
import Batteries.Tactic.OpenPrivate

open Fir.LeanIR.Impure
open private arrayPushExternal from Fir.Validation.LCNF

namespace FirBlueprint.Targets.UnifiedFragment.ReuseClosureExtension

/-- `Array.push` preserves every property of live closure payloads across
in-place writes, resizing (marking the old cell dead and allocating a new
array), and shared or persistent copy paths. -/
theorem arrayPushExternal_preserves : PreservesClosures arrayPushExternal := by
  intro rule req rt response valid ok
  unfold arrayPushExternal at ok
  simp only [Bind.bind, Except.bind, Pure.pure, Except.pure,
    throw, throwThe, MonadExceptOf.throw] at ok
  match hArgs : req.args.toList with
  | [typeArg, _, value] =>
    simp only [hArgs] at ok
    cases hErased : (typeArg == .erased) with
    | false =>
      simp only [hErased, Bool.false_eq_true, ↓reduceIte] at ok
      cases ok
    | true =>
      simp only [hErased, ↓reduceIte] at ok
      split at ok
      · cases ok
      · rename_i res _
        rcases res with ⟨location, cell, elements, capacity⟩
        dsimp only at ok
        cases hUnique : (!cell.persistent && cell.rc == 1) with
        | true =>
          simp only [hUnique, ↓reduceIte] at ok
          by_cases hCap : elements.size < capacity
          · simp only [hCap, ↓reduceIte] at ok
            cases hSet : setCell rt location
                { cell with object := .array (elements.push value) capacity } with
            | error _ =>
              simp only [hSet] at ok
              cases ok
            | ok mid =>
              simp only [hSet] at ok
              cases ok
              exact valid.setNonClosure hSet fun _ _ _ _ payload => nomatch payload
          · simp only [hCap, ↓reduceIte] at ok
            cases hSet : setCell rt location { cell with rc := 0, live := false } with
            | error _ =>
              simp only [hSet] at ok
              cases ok
            | ok mid =>
              simp only [hSet] at ok
              cases ok
              have hMid : ClosureHeap rule mid.heap :=
                valid.setNonClosure hSet fun _ _ _ live _ => by cases live
              exact hMid.alloc _ false fun _ _ _ payload => nomatch payload
        | false =>
          simp only [hUnique, Bool.false_eq_true, ↓reduceIte] at ok
          cases hRetain : elements.foldlM (init := rt)
              (fun runtime element => retainOwnedValue runtime element) with
          | error _ =>
            simp only [hRetain] at ok
            cases ok
          | ok mid1 =>
            simp only [hRetain] at ok
            have hMid1 : ClosureHeap rule mid1.heap := valid.retainAll hRetain
            cases hPers : cell.persistent with
            | true =>
              simp only [hPers, ↓reduceIte] at ok
              cases ok
              exact hMid1.alloc _ false fun _ _ _ payload => nomatch payload
            | false =>
              simp only [hPers, Bool.false_eq_true, ↓reduceIte] at ok
              cases hDec : decLocation mid1 location with
              | error _ =>
                simp only [hDec] at ok
                cases ok
              | ok mid2 =>
                simp only [hDec] at ok
                cases ok
                exact (hMid1.decLocationSafe hDec).alloc _ false fun _ _ _ payload => nomatch payload
  | [] | [_] | [_, _] | _ :: _ :: _ :: _ :: _ =>
    simp only [hArgs] at ok
    cases ok

end FirBlueprint.Targets.UnifiedFragment.ReuseClosureExtension
