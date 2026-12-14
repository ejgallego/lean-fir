import FirBlueprint.Targets.OriginHandler
import Fir.Validation.LCNF
import Batteries.Tactic.OpenPrivate

open Fir.LeanIR.Impure
open private arrayReplicateExternal arrayEmptyWithCapacityExternal from Fir.Validation.LCNF

namespace FirBlueprint.Targets.UnifiedFragment.ReuseClosureExtension

/-- `Array.replicate` releases its count argument, releases the element on a zero
count or retains it `count - 1` times on a positive count, and allocates an
array object, so it preserves every closure-payload invariant. -/
theorem arrayReplicateExternal_preserves :
    PreservesClosures arrayReplicateExternal := by
  intro rule req rt response valid ok
  unfold arrayReplicateExternal at ok
  simp only [Bind.bind, Except.bind, Pure.pure, Except.pure, throw, throwThe,
    MonadExceptOf.throw] at ok
  cases hArgs : req.args.toList with
  | nil => simp [hArgs] at ok
  | cons typeArg rest =>
    cases rest with
    | nil => simp [hArgs] at ok
    | cons countValue rest' =>
      cases rest' with
      | nil => simp [hArgs] at ok
      | cons value rest'' =>
        cases rest'' with
        | cons _ _ => simp [hArgs] at ok
        | nil =>
          simp only [hArgs] at ok
          split at ok
          · split at ok
            · cases ok
            · rename_i count _
              cases hDec : decValueOnce rt countValue true with
              | error _ => simp [hDec] at ok
              | ok rt1 =>
                simp only [hDec] at ok
                have h1 : ClosureHeap rule rt1.heap := valid.decValueOnceSafe hDec
                by_cases hZero : (count == 0) = true
                · simp only [hZero] at ok
                  cases hDecVal : decValueOnce rt1 value true with
                  | error _ => simp [hDecVal] at ok
                  | ok rt2 =>
                    simp only [hDecVal] at ok
                    cases ok
                    exact (h1.decValueOnceSafe hDecVal).alloc
                      (.array (Array.replicate count value) count) false
                      fun _ _ _ h => by cases h
                · simp only [hZero] at ok
                  cases hFold : (List.range (count - 1)).foldlM (init := rt1)
                      (fun runtime _ => retainOwnedValue runtime value) with
                  | error _ => simp [hFold] at ok
                  | ok rt2 =>
                    simp only [hFold] at ok
                    cases ok
                    have h2 : ClosureHeap rule rt2.heap :=
                      ClosureHeap.fold h1 (fun _ hs step => hs.retainSafe step) hFold
                    exact h2.alloc (.array (Array.replicate count value) count) false
                      fun _ _ _ h => by cases h
          · cases ok

/-- `Array.emptyWithCapacity` validates its arguments and allocates an empty
array object, preserving every closure-payload invariant. -/
theorem arrayEmptyWithCapacityExternal_preserves :
    PreservesClosures arrayEmptyWithCapacityExternal := by
  intro _ req rt response valid ok
  unfold arrayEmptyWithCapacityExternal at ok
  simp only [Bind.bind, Except.bind, Pure.pure, Except.pure, throw, throwThe,
    MonadExceptOf.throw] at ok
  cases hArgs : req.args.toList with
  | nil => simp [hArgs] at ok
  | cons typeArg rest =>
    cases rest with
    | nil => simp [hArgs] at ok
    | cons capacityValue rest' =>
      cases rest' with
      | cons _ _ => simp [hArgs] at ok
      | nil =>
        simp only [hArgs] at ok
        split at ok
        · split at ok
          · cases ok
          · rename_i capacity _
            split at ok
            · cases ok
            · cases ok
              exact valid.alloc (.array #[] capacity) false fun _ _ _ h => by cases h
        · cases ok

end FirBlueprint.Targets.UnifiedFragment.ReuseClosureExtension
