import FirBlueprint.Targets.OriginHandler
import Fir.Validation.LCNF
import Batteries.Tactic.OpenPrivate

open Fir.LeanIR.Impure
open private consumingStringResult stringAppendExternal stringPushnExternal from Fir.Validation.LCNF

namespace FirBlueprint.Targets.UnifiedFragment.ReuseClosureExtension

/-- In-place string reuse overwrites the target cell with a `.string`
object, while the fallback path decrements the old location and
allocates a fresh `.string` cell. Neither branch introduces a closure. -/
theorem consumingStringResult_preserves {rule : ClosureRule}
    {location : Location} {cell : HeapCell} {result : String}
    {rt : RuntimeState} {response : ExternalResponse}
    (valid : ClosureHeap rule rt.heap)
    (ok : consumingStringResult location cell result rt = .ok response) :
    ClosureHeap rule response.heap := by
  unfold consumingStringResult at ok
  simp only [Bind.bind, Except.bind, Pure.pure, Except.pure] at ok
  split at ok
  · cases hSet : setCell rt location { cell with object := .string result } with
    | error _ => simp [hSet] at ok
    | ok after =>
      simp only [hSet, Except.ok.injEq] at ok
      subst response
      exact valid.setNonClosure hSet fun _ _ _ _ payload => by cases payload
  · cases hDec : decLocation rt location with
    | error _ => simp [hDec] at ok
    | ok mid =>
      simp only [hDec, Except.ok.injEq] at ok
      subst response
      exact (valid.decLocationSafe hDec).alloc (.string result) false fun _ _ _ payload => by
        cases payload

theorem stringAppendExternal_preserves : PreservesClosures stringAppendExternal := by
  intro _ _ _ _ valid ok
  unfold stringAppendExternal at ok
  simp only [Bind.bind, Except.bind, throw, throwThe, MonadExceptOf.throw] at ok
  repeat' first | contradiction | split at ok
  all_goals exact consumingStringResult_preserves valid ok

theorem stringPushnExternal_preserves : PreservesClosures stringPushnExternal := by
  intro _ _ _ _ valid ok
  unfold stringPushnExternal at ok
  simp only [Bind.bind, Except.bind, Pure.pure, Except.pure, throw, throwThe,
    MonadExceptOf.throw] at ok
  repeat' first | contradiction | split at ok
  all_goals
    first
    | (cases ok; exact valid)
    | exact consumingStringResult_preserves valid ok

end FirBlueprint.Targets.UnifiedFragment.ReuseClosureExtension
