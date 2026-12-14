import FirBlueprint.Targets.OriginHandler
import Fir.Validation.LCNF
import Batteries.Tactic.OpenPrivate

open Fir.LeanIR.Impure
open private replaceArrayAtExternal arraySetExternal arrayUSetExternal from Fir.Validation.LCNF

namespace FirBlueprint.Targets.UnifiedFragment.ReuseClosureExtension

theorem replaceArrayAtExternal_preserves
    {rule : ClosureRule} {req : ExternalRequest} {rt : RuntimeState}
    {array : Value} {index : Nat} {replacement : Value} {requireInBounds : Bool}
    {response : ExternalResponse}
    (valid : ClosureHeap rule rt.heap)
    (ok : replaceArrayAtExternal req rt array index replacement requireInBounds = .ok response) :
    ClosureHeap rule response.heap := by
  unfold replaceArrayAtExternal at ok
  simp only [Bind.bind, Except.bind, Pure.pure, Except.pure, throw, throwThe,
    MonadExceptOf.throw] at ok
  split at ok
  · cases ok
  · rename_i tuple hArr
    clear hArr
    rcases tuple with ⟨location, cell, elements, capacity⟩
    split at ok
    · split at ok
      · cases ok
      · split at ok
        · cases ok
        · rename_i mid hDec
          cases ok
          exact valid.decValueOnceSafe hDec
    · split at ok
      · split at ok
        · cases ok
        · rename_i mid1 hDec
          have h1 : ClosureHeap rule mid1.heap := valid.decValueOnceSafe hDec
          split at ok
          · cases ok
          · rename_i mid2 hSet
            cases ok
            exact h1.setNonClosure hSet fun _ _ _ _ h => nomatch h
      · split at ok
        · cases ok
        · rename_i mid1 hFold
          have h1 : ClosureHeap rule mid1.heap :=
            valid.retainAll (by simpa only [Array.size_setIfInBounds] using hFold)
          split at ok
          · cases ok
          · rename_i mid2 hDec
            have h2 : ClosureHeap rule mid2.heap := h1.decValueOnceSafe hDec
            split at ok
            · cases ok
              exact h2.alloc _ false fun _ _ _ h => nomatch h
            · split at ok
              · cases ok
              · rename_i mid3 hDecLoc
                have h3 : ClosureHeap rule mid3.heap := h2.decLocationSafe hDecLoc
                cases ok
                exact h3.alloc _ false fun _ _ _ h => nomatch h

theorem arraySetExternal_preserves : PreservesClosures arraySetExternal := by
  intro _ _ _ _ valid ok
  unfold arraySetExternal at ok
  simp only [Bind.bind, Except.bind, throw, throwThe, MonadExceptOf.throw] at ok
  split at ok
  · split at ok
    · split at ok
      · cases ok
      · exact replaceArrayAtExternal_preserves valid ok
    · cases ok
  · cases ok

theorem arrayUSetExternal_preserves : PreservesClosures arrayUSetExternal := by
  intro _ _ _ _ valid ok
  unfold arrayUSetExternal at ok
  simp only [Bind.bind, Except.bind, throw, throwThe, MonadExceptOf.throw] at ok
  split at ok
  · split at ok
    · split at ok
      · cases ok
      · exact replaceArrayAtExternal_preserves valid ok
    · cases ok
  · cases ok

end FirBlueprint.Targets.UnifiedFragment.ReuseClosureExtension
