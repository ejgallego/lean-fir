import FirBlueprint.Targets.OriginHandler
import Fir.Validation.LCNF
import Batteries.Tactic.OpenPrivate

open Fir.LeanIR.Impure
open private NamedExternalHandler NamedExternalHandler.call dispatchNamedExternal? from Fir.Validation.LCNF

namespace FirBlueprint.Targets.UnifiedFragment.ReuseClosureExtension

/-- Dispatching through a list of closure-preserving named external handlers
preserves any closure heap invariant whenever the selected handler succeeds. -/
theorem dispatchNamed_preserves
    {rule : ClosureRule} {req : ExternalRequest} {rt : RuntimeState}
    {response : ExternalResponse}
    (handlers : List NamedExternalHandler)
    (good : ∀ h ∈ handlers, PreservesClosures (NamedExternalHandler.call h))
    (valid : ClosureHeap rule rt.heap)
    (ok : dispatchNamedExternal? handlers req rt = some (.ok response)) :
    ClosureHeap rule response.heap := by
  induction handlers with
  | nil =>
      cases ok
  | cons handler rest ih =>
      simp only [dispatchNamedExternal?] at ok
      split at ok
      · injection ok with hok
        exact good handler List.mem_cons_self valid hok
      · exact ih (fun h mem => good h (List.mem_cons_of_mem _ mem)) ok

/-- Appending two lists of closure-preserving named external handlers yields a
list whose members all preserve closure heap invariants. -/
theorem handlers_append_preserves
    {handlers₁ handlers₂ : List NamedExternalHandler}
    (good₁ : ∀ h ∈ handlers₁, PreservesClosures (NamedExternalHandler.call h))
    (good₂ : ∀ h ∈ handlers₂, PreservesClosures (NamedExternalHandler.call h)) :
    ∀ h ∈ handlers₁ ++ handlers₂, PreservesClosures (NamedExternalHandler.call h) := by
  intro h mem
  rcases List.mem_append.mp mem with mem₁ | mem₂
  · exact good₁ h mem₁
  · exact good₂ h mem₂

end FirBlueprint.Targets.UnifiedFragment.ReuseClosureExtension
