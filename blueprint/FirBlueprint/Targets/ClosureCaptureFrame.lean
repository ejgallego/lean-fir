import FirBlueprint.Targets.ClosureReadiness
import Fir.Wasm.Concrete.ClosureAllocationCorrectness

open Lean Fir.Wasm.Concrete Fir.LeanIR.Impure

namespace FirBlueprint.Targets.UnifiedFragment.ReuseClosureExtension

/-- Allocating a closure capturing `captures ++ args` at a fresh `nextLocation`
preserves every live heap cell referenced in either `captures` or `args` without
modifying it, and splits its alias multiplicity additively across `captures` and
`args` without requiring disjointness. -/
theorem closureCapture_frame
    {runtime : RuntimeState} {fn : Name} {arity : Nat}
    {captures args : Array Value}
    (capturesLive : ∀ loc, Value.object (.heap loc) ∈ captures.toList →
      ∃ cell, findCell? runtime.heap loc = some cell ∧ cell.live = true)
    (argsLive : ∀ loc, Value.object (.heap loc) ∈ args.toList →
      ∃ cell, findCell? runtime.heap loc = some cell ∧ cell.live = true)
    (fresh : findCell? runtime.heap runtime.nextLocation = none) :
    ∀ loc, Value.object (.heap loc) ∈ (captures ++ args).toList →
      ∃ cell,
        findCell? runtime.heap loc = some cell ∧
        findCell? (semanticClosureResult runtime fn arity (captures ++ args)).heap loc = some cell ∧
        cell.live = true ∧
        cell.rc + ((captures ++ args).toList.countP fun v => match v with
          | .object (.heap l) => l == loc
          | _ => false) =
        cell.rc + (captures.toList.countP fun v => match v with
          | .object (.heap l) => l == loc
          | _ => false) +
          (args.toList.countP fun v => match v with
          | .object (.heap l) => l == loc
          | _ => false) := by
  intro loc mem
  rw [Array.toList_append, List.mem_append] at mem
  have ⟨cell, found, live⟩ :
      ∃ cell, findCell? runtime.heap loc = some cell ∧ cell.live = true := by
    cases mem with
    | inl inCaptures => exact capturesLive loc inCaptures
    | inr inArgs => exact argsLive loc inArgs
  have neNext : runtime.nextLocation ≠ loc := by
    intro eq
    rw [eq] at fresh
    rw [found] at fresh
    cases fresh
  refine ⟨cell, found, ?_, live, ?_⟩
  · simp [semanticClosureResult, findCell?, neNext, found]
  · rw [Array.toList_append, List.countP_append, Nat.add_assoc]

end FirBlueprint.Targets.UnifiedFragment.ReuseClosureExtension
