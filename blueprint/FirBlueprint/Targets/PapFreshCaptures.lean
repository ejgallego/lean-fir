import Fir.Wasm.Concrete.GlobalCorrectness
import Fir.Wasm.Concrete.ClosureAllocationCorrectness

open Lean Fir.Wasm.Concrete Fir.LeanIR.Impure

namespace FirBlueprint.Targets.UnifiedFragment.ReuseClosureExtension

/-- Allocating a fresh closure via `semanticClosureResult` preserves both the
liveness of all heap locations referenced by `captures` and the referenced-only
capture reference-count capacity bound, since every pre-existing live location
lies strictly below `runtime.nextLocation`. -/
theorem papFresh_captures
    {concrete : ConcreteRuntimeState} {witness : RefinementWitness}
    {runtime : RuntimeState} {fn : Name} {arity : Nat} {captures : Array Value}
    (related : ConcreteRuntimeRel concrete witness runtime)
    (refs : ∀ l, Value.object (.heap l) ∈ captures.toList →
      ∃ c, findCell? runtime.heap l = some c ∧ c.live = true)
    (bounds : ∀ loc c, Value.object (.heap loc) ∈ captures.toList →
      findCell? runtime.heap loc = some c → c.live = true →
      c.rc + (captures.toList.countP fun v => match v with
        | .object (.heap l) => l == loc
        | _ => false) < UInt32.size) :
    (∀ l, Value.object (.heap l) ∈ captures.toList →
      ∃ c, findCell? (semanticClosureResult runtime fn arity captures).heap l = some c ∧
        c.live = true) ∧
    (∀ loc c, Value.object (.heap loc) ∈ captures.toList →
      findCell? (semanticClosureResult runtime fn arity captures).heap loc = some c →
      c.live = true →
      c.rc + (captures.toList.countP fun v => match v with
        | .object (.heap l) => l == loc
        | _ => false) < UInt32.size) := by
  refine ⟨?_, ?_⟩
  · intro l hMem
    obtain ⟨c, hFound, hLive⟩ := refs l hMem
    have hFresh : l ≠ runtime.nextLocation :=
      Nat.ne_of_lt (related.heap.locationsBeforeNext l c hFound)
    refine ⟨c, ?_, hLive⟩
    simpa [semanticClosureResult, findCell?, Ne.symm hFresh] using hFound
  · intro loc c hMem hFoundAfter hLive
    obtain ⟨c₀, hFound₀, _⟩ := refs loc hMem
    have hFresh : loc ≠ runtime.nextLocation :=
      Nat.ne_of_lt (related.heap.locationsBeforeNext loc c₀ hFound₀)
    have hFound : findCell? runtime.heap loc = some c := by
      simpa [semanticClosureResult, findCell?, Ne.symm hFresh] using hFoundAfter
    exact bounds loc c hMem hFound hLive

end FirBlueprint.Targets.UnifiedFragment.ReuseClosureExtension
