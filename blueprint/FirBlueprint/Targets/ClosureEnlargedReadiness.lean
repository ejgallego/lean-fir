import FirBlueprint.Targets.ClosureReadiness
import FirBlueprint.Targets.PapFreshCaptures

open Lean Fir.Wasm.Concrete Fir.LeanIR.Impure

namespace FirBlueprint.Targets.UnifiedFragment.ReuseClosureExtension

/-- The fresh receiver has one owner and transfers the combined captures.
The W6 refinement lemma assumes count room for each referenced live cell
even when the host skips the retain loop. -/
theorem enlargedClosure_ready
    {runtime : RuntimeState} {fn : Name} {arity : Nat} {captures args : Array Value}
    (absent : Value.object (.heap runtime.nextLocation) ∉ (captures ++ args).toList)
    (bounds : RetainCounts runtime (captures ++ args).toList) :
    let next := semanticClosureResult runtime fn arity (captures ++ args)
    let cell := semanticClosureCell fn arity (captures ++ args)
    (∃ after, Fir.LeanIR.Impure.takeClosureApplication next runtime.nextLocation =
      .ok (after, fn, arity, captures ++ args)) ∧
    (∀ parent, setCell next runtime.nextLocation { cell with rc := cell.rc - 1 } = .ok parent →
      ClosureRetainCapacity parent (captures ++ args).toList) := by
  let next := semanticClosureResult runtime fn arity (captures ++ args)
  let cell := semanticClosureCell fn arity (captures ++ args)
  have inserted : findCell? next.heap runtime.nextLocation = some cell := by
    simp [next, semanticClosureResult, findCell?, cell]
  obtain ⟨_, room⟩ :=
    papFresh_captures (fn := fn) (arity := arity) (after := next) absent bounds (fun _ _ => rfl)
  exact closureApplication_ready inserted rfl rfl (.inl Nat.zero_lt_one)
    (by simp [semanticClosureCell]) room

end FirBlueprint.Targets.UnifiedFragment.ReuseClosureExtension
