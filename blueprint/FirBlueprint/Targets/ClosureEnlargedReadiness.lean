import FirBlueprint.Targets.ClosureReadiness
import FirBlueprint.Targets.PapFreshCaptures

open Lean Fir.Wasm.Concrete Fir.LeanIR.Impure

namespace FirBlueprint.Targets.UnifiedFragment.ReuseClosureExtension

/-- After consumption and before allocation, check the old and new
captures as a single row. The count premise reserves a single increment
for a persistent cell in both slices. -/
theorem enlargedClosure_ready
    {runtime : RuntimeState} {fn : Name} {arity : Nat} {captures args : Array Value}
    (capturesLive : ∀ l, Value.object (.heap l) ∈ captures.toList →
      ∃ c, findCell? runtime.heap l = some c ∧ c.live = true)
    (argsLive : ∀ l, Value.object (.heap l) ∈ args.toList →
      ∃ c, findCell? runtime.heap l = some c ∧ c.live = true)
    (fresh : findCell? runtime.heap runtime.nextLocation = none)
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
  have refs (l) (mem : Value.object (.heap l) ∈ (captures ++ args).toList) :
      ∃ c, findCell? runtime.heap l = some c ∧ c.live = true := by
    rw [Array.toList_append, List.mem_append] at mem
    exact mem.elim (capturesLive l) (argsLive l)
  obtain ⟨_, live, room⟩ :=
    papFresh_captures (fn := fn) (arity := arity) (after := next) fresh refs bounds
      (fun _ _ => rfl)
  exact closureApplication_ready inserted rfl rfl (.inl Nat.zero_lt_one) live room

end FirBlueprint.Targets.UnifiedFragment.ReuseClosureExtension
