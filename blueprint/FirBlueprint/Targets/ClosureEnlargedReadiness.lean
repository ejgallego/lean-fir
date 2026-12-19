import FirBlueprint.Targets.ClosureCaptureFrame

open Lean Fir.Wasm.Concrete Fir.LeanIR.Impure

namespace FirBlueprint.Targets.UnifiedFragment.ReuseClosureExtension

/-- Count space for the old and new captures together suffices for the
next application, measured in the store after consumption and before
allocation. Aliases shared between the two arrays contribute on both sides. -/
theorem enlargedClosure_ready
    {runtime : RuntimeState} {fn : Name} {arity : Nat} {captures args : Array Value}
    (capturesLive : ∀ l, Value.object (.heap l) ∈ captures.toList →
      ∃ c, findCell? runtime.heap l = some c ∧ c.live = true)
    (argsLive : ∀ l, Value.object (.heap l) ∈ args.toList →
      ∃ c, findCell? runtime.heap l = some c ∧ c.live = true)
    (fresh : findCell? runtime.heap runtime.nextLocation = none)
    (bounds : ∀ loc c, Value.object (.heap loc) ∈ (captures ++ args).toList →
      findCell? runtime.heap loc = some c → c.live = true →
      c.rc + (captures.toList.countP fun v => match v with
        | .object (.heap l) => l == loc
        | _ => false) + (args.toList.countP fun v => match v with
        | .object (.heap l) => l == loc
        | _ => false) < UInt32.size) :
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
  have frame := closureCapture_frame (fn := fn) (arity := arity) capturesLive argsLive fresh
  refine closureApplication_ready inserted rfl rfl (.inl Nat.zero_lt_one) ?_ ?_
  · intro l mem
    obtain ⟨c, _, found, live, _⟩ := frame l mem
    exact ⟨c, found, live⟩
  intro loc c mem found live
  obtain ⟨other, old, kept, _, same⟩ := frame loc mem
  cases Option.some.inj (kept.symm.trans found)
  have different : loc ≠ runtime.nextLocation := by
    intro eq
    rw [eq, fresh] at old
    cases old
  rw [ite_eq_right different]
  erw [same]
  exact bounds _ _ mem old live

end FirBlueprint.Targets.UnifiedFragment.ReuseClosureExtension
