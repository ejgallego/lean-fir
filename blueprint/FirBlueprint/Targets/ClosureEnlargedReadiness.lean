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
    (bounds : ∀ loc c, findCell? runtime.heap loc = some c → c.live = true →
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
  intro loc c found live
  by_cases mem : Value.object (.heap loc) ∈ (captures ++ args).toList
  · obtain ⟨other, old, kept, _, same⟩ := frame loc mem
    cases Option.some.inj (kept.symm.trans found)
    erw [same]
    exact bounds _ _ old live
  have zero : ((captures ++ args).toList.countP fun v => match v with
      | .object (.heap l) => l == loc
      | _ => false) = 0 := by
    apply List.countP_eq_zero.mpr
    intro v member
    cases v <;> try exact Bool.false_ne_true
    next ref =>
      cases ref with
      | heap l =>
        intro eq
        cases eq_of_beq (show (l == loc) = true from eq)
        exact mem member
      | tagged => exact Bool.false_ne_true
  erw [zero, Nat.add_zero]
  by_cases eq : runtime.nextLocation = loc
  · subst loc
    cases Option.some.inj (inserted.symm.trans found)
    exact (show 1 < UInt32.size by decide)
  · have old : findCell? runtime.heap loc = some c := by
      simpa [semanticClosureResult, findCell?, eq] using found
    have := bounds _ _ old live
    omega


end FirBlueprint.Targets.UnifiedFragment.ReuseClosureExtension
