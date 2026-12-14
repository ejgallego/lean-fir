import FirBlueprint.Targets.ClosureRetainCounts

open Fir.LeanIR.Impure

namespace FirBlueprint.Targets.UnifiedFragment.ReuseClosureExtension

/-- Static alias-multiplicity bounds on every live cell in `rt` transfer to the
intermediate runtime obtained by decrementing a shared closure's reference count,
providing the `ClosureRetainCapacity` premise needed for closure dispatch.
First-match heap lookup is handled directly without assuming heap key uniqueness
or disjointness between `loc` and `captures`. -/
theorem saturated_capture_capacity
    {rt : RuntimeState} {loc : Location} {parent : HeapCell} {captures : Array Value}
    (found : findCell? rt.heap loc = some parent)
    (live : parent.live = true)
    (bound : ∀ l cell,
      findCell? rt.heap l = some cell →
      cell.live = true →
      cell.rc +
        captures.toList.countP (fun v => match v with | .object (.heap x) => x == l | _ => false) <
          UInt32.size) :
    ∀ parentRuntime,
      setCell rt loc { parent with rc := parent.rc - 1 } = .ok parentRuntime →
        Fir.Wasm.Concrete.ClosureRetainCapacity parentRuntime captures.toList := by
  intro parentRuntime setOk
  obtain ⟨result, setEq, targetEq, frameEq, _⟩ :=
    setCell_spec_of_find rt loc parent { parent with rc := parent.rc - 1 } found
  rw [setEq] at setOk
  cases Except.ok.inj setOk
  apply closureRetainCapacity_of_counts
  intro l cell foundAfter liveAfter
  by_cases hEq : l = loc
  · subst l
    rw [targetEq] at foundAfter
    cases Option.some.inj foundAfter
    have parentBound := bound loc parent found live
    exact Nat.lt_of_le_of_lt (Nat.add_le_add_right (Nat.sub_le parent.rc 1) _) parentBound
  · have foundBefore : findCell? rt.heap l = some cell :=
      (frameEq l hEq).symm.trans foundAfter
    exact bound l cell foundBefore liveAfter

end FirBlueprint.Targets.UnifiedFragment.ReuseClosureExtension
