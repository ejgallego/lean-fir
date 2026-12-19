import FirBlueprint.Targets.ClosureRetainCounts

open Fir.LeanIR.Impure

namespace FirBlueprint.Targets.UnifiedFragment.ReuseClosureExtension

/-- The concrete retention check visits heap references in the capture
row. Count repeats. If the parent occurs in the row, its decrement has
already happened by the time the first retain runs. -/
def CaptureRoom (rt : RuntimeState) (loc : Location) (captures : Array Value) : Prop :=
  ∀ l cell, Value.object (.heap l) ∈ captures.toList →
    findCell? rt.heap l = some cell → cell.live = true →
    (if l = loc then cell.rc - 1 else cell.rc) +
      captures.toList.countP (fun v => match v with | .object (.heap x) => x == l | _ => false) <
        UInt32.size

/-- Clients with a uniform bound on the live heap can discard the
membership test and the credit for the parent. -/
theorem CaptureRoom.of_bound {rt : RuntimeState} {loc : Location} {captures : Array Value}
    (bound : ∀ l cell, findCell? rt.heap l = some cell → cell.live = true →
      cell.rc + captures.toList.countP (fun v => match v with
        | .object (.heap x) => x == l | _ => false) < UInt32.size) :
    CaptureRoom rt loc captures := by
  intro l cell _ found live
  exact Nat.lt_of_le_of_lt (Nat.add_le_add_right (by split <;> omega) _) (bound l cell found live)

/-- First-match heap lookup transfers the count bound to the actual
intermediate runtime, even if keys repeat or the closure captures itself. -/
theorem saturated_capture_capacity
    {rt : RuntimeState} {loc : Location} {parent : HeapCell} {captures : Array Value}
    (found : findCell? rt.heap loc = some parent)
    (live : parent.live = true)
    (bound : CaptureRoom rt loc captures) :
    ∀ parentRuntime,
      setCell rt loc { parent with rc := parent.rc - 1 } = .ok parentRuntime →
        Fir.Wasm.Concrete.ClosureRetainCapacity parentRuntime captures.toList := by
  intro parentRuntime setOk
  obtain ⟨result, setEq, targetEq, frameEq, _⟩ :=
    setCell_spec_of_find rt loc parent { parent with rc := parent.rc - 1 } found
  rw [setEq] at setOk
  cases Except.ok.inj setOk
  apply closureRetainCapacity_of_counts
  intro l cell member foundAfter liveAfter
  by_cases hEq : l = loc
  · subst l
    rw [targetEq] at foundAfter
    cases Option.some.inj foundAfter
    specialize bound loc parent member found live
    rw [ite_eq_left rfl] at bound
    exact bound
  · have foundBefore : findCell? rt.heap l = some cell :=
      (frameEq l hEq).symm.trans foundAfter
    specialize bound l cell member foundBefore liveAfter
    rw [ite_eq_right hEq] at bound
    exact bound

end FirBlueprint.Targets.UnifiedFragment.ReuseClosureExtension
