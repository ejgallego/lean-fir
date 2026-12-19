import FirBlueprint.Targets.RcCaptureTransport
import FirBlueprint.Targets.DispatchCapacity
import Fir.Wasm.Concrete.HeapRefinement
import Fir.Wasm.Concrete.ClosureAllocationCorrectness

open Lean Fir.Wasm.Concrete Fir.LeanIR.Impure

namespace FirBlueprint.Targets.UnifiedFragment.ReuseClosureExtension

/-- The allocation cursor is unused, even if the heap has dead cells. -/
theorem heapNext_empty {heap w rt} (related : LiveHeapRel heap w rt) :
    findCell? rt.heap rt.nextLocation = none := by
  cases h : findCell? rt.heap rt.nextLocation with
  | none => rfl
  | some c => exact (Nat.lt_irrefl _ (related.locationsBeforeNext _ c h)).elim

/-- A fresh PAP and subsequent edits to its header leave previously
captured cells untouched if the row excludes the new address. Count
bounds are unconditional. Only a shared take needs the liveness proof. -/
theorem papFresh_captures
    {runtime after : RuntimeState} {fn : Name} {arity : Nat} {captures : Array Value}
    (absent : Value.object (.heap runtime.nextLocation) ∉ captures.toList)
    (bounds : RetainCounts runtime captures.toList)
    (same : ∀ l, l ≠ runtime.nextLocation → findCell? after.heap l =
      findCell? (semanticClosureResult runtime fn arity captures).heap l) :
    ((∀ l, Value.object (.heap l) ∈ captures.toList →
      ∃ c, findCell? runtime.heap l = some c ∧ c.live = true) →
      ∀ l, Value.object (.heap l) ∈ captures.toList →
        ∃ c, findCell? after.heap l = some c ∧ c.live = true) ∧
    CaptureRoom after runtime.nextLocation captures := by
  have frame : ∀ l, l ≠ runtime.nextLocation → findCell? after.heap l =
      findCell? runtime.heap l := by
    intro l ne
    rw [same l ne]
    simp [semanticClosureResult, findCell?, Ne.symm ne]
  obtain ⟨live, counts⟩ := rcCapture_transport frame absent bounds
  refine ⟨live, ?_⟩
  intro l c member found active
  rw [ite_eq_right (show l ≠ runtime.nextLocation from fun e => absent (e ▸ member))]
  exact counts l c member found active

end FirBlueprint.Targets.UnifiedFragment.ReuseClosureExtension
