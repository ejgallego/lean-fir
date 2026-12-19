import FirBlueprint.Targets.RcCaptureTransport
import FirBlueprint.Targets.DispatchCapacity
import Fir.Wasm.Concrete.GlobalCorrectness
import Fir.Wasm.Concrete.ClosureAllocationCorrectness

open Lean Fir.Wasm.Concrete Fir.LeanIR.Impure

namespace FirBlueprint.Targets.UnifiedFragment.ReuseClosureExtension

/-- A fresh PAP and subsequent edits to its header leave previously
captured cells untouched. Membership rules out the fresh address.
The caller can budget once on the heap before allocation. -/
theorem papFresh_captures
    {concrete : ConcreteRuntimeState} {witness : RefinementWitness}
    {runtime after : RuntimeState} {fn : Name} {arity : Nat} {captures : Array Value}
    (related : ConcreteRuntimeRel concrete witness runtime)
    (refs : ∀ l, Value.object (.heap l) ∈ captures.toList →
      ∃ c, findCell? runtime.heap l = some c ∧ c.live = true)
    (bounds : RetainCounts runtime captures.toList)
    (same : ∀ l, l ≠ runtime.nextLocation → findCell? after.heap l =
      findCell? (semanticClosureResult runtime fn arity captures).heap l) :
    Value.object (.heap runtime.nextLocation) ∉ captures.toList ∧
    (∀ l, Value.object (.heap l) ∈ captures.toList →
      ∃ c, findCell? after.heap l = some c ∧ c.live = true) ∧
    CaptureRoom after runtime.nextLocation captures := by
  have absent := rcCapture_notCaptured_of_none (l := runtime.nextLocation) refs (by
    cases h : findCell? runtime.heap runtime.nextLocation with
    | none => rfl
    | some c => exact (Nat.lt_irrefl _ (related.heap.locationsBeforeNext _ c h)).elim)
  have frame : ∀ l, l ≠ runtime.nextLocation → findCell? after.heap l =
      findCell? runtime.heap l := by
    intro l ne
    rw [same l ne]
    simp [semanticClosureResult, findCell?, Ne.symm ne]
  obtain ⟨live, counts⟩ := rcCapture_transport
    (P := fun l c => c.rc + retainDemand captures.toList l c.persistent < UInt32.size)
    frame absent refs bounds
  refine ⟨absent, live, ?_⟩
  intro l c member found active
  rw [ite_eq_right (show l ≠ runtime.nextLocation from fun e => absent (e ▸ member))]
  exact counts l c member found active

end FirBlueprint.Targets.UnifiedFragment.ReuseClosureExtension
