import FirBlueprint.Targets.DispatchCapacity
import FirBlueprint.Targets.ClosureApplicationTotal
import FirBlueprint.Targets.ClosureTableIds
import FirBlueprint.Targets.ClosureTableMembership

open Lean Lean.Compiler Fir.Wasm Fir.Wasm.Concrete Fir.LeanIR.Impure

namespace FirBlueprint.Targets.UnifiedFragment.ReuseClosureExtension

/-- The source take needs live captures only for a shared ordinary receiver.
The separate count bound supplies the concrete
matcher's retention condition after the parent decrement, including aliases. -/
theorem closureApplication_ready
    {rt : RuntimeState} {location : Location} {cell : HeapCell}
    {function : Name} {arity : Nat} {captures : Array Value}
    (found : findCell? rt.heap location = some cell)
    (live : cell.live = true)
    (objectEq : cell.object = .closure function arity captures)
    (owned : 0 < cell.rc ∨ cell.persistent = true)
    (capturesLive : cell.persistent = false → 1 < cell.rc → ∀ l, Value.object (.heap l) ∈ captures.toList →
      ∃ c, findCell? rt.heap l = some c ∧ c.live = true)
    (bounds : CaptureRoom rt location captures) :
    (∃ after, Fir.LeanIR.Impure.takeClosureApplication rt location =
      .ok (after, function, arity, captures)) ∧
    (∀ parent, setCell rt location { cell with rc := cell.rc - 1 } = .ok parent →
      ClosureRetainCapacity parent captures.toList) :=
  ⟨(takeClosureApplication_iff found live objectEq).mpr ⟨owned, capturesLive⟩,
    saturated_capture_capacity found bounds⟩

/-- A generated partial-application operation has both checked ids whenever
the installed tables are the compiler's first-use tables and fit Wasm32. -/
theorem closureIds_of_operation
    {operations : Array RuntimeOp} {fn : Name} {arity fixed : Nat}
    {fields : Array AbiKind} {kind : AbiKind} {witness : RefinementWitness}
    (mem : .partialApply fn arity fixed fields kind ∈ operations)
    (dispatch : witness.closureDispatch = collectClosureDispatch operations)
    (descriptors : witness.closureDescriptors = collectClosureDescriptors operations)
    (dispatchBound : witness.closureDispatch.size ≤ UInt32.size)
    (descriptorsBound : witness.closureDescriptors.size ≤ UInt32.size) :
    ∃ targetId descriptorId,
      closureTargetId witness.closureDispatch fn = .ok targetId ∧
      closureDescriptorId witness.closureDescriptors fields = .ok descriptorId := by
  obtain ⟨targetMem, fieldsMem⟩ := partialApply_mem_tables mem
  rw [← dispatch] at targetMem
  rw [← descriptors] at fieldsMem
  exact closureIds_of_membership targetMem fieldsMem dispatchBound descriptorsBound

end FirBlueprint.Targets.UnifiedFragment.ReuseClosureExtension
