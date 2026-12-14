import FirBlueprint.Targets.ClosureRetainCounts
import FirBlueprint.Targets.ClosureApplicationTotal
import FirBlueprint.Targets.ClosureTableIds
import FirBlueprint.Targets.ClosureTableMembership

open Lean Lean.Compiler Fir.Wasm Fir.Wasm.Concrete Fir.LeanIR.Impure

namespace FirBlueprint.Targets.UnifiedFragment.ReuseClosureExtension

private theorem sharedCapacityFromCounts
    {rt : RuntimeState} {location : Location} {cell : HeapCell} {values : List Value}
    (found : findCell? rt.heap location = some cell)
    (bounds : ∀ loc c, findCell? rt.heap loc = some c → c.live = true →
      c.rc + (values.countP fun v => match v with
        | .object (.heap l) => l == loc
        | _ => false) < UInt32.size)
    (parent : RuntimeState)
    (decremented : setCell rt location { cell with rc := cell.rc - 1 } = .ok parent) :
    ClosureRetainCapacity parent values := by
  obtain ⟨after, updated, same, other, _⟩ :=
    Fir.LeanIR.Impure.setCell_spec_of_find rt location cell { cell with rc := cell.rc - 1 } found
  rw [updated] at decremented
  cases Except.ok.inj decremented
  apply closureRetainCapacity_of_counts
  intro loc c atLoc live
  by_cases equal : loc = location
  · subst loc
    rw [same] at atLoc
    cases Option.some.inj atLoc
    exact Nat.lt_of_le_of_lt (Nat.add_le_add_right (Nat.sub_le _ _) _) (bounds _ _ found live)
  · rw [other loc equal] at atLoc
    exact bounds _ _ atLoc live

/-- A live owned closure with live captured references and enough count space
for all occurrences can be consumed. The same bound supplies the concrete
matcher's retention condition after the parent decrement, including aliases. -/
theorem closureApplication_ready
    {rt : RuntimeState} {location : Location} {cell : HeapCell}
    {function : Name} {arity : Nat} {captures : Array Value}
    (found : findCell? rt.heap location = some cell)
    (live : cell.live = true)
    (objectEq : cell.object = .closure function arity captures)
    (owned : 0 < cell.rc ∨ cell.persistent = true)
    (capturesLive : ∀ l, Value.object (.heap l) ∈ captures.toList →
      ∃ c, findCell? rt.heap l = some c ∧ c.live = true)
    (bounds : ∀ loc c, findCell? rt.heap loc = some c → c.live = true →
      c.rc + (captures.toList.countP fun v => match v with
        | .object (.heap l) => l == loc
        | _ => false) < UInt32.size) :
    (∃ after, Fir.LeanIR.Impure.takeClosureApplication rt location =
      .ok (after, function, arity, captures)) ∧
    (∀ parent, setCell rt location { cell with rc := cell.rc - 1 } = .ok parent →
      ClosureRetainCapacity parent captures.toList) :=
  ⟨takeClosureApplication_exists found live objectEq owned capturesLive,
    sharedCapacityFromCounts found bounds⟩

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
