import FirBlueprint.Targets.GeneratedUnderapplicationDispatch

open Lean Lean.Compiler Fir.Wasm Fir.Wasm.Concrete Fir.LeanIR.Impure
open FirTalos FirTalos.Concrete FirTalos.Correctness

namespace FirBlueprint.Targets.UnifiedFragment.ReuseClosureExtension

/-- Every runtime operation collected during lowering emits a corresponding
runtime import, so the runtime-operation table is never larger than the module's
import table. -/
theorem runtimeOperations_le_imports
    {program : Fir.LeanIR.ImpureProgram} {filter : Option (Array Name)}
    {sm : Fir.Wasm.Module}
    (lowered : Fir.Wasm.lowerWithClosureTargetFilter program filter = .ok sm) :
    sm.runtimeOperations.size ≤ sm.imports.size := by
  obtain ⟨operations, _, _⟩ :=
    closureTables_of_lower lowered
  obtain ⟨_, _, importsEq, _⟩ := lowerWithClosureTargetFilter_parts lowered
  rw [operations, importsEq, Array.size_append, Array.size_mapIdx]
  exact Nat.le_add_right _ _

/-- A generated `partialApply` call index in a lowered symbolic module whose
import table fits Wasm32 supplies both installed closure target and descriptor
IDs in any witness carrying the module's closure tables. -/
theorem papIds_of_call
    {program : Fir.LeanIR.ImpureProgram} {filter : Option (Array Name)}
    {sm : Fir.Wasm.Module}
    {fn : Name} {arity fixed : Nat}
    {fields : Array AbiKind} {kind : AbiKind}
    {id : Nat} {witness : RefinementWitness}
    (lowered : Fir.Wasm.lowerWithClosureTargetFilter program filter = .ok sm)
    (call : callIndex? sm (.runtime (.partialApply fn arity fixed fields kind)) = some id)
    (dispatch : witness.closureDispatch = sm.closureDispatch)
    (descriptors : witness.closureDescriptors = sm.closureDescriptors)
    (size : sm.imports.size ≤ UInt32.size) :
    ∃ tid did,
      closureTargetId witness.closureDispatch fn = .ok tid ∧
      closureDescriptorId witness.closureDescriptors fields = .ok did := by
  obtain ⟨operations, targets, descriptorsTable⟩ :=
    closureTables_of_lower lowered
  have member := runtimeOperation_of_callIndex lowered call
  rw [← operations] at member
  obtain ⟨targetCount, fieldCount⟩ := closureTableSizes_le sm.runtimeOperations
  have opsBound := (runtimeOperations_le_imports lowered).trans size
  have table := dispatch.trans targets
  have descriptorsEq := descriptors.trans descriptorsTable
  exact closureIds_of_operation member table descriptorsEq
    (by rw [table]; exact targetCount.trans opsBound)
    (by rw [descriptorsEq]; exact fieldCount.trans opsBound)

end FirBlueprint.Targets.UnifiedFragment.ReuseClosureExtension
