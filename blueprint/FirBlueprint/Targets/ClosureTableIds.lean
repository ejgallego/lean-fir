import Fir.Wasm.Concrete.ClosureRuntime

open Lean Fir.Wasm Fir.Wasm.Concrete

namespace FirBlueprint.Targets.UnifiedFragment.ReuseClosureExtension

private theorem checkedIndex_of_mem {α : Type} [BEq α]
    {table : Array α} {item : α} (field : String)
    (selfEq : (item == item) = true)
    (mem : item ∈ table) (bound : table.size ≤ UInt32.size) :
    ∃ index id, table.findIdx? (· == item) = some index ∧ uint32Field field index = .ok id := by
  cases h : table.findIdx? (· == item) with
  | none =>
    have allFalse := Array.findIdx?_eq_none_iff.mp h item mem
    rw [selfEq] at allFalse
    cases allFalse
  | some index =>
    obtain ⟨lt, _, _⟩ := Array.findIdx?_eq_some_iff_getElem.mp h
    have fits : index < UInt32.size := Nat.lt_of_lt_of_le lt bound
    exact ⟨index, UInt32.ofNat index, rfl, by simp [uint32Field, fits]⟩

private theorem closureTargetId_of_mem {dispatch : ClosureDispatchTable} {function : Name}
    (mem : function ∈ dispatch) (bound : dispatch.size ≤ UInt32.size) :
    ∃ targetId, closureTargetId dispatch function = .ok targetId := by
  obtain ⟨_, targetId, found, encoded⟩ :=
    checkedIndex_of_mem "closure target id" (beq_self_eq_true function) mem bound
  refine ⟨targetId, ?_⟩
  unfold closureTargetId ClosureDispatchTable.resolve?
  rw [found]
  exact encoded

private theorem abiKind_beq_self (kind : AbiKind) : (kind == kind) = true := by
  cases kind <;> rfl

private theorem closureDescriptorId_of_mem {descriptors : ClosureDescriptorTable}
    {fields : Array AbiKind}
    (mem : fields ∈ descriptors) (bound : descriptors.size ≤ UInt32.size) :
    ∃ descriptorId, closureDescriptorId descriptors fields = .ok descriptorId := by
  have fieldsRefl : (fields == fields) = true := by
    change Array.isEqv fields fields (· == ·) = true
    simp [Array.isEqv_eq_decide, abiKind_beq_self]
  obtain ⟨_, descriptorId, found, encoded⟩ :=
    checkedIndex_of_mem "closure capture descriptor id" fieldsRefl mem bound
  refine ⟨descriptorId, ?_⟩
  unfold closureDescriptorId ClosureDescriptorTable.resolve?
  rw [found]
  exact encoded

/-- Derive concrete closure target and capture-descriptor IDs from membership in
bounded dispatch and descriptor tables. -/
theorem closureIds_of_membership
    {dispatch : ClosureDispatchTable} {descriptors : ClosureDescriptorTable}
    {function : Name} {fields : Array AbiKind}
    (functionMem : function ∈ dispatch)
    (fieldsMem : fields ∈ descriptors)
    (dispatchBound : dispatch.size ≤ UInt32.size)
    (descriptorsBound : descriptors.size ≤ UInt32.size) :
    ∃ targetId descriptorId,
      closureTargetId dispatch function = .ok targetId ∧
      closureDescriptorId descriptors fields = .ok descriptorId := by
  obtain ⟨targetId, targetOk⟩ := closureTargetId_of_mem functionMem dispatchBound
  obtain ⟨descriptorId, descriptorOk⟩ := closureDescriptorId_of_mem fieldsMem descriptorsBound
  exact ⟨targetId, descriptorId, targetOk, descriptorOk⟩

end FirBlueprint.Targets.UnifiedFragment.ReuseClosureExtension
