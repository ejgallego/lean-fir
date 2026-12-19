import Fir.Wasm.Concrete.ClosureRuntime
import Fir.Wasm.Concrete.NaturalAllocationCorrectness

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

private theorem checkedIndex_lookup {α : Type} [BEq α] [LawfulBEq α]
    {table : Array α} {item : α} {index : Nat} {id : UInt32} {field : String}
    (found : table.findIdx? (· == item) = some index)
    (encoded : uint32Field field index = .ok id) : table[id.toNat]? = some item := by
  obtain ⟨bound, eq, _⟩ := Array.findIdx?_eq_some_iff_getElem.mp found
  obtain ⟨fits, rfl⟩ := uint32Field_success _ _ _ encoded
  rw [UInt32.toNat_ofNat_of_lt' fits, Array.getElem?_eq_getElem bound, eq_of_beq eq]

/-- A resolved target ID looks up the original function name. -/
theorem targetLookupOfId {table : ClosureDispatchTable} {fn : Name} {id : UInt32}
    (resolved : closureTargetId table fn = .ok id) :
    table.lookup? id = some fn := by
  unfold closureTargetId at resolved
  cases h : table.resolve? fn with
  | none => simp [h, throw, throwThe, MonadExceptOf.throw] at resolved
  | some index =>
    rw [h] at resolved
    exact checkedIndex_lookup (index := index) (field := "closure target id") h resolved

/-- A resolved layout ID looks up the original capture kinds. -/
theorem descriptorLookupOfId {table : ClosureDescriptorTable}
    {fields : Array AbiKind} {id : UInt32}
    (resolved : closureDescriptorId table fields = .ok id) :
    table.lookup? id = some fields := by
  let : LawfulBEq AbiKind := {
    eq_of_beq := by
      intro a b h
      cases a <;> cases b <;> first | rfl | contradiction
    rfl := by intro a; cases a <;> rfl }
  unfold closureDescriptorId at resolved
  cases h : table.resolve? fields with
  | none => simp [h, throw, throwThe, MonadExceptOf.throw] at resolved
  | some index =>
    rw [h] at resolved
    exact checkedIndex_lookup (index := index) (field := "closure capture descriptor id") h resolved

end FirBlueprint.Targets.UnifiedFragment.ReuseClosureExtension
