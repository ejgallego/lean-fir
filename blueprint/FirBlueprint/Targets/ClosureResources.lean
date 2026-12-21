import FirBlueprint.Targets.ClosureAllocation
import FirBlueprint.Targets.UnifiedClosureAllocation

open Lean Lean.Compiler Fir.Wasm Fir.Wasm.Concrete Fir.LeanIR.Impure
open FirTalos FirTalos.Concrete FirTalos.Correctness

namespace FirBlueprint.Targets.UnifiedFragment.ReuseClosureExtension

/-- The checks needed before the captured values are decoded. Only the
two selected table entries have to fit. -/
structure ClosureResources (state : MemoryState) (dispatch : ClosureDispatchTable)
    (descriptors : ClosureDescriptorTable) (fn : Name) (arity : Nat)
    (fields : Array AbiKind) (reserve : Nat) : Prop where
  /-- The full parameter count fits in the closure header. -/
  width : arity < UInt32.size
  /-- The selected target and capture layout have encodable table IDs. -/
  ids : ∃ target layout, closureTargetId dispatch fn = .ok target ∧
    closureDescriptorId descriptors fields = .ok layout
  /-- Allocating this layout leaves at least the requested reserve. -/
  budget : state.AddressSpaceBudget ((ClosureLayout.ofCaptures fields).allocationBytes + reserve)

variable {state heap : MemoryState} {dispatch : ClosureDispatchTable}
  {descriptors : ClosureDescriptorTable} {fn : Name} {arity reserve : Nat}
  {fields : Array AbiKind} {lanes : Array LaneValue} {addr : Word32}

/-- Recover the input checks from a successful allocation and its remaining
space. The cursor need not already be aligned in this direction. -/
theorem ClosureResources.ofAllocated
    (ok : allocateClosure state dispatch descriptors fn arity fields lanes = .ok (heap, addr))
    (remaining : heap.AddressSpaceBudget reserve) :
    ClosureResources state dispatch descriptors fn arity fields reserve := by
  obtain ⟨tid, did, _, _, targetId, layout, width⟩ := allocateClosure_guards ok
  obtain ⟨base, size, _, cls⟩ := allocateClosure_extent ok
  refine ⟨width, ⟨tid, did, targetId, layout⟩, ?_, ?_⟩
  · by_contra! zero
    have zero : state.heapCursor = 0 := by omega
    simp [Word32.classify, base, zero, align8] at cls
  · have le := align8_ge state.heapCursor
    have endLe := remaining.endWithinAddressSpace
    omega

def closureAddress (state : MemoryState) : Word32 :=
  Word32.ofUInt32 (UInt32.ofNat (align8 state.heapCursor))

theorem closureAddress_eq
    (ok : allocateClosure state dispatch descriptors fn arity fields lanes = .ok (heap, addr)) :
    closureAddress state = addr := by
  rw [closureAddress, ← (allocateClosure_extent ok).1, Word32.ofUInt32_ofNat_value]

/-- At a valid frontier the input checks suffice for any typed row of the
right length. The address depends only on the initial heap cursor. -/
theorem ClosureResources.allocate
    (resources : ClosureResources state dispatch descriptors fn arity fields reserve)
    (valid : state.FrontierInvariant)
    (count : fields.size = lanes.size) (short : lanes.size < arity)
    (typed : ∀ (i : Nat) (k : AbiKind) (v : LaneValue), fields[i]? = some k →
      lanes[i]? = some v → v.valueType = k.valueType) :
    ∃ after, allocateClosure state dispatch descriptors fn arity fields lanes =
      .ok (after, closureAddress state) ∧ after.AddressSpaceBudget reserve := by
  obtain ⟨_, _, targetId, layout⟩ := resources.ids
  obtain ⟨after, _, ok, tail⟩ := allocateClosure_withReserve valid resources.budget
    targetId layout count short resources.width typed
  exact ⟨after, by rw [closureAddress_eq ok, ok], tail⟩

end FirBlueprint.Targets.UnifiedFragment.ReuseClosureExtension
