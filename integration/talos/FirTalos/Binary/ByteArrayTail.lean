module

public import Fir.Wasm.Emit.ResidentByteArray
public import FirTalos.Binary.ContainerAlloc

/-!
# ByteArray growth-capacity facts used by linked execution proofs

These facts mirror the one public capacity function consumed by the emitter.
They deliberately avoid a second executable definition of the growth policy.
-/

@[expose] public section

namespace FirTalos.Binary.ByteArrayTail

open Fir.Wasm.Emit

theorem sharedGrowthCapacity_le_max (requiredSize : Nat) :
    ResidentByteArray.sharedGrowthCapacity requiredSize ≤
      ResidentContainerLayout.maxContainerBytes := by
  exact Nat.min_le_right _ _

theorem sharedGrowthCapacity_le_double (requiredSize : Nat) :
    ResidentByteArray.sharedGrowthCapacity requiredSize ≤ 2 * requiredSize := by
  exact Nat.min_le_left _ _

theorem sharedGrowthCapacity_ge_required
    (requiredSize : Nat)
    (hRequired : requiredSize ≤ ResidentContainerLayout.maxContainerBytes) :
    requiredSize ≤ ResidentByteArray.sharedGrowthCapacity requiredSize := by
  unfold ResidentByteArray.sharedGrowthCapacity
  apply Nat.le_min.mpr
  constructor
  · omega
  · exact hRequired

theorem doubledRequired_lt_u32
    (requiredSize : Nat)
    (hRequired : requiredSize ≤ ResidentContainerLayout.maxContainerBytes) :
    2 * requiredSize < UInt32.size := by
  have hReq : requiredSize ≤ 2147483647 := by
    simpa [ResidentContainerLayout.maxContainerBytes] using hRequired
  have hU : UInt32.size = 4294967296 := rfl
  rw [hU]
  omega

theorem sharedGrowthCapacity_eq_double
    (requiredSize : Nat)
    (hDouble : 2 * requiredSize ≤ ResidentContainerLayout.maxContainerBytes) :
    ResidentByteArray.sharedGrowthCapacity requiredSize = 2 * requiredSize := by
  unfold ResidentByteArray.sharedGrowthCapacity
  exact Nat.min_eq_left hDouble

theorem sharedGrowthCapacity_eq_max
    (requiredSize : Nat)
    (hDouble : ResidentContainerLayout.maxContainerBytes < 2 * requiredSize) :
    ResidentByteArray.sharedGrowthCapacity requiredSize =
      ResidentContainerLayout.maxContainerBytes := by
  unfold ResidentByteArray.sharedGrowthCapacity
  exact Nat.min_eq_right (by omega)

theorem sharedGrowthCapacity_split (requiredSize : Nat) :
    ResidentByteArray.sharedGrowthCapacity requiredSize =
      if ResidentContainerLayout.maxContainerBytes < 2 * requiredSize then
        ResidentContainerLayout.maxContainerBytes else 2 * requiredSize := by
  by_cases h : ResidentContainerLayout.maxContainerBytes < 2 * requiredSize
  · rw [ite_eq_left h]
    exact sharedGrowthCapacity_eq_max requiredSize h
  · rw [ite_eq_right h]
    exact sharedGrowthCapacity_eq_double requiredSize (by omega)

/-- Capacity chosen by the emitter meets every arithmetic precondition of the
linked ByteArray allocator: it covers the requested size, stays under the
shared cap, and its aligned allocation extent fits in `UInt32`. -/
theorem sharedGrowthCapacity_allocator_bounds
    (requiredSize : Nat)
    (hRequired : requiredSize ≤ ResidentContainerLayout.maxContainerBytes) :
    requiredSize ≤ ResidentByteArray.sharedGrowthCapacity requiredSize ∧
      ResidentByteArray.sharedGrowthCapacity requiredSize ≤
        ResidentContainerLayout.maxContainerBytes ∧
      ResidentByteArray.sharedGrowthCapacity requiredSize ≤
        UInt32.size - (Fir.Wasm.Bits32.headerBytes + Fir.Wasm.Bits32.target.heapAlignment) ∧
      Fir.Wasm.Bits32.align8
          (Fir.Wasm.Bits32.headerBytes +
            ResidentByteArray.sharedGrowthCapacity requiredSize) < UInt32.size := by
  have hCap := sharedGrowthCapacity_le_max requiredSize
  exact ⟨sharedGrowthCapacity_ge_required requiredSize hRequired, hCap,
    FirTalos.Binary.ContainerAlloc.containerCap_le_expectedAllocationBound hCap,
    FirTalos.Binary.ContainerAlloc.containerAllocation_lt_u32 hCap⟩

/-- First request whose doubled growth reaches the runtime cap. The backing
object can have `size = capacity = 2^30`, so a push needs this request and must
allocate `maxContainerBytes` rather than the unbounded doubled request. -/
theorem firstCappedGrowthWitness :
    let size := 2 ^ 30
    let capacity := size
    size ≤ capacity ∧ capacity ≤ ResidentContainerLayout.maxContainerBytes ∧
      capacity < size + 1 ∧
      ResidentByteArray.sharedGrowthCapacity (size + 1) =
        ResidentContainerLayout.maxContainerBytes ∧
      2 * (size + 1) ≠ ResidentContainerLayout.maxContainerBytes := by
  have hSize : 2 ^ 30 = 1073741824 := by decide
  simp only [hSize, ResidentContainerLayout.maxContainerBytes,
    ResidentByteArray.sharedGrowthCapacity]
  omega

/-- Near the cap, a valid shared object with `size = capacity = max - 1` can
accept one more byte. The emitter doubles the request in `UInt32`, then clamps
that result to `maxContainerBytes`; raw doubling is still in-range but wrong. -/
theorem nearCapGrowthWitness :
    let size := ResidentContainerLayout.maxContainerBytes - 1
    let capacity := size
    capacity < size + 1 ∧
      size + 1 ≤ ResidentContainerLayout.maxContainerBytes ∧
      ResidentByteArray.sharedGrowthCapacity (size + 1) =
        ResidentContainerLayout.maxContainerBytes ∧
      2 * (size + 1) < UInt32.size ∧
      2 * (size + 1) ≠ ResidentContainerLayout.maxContainerBytes := by
  have hMax : ResidentContainerLayout.maxContainerBytes = 2147483647 := by
    unfold ResidentContainerLayout.maxContainerBytes; decide
  have hU : UInt32.size = 4294967296 := rfl
  simp [hMax, hU, ResidentByteArray.sharedGrowthCapacity]

end FirTalos.Binary.ByteArrayTail
