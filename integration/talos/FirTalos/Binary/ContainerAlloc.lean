module

public import Fir.Wasm.Bits32.Layout
public import Fir.Wasm.Emit.ResidentContainerLayout

/-!
# Shared arithmetic for resident String and ByteArray allocation

The emitted container allocators guard logical capacity at
`ResidentContainerLayout.maxContainerBytes`. These lemmas carry that bound
through the physical header and 8-byte-rounded allocation calculation.
-/

@[expose] public section

set_option autoImplicit false

namespace FirTalos.Binary.ContainerAlloc

open Fir.Wasm.Bits32
open Fir.Wasm.Emit.ResidentContainerLayout

theorem maxContainerBytes_le_expectedAllocationBound :
    maxContainerBytes ≤ UInt32.size - (headerBytes + target.heapAlignment) := by
  have hU : UInt32.size = 4294967296 := rfl
  have hB : headerBytes = 32 := rfl
  have hA : target.heapAlignment = 8 := rfl
  unfold maxContainerBytes
  omega

theorem maxContainerAllocation_lt_u32 :
    align8 (headerBytes + maxContainerBytes) < UInt32.size := by
  have hRounded := align8_le_add_seven (headerBytes + maxContainerBytes)
  have hU : UInt32.size = 4294967296 := rfl
  have hB : headerBytes = 32 := rfl
  unfold maxContainerBytes at hRounded ⊢
  omega

theorem containerAllocation_lt_u32 {cap : Nat} (hCap : cap ≤ maxContainerBytes) :
    align8 (headerBytes + cap) < UInt32.size := by
  calc
    align8 (headerBytes + cap) ≤ align8 (headerBytes + maxContainerBytes) :=
      align8_mono (by omega)
    _ < UInt32.size := maxContainerAllocation_lt_u32

theorem containerCap_le_expectedAllocationBound {cap : Nat} (hCap : cap ≤ maxContainerBytes) :
    cap ≤ UInt32.size - (headerBytes + target.heapAlignment) :=
  Nat.le_trans hCap maxContainerBytes_le_expectedAllocationBound

theorem containerPayloadEnd_le_allocation {size cap : Nat} (hSize : size ≤ cap) :
    headerBytes + size ≤ align8 (headerBytes + cap) := by
  exact Nat.le_trans (Nat.add_le_add_left hSize headerBytes)
    (align8_ge (headerBytes + cap))

theorem containerPayloadEnd_lt_u32 {size cap : Nat} (hSize : size ≤ cap)
    (hCap : cap ≤ maxContainerBytes) : headerBytes + size < UInt32.size := by
  exact Nat.lt_of_le_of_lt (containerPayloadEnd_le_allocation hSize)
    (containerAllocation_lt_u32 hCap)

theorem containerAllocation_end_toNat {cap : Nat} (hCap : cap ≤ maxContainerBytes) :
    (UInt32.ofNat (align8 (headerBytes + cap))).toNat = align8 (headerBytes + cap) :=
  UInt32.toNat_ofNat_of_lt' (containerAllocation_lt_u32 hCap)

theorem containerPayloadEnd_toNat {size cap : Nat} (hSize : size ≤ cap)
    (hCap : cap ≤ maxContainerBytes) :
    (UInt32.ofNat (headerBytes + size)).toNat = headerBytes + size :=
  UInt32.toNat_ofNat_of_lt' (containerPayloadEnd_lt_u32 hSize hCap)

end FirTalos.Binary.ContainerAlloc
