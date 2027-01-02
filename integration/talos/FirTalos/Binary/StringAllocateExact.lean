module

public import FirTalos.Binary.LinkerStringPosRaw
public import FirTalos.Binary.StringPayload
public import FirTalos.ConcreteResidentNat

/-!
# Allocating the exact byte length of a string

The allocation dispatcher proves the address is aligned and the whole
block fits. Feed those facts to the capacity helper once, before either
writer overwrites the payload. This keeps the padding initialized by the
helper visible in the resulting memory.
-/

@[expose] public section

set_option autoImplicit false

namespace FirTalos.Linking

open Wasm Fir.Wasm Fir.Wasm.Emit Fir.Wasm.Concrete Fir.Wasm.Concrete.SpecHeap
open FirTalos.Concrete
open FirTalos.Binary.LinkerStringPosRaw (stringAllocateCapacity_runs)

/-- Run the capacity helper with identical length and capacity. -/
theorem stringAllocateExact_runs {sm : Fir.Wasm.Module} {n : Wasm.Module}
    {idx oomIdx expIdx allocIdx : Nat} {gf gExp : Wasm.Function}
    {b b1 : Wasm.Store Unit} {len : Nat} {addr : Word32} {tail : List Wasm.Value}
    (hClosed : n.imports = [])
    (hOomCall : FirTalos.callIndex? sm (.declaration ResidentAllocator.oomTrapName) = some oomIdx)
    (hExpCall : FirTalos.callIndex? sm (.declaration ResidentString.expectedAllocationName) = some expIdx)
    (hAllocCall : FirTalos.callIndex? sm (.declaration ResidentAllocator.allocateName) = some allocIdx)
    (hAdapt : FirTalos.function sm ResidentString.allocateCapacityFunction = .ok gf)
    (hFound : n.funcs[idx]? = some gf)
    (hExpAdapt : FirTalos.function sm ResidentString.expectedAllocationFunction = .ok gExp)
    (hExpFound : n.funcs[expIdx]? = some gExp)
    (short : len ≤ ResidentContainerLayout.maxContainerBytes)
    (fit : addr.value + align8 (headerBytes + len) < UInt32.size)
    (inMem : addr.value + align8 (headerBytes + len) ≤ b1.mem.pages * wasmPageBytes)
    (aligned : addr.value % target.heapAlignment = 0)
    (raw : Wasm.TerminatesWith {} n allocIdx b
      [.i32 (UInt32.ofNat (align8 (headerBytes + len)))]
      (fun st' vs => st' = b1 ∧ vs = [.i32 (UInt32.ofNat addr.value)])) :
    Wasm.TerminatesWith {} n idx b
      (.i32 (UInt32.ofNat len) :: .i32 (UInt32.ofNat len) :: tail)
      (fun st' vs => st' = { b1 with mem := stringBlock b1.mem (UInt32.ofNat addr.value) len } ∧
        vs = .i32 (UInt32.ofNat addr.value) :: tail) := by
  have addrNat : (UInt32.ofNat addr.value).toNat = addr.value :=
    UInt32.toNat_ofNat_of_lt' (by simpa [wordModulus] using addr.isLt)
  apply FirTalos.Concrete.ResidentNat.terminatesWith_conseq
    (stringAllocateCapacity_runs (tail := tail) (addr := UInt32.ofNat addr.value) (b1 := b1)
      hClosed hOomCall hExpCall hAllocCall hAdapt hFound hExpAdapt hExpFound (le_refl _) short ?_)
  · intro _ _ done
    exact ⟨done.1, done.2.1⟩
  refine FirTalos.Concrete.ResidentNat.terminatesWith_conseq raw ?_
  intro _ _ done
  rw [addrNat]
  exact ⟨done.1, done.2, aligned, fit.le, inMem⟩

end FirTalos.Linking
