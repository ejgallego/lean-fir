module

public import FirTalos.Binary.HostedRelease

/-! The match may leave a zero-count closure live while projections read it.
The region tracks the bytes needed for these reads and for the final release.
Its bounds and separation survive the count change. -/

@[expose] public section
set_option autoImplicit false

namespace FirTalos.Linking
open Fir.Wasm.Concrete Fir.Wasm.Concrete.SpecHeap
open Fir.Wasm.Emit.ResidentAllocator (recycleName recycleFunction)
open Wasm FirTalos.Concrete

/-- A live allocation with a canonical header, outside the released blocks. -/
structure ClosureRegion (s : MemoryState) (w : Word32) (hdr : Header) : Prop where
  read : s.readLiveHeader w = .ok hdr
  words : Header.ExactWords s.memory w hdr
  limit : w.value + hdr.allocationBytes.toNat ≤ s.heapCursor
  apart : ∀ x ∈ s.released, Apart ⟨w, hdr.allocationBytes.toNat⟩ x

/-- A call to the recycler in this binary uses the same frontier as the allocator. -/
def ClosureRecycler (sm : Fir.Wasm.Module) (n : Wasm.Module) (g : Nat) : Prop :=
  ∀ {i}, FirTalos.callIndex? sm (.declaration recycleName) = some i →
    ∃ wf, FirTalos.function sm (recycleFunction g) = .ok wf ∧ n.funcs[i]? = some wf

variable {start : Nat} {s u : MemoryState} {w : Word32} {hdr : Header}

theorem ClosureRegion.own (region : ClosureRegion s w hdr) (mirrors : Mirrors start s u)
    {x : Nat} (lo : w.value ≤ x) (hi : x < w.value + hdr.allocationBytes.toNat) :
    Own start s.released x := by
  refine ⟨(mirrors.above region.read).trans lo, fun b mem => ?_⟩
  have := mirrors.least b mem
  rcases region.apart b mem with disjoint | disjoint <;> dsimp only at disjoint
  · left; omega
  · right; omega

theorem ClosureRegion.bytes (region : ClosureRegion s w hdr) (mirrors : Mirrors start s u)
    (x : Nat) (lo : w.value ≤ x) (hi : x < w.value + hdr.allocationBytes.toNat) :
    u.memory.readByte x = s.memory.readByte x := by
  have bound := (MemoryState.PrefixExtension.readLiveHeader_facts _ _ _ region.read).2.2.2.2.2
  exact readByte_of_get (mirrors.bytes x (region.own mirrors lo hi) (by omega)) (by omega)

theorem ClosureRegion.mirrored (region : ClosureRegion s w hdr) (mirrors : Mirrors start s u) :
    u.readLiveHeader w = .ok hdr ∧ Header.ExactWords u.memory w hdr := by
  have least := (MemoryState.PrefixExtension.readLiveHeader_facts _ _ _ region.read).2.2.2.1
  exact ⟨readLiveHeader_of_bytes_eq mirrors.size region.read
      (fun x lo hi => region.bytes mirrors x lo (by omega)),
    exactWords_of_bytes_eq region.words (fun x lo hi => region.bytes mirrors x lo (by omega))⟩

end FirTalos.Linking
