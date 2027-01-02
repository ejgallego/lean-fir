module

public import FirTalos.Binary.ClosureRegion
public import FirTalos.ResidentArrayReads

/-! Reading a live header through a store view and a partially copied payload. -/

@[expose] public section

set_option autoImplicit false

namespace FirTalos.Linking

open Wasm Fir.Wasm.Concrete
open FirTalos.Concrete FirTalos.ResidentArrayReads

/-- A linked store view transports a live host header into Wasm memory. -/
theorem readHeader {start g : Nat} {a : Store Host} {b : Store Unit}
    {source : Word32} {hdr : Header}
    (sv : StoreView start g a b)
    (region : ClosureRegion a.host.runtime.heap source hdr) :
    HeaderAt b.mem (UInt32.ofNat source.value) hdr := by
  obtain ⟨t, resident, mirrors⟩ := sv.memory
  obtain ⟨_, exactWords⟩ := region.mirrored mirrors
  obtain ⟨_, _, _, minimum, _, _⟩ :=
    MemoryState.PrefixExtension.readLiveHeader_facts _ _ _ region.read
  have bound : source.value + headerBytes ≤ t.memory.size := by
    calc
      source.value + headerBytes ≤ source.value + hdr.allocationBytes.toNat :=
        Nat.add_le_add_left minimum _
      _ ≤ a.host.runtime.heap.heapCursor := region.limit
      _ = t.heapCursor := mirrors.cursor.symm
      _ ≤ t.memory.size := mirrors.frontier.cursorInBounds
  exact FirTalos.ResidentArrayReads.headerAt resident exactWords
    bound

end FirTalos.Linking

namespace FirTalos.ResidentArrayReads

open Wasm Fir.Wasm.Concrete FirTalos.Concrete

/-- A header proof transfers across a byte frame that covers its eight words. -/
theorem HeaderAt.of_bytes_eq {mem mem' : Wasm.Mem} {addr : UInt32} {hdr : Header}
    (cap : mem.pages * wasmPageBytes ≤ UInt32.size)
    (pages : mem'.pages = mem.pages)
    (hAt : HeaderAt mem addr hdr)
    (bytes : ∀ x, addr.toNat ≤ x → x < addr.toNat + headerBytes →
      mem'.bytes x = mem.bytes x) :
    HeaderAt mem' addr hdr := by
  refine ⟨?_, ?_⟩
  · rw [pages]
    exact hAt.bound
  · intro i w word
    have iLt : i < 8 := by simpa [Header.words] using (List.getElem?_eq_some_iff.mp word).1
    have addrEq : addr + UInt32.ofNat (4 * i) = UInt32.ofNat (addr.toNat + 4 * i) := by
      rw [UInt32.ofNat_add, UInt32.ofNat_toNat]
    have hHeaderBytes : headerBytes = 32 := rfl
    have bound := hAt.bound.trans cap
    have nLt : addr.toNat + 4 * i < UInt32.size := by omega
    have old := hAt.word i w word
    rw [addrEq] at old
    rw [addrEq, FirTalos.Resident.Reuse.read32_congr nLt
      (fun x lo hi => bytes x (by omega) (by omega))]
    exact old

end FirTalos.ResidentArrayReads
