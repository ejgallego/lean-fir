module

public import FirTalos.Binary.RegionHeader
public import Fir.Compiler.ReuseBoundary
public import Fir.Wasm.Concrete.SpecHeapMarks

/-!
# Reading a live array through a linked store

A store view can differ from the host heap at free-list links. Mirroring
the heap relation places the live object in the Wasm memory, so a successful
read refers to the same word even when two slots alias one another.
-/

@[expose] public section

set_option autoImplicit false

namespace FirTalos.Binary.ArraySlotRead

open Wasm Fir.LeanIR Fir.Compiler Fir.Compiler.Primitives
open Fir.Wasm.Concrete Fir.Wasm.Concrete.SpecHeap
open FirTalos.Concrete FirTalos.Linking

variable {tables : ClosureTables} {h : Spec.Heap .bits32} {s : MemoryState}
    {am : AddrMap} {l : Spec.Location} {c : Spec.HeapCell .bits32} {xs : Array (Spec.Value .bits32)}
    {source w : Word32} {hdr : Header} {v : Spec.Value .bits32}

/-- A live mapped object has a canonical header outside the released blocks. -/
theorem region_of_live (mem : MemRel true tables h s am)
    (cell : h[l]? = some c) (live : c.live = true) (map : am l = some source)
    (read : s.readLiveHeader source = .ok hdr) : ClosureRegion s source hdr := by
  obtain ⟨header, read', limit, _⟩ := mem.1.at_live cell live map
  cases read'.symm.trans read
  obtain ⟨_, exactWords, _⟩ := mem.2.headers.header l c source hdr cell live map read
  exact ⟨read, exactWords, limit, fun blk inside =>
    Apart.symm (mem.2.blocks.live blk inside _ _ _ _ cell live map read)⟩

/-- A slot of any live array contains the related word in the linked store. -/
theorem readSlot {start g i : Nat} {a : Store Host} {b : Store Unit}
    (sv : StoreView start g a b)
    (mem : MemRel true tables h a.host.runtime.heap am)
    (cell : h[l]? = some c) (live : c.live = true) (obj : c.object = .array xs)
    (map : am l = some source) (at_ : xs[i]? = some v) (val : SpecObjectRel am w v) :
    b.mem.read32 (UInt32.ofNat (source.value + headerBytes + 4 * i)) = UInt32.ofNat w.value := by
  obtain ⟨u, resident, mirrors⟩ := sv.memory
  have heap := mirrors.heapRel mem.1 mem.2.blocks
  obtain ⟨hdr, _, limit, _, body⟩ := heap.at_live cell live map
  simp only [ObjectRel, obj] at body
  obtain ⟨_, _, _, cap, _, alloc, slots⟩ := body
  obtain ⟨p, read, rel⟩ := slots i v at_
  have eq := SpecHeap.SpecObjectRel.unique val rel
  subst p
  have inside := (Array.getElem?_eq_some_iff.mp at_).1
  have cover : headerBytes + 4 * hdr.aux2.toNat ≤ hdr.allocationBytes.toNat := by
    rw [alloc]
    exact align8_ge _
  have bound : source.value + headerBytes + 4 * i + 3 < u.memory.size := by
    have := heap.frontier.cursorInBounds
    omega
  exact resident.readWord32_eq_read32 bound read

end FirTalos.Binary.ArraySlotRead
