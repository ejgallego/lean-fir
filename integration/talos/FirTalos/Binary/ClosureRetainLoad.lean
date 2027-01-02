module

public import FirTalos.Binary.ClosureRegion
public import FirTalos.Binary.HostedView
public import FirTalos.Binary.LinkerClosureRead
public import FirTalos.ClosureReuseHeap
import all FirTalos.Binary.LinkerClosureRead

@[expose] public section

set_option autoImplicit false

namespace FirTalos.Linking
open Fir.LeanIR Fir.Wasm.Concrete Fir.Wasm.Concrete.SpecHeap
open Wasm Fir.Wasm Fir.Compiler.Primitives FirTalos.Concrete
open private readClosureCapture_transport from FirTalos.Binary.LinkerClosureRead

/-- A live, object-valued capture read from the snapshot is still in bounds
and has the same value in the linked memory used by each retain-fold step. -/
theorem closureRetain_load
    {a : Store Host} {b : Store Unit} {start g : Nat}
    {s₀ : MemoryState} {hdr : Header} {bits : UInt32}
    {tables : ClosureTables} {h : Spec.Heap .bits32} {am : AddrMap}
    {l : Spec.Location} {cell : Spec.HeapCell .bits32}
    {k : AbiKind} {w : Word32} {j : Nat}
    (view : StoreView start g a b)
    (live : MemRel true tables h a.host.runtime.heap am)
    (mapped : am l = some (Word32.ofUInt32 bits))
    (alive : Spec.live h l = .ok cell)
    (stable : Untouched s₀ hdr l (Word32.ofUInt32 bits) h a.host.runtime.heap)
    (inside : headerBytes + captureSlotBytes * (j + 1) ≤ hdr.allocationBytes.toNat)
    (kind : k.isObjectField = true)
    (read : s₀.memory.readClosureCapture
      (closureCaptureAddress (Word32.ofUInt32 bits).value j) k = .ok (.word32 w)) :
    let off := UInt32.ofNat (headerBytes + captureSlotBytes * j)
    bits.toNat + off.toNat + 4 ≤ b.mem.pages * 65536 ∧
      b.mem.read32 (bits + off) = UInt32.ofNat w.value := by
  obtain ⟨target, memRel, mirrors⟩ := view.memory
  obtain ⟨atCell, cellLive⟩ := spec_live_iff.mp alive
  have heapRel : HeapRel tables h a.host.runtime.heap am := live.heap
  have free : Free a.host.runtime.heap.released h a.host.runtime.heap am := live.2
  obtain ⟨actualHdr, actualRead, limit, _, _⟩ := heapRel.at_live atCell cellLive mapped
  obtain ⟨⟨stableHdr, stableRead, shape⟩, stableBytes⟩ := stable cell atCell cellLive
  cases actualRead.symm.trans stableRead
  have allocEq : actualHdr.allocationBytes = hdr.allocationBytes := by
    have := congrArg (fun x : Header => x.allocationBytes) shape
    simpa using this
  have canonical := free.headers.header l cell (Word32.ofUInt32 bits) actualHdr
    atCell cellLive mapped actualRead
  have region : ClosureRegion a.host.runtime.heap (Word32.ofUInt32 bits) actualHdr := by
    refine ⟨actualRead, canonical.2.1, limit, ?_⟩
    intro block blockMem
    exact (free.blocks.live block blockMem l cell (Word32.ofUInt32 bits) actualHdr
      atCell cellLive mapped actualRead).symm
  have frame : ∀ offset, offset < 8 →
      target.memory.readByte
          (closureCaptureAddress (Word32.ofUInt32 bits).value j + offset) =
        s₀.memory.readByte (closureCaptureAddress (Word32.ofUInt32 bits).value j + offset) := by
    intro offset offsetLt
    have regionLow : (Word32.ofUInt32 bits).value ≤
        closureCaptureAddress (Word32.ofUInt32 bits).value j + offset := by
      simp only [closureCaptureAddress, captureSlotBytes_eq]
      omega
    have hostLow : (Word32.ofUInt32 bits).value + headerBytes ≤
        closureCaptureAddress (Word32.ofUInt32 bits).value j + offset := by
      simp only [closureCaptureAddress, captureSlotBytes_eq]
      omega
    have highSource : closureCaptureAddress (Word32.ofUInt32 bits).value j + offset <
        (Word32.ofUInt32 bits).value + hdr.allocationBytes.toNat := by
      have offsetInSlot : headerBytes + captureSlotBytes * j + offset <
          headerBytes + captureSlotBytes * (j + 1) := by
        simp only [captureSlotBytes_eq]
        omega
      unfold closureCaptureAddress
      omega
    have high : closureCaptureAddress (Word32.ofUInt32 bits).value j + offset <
        (Word32.ofUInt32 bits).value + actualHdr.allocationBytes.toNat := by
      rw [allocEq]
      exact highSource
    exact (region.bytes mirrors _ regionLow high).trans (stableBytes _ hostLow highSource)
  have readTarget : target.memory.readClosureCapture
      (closureCaptureAddress (Word32.ofUInt32 bits).value j) k = .ok (.word32 w) := by
    rw [LinearMemory.readClosureCapture_of_byteFrame s₀.memory
      target.memory _ k frame, read]
  have offsetLt : headerBytes + captureSlotBytes * j < UInt32.size := by
    have allocLt : hdr.allocationBytes.toNat < UInt32.size := UInt32.toNat_lt _
    have slotLt : headerBytes + captureSlotBytes * j <
        headerBytes + captureSlotBytes * (j + 1) := by
      simp only [captureSlotBytes_eq]
      omega
    exact lt_trans slotLt (lt_of_le_of_lt inside allocLt)
  have objectKind : k.valueType = .i32 := by
    cases k <;> simp [AbiKind.isObjectField, AbiKind.valueType] at kind ⊢
  have transported := readClosureCapture_transport (s := target) (mem := b.mem)
    (a := Word32.ofUInt32 bits) (index := j) (actualKind := k) (result := k)
    (lane := .word32 w) memRel (by simp [AbiKind.refines]) offsetLt readTarget
  rw [objectKind] at transported
  have wordEq : UInt32.ofNat (Word32.ofUInt32 bits).value = bits := by
    simp [Word32.ofUInt32]
  rw [wordEq] at transported
  obtain ⟨bound, valueEq⟩ := transported
  refine ⟨bound, ?_⟩
  simpa [physicalOfLane] using valueEq.symm

end FirTalos.Linking
