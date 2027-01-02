module

public import FirTalos.Binary.ClosureRegion
public import FirTalos.Binary.HostedClosureMatches
public import FirTalos.Binary.HostedIncrement
public import FirTalos.Binary.HeldBlocks
public import FirTalos.Binary.ClosureRegionRelease
public import FirTalos.ClosureReuseHeap

/-! Closure-match count updates have a one-word linked-memory effect. -/

@[expose] public section

set_option autoImplicit false

namespace FirTalos.Linking
open Fir.LeanIR Fir.Wasm.Concrete Fir.Wasm.Concrete.SpecHeap
open Lean Wasm FirTalos.Concrete Fir.Compiler.Primitives

variable {start g : Nat} {R : Store Host → Store Unit → Prop} {ends : Store Host → Prop}

/-- A successful closure-match count update has the corresponding one-word
effect in linked memory and leaves a readable closure region for projections. -/
theorem closureCount_write
    {a : Store Host} {b : Store Unit} {bits count : UInt32} {hdr : Header} {s' : MemoryState}
    (justified : ClosureJustified a [.i32 bits])
    (read : a.host.runtime.heap.readLiveHeader (Word32.ofUInt32 bits) = .ok hdr)
    (wrote : writeLiveHeader a.host.runtime.heap (Word32.ofUInt32 bits)
      { hdr with refCount := count } = .ok s')
    (writing : Writing R ends start g) (rel : R a b) :
    R (replaceHeap a s')
      { b with mem := b.mem.write32 (bits + UInt32.ofNat headerRefCountOffset) count } ∧
      ClosureRegion s' (Word32.ofUInt32 bits) { hdr with refCount := count } := by
  obtain ⟨tables, h, am, memRel, fine⟩ := justified
  obtain ⟨_, _, w, l, c, args, value, live, _⟩ := fine
  obtain ⟨heap, free⟩ := memRel
  have hW : Word32.ofUInt32 bits = w := by
    simp only [objectArg, List.cons.injEq, Value.i32.injEq, and_true] at args
    rw [args, Word32.ofUInt32_ofNat_value]
  obtain ⟨atCell, alive⟩ := Spec.live_ok live
  have mapW : am l = some w := by
    cases value with
    | heap _ _ h _ => exact h
  have map : am l = some (Word32.ofUInt32 bits) := by
    exact mapW.trans (congrArg some hW.symm)
  obtain ⟨_, other, limit, _⟩ := heap.at_live atCell alive map
  cases read.symm.trans other
  have facts := MemoryState.PrefixExtension.readLiveHeader_facts
    a.host.runtime.heap (Word32.ofUInt32 bits) hdr read
  have headerBound : (Word32.ofUInt32 bits).value + headerBytes ≤ a.host.runtime.heap.memory.size := by
    have minimum := facts.2.2.2.1
    have inBounds := facts.2.2.2.2.2
    omega
  have view := writing.store rel
  have lower := StoreView.lower view heap free writing.base
    atCell alive map read wrote (held := []) (by simp)
  obtain ⟨view', keeps⟩ := lower
  have memEq :
      UInt32.ofNat (Word32.ofUInt32 bits).value + UInt32.ofNat headerRefCountOffset =
        bits + UInt32.ofNat headerRefCountOffset := by simp
  have newMemEq :
      b.mem.write32 (UInt32.ofNat (Word32.ofUInt32 bits).value + UInt32.ofNat headerRefCountOffset) count =
        b.mem.write32 (bits + UInt32.ofNat headerRefCountOffset) count := by rw [memEq]
  have fields := headerWrite_fields wrote
  have noAlloc : NoAlloc start a.host.runtime.heap s'
      b.mem (b.mem.write32 (bits + UInt32.ofNat headerRefCountOffset) count) := by
    refine ⟨writeLiveHeader_size wrote headerBound, fields.1, ?_, ?_⟩
    · intro r member
      exact Or.inl (fields.2 ▸ member)
    · simpa [newMemEq] using keeps
  have relation := writing.replace rel noAlloc (by simpa [newMemEq] using view')
  have region : ClosureRegion s' (Word32.ofUInt32 bits) { hdr with refCount := count } := by
    obtain ⟨memory, write, _⟩ := Header.write_spec a.host.runtime.heap.memory
      (Word32.ofUInt32 bits) { hdr with refCount := count } headerBound
    have stateEq : s' = { a.host.runtime.heap with memory := memory } := by
      unfold writeLiveHeader at wrote
      simp only [bind, Except.bind, pure, Except.pure, liftMemory] at wrote
      rw [write] at wrote
      exact (Except.ok.inj wrote).symm
    refine ⟨readLiveHeader_counted read count wrote, ?_, ?_, ?_⟩
    · rw [stateEq]
      exact Header.ExactWords.ofWrite_eq_ok headerBound write
    · rw [fields.1]
      exact limit
    · intro block member
      rw [fields.2] at member
      have apart := free.blocks.live block member l c (Word32.ofUInt32 bits) hdr atCell alive map read
      exact apart.symm
  exact ⟨relation, region⟩

end FirTalos.Linking
