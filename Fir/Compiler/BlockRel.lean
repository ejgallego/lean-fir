module

public import Fir.Compiler.HeapHeadroom

/-!
# Memory use of allocating helpers

The source heap does not record spare capacity, so a source object does not
determine the size of its block. `BlockRel` relates an object to the sizes that
an emitted helper may choose for a new block. A helper proves this relation for
its block. The two halves of `Contract.Frugal` then follow.

This is a relation on new blocks and not an invariant of the heap: `Array.pop`
shrinks the contents and keeps the block.
-/

@[expose] public section

namespace Fir.Wasm.Concrete.SpecHeap

open Fir.LeanIR Fir.Compiler Fir.Compiler.Contract

/-- `BlockRel asked obj size`: a helper may put `obj` into a new block of `size`
bytes, when the program asked for `asked` bytes of capacity. -/
inductive BlockRel : Nat → Spec.HeapObject .bits32 → Nat → Prop where
  | exact (obj) : BlockRel 0 obj (cellBytes obj)
  | string (s : String) {cap : Nat} (grown : cap ≤ 2 * s.utf8ByteSize ∨ cap ≤ 20) :
      BlockRel 0 (.string s) (align8 (headerBytes + cap))
  | array (xs) {cap asked : Nat} (grown : 4 * cap ≤ 8 * xs.size + asked) :
      BlockRel asked (.array xs) (align8 (headerBytes + 4 * cap))
  | byteArray (b) {cap asked : Nat} (grown : cap ≤ 2 * b.size + asked) :
      BlockRel asked (.byteArray b) (align8 (headerBytes + cap))

/-- The charge of the contract, and the request, pay for the block. -/
theorem BlockRel.charged {asked size obj} (rel : BlockRel asked obj size) :
    size ≤ objectBytes obj + asked := by
  cases rel with
  | exact => exact cellBytes_le obj
  | string s grown => simp only [align8, objectBytes, headerBytes]; omega
  | array xs grown => simp only [align8, objectBytes, headerBytes]; omega
  | byteArray b grown => simp only [align8, objectBytes, headerBytes]; omega

/-- If the run has room for the result, the block fits. -/
theorem BlockRel.fits {asked size obj cursor} {h : Spec.Heap .bits32} (rel : BlockRel asked obj size)
    (room : cursor + heapBytes (Spec.alloc h obj).1 + asked ≤ wordModulus + heapBytes h) :
    cursor + size ≤ wordModulus := by
  have := rel.charged
  rw [heapBytes_alloc] at room
  omega

/-- Allocating the block stays within the charge. -/
theorem BlockRel.spends {asked size obj cursor} {h : Spec.Heap .bits32} (rel : BlockRel asked obj size) :
    cursor + size + heapBytes h ≤ cursor + heapBytes (Spec.alloc h obj).1 + asked := by
  have := rel.charged
  rw [heapBytes_alloc]
  omega

/-- `String.append` and `pushn` on an exclusive string whose capacity `cap` is
too small for the result: the new capacity is `cap` plus the new length. -/
theorem BlockRel.grown (s : String) {cap : Nat} (small : cap < s.utf8ByteSize) :
    BlockRel 0 (.string s) (align8 (headerBytes + (cap + s.utf8ByteSize))) :=
  .string s (.inl (by omega))

end Fir.Wasm.Concrete.SpecHeap
