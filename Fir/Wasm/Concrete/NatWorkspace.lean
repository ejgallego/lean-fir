import Fir.Wasm.Concrete.FreshAllocationCorrectness

/-!
# Temporary bytes above the natural arithmetic frontier

The scope starts after any committed allocation. It owns a bounded suffix of
linear memory, with no object header and no allocator operations. Closing the
scope scrubs exactly that range. Extra pages can remain, while the cursor,
released blocks and every byte of the original memory are restored.

This is a specification for the wider arithmetic paths. A caller still needs
to establish a separate address-space budget for the temporary extent.
-/

namespace Fir.Wasm.Concrete

/-- An open scope carries the bound and a frame around its writable range.
The one-past-end address is never stored in a Wasm32 global. -/
structure NatWorkspace (s : MemoryState) (bytes : Nat) where
  budget : s.AddressSpaceBudget bytes
  memory : LinearMemory
  size : memory.size = (s.memory.growToFit (s.heapCursor + bytes)).size
  frame : ∀ i, i < s.heapCursor ∨ s.heapCursor + bytes ≤ i →
    memory[i]? = (s.memory.growToFit (s.heapCursor + bytes))[i]?

namespace NatWorkspace

variable {s : MemoryState} {bytes : Nat}

def start (room : s.AddressSpaceBudget bytes) : NatWorkspace s bytes where
  budget := room
  memory := s.memory.growToFit (s.heapCursor + bytes)
  size := rfl
  frame _ _ := rfl

theorem address_lt (w : NatWorkspace s bytes) (i : Fin bytes) :
    s.heapCursor + i.val < wordModulus :=
  Nat.lt_of_lt_of_le (Nat.add_lt_add_left i.isLt _) w.budget.endWithinAddressSpace

private theorem index (w : NatWorkspace s bytes) (i : Fin bytes) :
    s.heapCursor + i.val < w.memory.size := by
  rw [w.size]
  exact Nat.lt_of_lt_of_le (Nat.add_lt_add_left i.isLt _) (LinearMemory.growToFit_size_ge _ _)

def read (w : NatWorkspace s bytes) (i : Fin bytes) : UInt8 :=
  w.memory[s.heapCursor + i.val]'(w.index i)

def write (w : NatWorkspace s bytes) (i : Fin bytes) (v : UInt8) :
    NatWorkspace s bytes where
  budget := w.budget
  memory := w.memory.set (s.heapCursor + i.val) v (w.index i)
  size := by rw [Array.size_set, w.size]
  frame j outside := by
    rw [Array.getElem?_set_ne _ (by omega)]
    exact w.frame j outside

@[simp] theorem read_write (w : NatWorkspace s bytes) (i : Fin bytes) (v : UInt8) :
    (w.write i v).read i = v := by simp [read, write]

theorem read_write_other (w : NatWorkspace s bytes) (i j : Fin bytes)
    (ne : i ≠ j) (v : UInt8) : (w.write i v).read j = w.read j := by
  exact Array.getElem_set_ne (w.index i) (w.index j) (by omega)

/-- Count down without computing an end address in a machine word. -/
private def scrub (m : LinearMemory) (start : Nat) : Nat → LinearMemory
  | 0 => m
  | n+1 => scrub (m.setIfInBounds (start+n) 0) start n

private theorem scrub_get (m : LinearMemory) (start n i : Nat)
    (fits : start + n ≤ m.size) :
    (scrub m start n)[i]? =
      if start ≤ i ∧ i < start + n then some 0 else m[i]? := by
  induction n generalizing m with
  | zero => rw [scrub, ite_eq_right (by omega)]
  | succ n ih =>
    rw [scrub, ih _ (by simp; omega)]
    by_cases h : start + n = i
    · subst i
      rw [Array.getElem?_setIfInBounds_self_of_lt (by omega)]
      simp
    · rw [Array.getElem?_setIfInBounds_ne h]
      split <;> split <;> first | rfl | omega

def close (w : NatWorkspace s bytes) : MemoryState :=
  { s with memory := scrub w.memory s.heapCursor bytes }

@[simp] theorem cursor (w : NatWorkspace s bytes) : w.close.heapCursor = s.heapCursor := rfl

@[simp] theorem released (w : NatWorkspace s bytes) : w.close.released = s.released := rfl

theorem close_get (w : NatWorkspace s bytes) (i : Nat) :
    w.close.memory[i]? =
      if s.heapCursor ≤ i ∧ i < s.heapCursor + bytes then some 0 else w.memory[i]? :=
  scrub_get w.memory _ _ _ (by rw [w.size]; exact LinearMemory.growToFit_size_ge _ _)

/-- Stronger than a prefix frame. The only possible change is zero-filled
page growth. This also covers workspace reused after an earlier scope. -/
theorem close_eq (w : NatWorkspace s bytes) (valid : s.FrontierInvariant) :
    w.close = { s with memory := s.memory.growToFit (s.heapCursor + bytes) } := by
  suffices w.close.memory = s.memory.growToFit (s.heapCursor + bytes) by
    exact congrArg (fun m => { s with memory := m }) this
  apply Array.ext_getElem?
  intro i
  rw [close_get]
  split
  next h =>
    exact (LinearMemory.growToFit_zero_from _ _ _ valid.unusedZero i h.1
      (Nat.lt_of_lt_of_le h.2 (LinearMemory.growToFit_size_ge _ _))).symm
  next h => exact w.frame i (by omega)

theorem close_eq_self (w : NatWorkspace s bytes) (valid : s.FrontierInvariant)
    (inside : s.heapCursor + bytes ≤ s.memory.size) : w.close = s := by
  rw [w.close_eq valid]
  simp [LinearMemory.growToFit, inside]

theorem close_byte (w : NatWorkspace s bytes) (valid : s.FrontierInvariant)
    (i : Nat) (old : i < s.memory.size) : w.close.memory[i]? = s.memory[i]? := by
  rw [w.close_eq valid]
  simp only [LinearMemory.growToFit]
  split
  · rfl
  · rw [Array.getElem?_append, ite_eq_left old]

theorem close_valid (w : NatWorkspace s bytes) (valid : s.FrontierInvariant) :
    w.close.FrontierInvariant := by
  rw [w.close_eq valid]
  exact ⟨valid.cursorAligned,
    Nat.le_trans (Nat.le_add_right _ _) (LinearMemory.growToFit_size_ge _ _),
    LinearMemory.growToFit_zero_from _ _ _ valid.unusedZero⟩

theorem close_extends (w : NatWorkspace s bytes) (valid : s.FrontierInvariant) :
    s.PrefixExtension w.close := by
  rw [w.close_eq valid]
  refine ⟨Nat.le_refl _, ?_, fun i hi => LinearMemory.readByte_growToFit_before_size
    _ _ _ (Nat.lt_of_lt_of_le hi valid.cursorInBounds)⟩
  simp only [LinearMemory.growToFit]
  split <;> simp

end NatWorkspace
end Fir.Wasm.Concrete
