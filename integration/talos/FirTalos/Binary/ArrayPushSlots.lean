module

public import FirTalos.Binary.LinkerAllocBlock

/-! The shared loop and the exclusive copy both finish the same array of
four-byte slots. Compare their partially filled memory with the host image
one slot at a time, retaining the final slot until after the old array has
been consumed. -/

@[expose] public section

set_option autoImplicit false

namespace FirTalos.Binary.ArrayPushSlots

open Wasm Fir.Wasm.Concrete FirTalos.Concrete FirTalos.Linking

/-- Bytes in destination slots that the copy loop has not written yet. The
range includes the final pushed value slot, which is written after the retain
loop. -/
def deferredSlotBytes (dst : UInt32) (k size x : Nat) : Prop :=
  dst.toNat + headerBytes + 4 * k ≤ x ∧
    x < dst.toNat + headerBytes + 4 * (size + 1)

/-- Equal loads identify each of the four bytes of the word. -/
theorem same_word_bytes {left right : Wasm.Mem} {addr : UInt32}
    (read : left.read32 addr = right.read32 addr) {x : Nat}
    (lo : addr.toNat ≤ x) (hi : x < addr.toNat + 4) : left.bytes x = right.bytes x := by
  let r := x - addr.toNat
  have eq : addr.toNat + r = x := Nat.add_sub_of_le lo
  have small : r < 4 := by omega
  have byte (mem : Wasm.Mem) : mem.bytes x = LinearMemory.byte32 (mem.read32 addr) (8 * r) := by
    have part := mem_write32_byte_inside (mem := mem) (a := addr) (v := mem.read32 addr) small
    rw [ResidentMemoryRel.write32_read32_self, eq] at part
    exact part
  rw [byte left, byte right, read]

/-- Every byte agrees except possibly in one as-yet unwritten slot. -/
structure PendingWord (complete actual : Wasm.Mem) (addr : UInt32) : Prop where
  pages : complete.pages = actual.pages
  other : ∀ x, x < addr.toNat ∨ addr.toNat + 4 ≤ x → complete.bytes x = actual.bytes x

variable {complete actual : Wasm.Mem} {addr value : UInt32}

/-- A common store preserves equality at each byte where it holds already. -/
theorem write32_byte_congr {x : Nat} (same : complete.bytes x = actual.bytes x)
    (pos v : UInt32) : (complete.write32 pos v).bytes x = (actual.write32 pos v).bytes x := by
  by_cases inside : pos.toNat ≤ x ∧ x < pos.toNat + 4
  · exact same_word_bytes (addr := pos) (by rw [ResidentMemoryRel.read32_write32_self,
      ResidentMemoryRel.read32_write32_self]) inside.1 inside.2
  have disjoint : x < pos.toNat ∨ pos.toNat + 4 ≤ x := by omega
  rw [mem_write32_byte_outside disjoint, mem_write32_byte_outside disjoint]
  exact same

theorem PendingWord.write (p : PendingWord complete actual addr) (pos v : UInt32) :
    PendingWord (complete.write32 pos v) (actual.write32 pos v) addr :=
  ⟨p.pages, fun x out => write32_byte_congr (p.other x out) pos v⟩

theorem PendingWord.read (p : PendingWord complete actual addr) (pos : UInt32)
    (out : pos.toNat + 4 ≤ addr.toNat ∨ addr.toNat + 4 ≤ pos.toNat) :
    complete.read32 pos = actual.read32 pos := by
  have same (r : Nat) (lt : r < 4) : complete.bytes (pos.toNat + r) = actual.bytes (pos.toNat + r) :=
    p.other _ (by omega)
  simp only [Wasm.Mem.read32, p.other pos.toNat (by omega), same 1 (by decide), same 2 (by decide),
    same 3 (by decide)]

theorem PendingWord.finish (p : PendingWord complete actual addr)
    (word : complete.read32 addr = value) : actual.write32 addr value = complete := by
  have pages : (actual.write32 addr value).pages = complete.pages := p.pages.symm
  have bytes : (actual.write32 addr value).bytes = complete.bytes := by
    funext x
    by_cases inside : addr.toNat ≤ x ∧ x < addr.toNat + 4
    · exact same_word_bytes (addr := addr) (by rw [ResidentMemoryRel.read32_write32_self, word])
        inside.1 inside.2
    have out : x < addr.toNat ∨ addr.toNat + 4 ≤ x := by omega
    exact (mem_write32_byte_outside out).trans (p.other x out).symm
  exact congrArg₂ Wasm.Mem.mk pages bytes

/-- A single slot advances the copy loop, including when its value is
another occurrence of an already retained object. -/
theorem advance {dst slot : UInt32} {k size : Nat}
    (atSlot : slot.toNat = dst.toNat + headerBytes + 4 * k)
    (word : complete.read32 slot = value)
    (frame : ∀ x, ¬ deferredSlotBytes dst k size x → complete.bytes x = actual.bytes x) :
    ∀ x, ¬ deferredSlotBytes dst (k + 1) size x →
      complete.bytes x = (actual.write32 slot value).bytes x := by
  intro x out
  by_cases inside : slot.toNat ≤ x ∧ x < slot.toNat + 4
  · exact same_word_bytes (addr := slot)
      (by rw [word, ResidentMemoryRel.read32_write32_self]) inside.1 inside.2
  rw [mem_write32_byte_outside (by omega)]
  apply frame
  unfold deferredSlotBytes at *
  omega

/-- At the end of either copy loop only the pushed value remains deferred. -/
theorem pending_last {dst : UInt32} {size : Nat}
    (atSlot : addr.toNat = dst.toNat + headerBytes + 4 * size)
    (pages : complete.pages = actual.pages)
    (frame : ∀ x, ¬ deferredSlotBytes dst size size x → complete.bytes x = actual.bytes x) :
    PendingWord complete actual addr := by
  refine ⟨pages, fun x out => frame x ?_⟩
  unfold deferredSlotBytes
  omega

end FirTalos.Binary.ArrayPushSlots
