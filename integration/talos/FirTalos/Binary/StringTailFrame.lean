module

public import FirTalos.Binary.ContainerTail
public import FirTalos.Binary.LinkerByteArray
public import FirTalos.Binary.LinkerStringPosRaw

@[expose] public section

namespace FirTalos.Binary.StringTailFrame

open FirTalos.Binary.ContainerTail
open FirTalos.Binary.LinkerByteArray
open FirTalos.Binary.LinkerStringPosRaw

/-- Extensional equality for the concrete page-and-byte memory model. -/
theorem mem_ext {m₁ m₂ : Wasm.Mem} (hp : m₁.pages = m₂.pages)
    (hb : m₁.bytes = m₂.bytes) : m₁ = m₂ := by
  cases m₁
  cases m₂
  simp only [Wasm.Mem.mk.injEq] at *
  exact ⟨hp, hb⟩

/-- A byte copy preserves memory reads outside its destination interval. -/
theorem copyMemBytes_read8_outside (mem : Wasm.Mem) {dst : UInt32}
    {f : Nat → UInt8} {k : Nat} {i : UInt32}
    (fits : dst.toNat + k ≤ UInt32.size)
    (outside : i.toNat < dst.toNat ∨ dst.toNat + k ≤ i.toNat) :
    (copyMemBytes mem dst f k).read8 i = mem.read8 i := by
  unfold Wasm.Mem.read8
  apply copyMemBytes_outside mem fits
  rcases outside with h | h <;> omega

/-- The emitted byte-copy loop has the same exact memory result as the simultaneous
`memmove` model used by the caller contract. -/
theorem copyMemBytes_eq_memmoveMem (mem : Wasm.Mem) {dst src : UInt32} {k : Nat}
    (fits : dst.toNat + k ≤ UInt32.size) :
    copyMemBytes mem dst (fun i => mem.bytes (src.toNat + i)) k = memmoveMem mem dst src k := by
  cases mem with
  | mk pages bytes =>
    unfold memmoveMem
    apply mem_ext
    · simp [copyMemBytes_pages]
    · funext x
      by_cases inside : dst.toNat ≤ x ∧ x < dst.toNat + k
      · have hIndex : x - dst.toNat < k := by omega
        have hIndexEq : dst.toNat + (x - dst.toNat) = x := Nat.add_sub_of_le inside.1
        rw [← hIndexEq, copyMemBytes_inside]
        · simp [inside]
        · exact fits
        · exact hIndex
      · have outside : x < dst.toNat ∨ dst.toNat + k ≤ x := by omega
        rw [copyMemBytes_outside _ fits outside]
        simp [inside]

/-- A `memmove` whose destination ends before the cleared tail preserves tail bytes. -/
theorem memmoveMem_preserves_zeroTail (mem : Wasm.Mem)
    {address cursor endOffset dst src : UInt32} {count : Nat} {i : UInt32}
    (copyEndsBeforeTail : dst.toNat + count ≤ address.toNat + cursor.toNat)
    (insideTail : address.toNat + cursor.toNat ≤ i.toNat ∧
      i.toNat < address.toNat + endOffset.toNat) :
    (memmoveMem (zeroTailFill mem address cursor endOffset) dst src count).read8 i = 0 := by
  unfold Wasm.Mem.read8
  rw [memmoveMem_outside (zeroTailFill mem address cursor endOffset)
    (Or.inr (by omega))]
  exact zeroTailFill_byte mem address cursor endOffset i insideTail

/-- A byte copy wholly before the cleared tail preserves every zero byte in the tail. -/
theorem copyMemBytes_preserves_zeroTail (mem : Wasm.Mem)
    {address cursor endOffset dst : UInt32} {f : Nat → UInt8} {k : Nat} {i : UInt32}
    (copyFits : dst.toNat + k ≤ UInt32.size)
    (copyEndsBeforeTail : dst.toNat + k ≤ address.toNat + cursor.toNat)
    (insideTail : address.toNat + cursor.toNat ≤ i.toNat ∧
      i.toNat < address.toNat + endOffset.toNat) :
    (copyMemBytes (zeroTailFill mem address cursor endOffset) dst f k).read8 i = 0 := by
  rw [copyMemBytes_read8_outside _ copyFits (Or.inr (by omega))]
  exact zeroTailFill_byte mem address cursor endOffset i insideTail

/-- Two sequential byte copies whose destinations end before the cleared tail preserve the
zero-tail bytes at the exact memory passed to the following decrement call. -/
theorem twoCopyMemBytes_preserves_zeroTail (mem : Wasm.Mem)
    {address cursor endOffset dst1 dst2 : UInt32}
    {f1 f2 : Nat → UInt8} {k1 k2 : Nat} {i : UInt32}
    (copy1Fits : dst1.toNat + k1 ≤ UInt32.size)
    (copy1EndsBeforeTail : dst1.toNat + k1 ≤ address.toNat + cursor.toNat)
    (copy2Fits : dst2.toNat + k2 ≤ UInt32.size)
    (copy2EndsBeforeTail : dst2.toNat + k2 ≤ address.toNat + cursor.toNat)
    (insideTail : address.toNat + cursor.toNat ≤ i.toNat ∧
      i.toNat < address.toNat + endOffset.toNat) :
    (copyMemBytes (copyMemBytes (zeroTailFill mem address cursor endOffset) dst1 f1 k1)
      dst2 f2 k2).read8 i = 0 := by
  rw [copyMemBytes_read8_outside _ copy2Fits (Or.inr (by omega))]
  exact copyMemBytes_preserves_zeroTail mem copy1Fits copy1EndsBeforeTail insideTail

end FirTalos.Binary.StringTailFrame
