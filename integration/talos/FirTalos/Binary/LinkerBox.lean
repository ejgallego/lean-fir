module

public import Batteries.Tactic.OpenPrivate
public import Fir.Wasm.Emit.ResidentScalarBox
public import Fir.Wasm.Emit.ResidentFloat
public import Fir.Wasm.Concrete.BoxingCorrectness
public import FirTalos.ConcreteResidentFloat
public import FirTalos.Binary.LinkerAllocBlock
import all Fir.Wasm.Emit.ResidentScalarBox
import all Fir.Wasm.Emit.ResidentAllocator
import all Fir.Wasm.Emit.ResidentFloat

/-!
# Boxing operations for the linking theorem (`.box scalar result`)

Proves `Wasm.TerminatesWith` (reuse, bump, and OOM exhaustion) and
`Linking.Operation` across **all 7 `BoxedScalarKind`s** and **all 9 emitted
resident box functions** (`ResidentScalarBox.boxUInt8Function`,
`boxUInt16Function`, `boxUInt16TaggedFunction`, `boxUInt32Function`,
`boxUInt64Function`, `boxUInt64ObjectFunction`, `boxUSizeFunction`,
`ResidentFloat.float32BoxFunction`, and `ResidentFloat.boxFunction`):

1. **Tagged non-allocating kinds (`.uint8`, `.uint16`):**
   - `boxUInt8_runs`, `boxUInt16_runs`, `boxUInt16Tagged_runs` prove exact
     agreement with `boxScalar` whenever the `.i32` operand fits the narrow
     width (`bits.toNat < 256` for `.uint8`, `bits.toNat < 65536` for `.uint16`;
     plus `0 < b.mem.pages` for `.uint16` due to `retypeRaw` scratch word 0).
   - **Host-vs-resident discrepancy witnesses (`boxUInt8_mismatch_256`,
     `boxUInt16_mismatch_65536`):** Because `decodeBoxedScalar` truncates `.i32`
     operands modulo `256`/`65536` while `boxUInt8Function`/`boxUInt16Function`
     compute `2 * bits + 1` without masking, unguarded `boxReuse` and `boxStep`
     return `.i32 1` on `256`/`65536` whereas the emitted helpers
     return `.i32 513`/`.i32 131073`. On every `SpecValueRel`-justified call,
     `bits.toNat < 256` / `< 65536` holds. The strict guard accepts only these
     calls (`Justified.box_range`).
2. **Heap-allocating kinds (`.uint32`, `.uint64`, `.usize`, `.float32`, `.float`):**
   - `boxUInt32_runs`, `boxUInt64_runs`, `boxUInt64Object_runs`, `boxUSize_runs`,
     `boxFloat32_runs`, and `boxFloat_runs` reuse `FreeListsCode.alloc_reuse`,
     `FreeListsCode.alloc_bump`, and `FreeListsCode.alloc_oom` directly to prove
     exact reuse, bump allocation, and OOM exhaustion (`setFrontierStore _ g
     oomFrontierMark` + `"unreachable"`).
   - `storeView_box_reuse` and `storeView_box_bump` prove preservation of
     `StoreView start g` (`ResidentMemoryRel`, `Mirrors`, `FreeLists`,
     frontier global), `zeroAfter`, `FrontierInvariant`, panic-report bytes
     `[heapBase .. start)`, and all non-frontier globals.
3. **Unified `Linking.Operation` (`operation_box`):**
   - Gives `Operation m n env R view full ends z k [.call i]` under the store
     interface. The range of the narrow cases comes from the strict guard.
     See `bugs/FIR-BUG-wasm-none-narrow-box-justification.md`.
-/

@[expose] public section

set_option autoImplicit false

namespace FirTalos.Linking

open Wasm Fir.Wasm Fir.Wasm.Concrete Fir.Wasm.Emit
open FirTalos.Concrete FirTalos.Concrete.ResidentAllocator FirTalos.Correctness
  FirTalos.ExecSteps FirTalos.Resident.Reuse

open private u32 valueParam rawLocal addressLocal savedScratchLocal objectResultLocal
  storeAddress32 storeAddress64 retypeRaw returnRetypedUInt8Raw
  heapUInt32BoxBody heapUInt64BoxBody heapUSizeBoxBody
  exactObjectResultAlias
  from Fir.Wasm.Emit.ResidentScalarBox

private theorem mem_ext {m1 m2 : Wasm.Mem}
    (hp : m1.pages = m2.pages) (hb : ∀ k, m1.bytes k = m2.bytes k) : m1 = m2 := by
  cases m1; cases m2; simp only [Wasm.Mem.mk.injEq] at *; exact ⟨hp, funext hb⟩

/-! ## 1. Canonical 40-byte box memory writes and shared WP helpers -/

/-- Canonical 40-byte heap box written at `addr` in Talos linear memory:
8 common header words (`kind = .boxed`, `flags = liveFlag`, `refCount = 1`,
`allocationBytes = 40`, `aux0 = scalar.kind.code`,
`aux1 = scalar.kind.payloadBytes`, `aux2 = 0`, `aux3 = 0`) followed by the
64-bit `scalar.payload` at `addr + 32`. -/
def writeBoxBytes (mem : Wasm.Mem) (addr : UInt32) (scalar : BoxedScalar) : Wasm.Mem :=
  let m0 := mem.write32 (addr + UInt32.ofNat headerKindOffset) ObjectKind.boxed.code
  let m1 := m0.write32 (addr + UInt32.ofNat headerFlagsOffset) liveFlag
  let m2 := m1.write32 (addr + UInt32.ofNat headerRefCountOffset) 1
  let m3 := m2.write32 (addr + UInt32.ofNat headerAllocationBytesOffset)
    (UInt32.ofNat (headerBytes + boxedPayloadBytes))
  let m4 := m3.write32 (addr + UInt32.ofNat headerAux0Offset) scalar.kind.code
  let m5 := m4.write32 (addr + UInt32.ofNat headerAux1Offset)
    (UInt32.ofNat scalar.kind.payloadBytes)
  let m6 := m5.write32 (addr + UInt32.ofNat headerAux2Offset) 0
  let m7 := m6.write32 (addr + UInt32.ofNat headerAux3Offset) 0
  m7.write64 (addr + UInt32.ofNat headerBytes) scalar.payload

@[simp] theorem writeBoxBytes_pages (mem : Wasm.Mem) (addr : UInt32) (scalar : BoxedScalar) :
    (writeBoxBytes mem addr scalar).pages = mem.pages := rfl

private theorem bytes_write64_of_disjoint (mem : Wasm.Mem) (addr : UInt32) (val : UInt64)
    (n : Nat) (out : n < addr.toNat ∨ addr.toNat + 8 ≤ n) :
    (mem.write64 addr val).bytes n = mem.bytes n := by
  have ne0 : n ≠ addr.toNat := by omega
  have ne1 : n ≠ addr.toNat + 1 := by omega
  have ne2 : n ≠ addr.toNat + 2 := by omega
  have ne3 : n ≠ addr.toNat + 3 := by omega
  have ne4 : n ≠ addr.toNat + 4 := by omega
  have ne5 : n ≠ addr.toNat + 5 := by omega
  have ne6 : n ≠ addr.toNat + 6 := by omega
  have ne7 : n ≠ addr.toNat + 7 := by omega
  simp [Wasm.Mem.write64, ne0, ne1, ne2, ne3, ne4, ne5, ne6, ne7]

theorem writeBoxBytes_outside (mem : Wasm.Mem) {addr : UInt32} {scalar : BoxedScalar} {n : Nat}
    (hFit : addr.toNat + 40 ≤ UInt32.size)
    (out : n < addr.toNat ∨ addr.toNat + 40 ≤ n) :
    (writeBoxBytes mem addr scalar).bytes n = mem.bytes n := by
  have hU32Sz : UInt32.size = 4294967296 := rfl
  have addToNat (off : Nat) (hOff : off ≤ 32) :
      (addr + UInt32.ofNat off).toNat = addr.toNat + off := by
    rw [UInt32.toNat_add, UInt32.toNat_ofNat_of_lt' (by omega)]
    exact Nat.mod_eq_of_lt (by omega)
  have hDisj32 (m : Wasm.Mem) (off : Nat) (hOff : off ≤ 28) (v : UInt32) :
      (m.write32 (addr + UInt32.ofNat off) v).bytes n = m.bytes n := by
    apply ResidentMemoryRel.bytes_write32_of_disjoint
    rw [addToNat off (by omega)]; omega
  unfold writeBoxBytes
  rw [bytes_write64_of_disjoint _ _ _ _ (by rw [addToNat headerBytes (by decide)]; unfold headerBytes; omega)]
  rw [hDisj32 _ headerAux3Offset (by decide), hDisj32 _ headerAux2Offset (by decide),
    hDisj32 _ headerAux1Offset (by decide), hDisj32 _ headerAux0Offset (by decide),
    hDisj32 _ headerAllocationBytesOffset (by decide), hDisj32 _ headerRefCountOffset (by decide),
    hDisj32 _ headerFlagsOffset (by decide), hDisj32 _ headerKindOffset (by decide)]

theorem writeBoxBytes_eq_writeHeader_write64 (mem : Wasm.Mem) (addr : UInt32)
    (scalar : BoxedScalar) :
    writeBoxBytes mem addr scalar =
      (ResidentMemoryRel.writeUInt32sMemory mem addr
        (Header.forAllocation .boxed (align8 (headerBytes + boxedPayloadBytes)) false
          scalar.kind.code (UInt32.ofNat scalar.kind.payloadBytes)).words).write64
        (addr + UInt32.ofNat headerBytes) scalar.payload := by
  have hStep (a : UInt32) (c : Nat) :
      a + UInt32.ofNat c + 4 = a + UInt32.ofNat (c + 4) := by
    rw [UInt32.add_assoc]; exact congrArg (a + ·) (UInt32.ofNat_add c 4).symm
  have hA4 : addr + 4 = addr + UInt32.ofNat 4 := rfl
  have hA8 : addr + 4 + 4 = addr + UInt32.ofNat 8 := by rw [hA4, hStep]
  have hA12 : addr + 4 + 4 + 4 = addr + UInt32.ofNat 12 := by rw [hA8, hStep]
  have hA16 : addr + 4 + 4 + 4 + 4 = addr + UInt32.ofNat 16 := by rw [hA12, hStep]
  have hA20 : addr + 4 + 4 + 4 + 4 + 4 = addr + UInt32.ofNat 20 := by rw [hA16, hStep]
  have hA24 : addr + 4 + 4 + 4 + 4 + 4 + 4 = addr + UInt32.ofNat 24 := by rw [hA20, hStep]
  have hA28 : addr + 4 + 4 + 4 + 4 + 4 + 4 + 4 = addr + UInt32.ofNat 28 := by rw [hA24, hStep]
  have hSz : align8 (headerBytes + boxedPayloadBytes) = 40 := rfl
  have hSz2 : headerBytes + boxedPayloadBytes = 40 := rfl
  rw [hSz]
  unfold writeBoxBytes Header.forAllocation Header.words Header.flags
    ResidentMemoryRel.writeUInt32sMemory
  dsimp only [ResidentMemoryRel.writeUInt32sMemory]
  rw [hSz2, hA28, hA24, hA20, hA16, hA12, hA8, hA4]
  simp only [headerKindOffset, headerFlagsOffset, headerRefCountOffset,
    headerAllocationBytesOffset, headerAux0Offset, headerAux1Offset,
    headerAux2Offset, headerAux3Offset, show UInt32.ofNat 0 = (0 : UInt32) from rfl,
    UInt32.add_zero]
  rfl

/-- Helper: writing a 32-bit low word + 32-bit zero high word equals `write64`
of `low.toUInt64` (used by `boxUInt32Function` and `float32BoxFunction`). -/
private theorem write32_pair_zero_eq_write64 (mem : Wasm.Mem) (addr low : UInt32)
    (hFit : addr.toNat + 8 ≤ UInt32.size) :
    ((mem.write32 addr low).write32 (addr + 4) 0) = mem.write64 addr low.toUInt64 := by
  have hU32Sz : UInt32.size = 4294967296 := rfl
  have hHigh : (addr + 4).toNat = addr.toNat + 4 := by
    rw [UInt32.toNat_add]; change (addr.toNat + 4) % 4294967296 = addr.toNat + 4; omega
  have hPair := ResidentMemoryRel.write64_eq_write32_pair mem addr (addr + 4) low.toUInt64 hHigh
  have hLo : low.toUInt64.toUInt32 = low := by
    apply UInt32.toNat_inj.mp
    simp only [UInt64.toNat_toUInt32, UInt32.toNat_toUInt64]
    exact Nat.mod_eq_of_lt low.toNat_lt
  have hHi : (low.toUInt64 >>> 32).toUInt32 = 0 := by
    apply UInt32.toNat_inj.mp
    simp only [UInt64.toNat_toUInt32, UInt64.toNat_shiftRight, UInt32.toNat_toUInt64,
      UInt64.reduceToNat, Nat.reduceMod, Nat.shiftRight_eq_div_pow, Nat.reducePow]
    have := low.toNat_lt
    have : low.toNat / 4294967296 = 0 := Nat.div_eq_of_lt (by omega)
    simp [this]
  rw [hPair, hLo, hHi]

/-- Helper: overwriting a previously zeroed 40-byte region with 6 header words
and a 64-bit payload produces the exact same memory as `writeBoxBytes`
(used by `ResidentFloat.boxFunction`). -/
private theorem zero40_then_float_eq_writeBoxBytes (mem : Wasm.Mem) (addr : UInt32) (bits : UInt64)
    (hFit : addr.toNat + 40 ≤ UInt32.size) :
    let z0 := mem.write32 (addr + 0) 0
    let z1 := z0.write32 (addr + 4) 0
    let z2 := z1.write32 (addr + 8) 0
    let z3 := z2.write32 (addr + 12) 0
    let z4 := z3.write32 (addr + 16) 0
    let z5 := z4.write32 (addr + 20) 0
    let z6 := z5.write32 (addr + 24) 0
    let z7 := z6.write32 (addr + 28) 0
    let z8 := z7.write32 (addr + 32) 0
    let z9 := z8.write32 (addr + 36) 0
    let h0 := z9.write32 (addr + 0) ObjectKind.boxed.code
    let h1 := h0.write32 (addr + 4) liveFlag
    let h2 := h1.write32 (addr + 8) 1
    let h3 := h2.write32 (addr + 12) 40
    let h4 := h3.write32 (addr + 16) ResidentFloat.floatBoxMarker
    let h5 := h4.write32 (addr + 20) 8
    h5.write64 (addr + 32) bits = writeBoxBytes mem addr (.float bits) := by
  have hU32Sz : UInt32.size = 4294967296 := rfl
  have addToNat (off : Nat) (hOff : off ≤ 36) :
      (addr + UInt32.ofNat off).toNat = addr.toNat + off := by
    rw [UInt32.toNat_add, UInt32.toNat_ofNat_of_lt' (by omega)]
    exact Nat.mod_eq_of_lt (by omega)
  refine mem_ext (by simp [writeBoxBytes_pages, ResidentMemoryRel.write32_pages, Wasm.Mem.write64]) fun k => ?_
  have hW32 (m : Wasm.Mem) (off : Nat) (hOff : off ≤ 36) (v : UInt32)
      (hOut : k < addr.toNat + off ∨ addr.toNat + off + 4 ≤ k) :
      (m.write32 (addr + UInt32.ofNat off) v).bytes k = m.bytes k := by
    apply ResidentMemoryRel.bytes_write32_of_disjoint
    rw [addToNat off hOff]; omega
  have hW64 (m : Wasm.Mem) (v : UInt64)
      (hOut : k < addr.toNat + 32 ∨ addr.toNat + 40 ≤ k) :
      (m.write64 (addr + UInt32.ofNat 32) v).bytes k = m.bytes k := by
    apply bytes_write64_of_disjoint
    rw [addToNat 32 (by decide)]; omega
  have hSame32 (m1 m2 : Wasm.Mem) (off : Nat) (hOff : off ≤ 36) (v : UInt32)
      (hIn : addr.toNat + off ≤ k ∧ k < addr.toNat + off + 4) :
      (m1.write32 (addr + UInt32.ofNat off) v).bytes k =
      (m2.write32 (addr + UInt32.ofNat off) v).bytes k := by
    have ha := addToNat off hOff
    have hCases : k = addr.toNat + off ∨ k = addr.toNat + off + 1 ∨
        k = addr.toNat + off + 2 ∨ k = addr.toNat + off + 3 := by omega
    rcases hCases with rfl | rfl | rfl | rfl <;>
      · simp only [Wasm.Mem.write32, ha]; split_ifs <;> rfl
  have hSame64 (m1 m2 : Wasm.Mem) (v : UInt64)
      (hIn : addr.toNat + 32 ≤ k ∧ k < addr.toNat + 40) :
      (m1.write64 (addr + UInt32.ofNat 32) v).bytes k =
      (m2.write64 (addr + UInt32.ofNat 32) v).bytes k := by
    have ha := addToNat 32 (by decide)
    have hCases : k = addr.toNat + 32 ∨ k = addr.toNat + 33 ∨
        k = addr.toNat + 34 ∨ k = addr.toNat + 35 ∨
        k = addr.toNat + 36 ∨ k = addr.toNat + 37 ∨
        k = addr.toNat + 38 ∨ k = addr.toNat + 39 := by omega
    rcases hCases with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
      · simp only [Wasm.Mem.write64, ha]; split_ifs <;> rfl
  unfold writeBoxBytes
  simp only [BoxedScalar.kind, BoxedScalarKind.code, BoxedScalarKind.payloadBytes,
    BoxedScalar.payload, ResidentFloat.floatBoxMarker, headerKindOffset, headerFlagsOffset,
    headerRefCountOffset, headerAllocationBytesOffset, headerAux0Offset, headerAux1Offset,
    headerAux2Offset, headerAux3Offset, headerBytes, boxedPayloadBytes,
    show (0 : UInt32) = UInt32.ofNat 0 from rfl, show (4 : UInt32) = UInt32.ofNat 4 from rfl,
    show (8 : UInt32) = UInt32.ofNat 8 from rfl, show (12 : UInt32) = UInt32.ofNat 12 from rfl,
    show (16 : UInt32) = UInt32.ofNat 16 from rfl, show (20 : UInt32) = UInt32.ofNat 20 from rfl,
    show (24 : UInt32) = UInt32.ofNat 24 from rfl, show (28 : UInt32) = UInt32.ofNat 28 from rfl,
    show (32 : UInt32) = UInt32.ofNat 32 from rfl, show (36 : UInt32) = UInt32.ofNat 36 from rfl]
  by_cases hIn : addr.toNat ≤ k ∧ k < addr.toNat + 40
  · by_cases h32 : addr.toNat + 32 ≤ k
    · exact hSame64 _ _ bits ⟨h32, hIn.2⟩
    · rw [hW64 _ bits (.inl (by omega)), hW64 _ bits (.inl (by omega))]
      by_cases h28 : addr.toNat + 28 ≤ k
      · rw [hW32 _ 20 (by decide) _ (.inr (by omega)), hW32 _ 16 (by decide) _ (.inr (by omega)),
          hW32 _ 12 (by decide) _ (.inr (by omega)), hW32 _ 8 (by decide) _ (.inr (by omega)),
          hW32 _ 4 (by decide) _ (.inr (by omega)), hW32 _ 0 (by decide) _ (.inr (by omega)),
          hW32 _ 36 (by decide) _ (.inl (by omega)), hW32 _ 32 (by decide) _ (.inl (by omega))]
        exact hSame32 _ _ 28 (by decide) _ ⟨h28, by omega⟩
      · rw [hW32 _ 28 (by decide) _ (.inl (by omega))]
        by_cases h24 : addr.toNat + 24 ≤ k
        · rw [hW32 _ 20 (by decide) _ (.inr (by omega)), hW32 _ 16 (by decide) _ (.inr (by omega)),
            hW32 _ 12 (by decide) _ (.inr (by omega)), hW32 _ 8 (by decide) _ (.inr (by omega)),
            hW32 _ 4 (by decide) _ (.inr (by omega)), hW32 _ 0 (by decide) _ (.inr (by omega)),
            hW32 _ 36 (by decide) _ (.inl (by omega)), hW32 _ 32 (by decide) _ (.inl (by omega)),
            hW32 _ 28 (by decide) _ (.inl (by omega))]
          exact hSame32 _ _ 24 (by decide) _ ⟨h24, by omega⟩
        · rw [hW32 _ 24 (by decide) _ (.inl (by omega))]
          by_cases h20 : addr.toNat + 20 ≤ k
          · exact hSame32 _ _ 20 (by decide) _ ⟨h20, by omega⟩
          · rw [hW32 _ 20 (by decide) _ (.inl (by omega)), hW32 _ 20 (by decide) _ (.inl (by omega))]
            by_cases h16 : addr.toNat + 16 ≤ k
            · exact hSame32 _ _ 16 (by decide) _ ⟨h16, by omega⟩
            · rw [hW32 _ 16 (by decide) _ (.inl (by omega)), hW32 _ 16 (by decide) _ (.inl (by omega))]
              by_cases h12 : addr.toNat + 12 ≤ k
              · exact hSame32 _ _ 12 (by decide) _ ⟨h12, by omega⟩
              · rw [hW32 _ 12 (by decide) _ (.inl (by omega)), hW32 _ 12 (by decide) _ (.inl (by omega))]
                by_cases h8 : addr.toNat + 8 ≤ k
                · exact hSame32 _ _ 8 (by decide) _ ⟨h8, by omega⟩
                · rw [hW32 _ 8 (by decide) _ (.inl (by omega)), hW32 _ 8 (by decide) _ (.inl (by omega))]
                  by_cases h4 : addr.toNat + 4 ≤ k
                  · exact hSame32 _ _ 4 (by decide) _ ⟨h4, by omega⟩
                  · rw [hW32 _ 4 (by decide) _ (.inl (by omega)), hW32 _ 4 (by decide) _ (.inl (by omega))]
                    exact hSame32 _ _ 0 (by decide) _ ⟨hIn.1, by omega⟩
  · have hOutOff (off : Nat) (hOff : off ≤ 36) :
        k < addr.toNat + off ∨ addr.toNat + off + 4 ≤ k := by omega
    rw [hW64 _ bits (by omega), hW64 _ bits (by omega),
      hW32 _ 28 (by decide) _ (hOutOff 28 (by decide)),
      hW32 _ 24 (by decide) _ (hOutOff 24 (by decide)),
      hW32 _ 20 (by decide) _ (hOutOff 20 (by decide)),
      hW32 _ 20 (by decide) _ (hOutOff 20 (by decide)),
      hW32 _ 16 (by decide) _ (hOutOff 16 (by decide)),
      hW32 _ 16 (by decide) _ (hOutOff 16 (by decide)),
      hW32 _ 12 (by decide) _ (hOutOff 12 (by decide)),
      hW32 _ 12 (by decide) _ (hOutOff 12 (by decide)),
      hW32 _ 8 (by decide) _ (hOutOff 8 (by decide)),
      hW32 _ 8 (by decide) _ (hOutOff 8 (by decide)),
      hW32 _ 4 (by decide) _ (hOutOff 4 (by decide)),
      hW32 _ 4 (by decide) _ (hOutOff 4 (by decide)),
      hW32 _ 0 (by decide) _ (hOutOff 0 (by decide)),
      hW32 _ 0 (by decide) _ (hOutOff 0 (by decide)),
      hW32 _ 36 (by decide) _ (hOutOff 36 (by decide)),
      hW32 _ 32 (by decide) _ (hOutOff 32 (by decide)),
      hW32 _ 28 (by decide) _ (hOutOff 28 (by decide)),
      hW32 _ 24 (by decide) _ (hOutOff 24 (by decide)),
      hW32 _ 20 (by decide) _ (hOutOff 20 (by decide)),
      hW32 _ 16 (by decide) _ (hOutOff 16 (by decide)),
      hW32 _ 12 (by decide) _ (hOutOff 12 (by decide)),
      hW32 _ 8 (by decide) _ (hOutOff 8 (by decide)),
      hW32 _ 4 (by decide) _ (hOutOff 4 (by decide)),
      hW32 _ 0 (by decide) _ (hOutOff 0 (by decide))]

/-- Same identity for `ResidentFloat.float32BoxFunction`: zeroing 40 bytes,
writing 6 header words, and storing the 32-bit float32 bits at `addr + 32`
produces `writeBoxBytes mem addr (.float32 bits)`. -/
private theorem zero40_then_float32_eq_writeBoxBytes (mem : Wasm.Mem) (addr bits : UInt32)
    (hFit : addr.toNat + 40 ≤ UInt32.size) :
    let z0 := mem.write32 (addr + 0) 0
    let z1 := z0.write32 (addr + 4) 0
    let z2 := z1.write32 (addr + 8) 0
    let z3 := z2.write32 (addr + 12) 0
    let z4 := z3.write32 (addr + 16) 0
    let z5 := z4.write32 (addr + 20) 0
    let z6 := z5.write32 (addr + 24) 0
    let z7 := z6.write32 (addr + 28) 0
    let z8 := z7.write32 (addr + 32) 0
    let z9 := z8.write32 (addr + 36) 0
    let h0 := z9.write32 (addr + 0) ObjectKind.boxed.code
    let h1 := h0.write32 (addr + 4) liveFlag
    let h2 := h1.write32 (addr + 8) 1
    let h3 := h2.write32 (addr + 12) 40
    let h4 := h3.write32 (addr + 16) ResidentFloat.float32BoxMarker
    let h5 := h4.write32 (addr + 20) 4
    h5.write32 (addr + 32) bits = writeBoxBytes mem addr (.float32 bits) := by
  have hU32Sz : UInt32.size = 4294967296 := rfl
  have addToNat (off : Nat) (hOff : off ≤ 36) :
      (addr + UInt32.ofNat off).toNat = addr.toNat + off := by
    rw [UInt32.toNat_add, UInt32.toNat_ofNat_of_lt' (by omega)]
    exact Nat.mod_eq_of_lt (by omega)
  have hPair : writeBoxBytes mem addr (.float32 bits) =
      (((((mem.write32 (addr + 0) ObjectKind.boxed.code).write32 (addr + 4) liveFlag).write32
        (addr + 8) 1).write32 (addr + 12) 40).write32 (addr + 16) ResidentFloat.float32BoxMarker
        |>.write32 (addr + 20) 4 |>.write32 (addr + 24) 0 |>.write32 (addr + 28) 0
        |>.write32 (addr + 32) bits |>.write32 (addr + 36) 0) := by
    unfold writeBoxBytes
    simp only [BoxedScalar.kind, BoxedScalarKind.code, BoxedScalarKind.payloadBytes,
      BoxedScalar.payload, ResidentFloat.float32BoxMarker, headerKindOffset, headerFlagsOffset,
      headerRefCountOffset, headerAllocationBytesOffset, headerAux0Offset, headerAux1Offset,
      headerAux2Offset, headerAux3Offset, headerBytes, boxedPayloadBytes]
    rw [← write32_pair_zero_eq_write64 _ (addr + UInt32.ofNat 32) bits (by rw [addToNat 32 (by decide)]; omega)]
    rw [UInt32.add_assoc]; rfl
  rw [hPair]
  refine mem_ext (by simp [ResidentMemoryRel.write32_pages]) fun k => ?_
  have hW32 (m : Wasm.Mem) (off : Nat) (hOff : off ≤ 36) (v : UInt32)
      (hOut : k < addr.toNat + off ∨ addr.toNat + off + 4 ≤ k) :
      (m.write32 (addr + UInt32.ofNat off) v).bytes k = m.bytes k := by
    apply ResidentMemoryRel.bytes_write32_of_disjoint
    rw [addToNat off hOff]; omega
  have hSame32 (m1 m2 : Wasm.Mem) (off : Nat) (hOff : off ≤ 36) (v : UInt32)
      (hIn : addr.toNat + off ≤ k ∧ k < addr.toNat + off + 4) :
      (m1.write32 (addr + UInt32.ofNat off) v).bytes k =
      (m2.write32 (addr + UInt32.ofNat off) v).bytes k := by
    have ha := addToNat off hOff
    have hCases : k = addr.toNat + off ∨ k = addr.toNat + off + 1 ∨
        k = addr.toNat + off + 2 ∨ k = addr.toNat + off + 3 := by omega
    rcases hCases with rfl | rfl | rfl | rfl <;>
      · simp only [Wasm.Mem.write32, ha]; split_ifs <;> rfl
  simp only [show (0 : UInt32) = UInt32.ofNat 0 from rfl, show (4 : UInt32) = UInt32.ofNat 4 from rfl,
    show (8 : UInt32) = UInt32.ofNat 8 from rfl, show (12 : UInt32) = UInt32.ofNat 12 from rfl,
    show (16 : UInt32) = UInt32.ofNat 16 from rfl, show (20 : UInt32) = UInt32.ofNat 20 from rfl,
    show (24 : UInt32) = UInt32.ofNat 24 from rfl, show (28 : UInt32) = UInt32.ofNat 28 from rfl,
    show (32 : UInt32) = UInt32.ofNat 32 from rfl, show (36 : UInt32) = UInt32.ofNat 36 from rfl]
  by_cases hIn : addr.toNat ≤ k ∧ k < addr.toNat + 40
  · by_cases h36 : addr.toNat + 36 ≤ k
    · rw [hW32 _ 32 (by decide) bits (.inr (by omega)),
        hW32 _ 20 (by decide) _ (.inr (by omega)), hW32 _ 16 (by decide) _ (.inr (by omega)),
        hW32 _ 12 (by decide) _ (.inr (by omega)), hW32 _ 8 (by decide) _ (.inr (by omega)),
        hW32 _ 4 (by decide) _ (.inr (by omega)), hW32 _ 0 (by decide) _ (.inr (by omega))]
      exact hSame32 _ _ 36 (by decide) _ ⟨h36, hIn.2⟩
    · rw [hW32 _ 36 (by decide) _ (.inl (by omega))]
      by_cases h32 : addr.toNat + 32 ≤ k
      · exact hSame32 _ _ 32 (by decide) bits ⟨h32, by omega⟩
      · rw [hW32 _ 32 (by decide) bits (.inl (by omega)), hW32 _ 32 (by decide) bits (.inl (by omega))]
        by_cases h28 : addr.toNat + 28 ≤ k
        · rw [hW32 _ 20 (by decide) _ (.inr (by omega)), hW32 _ 16 (by decide) _ (.inr (by omega)),
            hW32 _ 12 (by decide) _ (.inr (by omega)), hW32 _ 8 (by decide) _ (.inr (by omega)),
            hW32 _ 4 (by decide) _ (.inr (by omega)), hW32 _ 0 (by decide) _ (.inr (by omega)),
            hW32 _ 36 (by decide) _ (.inl (by omega)), hW32 _ 32 (by decide) _ (.inl (by omega))]
          exact hSame32 _ _ 28 (by decide) _ ⟨h28, by omega⟩
        · rw [hW32 _ 28 (by decide) _ (.inl (by omega))]
          by_cases h24 : addr.toNat + 24 ≤ k
          · rw [hW32 _ 20 (by decide) _ (.inr (by omega)), hW32 _ 16 (by decide) _ (.inr (by omega)),
              hW32 _ 12 (by decide) _ (.inr (by omega)), hW32 _ 8 (by decide) _ (.inr (by omega)),
              hW32 _ 4 (by decide) _ (.inr (by omega)), hW32 _ 0 (by decide) _ (.inr (by omega)),
              hW32 _ 36 (by decide) _ (.inl (by omega)), hW32 _ 32 (by decide) _ (.inl (by omega)),
              hW32 _ 28 (by decide) _ (.inl (by omega))]
            exact hSame32 _ _ 24 (by decide) _ ⟨h24, by omega⟩
          · rw [hW32 _ 24 (by decide) _ (.inl (by omega))]
            by_cases h20 : addr.toNat + 20 ≤ k
            · exact hSame32 _ _ 20 (by decide) _ ⟨h20, by omega⟩
            · rw [hW32 _ 20 (by decide) _ (.inl (by omega)), hW32 _ 20 (by decide) _ (.inl (by omega))]
              by_cases h16 : addr.toNat + 16 ≤ k
              · exact hSame32 _ _ 16 (by decide) _ ⟨h16, by omega⟩
              · rw [hW32 _ 16 (by decide) _ (.inl (by omega)), hW32 _ 16 (by decide) _ (.inl (by omega))]
                by_cases h12 : addr.toNat + 12 ≤ k
                · exact hSame32 _ _ 12 (by decide) _ ⟨h12, by omega⟩
                · rw [hW32 _ 12 (by decide) _ (.inl (by omega)), hW32 _ 12 (by decide) _ (.inl (by omega))]
                  by_cases h8 : addr.toNat + 8 ≤ k
                  · exact hSame32 _ _ 8 (by decide) _ ⟨h8, by omega⟩
                  · rw [hW32 _ 8 (by decide) _ (.inl (by omega)), hW32 _ 8 (by decide) _ (.inl (by omega))]
                    by_cases h4 : addr.toNat + 4 ≤ k
                    · exact hSame32 _ _ 4 (by decide) _ ⟨h4, by omega⟩
                    · rw [hW32 _ 4 (by decide) _ (.inl (by omega)), hW32 _ 4 (by decide) _ (.inl (by omega))]
                      exact hSame32 _ _ 0 (by decide) _ ⟨hIn.1, by omega⟩
  · have hOutOff (off : Nat) (hOff : off ≤ 36) :
        k < addr.toNat + off ∨ addr.toNat + off + 4 ≤ k := by omega
    rw [hW32 _ 36 (by decide) _ (hOutOff 36 (by decide)),
      hW32 _ 32 (by decide) _ (hOutOff 32 (by decide)),
      hW32 _ 32 (by decide) _ (hOutOff 32 (by decide)),
      hW32 _ 28 (by decide) _ (hOutOff 28 (by decide)),
      hW32 _ 24 (by decide) _ (hOutOff 24 (by decide)),
      hW32 _ 20 (by decide) _ (hOutOff 20 (by decide)),
      hW32 _ 20 (by decide) _ (hOutOff 20 (by decide)),
      hW32 _ 16 (by decide) _ (hOutOff 16 (by decide)),
      hW32 _ 16 (by decide) _ (hOutOff 16 (by decide)),
      hW32 _ 12 (by decide) _ (hOutOff 12 (by decide)),
      hW32 _ 12 (by decide) _ (hOutOff 12 (by decide)),
      hW32 _ 8 (by decide) _ (hOutOff 8 (by decide)),
      hW32 _ 8 (by decide) _ (hOutOff 8 (by decide)),
      hW32 _ 4 (by decide) _ (hOutOff 4 (by decide)),
      hW32 _ 4 (by decide) _ (hOutOff 4 (by decide)),
      hW32 _ 0 (by decide) _ (hOutOff 0 (by decide)),
      hW32 _ 0 (by decide) _ (hOutOff 0 (by decide)),
      hW32 _ 36 (by decide) _ (hOutOff 36 (by decide)),
      hW32 _ 32 (by decide) _ (hOutOff 32 (by decide)),
      hW32 _ 28 (by decide) _ (hOutOff 28 (by decide)),
      hW32 _ 24 (by decide) _ (hOutOff 24 (by decide)),
      hW32 _ 20 (by decide) _ (hOutOff 20 (by decide)),
      hW32 _ 16 (by decide) _ (hOutOff 16 (by decide)),
      hW32 _ 12 (by decide) _ (hOutOff 12 (by decide)),
      hW32 _ 8 (by decide) _ (hOutOff 8 (by decide)),
      hW32 _ 4 (by decide) _ (hOutOff 4 (by decide)),
      hW32 _ 0 (by decide) _ (hOutOff 0 (by decide))]

/-- Shared WP lemma for the 14-instruction scratch-word-0 retype sequence
(`ResidentScalarBox.retypeRaw` and `ResidentFloat.retypeAddress`). Requires
only `0 < st.mem.pages` and leaves `st` completely unchanged via
`ResidentMemoryRel.write32_restore`. -/
private theorem wp_retypeWord0 {host : Type} {m : Wasm.Module} {env : Wasm.HostEnv host}
    {Q : Wasm.Assertion host} {st : Wasm.Store host}
    {ps ls ls1 ls2 : List Wasm.Value}
    {srcIdx savedIdx dstIdx : Nat} {val : UInt32} {rest : Wasm.Program}
    (hPages : 0 < st.mem.pages)
    (hSetSaved : (⟨ps, ls, [.i32 (st.mem.read32 0)]⟩ : Wasm.Locals).set? savedIdx (.i32 (st.mem.read32 0)) =
      some ⟨ps, ls1, [.i32 (st.mem.read32 0)]⟩)
    (hSrc1 : (⟨ps, ls1, [.i32 0]⟩ : Wasm.Locals).get srcIdx = some (.i32 val))
    (hSetDst : (⟨ps, ls1, [.i32 val]⟩ : Wasm.Locals).set? dstIdx (.i32 val) =
      some ⟨ps, ls2, [.i32 val]⟩)
    (hSaved2 : (⟨ps, ls2, [.i32 0]⟩ : Wasm.Locals).get savedIdx = some (.i32 (st.mem.read32 0)))
    (hDst2 : (⟨ps, ls2, []⟩ : Wasm.Locals).get dstIdx = some (.i32 val))
    (done : Q (.Return st [.i32 val])) :
    Wasm.wp m
      (.const 0 :: .load32 0 :: .localSet savedIdx ::
       .const 0 :: .localGet srcIdx :: .store32 0 ::
       .const 0 :: .load32 0 :: .localSet dstIdx ::
       .const 0 :: .localGet savedIdx :: .store32 0 ::
       .localGet dstIdx :: .ret :: rest)
      Q st ⟨ps, ls, []⟩ env := by
  have hZ : (0 : UInt32).toNat = 0 := rfl
  have hAdd0 : (0 : UInt32) + 0 = 0 := rfl
  have hBound0 : ¬ ((0 : UInt32).toNat + (0 : UInt32).toNat + 4 > st.mem.pages * 65536) := by
    rw [hZ]; omega
  have hBound1 : ¬ ((0 : UInt32).toNat + (0 : UInt32).toNat + 4 > (st.mem.write32 0 val).pages * 65536) := by
    rw [hZ, ResidentMemoryRel.write32_pages]; omega
  have hRead0 : (st.mem.write32 0 val).read32 0 = val := ResidentMemoryRel.read32_write32_self ..
  have hRestore : (st.mem.write32 0 val).write32 0 (st.mem.read32 0) = st.mem :=
    ResidentMemoryRel.write32_restore st.mem 0 val
  simp only [Wasm.wp_const_cons, Wasm.wp_load32_cons, hBound0, ite_false, hAdd0,
    Wasm.wp_localSet_cons, hSetSaved, Wasm.wp_localGet_cons, hSrc1, Wasm.wp_store32_cons,
    hBound1, hRead0, hSetDst, hSaved2, hRestore, hDst2, Wasm.wp_ret_cons]
  exact done

/-- Single step helper for `.localGet addrIdx :: .const val :: .store32 off :: rest`. -/
private theorem wp_store32_const_step {host : Type} {m : Wasm.Module} {env : Wasm.HostEnv host}
    {Q : Wasm.Assertion host} {st : Wasm.Store host} {ps ls : List Wasm.Value}
    {addrIdx : Nat} {addr val : UInt32} {off : Nat} {rest : Wasm.Program}
    (hAddr : (⟨ps, ls, []⟩ : Wasm.Locals).get addrIdx = some (.i32 addr))
    (hOff : off < UInt32.size)
    (hIn : addr.toNat + off + 4 ≤ st.mem.pages * 65536)
    (next : Wasm.wp m rest Q
      { st with mem := st.mem.write32 (addr + UInt32.ofNat off) val }
      ⟨ps, ls, []⟩ env) :
    Wasm.wp m (.localGet addrIdx :: .const val :: .store32 (UInt32.ofNat off) :: rest)
      Q st ⟨ps, ls, []⟩ env := by
  have hB : ¬ (addr.toNat + (UInt32.ofNat off).toNat + 4 > st.mem.pages * 65536) := by
    rw [UInt32.toNat_ofNat_of_lt' hOff]; omega
  simp only [Wasm.wp_localGet_cons, hAddr, Wasm.wp_const_cons, Wasm.wp_store32_cons, hB, ite_false]
  exact next

/-- Shared WP lemma for writing the 8 header words of a heap box in
`ResidentScalarBox` (`boxUInt32`, `boxUInt64`, `boxUInt64Object`, `boxUSize`). -/
private theorem wp_storeBoxHeader32 {host : Type} {m : Wasm.Module} {env : Wasm.HostEnv host}
    {Q : Wasm.Assertion host} {st : Wasm.Store host} {ps ls : List Wasm.Value}
    {addrIdx : Nat} {addr aux0 aux1 : UInt32} {rest : Wasm.Program}
    (hAddr : (⟨ps, ls, []⟩ : Wasm.Locals).get addrIdx = some (.i32 addr))
    (hBound : addr.toNat + 32 ≤ st.mem.pages * wasmPageBytes)
    (next : Wasm.wp m rest Q
      { st with mem :=
          ((((((((st.mem.write32 (addr + UInt32.ofNat headerKindOffset) ObjectKind.boxed.code).write32
            (addr + UInt32.ofNat headerFlagsOffset) liveFlag).write32
            (addr + UInt32.ofNat headerRefCountOffset) 1).write32
            (addr + UInt32.ofNat headerAllocationBytesOffset)
              (UInt32.ofNat (headerBytes + boxedPayloadBytes))).write32
            (addr + UInt32.ofNat headerAux0Offset) aux0).write32
            (addr + UInt32.ofNat headerAux1Offset) aux1).write32
            (addr + UInt32.ofNat headerAux2Offset) 0).write32
            (addr + UInt32.ofNat headerAux3Offset) 0) }
      ⟨ps, ls, []⟩ env) :
    Wasm.wp m
      (.localGet addrIdx :: .const ObjectKind.boxed.code :: .store32 (UInt32.ofNat headerKindOffset) ::
       .localGet addrIdx :: .const liveFlag :: .store32 (UInt32.ofNat headerFlagsOffset) ::
       .localGet addrIdx :: .const 1 :: .store32 (UInt32.ofNat headerRefCountOffset) ::
       .localGet addrIdx :: .const (UInt32.ofNat (headerBytes + boxedPayloadBytes)) ::
         .store32 (UInt32.ofNat headerAllocationBytesOffset) ::
       .localGet addrIdx :: .const aux0 :: .store32 (UInt32.ofNat headerAux0Offset) ::
       .localGet addrIdx :: .const aux1 :: .store32 (UInt32.ofNat headerAux1Offset) ::
       .localGet addrIdx :: .const 0 :: .store32 (UInt32.ofNat headerAux2Offset) ::
       .localGet addrIdx :: .const 0 :: .store32 (UInt32.ofNat headerAux3Offset) :: rest)
      Q st ⟨ps, ls, []⟩ env := by
  unfold wasmPageBytes at hBound
  refine wp_store32_const_step hAddr (by decide) (by unfold headerKindOffset; omega) ?_
  refine wp_store32_const_step hAddr (by decide) (by simp only [ResidentMemoryRel.write32_pages]; unfold headerFlagsOffset; omega) ?_
  refine wp_store32_const_step hAddr (by decide) (by simp only [ResidentMemoryRel.write32_pages]; unfold headerRefCountOffset; omega) ?_
  refine wp_store32_const_step hAddr (by decide) (by simp only [ResidentMemoryRel.write32_pages]; unfold headerAllocationBytesOffset; omega) ?_
  refine wp_store32_const_step hAddr (by decide) (by simp only [ResidentMemoryRel.write32_pages]; unfold headerAux0Offset; omega) ?_
  refine wp_store32_const_step hAddr (by decide) (by simp only [ResidentMemoryRel.write32_pages]; unfold headerAux1Offset; omega) ?_
  refine wp_store32_const_step hAddr (by decide) (by simp only [ResidentMemoryRel.write32_pages]; unfold headerAux2Offset; omega) ?_
  refine wp_store32_const_step hAddr (by decide) (by simp only [ResidentMemoryRel.write32_pages]; unfold headerAux3Offset; omega) ?_
  exact next

/-- Shared WP lemma for `zero40Program ++ floatHeaderProgram marker payloadBytes`. -/
private theorem wp_zero40_and_floatHeader {host : Type} {m : Wasm.Module} {env : Wasm.HostEnv host}
    {Q : Wasm.Assertion host} {st : Wasm.Store host} {ps ls : List Wasm.Value}
    {addrIdx : Nat} {addr marker payloadBytes : UInt32} {rest : Wasm.Program}
    (hAddr : (⟨ps, ls, []⟩ : Wasm.Locals).get addrIdx = some (.i32 addr))
    (hBound : addr.toNat + 40 ≤ st.mem.pages * wasmPageBytes)
    (next : Wasm.wp m rest Q
      { st with mem :=
          let z0 := st.mem.write32 (addr + 0) 0
          let z1 := z0.write32 (addr + 4) 0
          let z2 := z1.write32 (addr + 8) 0
          let z3 := z2.write32 (addr + 12) 0
          let z4 := z3.write32 (addr + 16) 0
          let z5 := z4.write32 (addr + 20) 0
          let z6 := z5.write32 (addr + 24) 0
          let z7 := z6.write32 (addr + 28) 0
          let z8 := z7.write32 (addr + 32) 0
          let z9 := z8.write32 (addr + 36) 0
          let h0 := z9.write32 (addr + 0) ObjectKind.boxed.code
          let h1 := h0.write32 (addr + 4) liveFlag
          let h2 := h1.write32 (addr + 8) 1
          let h3 := h2.write32 (addr + 12) 40
          let h4 := h3.write32 (addr + 16) marker
          h4.write32 (addr + 20) payloadBytes }
      ⟨ps, ls, []⟩ env) :
    Wasm.wp m
      (.localGet addrIdx :: .const 0 :: .store32 0 ::
       .localGet addrIdx :: .const 0 :: .store32 4 ::
       .localGet addrIdx :: .const 0 :: .store32 8 ::
       .localGet addrIdx :: .const 0 :: .store32 12 ::
       .localGet addrIdx :: .const 0 :: .store32 16 ::
       .localGet addrIdx :: .const 0 :: .store32 20 ::
       .localGet addrIdx :: .const 0 :: .store32 24 ::
       .localGet addrIdx :: .const 0 :: .store32 28 ::
       .localGet addrIdx :: .const 0 :: .store32 32 ::
       .localGet addrIdx :: .const 0 :: .store32 36 ::
       .localGet addrIdx :: .const ObjectKind.boxed.code :: .store32 (UInt32.ofNat headerKindOffset) ::
       .localGet addrIdx :: .const liveFlag :: .store32 (UInt32.ofNat headerFlagsOffset) ::
       .localGet addrIdx :: .const 1 :: .store32 (UInt32.ofNat headerRefCountOffset) ::
       .localGet addrIdx :: .const 40 :: .store32 (UInt32.ofNat headerAllocationBytesOffset) ::
       .localGet addrIdx :: .const marker :: .store32 (UInt32.ofNat headerAux0Offset) ::
       .localGet addrIdx :: .const payloadBytes :: .store32 (UInt32.ofNat headerAux1Offset) :: rest)
      Q st ⟨ps, ls, []⟩ env := by
  unfold wasmPageBytes at hBound
  refine wp_store32_const_step (off := 0) hAddr (by decide) (by omega) ?_
  refine wp_store32_const_step (off := 4) hAddr (by decide) (by simp only [ResidentMemoryRel.write32_pages]; omega) ?_
  refine wp_store32_const_step (off := 8) hAddr (by decide) (by simp only [ResidentMemoryRel.write32_pages]; omega) ?_
  refine wp_store32_const_step (off := 12) hAddr (by decide) (by simp only [ResidentMemoryRel.write32_pages]; omega) ?_
  refine wp_store32_const_step (off := 16) hAddr (by decide) (by simp only [ResidentMemoryRel.write32_pages]; omega) ?_
  refine wp_store32_const_step (off := 20) hAddr (by decide) (by simp only [ResidentMemoryRel.write32_pages]; omega) ?_
  refine wp_store32_const_step (off := 24) hAddr (by decide) (by simp only [ResidentMemoryRel.write32_pages]; omega) ?_
  refine wp_store32_const_step (off := 28) hAddr (by decide) (by simp only [ResidentMemoryRel.write32_pages]; omega) ?_
  refine wp_store32_const_step (off := 32) hAddr (by decide) (by simp only [ResidentMemoryRel.write32_pages]; omega) ?_
  refine wp_store32_const_step (off := 36) hAddr (by decide) (by simp only [ResidentMemoryRel.write32_pages]; omega) ?_
  refine wp_store32_const_step (off := 0) hAddr (by decide) (by simp only [ResidentMemoryRel.write32_pages]; omega) ?_
  refine wp_store32_const_step (off := 4) hAddr (by decide) (by simp only [ResidentMemoryRel.write32_pages]; omega) ?_
  refine wp_store32_const_step (off := 8) hAddr (by decide) (by simp only [ResidentMemoryRel.write32_pages]; omega) ?_
  refine wp_store32_const_step (off := 12) hAddr (by decide) (by simp only [ResidentMemoryRel.write32_pages]; omega) ?_
  refine wp_store32_const_step (off := 16) hAddr (by decide) (by simp only [ResidentMemoryRel.write32_pages]; omega) ?_
  refine wp_store32_const_step (off := 20) hAddr (by decide) (by simp only [ResidentMemoryRel.write32_pages]; omega) ?_
  exact next

/-! ## 2. Tagged non-allocating boxes (`.uint8`, `.uint16`, `.uint16` `.tagged`) -/

private def boxUInt8Program : Wasm.Program := [
  .localGet 0, .localGet 0, .add, .const 1, .add, .localSet 1,
  .localGet 1, .extendUI32, .wrapI64, .ret]

private def boxUInt16Program : Wasm.Program := [
  .localGet 0, .localGet 0, .add, .const 1, .add, .localSet 1,
  .const 0, .load32 0, .localSet 2,
  .const 0, .localGet 1, .store32 0,
  .const 0, .load32 0, .localSet 3,
  .const 0, .localGet 2, .store32 0,
  .localGet 3, .ret]

private def retypeWord0Program (src saved dst : Nat) : Wasm.Program := [
  .const 0, .load32 0, .localSet saved,
  .const 0, .localGet src, .store32 0,
  .const 0, .load32 0, .localSet dst,
  .const 0, .localGet saved, .store32 0,
  .localGet dst, .ret]

private theorem boxUInt16Program_split :
    boxUInt16Program =
      [.localGet 0, .localGet 0, .add, .const 1, .add, .localSet 1] ++ retypeWord0Program 1 2 3 := rfl

private theorem boxUInt8_adapted {sm : Fir.Wasm.Module} {tf : Wasm.Function}
    (adapted : FirTalos.function sm ResidentScalarBox.boxUInt8Function = .ok tf) :
    tf.body = boxUInt8Program ++ FirTalos.functionTerminal sm ResidentScalarBox.boxUInt8Function := by
  refine ResidentPrimitives.adaptedFunction_body_of_exact adapted ?_
  have h0 : FirTalos.findFVar? [(valueParam, AbiKind.uint8), (rawLocal, AbiKind.uint32)]
      valueParam = some 0 := by simp [FirTalos.findFVar?]
  have h1 : FirTalos.findFVar? [(valueParam, AbiKind.uint8), (rawLocal, AbiKind.uint32)]
      rawLocal = some 1 := by simp [FirTalos.findFVar?, valueParam, rawLocal]
  simp [ResidentScalarBox.boxUInt8Function, returnRetypedUInt8Raw, boxUInt8Program,
    FirTalos.instructions, FirTalos.instruction, h0, h1,
    Bind.bind, Except.bind, pure, Except.pure]

private theorem boxUInt16_adapted {sm : Fir.Wasm.Module} {tf : Wasm.Function}
    (adapted : FirTalos.function sm ResidentScalarBox.boxUInt16Function = .ok tf) :
    tf.body = boxUInt16Program ++ FirTalos.functionTerminal sm ResidentScalarBox.boxUInt16Function := by
  refine ResidentPrimitives.adaptedFunction_body_of_exact adapted ?_
  have h0 : FirTalos.findFVar? [(valueParam, AbiKind.uint16), (rawLocal, AbiKind.uint32),
      (savedScratchLocal, AbiKind.uint32), (objectResultLocal, AbiKind.tobject)]
      valueParam = some 0 := by simp [FirTalos.findFVar?]
  have h1 : FirTalos.findFVar? [(valueParam, AbiKind.uint16), (rawLocal, AbiKind.uint32),
      (savedScratchLocal, AbiKind.uint32), (objectResultLocal, AbiKind.tobject)]
      rawLocal = some 1 := by simp [FirTalos.findFVar?, valueParam, rawLocal]
  have h2 : FirTalos.findFVar? [(valueParam, AbiKind.uint16), (rawLocal, AbiKind.uint32),
      (savedScratchLocal, AbiKind.uint32), (objectResultLocal, AbiKind.tobject)]
      savedScratchLocal = some 2 := by simp [FirTalos.findFVar?, valueParam, rawLocal, savedScratchLocal]
  have h3 : FirTalos.findFVar? [(valueParam, AbiKind.uint16), (rawLocal, AbiKind.uint32),
      (savedScratchLocal, AbiKind.uint32), (objectResultLocal, AbiKind.tobject)]
      objectResultLocal = some 3 := by simp [FirTalos.findFVar?, valueParam, rawLocal, savedScratchLocal, objectResultLocal]
  simp [ResidentScalarBox.boxUInt16Function, retypeRaw, boxUInt16Program,
    FirTalos.instructions, FirTalos.instruction, h0, h1, h2, h3,
    Bind.bind, Except.bind, pure, Except.pure]

private theorem boxUInt16Tagged_adapted {sm : Fir.Wasm.Module} {tf : Wasm.Function}
    (adapted : FirTalos.function sm ResidentScalarBox.boxUInt16TaggedFunction = .ok tf) :
    tf.body = boxUInt16Program ++ FirTalos.functionTerminal sm ResidentScalarBox.boxUInt16TaggedFunction := by
  refine ResidentPrimitives.adaptedFunction_body_of_exact adapted ?_
  have hShape := ResidentScalarBox.boxUInt16TaggedFunction_exactSourceShape
  have hBody := ResidentScalarBox.boxUInt16TaggedFunction_body
  have hVal : FirTalos.findFVar?
      (ResidentScalarBox.boxUInt16TaggedFunction.params.toList ++
        ResidentScalarBox.boxUInt16TaggedFunction.locals.toList)
      ResidentScalarBox.boxUInt16TaggedFunction.params[0]!.1 = some 0 := by
    simp [hShape.1, hShape.2.2.1, ResidentScalarBox.boxUInt16Function]; simp [FirTalos.findFVar?]
  have hRaw : FirTalos.findFVar?
      (ResidentScalarBox.boxUInt16TaggedFunction.params.toList ++
        ResidentScalarBox.boxUInt16TaggedFunction.locals.toList)
      ResidentScalarBox.boxUInt16TaggedFunction.locals[0]!.1 = some 1 := by
    simp [hShape.1, hShape.2.2.1, ResidentScalarBox.boxUInt16Function]; simp [FirTalos.findFVar?, valueParam, rawLocal]
  have hSav : FirTalos.findFVar?
      (ResidentScalarBox.boxUInt16TaggedFunction.params.toList ++
        ResidentScalarBox.boxUInt16TaggedFunction.locals.toList)
      ResidentScalarBox.boxUInt16TaggedFunction.locals[1]!.1 = some 2 := by
    simp [hShape.1, hShape.2.2.1, ResidentScalarBox.boxUInt16Function]; simp [FirTalos.findFVar?, valueParam, rawLocal, savedScratchLocal]
  have hRes : FirTalos.findFVar?
      (ResidentScalarBox.boxUInt16TaggedFunction.params.toList ++
        ResidentScalarBox.boxUInt16TaggedFunction.locals.toList)
      ResidentScalarBox.boxUInt16TaggedFunction.locals[2]!.1 = some 3 := by
    simp [hShape.1, hShape.2.2.1, ResidentScalarBox.boxUInt16Function]; simp [FirTalos.findFVar?, valueParam, rawLocal, savedScratchLocal, objectResultLocal]
  rw [hBody]
  simp [boxUInt16Program, FirTalos.instructions, FirTalos.instruction,
    hVal, hRaw, hSav, hRes, Bind.bind, Except.bind, pure, Except.pure]

/-- `ResidentScalarBox.boxUInt8Function` executes `2 * bits + 1` in any store `b`
without modifying memory or globals. -/
theorem boxUInt8_runs {sm : Fir.Wasm.Module} {n : Wasm.Module} {tf : Wasm.Function}
    {idx : Nat} {b : Store Unit} {bits : UInt32} {tail : List Value}
    (adapted : FirTalos.function sm ResidentScalarBox.boxUInt8Function = .ok tf)
    (notImport : n.imports[idx]? = none)
    (found : n.funcs[idx - n.imports.length]? = some tf) :
    TerminatesWith {} n idx b (.i32 bits :: tail)
      (fun final values => final = b ∧ values = .i32 (1 + (bits + bits)) :: tail) := by
  obtain ⟨paramsEq, localsEq, resultsEq⟩ := FirTalos.Correctness.function_preserves_signature adapted
  have params : tf.params.length = 1 := by rw [paramsEq]; rfl
  have locals_ : tf.locals.map Wasm.ValueType.zero = [.i32 0] := by rw [localsEq]; rfl
  have results : tf.results.length = 1 := by rw [resultsEq]; rfl
  have hWrap : UInt32.ofNat ((UInt64.ofNat (1 + (bits + bits)).toNat).toNat % 2 ^ 32) =
      1 + (bits + bits) := by
    apply UInt32.toNat_inj.mp
    have hLt : (1 + (bits + bits)).toNat < 2 ^ 32 := (1 + (bits + bits)).toNat_lt
    have hU64 : UInt64.size = 18446744073709551616 := rfl
    have hU32 : UInt32.size = 4294967296 := rfl
    rw [UInt64.toNat_ofNat_of_lt' (by omega), Nat.mod_eq_of_lt hLt,
      UInt32.toNat_ofNat_of_lt' (by omega)]
  apply FirTalos.Correctness.terminatesWith_of_wp_body_at notImport found
  rw [boxUInt8_adapted adapted]
  simp only [Wasm.Function.numParams, params, Wasm.Function.toLocals, locals_,
    List.take_succ_cons, List.take_zero, List.reverse_cons, List.reverse_nil, List.nil_append,
    boxUInt8Program, List.cons_append, Wasm.wp_localGet_cons, Wasm.Locals.get,
    List.length_singleton, Nat.zero_lt_one, ite_true, List.getElem?_cons_zero,
    Wasm.wp_add_cons, Wasm.wp_const_cons, Wasm.wp_localSet_cons, Wasm.Locals.set?,
    Nat.lt_irrefl, ite_false,
    show (1 < 1 + 1) = True from propext ⟨fun _ => trivial, fun _ => by decide⟩,
    Nat.sub_self, List.set_cons_zero, Wasm.wp_extendUI32_cons, Wasm.wp_wrapI64_cons,
    hWrap, Wasm.wp_ret_cons, FirTalos.Correctness.FunctionBodyPost, results]
  simp

/-- `ResidentScalarBox.boxUInt16Function` executes `2 * bits + 1` via scratch
word `0` (`retypeRaw`) whenever `0 < b.mem.pages`, leaving `b` unchanged. -/
theorem boxUInt16_runs {sm : Fir.Wasm.Module} {n : Wasm.Module} {tf : Wasm.Function}
    {idx : Nat} {b : Store Unit} {bits : UInt32} {tail : List Value}
    (adapted : FirTalos.function sm ResidentScalarBox.boxUInt16Function = .ok tf)
    (notImport : n.imports[idx]? = none)
    (found : n.funcs[idx - n.imports.length]? = some tf)
    (hPages : 0 < b.mem.pages) :
    TerminatesWith {} n idx b (.i32 bits :: tail)
      (fun final values => final = b ∧ values = .i32 (1 + (bits + bits)) :: tail) := by
  obtain ⟨paramsEq, localsEq, resultsEq⟩ := FirTalos.Correctness.function_preserves_signature adapted
  have params : tf.params.length = 1 := by rw [paramsEq]; rfl
  have locals_ : tf.locals.map Wasm.ValueType.zero = [.i32 0, .i32 0, .i32 0] := by
    rw [localsEq]; rfl
  have results : tf.results.length = 1 := by rw [resultsEq]; rfl
  apply FirTalos.Correctness.terminatesWith_of_wp_body_at notImport found
  rw [boxUInt16_adapted adapted]
  rw [boxUInt16Program_split, List.append_assoc]
  simp only [Wasm.Function.numParams, params, Wasm.Function.toLocals, locals_,
    List.take_succ_cons, List.take_zero, List.reverse_cons, List.reverse_nil, List.nil_append,
    List.cons_append, Wasm.wp_localGet_cons, Wasm.Locals.get,
    List.length_cons, List.length_nil, Nat.reduceAdd, Nat.reduceLT, ite_true, ite_false,
    List.getElem?_cons_zero, Wasm.wp_add_cons, Wasm.wp_const_cons, Wasm.wp_localSet_cons,
    Wasm.Locals.set?, Nat.reduceSub, List.set_cons_zero]
  simp only [retypeWord0Program, List.cons_append]
  refine wp_retypeWord0 (ps := [.i32 bits]) (ls := [.i32 (1 + (bits + bits)), .i32 0, .i32 0])
    (srcIdx := 1) (savedIdx := 2) (dstIdx := 3) (val := 1 + (bits + bits))
    (ls1 := [.i32 (1 + (bits + bits)), .i32 (b.mem.read32 0), .i32 0])
    (ls2 := [.i32 (1 + (bits + bits)), .i32 (b.mem.read32 0), .i32 (1 + (bits + bits))])
    hPages rfl rfl rfl rfl rfl ?_
  simp [FirTalos.Correctness.FunctionBodyPost, Wasm.Function.numParams, params, results]

/-- `ResidentScalarBox.boxUInt16TaggedFunction` (the `.tagged` result alias)
has the exact same physical execution as `boxUInt16Function`. -/
theorem boxUInt16Tagged_runs {sm : Fir.Wasm.Module} {n : Wasm.Module} {tf : Wasm.Function}
    {idx : Nat} {b : Store Unit} {bits : UInt32} {tail : List Value}
    (adapted : FirTalos.function sm ResidentScalarBox.boxUInt16TaggedFunction = .ok tf)
    (notImport : n.imports[idx]? = none)
    (found : n.funcs[idx - n.imports.length]? = some tf)
    (hPages : 0 < b.mem.pages) :
    TerminatesWith {} n idx b (.i32 bits :: tail)
      (fun final values => final = b ∧ values = .i32 (1 + (bits + bits)) :: tail) := by
  obtain ⟨paramsEq, localsEq, resultsEq⟩ := FirTalos.Correctness.function_preserves_signature adapted
  have hShape := ResidentScalarBox.boxUInt16TaggedFunction_exactSourceShape
  have params : tf.params.length = 1 := by rw [paramsEq, hShape.1]; rfl
  have locals_ : tf.locals.map Wasm.ValueType.zero = [.i32 0, .i32 0, .i32 0] := by
    rw [localsEq, hShape.2.2.1]; rfl
  have results : tf.results.length = 1 := by rw [resultsEq, hShape.2.1]; rfl
  apply FirTalos.Correctness.terminatesWith_of_wp_body_at notImport found
  rw [boxUInt16Tagged_adapted adapted]
  rw [boxUInt16Program_split, List.append_assoc]
  simp only [Wasm.Function.numParams, params, Wasm.Function.toLocals, locals_,
    List.take_succ_cons, List.take_zero, List.reverse_cons, List.reverse_nil, List.nil_append,
    List.cons_append, Wasm.wp_localGet_cons, Wasm.Locals.get,
    List.length_cons, List.length_nil, Nat.reduceAdd, Nat.reduceLT, ite_true, ite_false,
    List.getElem?_cons_zero, Wasm.wp_add_cons, Wasm.wp_const_cons, Wasm.wp_localSet_cons,
    Wasm.Locals.set?, Nat.reduceSub, List.set_cons_zero]
  simp only [retypeWord0Program, List.cons_append]
  refine wp_retypeWord0 (ps := [.i32 bits]) (ls := [.i32 (1 + (bits + bits)), .i32 0, .i32 0])
    (srcIdx := 1) (savedIdx := 2) (dstIdx := 3) (val := 1 + (bits + bits))
    (ls1 := [.i32 (1 + (bits + bits)), .i32 (b.mem.read32 0), .i32 0])
    (ls2 := [.i32 (1 + (bits + bits)), .i32 (b.mem.read32 0), .i32 (1 + (bits + bits))])
    hPages rfl rfl rfl rfl rfl ?_
  simp [FirTalos.Correctness.FunctionBodyPost, Wasm.Function.numParams, params, results]

private theorem takeExact_zero_eq_none {blocks : ReleasedBlockIndex}
    (hLeast : ∀ blk ∈ blocks, leastReusable ≤ blk.bytes) :
    blocks.takeExact 0 = none := by
  induction blocks with
  | nil => rfl
  | cons blk rest ih =>
      unfold ReleasedBlockIndex.takeExact
      have hNe : blk.bytes ≠ 0 := by
        have := hLeast blk (List.mem_cons_self ..); unfold leastReusable headerBytes at this; omega
      simp [hNe, ih (fun x hx => hLeast x (List.mem_cons_of_mem _ hx))]

private theorem boxScalar_uint8_eq (s : MemoryState) (v : UInt8) :
    boxScalar s (.uint8 v) = .ok (s, ⟨2 * v.toNat + 1, by
      have := v.toNat_lt; unfold wordModulus; omega⟩) := by
  have hLe1 : v.toNat ≤ Fir.LeanIR.Impure.maxTaggedPayload := by
    have := v.toNat_lt; unfold Fir.LeanIR.Impure.maxTaggedPayload; omega
  have hLe2 : v.toNat ≤ maxImmediatePayload := by
    have := v.toNat_lt; unfold maxImmediatePayload; omega
  simp [boxScalar, BoxedScalar.kind, BoxedScalarKind.allowsTaggedRepresentation,
    BoxedScalar.payload, encodeTagged, Word32.encodeImmediate, hLe1, hLe2, Nat.mul_comm]

private theorem boxScalar_uint16_eq (s : MemoryState) (v : UInt16) :
    boxScalar s (.uint16 v) = .ok (s, ⟨2 * v.toNat + 1, by
      have := v.toNat_lt; unfold wordModulus; omega⟩) := by
  have hLe1 : v.toNat ≤ Fir.LeanIR.Impure.maxTaggedPayload := by
    have := v.toNat_lt; unfold Fir.LeanIR.Impure.maxTaggedPayload; omega
  have hLe2 : v.toNat ≤ maxImmediatePayload := by
    have := v.toNat_lt; unfold maxImmediatePayload; omega
  simp [boxScalar, BoxedScalar.kind, BoxedScalarKind.allowsTaggedRepresentation,
    BoxedScalar.payload, encodeTagged, Word32.encodeImmediate, hLe1, hLe2, Nat.mul_comm]

/-- **Host-vs-resident discrepancy witness (`box .uint8` on `256`):**
Because `decodeBoxedScalar .uint8 (.i32 256)` truncates `256` to `0`, both
`boxStep .uint8` and `boxReuse .uint8` return `.Return [.i32 1]`, whereas the
emitted `ResidentScalarBox.boxUInt8Function` returns `.i32 513`. -/
theorem boxUInt8_mismatch_256 {sm : Fir.Wasm.Module} {n : Wasm.Module} {tf : Wasm.Function}
    {idx : Nat} {a : Store Host} {b : Store Unit} {tail : List Value}
    (hLeast : ∀ blk ∈ a.host.runtime.heap.released, leastReusable ≤ blk.bytes)
    (adapted : FirTalos.function sm ResidentScalarBox.boxUInt8Function = .ok tf)
    (notImport : n.imports[idx]? = none)
    (found : n.funcs[idx - n.imports.length]? = some tf) :
    boxStep .uint8 .tagged a [.i32 256] = .Return [.i32 1] (clearFailure a) ∧
    boxReuse .uint8 a [.i32 256] = .Return [.i32 1] (clearFailure a) ∧
    TerminatesWith {} n idx b (.i32 256 :: tail)
      (fun final values => final = b ∧ values = .i32 513 :: tail) := by
  have hReplace : replaceHeap (clearFailure a) a.host.runtime.heap = clearFailure a := by
    cases a with | mk _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ h =>
      cases h with | mk rt _ _ _ _ _ =>
        cases rt with | mk hp _ _ _ => rfl
  have hSetHeap : setHeap (clearFailure a) a.host.runtime.heap a.host.runtime.heap.released =
      clearFailure a := by
    cases a with | mk _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ h =>
      cases h with | mk rt _ _ _ _ _ =>
        cases rt with | mk hp _ _ _ =>
          cases hp with | mk _ _ _ => rfl
  refine ⟨?_, ?_, ?_⟩
  · simp [boxStep, decodeBoxedScalar, clearFailure, boxScalar_uint8_eq]
    exact hReplace
  · simp [boxReuse, decodeBoxedScalar, allocStep, allocateIn, clearFailure,
      boxScalar_uint8_eq, takeExact_zero_eq_none hLeast, Except.map]
    exact hSetHeap
  · simpa [show (1 : UInt32) + (256 + 256) = 513 from rfl] using
      boxUInt8_runs (b := b) (bits := 256) (tail := tail) adapted notImport found

/-- **Host-vs-resident discrepancy witness (`box .uint16` on `65536`):**
Because `decodeBoxedScalar .uint16 (.i32 65536)` truncates `65536` to `0`, both
`boxStep .uint16` and `boxReuse .uint16` return `.Return [.i32 1]`, whereas the
emitted `ResidentScalarBox.boxUInt16Function` returns `.i32 131073`. -/
theorem boxUInt16_mismatch_65536 {sm : Fir.Wasm.Module} {n : Wasm.Module} {tf : Wasm.Function}
    {idx : Nat} {a : Store Host} {b : Store Unit} {tail : List Value}
    (hLeast : ∀ blk ∈ a.host.runtime.heap.released, leastReusable ≤ blk.bytes)
    (adapted : FirTalos.function sm ResidentScalarBox.boxUInt16Function = .ok tf)
    (notImport : n.imports[idx]? = none)
    (found : n.funcs[idx - n.imports.length]? = some tf)
    (hPages : 0 < b.mem.pages) :
    boxStep .uint16 .tobject a [.i32 65536] = .Return [.i32 1] (clearFailure a) ∧
    boxReuse .uint16 a [.i32 65536] = .Return [.i32 1] (clearFailure a) ∧
    TerminatesWith {} n idx b (.i32 65536 :: tail)
      (fun final values => final = b ∧ values = .i32 131073 :: tail) := by
  have hReplace : replaceHeap (clearFailure a) a.host.runtime.heap = clearFailure a := by
    cases a with | mk _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ h =>
      cases h with | mk rt _ _ _ _ _ =>
        cases rt with | mk hp _ _ _ => rfl
  have hSetHeap : setHeap (clearFailure a) a.host.runtime.heap a.host.runtime.heap.released =
      clearFailure a := by
    cases a with | mk _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ h =>
      cases h with | mk rt _ _ _ _ _ =>
        cases rt with | mk hp _ _ _ =>
          cases hp with | mk _ _ _ => rfl
  refine ⟨?_, ?_, ?_⟩
  · simp [boxStep, decodeBoxedScalar, clearFailure, boxScalar_uint16_eq]
    exact hReplace
  · simp [boxReuse, decodeBoxedScalar, allocStep, allocateIn, clearFailure,
      boxScalar_uint16_eq, takeExact_zero_eq_none hLeast, Except.map]
    exact hSetHeap
  · simpa [show (1 : UInt32) + (65536 + 65536) = 131073 from rfl] using
      boxUInt16_runs (b := b) (bits := 65536) (tail := tail) adapted notImport found hPages

/-! ## 3. Heap-allocating boxes (`.uint32`, `.uint64`, `.uint64` `.object`, `.usize`, `.float32`, `.float`) -/

private def boxHeaderProgram (aux0 aux1 : UInt32) : Wasm.Program := [
  .localGet 2, .const ObjectKind.boxed.code, .store32 (UInt32.ofNat headerKindOffset),
  .localGet 2, .const liveFlag, .store32 (UInt32.ofNat headerFlagsOffset),
  .localGet 2, .const 1, .store32 (UInt32.ofNat headerRefCountOffset),
  .localGet 2, .const (UInt32.ofNat (headerBytes + boxedPayloadBytes)),
    .store32 (UInt32.ofNat headerAllocationBytesOffset),
  .localGet 2, .const aux0, .store32 (UInt32.ofNat headerAux0Offset),
  .localGet 2, .const aux1, .store32 (UInt32.ofNat headerAux1Offset),
  .localGet 2, .const 0, .store32 (UInt32.ofNat headerAux2Offset),
  .localGet 2, .const 0, .store32 (UInt32.ofNat headerAux3Offset)]

private def retypeLocal1To4Program : Wasm.Program := [
  .localGet 2, .localSet 1,
  .const 0, .load32 0, .localSet 3,
  .const 0, .localGet 1, .store32 0,
  .const 0, .load32 0, .localSet 4,
  .const 0, .localGet 3, .store32 0,
  .localGet 4, .ret]

private def boxUInt32Program (allocIdx : Nat) : Wasm.Program :=
  [.const (UInt32.ofNat (headerBytes + boxedPayloadBytes)), .call allocIdx, .localSet 2] ++
  boxHeaderProgram BoxedScalarKind.uint32.code 4 ++
  [.localGet 2, .localGet 0, .store32 (UInt32.ofNat headerBytes),
   .localGet 2, .const 0, .store32 (UInt32.ofNat (headerBytes + 4))] ++
  retypeLocal1To4Program

private def boxUInt64Program (allocIdx : Nat) : Wasm.Program :=
  [.const (UInt32.ofNat (headerBytes + boxedPayloadBytes)), .call allocIdx, .localSet 2] ++
  boxHeaderProgram BoxedScalarKind.uint64.code 8 ++
  [.localGet 2, .localGet 0, .store64 (UInt32.ofNat headerBytes)] ++
  retypeLocal1To4Program

private def boxUSizeProgram (allocIdx : Nat) : Wasm.Program :=
  [.const (UInt32.ofNat (headerBytes + boxedPayloadBytes)), .call allocIdx, .localSet 2] ++
  boxHeaderProgram BoxedScalarKind.usize.code 4 ++
  [.localGet 2, .localGet 0, .extendUI32, .store64 (UInt32.ofNat headerBytes)] ++
  retypeLocal1To4Program

private def zero40Program : Wasm.Program := [
  .localGet 1, .const 0, .store32 0,
  .localGet 1, .const 0, .store32 4,
  .localGet 1, .const 0, .store32 8,
  .localGet 1, .const 0, .store32 12,
  .localGet 1, .const 0, .store32 16,
  .localGet 1, .const 0, .store32 20,
  .localGet 1, .const 0, .store32 24,
  .localGet 1, .const 0, .store32 28,
  .localGet 1, .const 0, .store32 32,
  .localGet 1, .const 0, .store32 36]

private def floatHeaderProgram (marker payloadBytes : UInt32) : Wasm.Program := [
  .localGet 1, .const ObjectKind.boxed.code, .store32 (UInt32.ofNat headerKindOffset),
  .localGet 1, .const liveFlag, .store32 (UInt32.ofNat headerFlagsOffset),
  .localGet 1, .const 1, .store32 (UInt32.ofNat headerRefCountOffset),
  .localGet 1, .const 40, .store32 (UInt32.ofNat headerAllocationBytesOffset),
  .localGet 1, .const marker, .store32 (UInt32.ofNat headerAux0Offset),
  .localGet 1, .const payloadBytes, .store32 (UInt32.ofNat headerAux1Offset)]

private def retypeLocal1To3Program : Wasm.Program := [
  .const 0, .load32 0, .localSet 2,
  .const 0, .localGet 1, .store32 0,
  .const 0, .load32 0, .localSet 3,
  .const 0, .localGet 2, .store32 0,
  .localGet 3, .ret]

private def boxFloat32Program (allocIdx : Nat) : Wasm.Program :=
  [.const 40, .call allocIdx, .localSet 1] ++
  zero40Program ++
  floatHeaderProgram ResidentFloat.float32BoxMarker 4 ++
  [.localGet 1, .localGet 0, .i32ReinterpretF32, .store32 (UInt32.ofNat headerBytes)] ++
  retypeLocal1To3Program

private def boxFloatProgram (allocIdx : Nat) : Wasm.Program :=
  [.const 40, .call allocIdx, .localSet 1] ++
  zero40Program ++
  floatHeaderProgram ResidentFloat.floatBoxMarker 8 ++
  [.localGet 1, .localGet 0, .i64ReinterpretF64, .store64 (UInt32.ofNat headerBytes)] ++
  retypeLocal1To3Program

private theorem boxUInt32_adapted {sm : Fir.Wasm.Module} {tf : Wasm.Function} {allocIdx : Nat}
    (hAllocIdx : FirTalos.callIndex? sm (.declaration ResidentAllocator.allocateName) = some allocIdx)
    (adapted : FirTalos.function sm ResidentScalarBox.boxUInt32Function = .ok tf) :
    tf.body = boxUInt32Program allocIdx ++
      FirTalos.functionTerminal sm ResidentScalarBox.boxUInt32Function := by
  refine ResidentPrimitives.adaptedFunction_body_of_exact adapted ?_
  have h0 : FirTalos.findFVar? [(valueParam, AbiKind.uint32), (rawLocal, AbiKind.uint32),
      (addressLocal, AbiKind.uint32), (savedScratchLocal, AbiKind.uint32),
      (objectResultLocal, AbiKind.tobject)] valueParam = some 0 := by simp [FirTalos.findFVar?]
  have h1 : FirTalos.findFVar? [(valueParam, AbiKind.uint32), (rawLocal, AbiKind.uint32),
      (addressLocal, AbiKind.uint32), (savedScratchLocal, AbiKind.uint32),
      (objectResultLocal, AbiKind.tobject)] rawLocal = some 1 := by simp [FirTalos.findFVar?, valueParam, rawLocal]
  have h2 : FirTalos.findFVar? [(valueParam, AbiKind.uint32), (rawLocal, AbiKind.uint32),
      (addressLocal, AbiKind.uint32), (savedScratchLocal, AbiKind.uint32),
      (objectResultLocal, AbiKind.tobject)] addressLocal = some 2 := by simp [FirTalos.findFVar?, valueParam, rawLocal, addressLocal]
  have h3 : FirTalos.findFVar? [(valueParam, AbiKind.uint32), (rawLocal, AbiKind.uint32),
      (addressLocal, AbiKind.uint32), (savedScratchLocal, AbiKind.uint32),
      (objectResultLocal, AbiKind.tobject)] savedScratchLocal = some 3 := by simp [FirTalos.findFVar?, valueParam, rawLocal, addressLocal, savedScratchLocal]
  have h4 : FirTalos.findFVar? [(valueParam, AbiKind.uint32), (rawLocal, AbiKind.uint32),
      (addressLocal, AbiKind.uint32), (savedScratchLocal, AbiKind.uint32),
      (objectResultLocal, AbiKind.tobject)] objectResultLocal = some 4 := by simp [FirTalos.findFVar?, valueParam, rawLocal, addressLocal, savedScratchLocal, objectResultLocal]
  simp [ResidentScalarBox.boxUInt32Function, heapUInt32BoxBody, storeAddress32, retypeRaw, u32,
    boxUInt32Program, boxHeaderProgram, retypeLocal1To4Program,
    FirTalos.instructions, FirTalos.instruction, hAllocIdx, h0, h1, h2, h3, h4,
    Bind.bind, Except.bind, pure, Except.pure]

private theorem boxUInt64_adapted {sm : Fir.Wasm.Module} {tf : Wasm.Function} {allocIdx : Nat}
    (hAllocIdx : FirTalos.callIndex? sm (.declaration ResidentAllocator.allocateName) = some allocIdx)
    (adapted : FirTalos.function sm ResidentScalarBox.boxUInt64Function = .ok tf) :
    tf.body = boxUInt64Program allocIdx ++
      FirTalos.functionTerminal sm ResidentScalarBox.boxUInt64Function := by
  refine ResidentPrimitives.adaptedFunction_body_of_exact adapted ?_
  have h0 : FirTalos.findFVar? [(valueParam, AbiKind.uint64), (rawLocal, AbiKind.uint32),
      (addressLocal, AbiKind.uint32), (savedScratchLocal, AbiKind.uint32),
      (objectResultLocal, AbiKind.tobject)] valueParam = some 0 := by simp [FirTalos.findFVar?]
  have h1 : FirTalos.findFVar? [(valueParam, AbiKind.uint64), (rawLocal, AbiKind.uint32),
      (addressLocal, AbiKind.uint32), (savedScratchLocal, AbiKind.uint32),
      (objectResultLocal, AbiKind.tobject)] rawLocal = some 1 := by simp [FirTalos.findFVar?, valueParam, rawLocal]
  have h2 : FirTalos.findFVar? [(valueParam, AbiKind.uint64), (rawLocal, AbiKind.uint32),
      (addressLocal, AbiKind.uint32), (savedScratchLocal, AbiKind.uint32),
      (objectResultLocal, AbiKind.tobject)] addressLocal = some 2 := by simp [FirTalos.findFVar?, valueParam, rawLocal, addressLocal]
  have h3 : FirTalos.findFVar? [(valueParam, AbiKind.uint64), (rawLocal, AbiKind.uint32),
      (addressLocal, AbiKind.uint32), (savedScratchLocal, AbiKind.uint32),
      (objectResultLocal, AbiKind.tobject)] savedScratchLocal = some 3 := by simp [FirTalos.findFVar?, valueParam, rawLocal, addressLocal, savedScratchLocal]
  have h4 : FirTalos.findFVar? [(valueParam, AbiKind.uint64), (rawLocal, AbiKind.uint32),
      (addressLocal, AbiKind.uint32), (savedScratchLocal, AbiKind.uint32),
      (objectResultLocal, AbiKind.tobject)] objectResultLocal = some 4 := by simp [FirTalos.findFVar?, valueParam, rawLocal, addressLocal, savedScratchLocal, objectResultLocal]
  simp [ResidentScalarBox.boxUInt64Function, heapUInt64BoxBody, storeAddress32, storeAddress64,
    retypeRaw, u32, boxUInt64Program, boxHeaderProgram, retypeLocal1To4Program,
    FirTalos.instructions, FirTalos.instruction, hAllocIdx, h0, h1, h2, h3, h4,
    Bind.bind, Except.bind, pure, Except.pure]

private theorem boxUInt64Object_adapted {sm : Fir.Wasm.Module} {tf : Wasm.Function} {allocIdx : Nat}
    (hAllocIdx : FirTalos.callIndex? sm (.declaration ResidentAllocator.allocateName) = some allocIdx)
    (adapted : FirTalos.function sm ResidentScalarBox.boxUInt64ObjectFunction = .ok tf) :
    tf.body = boxUInt64Program allocIdx ++
      FirTalos.functionTerminal sm ResidentScalarBox.boxUInt64ObjectFunction := by
  refine ResidentPrimitives.adaptedFunction_body_of_exact adapted ?_
  have hShape := ResidentScalarBox.boxUInt64ObjectFunction_exactSourceShape
  have hBody := ResidentScalarBox.boxUInt64ObjectFunction_body
  have h0 : FirTalos.findFVar?
      (ResidentScalarBox.boxUInt64ObjectFunction.params.toList ++
        ResidentScalarBox.boxUInt64ObjectFunction.locals.toList)
      ResidentScalarBox.boxUInt64ObjectFunction.params[0]!.1 = some 0 := by
    simp [hShape.1, hShape.2.2.1, ResidentScalarBox.boxUInt64Function]; simp [FirTalos.findFVar?]
  have h1 : FirTalos.findFVar?
      (ResidentScalarBox.boxUInt64ObjectFunction.params.toList ++
        ResidentScalarBox.boxUInt64ObjectFunction.locals.toList)
      ResidentScalarBox.boxUInt64ObjectFunction.locals[0]!.1 = some 1 := by
    simp [hShape.1, hShape.2.2.1, ResidentScalarBox.boxUInt64Function]; simp [FirTalos.findFVar?, valueParam, rawLocal]
  have h2 : FirTalos.findFVar?
      (ResidentScalarBox.boxUInt64ObjectFunction.params.toList ++
        ResidentScalarBox.boxUInt64ObjectFunction.locals.toList)
      ResidentScalarBox.boxUInt64ObjectFunction.locals[1]!.1 = some 2 := by
    simp [hShape.1, hShape.2.2.1, ResidentScalarBox.boxUInt64Function]; simp [FirTalos.findFVar?, valueParam, rawLocal, addressLocal]
  have h3 : FirTalos.findFVar?
      (ResidentScalarBox.boxUInt64ObjectFunction.params.toList ++
        ResidentScalarBox.boxUInt64ObjectFunction.locals.toList)
      ResidentScalarBox.boxUInt64ObjectFunction.locals[2]!.1 = some 3 := by
    simp [hShape.1, hShape.2.2.1, ResidentScalarBox.boxUInt64Function]; simp [FirTalos.findFVar?, valueParam, rawLocal, addressLocal, savedScratchLocal]
  have h4 : FirTalos.findFVar?
      (ResidentScalarBox.boxUInt64ObjectFunction.params.toList ++
        ResidentScalarBox.boxUInt64ObjectFunction.locals.toList)
      ResidentScalarBox.boxUInt64ObjectFunction.locals[3]!.1 = some 4 := by
    simp [hShape.1, hShape.2.2.1, ResidentScalarBox.boxUInt64Function]; simp [FirTalos.findFVar?, valueParam, rawLocal, addressLocal, savedScratchLocal, objectResultLocal]
  rw [hBody]
  simp [boxUInt64Program, boxHeaderProgram, retypeLocal1To4Program,
    FirTalos.instructions, FirTalos.instruction, hAllocIdx, h0, h1, h2, h3, h4,
    Bind.bind, Except.bind, pure, Except.pure]

private theorem boxUSize_adapted {sm : Fir.Wasm.Module} {tf : Wasm.Function} {allocIdx : Nat}
    (hAllocIdx : FirTalos.callIndex? sm (.declaration ResidentAllocator.allocateName) = some allocIdx)
    (adapted : FirTalos.function sm ResidentScalarBox.boxUSizeFunction = .ok tf) :
    tf.body = boxUSizeProgram allocIdx ++
      FirTalos.functionTerminal sm ResidentScalarBox.boxUSizeFunction := by
  refine ResidentPrimitives.adaptedFunction_body_of_exact adapted ?_
  have h0 : FirTalos.findFVar? [(valueParam, AbiKind.usize), (rawLocal, AbiKind.uint32),
      (addressLocal, AbiKind.uint32), (savedScratchLocal, AbiKind.uint32),
      (objectResultLocal, AbiKind.tobject)] valueParam = some 0 := by simp [FirTalos.findFVar?]
  have h1 : FirTalos.findFVar? [(valueParam, AbiKind.usize), (rawLocal, AbiKind.uint32),
      (addressLocal, AbiKind.uint32), (savedScratchLocal, AbiKind.uint32),
      (objectResultLocal, AbiKind.tobject)] rawLocal = some 1 := by simp [FirTalos.findFVar?, valueParam, rawLocal]
  have h2 : FirTalos.findFVar? [(valueParam, AbiKind.usize), (rawLocal, AbiKind.uint32),
      (addressLocal, AbiKind.uint32), (savedScratchLocal, AbiKind.uint32),
      (objectResultLocal, AbiKind.tobject)] addressLocal = some 2 := by simp [FirTalos.findFVar?, valueParam, rawLocal, addressLocal]
  have h3 : FirTalos.findFVar? [(valueParam, AbiKind.usize), (rawLocal, AbiKind.uint32),
      (addressLocal, AbiKind.uint32), (savedScratchLocal, AbiKind.uint32),
      (objectResultLocal, AbiKind.tobject)] savedScratchLocal = some 3 := by simp [FirTalos.findFVar?, valueParam, rawLocal, addressLocal, savedScratchLocal]
  have h4 : FirTalos.findFVar? [(valueParam, AbiKind.usize), (rawLocal, AbiKind.uint32),
      (addressLocal, AbiKind.uint32), (savedScratchLocal, AbiKind.uint32),
      (objectResultLocal, AbiKind.tobject)] objectResultLocal = some 4 := by simp [FirTalos.findFVar?, valueParam, rawLocal, addressLocal, savedScratchLocal, objectResultLocal]
  simp [ResidentScalarBox.boxUSizeFunction, heapUSizeBoxBody, storeAddress32, retypeRaw, u32,
    boxUSizeProgram, boxHeaderProgram, retypeLocal1To4Program,
    FirTalos.instructions, FirTalos.instruction, hAllocIdx, h0, h1, h2, h3, h4,
    Bind.bind, Except.bind, pure, Except.pure]

private theorem boxFloat32_adapted {sm : Fir.Wasm.Module} {tf : Wasm.Function} {allocIdx : Nat}
    (hAllocIdx : FirTalos.callIndex? sm (.declaration ResidentAllocator.allocateName) = some allocIdx)
    (adapted : FirTalos.function sm ResidentFloat.float32BoxFunction = .ok tf) :
    tf.body = boxFloat32Program allocIdx ++
      FirTalos.functionTerminal sm ResidentFloat.float32BoxFunction := by
  refine ResidentPrimitives.adaptedFunction_body_of_exact adapted ?_
  exact FirTalos.Concrete.ResidentFloat.instructions_float32BoxFunction hAllocIdx

private theorem boxFloat_adapted {sm : Fir.Wasm.Module} {tf : Wasm.Function} {allocIdx : Nat}
    (hAllocIdx : FirTalos.callIndex? sm (.declaration ResidentAllocator.allocateName) = some allocIdx)
    (adapted : FirTalos.function sm ResidentFloat.boxFunction = .ok tf) :
    tf.body = boxFloatProgram allocIdx ++
      FirTalos.functionTerminal sm ResidentFloat.boxFunction := by
  refine ResidentPrimitives.adaptedFunction_body_of_exact adapted ?_
  exact FirTalos.Concrete.ResidentFloat.instructions_floatBoxFunction hAllocIdx

/-- Unified outcome of calling ANY heap-allocating resident box function on
`scalar` (for `scalar.kind ∈ {.uint32, .uint64, .usize, .float32, .float}`). -/
def BoxHeapOutcome (n : Wasm.Module) (idx frontierIndex frontier : Nat)
    (blocks : ReleasedBlockIndex) (b : Store Unit) (scalar : BoxedScalar)
    (tail : List Value) : Prop :=
  (∃ blk rest place val,
      blocks.takeExact 40 = some (blk, rest) ∧
      (place = entryAt (slot 40) ∨ ∃ y ∈ rest, place = linkAt y) ∧
      FreeLists (b.mem.write32 place val) frontier rest ∧
      TerminatesWith {} n idx b (physicalOfLane scalar.lane :: tail)
        (fun b' out =>
          b' = { b with mem := (writeBoxBytes (b.mem.write32 place val) (UInt32.ofNat blk.address.value) scalar) } ∧
          out = .i32 (UInt32.ofNat blk.address.value) :: tail)) ∨
  (blocks.takeExact 40 = none ∧
      frontier + 40 < UInt32.size ∧
      pagesFor (frontier + 40) ≤ max b.mem.pages (b.memoryCap n 0) ∧
      AtFrontier (bumped b frontierIndex (frontier + 40)) frontierIndex (frontier + 40) ∧
      FreeLists (bumped b frontierIndex (frontier + 40)).mem (frontier + 40) blocks ∧
      TerminatesWith {} n idx b (physicalOfLane scalar.lane :: tail)
        (fun b' out =>
          let b1 := bumped b frontierIndex (frontier + 40)
          b' = { b1 with mem := writeBoxBytes b1.mem (UInt32.ofNat frontier) scalar } ∧
          out = .i32 (UInt32.ofNat frontier) :: tail)) ∨
  (blocks.takeExact 40 = none ∧
      (UInt32.size ≤ frontier + 40 ∨
        b.mem.pages < pagesFor (frontier + 40) ∧ b.memoryCap n 0 < pagesFor (frontier + 40)) ∧
      ∃ fuel, ∀ more ≥ fuel, Wasm.run more n idx b (physicalOfLane scalar.lane :: tail) {} =
        .Trap (setFrontierStore b frontierIndex ResidentAllocator.oomFrontierMark) "unreachable")

/-- Generic driver turning any allocator-then-box-write body proof into
`BoxHeapOutcome` (reuse + bump + OOM) via `FreeListsCode`. -/
private theorem boxHeap_outcome_of_wp
    {sm : Fir.Wasm.Module} {n : Wasm.Module} {allocFn tf : Wasm.Function}
    {allocIdx idx frontierIndex frontier : Nat} {blocks : ReleasedBlockIndex}
    {b : Store Unit} {scalar : BoxedScalar} {tail : List Value}
    {initLocals : List Value} {restBody : Wasm.Program}
    (hAllocAdapted : FirTalos.function sm (ResidentAllocator.allocateFunction frontierIndex) = .ok allocFn)
    (hAllocNotImp : n.imports[allocIdx]? = none)
    (hAllocFound : n.funcs[allocIdx - n.imports.length]? = some allocFn)
    (hMem32 : n.memIs64 = false)
    (hNotImp : n.imports[idx]? = none)
    (hFound : n.funcs[idx - n.imports.length]? = some tf)
    (hParams : tf.params.length = 1)
    (hLocals : tf.locals.map Wasm.ValueType.zero = initLocals)
    (_hResults : tf.results.length = 1)
    (hBody : tf.body = .const 40 :: .call allocIdx :: restBody)
    (hHere : AtFrontier b frontierIndex frontier)
    (hLists : FreeLists b.mem frontier blocks)
    (hRest : ∀ (st1 : Store Unit) (addr : Nat),
      heapBase ≤ addr → addr + 40 ≤ st1.mem.pages * wasmPageBytes → addr + 40 ≤ UInt32.size →
      Wasm.wp n restBody
        (FunctionBodyPost tf (physicalOfLane scalar.lane :: tail) fun b' out =>
          b' = { st1 with mem := writeBoxBytes st1.mem (UInt32.ofNat addr) scalar } ∧
          out = .i32 (UInt32.ofNat addr) :: tail)
        st1 ⟨[physicalOfLane scalar.lane], initLocals, [.i32 (UInt32.ofNat addr)]⟩ {}) :
    BoxHeapOutcome n idx frontierIndex frontier blocks b scalar tail := by
  have hTakeCase : (∃ blk rest, blocks.takeExact 40 = some (blk, rest)) ∨
      blocks.takeExact 40 = none := by
    cases h : blocks.takeExact 40 with
    | none => exact .inr rfl
    | some p => exact .inl ⟨p.1, p.2, rfl⟩
  rcases hTakeCase with ⟨blk, rest, hTake⟩ | hNone
  · -- Case 1: Reuse released 40-byte block
    obtain ⟨place, val, hPlace, hLists', hAllocRun⟩ :=
      alloc_reuse hAllocAdapted hAllocNotImp hAllocFound hHere hLists hTake
    obtain ⟨before, after, hEq, _, _, hBytes⟩ := takeExact_split hTake
    have hMemBlk : blk ∈ blocks := by simp [hEq]
    have hDead := hLists.dead blk hMemBlk
    have hAddrBase : heapBase ≤ blk.address.value := hDead.base
    have hAddrLim : blk.address.value + 40 ≤ frontier := by rw [← hBytes]; exact hDead.limit
    have hAddrPages : blk.address.value + 40 ≤ (b.mem.write32 place val).pages * wasmPageBytes := by
      rw [ResidentMemoryRel.write32_pages]; exact Nat.le_trans hAddrLim hHere.inside
    have hAddrU32 : blk.address.value + 40 ≤ UInt32.size :=
      Nat.le_trans hAddrLim (Nat.le_of_lt hLists.fits)
    refine .inl ⟨blk, rest, place, val, hTake, hPlace, hLists', ?_⟩
    apply FirTalos.Correctness.terminatesWith_of_wp_body_at hNotImp hFound
    rw [hBody]
    simp only [Wasm.Function.numParams, hParams, Wasm.Function.toLocals, hLocals,
      List.take_succ_cons, List.take_zero, List.reverse_cons, List.reverse_nil, List.nil_append,
      Wasm.wp_const_cons]
    refine Wasm.wp_call_tw hAllocRun fun st1 vs hPost => ?_
    obtain ⟨rfl, rfl⟩ := hPost
    exact hRest { b with mem := b.mem.write32 place val } blk.address.value hAddrBase hAddrPages hAddrU32
  · -- Case 2 or 3: Bump or OOM
    by_cases hFits : frontier + 40 < UInt32.size
    · by_cases hRoom : pagesFor (frontier + 40) ≤ b.memoryCap n 0
      · -- Case 2a: Bump at frontier (possibly growing pages)
        obtain ⟨hHere', hLists', hAllocRun⟩ :=
          alloc_bump hAllocAdapted hAllocNotImp hAllocFound hMem32 hHere hLists hNone
            (by decide) (by decide) hFits hRoom
        refine .inr (.inl ⟨hNone, hFits, Nat.le_trans hRoom (Nat.le_max_right ..), hHere', hLists', ?_⟩)
        apply FirTalos.Correctness.terminatesWith_of_wp_body_at hNotImp hFound
        rw [hBody]
        simp only [Wasm.Function.numParams, hParams, Wasm.Function.toLocals, hLocals,
          List.take_succ_cons, List.take_zero, List.reverse_cons, List.reverse_nil, List.nil_append,
          Wasm.wp_const_cons]
        refine Wasm.wp_call_tw hAllocRun fun st1 vs hPost => ?_
        obtain ⟨rfl, rfl⟩ := hPost
        exact hRest _ frontier hHere.base hHere'.inside (Nat.le_of_lt hFits)
      · by_cases hNeedGrow : b.mem.pages < pagesFor (frontier + 40)
        · -- Case 3a: OOM (memory.grow fails)
          have hFull : UInt32.size ≤ frontier + 40 ∨
              b.mem.pages < pagesFor (frontier + 40) ∧ b.memoryCap n 0 < pagesFor (frontier + 40) :=
            .inr ⟨hNeedGrow, Nat.lt_of_not_le hRoom⟩
          have hOom := alloc_oom (env := {}) hAllocAdapted hAllocNotImp hAllocFound hMem32 hHere hLists hNone
            (by decide) (by decide) (by decide) hFull
          refine .inr (.inr ⟨hNone, hFull, ?_⟩)
          apply traps_of_wp hNotImp hFound
          rw [hBody]
          simp only [Wasm.Function.numParams, hParams, Wasm.Function.toLocals, hLocals,
            List.take_succ_cons, List.take_zero, List.reverse_cons, List.reverse_nil, List.nil_append,
            Wasm.wp_const_cons]
          exact wp_call_trap hOom rfl
        · -- Case 2b: Already enough pages (`pagesFor (frontier + 40) ≤ b.mem.pages`), no grow!
          have hNoGrow : pagesFor (frontier + 40) ≤ b.mem.pages := Nat.le_of_not_lt hNeedGrow
          have hBase : 1024 ≤ frontier := hHere.base
          have hPages := hHere.pages
          have hPage : wasmPageBytes = 65536 := rfl
          have hSize : UInt32.size = 4294967296 := rfl
          have hNeed : pagesFor (frontier + 40) ≤ 65536 := by simp only [pagesFor, hPage]; omega
          have hOldNat : (UInt32.ofNat b.mem.pages).toNat = b.mem.pages :=
            UInt32.toNat_ofNat_of_lt' (by omega)
          have hNeedNat : (UInt32.ofNat (pagesFor (frontier + 40))).toNat = pagesFor (frontier + 40) :=
            UInt32.toNat_ofNat_of_lt' (by omega)
          have hSum : UInt32.ofNat frontier + UInt32.ofNat 40 = UInt32.ofNat (frontier + 40) :=
            (UInt32.ofNat_add ..).symm
          have hNeedWord : (1 : UInt32) + (UInt32.ofNat (frontier + 40) - 1) >>> (16 % 32) =
              UInt32.ofNat (pagesFor (frontier + 40)) := by
            rw [UInt32.add_comm]
            apply UInt32.toNat_inj.mp
            rw [hNeedNat]
            exact ResidentAllocatorRel.pagesForEnd_word_toNat (by omega) hFits
          have hBumpedEq : bumped b frontierIndex (frontier + 40) =
              setFrontierStore b frontierIndex (UInt32.ofNat (frontier + 40)) := by
            simp [bumped, Nat.max_eq_left hNoGrow]
          have hHere' := hHere.bumped (bytes := 40) (by decide) hFits
          have hLists' : FreeLists (bumped b frontierIndex (frontier + 40)).mem (frontier + 40) blocks :=
            free_lists_frame hLists (Nat.le_add_right ..) hFits fun _ _ => rfl
          have hAllocRun : Wasm.TerminatesWith {} n allocIdx b [.i32 (UInt32.ofNat 40)]
              (fun st' values => st' = bumped b frontierIndex (frontier + 40) ∧
                values = [.i32 (UInt32.ofNat frontier)]) := by
            refine allocate_returns hAllocAdapted hAllocNotImp hAllocFound ?_
            refine wp_allocate sm hHere hLists (by decide) (by decide) (by decide)
              (fun done x todo split _ size => ?_)
              (fun _ e s p n' => ?_)
            · have : x ∈ inSlot blocks (slot 40) := by simp [split]
              exact absurd size (takeExact_none hNone x (List.mem_filter.mp this).1)
            · simp only [allocateSuffixProgram, oomWhenTrueProgram, pagesForEndProgram,
                List.cons_append, List.nil_append]
              refine wp_sum (x := UInt32.ofNat frontier) (y := UInt32.ofNat 40) rfl rfl
                (L' := searchFrame (UInt32.ofNat 40) (UInt32.ofNat frontier)
                  (UInt32.ofNat (frontier + 40)) s (entryAt (slot 40)) 0 p n')
                (fun _ => by rw [hSum]; rfl) rfl ?_
              refine wp_not_less (x := UInt32.ofNat (frontier + 40)) (y := UInt32.ofNat frontier) rfl rfl (by
                rw [UInt32.lt_iff_toNat_lt, UInt32.toNat_ofNat_of_lt' hFits,
                  UInt32.toNat_ofNat_of_lt' (by omega)]; omega) ?_
              simp only [searchFrame, Wasm.wp_localGet_cons, Wasm.wp_localSet_cons, Wasm.Locals.get,
                Wasm.Locals.set?, List.length_cons, List.length_nil, List.getElem?_cons_succ,
                List.getElem?_cons_zero, List.set_cons_succ, List.set_cons_zero, Nat.reduceAdd,
                Nat.reduceSub, Nat.reduceLT, ite_true, ite_false, Wasm.wp_const_cons, Wasm.wp_sub_cons,
                Wasm.wp_shrU_cons, Wasm.wp_add_cons, Wasm.wp_memorySize_cons, hMem32,
                Wasm.sizeValue_false, Wasm.wp_ltU_cons, hNeedWord]
              refine Wasm.wp_iff_cons rfl ?_
              rw [ite_eq_right (c := UInt32.ofNat b.mem.pages < _)
                (by rw [UInt32.lt_iff_toNat_lt, hOldNat, hNeedNat]; exact hNeedGrow),
                ite_eq_right (by decide)]
              simp [hBumpedEq, setFrontierStore, hHere.global]
          refine .inr (.inl ⟨hNone, hFits, Nat.le_trans hNoGrow (Nat.le_max_left ..), hHere', hLists', ?_⟩)
          apply FirTalos.Correctness.terminatesWith_of_wp_body_at hNotImp hFound
          rw [hBody]
          simp only [Wasm.Function.numParams, hParams, Wasm.Function.toLocals, hLocals,
            List.take_succ_cons, List.take_zero, List.reverse_cons, List.reverse_nil, List.nil_append,
            Wasm.wp_const_cons]
          refine Wasm.wp_call_tw hAllocRun fun st1 vs hPost => ?_
          obtain ⟨rfl, rfl⟩ := hPost
          exact hRest _ frontier hHere.base hHere'.inside (Nat.le_of_lt hFits)
    · -- Case 3b: OOM (u32 wraparound)
      have hFull : UInt32.size ≤ frontier + 40 ∨
          b.mem.pages < pagesFor (frontier + 40) ∧ b.memoryCap n 0 < pagesFor (frontier + 40) :=
        .inl (Nat.le_of_not_lt hFits)
      have hOom := alloc_oom (env := {}) hAllocAdapted hAllocNotImp hAllocFound hMem32 hHere hLists hNone
        (by decide) (by decide) (by decide) hFull
      refine .inr (.inr ⟨hNone, hFull, ?_⟩)
      apply traps_of_wp hNotImp hFound
      rw [hBody]
      simp only [Wasm.Function.numParams, hParams, Wasm.Function.toLocals, hLocals,
        List.take_succ_cons, List.take_zero, List.reverse_cons, List.reverse_nil, List.nil_append,
        Wasm.wp_const_cons]
      exact wp_call_trap hOom rfl

/-- `ResidentScalarBox.boxUInt32Function` handles reuse, bump, and OOM via
`FreeListsCode`. -/
theorem boxUInt32_runs
    {sm : Fir.Wasm.Module} {n : Wasm.Module} {allocFn tf : Wasm.Function}
    {allocIdx idx frontierIndex frontier : Nat} {blocks : ReleasedBlockIndex}
    {b : Store Unit} {value : UInt32} {tail : List Value}
    (hAllocIdx : FirTalos.callIndex? sm (.declaration ResidentAllocator.allocateName) = some allocIdx)
    (hAllocAdapted : FirTalos.function sm (ResidentAllocator.allocateFunction frontierIndex) = .ok allocFn)
    (hAllocNotImp : n.imports[allocIdx]? = none)
    (hAllocFound : n.funcs[allocIdx - n.imports.length]? = some allocFn)
    (hMem32 : n.memIs64 = false)
    (adapted : FirTalos.function sm ResidentScalarBox.boxUInt32Function = .ok tf)
    (hNotImp : n.imports[idx]? = none)
    (hFound : n.funcs[idx - n.imports.length]? = some tf)
    (hHere : AtFrontier b frontierIndex frontier)
    (hLists : FreeLists b.mem frontier blocks) :
    BoxHeapOutcome n idx frontierIndex frontier blocks b (.uint32 value) tail := by
  obtain ⟨paramsEq, localsEq, resultsEq⟩ := FirTalos.Correctness.function_preserves_signature adapted
  have hParams : tf.params.length = 1 := by rw [paramsEq]; rfl
  have hLocals : tf.locals.map Wasm.ValueType.zero = [.i32 0, .i32 0, .i32 0, .i32 0] := by
    rw [localsEq]; rfl
  have hResults : tf.results.length = 1 := by rw [resultsEq]; rfl
  have hBody : tf.body = .const 40 :: .call allocIdx ::
      (.localSet 2 :: boxHeaderProgram BoxedScalarKind.uint32.code 4 ++
        [.localGet 2, .localGet 0, .store32 (UInt32.ofNat headerBytes),
         .localGet 2, .const 0, .store32 (UInt32.ofNat (headerBytes + 4))] ++
        retypeLocal1To4Program ++
        FirTalos.functionTerminal sm ResidentScalarBox.boxUInt32Function) := by
    rw [boxUInt32_adapted hAllocIdx adapted]
    simp [boxUInt32Program, headerBytes, boxedPayloadBytes, List.cons_append, List.append_assoc]
  refine boxHeap_outcome_of_wp hAllocAdapted hAllocNotImp hAllocFound hMem32 hNotImp hFound
    hParams hLocals hResults hBody hHere hLists fun st1 addr hBase hPages hU32 => ?_
  have hU32Sz : UInt32.size = 4294967296 := rfl
  have hAddrNat : (UInt32.ofNat addr).toNat = addr :=
    UInt32.toNat_ofNat_of_lt' (by omega)
  have hPagesPos : 0 < st1.mem.pages := by
    unfold heapBase at hBase; unfold wasmPageBytes at hPages; omega
  have hB32 : ¬ ((UInt32.ofNat addr).toNat + (UInt32.ofNat headerBytes).toNat + 4 >
      st1.mem.pages * 65536) := by
    rw [hAddrNat]; unfold wasmPageBytes at hPages; unfold headerBytes; simp; omega
  have hB36 : ¬ ((UInt32.ofNat addr).toNat + (UInt32.ofNat (headerBytes + 4)).toNat + 4 >
      st1.mem.pages * 65536) := by
    rw [hAddrNat]; unfold wasmPageBytes at hPages; unfold headerBytes; simp; omega
  simp only [List.cons_append, List.append_assoc, Wasm.wp_localSet_cons, Wasm.Locals.set?,
    List.length_cons, List.length_nil, Nat.reduceAdd, Nat.reduceSub, Nat.reduceLT,
    ite_true, ite_false, List.set_cons_succ, List.set_cons_zero, boxHeaderProgram]
  refine wp_storeBoxHeader32 (addrIdx := 2) (addr := UInt32.ofNat addr) rfl
    (by rw [hAddrNat]; omega) ?_
  have hWordVal : UInt32.ofNat (Word32.ofUInt32 value).value = value := UInt32.ofNat_toNat
  have hRetypeSplit : retypeLocal1To4Program = [.localGet 2, .localSet 1] ++ retypeWord0Program 1 3 4 := rfl
  rw [hRetypeSplit]
  simp only [List.nil_append, List.cons_append,
    BoxedScalar.lane, physicalOfLane, hWordVal,
    Wasm.wp_localGet_cons, Wasm.Locals.get, List.length_cons, List.length_nil,
    Nat.reduceAdd, Nat.reduceSub, Nat.reduceLT, ite_true, ite_false,
    List.getElem?_cons_zero, List.getElem?_cons_succ,
    Wasm.wp_store32_cons, Wasm.wp_const_cons, ResidentMemoryRel.write32_pages,
    hB32, hB36, Wasm.wp_localSet_cons, Wasm.Locals.set?, List.set_cons_zero, List.set_cons_succ]
  have hMemEq :
      ((((((((((st1.mem.write32 (UInt32.ofNat addr + UInt32.ofNat headerKindOffset) ObjectKind.boxed.code).write32
        (UInt32.ofNat addr + UInt32.ofNat headerFlagsOffset) liveFlag).write32
        (UInt32.ofNat addr + UInt32.ofNat headerRefCountOffset) 1).write32
        (UInt32.ofNat addr + UInt32.ofNat headerAllocationBytesOffset)
          (UInt32.ofNat (headerBytes + boxedPayloadBytes))).write32
        (UInt32.ofNat addr + UInt32.ofNat headerAux0Offset) BoxedScalarKind.uint32.code).write32
        (UInt32.ofNat addr + UInt32.ofNat headerAux1Offset) 4).write32
        (UInt32.ofNat addr + UInt32.ofNat headerAux2Offset) 0).write32
        (UInt32.ofNat addr + UInt32.ofNat headerAux3Offset) 0).write32
        (UInt32.ofNat addr + UInt32.ofNat headerBytes) value).write32
        (UInt32.ofNat addr + UInt32.ofNat (headerBytes + 4)) 0) =
      writeBoxBytes st1.mem (UInt32.ofNat addr) (.uint32 value) := by
    have hSum : UInt32.ofNat addr + UInt32.ofNat (headerBytes + 4) =
        (UInt32.ofNat addr + UInt32.ofNat headerBytes) + 4 := by
      rw [UInt32.add_assoc]; rfl
    rw [hSum, write32_pair_zero_eq_write64]
    · rfl
    · rw [UInt32.toNat_add, hAddrNat]
      have : (UInt32.ofNat headerBytes).toNat = 32 := rfl
      rw [this, Nat.mod_eq_of_lt (by omega)]
      omega
  rw [hMemEq]
  simp only [retypeWord0Program, List.cons_append]
  refine wp_retypeWord0 (srcIdx := 1) (savedIdx := 3) (dstIdx := 4)
    (ls1 := [.i32 (UInt32.ofNat addr), .i32 (UInt32.ofNat addr),
      .i32 ((writeBoxBytes st1.mem (UInt32.ofNat addr) (.uint32 value)).read32 0), .i32 0])
    (ls2 := [.i32 (UInt32.ofNat addr), .i32 (UInt32.ofNat addr),
      .i32 ((writeBoxBytes st1.mem (UInt32.ofNat addr) (.uint32 value)).read32 0), .i32 (UInt32.ofNat addr)])
    (by simp [writeBoxBytes_pages, hPagesPos]) rfl rfl rfl rfl rfl ?_
  simp [FirTalos.Correctness.FunctionBodyPost, Wasm.Function.numParams, hParams, hResults]

/-- `ResidentScalarBox.boxUInt64Function` handles reuse, bump, and OOM via
`FreeListsCode`. -/
theorem boxUInt64_runs
    {sm : Fir.Wasm.Module} {n : Wasm.Module} {allocFn tf : Wasm.Function}
    {allocIdx idx frontierIndex frontier : Nat} {blocks : ReleasedBlockIndex}
    {b : Store Unit} {value : UInt64} {tail : List Value}
    (hAllocIdx : FirTalos.callIndex? sm (.declaration ResidentAllocator.allocateName) = some allocIdx)
    (hAllocAdapted : FirTalos.function sm (ResidentAllocator.allocateFunction frontierIndex) = .ok allocFn)
    (hAllocNotImp : n.imports[allocIdx]? = none)
    (hAllocFound : n.funcs[allocIdx - n.imports.length]? = some allocFn)
    (hMem32 : n.memIs64 = false)
    (adapted : FirTalos.function sm ResidentScalarBox.boxUInt64Function = .ok tf)
    (hNotImp : n.imports[idx]? = none)
    (hFound : n.funcs[idx - n.imports.length]? = some tf)
    (hHere : AtFrontier b frontierIndex frontier)
    (hLists : FreeLists b.mem frontier blocks) :
    BoxHeapOutcome n idx frontierIndex frontier blocks b (.uint64 value) tail := by
  obtain ⟨paramsEq, localsEq, resultsEq⟩ := FirTalos.Correctness.function_preserves_signature adapted
  have hParams : tf.params.length = 1 := by rw [paramsEq]; rfl
  have hLocals : tf.locals.map Wasm.ValueType.zero = [.i32 0, .i32 0, .i32 0, .i32 0] := by
    rw [localsEq]; rfl
  have hResults : tf.results.length = 1 := by rw [resultsEq]; rfl
  have hBody : tf.body = .const 40 :: .call allocIdx ::
      (.localSet 2 :: boxHeaderProgram BoxedScalarKind.uint64.code 8 ++
        [.localGet 2, .localGet 0, .store64 (UInt32.ofNat headerBytes)] ++
        retypeLocal1To4Program ++
        FirTalos.functionTerminal sm ResidentScalarBox.boxUInt64Function) := by
    rw [boxUInt64_adapted hAllocIdx adapted]
    simp [boxUInt64Program, headerBytes, boxedPayloadBytes, List.cons_append, List.append_assoc]
  refine boxHeap_outcome_of_wp hAllocAdapted hAllocNotImp hAllocFound hMem32 hNotImp hFound
    hParams hLocals hResults hBody hHere hLists fun st1 addr hBase hPages hU32 => ?_
  have hU32Sz : UInt32.size = 4294967296 := rfl
  have hAddrNat : (UInt32.ofNat addr).toNat = addr :=
    UInt32.toNat_ofNat_of_lt' (by omega)
  have hPagesPos : 0 < st1.mem.pages := by
    unfold heapBase at hBase; unfold wasmPageBytes at hPages; omega
  have hB64 : ¬ ((UInt32.ofNat addr).toNat + (UInt32.ofNat headerBytes).toNat + 8 >
      st1.mem.pages * 65536) := by
    rw [hAddrNat]; unfold wasmPageBytes at hPages; unfold headerBytes; simp; omega
  simp only [List.cons_append, List.append_assoc, Wasm.wp_localSet_cons, Wasm.Locals.set?,
    List.length_cons, List.length_nil, Nat.reduceAdd, Nat.reduceSub, Nat.reduceLT,
    ite_true, ite_false, List.set_cons_succ, List.set_cons_zero, boxHeaderProgram]
  refine wp_storeBoxHeader32 (addrIdx := 2) (addr := UInt32.ofNat addr) rfl
    (by rw [hAddrNat]; omega) ?_
  simp only [List.nil_append, BoxedScalar.lane, physicalOfLane, Wasm.wp_localGet_cons, Wasm.Locals.get, List.length_cons, List.length_nil,
    Nat.reduceAdd, Nat.reduceSub, Nat.reduceLT, ite_true, ite_false,
    List.getElem?_cons_zero, List.getElem?_cons_succ,
    Wasm.wp_store64_cons, ResidentMemoryRel.write32_pages, hB64,
    retypeLocal1To4Program, List.cons_append,
    Wasm.wp_localSet_cons, Wasm.Locals.set?, List.set_cons_zero, List.set_cons_succ]
  have hMemEq :
      (((((((((st1.mem.write32 (UInt32.ofNat addr + UInt32.ofNat headerKindOffset) ObjectKind.boxed.code).write32
        (UInt32.ofNat addr + UInt32.ofNat headerFlagsOffset) liveFlag).write32
        (UInt32.ofNat addr + UInt32.ofNat headerRefCountOffset) 1).write32
        (UInt32.ofNat addr + UInt32.ofNat headerAllocationBytesOffset)
          (UInt32.ofNat (headerBytes + boxedPayloadBytes))).write32
        (UInt32.ofNat addr + UInt32.ofNat headerAux0Offset) BoxedScalarKind.uint64.code).write32
        (UInt32.ofNat addr + UInt32.ofNat headerAux1Offset) 8).write32
        (UInt32.ofNat addr + UInt32.ofNat headerAux2Offset) 0).write32
        (UInt32.ofNat addr + UInt32.ofNat headerAux3Offset) 0).write64
        (UInt32.ofNat addr + UInt32.ofNat headerBytes) value) =
      writeBoxBytes st1.mem (UInt32.ofNat addr) (.uint64 value) := rfl
  rw [hMemEq]
  refine wp_retypeWord0 (srcIdx := 1) (savedIdx := 3) (dstIdx := 4)
    (ls1 := [.i32 (UInt32.ofNat addr), .i32 (UInt32.ofNat addr),
      .i32 ((writeBoxBytes st1.mem (UInt32.ofNat addr) (.uint64 value)).read32 0), .i32 0])
    (ls2 := [.i32 (UInt32.ofNat addr), .i32 (UInt32.ofNat addr),
      .i32 ((writeBoxBytes st1.mem (UInt32.ofNat addr) (.uint64 value)).read32 0), .i32 (UInt32.ofNat addr)])
    (by simp [writeBoxBytes_pages, hPagesPos]) rfl rfl rfl rfl rfl ?_
  simp [FirTalos.Correctness.FunctionBodyPost, Wasm.Function.numParams, hParams, hResults]

/-- `ResidentScalarBox.boxUInt64ObjectFunction` (the `.object` result alias)
handles reuse, bump, and OOM identically to `boxUInt64Function`. -/
theorem boxUInt64Object_runs
    {sm : Fir.Wasm.Module} {n : Wasm.Module} {allocFn tf : Wasm.Function}
    {allocIdx idx frontierIndex frontier : Nat} {blocks : ReleasedBlockIndex}
    {b : Store Unit} {value : UInt64} {tail : List Value}
    (hAllocIdx : FirTalos.callIndex? sm (.declaration ResidentAllocator.allocateName) = some allocIdx)
    (hAllocAdapted : FirTalos.function sm (ResidentAllocator.allocateFunction frontierIndex) = .ok allocFn)
    (hAllocNotImp : n.imports[allocIdx]? = none)
    (hAllocFound : n.funcs[allocIdx - n.imports.length]? = some allocFn)
    (hMem32 : n.memIs64 = false)
    (adapted : FirTalos.function sm ResidentScalarBox.boxUInt64ObjectFunction = .ok tf)
    (hNotImp : n.imports[idx]? = none)
    (hFound : n.funcs[idx - n.imports.length]? = some tf)
    (hHere : AtFrontier b frontierIndex frontier)
    (hLists : FreeLists b.mem frontier blocks) :
    BoxHeapOutcome n idx frontierIndex frontier blocks b (.uint64 value) tail := by
  obtain ⟨paramsEq, localsEq, resultsEq⟩ := FirTalos.Correctness.function_preserves_signature adapted
  have hShape := ResidentScalarBox.boxUInt64ObjectFunction_exactSourceShape
  have hParams : tf.params.length = 1 := by rw [paramsEq, hShape.1]; rfl
  have hLocals : tf.locals.map Wasm.ValueType.zero = [.i32 0, .i32 0, .i32 0, .i32 0] := by
    rw [localsEq, hShape.2.2.1]; rfl
  have hResults : tf.results.length = 1 := by rw [resultsEq, hShape.2.1]; rfl
  have hBody : tf.body = .const 40 :: .call allocIdx ::
      (.localSet 2 :: boxHeaderProgram BoxedScalarKind.uint64.code 8 ++
        [.localGet 2, .localGet 0, .store64 (UInt32.ofNat headerBytes)] ++
        retypeLocal1To4Program ++
        FirTalos.functionTerminal sm ResidentScalarBox.boxUInt64ObjectFunction) := by
    rw [boxUInt64Object_adapted hAllocIdx adapted]
    simp [boxUInt64Program, headerBytes, boxedPayloadBytes, List.cons_append, List.append_assoc]
  refine boxHeap_outcome_of_wp hAllocAdapted hAllocNotImp hAllocFound hMem32 hNotImp hFound
    hParams hLocals hResults hBody hHere hLists fun st1 addr hBase hPages hU32 => ?_
  have hU32Sz : UInt32.size = 4294967296 := rfl
  have hAddrNat : (UInt32.ofNat addr).toNat = addr :=
    UInt32.toNat_ofNat_of_lt' (by omega)
  have hPagesPos : 0 < st1.mem.pages := by
    unfold heapBase at hBase; unfold wasmPageBytes at hPages; omega
  have hB64 : ¬ ((UInt32.ofNat addr).toNat + (UInt32.ofNat headerBytes).toNat + 8 >
      st1.mem.pages * 65536) := by
    rw [hAddrNat]; unfold wasmPageBytes at hPages; unfold headerBytes; simp; omega
  simp only [List.cons_append, List.append_assoc, Wasm.wp_localSet_cons, Wasm.Locals.set?,
    List.length_cons, List.length_nil, Nat.reduceAdd, Nat.reduceSub, Nat.reduceLT,
    ite_true, ite_false, List.set_cons_succ, List.set_cons_zero, boxHeaderProgram]
  refine wp_storeBoxHeader32 (addrIdx := 2) (addr := UInt32.ofNat addr) rfl
    (by rw [hAddrNat]; omega) ?_
  simp only [List.nil_append, BoxedScalar.lane, physicalOfLane, Wasm.wp_localGet_cons, Wasm.Locals.get, List.length_cons, List.length_nil,
    Nat.reduceAdd, Nat.reduceSub, Nat.reduceLT, ite_true, ite_false,
    List.getElem?_cons_zero, List.getElem?_cons_succ,
    Wasm.wp_store64_cons, ResidentMemoryRel.write32_pages, hB64,
    retypeLocal1To4Program, List.cons_append,
    Wasm.wp_localSet_cons, Wasm.Locals.set?, List.set_cons_zero, List.set_cons_succ]
  have hMemEq :
      (((((((((st1.mem.write32 (UInt32.ofNat addr + UInt32.ofNat headerKindOffset) ObjectKind.boxed.code).write32
        (UInt32.ofNat addr + UInt32.ofNat headerFlagsOffset) liveFlag).write32
        (UInt32.ofNat addr + UInt32.ofNat headerRefCountOffset) 1).write32
        (UInt32.ofNat addr + UInt32.ofNat headerAllocationBytesOffset)
          (UInt32.ofNat (headerBytes + boxedPayloadBytes))).write32
        (UInt32.ofNat addr + UInt32.ofNat headerAux0Offset) BoxedScalarKind.uint64.code).write32
        (UInt32.ofNat addr + UInt32.ofNat headerAux1Offset) 8).write32
        (UInt32.ofNat addr + UInt32.ofNat headerAux2Offset) 0).write32
        (UInt32.ofNat addr + UInt32.ofNat headerAux3Offset) 0).write64
        (UInt32.ofNat addr + UInt32.ofNat headerBytes) value) =
      writeBoxBytes st1.mem (UInt32.ofNat addr) (.uint64 value) := rfl
  rw [hMemEq]
  refine wp_retypeWord0 (srcIdx := 1) (savedIdx := 3) (dstIdx := 4)
    (ls1 := [.i32 (UInt32.ofNat addr), .i32 (UInt32.ofNat addr),
      .i32 ((writeBoxBytes st1.mem (UInt32.ofNat addr) (.uint64 value)).read32 0), .i32 0])
    (ls2 := [.i32 (UInt32.ofNat addr), .i32 (UInt32.ofNat addr),
      .i32 ((writeBoxBytes st1.mem (UInt32.ofNat addr) (.uint64 value)).read32 0), .i32 (UInt32.ofNat addr)])
    (by simp [writeBoxBytes_pages, hPagesPos]) rfl rfl rfl rfl rfl ?_
  simp [FirTalos.Correctness.FunctionBodyPost, Wasm.Function.numParams, hParams, hResults]

/-- `ResidentScalarBox.boxUSizeFunction` handles reuse, bump, and OOM via
`FreeListsCode`. -/
theorem boxUSize_runs
    {sm : Fir.Wasm.Module} {n : Wasm.Module} {allocFn tf : Wasm.Function}
    {allocIdx idx frontierIndex frontier : Nat} {blocks : ReleasedBlockIndex}
    {b : Store Unit} {value : UInt32} {tail : List Value}
    (hAllocIdx : FirTalos.callIndex? sm (.declaration ResidentAllocator.allocateName) = some allocIdx)
    (hAllocAdapted : FirTalos.function sm (ResidentAllocator.allocateFunction frontierIndex) = .ok allocFn)
    (hAllocNotImp : n.imports[allocIdx]? = none)
    (hAllocFound : n.funcs[allocIdx - n.imports.length]? = some allocFn)
    (hMem32 : n.memIs64 = false)
    (adapted : FirTalos.function sm ResidentScalarBox.boxUSizeFunction = .ok tf)
    (hNotImp : n.imports[idx]? = none)
    (hFound : n.funcs[idx - n.imports.length]? = some tf)
    (hHere : AtFrontier b frontierIndex frontier)
    (hLists : FreeLists b.mem frontier blocks) :
    BoxHeapOutcome n idx frontierIndex frontier blocks b (.usize value) tail := by
  obtain ⟨paramsEq, localsEq, resultsEq⟩ := FirTalos.Correctness.function_preserves_signature adapted
  have hParams : tf.params.length = 1 := by rw [paramsEq]; rfl
  have hLocals : tf.locals.map Wasm.ValueType.zero = [.i32 0, .i32 0, .i32 0, .i32 0] := by
    rw [localsEq]; rfl
  have hResults : tf.results.length = 1 := by rw [resultsEq]; rfl
  have hBody : tf.body = .const 40 :: .call allocIdx ::
      (.localSet 2 :: boxHeaderProgram BoxedScalarKind.usize.code 4 ++
        [.localGet 2, .localGet 0, .extendUI32, .store64 (UInt32.ofNat headerBytes)] ++
        retypeLocal1To4Program ++
        FirTalos.functionTerminal sm ResidentScalarBox.boxUSizeFunction) := by
    rw [boxUSize_adapted hAllocIdx adapted]
    simp [boxUSizeProgram, headerBytes, boxedPayloadBytes, List.cons_append, List.append_assoc]
  refine boxHeap_outcome_of_wp hAllocAdapted hAllocNotImp hAllocFound hMem32 hNotImp hFound
    hParams hLocals hResults hBody hHere hLists fun st1 addr hBase hPages hU32 => ?_
  have hU32Sz : UInt32.size = 4294967296 := rfl
  have hU64Sz : UInt64.size = 18446744073709551616 := rfl
  have hAddrNat : (UInt32.ofNat addr).toNat = addr :=
    UInt32.toNat_ofNat_of_lt' (by omega)
  have hPagesPos : 0 < st1.mem.pages := by
    unfold heapBase at hBase; unfold wasmPageBytes at hPages; omega
  have hB64 : ¬ ((UInt32.ofNat addr).toNat + (UInt32.ofNat headerBytes).toNat + 8 >
      st1.mem.pages * 65536) := by
    rw [hAddrNat]; unfold wasmPageBytes at hPages; unfold headerBytes; simp; omega
  have hExt : UInt64.ofNat value.toNat = value.toUInt64 := by
    apply UInt64.toNat_inj.mp
    have hv := value.toNat_lt
    rw [UInt64.toNat_ofNat_of_lt' (by omega), UInt32.toNat_toUInt64]
  have hWordVal : UInt32.ofNat (Word32.ofUInt32 value).value = value := UInt32.ofNat_toNat
  simp only [List.cons_append, List.append_assoc, Wasm.wp_localSet_cons, Wasm.Locals.set?,
    List.length_cons, List.length_nil, Nat.reduceAdd, Nat.reduceSub, Nat.reduceLT,
    ite_true, ite_false, List.set_cons_succ, List.set_cons_zero, boxHeaderProgram]
  refine wp_storeBoxHeader32 (addrIdx := 2) (addr := UInt32.ofNat addr) rfl
    (by rw [hAddrNat]; omega) ?_
  simp only [List.nil_append, BoxedScalar.lane, physicalOfLane, hWordVal,
    Wasm.wp_localGet_cons, Wasm.Locals.get, List.length_cons, List.length_nil,
    Nat.reduceAdd, Nat.reduceSub, Nat.reduceLT, ite_true, ite_false,
    List.getElem?_cons_zero, List.getElem?_cons_succ,
    Wasm.wp_extendUI32_cons, hExt, Wasm.wp_store64_cons, ResidentMemoryRel.write32_pages, hB64,
    retypeLocal1To4Program, List.cons_append,
    Wasm.wp_localSet_cons, Wasm.Locals.set?, List.set_cons_zero, List.set_cons_succ]
  have hMemEq :
      (((((((((st1.mem.write32 (UInt32.ofNat addr + UInt32.ofNat headerKindOffset) ObjectKind.boxed.code).write32
        (UInt32.ofNat addr + UInt32.ofNat headerFlagsOffset) liveFlag).write32
        (UInt32.ofNat addr + UInt32.ofNat headerRefCountOffset) 1).write32
        (UInt32.ofNat addr + UInt32.ofNat headerAllocationBytesOffset)
          (UInt32.ofNat (headerBytes + boxedPayloadBytes))).write32
        (UInt32.ofNat addr + UInt32.ofNat headerAux0Offset) BoxedScalarKind.usize.code).write32
        (UInt32.ofNat addr + UInt32.ofNat headerAux1Offset) 4).write32
        (UInt32.ofNat addr + UInt32.ofNat headerAux2Offset) 0).write32
        (UInt32.ofNat addr + UInt32.ofNat headerAux3Offset) 0).write64
        (UInt32.ofNat addr + UInt32.ofNat headerBytes) value.toUInt64) =
      writeBoxBytes st1.mem (UInt32.ofNat addr) (.usize value) := rfl
  rw [hMemEq]
  refine wp_retypeWord0 (srcIdx := 1) (savedIdx := 3) (dstIdx := 4)
    (ls1 := [.i32 (UInt32.ofNat addr), .i32 (UInt32.ofNat addr),
      .i32 ((writeBoxBytes st1.mem (UInt32.ofNat addr) (.usize value)).read32 0), .i32 0])
    (ls2 := [.i32 (UInt32.ofNat addr), .i32 (UInt32.ofNat addr),
      .i32 ((writeBoxBytes st1.mem (UInt32.ofNat addr) (.usize value)).read32 0), .i32 (UInt32.ofNat addr)])
    (by simp [writeBoxBytes_pages, hPagesPos]) rfl rfl rfl rfl rfl ?_
  simp [FirTalos.Correctness.FunctionBodyPost, Wasm.Function.numParams, hParams, hResults]

/-- `ResidentFloat.float32BoxFunction` handles reuse, bump, and OOM via
`FreeListsCode`. -/
theorem boxFloat32_runs
    {sm : Fir.Wasm.Module} {n : Wasm.Module} {allocFn tf : Wasm.Function}
    {allocIdx idx frontierIndex frontier : Nat} {blocks : ReleasedBlockIndex}
    {b : Store Unit} {bits : UInt32} {tail : List Value}
    (hAllocIdx : FirTalos.callIndex? sm (.declaration ResidentAllocator.allocateName) = some allocIdx)
    (hAllocAdapted : FirTalos.function sm (ResidentAllocator.allocateFunction frontierIndex) = .ok allocFn)
    (hAllocNotImp : n.imports[allocIdx]? = none)
    (hAllocFound : n.funcs[allocIdx - n.imports.length]? = some allocFn)
    (hMem32 : n.memIs64 = false)
    (adapted : FirTalos.function sm ResidentFloat.float32BoxFunction = .ok tf)
    (hNotImp : n.imports[idx]? = none)
    (hFound : n.funcs[idx - n.imports.length]? = some tf)
    (hHere : AtFrontier b frontierIndex frontier)
    (hLists : FreeLists b.mem frontier blocks) :
    BoxHeapOutcome n idx frontierIndex frontier blocks b (.float32 bits) tail := by
  obtain ⟨paramsEq, localsEq, resultsEq⟩ := FirTalos.Correctness.function_preserves_signature adapted
  have hParams : tf.params.length = 1 := by rw [paramsEq]; rfl
  have hLocals : tf.locals.map Wasm.ValueType.zero = [.i32 0, .i32 0, .i32 0] := by
    rw [localsEq]; rfl
  have hResults : tf.results.length = 1 := by rw [resultsEq]; rfl
  have hBody : tf.body = .const 40 :: .call allocIdx ::
      (.localSet 1 :: zero40Program ++
        floatHeaderProgram ResidentFloat.float32BoxMarker 4 ++
        [.localGet 1, .localGet 0, .i32ReinterpretF32, .store32 (UInt32.ofNat headerBytes)] ++
        retypeLocal1To3Program ++
        FirTalos.functionTerminal sm ResidentFloat.float32BoxFunction) := by
    rw [boxFloat32_adapted hAllocIdx adapted]
    simp [boxFloat32Program, List.cons_append, List.append_assoc]
  refine boxHeap_outcome_of_wp hAllocAdapted hAllocNotImp hAllocFound hMem32 hNotImp hFound
    hParams hLocals hResults hBody hHere hLists fun st1 addr hBase hPages hU32 => ?_
  have hU32Sz : UInt32.size = 4294967296 := rfl
  have hAddrNat : (UInt32.ofNat addr).toNat = addr :=
    UInt32.toNat_ofNat_of_lt' (by omega)
  have hPagesPos : 0 < st1.mem.pages := by
    unfold heapBase at hBase; unfold wasmPageBytes at hPages; omega
  have hB32 : ¬ ((UInt32.ofNat addr).toNat + (UInt32.ofNat headerBytes).toNat + 4 >
      st1.mem.pages * 65536) := by
    rw [hAddrNat]; unfold wasmPageBytes at hPages; unfold headerBytes; simp; omega
  simp only [List.cons_append, List.append_assoc, Wasm.wp_localSet_cons, Wasm.Locals.set?,
    List.length_cons, List.length_nil, Nat.reduceAdd, Nat.reduceSub, Nat.reduceLT,
    ite_true, ite_false, List.set_cons_succ, List.set_cons_zero,
    zero40Program, floatHeaderProgram]
  refine wp_zero40_and_floatHeader (addrIdx := 1) (addr := UInt32.ofNat addr) rfl
    (by rw [hAddrNat]; exact hPages) ?_
  simp only [List.nil_append, BoxedScalar.lane, physicalOfLane, Wasm.wp_localGet_cons, Wasm.Locals.get, List.length_cons, List.length_nil,
    Nat.reduceAdd, Nat.reduceSub, Nat.reduceLT, ite_true, ite_false,
    List.getElem?_cons_zero, List.getElem?_cons_succ,
    Wasm.wp_i32ReinterpretF32_cons, Wasm.wp_store32_cons, ResidentMemoryRel.write32_pages,
    hB32, retypeLocal1To3Program, List.cons_append]
  have hMemEq := zero40_then_float32_eq_writeBoxBytes st1.mem (UInt32.ofNat addr) bits
    (by rw [hAddrNat]; exact hU32)
  dsimp only at hMemEq
  rw [show UInt32.ofNat headerBytes = 32 from rfl, hMemEq]
  refine wp_retypeWord0 (srcIdx := 1) (savedIdx := 2) (dstIdx := 3)
    (ls1 := [.i32 (UInt32.ofNat addr),
      .i32 ((writeBoxBytes st1.mem (UInt32.ofNat addr) (.float32 bits)).read32 0), .i32 0])
    (ls2 := [.i32 (UInt32.ofNat addr),
      .i32 ((writeBoxBytes st1.mem (UInt32.ofNat addr) (.float32 bits)).read32 0), .i32 (UInt32.ofNat addr)])
    (by simp [writeBoxBytes_pages, hPagesPos]) rfl rfl rfl rfl rfl ?_
  simp [FirTalos.Correctness.FunctionBodyPost, Wasm.Function.numParams, hParams, hResults]

/-- `ResidentFloat.boxFunction` handles reuse, bump, and OOM via
`FreeListsCode`. -/
theorem boxFloat_runs
    {sm : Fir.Wasm.Module} {n : Wasm.Module} {allocFn tf : Wasm.Function}
    {allocIdx idx frontierIndex frontier : Nat} {blocks : ReleasedBlockIndex}
    {b : Store Unit} {bits : UInt64} {tail : List Value}
    (hAllocIdx : FirTalos.callIndex? sm (.declaration ResidentAllocator.allocateName) = some allocIdx)
    (hAllocAdapted : FirTalos.function sm (ResidentAllocator.allocateFunction frontierIndex) = .ok allocFn)
    (hAllocNotImp : n.imports[allocIdx]? = none)
    (hAllocFound : n.funcs[allocIdx - n.imports.length]? = some allocFn)
    (hMem32 : n.memIs64 = false)
    (adapted : FirTalos.function sm ResidentFloat.boxFunction = .ok tf)
    (hNotImp : n.imports[idx]? = none)
    (hFound : n.funcs[idx - n.imports.length]? = some tf)
    (hHere : AtFrontier b frontierIndex frontier)
    (hLists : FreeLists b.mem frontier blocks) :
    BoxHeapOutcome n idx frontierIndex frontier blocks b (.float bits) tail := by
  obtain ⟨paramsEq, localsEq, resultsEq⟩ := FirTalos.Correctness.function_preserves_signature adapted
  have hParams : tf.params.length = 1 := by rw [paramsEq]; rfl
  have hLocals : tf.locals.map Wasm.ValueType.zero = [.i32 0, .i32 0, .i32 0] := by
    rw [localsEq]; rfl
  have hResults : tf.results.length = 1 := by rw [resultsEq]; rfl
  have hBody : tf.body = .const 40 :: .call allocIdx ::
      (.localSet 1 :: zero40Program ++
        floatHeaderProgram ResidentFloat.floatBoxMarker 8 ++
        [.localGet 1, .localGet 0, .i64ReinterpretF64, .store64 (UInt32.ofNat headerBytes)] ++
        retypeLocal1To3Program ++
        FirTalos.functionTerminal sm ResidentFloat.boxFunction) := by
    rw [boxFloat_adapted hAllocIdx adapted]
    simp [boxFloatProgram, List.cons_append, List.append_assoc]
  refine boxHeap_outcome_of_wp hAllocAdapted hAllocNotImp hAllocFound hMem32 hNotImp hFound
    hParams hLocals hResults hBody hHere hLists fun st1 addr hBase hPages hU32 => ?_
  have hU32Sz : UInt32.size = 4294967296 := rfl
  have hAddrNat : (UInt32.ofNat addr).toNat = addr :=
    UInt32.toNat_ofNat_of_lt' (by omega)
  have hPagesPos : 0 < st1.mem.pages := by
    unfold heapBase at hBase; unfold wasmPageBytes at hPages; omega
  have hB64 : ¬ ((UInt32.ofNat addr).toNat + (UInt32.ofNat headerBytes).toNat + 8 >
      st1.mem.pages * 65536) := by
    rw [hAddrNat]; unfold wasmPageBytes at hPages; unfold headerBytes; simp; omega
  simp only [List.cons_append, List.append_assoc, Wasm.wp_localSet_cons, Wasm.Locals.set?,
    List.length_cons, List.length_nil, Nat.reduceAdd, Nat.reduceSub, Nat.reduceLT,
    ite_true, ite_false, List.set_cons_succ, List.set_cons_zero,
    zero40Program, floatHeaderProgram]
  refine wp_zero40_and_floatHeader (addrIdx := 1) (addr := UInt32.ofNat addr) rfl
    (by rw [hAddrNat]; exact hPages) ?_
  simp only [List.nil_append, BoxedScalar.lane, physicalOfLane, Wasm.wp_localGet_cons, Wasm.Locals.get, List.length_cons, List.length_nil,
    Nat.reduceAdd, Nat.reduceSub, Nat.reduceLT, ite_true, ite_false,
    List.getElem?_cons_zero, List.getElem?_cons_succ,
    Wasm.wp_i64ReinterpretF64_cons, Wasm.wp_store64_cons, ResidentMemoryRel.write32_pages,
    hB64, retypeLocal1To3Program, List.cons_append]
  have hMemEq := zero40_then_float_eq_writeBoxBytes st1.mem (UInt32.ofNat addr) bits
    (by rw [hAddrNat]; exact hU32)
  dsimp only at hMemEq
  rw [show UInt32.ofNat headerBytes = 32 from rfl, hMemEq]
  refine wp_retypeWord0 (srcIdx := 1) (savedIdx := 2) (dstIdx := 3)
    (ls1 := [.i32 (UInt32.ofNat addr),
      .i32 ((writeBoxBytes st1.mem (UInt32.ofNat addr) (.float bits)).read32 0), .i32 0])
    (ls2 := [.i32 (UInt32.ofNat addr),
      .i32 ((writeBoxBytes st1.mem (UInt32.ofNat addr) (.float bits)).read32 0), .i32 (UInt32.ofNat addr)])
    (by simp [writeBoxBytes_pages, hPagesPos]) rfl rfl rfl rfl rfl ?_
  simp [FirTalos.Correctness.FunctionBodyPost, Wasm.Function.numParams, hParams, hResults]

/-! ## 4. `StoreView` preservation across heap box reuse and bump -/

/-- Lift `ResidentMemoryRel.writeUInt32` to a list of consecutive 32-bit writes. -/
private theorem residentMemoryRel_writeUInt32s
    {heap : MemoryState} {memory : Wasm.Mem}
    (rel : ResidentMemoryRel heap memory)
    {address : Nat} {values : List UInt32} {result : LinearMemory}
    (inBounds : address + 4 * values.length ≤ heap.memory.size)
    (written : heap.memory.writeUInt32s address values = .ok result) :
    ResidentMemoryRel { heap with memory := result }
      (ResidentMemoryRel.writeUInt32sMemory memory (UInt32.ofNat address) values) := by
  induction values generalizing heap memory address result with
  | nil =>
      simp [LinearMemory.writeUInt32s] at written
      subst result
      simpa [ResidentMemoryRel.writeUInt32sMemory] using rel
  | cons v rest ih =>
      simp only [List.length_cons] at inBounds
      have hIn : address + 3 < heap.memory.size := by omega
      obtain ⟨mid, hW, hSz, _, _, _, _, _⟩ := LinearMemory.writeUInt32_spec heap.memory address v hIn
      unfold LinearMemory.writeUInt32s at written
      rw [hW] at written
      have hMid := rel.writeUInt32 hIn hW
      have hTail := ih hMid (by dsimp only; omega) written
      simpa [ResidentMemoryRel.writeUInt32sMemory, UInt32.ofNat_add] using hTail

private theorem writeBoxLinear_exists {m : LinearMemory} {addr : Nat} {scalar : BoxedScalar}
    (hFit : addr + 40 ≤ m.size) (hLt : addr < wordModulus) :
    ∃ mh m',
      (Header.forAllocation .boxed 40 false scalar.kind.code
        (UInt32.ofNat scalar.kind.payloadBytes)).write m ⟨addr, hLt⟩ = .ok mh ∧
      mh.size = m.size ∧
      mh.writeUInt64 (addr + 32) scalar.payload = .ok m' ∧
      m'.size = m.size ∧
      (∀ x, (x < addr ∨ addr + 40 ≤ x) → m'[x]? = m[x]?) := by
  have hStep (mem : LinearMemory) (a : Nat) (v : UInt32) (hIn : a + 3 < mem.size) :
      ∃ mem', mem.writeUInt32 a v = .ok mem' ∧ mem'.size = mem.size ∧
        ∀ x, (x < a ∨ a + 4 ≤ x) → mem'[x]? = mem[x]? := by
    obtain ⟨mem', hW, hSz, _, _, _, _, hFr⟩ := LinearMemory.writeUInt32_spec mem a v hIn
    refine ⟨mem', hW, hSz, fun x hx => ?_⟩
    by_cases hXLt : x < mem.size
    · have hR := hFr x (by omega) (by omega) (by omega) (by omega)
      unfold LinearMemory.readByte at hR
      rw [Array.getElem?_eq_getElem (by omega), Array.getElem?_eq_getElem hXLt] at hR
      rw [Array.getElem?_eq_getElem (by omega), Array.getElem?_eq_getElem hXLt]
      exact congrArg some (Except.ok.inj hR)
    · rw [Array.getElem?_eq_none (by omega), Array.getElem?_eq_none (by omega)]
  have hList (mem : LinearMemory) (a : Nat) (vs : List UInt32)
      (hIn : a + 4 * vs.length ≤ mem.size) :
      ∃ mem', mem.writeUInt32s a vs = .ok mem' ∧ mem'.size = mem.size ∧
        ∀ x, (x < a ∨ a + 4 * vs.length ≤ x) → mem'[x]? = mem[x]? := by
    induction vs generalizing mem a with
    | nil => exact ⟨mem, rfl, rfl, fun _ _ => rfl⟩
    | cons v rest ih =>
        simp only [List.length_cons] at hIn
        obtain ⟨mid, hW, hSz, hFr1⟩ := hStep mem a v (by omega)
        obtain ⟨fin, hW2, hSz2, hFr2⟩ := ih mid (a + 4) (by omega)
        refine ⟨fin, by unfold LinearMemory.writeUInt32s; rw [hW]; exact hW2,
          hSz2.trans hSz, fun x hx => ?_⟩
        rw [hFr2 x (by simp only [List.length_cons] at hx; omega),
          hFr1 x (by simp only [List.length_cons] at hx; omega)]
  obtain ⟨mh, hWh, hSzh, hFrh⟩ := hList m addr
    (Header.forAllocation .boxed 40 false scalar.kind.code
      (UInt32.ofNat scalar.kind.payloadBytes)).words (by simp [Header.words]; omega)
  obtain ⟨mMid, hWlo, hSzlo, hFrlo⟩ := hStep mh (addr + 32) scalar.payload.toUInt32 (by omega)
  obtain ⟨m', hWhi, hSzhi, hFrhi⟩ := hStep mMid (addr + 36) (scalar.payload >>> 32).toUInt32 (by omega)
  have hW64 : mh.writeUInt64 (addr + 32) scalar.payload = .ok m' := by
    unfold LinearMemory.writeUInt64
    rw [hWlo]
    exact hWhi
  refine ⟨mh, m', hWh, hSzh, hW64, hSzhi.trans (hSzlo.trans hSzh), fun x hx => ?_⟩
  rw [hFrhi x (by omega), hFrlo x (by omega), hFrh x (by simp [Header.words]; omega)]

private theorem residentMemoryRel_writeBox {t : MemoryState} {mem : Wasm.Mem}
    {addr : Nat} {scalar : BoxedScalar} {mh m' : LinearMemory}
    (rel : ResidentMemoryRel t mem)
    (hFit : addr + 40 ≤ t.memory.size) (hLt : addr < wordModulus)
    (hWh : (Header.forAllocation .boxed 40 false scalar.kind.code
      (UInt32.ofNat scalar.kind.payloadBytes)).write t.memory ⟨addr, hLt⟩ = .ok mh)
    (hSzh : mh.size = t.memory.size)
    (hW64 : mh.writeUInt64 (addr + 32) scalar.payload = .ok m') :
    ResidentMemoryRel { t with memory := m' } (writeBoxBytes mem (UInt32.ofNat addr) scalar) := by
  have hHdr := residentMemoryRel_writeUInt32s rel (by simp [Header.words]; omega) hWh
  have h64 := hHdr.writeUInt64 (address := addr + 32) (by dsimp only; omega) hW64
  rw [writeBoxBytes_eq_writeHeader_write64, show align8 (headerBytes + boxedPayloadBytes) = 40 from rfl,
    show headerBytes = 32 from rfl, ← UInt32.ofNat_add]
  exact h64

/-- On `[0..39]`, `writeBoxBytes` writes the exact same 40 bytes regardless of
the base memory or destination address. -/
private theorem writeBoxBytes_in_eq (m1 m2 : Wasm.Mem) (a1 a2 : UInt32) (scalar : BoxedScalar)
    (h1 : a1.toNat + 40 ≤ UInt32.size) (h2 : a2.toNat + 40 ≤ UInt32.size)
    (off : Nat) (hOff : off < 40) :
    (writeBoxBytes m1 a1 scalar).bytes (a1.toNat + off) =
    (writeBoxBytes m2 a2 scalar).bytes (a2.toNat + off) := by
  have hU32Sz : UInt32.size = 4294967296 := rfl
  have addToNat (a : UInt32) (ha : a.toNat + 40 ≤ UInt32.size) (c : Nat) (hc : c ≤ 32) :
      (a + UInt32.ofNat c).toNat = a.toNat + c := by
    rw [UInt32.toNat_add, UInt32.toNat_ofNat_of_lt' (by omega)]
    exact Nat.mod_eq_of_lt (by omega)
  have hDisj32 (m : Wasm.Mem) (a : UInt32) (ha : a.toNat + 40 ≤ UInt32.size)
      (c : Nat) (hc : c ≤ 28) (v : UInt32) (hOut : off < c ∨ c + 4 ≤ off) :
      (m.write32 (a + UInt32.ofNat c) v).bytes (a.toNat + off) = m.bytes (a.toNat + off) := by
    apply ResidentMemoryRel.bytes_write32_of_disjoint
    rw [addToNat a ha c (by omega)]; omega
  have hEq32 (x1 x2 : Wasm.Mem) (c : Nat) (hc : c ≤ 28) (v : UInt32)
      (hIn : c ≤ off ∧ off < c + 4) :
      (x1.write32 (a1 + UInt32.ofNat c) v).bytes (a1.toNat + off) =
      (x2.write32 (a2 + UInt32.ofNat c) v).bytes (a2.toNat + off) := by
    have ha1 := addToNat a1 h1 c (by omega)
    have ha2 := addToNat a2 h2 c (by omega)
    have hCases : off = c ∨ off = c + 1 ∨ off = c + 2 ∨ off = c + 3 := by omega
    rcases hCases with rfl | rfl | rfl | rfl <;>
      · simp only [Wasm.Mem.write32, ha1, ha2, Nat.add_assoc]; split_ifs <;> first | rfl | omega
  unfold writeBoxBytes
  simp only [headerKindOffset, headerFlagsOffset, headerRefCountOffset, headerAllocationBytesOffset,
    headerAux0Offset, headerAux1Offset, headerAux2Offset, headerAux3Offset, headerBytes]
  by_cases h32 : 32 ≤ off
  · have ha1 := addToNat a1 h1 32 (by decide)
    have ha2 := addToNat a2 h2 32 (by decide)
    have hCases : off = 32 ∨ off = 33 ∨ off = 34 ∨ off = 35 ∨
        off = 36 ∨ off = 37 ∨ off = 38 ∨ off = 39 := by omega
    rcases hCases with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
      · rw [Wasm.Mem.write64, Wasm.Mem.write64, ha1, ha2]
        dsimp only
        simp only [Nat.add_assoc, Nat.add_left_cancel_iff, Nat.reduceEqDiff, ite_true, ite_false]
  · rw [bytes_write64_of_disjoint _ _ _ _ (by rw [addToNat a1 h1 32 (by decide)]; omega),
      bytes_write64_of_disjoint _ _ _ _ (by rw [addToNat a2 h2 32 (by decide)]; omega)]
    by_cases h28 : 28 ≤ off
    · exact hEq32 _ _ 28 (by decide) 0 ⟨h28, by omega⟩
    · rw [hDisj32 _ a1 h1 28 (by decide) 0 (.inl (by omega)),
        hDisj32 _ a2 h2 28 (by decide) 0 (.inl (by omega))]
      by_cases h24 : 24 ≤ off
      · exact hEq32 _ _ 24 (by decide) 0 ⟨h24, by omega⟩
      · rw [hDisj32 _ a1 h1 24 (by decide) 0 (.inl (by omega)),
          hDisj32 _ a2 h2 24 (by decide) 0 (.inl (by omega))]
        by_cases h20 : 20 ≤ off
        · exact hEq32 _ _ 20 (by decide) _ ⟨h20, by omega⟩
        · rw [hDisj32 _ a1 h1 20 (by decide) _ (.inl (by omega)),
            hDisj32 _ a2 h2 20 (by decide) _ (.inl (by omega))]
          by_cases h16 : 16 ≤ off
          · exact hEq32 _ _ 16 (by decide) _ ⟨h16, by omega⟩
          · rw [hDisj32 _ a1 h1 16 (by decide) _ (.inl (by omega)),
              hDisj32 _ a2 h2 16 (by decide) _ (.inl (by omega))]
            by_cases h12 : 12 ≤ off
            · exact hEq32 _ _ 12 (by decide) _ ⟨h12, by omega⟩
            · rw [hDisj32 _ a1 h1 12 (by decide) _ (.inl (by omega)),
                hDisj32 _ a2 h2 12 (by decide) _ (.inl (by omega))]
              by_cases h8 : 8 ≤ off
              · exact hEq32 _ _ 8 (by decide) 1 ⟨h8, by omega⟩
              · rw [hDisj32 _ a1 h1 8 (by decide) 1 (.inl (by omega)),
                  hDisj32 _ a2 h2 8 (by decide) 1 (.inl (by omega))]
                by_cases h4 : 4 ≤ off
                · exact hEq32 _ _ 4 (by decide) liveFlag ⟨h4, by omega⟩
                · rw [hDisj32 _ a1 h1 4 (by decide) liveFlag (.inl (by omega)),
                    hDisj32 _ a2 h2 4 (by decide) liveFlag (.inl (by omega))]
                  exact hEq32 _ _ 0 (by decide) ObjectKind.boxed.code ⟨Nat.zero_le _, by omega⟩

/-- On `MemoryState.initial`, any heap-only `boxScalar` succeeds at `heapBase`
with `heapCursor = heapBase + 40` and produces the exact 40 bytes of
`writeBoxBytes`. -/
private theorem boxScalar_initial_heap (scalar : BoxedScalar)
    (hHeap : scalar.kind.allowsTaggedRepresentation = false) :
    ∃ t0,
      boxScalar .initial scalar = .ok (t0, ⟨heapBase, by decide⟩) ∧
      t0.heapCursor = heapBase + 40 ∧
      t0.memory.size = wasmPageBytes ∧
      ResidentMemoryRel t0 (writeBoxBytes ⟨1, fun _ => 0⟩ (UInt32.ofNat heapBase) scalar) := by
  have hInitMem : MemoryState.initial.memory.size = wasmPageBytes := by
    simp [MemoryState.initial, LinearMemory.withPages, wasmPageBytes]
  have hInitRel : ResidentMemoryRel .initial ⟨1, fun _ => 0⟩ :=
    ResidentMemoryRel.initial
  have hGrow : MemoryState.initial.memory.growToFit 1064 = MemoryState.initial.memory := by
    unfold LinearMemory.growToFit
    rw [hInitMem]
    simp [wasmPageBytes]
  have hAlloc : MemoryState.initial.allocate 40 = .ok ({ MemoryState.initial with heapCursor := heapBase + 40 }, ⟨heapBase, by decide⟩) := by
    have hGeH : ¬ (40 < headerBytes) := by decide
    have hAl40 : align8 40 = 40 := rfl
    have hAlBase : align8 MemoryState.initial.heapCursor = 1024 := rfl
    have hNotWrap : ¬ (wordModulus < 1024 + 40) := by decide
    have hOfNat : Word32.ofNat? 1024 = some ⟨heapBase, by decide⟩ := by
      simp [Word32.ofNat?, heapBase, wordModulus]
    have hCls : (⟨heapBase, by decide⟩ : Word32).classify = .heap := by decide
    unfold MemoryState.allocate
    simp only [hGeH, hAl40, hAlBase, hNotWrap, hOfNat, hCls, ite_false,
      show 1024 + 40 = 1064 from rfl, hGrow, Bind.bind, Except.bind, pure, Except.pure]
    rfl
  obtain ⟨mh, m', hWh, hSzh, hW64, hSzm', _⟩ :=
    writeBoxLinear_exists (m := MemoryState.initial.memory) (addr := heapBase) (scalar := scalar)
      (by rw [hInitMem]; decide) (by decide)
  have hBox : boxScalar .initial scalar =
      .ok ({ MemoryState.initial with memory := m', heapCursor := heapBase + 40 }, ⟨heapBase, by decide⟩) := by
    unfold boxScalar allocateBoxedScalar MemoryState.allocateObject liftMemory
    rw [hHeap]
    simp only [Bool.false_and, Bool.false_eq_true, ite_false,
      show align8 (headerBytes + boxedPayloadBytes) = 40 from rfl,
      hAlloc, Bind.bind, Except.bind, pure, Except.pure]
    rw [hWh]
    simp only [show headerBytes = 32 from rfl, hW64]
  have hRel0 : ResidentMemoryRel { MemoryState.initial with heapCursor := heapBase + 40 } ⟨1, fun _ => 0⟩ :=
    { size_eq := hInitRel.size_eq, size_le := hInitRel.size_le, byte_eq := hInitRel.byte_eq }
  have hRel' := residentMemoryRel_writeBox hRel0 (by rw [hInitMem]; decide) (by decide) hWh hSzh hW64
  exact ⟨_, hBox, rfl, hSzm'.trans hInitMem, hRel'⟩

private theorem write32_zeroAfter {mem : Wasm.Mem} {addr val : UInt32}
    (hZero : ∀ x, mem.pages * wasmPageBytes ≤ x → mem.bytes x = 0)
    (hIn : addr.toNat + 4 ≤ mem.pages * wasmPageBytes) :
    ∀ x, (mem.write32 addr val).pages * wasmPageBytes ≤ x → (mem.write32 addr val).bytes x = 0 := by
  intro x hx
  rw [ResidentMemoryRel.write32_pages] at hx
  rw [ResidentMemoryRel.bytes_write32_of_disjoint _ _ _ _ (by omega)]
  exact hZero x hx

private theorem writeBoxBytes_zeroAfter {mem : Wasm.Mem} {addr : UInt32} {scalar : BoxedScalar}
    (hZero : ∀ x, mem.pages * wasmPageBytes ≤ x → mem.bytes x = 0)
    (hFit : addr.toNat + 40 ≤ UInt32.size)
    (hIn : addr.toNat + 40 ≤ mem.pages * wasmPageBytes) :
    ∀ x, (writeBoxBytes mem addr scalar).pages * wasmPageBytes ≤ x →
      (writeBoxBytes mem addr scalar).bytes x = 0 := by
  intro x hx
  rw [writeBoxBytes_pages] at hx
  rw [writeBoxBytes_outside mem hFit (.inr (by omega))]
  exact hZero x hx

/-- **Reuse preservation:** When `s.released.takeExact 40 = some (blk, rest)`,
both host `allocateIn (boxScalar · scalar)` and target `alloc_reuse` +
`writeBoxBytes` produce related stores preserving `StoreView start g`,
`zeroAfter`, `FrontierInvariant`, `above`, panic-report bytes `[heapBase .. start)`,
and all globals. -/
theorem storeView_box_reuse {start g : Nat} {a : Store Host} {b : Store Unit}
    {scalar : BoxedScalar} {blk : ReleasedBlock} {rest : ReleasedBlockIndex}
    {place val : UInt32}
    (sv : StoreView start g a b)
    (hHeap : scalar.kind.allowsTaggedRepresentation = false)
    (hStart : heapBase ≤ start)
    (hAbove : ∀ y ∈ a.host.runtime.heap.released, start ≤ y.address.value)
    (hSF : a.host.runtime.heap.FrontierInvariant)
    (hZero : ∀ x, b.mem.pages * wasmPageBytes ≤ x → b.mem.bytes x = 0)
    (hTake : ReleasedBlockIndex.takeExact a.host.runtime.heap.released 40 = some (blk, rest))
    (hPlace : place = entryAt (slot 40) ∨ ∃ y ∈ rest, place = linkAt y)
    (hLists1 : FreeLists (b.mem.write32 place val) a.host.runtime.heap.heapCursor rest) :
    let s := a.host.runtime.heap
    let mem' := writeBoxBytes (b.mem.write32 place val) (UInt32.ofNat blk.address.value) scalar
    ∃ s',
      allocateIn (boxScalar · scalar) s.released s = .ok (s', rest, blk.address) ∧
      StoreView start g (setHeap (clearFailure a) s' rest) { b with mem := mem' } ∧
      s'.FrontierInvariant ∧
      (∀ y ∈ rest, start ≤ y.address.value) ∧
      (∀ x, mem'.pages * wasmPageBytes ≤ x → mem'.bytes x = 0) ∧
      (∀ x, heapBase ≤ x → x < start → mem'.bytes x = b.mem.bytes x) := by
  intro s mem'
  have hU32Sz : UInt32.size = 4294967296 := rfl
  have hHdr32 : headerBytes = 32 := rfl
  have hLeast36 : leastReusable = 32 := rfl
  have hBase1024 : heapBase = 1024 := rfl
  obtain ⟨t, hRel, hMir⟩ := sv.memory
  obtain ⟨t0, hBox0, hCur0, hSz0, hRel0⟩ := boxScalar_initial_heap scalar hHeap
  obtain ⟨before, after, hEqRel, hEqRest, _, hBlkBytes⟩ := takeExact_split hTake
  have hBlkMem : blk ∈ s.released := by simp [s, hEqRel]
  have hRestSub : ∀ y ∈ rest, y ∈ s.released := fun y hy => by
    rw [hEqRest] at hy; rw [hEqRel]; simp only [List.mem_append, List.mem_cons] at hy ⊢; tauto
  have hBlkDead := sv.lists.dead blk hBlkMem
  have hBlkStart : start ≤ blk.address.value := hAbove blk hBlkMem
  have hBlkBase : heapBase ≤ blk.address.value := Nat.le_trans hStart hBlkStart
  have hBlkLim : blk.address.value + 40 ≤ s.heapCursor := by rw [← hBlkBytes]; exact hBlkDead.limit
  have hBlkFitU32 : blk.address.value + 40 < UInt32.size :=
    Nat.lt_of_le_of_lt hBlkLim sv.lists.fits
  have hBlkInS : blk.address.value + 40 ≤ s.memory.size :=
    Nat.le_trans hBlkLim hSF.cursorInBounds
  have hBlkInT : blk.address.value + 40 ≤ t.memory.size :=
    Nat.le_trans hBlkInS hMir.size
  have hBlkNat : (UInt32.ofNat blk.address.value).toNat = blk.address.value :=
    UInt32.toNat_ofNat_of_lt' (by omega)
  have hBlkApartRest : ∀ y ∈ rest, SpecHeap.Apart blk y := by
    have hPw := sv.lists.apart
    rw [hEqRel] at hPw
    rw [List.pairwise_append] at hPw
    have hLeft := hPw.2.2
    have hRight := (List.pairwise_cons.mp hPw.2.1).1
    intro y hy
    rw [hEqRest, List.mem_append] at hy
    rcases hy with hy | hy
    · exact (hLeft y hy blk (List.mem_cons_self ..)).symm
    · exact hRight y hy
  -- 1. Host `allocateIn` step
  have hAllocIn : allocateIn (boxScalar · scalar) s.released s =
      .ok (s.moveTo t0 ⟨heapBase, by decide⟩ blk, rest, blk.address) := by
    unfold allocateIn
    dsimp only
    rw [hBox0]
    simp only [hCur0, MemoryState.initial, Nat.add_sub_cancel_left]
    rw [hTake]
  let s' := s.moveTo t0 ⟨heapBase, by decide⟩ blk
  -- 2. Apply `place` write and `writeBox` on linked witness `t`
  have hPlaceInT : place.toNat + 3 < t.memory.size := by
    rcases hPlace with rfl | ⟨y, hy, rfl⟩
    · have hLt := slot_lt 40
      rw [entry_toNat hLt]
      have hBaseT : heapBase ≤ t.memory.size := by
        have := hMir.frontier.cursorInBounds; rw [hMir.cursor] at this
        have := Nat.le_trans hBlkBase (Nat.le_trans (Nat.le_add_right _ 40) hBlkLim)
        unfold heapBase at *; omega
      unfold heapBase at hBaseT; omega
    · have hYDead := sv.lists.dead y (hRestSub y hy)
      have hYLeast := sv.lists.least y (hRestSub y hy)
      have hYLim := Nat.lt_of_le_of_lt hYDead.limit sv.lists.fits
      have hAux3 : headerAux3Offset = 28 := rfl
      have hHeader : headerBytes = 32 := rfl
      have hYL : (linkAt y).toNat = y.address.value + headerAux3Offset :=
        UInt32.toNat_ofNat_of_lt' (by omega)
      have hYInT : y.address.value + y.bytes ≤ t.memory.size := by
        have := hMir.frontier.cursorInBounds; rw [hMir.cursor] at this; exact Nat.le_trans hYDead.limit this
      rw [hYL]; omega
  obtain ⟨tm1, hWPlace, hSzTm1, _, _, _, _, hFrPlace⟩ :=
    LinearMemory.writeUInt32_spec t.memory place.toNat val hPlaceInT
  have hRel1 : ResidentMemoryRel { t with memory := tm1 } (b.mem.write32 place val) := by
    have hEq := hRel.writeUInt32 hPlaceInT hWPlace
    simpa [UInt32.ofNat_toNat] using hEq
  obtain ⟨tmh, tm2, hWh, hSzTmh, hW64, hSzTm2, hFrBox⟩ :=
    writeBoxLinear_exists (m := tm1) (addr := blk.address.value) (scalar := scalar)
      (by omega) blk.address.isLt
  have hRel2 : ResidentMemoryRel { t with memory := tm2 } mem' :=
    residentMemoryRel_writeBox (t := { t with memory := tm1 }) hRel1 (by dsimp only; omega)
      blk.address.isLt hWh hSzTmh hW64
  -- 3. `FreeLists mem' s.heapCursor rest`
  have hLists2 : FreeLists mem' s.heapCursor rest := by
    refine free_lists_frame hLists1 (Nat.le_refl _) sv.lists.fits fun k hk => ?_
    refine writeBoxBytes_outside _ (by rw [hBlkNat]; omega) ?_
    rcases hk with hLow | ⟨y, hy, hLo, hHi⟩
    · exact .inl (by rw [hBlkNat]; omega)
    · have hYLeast := sv.lists.least y (hRestSub y hy)
      rcases hBlkApartRest y hy with hL | hR
      · rw [hBlkBytes] at hL; exact .inr (by rw [hBlkNat]; omega)
      · exact .inl (by rw [hBlkNat]; omega)
  -- 4. `Mirrors start { s' with released := rest } { t with memory := tm2 }`
  have hPlaceNotOwn : ∀ x, Own start rest x → x < place.toNat ∨ place.toNat + 4 ≤ x := by
    intro x hOwn
    rcases hPlace with rfl | ⟨y, hy, rfl⟩
    · have hLt := slot_lt 40; rw [entry_toNat hLt]
      have := hOwn.1; omega
    · have hYDead := sv.lists.dead y (hRestSub y hy)
      have hYLeast := sv.lists.least y (hRestSub y hy)
      have hYLim := Nat.lt_of_le_of_lt hYDead.limit sv.lists.fits
      have hAux3 : headerAux3Offset = 28 := rfl
      have hHeader : headerBytes = 32 := rfl
      have hYL : (linkAt y).toNat = y.address.value + headerAux3Offset :=
        UInt32.toNat_ofNat_of_lt' (by omega)
      rw [hYL]
      rcases hOwn.2 y hy with hL | hR
      · exact .inl hL
      · exact .inr (by omega)
  have hFrPlaceAt : ∀ x, (x < place.toNat ∨ place.toNat + 4 ≤ x) → tm1[x]? = t.memory[x]? := by
    intro x hx
    by_cases hXLt : x < t.memory.size
    · have hR := hFrPlace x (by omega) (by omega) (by omega) (by omega)
      unfold LinearMemory.readByte at hR
      rw [Array.getElem?_eq_getElem (by omega), Array.getElem?_eq_getElem hXLt] at hR
      rw [Array.getElem?_eq_getElem (by omega), Array.getElem?_eq_getElem hXLt]
      exact congrArg some (Except.ok.inj hR)
    · rw [Array.getElem?_eq_none (by omega), Array.getElem?_eq_none (by omega)]
  have hExtSize : (t0.memory.extract heapBase (heapBase + blk.bytes)).size = 40 := by
    rw [Array.size_extract, hSz0, hBlkBytes]; unfold wasmPageBytes; omega
  have hS'Size : s'.memory.size = s.memory.size := by
    unfold s' MemoryState.moveTo
    exact LinearMemory.paste_size ..
  have hSCur : s.heapCursor = a.host.runtime.heap.heapCursor := rfl
  have hS'Cur : s'.heapCursor = s.heapCursor := rfl
  have hSlot40 : slot 40 < 256 := slot_lt 40
  have hMir2 : Mirrors start { s' with released := rest } { t with memory := tm2 } := by
    refine {
      bytes := fun x hOwn hXLt => ?_
      size := by dsimp only; rw [hS'Size, hSzTm2, hSzTm1]; exact hMir.size
      cursor := hMir.cursor
      frontier := {
        cursorAligned := hMir.frontier.cursorAligned
        cursorInBounds := by dsimp only; rw [hSzTm2, hSzTm1]; exact hMir.frontier.cursorInBounds
        unusedZero := fun x hGe hLt => by
          dsimp only at hGe hLt ⊢
          have hOutBox : x < blk.address.value ∨ blk.address.value + 40 ≤ x :=
            .inr (by rw [hMir.cursor] at hGe; omega)
          have hOutPlace : x < place.toNat ∨ place.toNat + 4 ≤ x := by
            rcases hPlace with rfl | ⟨y, hy, rfl⟩
            · rw [entry_toNat hSlot40]
              have := Nat.le_trans hBlkBase (Nat.le_trans (Nat.le_add_right _ 40) hBlkLim)
              rw [hMir.cursor] at hGe; omega
            · have hYDead := sv.lists.dead y (hRestSub y hy)
              have hYLeast := sv.lists.least y (hRestSub y hy)
              have hYLim := Nat.lt_of_le_of_lt hYDead.limit sv.lists.fits
              have hAux3 : headerAux3Offset = 28 := rfl
              have hHeader : headerBytes = 32 := rfl
              have hYL : (linkAt y).toNat = y.address.value + headerAux3Offset :=
                UInt32.toNat_ofNat_of_lt' (by omega)
              rw [hYL]; rw [hMir.cursor] at hGe; have := hYDead.limit; omega
          rw [hFrBox x hOutBox, hFrPlaceAt x hOutPlace]
          exact hMir.frontier.unusedZero x hGe (by omega)
      }
      low := fun x hLow v hAt => by
        have hOut : x < blk.address.value ∨ blk.address.value + (t0.memory.extract heapBase (heapBase + blk.bytes)).size ≤ x :=
          .inl (by omega)
        change (s.moveTo t0 ⟨heapBase, by decide⟩ blk).memory[x]? = some v at hAt
        unfold MemoryState.moveTo at hAt
        dsimp only at hAt
        rw [LinearMemory.paste_other _ _ hOut] at hAt
        exact hMir.low x hLow v hAt
      aligned := hMir.aligned
      least := fun y hy => sv.lists.least y (hRestSub y hy)
    }
    -- Prove `tm2[x]? = s'.memory[x]?` for `Own start rest x` and `x < s'.memory.size`
    have hXLtS : x < s.memory.size := by rw [← hS'Size]; exact hXLt
    have hXLtT : x < t.memory.size := Nat.lt_of_lt_of_le hXLtS hMir.size
    by_cases hInBlk : blk.address.value ≤ x ∧ x < blk.address.value + 40
    · -- Inside `[blk.address.value .. blk.address.value + 39]`
      let off := x - blk.address.value
      have hOff : off < 40 := by omega
      have hXEq : blk.address.value + off = x := by omega
      have hT0Lt : heapBase + off < t0.memory.size := by rw [hSz0]; unfold wasmPageBytes; omega
      have hSByte : s'.memory[x]? = some (t0.memory[heapBase + off]'hT0Lt) := by
        change (s.moveTo t0 ⟨heapBase, by decide⟩ blk).memory[x]? = _
        unfold MemoryState.moveTo
        dsimp only
        rw [← hXEq, LinearMemory.paste_byte _ _ (by rw [hExtSize]; exact hOff) (by omega)]
        rw [Array.getElem?_eq_getElem (by rw [hExtSize]; exact hOff), Array.getElem_extract]
      have hT0Byte : t0.memory[heapBase + off]'hT0Lt =
          (writeBoxBytes ⟨1, fun _ => 0⟩ (UInt32.ofNat heapBase) scalar).bytes (heapBase + off) :=
        (hRel0.byte_eq (heapBase + off) hT0Lt).symm
      have hT2Byte : tm2[x]? = some (mem'.bytes x) := by
        rw [Array.getElem?_eq_getElem (by omega)]
        exact congrArg some (hRel2.byte_eq x (by dsimp only; omega)).symm
      have hByteEq : mem'.bytes x =
          (writeBoxBytes ⟨1, fun _ => 0⟩ (UInt32.ofNat heapBase) scalar).bytes (heapBase + off) := by
        have h1 : (UInt32.ofNat blk.address.value).toNat + off = x := by rw [hBlkNat]; exact hXEq
        have h2 : (UInt32.ofNat heapBase).toNat + off = heapBase + off := by
          rw [UInt32.toNat_ofNat_of_lt' (by decide)]
        rw [← h1, ← h2]
        exact writeBoxBytes_in_eq _ _ _ _ scalar (by rw [hBlkNat]; omega)
          (by rw [UInt32.toNat_ofNat_of_lt' (by decide)]; decide) off hOff
      exact hT2Byte.trans ((congrArg some (hByteEq.trans hT0Byte.symm)).trans hSByte.symm)
    · -- Outside `[blk.address.value .. blk.address.value + 39]`
      have hOutBlk : x < blk.address.value ∨ blk.address.value + 40 ≤ x := by omega
      have hOwnOld : Own start s.released x := by
        refine ⟨hOwn.1, fun y hy => ?_⟩
        rw [hEqRel] at hy
        simp only [List.mem_append, List.mem_cons] at hy
        rcases hy with hy | rfl | hy
        · exact hOwn.2 y (by rw [hEqRest]; exact List.mem_append_left _ hy)
        · omega
        · exact hOwn.2 y (by rw [hEqRest]; exact List.mem_append_right _ hy)
      change tm2[x]? = (s.moveTo t0 ⟨heapBase, by decide⟩ blk).memory[x]?
      unfold MemoryState.moveTo
      dsimp only
      rw [LinearMemory.paste_other _ _ (by rw [hExtSize]; exact hOutBlk)]
      rw [hFrBox x hOutBlk, hFrPlaceAt x (hPlaceNotOwn x hOwn)]
      exact hMir.bytes x hOwnOld hXLtS
  -- 5. Assemble remaining invariants
  have hS'F : s'.FrontierInvariant := {
    cursorAligned := hSF.cursorAligned
    cursorInBounds := by dsimp only [s', MemoryState.moveTo]; rw [LinearMemory.paste_size]; exact hSF.cursorInBounds
    unusedZero := fun x hGe hLt => by
      change (s.moveTo t0 ⟨heapBase, by decide⟩ blk).memory[x]? = some 0
      unfold MemoryState.moveTo
      dsimp only
      rw [LinearMemory.paste_other _ _ (by rw [hExtSize]; exact .inr (by omega))]
      exact hSF.unusedZero x (by omega) (by rw [← hS'Size]; exact hLt)
  }
  have hZero' : ∀ x, mem'.pages * wasmPageBytes ≤ x → mem'.bytes x = 0 := by
    refine writeBoxBytes_zeroAfter (write32_zeroAfter hZero ?_)
      (by rw [hBlkNat]; omega) (by rw [ResidentMemoryRel.write32_pages, hBlkNat, ← hRel.size_eq]; exact hBlkInT)
    rw [← hRel.size_eq]; omega
  have hReport : ∀ x, heapBase ≤ x → x < start → mem'.bytes x = b.mem.bytes x := by
    intro x hLo hHi
    rw [writeBoxBytes_outside _ (by rw [hBlkNat]; omega) (.inl (by rw [hBlkNat]; omega))]
    apply ResidentMemoryRel.bytes_write32_of_disjoint
    rcases hPlace with rfl | ⟨y, hy, rfl⟩
    · rw [entry_toNat hSlot40]; omega
    · have hYStart := hAbove y (hRestSub y hy)
      have hYDead := sv.lists.dead y (hRestSub y hy)
      have hYLeast := sv.lists.least y (hRestSub y hy)
      have hYLim := Nat.lt_of_le_of_lt hYDead.limit sv.lists.fits
      have hAux3 : headerAux3Offset = 28 := rfl
      have hHeader : headerBytes = 32 := rfl
      have hYL : (linkAt y).toNat = y.address.value + headerAux3Offset :=
        UInt32.toNat_ofNat_of_lt' (by omega)
      rw [hYL]; omega
  refine ⟨s', hAllocIn, ?_, hS'F, fun y hy => hAbove y (hRestSub y hy), hZero', hReport⟩
  refine {
    memory := ⟨{ t with memory := tm2 }, hRel2, hMir2⟩
    lists := hLists2
    frontier := sv.frontier
  }

/-- **Bump preservation:** When `s.released.takeExact 40 = none`, `frontier + 40 < UInt32.size`,
and `pagesFor (frontier + 40) ≤ max b.mem.pages (b.memoryCap n 0)`, both host
`allocateIn (boxScalar · scalar)` and target `alloc_bump` + `writeBoxBytes`
produce related stores preserving `StoreView start g`, `zeroAfter`,
`FrontierInvariant`, `above`, panic-report bytes `[heapBase .. start)`, and all
non-frontier globals. -/
theorem storeView_box_bump {start g : Nat} {a : Store Host} {b : Store Unit}
    {scalar : BoxedScalar}
    (sv : StoreView start g a b)
    (hHeap : scalar.kind.allowsTaggedRepresentation = false)
    (hStart : heapBase ≤ start)
    (hFrontGe : start ≤ a.host.runtime.heap.heapCursor)
    (hSF : a.host.runtime.heap.FrontierInvariant)
    (hSPageAligned : a.host.runtime.heap.memory.size % wasmPageBytes = 0)
    (hZero : ∀ x, b.mem.pages * wasmPageBytes ≤ x → b.mem.bytes x = 0)
    (hNone : ReleasedBlockIndex.takeExact a.host.runtime.heap.released 40 = none)
    (hFits : a.host.runtime.heap.heapCursor + 40 < UInt32.size) :
    let s := a.host.runtime.heap
    let frontier := s.heapCursor
    let b1 := bumped b g (frontier + 40)
    let mem' := writeBoxBytes b1.mem (UInt32.ofNat frontier) scalar
    ∃ s', ∃ hLt : frontier < wordModulus,
      allocateIn (boxScalar · scalar) s.released s = .ok (s', s.released, ⟨frontier, hLt⟩) ∧
      StoreView start g (setHeap (clearFailure a) s' s.released) { b1 with mem := mem' } ∧
      s'.FrontierInvariant ∧
      s'.memory.size % wasmPageBytes = 0 ∧
      start ≤ s'.heapCursor ∧
      (∀ x, mem'.pages * wasmPageBytes ≤ x → mem'.bytes x = 0) ∧
      (∀ x, heapBase ≤ x → x < start → mem'.bytes x = b.mem.bytes x) := by
  intro s frontier b1 mem'
  have hU32Sz : UInt32.size = 4294967296 := rfl
  have hWordMod : wordModulus = 4294967296 := rfl
  have hWasmPage : wasmPageBytes = 65536 := rfl
  have hBase1024 : heapBase = 1024 := rfl
  have hFrontEq : frontier = a.host.runtime.heap.heapCursor := rfl
  have hSCurEq : s.heapCursor = frontier := rfl
  obtain ⟨t, hRel, hMir⟩ := sv.memory
  obtain ⟨t0, hBox0, hCur0, _, _⟩ := boxScalar_initial_heap scalar hHeap
  have hBaseF : heapBase ≤ frontier := Nat.le_trans hStart hFrontGe
  have hAlignF : frontier % 8 = 0 := hSF.cursorAligned
  have hAlignEq : align8 frontier = frontier := by
    unfold align8; omega
  have hFrontLt : frontier < wordModulus := by omega
  have hFrontNat : (UInt32.ofNat frontier).toNat = frontier :=
    UInt32.toNat_ofNat_of_lt' (by omega)
  have hClsF : (⟨frontier, hFrontLt⟩ : Word32).classify = .heap := by
    have hNe0 : frontier ≠ 0 := by omega
    have hMod2 : frontier % 2 ≠ 1 := by omega
    simp [Word32.classify, target, hNe0, hMod2, hAlignF]
  -- 1. Host `allocateIn` takes the plain bump path
  have hGrowS : frontier + 40 ≤ (s.memory.growToFit (frontier + 40)).size := by
    unfold LinearMemory.growToFit
    split
    · omega
    · rename_i hGt
      simp only [Array.size_append, Array.size_replicate, hWasmPage]
      omega
  obtain ⟨smh, sm', hSWh, hSSzh, hSW64, hSSzm', hSFrBox⟩ :=
    writeBoxLinear_exists (m := s.memory.growToFit (frontier + 40)) (addr := frontier)
      (scalar := scalar) hGrowS hFrontLt
  have hAllocS : s.allocate 40 = .ok
      ({ s with memory := s.memory.growToFit (frontier + 40), heapCursor := frontier + 40 },
       ⟨frontier, hFrontLt⟩) := by
    unfold MemoryState.allocate
    have hGeH : ¬ (40 < headerBytes) := by decide
    have hNotWrap : ¬ (wordModulus < frontier + 40) := by omega
    have hOfNat : Word32.ofNat? frontier = some ⟨frontier, hFrontLt⟩ := by
      simp [Word32.ofNat?, hFrontLt]
    rw [hSCurEq]
    simp [hGeH, hAlignEq, hNotWrap, hOfNat, hClsF, pure, Except.pure]
  have hBoxS : boxScalar s scalar =
      .ok ({ s with memory := sm', heapCursor := frontier + 40 }, ⟨frontier, hFrontLt⟩) := by
    unfold boxScalar allocateBoxedScalar MemoryState.allocateObject liftMemory
    rw [hHeap]
    simp only [Bool.false_and, Bool.false_eq_true, ite_false,
      show align8 (headerBytes + boxedPayloadBytes) = 40 from rfl,
      hAllocS, Bind.bind, Except.bind, pure, Except.pure]
    rw [hSWh]
    simp only [show headerBytes = 32 from rfl, hSW64]
  let s' : MemoryState := { s with memory := sm', heapCursor := frontier + 40 }
  have hAllocIn : allocateIn (boxScalar · scalar) s.released s =
      .ok (s', s.released, ⟨frontier, hFrontLt⟩) := by
    unfold allocateIn
    dsimp only
    rw [hBox0]
    simp only [hCur0, MemoryState.initial, Nat.add_sub_cancel_left]
    rw [hNone, hBoxS]
    rfl
  -- 2. Grow `t` to `max b.mem.pages (pagesFor (frontier + 40)) * wasmPageBytes`
  have hB1Pages : b1.mem.pages = max b.mem.pages (pagesFor (frontier + 40)) := rfl
  have hPagesFit : b1.mem.pages * wasmPageBytes ≤ UInt32.size := by
    rw [hB1Pages]
    have hOld : b.mem.pages * wasmPageBytes ≤ UInt32.size := by rw [← hRel.size_eq]; exact hRel.size_le
    have hNew : pagesFor (frontier + 40) * wasmPageBytes ≤ UInt32.size := by
      simp only [pagesFor, hWasmPage, hU32Sz]; omega
    rcases Nat.le_total b.mem.pages (pagesFor (frontier + 40)) with hLe | hLe
    · rw [Nat.max_eq_right hLe]; exact hNew
    · rw [Nat.max_eq_left hLe]; exact hOld
  have hGrowTSize : (t.memory.growToFit (frontier + 40)).size = b1.mem.pages * wasmPageBytes := by
    have hSzT := hRel.size_eq
    unfold LinearMemory.growToFit
    rw [hB1Pages, hSzT]
    by_cases hLe : frontier + 40 ≤ b.mem.pages * wasmPageBytes
    · rw [ite_eq_left hLe]
      have hP : pagesFor (frontier + 40) ≤ b.mem.pages := by
        simp only [pagesFor, hWasmPage] at hLe ⊢; omega
      rw [Nat.max_eq_left hP]; exact hSzT
    · rw [ite_eq_right hLe]
      have hP : b.mem.pages < pagesFor (frontier + 40) := by
        simp only [pagesFor, hWasmPage] at hLe ⊢; omega
      rw [Nat.max_eq_right (Nat.le_of_lt hP)]
      simp only [Array.size_append, Array.size_replicate, hSzT, pagesFor, hWasmPage] at hLe ⊢
      omega
  have hRelGrown : ResidentMemoryRel
      { t with memory := t.memory.growToFit (frontier + 40), heapCursor := frontier + 40 } b1.mem := by
    refine {
      size_eq := hGrowTSize
      size_le := by rw [hGrowTSize]; exact hPagesFit
      byte_eq := fun x hx => ?_
    }
    change b.mem.bytes x = (t.memory.growToFit (frontier + 40))[x]
    unfold LinearMemory.growToFit
    by_cases hLe : frontier + 40 ≤ t.memory.size
    · simp only [hLe, ↓reduceIte]
      exact hRel.byte_eq x (by simpa [LinearMemory.growToFit, hLe] using hx)
    · simp only [hLe, ↓reduceIte]
      by_cases hOld : x < t.memory.size
      · rw [Array.getElem_append_left hOld]
        exact hRel.byte_eq x hOld
      · rw [Array.getElem_append_right (Nat.le_of_not_lt hOld), Array.getElem_replicate]
        exact hZero x (by rw [← hRel.size_eq]; omega)
  have hGrowTGe : frontier + 40 ≤ (t.memory.growToFit (frontier + 40)).size := by
    rw [hGrowTSize, hB1Pages]
    have hMax : pagesFor (frontier + 40) ≤ max b.mem.pages (pagesFor (frontier + 40)) := Nat.le_max_right ..
    have hMul := Nat.mul_le_mul_right wasmPageBytes hMax
    have hPf : frontier + 40 ≤ pagesFor (frontier + 40) * wasmPageBytes := by
      simp only [pagesFor, hWasmPage]; omega
    exact Nat.le_trans hPf hMul
  obtain ⟨tmh, tm', hTWh, hTSzh, hTW64, hTSzm', hTFrBox⟩ :=
    writeBoxLinear_exists (m := t.memory.growToFit (frontier + 40)) (addr := frontier)
      (scalar := scalar) hGrowTGe hFrontLt
  have hRel2 : ResidentMemoryRel { t with memory := tm', heapCursor := frontier + 40 } mem' :=
    residentMemoryRel_writeBox hRelGrown (by dsimp only; exact hGrowTGe) hFrontLt hTWh hTSzh hTW64
  -- 3. `FreeLists mem' (frontier + 40) s.released`
  have hLists1 : FreeLists b1.mem (frontier + 40) s.released :=
    free_lists_frame sv.lists (Nat.le_add_right ..) hFits fun _ _ => rfl
  have hLists2 : FreeLists mem' (frontier + 40) s.released := by
    refine free_lists_frame hLists1 (Nat.le_refl _) hFits fun k hk => ?_
    refine writeBoxBytes_outside _ (by rw [hFrontNat]; omega) ?_
    rcases hk with hLow | ⟨y, hy, _, hHi⟩
    · exact .inl (by rw [hFrontNat]; omega)
    · have hYDead := sv.lists.dead y hy
      have hYLeast := sv.lists.least y hy
      exact .inl (by rw [hFrontNat]; have := hYDead.limit; omega)
  -- Helper: `growToFit` preserves existing bytes and zeroes newly added bytes
  have hGrowByte (m : LinearMemory) (req x : Nat) (hx : x < (m.growToFit req).size) :
      (m.growToFit req)[x]? = if x < m.size then m[x]? else some 0 := by
    unfold LinearMemory.growToFit at hx ⊢
    split at hx
    · rename_i hLe; rw [ite_eq_left hLe, ite_eq_left hx]
    · rename_i hGt; rw [ite_eq_right hGt]
      by_cases hLt : x < m.size
      · rw [ite_eq_left hLt, Array.getElem?_append_left hLt]
      · rw [ite_eq_right hLt, Array.getElem?_append_right (Nat.le_of_not_lt hLt),
          Array.getElem?_eq_getElem (by simp only [Array.size_append, Array.size_replicate] at hx ⊢; omega),
          Array.getElem_replicate]
  -- 4. `Mirrors start { s' with released := s.released } { t with memory := tm', heapCursor := frontier + 40 }`
  have hSAl : s.memory.size % 65536 = 0 := hSPageAligned
  have hS'PageAligned : s'.memory.size % wasmPageBytes = 0 := by
    dsimp only [s']
    rw [hSSzm']
    unfold LinearMemory.growToFit
    split
    · exact hSPageAligned
    · simp only [Array.size_append, Array.size_replicate, hWasmPage]
      omega
  have hSizeLe : s'.memory.size ≤ tm'.size := by
    dsimp only [s']
    rw [hSSzm', hTSzm', hGrowTSize, hB1Pages]
    have hST := hMir.size
    have hTMod : t.memory.size = b.mem.pages * wasmPageBytes := hRel.size_eq
    unfold LinearMemory.growToFit
    split
    · exact Nat.le_trans hST (by rw [hTMod]; exact Nat.mul_le_mul_right _ (Nat.le_max_left ..))
    · rename_i hGt
      simp only [Array.size_append, Array.size_replicate]
      have hMul : s.memory.size + ((frontier + 40 - s.memory.size + wasmPageBytes - 1) / wasmPageBytes * wasmPageBytes) =
          pagesFor (frontier + 40) * wasmPageBytes := by
        simp only [pagesFor, hWasmPage] at hGt ⊢
        omega
      rw [hMul]
      exact Nat.mul_le_mul_right _ (Nat.le_max_right ..)
  have hMir2 : Mirrors start { s' with released := s.released }
      { t with memory := tm', heapCursor := frontier + 40 } := by
    refine {
      bytes := fun x hOwn hXLt => ?_
      size := hSizeLe
      cursor := rfl
      frontier := {
        cursorAligned := by dsimp only [target]; omega
        cursorInBounds := by dsimp only; rw [hTSzm']; exact hGrowTGe
        unusedZero := fun x hGe hLt => by
          dsimp only at hGe hLt ⊢
          rw [hTFrBox x (.inr hGe), hGrowByte t.memory (frontier + 40) x (by rw [← hTSzm']; exact hLt)]
          split
          · rename_i hOld
            exact hMir.frontier.unusedZero x (by rw [hMir.cursor]; omega) hOld
          · rfl
      }
      low := fun x hLow v hAt => by
        change sm'[x]? = some v at hAt
        rw [hSFrBox x (.inl (by omega))] at hAt
        by_cases hInGrow : x < (s.memory.growToFit (frontier + 40)).size
        · rw [hGrowByte s.memory (frontier + 40) x hInGrow] at hAt
          split at hAt
          · exact hMir.low x hLow v hAt
          · cases hAt; rfl
        · rw [Array.getElem?_eq_none (Nat.not_lt.mp hInGrow)] at hAt; cases hAt
      aligned := hMir.aligned
      least := hMir.least
    }
    -- Prove `tm'[x]? = sm'[x]?` for `Own start s.released x` and `x < sm'.size`
    have hXLtSm : x < (s.memory.growToFit (frontier + 40)).size := by
      dsimp only [s'] at hXLt; rw [← hSSzm']; exact hXLt
    have hXLtTm : x < (t.memory.growToFit (frontier + 40)).size := by
      dsimp only [s'] at hXLt; rw [← hTSzm']; exact Nat.lt_of_lt_of_le hXLt hSizeLe
    by_cases hInBox : frontier ≤ x ∧ x < frontier + 40
    · -- Inside `[frontier .. frontier + 39]`
      let off := x - frontier
      have hOff : off < 40 := by omega
      have hXEq : frontier + off = x := by omega
      let sGrown := s.memory.growToFit (frontier + 40)
      let sImg : Wasm.Mem := ⟨sGrown.size / wasmPageBytes, fun i => sGrown[i]?.getD 0⟩
      have hSImgRel : ResidentMemoryRel { s with memory := sGrown, heapCursor := frontier + 40 } sImg := by
        refine {
          size_eq := by
            dsimp only [sImg]
            have hMod : sGrown.size % wasmPageBytes = 0 := by rw [← hSSzm']; exact hS'PageAligned
            simp only [hWasmPage] at hMod ⊢
            omega
          size_le := by
            have : sGrown.size ≤ b1.mem.pages * wasmPageBytes := by
              rw [← hSSzm', ← hGrowTSize, ← hTSzm']; exact hSizeLe
            exact Nat.le_trans this hPagesFit
          byte_eq := fun y hy => by
            dsimp only [sImg]
            rw [Array.getElem?_eq_getElem hy]
            rfl
        }
      have hSmRel : ResidentMemoryRel { s with memory := sm', heapCursor := frontier + 40 }
          (writeBoxBytes sImg (UInt32.ofNat frontier) scalar) :=
        residentMemoryRel_writeBox hSImgRel (by dsimp only; exact hGrowS) hFrontLt hSWh hSSzh hSW64
      have hSByte : sm'[x]? = some ((writeBoxBytes sImg (UInt32.ofNat frontier) scalar).bytes x) := by
        rw [Array.getElem?_eq_getElem (by rw [hSSzm']; exact hXLtSm)]
        exact congrArg some (hSmRel.byte_eq x (by dsimp only; rw [hSSzm']; exact hXLtSm)).symm
      have hTByte : tm'[x]? = some (mem'.bytes x) := by
        rw [Array.getElem?_eq_getElem (by rw [hTSzm']; exact hXLtTm)]
        exact congrArg some (hRel2.byte_eq x (by dsimp only; rw [hTSzm']; exact hXLtTm)).symm
      rw [hTByte, hSByte]
      congr 1
      have h1 : (UInt32.ofNat frontier).toNat + off = x := by rw [hFrontNat]; exact hXEq
      rw [← h1]
      exact writeBoxBytes_in_eq _ _ _ _ scalar (by rw [hFrontNat]; omega)
        (by rw [hFrontNat]; omega) off hOff
    · -- Outside `[frontier .. frontier + 39]`
      have hOutBox : x < frontier ∨ frontier + 40 ≤ x := by omega
      change tm'[x]? = sm'[x]?
      rw [hTFrBox x hOutBox, hSFrBox x hOutBox,
        hGrowByte t.memory (frontier + 40) x hXLtTm,
        hGrowByte s.memory (frontier + 40) x hXLtSm]
      by_cases hOldS : x < s.memory.size
      · have hOldT : x < t.memory.size := Nat.lt_of_lt_of_le hOldS hMir.size
        rw [ite_eq_left hOldT, ite_eq_left hOldS]
        exact hMir.bytes x hOwn hOldS
      · rw [ite_eq_right hOldS]
        by_cases hOldT : x < t.memory.size
        · rw [ite_eq_left hOldT]
          have hGeF : t.heapCursor ≤ x := by
            rw [hMir.cursor]
            have hCB : s.heapCursor ≤ s.memory.size := hSF.cursorInBounds
            omega
          exact hMir.frontier.unusedZero x hGeF hOldT
        · rw [ite_eq_right hOldT]
  -- 5. Remaining invariants
  have hS'F : s'.FrontierInvariant := {
    cursorAligned := by dsimp only [s', target]; omega
    cursorInBounds := by dsimp only [s']; rw [hSSzm']; exact hGrowS
    unusedZero := fun x hGe hLt => by
      dsimp only [s'] at hGe hLt ⊢
      rw [hSFrBox x (.inr hGe), hGrowByte s.memory (frontier + 40) x (by rw [← hSSzm']; exact hLt)]
      split
      · rename_i hOld; exact hSF.unusedZero x (by omega) hOld
      · rfl
  }
  have hZero1 : ∀ x, b1.mem.pages * wasmPageBytes ≤ x → b1.mem.bytes x = 0 := fun x hx => by
    apply hZero x
    have : b.mem.pages ≤ b1.mem.pages := Nat.le_max_left ..
    exact Nat.le_trans (Nat.mul_le_mul_right _ this) hx
  have hZero' : ∀ x, mem'.pages * wasmPageBytes ≤ x → mem'.bytes x = 0 :=
    writeBoxBytes_zeroAfter hZero1 (by rw [hFrontNat]; omega)
      (by rw [hFrontNat, ← hGrowTSize]; exact hGrowTGe)
  have hReport : ∀ x, heapBase ≤ x → x < start → mem'.bytes x = b.mem.bytes x := by
    intro x _ hHi
    exact writeBoxBytes_outside b1.mem (by rw [hFrontNat]; omega) (.inl (by rw [hFrontNat]; omega))
  have hFrontG' : ({ b1 with mem := mem' } : Store Unit).globals.globals[g]? =
      some (.i32 (UInt32.ofNat (frontier + 40))) := by
    have hGLt := (List.getElem?_eq_some_iff.mp sv.frontier).1
    simp [b1, bumped, setFrontierStore, hGLt]
  refine ⟨s', hFrontLt, hAllocIn, ?_, hS'F, hS'PageAligned, by dsimp only [s']; omega, hZero', hReport⟩
  refine {
    memory := ⟨{ t with memory := tm', heapCursor := frontier + 40 }, hRel2, hMir2⟩
    lists := hLists2
    frontier := hFrontG'
  }

/-! ## 5. Unified `Linking.Operation` for all 9 emitted box functions -/

/-- The 9 emitted resident box functions across all 7 `BoxedScalarKind`s. -/
inductive BoxFunctionSpec : BoxedScalarKind → AbiKind → Fir.Wasm.Function → Prop
  | uint8 : BoxFunctionSpec .uint8 .tagged ResidentScalarBox.boxUInt8Function
  | uint16 : BoxFunctionSpec .uint16 .tobject ResidentScalarBox.boxUInt16Function
  | uint16Tagged : BoxFunctionSpec .uint16 .tagged ResidentScalarBox.boxUInt16TaggedFunction
  | uint32 : BoxFunctionSpec .uint32 .tobject ResidentScalarBox.boxUInt32Function
  | uint64 : BoxFunctionSpec .uint64 .tobject ResidentScalarBox.boxUInt64Function
  | uint64Object : BoxFunctionSpec .uint64 .object ResidentScalarBox.boxUInt64ObjectFunction
  | usize : BoxFunctionSpec .usize .tobject ResidentScalarBox.boxUSizeFunction
  | float32 : BoxFunctionSpec .float32 .object ResidentFloat.float32BoxFunction
  | float : BoxFunctionSpec .float .object ResidentFloat.boxFunction

/-- All nine emitted boxing functions use the shared `Allocating` interface.
The strict guard supplies the width bounds for `.uint8` and `.uint16` via
`Justified.box_range`. The five heap-allocating kinds preserve the private
report bytes and cache globals on reuse and bump. Trap classification uses
the failure returned by `boxReuse`. -/
private theorem box_allocateIn_cursor
    {s heap : MemoryState} {blocks : ReleasedBlockIndex} {word : Word32}
    {scalar : BoxedScalar}
    (aligned : s.heapCursor % 8 = 0)
    (hHeap : scalar.kind.allowsTaggedRepresentation = false)
    (noBlock : ReleasedBlockIndex.takeExact s.released 40 = none)
    (run : allocateIn (boxScalar · scalar) s.released s = .ok (heap, blocks, word)) :
    heap.heapCursor = s.heapCursor + 40 := by
  obtain ⟨initialHeap, initialRun, initialCursor, _, _⟩ := boxScalar_initial_heap scalar hHeap
  unfold allocateIn at run
  have initialHeapCursor : MemoryState.initial.heapCursor = heapBase := rfl
  simp only [initialRun, initialCursor, initialHeapCursor, Nat.add_sub_cancel_left, noBlock] at run
  have opRun : boxScalar s scalar = .ok (heap, word) := by
    cases result : boxScalar s scalar with
    | error e => simp only [result, Except.map] at run; contradiction
    | ok pair =>
        rcases pair with ⟨out, addr⟩
        simp only [result, Except.map, Except.ok.injEq] at run
        change (out, s.released, addr) = (heap, blocks, word) at run
        rcases Prod.mk.inj run with ⟨rfl, tailEq⟩
        rcases Prod.mk.inj tailEq with ⟨_, rfl⟩
        rfl
  have boxRun : allocateBoxedScalar s scalar = .ok (heap, word) := by
    rw [← boxScalar_of_tagged_disallowed s scalar hHeap]
    exact opRun
  have decomposed : ∃ middle,
      s.allocateObject .boxed boxedPayloadBytes false scalar.kind.code
        (UInt32.ofNat scalar.kind.payloadBytes) = .ok (middle, word) ∧
      middle.memory.writeUInt64 (word.value + headerBytes) scalar.payload = .ok heap.memory ∧
      heap.heapCursor = middle.heapCursor := by
    exact allocateBoxedScalar_decompose s heap scalar word boxRun
  let middle : MemoryState := Classical.choose decomposed
  have objectRun := (Classical.choose_spec decomposed).1
  have cursorEq := (Classical.choose_spec decomposed).2.2
  have header : ∃ allocationMiddle,
      s.allocate (align8 (headerBytes + boxedPayloadBytes)) = .ok (allocationMiddle, word) ∧
      middle.heapCursor = allocationMiddle.heapCursor := by
    obtain ⟨allocationMiddle, allocated, _, sameCursor, _⟩ :=
      MemoryState.allocateObject_header s middle .boxed boxedPayloadBytes false scalar.kind.code
        (UInt32.ofNat scalar.kind.payloadBytes) 0 0 word objectRun
    exact ⟨allocationMiddle, allocated, sameCursor⟩
  let allocationMiddle : MemoryState := Classical.choose header
  have allocated := (Classical.choose_spec header).1
  have middleCursor := (Classical.choose_spec header).2
  have post := MemoryState.allocate_spec s allocationMiddle
    (align8 (headerBytes + boxedPayloadBytes)) word allocated
  have endCursor : allocationMiddle.heapCursor = s.heapCursor + 40 := by
    rw [post.cursor, align8_eq_of_mod_eq_zero _ aligned]
    simp [headerBytes, boxedPayloadBytes, align8]
  rw [cursorEq, middleCursor, endCursor]

theorem operation_box_of_invocations {V : Type} {m n : Wasm.Module} {env : HostEnv Host}
    {R : Store Host → Store Unit → Prop}
    {view : Store Unit → V} {full : Store Unit → Prop} {ends : Store Host → Prop}
    {cut : Store Unit → Prop}
    {z : Shape} {k i allocIdx start g : Nat} {kind : BoxedScalarKind}
    {resultKind : AbiKind} {imp : ImportDecl}
    {sm : Fir.Wasm.Module} {f : Fir.Wasm.Function} {allocFn tf : Wasm.Function}
    {impl : HostFn Host}
    (alloc : Allocating n R view full ends start g)
    (spec : BoxFunctionSpec kind resultKind f)
    (closed : n.imports = []) (emitted : Emitted n) (mem32 : n.memIs64 = false)
    (hAllocIdx : kind.allowsTaggedRepresentation = false →
      FirTalos.callIndex? sm (.declaration ResidentAllocator.allocateName) = some allocIdx)
    (hAllocAdapted : kind.allowsTaggedRepresentation = false →
      FirTalos.function sm (ResidentAllocator.allocateFunction g) = .ok allocFn)
    (hAllocFound : kind.allowsTaggedRepresentation = false →
      n.funcs[allocIdx]? = some allocFn)
    (adapted : FirTalos.function sm f = .ok tf)
    (found : n.funcs[i]? = some tf)
    (imported : m.imports[k]? = some imp)
    (resultsLen : imp.results.length = 1)
    (host : env.funcs[k]? = some impl)
    (returns : ∀ {a a' : Store Host} {b : Store Unit} {args vs : List Value},
      R a b → impl.invoke a args = .Return vs a' →
        (CallGuard.strict.wrap (.box kind.abiKind resultKind)
          { boxFn kind resultKind with invoke := boxReuse kind }).invoke a args = .Return vs a' ∧
        ((a'.host.runtime.heap.heapCursor < UInt32.size ∧ b.memoryCap n 0 = 65536) ∨
          cut (setFrontierStore b g ResidentAllocator.oomFrontierMark)))
    (traps : ∀ {a a' : Store Host} {b : Store Unit} {args : List Value} {msg : String},
      R a b → impl.invoke a args = .Trap a' msg → ends a' →
        (CallGuard.strict.wrap (.box kind.abiKind resultKind)
          { boxFn kind resultKind with invoke := boxReuse kind }).invoke a args = .Trap a' msg ∧
        cut (setFrontierStore b g ResidentAllocator.oomFrontierMark)) :
    Operation m n env R view cut ends z k [.call i] := by
  have hNotImp : n.imports[i]? = none := by rw [closed]; rfl
  have hFound' : n.funcs[i - n.imports.length]? = some tf := by rw [closed]; exact found
  refine operation_helper closed emitted found imported host ?_ ?_
  · -- Returns branch
    intro a a' b args vs tail rel ran
    obtain ⟨wrapped, resource⟩ := returns rel ran
    obtain ⟨hJust, ran⟩ := strict_return wrapped
    match args with
    | [physical] =>
          simp only [boxReuse] at ran
          cases hDec : decodeBoxedScalar kind physical with
          | error failure => simp [hDec, trap] at ran
          | ok scalar =>
              simp only [hDec] at ran
              unfold allocStep at ran
              have hClearHeap : (clearFailure a).host.runtime.heap = a.host.runtime.heap := rfl
              rw [hClearHeap] at ran
              cases hAlloc : allocateIn (boxScalar · scalar) a.host.runtime.heap.released
                  a.host.runtime.heap with
              | error failure => simp [hAlloc, trap] at ran
              | ok res =>
                  rcases res with ⟨heap', blocks', word⟩
                  simp only [hAlloc, Wasm.HostResult.Return.injEq] at ran
                  obtain ⟨rfl, rfl⟩ := ran
                  have hKindEq : scalar.kind = kind := by
                    cases kind <;> cases physical <;> simp [decodeBoxedScalar] at hDec <;>
                      subst hDec <;> rfl
                  have hPhysEq : physical = physicalOfLane scalar.lane := by
                    cases kind <;> cases physical <;> simp [decodeBoxedScalar] at hDec <;>
                      subst hDec <;> simp [BoxedScalar.lane, physicalOfLane]
                    · -- uint8
                      have hLt := hJust.box_range.1 rfl
                      have hU32 : UInt32.size = 4294967296 := rfl
                      apply UInt32.toNat_inj.mp
                      rw [UInt32.toNat_ofNat_of_lt' (by omega), Nat.mod_eq_of_lt hLt]
                    · -- uint16
                      have hLt := hJust.box_range.2 rfl
                      have hU32 : UInt32.size = 4294967296 := rfl
                      apply UInt32.toNat_inj.mp
                      rw [UInt32.toNat_ofNat_of_lt' (by omega), Nat.mod_eq_of_lt hLt]
                  have sv := alloc.store rel
                  have hBaseF : heapBase ≤ a.host.runtime.heap.heapCursor :=
                    Nat.le_trans alloc.startBase (alloc.startLe rel)
                  have hHere := atFrontier_of_storeView sv hBaseF
                  have hPagesPos : 0 < b.mem.pages := by
                    have := Nat.le_trans hHere.base hHere.inside
                    unfold heapBase wasmPageBytes at this; omega
                  cases spec with
                  | uint8 =>
                      cases scalar <;> simp [BoxedScalar.kind] at hKindEq
                      rename_i v
                      have hZeroNone : ReleasedBlockIndex.takeExact a.host.runtime.heap.released 0 = none :=
                        takeExact_zero_eq_none sv.lists.least
                      simp [allocateIn, boxScalar_uint8_eq, hZeroNone, MemoryState.initial,
                        Except.map] at hAlloc
                      obtain ⟨rfl, rfl, rfl⟩ := hAlloc
                      have hSetClear : setHeap (clearFailure a) a.host.runtime.heap
                          a.host.runtime.heap.released = clearFailure a := by
                        cases a with | mk _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ h =>
                          cases h with | mk rt _ _ _ _ _ =>
                            cases rt with | mk hp _ _ _ =>
                              cases hp with | mk _ _ _ => rfl
                      rw [hSetClear, hPhysEq]
                      have hWord : 1 + (v.toUInt32 + v.toUInt32) = UInt32.ofNat (2 * v.toNat + 1) := by
                        apply UInt32.toNat_inj.mp
                        have hv := v.toNat_lt
                        have hU32 : UInt32.size = 4294967296 := rfl
                        rw [UInt32.toNat_add, UInt32.toNat_add, UInt8.toNat_toUInt32,
                          UInt32.toNat_ofNat_of_lt' (by omega),
                          show (1 : UInt32).toNat = 1 from rfl,
                          Nat.mod_eq_of_lt (by omega), Nat.mod_eq_of_lt (by omega)]
                        omega
                      left
                      have hRuns := boxUInt8_runs (b := b) (bits := v.toUInt32) (tail := tail)
                        adapted hNotImp hFound'
                      obtain ⟨N, hN⟩ := hRuns
                      refine ⟨N, fun fuel hle => ?_⟩
                      obtain ⟨out, st, hRun, hSt, hOut⟩ := hN fuel hle
                      subst hSt
                      exact ⟨out, st,
                        by simpa [BoxedScalar.lane, physicalOfLane, Word32.ofUInt32, UInt32.ofNat_toNat] using hRun,
                        by simp [hOut, hWord, resultsLen], alloc.clear rel⟩
                  | uint16 =>
                      cases scalar <;> simp [BoxedScalar.kind] at hKindEq
                      rename_i v
                      have hZeroNone : ReleasedBlockIndex.takeExact a.host.runtime.heap.released 0 = none :=
                        takeExact_zero_eq_none sv.lists.least
                      simp [allocateIn, boxScalar_uint16_eq, hZeroNone, MemoryState.initial,
                        Except.map] at hAlloc
                      obtain ⟨rfl, rfl, rfl⟩ := hAlloc
                      have hSetClear : setHeap (clearFailure a) a.host.runtime.heap
                          a.host.runtime.heap.released = clearFailure a := by
                        cases a with | mk _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ h =>
                          cases h with | mk rt _ _ _ _ _ =>
                            cases rt with | mk hp _ _ _ =>
                              cases hp with | mk _ _ _ => rfl
                      rw [hSetClear, hPhysEq]
                      have hWord : 1 + (v.toUInt32 + v.toUInt32) = UInt32.ofNat (2 * v.toNat + 1) := by
                        apply UInt32.toNat_inj.mp
                        have hv := v.toNat_lt
                        have hU32 : UInt32.size = 4294967296 := rfl
                        rw [UInt32.toNat_add, UInt32.toNat_add, UInt16.toNat_toUInt32,
                          UInt32.toNat_ofNat_of_lt' (by omega),
                          show (1 : UInt32).toNat = 1 from rfl,
                          Nat.mod_eq_of_lt (by omega), Nat.mod_eq_of_lt (by omega)]
                        omega
                      left
                      have hRuns := boxUInt16_runs (b := b) (bits := v.toUInt32) (tail := tail)
                        adapted hNotImp hFound' hPagesPos
                      obtain ⟨N, hN⟩ := hRuns
                      refine ⟨N, fun fuel hle => ?_⟩
                      obtain ⟨out, st, hRun, hSt, hOut⟩ := hN fuel hle
                      subst hSt
                      exact ⟨out, st,
                        by simpa [BoxedScalar.lane, physicalOfLane, Word32.ofUInt32, UInt32.ofNat_toNat] using hRun,
                        by simp [hOut, hWord, resultsLen], alloc.clear rel⟩
                  | uint16Tagged =>
                      cases scalar <;> simp [BoxedScalar.kind] at hKindEq
                      rename_i v
                      have hZeroNone : ReleasedBlockIndex.takeExact a.host.runtime.heap.released 0 = none :=
                        takeExact_zero_eq_none sv.lists.least
                      simp [allocateIn, boxScalar_uint16_eq, hZeroNone, MemoryState.initial,
                        Except.map] at hAlloc
                      obtain ⟨rfl, rfl, rfl⟩ := hAlloc
                      have hSetClear : setHeap (clearFailure a) a.host.runtime.heap
                          a.host.runtime.heap.released = clearFailure a := by
                        cases a with | mk _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ h =>
                          cases h with | mk rt _ _ _ _ _ =>
                            cases rt with | mk hp _ _ _ =>
                              cases hp with | mk _ _ _ => rfl
                      rw [hSetClear, hPhysEq]
                      have hWord : 1 + (v.toUInt32 + v.toUInt32) = UInt32.ofNat (2 * v.toNat + 1) := by
                        apply UInt32.toNat_inj.mp
                        have hv := v.toNat_lt
                        have hU32 : UInt32.size = 4294967296 := rfl
                        rw [UInt32.toNat_add, UInt32.toNat_add, UInt16.toNat_toUInt32,
                          UInt32.toNat_ofNat_of_lt' (by omega),
                          show (1 : UInt32).toNat = 1 from rfl,
                          Nat.mod_eq_of_lt (by omega), Nat.mod_eq_of_lt (by omega)]
                        omega
                      left
                      have hRuns := boxUInt16Tagged_runs (b := b) (bits := v.toUInt32) (tail := tail)
                        adapted hNotImp hFound' hPagesPos
                      obtain ⟨N, hN⟩ := hRuns
                      refine ⟨N, fun fuel hle => ?_⟩
                      obtain ⟨out, st, hRun, hSt, hOut⟩ := hN fuel hle
                      subst hSt
                      exact ⟨out, st,
                        by simpa [BoxedScalar.lane, physicalOfLane, Word32.ofUInt32, UInt32.ofNat_toNat] using hRun,
                        by simp [hOut, hWord, resultsLen], alloc.clear rel⟩
                  | uint32 | uint64 | uint64Object | usize | float32 | float =>
                      have hHeap : scalar.kind.allowsTaggedRepresentation = false := by
                        rw [hKindEq]; rfl
                      have hANotImp : n.imports[allocIdx]? = none := by rw [closed]; rfl
                      have hAFound' : n.funcs[allocIdx - n.imports.length]? = some allocFn := by
                        rw [closed]; exact hAllocFound (by rw [← hKindEq]; exact hHeap)
                      have hOut : BoxHeapOutcome n i g a.host.runtime.heap.heapCursor
                          a.host.runtime.heap.released b scalar tail := by
                        first
                        | (cases scalar <;> simp [BoxedScalar.kind] at hKindEq;
                            exact boxUInt32_runs (hAllocIdx rfl) (hAllocAdapted rfl) hANotImp hAFound'
                              mem32 adapted hNotImp hFound' hHere sv.lists)
                        | (cases scalar <;> simp [BoxedScalar.kind] at hKindEq;
                            exact boxUInt64_runs (hAllocIdx rfl) (hAllocAdapted rfl) hANotImp hAFound'
                              mem32 adapted hNotImp hFound' hHere sv.lists)
                        | (cases scalar <;> simp [BoxedScalar.kind] at hKindEq;
                            exact boxUInt64Object_runs (hAllocIdx rfl) (hAllocAdapted rfl) hANotImp hAFound'
                              mem32 adapted hNotImp hFound' hHere sv.lists)
                        | (cases scalar <;> simp [BoxedScalar.kind] at hKindEq;
                            exact boxUSize_runs (hAllocIdx rfl) (hAllocAdapted rfl) hANotImp hAFound'
                              mem32 adapted hNotImp hFound' hHere sv.lists)
                        | (cases scalar <;> simp [BoxedScalar.kind] at hKindEq;
                            exact boxFloat32_runs (hAllocIdx rfl) (hAllocAdapted rfl) hANotImp hAFound'
                              mem32 adapted hNotImp hFound' hHere sv.lists)
                        | (cases scalar <;> simp [BoxedScalar.kind] at hKindEq;
                            exact boxFloat_runs (hAllocIdx rfl) (hAllocAdapted rfl) hANotImp hAFound'
                              mem32 adapted hNotImp hFound' hHere sv.lists)
                      rw [hPhysEq]
                      rcases hOut with
                        ⟨blk, rest, place, val, hTake, hPlace, hLists1, hRun⟩ |
                        ⟨hNone, hFits, hCapBump, _, _, hRun⟩ |
                        ⟨noBlock, fullCondition, fuelOom, hOom⟩
                      · -- Reuse
                        obtain ⟨s', hAlloc', hSv', hS'F, hRestAbove, hZero', hRep⟩ :=
                          storeView_box_reuse sv hHeap alloc.startBase (alloc.releasedAbove rel)
                            (alloc.frontier rel) (alloc.zeroTail rel) hTake hPlace hLists1
                        have hS'Page : s'.memory.size % wasmPageBytes = 0 := by
                          have hEqSz : s'.memory.size = a.host.runtime.heap.memory.size := by
                            obtain ⟨t0, hB0, hC0, _, _⟩ := boxScalar_initial_heap scalar hHeap
                            unfold allocateIn at hAlloc'
                            dsimp only at hAlloc'
                            rw [hB0] at hAlloc'
                            simp only [hC0, MemoryState.initial, Nat.add_sub_cancel_left] at hAlloc'
                            rw [hTake] at hAlloc'
                            cases hAlloc'
                            exact LinearMemory.paste_size ..
                          rw [hEqSz]; exact alloc.pageAlign rel
                        have hS'Front : start ≤ s'.heapCursor := by
                          have hEqCur : s'.heapCursor = a.host.runtime.heap.heapCursor := by
                            obtain ⟨t0, hB0, hC0, _, _⟩ := boxScalar_initial_heap scalar hHeap
                            unfold allocateIn at hAlloc'
                            dsimp only at hAlloc'
                            rw [hB0] at hAlloc'
                            simp only [hC0, MemoryState.initial, Nat.add_sub_cancel_left] at hAlloc'
                            rw [hTake] at hAlloc'
                            cases hAlloc'
                            rfl
                          rw [hEqCur]; exact alloc.startLe rel
                        let mem' := writeBoxBytes (b.mem.write32 place val)
                          (UInt32.ofNat blk.address.value) scalar
                        have hCap' : mem'.pages ≤
                            ({ b with mem := mem' } : Store Unit).memoryCap n 0 := by
                          rw [writeBoxBytes_pages, ResidentMemoryRel.write32_pages]
                          exact alloc.cap rel
                        rw [hAlloc'] at hAlloc
                        cases hAlloc
                        have hRel' := alloc.keep rel hSv' hS'Front hRestAbove
                          ⟨hS'F.cursorAligned, hS'F.cursorInBounds, hS'F.unusedZero⟩
                          hS'Page hZero' hCap' rfl rfl (fun _ _ => rfl) hRep
                        left
                        obtain ⟨N, hN⟩ := hRun
                        refine ⟨N, fun fuel hle => ?_⟩
                        obtain ⟨out, st, hR, hSt, hOutEq⟩ := hN fuel hle
                        subst hSt
                        exact ⟨out, _, hR, by simp [hOutEq, resultsLen], hRel'⟩
                      · -- Bump
                        obtain ⟨s', hLt, hAlloc', hSv', hS'F, hS'Page, hFront', hZero', hRep⟩ :=
                          storeView_box_bump sv hHeap alloc.startBase (alloc.startLe rel)
                            (alloc.frontier rel) (alloc.pageAlign rel) (alloc.zeroTail rel) hNone hFits
                        let b1 := bumped b g (a.host.runtime.heap.heapCursor + 40)
                        let mem' := writeBoxBytes b1.mem
                          (UInt32.ofNat a.host.runtime.heap.heapCursor) scalar
                        have hCap' : mem'.pages ≤
                            ({ b1 with mem := mem' } : Store Unit).memoryCap n 0 := by
                          rw [writeBoxBytes_pages]
                          change max b.mem.pages (pagesFor (a.host.runtime.heap.heapCursor + 40)) ≤ b.memoryCap n 0
                          have hCapB := alloc.cap rel
                          have hMaxEq : max b.mem.pages (b.memoryCap n 0) = b.memoryCap n 0 :=
                            Nat.max_eq_right hCapB
                          rw [hMaxEq] at hCapBump
                          exact Nat.max_le.mpr ⟨hCapB, hCapBump⟩
                        rw [hAlloc'] at hAlloc
                        cases hAlloc
                        obtain ⟨hBFrame, hGLen, hGOther⟩ :=
                          bumped_globals_frame b g (a.host.runtime.heap.heapCursor + 40) mem'
                        have hRel' := alloc.keep rel hSv' hFront' (alloc.releasedAbove rel)
                          ⟨hS'F.cursorAligned, hS'F.cursorInBounds, hS'F.unusedZero⟩
                          hS'Page hZero' hCap' hBFrame hGLen hGOther hRep
                        left
                        obtain ⟨N, hN⟩ := hRun
                        refine ⟨N, fun fuel hle => ?_⟩
                        obtain ⟨out, st, hR, hSt, hOutEq⟩ := hN fuel hle
                        subst hSt
                        exact ⟨out, _, hR, by simp [hOutEq, resultsLen], hRel'⟩
                      · -- OOM (linked module ran out of memory first)
                        rcases resource with ⟨postCursor, cap⟩ | cutOom
                        · exfalso
                          have hCursorEq : heap'.heapCursor = a.host.runtime.heap.heapCursor + 40 := by
                            exact box_allocateIn_cursor (alloc.frontier rel).cursorAligned
                              hHeap noBlock hAlloc
                          have hEnd : a.host.runtime.heap.heapCursor + 40 < UInt32.size := by
                            rw [← hCursorEq]
                            simpa [setHeap, replaceHeap, clearFailure] using postCursor
                          rcases fullCondition with tooWide | tooManyPages
                          · omega
                          · obtain ⟨pagesSmall, pagesCap⟩ := tooManyPages
                            have pagesBound : pagesFor (a.host.runtime.heap.heapCursor + 40) ≤ 65536 := by
                              unfold pagesFor
                              have hEndNat : a.host.runtime.heap.heapCursor + 40 ≤ 4294967295 := by
                                have hSize : UInt32.size = 4294967296 := rfl
                                omega
                              simp only [wasmPageBytes]
                              omega
                            omega
                        · right
                          exact ⟨fuelOom, setFrontierStore b g ResidentAllocator.oomFrontierMark,
                            "unreachable", hOom fuelOom (Nat.le_refl _), cutOom,
                            (alloc.oom rel).2⟩
    | [] | _ :: _ :: _ => simp [boxReuse, trap] at ran
  · -- Traps branch
    intro a a' b args tail msg rel ran ended
    obtain ⟨wrapped, cutOom⟩ := traps rel ran ended
    rcases strict_trap wrapped with rfl | ⟨_, ran⟩
    · exact absurd ended (alloc.not_ends_refused a)
    · match args with
      | [physical] =>
          simp only [boxReuse] at ran
          cases hDec : decodeBoxedScalar kind physical with
          | error failure =>
              simp only [hDec, trap, Wasm.HostResult.Trap.injEq] at ran
              obtain ⟨rfl, _⟩ := ran
              -- `decodeBoxedScalar` only produces `.laneMismatch`, never OOM
              have hNotOom :
                  (∀ req, failure ≠ .runtime (.target (.memory (.addressSpaceExhausted req)))) ∧
                  (∀ w, failure ≠ .runtime (.target (.hostExhausted w))) := by
                cases kind <;> cases physical <;> simp [decodeBoxedScalar] at hDec <;>
                  subst hDec <;> exact ⟨fun _ h => (by cases h), fun _ h => (by cases h)⟩
              rcases alloc.endsIsOom ended with ⟨req, hEq⟩ | ⟨w, hEq⟩
              · simp only [Option.some.injEq] at hEq; exact absurd hEq (hNotOom.1 req)
              · simp only [Option.some.injEq] at hEq; exact absurd hEq (hNotOom.2 w)
          | ok scalar =>
              simp only [hDec] at ran
              unfold allocStep at ran
              rw [show (clearFailure a).host.runtime.heap = a.host.runtime.heap from rfl] at ran
              cases hAlloc : allocateIn (boxScalar · scalar) a.host.runtime.heap.released
                  a.host.runtime.heap with
              | ok res => simp [hAlloc] at ran
              | error failure =>
                  simp only [hAlloc, trap, Wasm.HostResult.Trap.injEq] at ran
                  obtain ⟨rfl, _⟩ := ran
                  have hKindEq : scalar.kind = kind := by
                    cases kind <;> cases physical <;> simp [decodeBoxedScalar] at hDec <;>
                      subst hDec <;> rfl
                  have sv := alloc.store rel
                  have hBaseF : heapBase ≤ a.host.runtime.heap.heapCursor :=
                    Nat.le_trans alloc.startBase (alloc.startLe rel)
                  have hHere := atFrontier_of_storeView sv hBaseF
                  -- For tagged kinds, `allocateIn (boxScalar · scalar)` never fails;
                  -- for heap kinds, failure forces the linked OOM branch.
                  cases spec with
                  | uint8 =>
                      cases scalar <;> simp [BoxedScalar.kind] at hKindEq
                      simp [allocateIn, boxScalar_uint8_eq, takeExact_zero_eq_none sv.lists.least,
                        MemoryState.initial, Except.map] at hAlloc
                  | uint16 | uint16Tagged =>
                      cases scalar <;> simp [BoxedScalar.kind] at hKindEq
                      simp [allocateIn, boxScalar_uint16_eq, takeExact_zero_eq_none sv.lists.least,
                        MemoryState.initial, Except.map] at hAlloc
                  | uint32 | uint64 | uint64Object | usize | float32 | float =>
                      have hHeap : scalar.kind.allowsTaggedRepresentation = false := by
                        rw [hKindEq]; rfl
                      have hPhysEq : physical = physicalOfLane scalar.lane := by
                        cases scalar <;> cases physical <;> simp [decodeBoxedScalar] at hDec
                        subst hDec; simp [BoxedScalar.lane, physicalOfLane]
                      have hANotImp : n.imports[allocIdx]? = none := by rw [closed]; rfl
                      have hAFound' : n.funcs[allocIdx - n.imports.length]? = some allocFn := by
                        rw [closed]; exact hAllocFound (by rw [← hKindEq]; exact hHeap)
                      have hOut : BoxHeapOutcome n i g a.host.runtime.heap.heapCursor
                          a.host.runtime.heap.released b scalar tail := by
                        first
                        | (cases scalar <;> simp [BoxedScalar.kind] at hKindEq;
                            exact boxUInt32_runs (hAllocIdx rfl) (hAllocAdapted rfl) hANotImp hAFound'
                              mem32 adapted hNotImp hFound' hHere sv.lists)
                        | (cases scalar <;> simp [BoxedScalar.kind] at hKindEq;
                            exact boxUInt64_runs (hAllocIdx rfl) (hAllocAdapted rfl) hANotImp hAFound'
                              mem32 adapted hNotImp hFound' hHere sv.lists)
                        | (cases scalar <;> simp [BoxedScalar.kind] at hKindEq;
                            exact boxUInt64Object_runs (hAllocIdx rfl) (hAllocAdapted rfl) hANotImp hAFound'
                              mem32 adapted hNotImp hFound' hHere sv.lists)
                        | (cases scalar <;> simp [BoxedScalar.kind] at hKindEq;
                            exact boxUSize_runs (hAllocIdx rfl) (hAllocAdapted rfl) hANotImp hAFound'
                              mem32 adapted hNotImp hFound' hHere sv.lists)
                        | (cases scalar <;> simp [BoxedScalar.kind] at hKindEq;
                            exact boxFloat32_runs (hAllocIdx rfl) (hAllocAdapted rfl) hANotImp hAFound'
                              mem32 adapted hNotImp hFound' hHere sv.lists)
                        | (cases scalar <;> simp [BoxedScalar.kind] at hKindEq;
                            exact boxFloat_runs (hAllocIdx rfl) (hAllocAdapted rfl) hANotImp hAFound'
                              mem32 adapted hNotImp hFound' hHere sv.lists)
                      rw [hPhysEq]
                      rcases hOut with
                        ⟨blk, rest, place, val, hTake, hPlace, hLists1, _⟩ |
                        ⟨hNone, hFits, _, _, _, _⟩ |
                        ⟨_, _, fuelOom, hOom⟩
                      · -- Reuse always succeeds on host -> contradicts `hAlloc = error`!
                        obtain ⟨s', hAlloc', _⟩ :=
                          storeView_box_reuse sv hHeap alloc.startBase (alloc.releasedAbove rel)
                            (alloc.frontier rel) (alloc.zeroTail rel) hTake hPlace hLists1
                        rw [hAlloc'] at hAlloc; cases hAlloc
                      · -- Bump with `frontier + 40 < UInt32.size` always succeeds on host -> contradicts `hAlloc = error`!
                        obtain ⟨s', hLt, hAlloc', _⟩ :=
                          storeView_box_bump sv hHeap alloc.startBase (alloc.startLe rel)
                            (alloc.frontier rel) (alloc.pageAlign rel) (alloc.zeroTail rel) hNone hFits
                        rw [hAlloc'] at hAlloc; cases hAlloc
                      · -- OOM on target!
                        have hView := (alloc.oom rel).2
                        exact ⟨fuelOom, setFrontierStore b g ResidentAllocator.oomFrontierMark,
                          "unreachable", hOom fuelOom (Nat.le_refl _), cutOom, hView⟩
      | [] | _ :: _ :: _ =>
          simp only [boxReuse, trap, Wasm.HostResult.Trap.injEq] at ran
          obtain ⟨rfl, _⟩ := ran
          rcases alloc.endsIsOom ended with ⟨_, hEq⟩ | ⟨_, hEq⟩ <;> simp at hEq

/-- Compatibility corollary for the exact strict-wrapped resident implementation.
The stronger theorem above can use a filtered `cut`; this corollary retains the
original full allocator-OOM contract. -/
theorem operation_box {V : Type} {m n : Wasm.Module} {env : HostEnv Host}
    {R : Store Host → Store Unit → Prop}
    {view : Store Unit → V} {full : Store Unit → Prop} {ends : Store Host → Prop}
    {z : Shape} {k i allocIdx start g : Nat} {kind : BoxedScalarKind}
    {resultKind : AbiKind} {imp : ImportDecl}
    {sm : Fir.Wasm.Module} {f : Fir.Wasm.Function} {allocFn tf : Wasm.Function}
    (alloc : Allocating n R view full ends start g)
    (spec : BoxFunctionSpec kind resultKind f)
    (closed : n.imports = []) (emitted : Emitted n) (mem32 : n.memIs64 = false)
    (hAllocIdx : kind.allowsTaggedRepresentation = false →
      FirTalos.callIndex? sm (.declaration ResidentAllocator.allocateName) = some allocIdx)
    (hAllocAdapted : kind.allowsTaggedRepresentation = false →
      FirTalos.function sm (ResidentAllocator.allocateFunction g) = .ok allocFn)
    (hAllocFound : kind.allowsTaggedRepresentation = false →
      n.funcs[allocIdx]? = some allocFn)
    (adapted : FirTalos.function sm f = .ok tf)
    (found : n.funcs[i]? = some tf)
    (imported : m.imports[k]? = some imp)
    (resultsLen : imp.results.length = 1)
    (host : env.funcs[k]? = some (CallGuard.strict.wrap (.box kind.abiKind resultKind)
      { boxFn kind resultKind with invoke := boxReuse kind })) :
    Operation m n env R view full ends z k [.call i] := by
  let impl : HostFn Host := CallGuard.strict.wrap (.box kind.abiKind resultKind)
    { boxFn kind resultKind with invoke := boxReuse kind }
  have hostImpl : env.funcs[k]? = some impl := by simpa [impl] using host
  refine operation_box_of_invocations (cut := full) alloc spec closed emitted mem32
    hAllocIdx hAllocAdapted hAllocFound adapted found imported resultsLen hostImpl ?_ ?_
  · intro a a' b args vs rel ran
    exact ⟨by simpa [impl] using ran, Or.inr (alloc.oom rel).1⟩
  · intro a a' b args msg rel ran ended
    exact ⟨by simpa [impl] using ran, (alloc.oom rel).1⟩

end FirTalos.Linking
