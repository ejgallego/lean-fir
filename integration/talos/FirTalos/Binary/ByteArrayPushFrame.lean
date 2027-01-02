module

public import Fir.Compiler.ByteArrayPushHost
public import FirTalos.Binary.ContainerAlloc
public import FirTalos.Binary.LinkerLiteral
public import FirTalos.Binary.LinkerStringPosRaw
public import FirTalos.Binary.LinkerByteArray
public import FirTalos.Binary.ClosureRegionRelease
public import FirTalos.Binary.ArrayPushRecycle

/-!
# Memory frame, allocation, in-place update, and release bridges for `ByteArray.push`

Provides reusable bridges between `Fir.Compiler.Primitives` host transitions
and `LinkerByteArray` Wasm execution theorems:
1. `writeByteArrayWasm` + `byteArrayWithCapacity_objectWriteSpec` + `byteArray_allocBlock_dispatch`:
   general `ObjectWriteSpec` and `Allocating` dispatch for `allocateByteArrayWithCapacity b cap`
   (reusable for both `ByteArray.push` and `ByteArray.copySlice`).
2. `push_grow_mem_eq`: byte-for-byte equality between the Wasm memory after
   `allocate + copyBytes + write8` and `writeByteArrayWasm (b.push val).data.toList cap`.
3. `pushInPlace_keeps_rel`: `Allocating.keep` preservation for exclusive in-place `push`.
4. `releaseByteArray_runs_and_keeps_rel`: runs `releaseConsumedTrusted` across all four
   refcount cases (persistent, sticky/frozen, shared decrement, unique free+recycle)
   and preserves `R` via `Allocating.keep` / `StoreView.push`.
-/

@[expose] public section

set_option autoImplicit false

namespace FirTalos.Binary.ByteArrayPushFrame

open Lean Wasm Fir.LeanIR Fir.Compiler Fir.Compiler.Primitives
open Fir.Wasm Fir.Wasm.Concrete Fir.Wasm.Concrete.SpecHeap Fir.Wasm.Emit
open FirTalos.Concrete FirTalos.Correctness FirTalos.Linking FirTalos.Resident.Reuse
open FirTalos.Concrete.ResidentAllocator (setFrontierStore)
open FirTalos.Concrete.ResidentRelease (releaseHeaderMemory residentHeaderWord)
open FirTalos.Binary.LinkerStringPosRaw
open FirTalos.Binary.LinkerByteArray
open FirTalos.Linking.ArrayPushRecycle (recycleRun)
open Fir.Wasm.Emit.ResidentAllocator (allocateFunction recycleName oomFrontierMark)
open Fir.Wasm.Emit.ResidentContainerLayout (maxContainerBytes)

theorem byte32_eq_leByte32 (v : UInt32) {r : Nat} (hr : r < 4) :
    LinearMemory.byte32 v (8 * r) = leByte32 v r := by
  have hAnd : ∀ n : Nat, n % 256 = n % 256 &&& 255 := fun n => by
    rw [show (255 : Nat) = 2 ^ 8 - 1 from rfl, Nat.and_two_pow_sub_one_eq_mod]
    omega
  have hCases : r = 0 ∨ r = 1 ∨ r = 2 ∨ r = 3 := by omega
  rcases hCases with rfl | rfl | rfl | rfl <;> (
    apply UInt8.toNat_inj.mp
    simp [LinearMemory.byte32, leByte32, UInt32.toNat_shiftRight, UInt32.toNat_toUInt8]
    exact hAnd _)

theorem readUInt32_byte_eq {mem : LinearMemory} {pos : Nat} {w : UInt32}
    (hRd : mem.readUInt32 pos = .ok w) {r : Nat} (hr : r < 4) :
    mem.readByte (pos + r) = .ok (LinearMemory.byte32 w (8 * r)) := by
  unfold LinearMemory.readUInt32 at hRd
  cases h0 : mem.readByte pos with
  | error _ => simp [h0, Bind.bind, Except.bind] at hRd
  | ok b0 =>
    cases h1 : mem.readByte (pos + 1) with
    | error _ => simp [h0, h1, Bind.bind, Except.bind] at hRd
    | ok b1 =>
      cases h2 : mem.readByte (pos + 2) with
      | error _ => simp [h0, h1, h2, Bind.bind, Except.bind] at hRd
      | ok b2 =>
        cases h3 : mem.readByte (pos + 3) with
        | error _ => simp [h0, h1, h2, h3, Bind.bind, Except.bind] at hRd
        | ok b3 =>
          simp only [h0, h1, h2, h3, Bind.bind, Except.bind, pure, Except.pure, Except.ok.injEq] at hRd
          subst hRd
          have hb0 : b0.toNat < 256 := b0.toNat_lt
          have hb1 : b1.toNat < 256 := b1.toNat_lt
          have hb2 : b2.toNat < 256 := b2.toNat_lt
          have hb3 : b3.toNat < 256 := b3.toNat_lt
          have hCases : r = 0 ∨ r = 1 ∨ r = 2 ∨ r = 3 := by omega
          rcases hCases with rfl | rfl | rfl | rfl
          · rw [Nat.add_zero, h0]; congr 1
            apply UInt8.toNat_inj.mp
            simp [LinearMemory.byte32]
          · rw [h1]; congr 1
            apply UInt8.toNat_inj.mp
            simp [LinearMemory.byte32, UInt32.toNat_shiftRight, UInt32.toNat_toUInt8,
              UInt32.toNat_add, UInt32.toNat_mul, UInt8.toNat_toUInt32]
            omega
          · rw [h2]; congr 1
            apply UInt8.toNat_inj.mp
            simp [LinearMemory.byte32, UInt32.toNat_shiftRight, UInt32.toNat_toUInt8,
              UInt32.toNat_add, UInt32.toNat_mul, UInt8.toNat_toUInt32]
            omega
          · rw [h3]; congr 1
            apply UInt8.toNat_inj.mp
            simp [LinearMemory.byte32, UInt32.toNat_shiftRight, UInt32.toNat_toUInt8,
              UInt32.toNat_add, UInt32.toNat_mul, UInt8.toNat_toUInt32]
            omega

/-! ## 1. Writing a byte list into `Wasm.Mem` -/

/-- Sequentially write `bs` into `mem` starting at `base`. -/
def writeListBytes (mem : Wasm.Mem) (base : UInt32) : List UInt8 → Wasm.Mem
  | [] => mem
  | v :: vs => writeListBytes (mem.write8 base v) (base + 1) vs

@[simp] theorem writeListBytes_pages (mem : Wasm.Mem) (base : UInt32) (bs : List UInt8) :
    (writeListBytes mem base bs).pages = mem.pages := by
  induction bs generalizing mem base with
  | nil => rfl
  | cons v vs ih => simp only [writeListBytes, ih]; rfl

theorem writeListBytes_outside (mem : Wasm.Mem) {base : UInt32} {bs : List UInt8} {x : Nat}
    (hFit : base.toNat + bs.length ≤ UInt32.size)
    (hOut : x < base.toNat ∨ base.toNat + bs.length ≤ x) :
    (writeListBytes mem base bs).bytes x = mem.bytes x := by
  induction bs generalizing mem base with
  | nil => rfl
  | cons v vs ih =>
    cases vs with
    | nil =>
      simp only [List.length_cons, List.length_nil] at hOut
      rw [writeListBytes, writeListBytes, mem_write8_bytes_eq, ite_eq_right (by omega)]
    | cons v2 vs2 =>
      simp only [List.length_cons] at hFit hOut
      have hU : UInt32.size = 4294967296 := rfl
      have hNext : (base + 1).toNat = base.toNat + 1 := by
        rw [UInt32.toNat_add, show (1 : UInt32).toNat = 1 by decide, Nat.mod_eq_of_lt (by omega)]
      rw [writeListBytes, ih (mem.write8 base v) (by rw [hNext]; simp; omega) (by rw [hNext]; simp; omega)]
      rw [mem_write8_bytes_eq, ite_eq_right (by omega)]

theorem writeListBytes_inside (mem : Wasm.Mem) {base : UInt32} {bs : List UInt8} {i : Nat}
    (hFit : base.toNat + bs.length ≤ UInt32.size)
    (hi : i < bs.length) :
    (writeListBytes mem base bs).bytes (base.toNat + i) = bs[i] := by
  induction bs generalizing mem base i with
  | nil => cases hi
  | cons v vs ih =>
    cases vs with
    | nil =>
      have hi0 : i = 0 := by simp at hi; omega
      subst hi0
      simp [writeListBytes, mem_write8_bytes_eq]
    | cons v2 vs2 =>
      simp only [List.length_cons] at hFit hi
      have hU : UInt32.size = 4294967296 := rfl
      have hNext : (base + 1).toNat = base.toNat + 1 := by
        rw [UInt32.toNat_add, show (1 : UInt32).toNat = 1 by decide, Nat.mod_eq_of_lt (by omega)]
      cases i with
      | zero =>
        rw [writeListBytes, writeListBytes_outside (mem.write8 base v)
          (by rw [hNext]; simp; omega) (by rw [hNext]; omega)]
        simp [mem_write8_bytes_eq]
      | succ k =>
        have hPos : base.toNat + (k + 1) = (base + 1).toNat + k := by rw [hNext]; omega
        rw [writeListBytes, hPos, ih (mem.write8 base v) (by rw [hNext]; simp; omega) (by simp; omega)]
        rfl

/-! ## 2. `writeByteArrayWasm` and `ObjectWriteSpec` for `allocateByteArrayWithCapacity` -/

/-- Exact Wasm memory image of a freshly allocated `ByteArray` storing `bs` with
physical capacity `cap` (header + payload + zeroed spare capacity/alignment tail). -/
def writeByteArrayWasm (bs : List UInt8) (cap : Nat) (mem : Wasm.Mem) (addr : UInt32) : Wasm.Mem :=
  writeListBytes
    (FirTalos.Binary.ContainerTail.zeroTailFill
      (writeHeader32Aux2 mem addr ObjectKind.byteArray.code
        ResidentByteArray.byteArrayMarker (UInt32.ofNat bs.length) (UInt32.ofNat cap)
        (UInt32.ofNat (align8 (headerBytes + cap))))
      addr (UInt32.ofNat (headerBytes + bs.length))
      (UInt32.ofNat (align8 (headerBytes + cap))))
    (addr + UInt32.ofNat headerBytes) bs

@[simp] theorem writeByteArrayWasm_pages (bs : List UInt8) (cap : Nat) (mem : Wasm.Mem) (addr : UInt32) :
    (writeByteArrayWasm bs cap mem addr).pages = mem.pages := by
  simp [writeByteArrayWasm, FirTalos.Binary.ContainerTail.zeroTailFill, Wasm.Mem.fill]

theorem writeByteArrayWasm_outside {bs : List UInt8} {cap : Nat} (mem : Wasm.Mem)
    {addr : UInt32} {x : Nat}
    (hFit : bs.length ≤ cap)
    (hSmall : align8 (headerBytes + cap) < UInt32.size)
    (hBound : addr.toNat + align8 (headerBytes + cap) ≤ UInt32.size)
    (hOut : x < addr.toNat ∨ addr.toNat + align8 (headerBytes + cap) ≤ x) :
    (writeByteArrayWasm bs cap mem addr).bytes x = mem.bytes x := by
  have hU : UInt32.size = 4294967296 := rfl
  have hHB : headerBytes = 32 := rfl
  have hRoom : headerBytes + cap ≤ align8 (headerBytes + cap) := align8_ge _
  have hCurNat : (UInt32.ofNat (headerBytes + bs.length)).toNat = headerBytes + bs.length :=
    UInt32.toNat_ofNat_of_lt' (by omega)
  have hEndNat : (UInt32.ofNat (align8 (headerBytes + cap))).toNat = align8 (headerBytes + cap) :=
    UInt32.toNat_ofNat_of_lt' hSmall
  unfold writeByteArrayWasm
  have hStrip : ∀ m, (writeListBytes m (addr + UInt32.ofNat headerBytes) bs).bytes x = m.bytes x := by
    intro m
    cases bs with
    | nil => rfl
    | cons v vs =>
      simp only [List.length_cons] at hFit hOut
      have hBase : (addr + UInt32.ofNat headerBytes).toNat = addr.toNat + headerBytes := by
        rw [UInt32.toNat_add, UInt32.toNat_ofNat_of_lt' (by decide), Nat.mod_eq_of_lt (by omega)]
      exact writeListBytes_outside m (by rw [hBase]; simp; omega) (by rw [hBase]; simp; omega)
  rw [hStrip]
  simp only [FirTalos.Binary.ContainerTail.zeroTailFill, Wasm.Mem.fill, hCurNat, hEndNat]
  rw [ite_eq_right (by omega)]
  exact writeHeader32Aux2_outside mem (by omega) (by omega)

theorem writeByteArrayWasm_in_eq {bs : List UInt8} {cap : Nat} (m1 m2 : Wasm.Mem)
    {a1 a2 : UInt32} {off : Nat}
    (hFit : bs.length ≤ cap)
    (hSmall : align8 (headerBytes + cap) < UInt32.size)
    (h1 : a1.toNat + align8 (headerBytes + cap) ≤ UInt32.size)
    (h2 : a2.toNat + align8 (headerBytes + cap) ≤ UInt32.size)
    (hOff : off < align8 (headerBytes + cap)) :
    (writeByteArrayWasm bs cap m1 a1).bytes (a1.toNat + off) =
      (writeByteArrayWasm bs cap m2 a2).bytes (a2.toNat + off) := by
  have hU : UInt32.size = 4294967296 := rfl
  have hHB : headerBytes = 32 := rfl
  have hRoom : headerBytes + cap ≤ align8 (headerBytes + cap) := align8_ge _
  have hCurNat : (UInt32.ofNat (headerBytes + bs.length)).toNat = headerBytes + bs.length :=
    UInt32.toNat_ofNat_of_lt' (by omega)
  have hEndNat : (UInt32.ofNat (align8 (headerBytes + cap))).toNat = align8 (headerBytes + cap) :=
    UInt32.toNat_ofNat_of_lt' hSmall
  have hStrip : ∀ (m : Wasm.Mem) (a : UInt32), a.toNat + align8 (headerBytes + cap) ≤ UInt32.size →
      (off < headerBytes ∨ headerBytes + bs.length ≤ off) →
      (writeListBytes m (a + UInt32.ofNat headerBytes) bs).bytes (a.toNat + off) = m.bytes (a.toNat + off) := by
    intro m a ha hOutOff
    cases bs with
    | nil => rfl
    | cons v vs =>
      simp only [List.length_cons] at hFit hOutOff
      have hBase : (a + UInt32.ofNat headerBytes).toNat = a.toNat + headerBytes := by
        rw [UInt32.toNat_add, UInt32.toNat_ofNat_of_lt' (by decide), Nat.mod_eq_of_lt (by omega)]
      exact writeListBytes_outside m (by rw [hBase]; simp; omega) (by rw [hBase]; simp; omega)
  unfold writeByteArrayWasm
  by_cases hHdr : off < headerBytes
  · rw [hStrip _ a1 h1 (.inl hHdr), hStrip _ a2 h2 (.inl hHdr)]
    simp only [FirTalos.Binary.ContainerTail.zeroTailFill, Wasm.Mem.fill, hCurNat, hEndNat]
    rw [ite_eq_right (by omega), ite_eq_right (by omega)]
    have hEq : off = 4 * (off / 4) + off % 4 := by omega
    have hj : off / 4 < 8 := by omega
    have hr : off % 4 < 4 := by omega
    rw [hEq, ← Nat.add_assoc a1.toNat, ← Nat.add_assoc a2.toNat,
      writeHeader32Aux2_inside m1 (by omega) hj hr,
      writeHeader32Aux2_inside m2 (by omega) hj hr]
  · by_cases hPay : off < headerBytes + bs.length
    · set i := off - headerBytes
      have hi : i < bs.length := by omega
      have hBase1 : (a1 + UInt32.ofNat headerBytes).toNat = a1.toNat + headerBytes := by
        rw [UInt32.toNat_add, UInt32.toNat_ofNat_of_lt' (by decide), Nat.mod_eq_of_lt (by omega)]
      have hBase2 : (a2 + UInt32.ofNat headerBytes).toNat = a2.toNat + headerBytes := by
        rw [UInt32.toNat_add, UInt32.toNat_ofNat_of_lt' (by decide), Nat.mod_eq_of_lt (by omega)]
      have hP1 : a1.toNat + off = (a1 + UInt32.ofNat headerBytes).toNat + i := by rw [hBase1]; omega
      have hP2 : a2.toNat + off = (a2 + UInt32.ofNat headerBytes).toNat + i := by rw [hBase2]; omega
      rw [hP1, hP2, writeListBytes_inside _ (by rw [hBase1]; omega) hi,
        writeListBytes_inside _ (by rw [hBase2]; omega) hi]
    · rw [hStrip _ a1 h1 (.inr (by omega)), hStrip _ a2 h2 (.inr (by omega))]
      simp only [FirTalos.Binary.ContainerTail.zeroTailFill, Wasm.Mem.fill, hCurNat, hEndNat]
      rw [ite_eq_left (by omega), ite_eq_left (by omega)]

/-- `ObjectWriteSpec` for `allocateByteArrayWithCapacity b cap` whenever
`b.size ≤ cap ≤ maxImmediatePayload`. -/
theorem byteArrayWithCapacity_objectWriteSpec {b : ByteArray} {cap : Nat}
    (hFitB : b.size ≤ cap) (hShort : cap ≤ maxImmediatePayload) :
    ObjectWriteSpec (align8 (headerBytes + cap)) (allocateByteArrayWithCapacity b cap)
      (writeByteArrayWasm b.data.toList cap) := by
  set bytes := align8 (headerBytes + cap)
  have hU : UInt32.size = 4294967296 := rfl
  have hHB : headerBytes = 32 := rfl
  have hLenB : b.data.toList.length = b.size := rfl
  have hExt : containerExtent cap = cap := containerExtent_eq hShort
  have hSmall : bytes < UInt32.size :=
    FirTalos.Binary.ContainerAlloc.containerAllocation_lt_u32 hShort
  have hRoom : headerBytes + cap ≤ bytes := align8_ge _
  have hLeast : headerBytes ≤ bytes := Nat.le_trans (Nat.le_add_right headerBytes cap) hRoom
  have hAligned : bytes % 8 = 0 := by simp [bytes, align8]
  refine
    { least := hLeast
      aligned := hAligned
      small := hSmall
      pages := writeByteArrayWasm_pages b.data.toList cap
      outside := fun mem {_ _} hB hOut =>
        writeByteArrayWasm_outside mem (by omega) hSmall hB hOut
      in_eq := fun m1 m2 {_ _ _} h1 h2 hOff =>
        writeByteArrayWasm_in_eq m1 m2 (by omega) hSmall h1 h2 hOff
      alloc_ok := ?_
      cursor := ?_ }
  · intro s hValid hBase hFit
    have hPos : 0 < s.heapCursor := by unfold heapBase at hBase; omega
    have hBudget : s.AddressSpaceBudget bytes := ⟨hPos, by simpa [wordModulus] using hFit⟩
    obtain ⟨mid, a, hObj⟩ := s.allocateObject_eq_ok_of_capacity .byteArray cap false
      ResidentContainerLayout.byteArrayMarker (UInt32.ofNat b.size) (UInt32.ofNat cap) 0
      hValid.cursorAligned (hBudget.allocationCapacity (by rw [align8_align8]))
    have hAddr : a.value = s.heapCursor := hValid.allocateObject_address hObj
    have hAEq : a = ⟨s.heapCursor, by change s.heapCursor < UInt32.size; omega⟩ := by
      cases a; simp only [Word32.mk.injEq]; exact hAddr
    rw [hAEq] at hObj
    have hExtMid := MemoryState.allocateObject_extent hObj
    have hMidValid := hValid.allocateObject hObj
    have hInside : s.heapCursor + headerBytes + 0 + b.data.toList.length ≤ mid.heapCursor := by
      rw [hExtMid]; change s.heapCursor + headerBytes + 0 + b.data.toList.length ≤ s.heapCursor + align8 (headerBytes + cap); omega
    obtain ⟨memory, hWrBytes, _⟩ := writeStringBytes_spec mid.memory s.heapCursor 0 b.data.toList
      (Nat.le_trans hInside hMidValid.cursorInBounds)
    let t : MemoryState := { mid with memory }
    have hOk : allocateByteArrayWithCapacity b cap s =
        .ok (t, ⟨s.heapCursor, by change s.heapCursor < UInt32.size; omega⟩) := by
      unfold allocateByteArrayWithCapacity
      rw [hExt, hObj]
      simp only [liftMemory, Bind.bind, Except.bind, hWrBytes, pure, Except.pure, t]
    obtain ⟨raw, hAllocRaw, hHdrWr, hCurEq, _⟩ :=
      MemoryState.allocateObject_header _ _ _ _ _ _ _ _ _ _ hObj
    have hRelMid : mid.released = s.released := by
      unfold MemoryState.allocateObject at hObj
      dsimp only at hObj
      cases hA1 : s.allocate (align8 (headerBytes + cap)) with
      | error _ => rw [hA1] at hObj; cases hObj
      | ok p1 =>
        rw [hA1] at hObj; simp only [Bind.bind, Except.bind] at hObj
        cases hW1 : (Header.forAllocation .byteArray (align8 (headerBytes + cap)) false
            ResidentContainerLayout.byteArrayMarker (UInt32.ofNat b.size) (UInt32.ofNat cap) 0).write p1.1.memory p1.2 with
        | error _ => rw [hW1] at hObj; cases hObj
        | ok m1 =>
          rw [hW1] at hObj; simp only [pure, Except.pure, Except.ok.injEq, Prod.mk.injEq] at hObj
          obtain ⟨rfl, _⟩ := hObj
          unfold MemoryState.allocate at hA1; dsimp only at hA1
          split at hA1
          · cases hA1
          · split at hA1
            · cases hA1
            · cases hW : Word32.ofNat? (align8 s.heapCursor) with
              | none => rw [hW] at hA1; cases hA1
              | some aw =>
                rw [hW] at hA1
                by_cases hCl : aw.classify = .heap
                · simp only [hCl, ↓reduceIte, pure, Except.pure, Except.ok.injEq] at hA1
                  rw [← hA1]
                · simp only [hCl, ↓reduceIte, throw, throwThe, MonadExceptOf.throw, Bind.bind, Except.bind] at hA1
                  cases hA1
    have hBump := MemoryState.allocate_spec s raw bytes ⟨s.heapCursor, _⟩ hAllocRaw
    have hAlignS : align8 s.heapCursor = s.heapCursor :=
      align8_eq_of_mod_eq_zero s.heapCursor (by simpa [target] using hValid.cursorAligned)
    have hAlignB : align8 bytes = bytes := align8_eq_of_mod_eq_zero bytes hAligned
    have hCurT : t.heapCursor = s.heapCursor + bytes := by
      change mid.heapCursor = _; rw [hCurEq, hBump.cursor, hAlignS, hAlignB]
    have hHdrFacts := writeUInt32s_facts hHdrWr
    have hPostBytes := writeStringBytes_post mid.memory memory s.heapCursor 0 b.data.toList
      (Nat.le_trans hInside hMidValid.cursorInBounds) hWrBytes
    have hMemSz : t.memory.size = (s.memory.growToFit (s.heapCursor + bytes)).size := by
      change memory.size = _; rw [hPostBytes.size, hHdrFacts.1, hBump.memory, hAlignS, hAlignB]
    have hFrontT : t.FrontierInvariant := hMidValid.writeStringBytes hInside hWrBytes
    have hOutside : ∀ x, x < s.heapCursor ∨ s.heapCursor + bytes ≤ x →
        t.memory[x]? = (s.memory.growToFit (s.heapCursor + bytes))[x]? := by
      intro x hx
      have hFrameB := hPostBytes.byteFrame x (by
        rcases hx with hL | hR
        · exact .inl (by omega)
        · exact .inr (by omega))
      have hOutHdr : x < s.heapCursor ∨ s.heapCursor + 4 *
          (Header.forAllocation .byteArray bytes false
            ResidentContainerLayout.byteArrayMarker (UInt32.ofNat b.size) (UInt32.ofNat cap) 0).words.length ≤ x := by
        simp only [Header.words, Header.forAllocation, List.length_cons, List.length_nil]
        omega
      have hMidEq : mid.memory[x]? = (s.memory.growToFit (s.heapCursor + bytes))[x]? := by
        rw [hHdrFacts.2.1 x hOutHdr, hBump.memory, hAlignS, hAlignB]
      by_cases hLt : x < memory.size
      · have hLtMid : x < mid.memory.size := by rw [← hPostBytes.size]; exact hLt
        unfold LinearMemory.readByte at hFrameB
        rw [Array.getElem?_eq_getElem hLt, Array.getElem?_eq_getElem hLtMid] at hFrameB
        have hEqByte := Except.ok.inj hFrameB
        change memory[x]? = _
        rw [Array.getElem?_eq_getElem hLt, hEqByte, ← Array.getElem?_eq_getElem hLtMid, hMidEq]
      · have hGeMid : mid.memory.size ≤ x := by rw [← hPostBytes.size]; omega
        change memory[x]? = _
        rw [Array.getElem?_eq_none (by omega), ← Array.getElem?_eq_none hGeMid, hMidEq]
    refine ⟨t, hOk, hCurT, hRelMid, hMemSz, hFrontT, hOutside, ?_⟩
    intro mem hRelGrow
    have hPagesEq : (writeByteArrayWasm b.data.toList cap mem (UInt32.ofNat s.heapCursor)).pages = mem.pages :=
      writeByteArrayWasm_pages b.data.toList cap mem _
    have hSizeEq : t.memory.size =
        (writeByteArrayWasm b.data.toList cap mem (UInt32.ofNat s.heapCursor)).pages * wasmPageBytes := by
      rw [hPagesEq, ← hRelGrow.size_eq, hMemSz]
    have hCurToNat : (UInt32.ofNat s.heapCursor).toNat = s.heapCursor :=
      UInt32.toNat_ofNat_of_lt' (by omega)
    have hCurNat : (UInt32.ofNat (headerBytes + b.data.toList.length)).toNat =
        headerBytes + b.data.toList.length := UInt32.toNat_ofNat_of_lt' (by omega)
    have hEndNat : (UInt32.ofNat bytes).toNat = bytes := UInt32.toNat_ofNat_of_lt' hSmall
    have hStripCur : ∀ (m : Wasm.Mem) (off : Nat),
        (off < headerBytes ∨ headerBytes + b.data.toList.length ≤ off) →
        (writeListBytes m (UInt32.ofNat s.heapCursor + UInt32.ofNat headerBytes) b.data.toList).bytes
          (s.heapCursor + off) = m.bytes (s.heapCursor + off) := by
      intro m off hOutOff
      cases hBL : b.data.toList with
      | nil => rfl
      | cons v vs =>
        have hLenPos : 0 < b.data.toList.length := by rw [hBL]; simp
        have hBaseToNat : (UInt32.ofNat s.heapCursor + UInt32.ofNat headerBytes).toNat =
            s.heapCursor + headerBytes := by
          rw [UInt32.toNat_add, hCurToNat, UInt32.toNat_ofNat_of_lt' (by decide), Nat.mod_eq_of_lt (by omega)]
        rw [← hBL]
        exact writeListBytes_outside m (by rw [hBaseToNat]; omega) (by rw [hBaseToNat]; omega)
    refine ⟨hSizeEq, by rw [hMemSz]; exact hRelGrow.size_le, ?_⟩
    intro x hx
    apply Option.some.inj
    rw [← Array.getElem?_eq_getElem hx]
    by_cases hOut : x < s.heapCursor ∨ s.heapCursor + bytes ≤ x
    · rw [hOutside x hOut,
        writeByteArrayWasm_outside mem (by omega) hSmall (by rw [hCurToNat]; exact hFit) (by rw [hCurToNat]; exact hOut)]
      have hxG : x < (s.memory.growToFit (s.heapCursor + bytes)).size := by rw [← hMemSz]; exact hx
      rw [Array.getElem?_eq_getElem hxG]
      exact congrArg some (hRelGrow.byte_eq x hxG)
    · have hIn : s.heapCursor ≤ x ∧ x < s.heapCursor + bytes := by omega
      set off := x - s.heapCursor
      have hX : x = s.heapCursor + off := by omega
      rw [hX]
      by_cases hHdr : off < headerBytes
      · unfold writeByteArrayWasm
        rw [hStripCur _ off (.inl hHdr)]
        simp only [FirTalos.Binary.ContainerTail.zeroTailFill, Wasm.Mem.fill, hCurToNat, hCurNat]
        rw [show (UInt32.ofNat (align8 (headerBytes + cap))).toNat = align8 (headerBytes + cap) from hEndNat]
        rw [ite_eq_right (by omega)]
        have hFrameB := hPostBytes.byteFrame (s.heapCursor + off) (.inl (by omega))
        have hLtX : s.heapCursor + off < memory.size := by rw [← hX]; exact hx
        have hLtMid : s.heapCursor + off < mid.memory.size := by rw [← hPostBytes.size]; exact hLtX
        unfold LinearMemory.readByte at hFrameB
        rw [Array.getElem?_eq_getElem hLtX, Array.getElem?_eq_getElem hLtMid] at hFrameB
        have hEqM : t.memory[s.heapCursor + off]? = mid.memory[s.heapCursor + off]? := by
          change memory[s.heapCursor + off]? = _
          rw [Array.getElem?_eq_getElem hLtX, Except.ok.inj hFrameB, Array.getElem?_eq_getElem hLtMid]
        rw [hEqM]
        have hEq : off = 4 * (off / 4) + off % 4 := by omega
        have hj : off / 4 < 8 := by omega
        have hr : off % 4 < 4 := by omega
        have hH := hHdrFacts.2.2 (off / 4) (by simp [Header.words, Header.forAllocation]; exact hj) (off % 4) hr
        have hW := writeHeader32Aux2_inside mem (addr := UInt32.ofNat s.heapCursor)
          (kindCode := ObjectKind.byteArray.code) (aux0 := ResidentByteArray.byteArrayMarker)
          (aux1 := UInt32.ofNat b.data.toList.length) (aux2 := UInt32.ofNat cap)
          (allocBytes := UInt32.ofNat bytes) (by rw [hCurToNat]; omega) hj hr
        rw [hCurToNat] at hW
        rw [hEq, ← Nat.add_assoc, hH, hW]
        have hMarker : ResidentContainerLayout.byteArrayMarker = ResidentByteArray.byteArrayMarker := rfl
        have hHdrWords : (Header.forAllocation .byteArray bytes false
            ResidentContainerLayout.byteArrayMarker (UInt32.ofNat b.size) (UInt32.ofNat cap) 0).words =
            [ObjectKind.byteArray.code, liveFlag, 1, UInt32.ofNat bytes,
              ResidentByteArray.byteArrayMarker, UInt32.ofNat b.data.toList.length,
              UInt32.ofNat cap, 0] := by
          simp [Header.words, Header.forAllocation, Header.flags, hMarker, liveFlag, hLenB]
        have hElemEq : ∀ (l1 l2 : List UInt32) (hEq' : l1 = l2) (k : Nat)
            (hk1 : k < l1.length) (hk2 : k < l2.length), l1[k]'hk1 = l2[k]'hk2 :=
          fun _ _ h _ _ _ => by subst h; rfl
        exact (congrArg some (congrArg (fun v => LinearMemory.byte32 v (8 * (off % 4)))
          (hElemEq _ _ hHdrWords (off / 4) _ _))).symm
      · by_cases hPay : off < headerBytes + b.data.toList.length
        · set i := off - headerBytes
          have hi : i < b.data.toList.length := by omega
          have hBaseToNat : (UInt32.ofNat s.heapCursor + UInt32.ofNat headerBytes).toNat =
              s.heapCursor + headerBytes := by
            rw [UInt32.toNat_add, hCurToNat, UInt32.toNat_ofNat_of_lt' (by decide), Nat.mod_eq_of_lt (by omega)]
          have hP : s.heapCursor + off = (UInt32.ofNat s.heapCursor + UInt32.ofNat headerBytes).toNat + i := by
            rw [hBaseToNat]; omega
          unfold writeByteArrayWasm
          rw [hP, writeListBytes_inside _ (by rw [hBaseToNat]; omega) hi]
          have hAt := hPostBytes.byteAt i (b.data.toList[i]) (List.getElem?_eq_getElem hi)
          have hPosEq : s.heapCursor + headerBytes + 0 + i =
              (UInt32.ofNat s.heapCursor + UInt32.ofNat headerBytes).toNat + i := by
            rw [hBaseToNat]; omega
          rw [hPosEq] at hAt
          have hLtX : (UInt32.ofNat s.heapCursor + UInt32.ofNat headerBytes).toNat + i < memory.size := by
            rw [← hP, ← hX]; exact hx
          unfold LinearMemory.readByte at hAt
          rw [Array.getElem?_eq_getElem hLtX] at hAt
          symm
          change memory[(UInt32.ofNat s.heapCursor + UInt32.ofNat headerBytes).toNat + i]? = some b.data.toList[i]
          rw [Array.getElem?_eq_getElem hLtX, Except.ok.inj hAt]
        · unfold writeByteArrayWasm
          rw [hStripCur _ off (.inr (by omega))]
          simp only [FirTalos.Binary.ContainerTail.zeroTailFill, Wasm.Mem.fill, hCurToNat, hCurNat]
          rw [show (UInt32.ofNat (align8 (headerBytes + cap))).toNat = align8 (headerBytes + cap) from hEndNat]
          rw [ite_eq_left (by omega)]
          have hFrameB := hPostBytes.byteFrame (s.heapCursor + off) (.inr (by omega))
          have hLtX : s.heapCursor + off < memory.size := by rw [← hX]; exact hx
          have hLtMid : s.heapCursor + off < mid.memory.size := by rw [← hPostBytes.size]; exact hLtX
          unfold LinearMemory.readByte at hFrameB
          rw [Array.getElem?_eq_getElem hLtX, Array.getElem?_eq_getElem hLtMid] at hFrameB
          have hEqM : t.memory[s.heapCursor + off]? = mid.memory[s.heapCursor + off]? := by
            change memory[s.heapCursor + off]? = _
            rw [Array.getElem?_eq_getElem hLtX, Except.ok.inj hFrameB, Array.getElem?_eq_getElem hLtMid]
          rw [hEqM]
          have hOutHdr : s.heapCursor + off < s.heapCursor ∨ s.heapCursor + 4 *
              (Header.forAllocation .byteArray bytes false
                ResidentContainerLayout.byteArrayMarker (UInt32.ofNat b.size) (UInt32.ofNat cap) 0).words.length ≤
              s.heapCursor + off := by
            simp only [Header.words, Header.forAllocation, List.length_cons, List.length_nil]
            omega
          rw [hHdrFacts.2.1 _ hOutHdr, hBump.memory, hAlignS, hAlignB]
          have hLtGrow : s.heapCursor + off < (s.memory.growToFit (s.heapCursor + bytes)).size := by
            rw [← hMemSz, ← hX]; exact hx
          by_cases hOld : s.heapCursor + off < s.memory.size
          · have hZeroOld := hValid.unusedZero (s.heapCursor + off) (by omega) hOld
            unfold LinearMemory.growToFit
            split
            · exact hZeroOld.symm
            · rw [Array.getElem?_append_left hOld]; exact hZeroOld.symm
          · unfold LinearMemory.growToFit at hLtGrow ⊢
            split at hLtGrow
            · omega
            · split
              · omega
              · rw [Array.getElem?_append_right (by omega), Array.getElem?_replicate]
                simp only [Array.size_append, Array.size_replicate] at hLtGrow
                simp [show s.heapCursor + off - s.memory.size <
                  (s.heapCursor + bytes - s.memory.size + wasmPageBytes - 1) /
                    wasmPageBytes * wasmPageBytes by omega]
  · intro s hValid s' addr hOk
    unfold allocateByteArrayWithCapacity at hOk
    cases hObj : s.allocateObject .byteArray (containerExtent cap) false
        ResidentContainerLayout.byteArrayMarker (UInt32.ofNat b.size) (UInt32.ofNat cap) 0 with
    | error _ => rw [hObj] at hOk; cases hOk
    | ok pair =>
      rw [hObj] at hOk
      simp only [liftMemory, Bind.bind, Except.bind] at hOk
      cases hWr : writeStringBytes pair.1.memory pair.2.value 0 b.data.toList with
      | error _ => rw [hWr] at hOk; cases hOk
      | ok mem =>
        rw [hWr] at hOk
        simp only [pure, Except.pure, Except.ok.injEq, Prod.mk.injEq] at hOk
        obtain ⟨hS', hA'⟩ := hOk
        subst hS'; subst hA'
        have hExtS := MemoryState.allocateObject_extent hObj
        have hAddr := hValid.allocateObject_address hObj
        change pair.1.heapCursor = _
        rw [hExtS, hAddr, hExt]

/-- Dispatch `allocateIn (allocateByteArrayWithCapacity ba cap)` over `Allocating`:
handles exact-size recycled-block reuse, fresh bump allocation, and marked OOM. -/
theorem byteArray_allocBlock_dispatch {V : Type} {sm : Fir.Wasm.Module} {n : Wasm.Module}
    {R : Store Host → Store Unit → Prop} {view : Store Unit → V}
    {full : Store Unit → Prop} {ends : Store Host → Prop}
    {start g allocFnIdx : Nat} {gAlloc : Wasm.Function}
    {a : Store Host} {b : Store Unit} {ba : ByteArray} {cap : Nat}
    (alloc : Allocating n R view full ends start g)
    (rel : R a b)
    (closed : n.imports = [])
    (allocAdapted : FirTalos.function sm (allocateFunction g) = .ok gAlloc)
    (allocFound : n.funcs[allocFnIdx]? = some gAlloc)
    (memory32 : n.memIs64 = false)
    (hFitB : ba.size ≤ cap)
    (hShort : cap ≤ maxImmediatePayload) :
    let s := a.host.runtime.heap
    let bytes := align8 (headerBytes + cap)
    (∃ (s' : MemoryState) (rest : ReleasedBlockIndex) (addr : Word32) (b1 : Store Unit),
      allocateIn (allocateByteArrayWithCapacity ba cap) s.released s = .ok (s', rest, addr) ∧
      addr.value + bytes < UInt32.size ∧
      addr.value + bytes ≤ b1.mem.pages * wasmPageBytes ∧
      0 < b1.mem.pages ∧
      addr.value % target.heapAlignment = 0 ∧
      ((addr.value = s.heapCursor ∧ rest = s.released ∧
          ∀ x, x < s.heapCursor → b1.mem.bytes x = b.mem.bytes x) ∨
       (∃ blk ∈ s.released, blk.address = addr ∧ blk.bytes = bytes ∧
          (∀ y ∈ rest, y ∈ s.released) ∧
          (∀ x, (∀ blk' ∈ s.released, x < blk'.address.value ∨ blk'.address.value + blk'.bytes ≤ x) →
            start ≤ x → b1.mem.bytes x = b.mem.bytes x))) ∧
      Wasm.TerminatesWith {} n allocFnIdx b [.i32 (UInt32.ofNat bytes)]
        (fun st' vs => st' = b1 ∧ vs = [.i32 (UInt32.ofNat addr.value)]) ∧
      R (setHeap (clearFailure a) s' rest)
        { b1 with mem := writeByteArrayWasm ba.data.toList cap b1.mem (UInt32.ofNat addr.value) }) ∨
    (ReleasedBlockIndex.takeExact s.released bytes = none ∧
      (UInt32.size ≤ s.heapCursor + bytes ∨
        (b.mem.pages < pagesFor (s.heapCursor + bytes) ∧
          b.memoryCap n 0 < pagesFor (s.heapCursor + bytes))) ∧
      (∃ fuel, ∀ more ≥ fuel,
        Wasm.run more n allocFnIdx b [.i32 (UInt32.ofNat bytes)] {} =
          .Trap (setFrontierStore b g oomFrontierMark) "unreachable") ∧
      full (setFrontierStore b g oomFrontierMark) ∧
      view (setFrontierStore b g oomFrontierMark) = view b) := by
  set s := a.host.runtime.heap
  set bytes := align8 (headerBytes + cap)
  have hU : UInt32.size = 4294967296 := rfl
  have hLeast : headerBytes ≤ bytes :=
    Nat.le_trans (Nat.le_add_right headerBytes cap) (align8_ge (headerBytes + cap))
  have hAligned : bytes % 8 = 0 := by simp [bytes, align8]
  have sv := alloc.store rel
  have hStartLe := alloc.startLe rel
  have hBase : heapBase ≤ s.heapCursor := Nat.le_trans alloc.startBase hStartLe
  have hSF := alloc.frontier rel
  have hAllocSmall := FirTalos.Binary.ContainerAlloc.containerAllocation_lt_u32 hShort
  have hSpec := byteArrayWithCapacity_objectWriteSpec hFitB hShort
  have allocNotImport : n.imports[allocFnIdx]? = none := by rw [closed]; rfl
  have allocFound' : n.funcs[allocFnIdx - n.imports.length]? = some gAlloc := by
    rw [closed]; simpa using allocFound
  cases hTake : ReleasedBlockIndex.takeExact s.released bytes with
  | some pair =>
    obtain ⟨blk, rest⟩ := pair
    left
    obtain ⟨place, linkVal, hPlace, hBlkBytes, _, hLimBlk, _, _, hLists1, hRuns⟩ :=
      allocBlock_storeView_reuse sv hBase allocAdapted allocNotImport allocFound' hTake
    obtain ⟨s', hAllocIn, sv', hSF', hPage', hCur', hRestAbove, hZero', hReport'⟩ :=
      storeView_alloc_reuse hSpec sv alloc.startBase (alloc.releasedAbove rel) hSF
        (alloc.pageAlign rel) (alloc.zeroTail rel) hTake hPlace hLists1
    have hPerm := takeExact_perm (ReleasedBlockIndex.takeExact_sound hTake)
    have hBlkMem : blk ∈ s.released := hPerm.mem_iff.mpr List.mem_cons_self
    have hRestSub : ∀ y ∈ rest, y ∈ s.released := fun y hy =>
      hPerm.mem_iff.mpr (List.mem_cons_of_mem _ hy)
    have hFitsCur : s.heapCursor < UInt32.size := sv.lists.fits
    obtain ⟨t, hRelT, hMirT⟩ := sv.memory
    have hCurInB : s.heapCursor ≤ b.mem.pages * wasmPageBytes := by
      rw [← hRelT.size_eq, ← hMirT.cursor]; exact hMirT.frontier.cursorInBounds
    let b1 : Store Unit := { b with mem := b.mem.write32 place linkVal }
    have hB1Pages : b1.mem.pages = b.mem.pages := rfl
    have hPosPages : 0 < b1.mem.pages := by
      have hHB : 0 < heapBase := by decide
      have hW : 0 < wasmPageBytes := by decide
      rw [hB1Pages]
      by_contra hLe
      have hZ : b.mem.pages = 0 := by omega
      rw [hZ, Nat.zero_mul] at hCurInB; omega
    have hFront' : ({ s' with released := rest } : MemoryState).FrontierInvariant :=
      ⟨hSF'.cursorAligned, hSF'.cursorInBounds, hSF'.unusedZero⟩
    have hCap' : ({ b1 with mem := writeByteArrayWasm ba.data.toList cap b1.mem (UInt32.ofNat blk.address.value) } :
        Store Unit).mem.pages ≤
        ({ b1 with mem := writeByteArrayWasm ba.data.toList cap b1.mem (UInt32.ofNat blk.address.value) } :
        Store Unit).memoryCap n 0 := by
      simpa only [writeByteArrayWasm_pages, hB1Pages, Wasm.Store.memoryCap] using alloc.cap rel
    have hR' := alloc.keep rel sv' (by rw [hCur']; exact hStartLe) hRestAbove hFront' hPage'
      hZero' hCap' rfl rfl (fun _ _ => rfl) hReport'
    have hLimBlkS : blk.address.value + bytes ≤ s.heapCursor := hLimBlk
    have hB1Frame : ∀ x,
        (∀ blk' ∈ s.released, x < blk'.address.value ∨ blk'.address.value + blk'.bytes ≤ x) →
        start ≤ x → b1.mem.bytes x = b.mem.bytes x := by
      intro x hOutRel hGeStart
      have hPlaceOut : x < place.toNat ∨ place.toNat + 4 ≤ x := by
        rcases hPlace with rfl | ⟨prev, hPrevRest, rfl⟩
        · right
          have hStartBase := alloc.startBase
          have hEndEntry : (entryAt (slot bytes)).toNat + 4 ≤ heapBase := by
            unfold entryAt slot heapBase
            have hModLt : (bytes / 8 - 1) % 256 < 256 := Nat.mod_lt _ (by decide)
            have hPos : (UInt32.ofNat (4 * ((bytes / 8 - 1) % 256))).toNat =
                4 * ((bytes / 8 - 1) % 256) := UInt32.toNat_ofNat_of_lt' (by omega)
            rw [hPos]; omega
          omega
        · have hPrevMem : prev ∈ s.released := hRestSub prev hPrevRest
          have hOutPrev := hOutRel prev hPrevMem
          have hDeadPrev := sv.lists.dead prev hPrevMem
          have hPrevLim : prev.address.value + prev.bytes ≤ s.heapCursor := hDeadPrev.limit
          have hPrevLeast : leastReusable ≤ prev.bytes := sv.lists.least prev hPrevMem
          have hHB : headerBytes = 32 := rfl
          have hLeR : leastReusable = 32 := rfl
          have hAux3 : headerAux3Offset = 28 := rfl
          have hHeader : headerBytes = 32 := rfl
          have hLinkNat : (linkAt prev).toNat = prev.address.value + headerAux3Offset := by
            unfold linkAt
            exact UInt32.toNat_ofNat_of_lt' (by omega)
          omega
      exact write32_bytes_outside b.mem place linkVal hPlaceOut
    exact ⟨s', rest, blk.address, b1, hAllocIn, by omega, by rw [hB1Pages]; omega, hPosPages,
      (sv.lists.dead blk hBlkMem).aligned,
      .inr ⟨blk, hBlkMem, rfl, hBlkBytes, hRestSub, hB1Frame⟩, hRuns, hR'⟩
  | none =>
    by_cases hOom : UInt32.size ≤ s.heapCursor + bytes ∨
        (b.mem.pages < pagesFor (s.heapCursor + bytes) ∧
          b.memoryCap n 0 < pagesFor (s.heapCursor + bytes))
    · right
      have hTrap := allocBlock_storeView_oom sv hBase allocAdapted allocNotImport allocFound'
        memory32 hTake hLeast hAligned hAllocSmall hOom
      have ⟨hFull, hView⟩ := alloc.oom rel
      exact ⟨hTake, hOom, hTrap, hFull, hView⟩
    · left
      have hFits : s.heapCursor + bytes < UInt32.size := by omega
      have hRoom : pagesFor (s.heapCursor + bytes) ≤ b.memoryCap n 0 := by
        have hCapOld := alloc.cap rel; omega
      obtain ⟨_, _, hCapB1, hRuns⟩ :=
        allocBlock_storeView_bump sv hBase (alloc.cap rel) allocAdapted allocNotImport allocFound'
          memory32 hTake hLeast hAligned hFits hRoom
      obtain ⟨s', hFrontLt, hAllocIn, sv', hSF', hPage', hCur', hZero', hReport'⟩ :=
        storeView_alloc_bump hSpec sv alloc.startBase hStartLe hSF (alloc.pageAlign rel)
          (alloc.zeroTail rel) hTake hFits
      let b1 := bumped b g (s.heapCursor + bytes)
      have hPagesForGe : pagesFor (s.heapCursor + bytes) ≤ b1.mem.pages := by
        simp only [b1, bumped, setFrontierStore]; exact Nat.le_max_right ..
      have hEndInB1 : s.heapCursor + bytes ≤ b1.mem.pages * wasmPageBytes := by
        have hP : s.heapCursor + bytes ≤ pagesFor (s.heapCursor + bytes) * wasmPageBytes := by
          unfold pagesFor wasmPageBytes; omega
        exact Nat.le_trans hP (Nat.mul_le_mul_right _ hPagesForGe)
      have hPosPages : 0 < b1.mem.pages := by
        have hHB : 0 < heapBase := by decide
        have hW : 0 < wasmPageBytes := by decide
        by_contra hLe
        have hZ : b1.mem.pages = 0 := by omega
        rw [hZ, Nat.zero_mul] at hEndInB1; omega
      have hFront' : ({ s' with released := s.released } : MemoryState).FrontierInvariant :=
        ⟨hSF'.cursorAligned, hSF'.cursorInBounds, hSF'.unusedZero⟩
      have hCap' : ({ b1 with mem := writeByteArrayWasm ba.data.toList cap b1.mem (UInt32.ofNat s.heapCursor) } :
          Store Unit).mem.pages ≤
          ({ b1 with mem := writeByteArrayWasm ba.data.toList cap b1.mem (UInt32.ofNat s.heapCursor) } :
          Store Unit).memoryCap n 0 := by
        simpa only [writeByteArrayWasm_pages, Wasm.Store.memoryCap] using hCapB1
      obtain ⟨_, hGLen, hGOther⟩ :=
        bumped_globals_frame b g (s.heapCursor + bytes)
          (writeByteArrayWasm ba.data.toList cap b1.mem (UInt32.ofNat s.heapCursor))
      have hR' := alloc.keep rel sv' (by rw [hCur']; omega) (alloc.releasedAbove rel) hFront' hPage'
        hZero' hCap' rfl hGLen hGOther hReport'
      have hB1Frame : ∀ x, x < s.heapCursor → b1.mem.bytes x = b.mem.bytes x := fun _ _ => rfl
      exact ⟨s', s.released, ⟨s.heapCursor, hFrontLt⟩, b1, hAllocIn, hFits, hEndInB1, hPosPages,
        hSF.cursorAligned, .inl ⟨rfl, rfl, hB1Frame⟩, hRuns, hR'⟩

/-! ## 3. Equality between Wasm `push_grow` memory and `writeByteArrayWasm` -/

/-- After `allocate + copyBytes + write8 val`, the Wasm memory equals
`writeByteArrayWasm (ba.push val).data.toList cap bRaw.mem newAddr` byte-for-byte. -/
theorem push_grow_mem_eq {bRaw : Wasm.Store Unit} {dest newAddr : UInt32}
    {ba : ByteArray} {val : UInt8} {cap : Nat}
    (hCapGe : ba.size + 1 ≤ cap)
    (hCapShort : cap ≤ maxImmediatePayload)
    (hNewEnd : newAddr.toNat + align8 (headerBytes + cap) ≤ UInt32.size)
    (hDestEnd : dest.toNat + headerBytes + ba.size ≤ UInt32.size)
    (hDestHdr : dest.toNat + headerBytes < UInt32.size)
    (hDisj : dest.toNat + headerBytes + ba.size ≤ newAddr.toNat ∨
      newAddr.toNat + align8 (headerBytes + cap) ≤ dest.toNat + headerBytes)
    (hSrcBytes : ∀ i (hi : i < ba.size),
      bRaw.mem.bytes (dest.toNat + headerBytes + i) = ba.data.toList[i]) :
    ((byteArrayCopiedStore bRaw newAddr dest (ba.size + 1) cap ba.size).mem.write8
      (newAddr + UInt32.ofNat headerBytes + UInt32.ofNat ba.size) val) =
    writeByteArrayWasm (ba.push val).data.toList cap bRaw.mem newAddr := by
  have hU : UInt32.size = 4294967296 := rfl
  have hHB : headerBytes = 32 := rfl
  have hPushList : (ba.push val).data.toList = ba.data.toList ++ [val] := by
    simp [ByteArray.push]
  have hLenB : ba.data.toList.length = ba.size := rfl
  have hLenP : (ba.push val).data.toList.length = ba.size + 1 := by
    rw [hPushList]; simp [hLenB]
  have hSmall : align8 (headerBytes + cap) < UInt32.size :=
    FirTalos.Binary.ContainerAlloc.containerAllocation_lt_u32 hCapShort
  have hRoom : headerBytes + cap ≤ align8 (headerBytes + cap) := align8_ge _
  have hBaseNew : (newAddr + UInt32.ofNat headerBytes).toNat = newAddr.toNat + headerBytes := by
    rw [UInt32.toNat_add, UInt32.toNat_ofNat_of_lt' (by decide), Nat.mod_eq_of_lt (by omega)]
  have hBaseNew' : (UInt32.ofNat headerBytes + newAddr).toNat = newAddr.toNat + headerBytes := by
    rw [UInt32.add_comm]; exact hBaseNew
  have hBaseDest : (UInt32.ofNat headerBytes + dest).toNat = dest.toNat + headerBytes := by
    rw [UInt32.toNat_add, UInt32.toNat_ofNat_of_lt' (by decide), Nat.mod_eq_of_lt (by omega)]; omega
  have hValPos : (newAddr + UInt32.ofNat headerBytes + UInt32.ofNat ba.size).toNat =
      newAddr.toNat + headerBytes + ba.size := by
    rw [UInt32.toNat_add, hBaseNew, UInt32.toNat_ofNat_of_lt' (by omega), Nat.mod_eq_of_lt (by omega)]
  have hCurNat : (UInt32.ofNat (headerBytes + (ba.size + 1))).toNat = headerBytes + (ba.size + 1) :=
    UInt32.toNat_ofNat_of_lt' (by omega)
  have hEndNat : (UInt32.ofNat (align8 (headerBytes + cap))).toNat = align8 (headerBytes + cap) :=
    UInt32.toNat_ofNat_of_lt' hSmall
  cases hMem1 : ((byteArrayCopiedStore bRaw newAddr dest (ba.size + 1) cap ba.size).mem.write8
      (newAddr + UInt32.ofNat headerBytes + UInt32.ofNat ba.size) val) with
  | mk p1 bs1 =>
    cases hMem2 : writeByteArrayWasm (ba.push val).data.toList cap bRaw.mem newAddr with
    | mk p2 bs2 =>
      have hPages : p1 = p2 := by
        have hp1 : ((byteArrayCopiedStore bRaw newAddr dest (ba.size + 1) cap ba.size).mem.write8
            (newAddr + UInt32.ofNat headerBytes + UInt32.ofNat ba.size) val).pages = bRaw.mem.pages := by
          simp [byteArrayCopiedStore, byteArrayAllocatedStore, containerAllocationStore,
            memmoveMem_pages, Wasm.Mem.write8]
        have hp2 : (writeByteArrayWasm (ba.push val).data.toList cap bRaw.mem newAddr).pages = bRaw.mem.pages :=
          writeByteArrayWasm_pages _ _ _ _
        rw [hMem1] at hp1; rw [hMem2] at hp2; exact hp1.trans hp2.symm
      suffices hBytes : bs1 = bs2 by rw [hPages, hBytes]
      funext x
      have hEqX : (((byteArrayCopiedStore bRaw newAddr dest (ba.size + 1) cap ba.size).mem.write8
          (newAddr + UInt32.ofNat headerBytes + UInt32.ofNat ba.size) val).bytes x) =
          (writeByteArrayWasm (ba.push val).data.toList cap bRaw.mem newAddr).bytes x := by
        rw [mem_write8_bytes_eq, hValPos]
        by_cases hIsVal : x = newAddr.toNat + headerBytes + ba.size
        · rw [ite_eq_left hIsVal, hIsVal]
          unfold writeByteArrayWasm
          have hPos : newAddr.toNat + headerBytes + ba.size =
              (newAddr + UInt32.ofNat headerBytes).toNat + ba.size := by rw [hBaseNew]
          rw [hPos, writeListBytes_inside _ (by rw [hBaseNew, hLenP]; omega) (by rw [hLenP]; omega)]
          simp [hLenB]
        · rw [ite_eq_right hIsVal]
          by_cases hInCopy : newAddr.toNat + headerBytes ≤ x ∧ x < newAddr.toNat + headerBytes + ba.size
          · set i := x - (newAddr.toNat + headerBytes)
            have hi : i < ba.size := by omega
            have hX1 : x = (UInt32.ofNat headerBytes + newAddr).toNat + i := by rw [hBaseNew']; omega
            have hX2 : x = (newAddr + UInt32.ofNat headerBytes).toNat + i := by rw [hBaseNew]; omega
            simp only [byteArrayCopiedStore]
            rw [hX1, memmoveMem_inside _ hi]
            have hSrcOut : (UInt32.ofNat headerBytes + dest).toNat + i < newAddr.toNat ∨
                newAddr.toNat + align8 (headerBytes + cap) ≤ (UInt32.ofNat headerBytes + dest).toNat + i := by
              rw [hBaseDest]; omega
            have hAllocOut : (byteArrayAllocatedStore bRaw newAddr (ba.size + 1) cap).mem.bytes
                ((UInt32.ofNat headerBytes + dest).toNat + i) =
                bRaw.mem.bytes ((UInt32.ofNat headerBytes + dest).toNat + i) := by
              simp only [byteArrayAllocatedStore, containerAllocationStore,
                FirTalos.Binary.ContainerTail.zeroTailFill, Wasm.Mem.fill, hCurNat, hEndNat]
              rw [ite_eq_right (by omega)]
              exact writeHeader32Aux2_outside bRaw.mem (by omega) (by omega)
            rw [hAllocOut, hBaseDest, hSrcBytes i hi]
            unfold writeByteArrayWasm
            rw [← hX1, hX2, writeListBytes_inside _ (by rw [hBaseNew, hLenP]; omega) (by rw [hLenP]; omega)]
            simp [List.getElem_append_left (by omega : i < ba.data.toList.length)]
          · simp only [byteArrayCopiedStore]
            rw [memmoveMem_outside _ (by rw [hBaseNew']; omega)]
            unfold writeByteArrayWasm
            rw [writeListBytes_outside _ (by rw [hBaseNew, hLenP]; omega) (by rw [hBaseNew, hLenP]; omega)]
            simp only [byteArrayAllocatedStore, containerAllocationStore, hLenP]
      rw [hMem1] at hEqX; rw [hMem2] at hEqX; exact hEqX

/-! ## 4. Exclusive in-place `ByteArray.push` preserves `R` -/

/-- Exclusive in-place `push` writes `val` at `addr + headerBytes + size` and updates
`aux1 := size + 1`, preserving `R` via `Allocating.keep`. -/
theorem pushInPlace_keeps_rel {V : Type} {n : Wasm.Module}
    {R : Store Host → Store Unit → Prop} {view : Store Unit → V}
    {full : Store Unit → Prop} {ends : Store Host → Prop}
    {start g : Nat} {a : Store Host} {b : Store Unit}
    {addr : Word32} {hdr : Header} {bSize : Nat} {val : UInt8} {t : MemoryState}
    (alloc : Allocating n R view full ends start g)
    (rel : R a b)
    (hRead : a.host.runtime.heap.readLiveHeader addr = .ok hdr)
    (hExact : hdr.ExactWords a.host.runtime.heap.memory addr)
    (hSz : hdr.aux1.toNat = bSize)
    (hFit : bSize + 1 ≤ hdr.aux2.toNat)
    (hAllocFits : headerBytes + hdr.aux2.toNat ≤ hdr.allocationBytes.toNat)
    (hLimit : addr.value + hdr.allocationBytes.toNat ≤ a.host.runtime.heap.heapCursor)
    (hApart : ∀ blk ∈ a.host.runtime.heap.released, Apart blk ⟨addr, hdr.allocationBytes.toNat⟩)
    (hPush : pushInPlace a.host.runtime.heap addr val = .ok t) :
    let destW : UInt32 := UInt32.ofNat addr.value
    let mem' : Wasm.Mem := (b.mem.write8 (destW + UInt32.ofNat headerBytes + UInt32.ofNat bSize) val).write32
      (destW + UInt32.ofNat headerAux1Offset) (UInt32.ofNat (bSize + 1))
    R (setHeap (clearFailure a) t a.host.runtime.heap.released) { b with mem := mem' } := by
  set s := a.host.runtime.heap
  set destW : UInt32 := UInt32.ofNat addr.value
  set mem' : Wasm.Mem := (b.mem.write8 (destW + UInt32.ofNat headerBytes + UInt32.ofNat bSize) val).write32
    (destW + UInt32.ofNat headerAux1Offset) (UInt32.ofNat (bSize + 1))
  have hU : UInt32.size = 4294967296 := rfl
  have hHB : headerBytes = 32 := rfl
  have sv := alloc.store rel
  have hSF := alloc.frontier rel
  have hFacts := MemoryState.PrefixExtension.readLiveHeader_facts s addr hdr hRead
  have hMin : headerBytes ≤ hdr.allocationBytes.toNat := hFacts.2.2.2.1
  have hCurFits : s.heapCursor < UInt32.size := sv.lists.fits
  have hPosLt : addr.value + headerBytes + bSize < s.memory.size := by
    have := hSF.cursorInBounds; omega
  have hWriteByte : s.memory.writeByte (addr.value + headerBytes + bSize) val =
      .ok (s.memory.set (addr.value + headerBytes + bSize) val hPosLt) := by
    unfold LinearMemory.writeByte; rw [dite_eq_left hPosLt]
  let mem1 : LinearMemory := s.memory.set (addr.value + headerBytes + bSize) val hPosLt
  have hMem1Sz : mem1.size = s.memory.size := Array.size_set hPosLt
  have hHdrBound : addr.value + headerBytes ≤ mem1.size := by
    have := hSF.cursorInBounds; omega
  let hdr' : Header := { hdr with aux1 := UInt32.ofNat (bSize + 1) }
  obtain ⟨mem2, hWriteHdr, _⟩ := Header.write_spec mem1 addr hdr' hHdrBound
  have hMem2Sz : mem2.size = s.memory.size :=
    (Header.write_preserves_size mem1 mem2 addr hdr' hHdrBound hWriteHdr).trans hMem1Sz
  have hTEq : t = { s with memory := mem2 } := by
    unfold pushInPlace writeLiveHeader at hPush
    simp only [liftMemory, hRead, hSz, hWriteByte, Bind.bind, Except.bind] at hPush
    have hW : Header.write (s.memory.set (addr.value + headerBytes + bSize) val hPosLt) addr
        { hdr with aux1 := UInt32.ofNat (bSize + 1) } = .ok mem2 := hWriteHdr
    simp only [hW, pure, Except.pure, Except.ok.injEq] at hPush
    exact hPush.symm
  subst hTEq
  have hHdrFacts := writeUInt32s_facts hWriteHdr
  have hDestNat : destW.toNat = addr.value := UInt32.toNat_ofNat_of_lt' (by omega)
  have hValPos : (destW + UInt32.ofNat headerBytes + UInt32.ofNat bSize).toNat =
      addr.value + headerBytes + bSize := by
    have h1 : (destW + UInt32.ofNat headerBytes).toNat = addr.value + headerBytes := by
      rw [UInt32.toNat_add, hDestNat, UInt32.toNat_ofNat_of_lt' (by decide), Nat.mod_eq_of_lt (by omega)]
    rw [UInt32.toNat_add, h1, UInt32.toNat_ofNat_of_lt' (by omega), Nat.mod_eq_of_lt (by omega)]
  have hAux1Pos : (destW + UInt32.ofNat headerAux1Offset).toNat = addr.value + headerAux1Offset := by
    have hAuxOff : headerAux1Offset = 20 := rfl
    rw [UInt32.toNat_add, hDestNat, UInt32.toNat_ofNat_of_lt' (by decide), Nat.mod_eq_of_lt (by omega)]
  obtain ⟨u, hRelU, hMirU⟩ := sv.memory
  have hAbove : start ≤ addr.value := hMirU.above hRead
  have hBaseAddr : heapBase ≤ addr.value := Nat.le_trans alloc.startBase hAbove
  have hRegion : ClosureRegion s addr hdr := ⟨hRead, hExact, hLimit, fun blk hBlk => (hApart blk hBlk).symm⟩
  obtain ⟨hReadU, hExactU⟩ := hRegion.mirrored hMirU
  have hMemFrame : ∀ x, x < addr.value ∨ addr.value + hdr.allocationBytes.toNat ≤ x →
      mem'.bytes x = b.mem.bytes x := by
    intro x hx
    unfold mem'
    rw [write32_bytes_outside _ _ _ (by rw [hAux1Pos]; unfold headerAux1Offset at *; omega)]
    rw [mem_write8_bytes_eq, ite_eq_right (by rw [hValPos]; omega)]
  have hCurU : u.heapCursor = s.heapCursor := hMirU.cursor
  have hPosLtU : addr.value + headerBytes + bSize < u.memory.size := by
    have := hMirU.frontier.cursorInBounds; omega
  let uMem1 : LinearMemory := u.memory.set (addr.value + headerBytes + bSize) val hPosLtU
  have hUMem1Sz : uMem1.size = u.memory.size := Array.size_set hPosLtU
  have hUHdrBound : addr.value + headerBytes ≤ uMem1.size := by
    have := hMirU.frontier.cursorInBounds; omega
  obtain ⟨uMem2, hUWriteHdr, _⟩ := Header.write_spec uMem1 addr hdr' hUHdrBound
  have hUMem2Sz : uMem2.size = u.memory.size :=
    (Header.write_preserves_size uMem1 uMem2 addr hdr' hUHdrBound hUWriteHdr).trans hUMem1Sz
  have hUHdrFacts := writeUInt32s_facts hUWriteHdr
  have hPagesEq : mem'.pages = b.mem.pages := by simp [mem', Wasm.Mem.write32, Wasm.Mem.write8]
  have hRelU' : ResidentMemoryRel { u with memory := uMem2 } mem' := by
    refine ⟨by change uMem2.size = _; rw [hUMem2Sz, hPagesEq]; exact hRelU.size_eq,
      by change uMem2.size ≤ _; rw [hUMem2Sz]; exact hRelU.size_le, ?_⟩
    intro x hx
    have hx2 : x < uMem2.size := hx
    symm
    show uMem2[x]'hx2 = mem'.bytes x
    by_cases hOut : x < addr.value ∨ addr.value + hdr.allocationBytes.toNat ≤ x
    · rw [hMemFrame x hOut]
      have hLtU : x < u.memory.size := by omega
      have h1 := Header.readByte_of_write_eq_ok_other uMem1 uMem2 addr hdr' x hUHdrBound hUWriteHdr (by omega)
      unfold LinearMemory.readByte at h1
      have hLt1 : x < uMem1.size := by omega
      rw [Array.getElem?_eq_getElem hx2, Array.getElem?_eq_getElem hLt1] at h1
      have hNe : addr.value + headerBytes + bSize ≠ x := by omega
      have h2 : uMem1[x]'hLt1 = u.memory[x]'hLtU := Array.getElem_set_ne hPosLtU hLtU hNe
      rw [Except.ok.inj h1, h2]
      exact (hRelU.byte_eq x hLtU).symm
    · by_cases hHdrX : x < addr.value + headerBytes
      · set off := x - addr.value
        have hOffLt : off < headerBytes := by omega
        have hXEq : x = addr.value + 4 * (off / 4) + off % 4 := by omega
        have hj : off / 4 < 8 := by omega
        have hr : off % 4 < 4 := by omega
        have hHdrWord := hUHdrFacts.2.2 (off / 4) (by simp [Header.words, hdr']; exact hj) (off % 4) hr
        rw [← hXEq, Array.getElem?_eq_getElem hx2] at hHdrWord
        have hByteU : uMem2[x]'hx2 = LinearMemory.byte32 hdr'.words[off / 4] (8 * (off % 4)) :=
          Option.some.inj hHdrWord
        rw [hByteU]
        by_cases hAux1 : off / 4 = 5
        · have hWord5 : LinearMemory.byte32 hdr'.words[off / 4] (8 * (off % 4)) =
              LinearMemory.byte32 (UInt32.ofNat (bSize + 1)) (8 * (off % 4)) := by
            congr 1; simp [Header.words, hdr', hAux1]
          refine hWord5.trans ?_
          unfold mem'
          rw [mem_write32_bytes_eq, hAux1Pos]
          have hInAux : addr.value + headerAux1Offset ≤ x ∧ x < addr.value + headerAux1Offset + 4 := by
            unfold headerAux1Offset; omega
          rw [ite_eq_left hInAux]
          have hShift : x - (addr.value + headerAux1Offset) = off % 4 := by
            unfold headerAux1Offset; omega
          rw [hShift]
          exact byte32_eq_leByte32 (UInt32.ofNat (bSize + 1)) hr
        · have hWordSame : LinearMemory.byte32 hdr'.words[off / 4] (8 * (off % 4)) =
              LinearMemory.byte32 hdr.words[off / 4] (8 * (off % 4)) := by
            congr 1
            have hCases : off / 4 = 0 ∨ off / 4 = 1 ∨ off / 4 = 2 ∨ off / 4 = 3 ∨
                off / 4 = 4 ∨ off / 4 = 6 ∨ off / 4 = 7 := by omega
            rcases hCases with h | h | h | h | h | h | h <;> simp [Header.words, Header.flags, hdr', h]
          refine hWordSame.trans ?_
          have hOutAux1 : x < (destW + UInt32.ofNat headerAux1Offset).toNat ∨
              (destW + UInt32.ofNat headerAux1Offset).toNat + 4 ≤ x := by
            rw [hAux1Pos]; unfold headerAux1Offset; omega
          unfold mem'
          rw [write32_bytes_outside _ _ _ hOutAux1, mem_write8_bytes_eq,
            ite_eq_right (by rw [hValPos]; omega)]
          have hLtU : x < u.memory.size := by omega
          rw [hRelU.byte_eq x hLtU]
          have hExactW := hExactU.wordAt (off / 4) hdr.words[off / 4]
            (List.getElem?_eq_getElem (by simp [Header.words]; exact hj))
          have hByteEq := readUInt32_byte_eq hExactW hr
          unfold LinearMemory.readByte at hByteEq
          rw [← hXEq, Array.getElem?_eq_getElem hLtU] at hByteEq
          exact (Except.ok.inj hByteEq).symm
      · have hOutHdr : x < addr.value ∨ addr.value + headerBytes ≤ x := .inr (by omega)
        have h1 := Header.readByte_of_write_eq_ok_other uMem1 uMem2 addr hdr' x hUHdrBound hUWriteHdr hOutHdr
        unfold LinearMemory.readByte at h1
        have hLt1 : x < uMem1.size := by omega
        rw [Array.getElem?_eq_getElem hx2, Array.getElem?_eq_getElem hLt1] at h1
        rw [Except.ok.inj h1]
        have hOutAux1 : x < (destW + UInt32.ofNat headerAux1Offset).toNat ∨
            (destW + UInt32.ofNat headerAux1Offset).toNat + 4 ≤ x := by
          rw [hAux1Pos]; unfold headerAux1Offset at *; omega
        unfold mem'
        rw [write32_bytes_outside _ _ _ hOutAux1, mem_write8_bytes_eq, hValPos]
        by_cases hIsVal : x = addr.value + headerBytes + bSize
        · rw [ite_eq_left hIsVal]
          subst hIsVal
          exact Array.getElem_set_self hPosLtU
        · rw [ite_eq_right hIsVal]
          have hLtU : x < u.memory.size := by omega
          rw [Array.getElem_set_ne hPosLtU hLtU (Ne.symm hIsVal)]
          exact (hRelU.byte_eq x hLtU).symm
  have hFrontS2 : ({ s with memory := mem2 } : MemoryState).FrontierInvariant :=
    ⟨hSF.cursorAligned, by simpa [hMem2Sz] using hSF.cursorInBounds, fun p hp1 hp2 => by
      dsimp only at hp1 hp2
      have hLt0 : p < s.memory.size := by omega
      have h1 := Header.readByte_of_write_eq_ok_other mem1 mem2 addr hdr' p hHdrBound hWriteHdr (by omega)
      unfold LinearMemory.readByte at h1
      have hNe : addr.value + headerBytes + bSize ≠ p := by omega
      simp only [mem1, Array.getElem?_set_ne hPosLt hNe, hMem1Sz] at h1
      rw [Array.getElem?_eq_getElem hp2, Array.getElem?_eq_getElem hLt0] at h1
      rw [Array.getElem?_eq_getElem hp2, Except.ok.inj h1, ← Array.getElem?_eq_getElem hLt0]
      exact hSF.unusedZero p hp1 hLt0⟩
  have hFrontU2 : ({ u with memory := uMem2 } : MemoryState).FrontierInvariant :=
    ⟨hMirU.frontier.cursorAligned, by simpa [hUMem2Sz] using hMirU.frontier.cursorInBounds, fun p hp1 hp2 => by
      dsimp only at hp1 hp2
      have hLt0 : p < u.memory.size := by omega
      have h1 := Header.readByte_of_write_eq_ok_other uMem1 uMem2 addr hdr' p hUHdrBound hUWriteHdr (by omega)
      unfold LinearMemory.readByte at h1
      have hNe : addr.value + headerBytes + bSize ≠ p := by omega
      simp only [uMem1, Array.getElem?_set_ne hPosLtU hNe, hUMem1Sz] at h1
      rw [Array.getElem?_eq_getElem hp2, Array.getElem?_eq_getElem hLt0] at h1
      rw [Array.getElem?_eq_getElem hp2, Except.ok.inj h1, ← Array.getElem?_eq_getElem hLt0]
      exact hMirU.frontier.unusedZero p hp1 hLt0⟩
  have hMirU' : Mirrors start { s with memory := mem2 } { u with memory := uMem2 } := by
    refine ⟨?_, by change mem2.size ≤ uMem2.size; rw [hMem2Sz, hUMem2Sz]; exact hMirU.size,
      hMirU.cursor, hFrontU2, ?_, hMirU.aligned, hMirU.least⟩
    · intro x hOwn hxLt
      change x < mem2.size at hxLt
      have hxLtS : x < s.memory.size := by omega
      have hxLtU : x < u.memory.size := Nat.lt_of_lt_of_le hxLtS hMirU.size
      have hxLtU2 : x < uMem2.size := by omega
      by_cases hOut : x < addr.value ∨ addr.value + hdr.allocationBytes.toNat ≤ x
      · have h1 := Header.readByte_of_write_eq_ok_other mem1 mem2 addr hdr' x hHdrBound hWriteHdr (by omega)
        have h2 := Header.readByte_of_write_eq_ok_other uMem1 uMem2 addr hdr' x hUHdrBound hUWriteHdr (by omega)
        unfold LinearMemory.readByte at h1 h2
        have hNe : addr.value + headerBytes + bSize ≠ x := by omega
        have hLt1 : x < mem1.size := by omega
        have hLt1U : x < uMem1.size := by omega
        simp only [mem1, uMem1, Array.getElem?_set_ne hPosLt hNe, Array.getElem?_set_ne hPosLtU hNe,
          Array.getElem?_eq_getElem hxLt, Array.getElem?_eq_getElem hxLtU2,
          Array.getElem?_eq_getElem hxLtS, Array.getElem?_eq_getElem hxLtU] at h1 h2
        change uMem2[x]? = mem2[x]?
        rw [Array.getElem?_eq_getElem hxLtU2, Array.getElem?_eq_getElem hxLt,
          Except.ok.inj h1, Except.ok.inj h2, ← Array.getElem?_eq_getElem hxLtU,
          ← Array.getElem?_eq_getElem hxLtS]
        exact hMirU.bytes x hOwn hxLtS
      · by_cases hHdrX : x < addr.value + headerBytes
        · set off := x - addr.value
          have hOffLt : off < headerBytes := by omega
          have hXEq : x = addr.value + 4 * (off / 4) + off % 4 := by omega
          have hj : off / 4 < 8 := by omega
          have hr : off % 4 < 4 := by omega
          have hW1 := hHdrFacts.2.2 (off / 4) (by simp [Header.words, hdr']; exact hj) (off % 4) hr
          have hW2 := hUHdrFacts.2.2 (off / 4) (by simp [Header.words, hdr']; exact hj) (off % 4) hr
          rw [← hXEq] at hW1 hW2
          change uMem2[x]? = mem2[x]?
          rw [hW1, hW2]
        · have h1 := Header.readByte_of_write_eq_ok_other mem1 mem2 addr hdr' x hHdrBound hWriteHdr (.inr (by omega))
          have h2 := Header.readByte_of_write_eq_ok_other uMem1 uMem2 addr hdr' x hUHdrBound hUWriteHdr (.inr (by omega))
          unfold LinearMemory.readByte at h1 h2
          by_cases hIsVal : x = addr.value + headerBytes + bSize
          · subst hIsVal
            simp only [mem1, uMem1, Array.getElem?_set_self hPosLt, Array.getElem?_set_self hPosLtU,
              Array.getElem?_eq_getElem hxLt, Array.getElem?_eq_getElem hxLtU2] at h1 h2
            change uMem2[_]? = mem2[_]?
            rw [Array.getElem?_eq_getElem hxLtU2, Array.getElem?_eq_getElem hxLt,
              Except.ok.inj h1, Except.ok.inj h2]
          · have hNe : addr.value + headerBytes + bSize ≠ x := Ne.symm hIsVal
            simp only [mem1, uMem1, Array.getElem?_set_ne hPosLt hNe, Array.getElem?_set_ne hPosLtU hNe,
              Array.getElem?_eq_getElem hxLt, Array.getElem?_eq_getElem hxLtU2,
              Array.getElem?_eq_getElem hxLtS, Array.getElem?_eq_getElem hxLtU] at h1 h2
            change uMem2[x]? = mem2[x]?
            rw [Array.getElem?_eq_getElem hxLtU2, Array.getElem?_eq_getElem hxLt,
              Except.ok.inj h1, Except.ok.inj h2, ← Array.getElem?_eq_getElem hxLtU,
              ← Array.getElem?_eq_getElem hxLtS]
            exact hMirU.bytes x hOwn hxLtS
    · intro x hxLow v hv
      change mem2[x]? = some v at hv
      have hLt2 : x < mem2.size := (Array.getElem?_eq_some_iff.mp hv).1
      have hLt0 : x < s.memory.size := by omega
      have h1 := Header.readByte_of_write_eq_ok_other mem1 mem2 addr hdr' x hHdrBound hWriteHdr (.inl (by omega))
      unfold LinearMemory.readByte at h1
      have hNe : addr.value + headerBytes + bSize ≠ x := by omega
      simp only [mem1, Array.getElem?_set_ne hPosLt hNe, hv, Array.getElem?_eq_getElem hLt0] at h1
      exact hMirU.low x hxLow v (by rw [Array.getElem?_eq_getElem hLt0, ← Except.ok.inj h1])
  have hLists' : FreeLists mem' s.heapCursor s.released := by
    refine free_lists_frame sv.lists (Nat.le_refl _) sv.lists.fits ?_
    intro x hx
    have hOut : x < addr.value ∨ addr.value + hdr.allocationBytes.toNat ≤ x := by
      rcases hx with hBelow | ⟨blk, hBlkMem, hLo, hHi⟩
      · left; omega
      · have hAp := hApart blk hBlkMem
        have hBlkLe := sv.lists.least blk hBlkMem
        change blk.address.value + blk.bytes ≤ addr.value ∨
          addr.value + hdr.allocationBytes.toNat ≤ blk.address.value at hAp
        rcases hAp with hL | hR
        · left; omega
        · right; omega
    exact hMemFrame x hOut
  have hView' : StoreView start g (setHeap (clearFailure a) { s with memory := mem2 } s.released)
      { b with mem := mem' } :=
    ⟨⟨{ u with memory := uMem2 }, hRelU', hMirU'⟩, hLists', sv.frontier⟩
  have hZero' : ZeroTail { b with mem := mem' } := by
    intro x hx1
    change mem'.pages * wasmPageBytes ≤ x at hx1
    rw [hPagesEq] at hx1
    have hAboveEnd : addr.value + hdr.allocationBytes.toNat ≤ x := by
      have hSzU : u.memory.size = b.mem.pages * wasmPageBytes := hRelU.size_eq
      have hCurIn : s.heapCursor ≤ b.mem.pages * wasmPageBytes := by
        rw [← hSzU, ← hCurU]; exact hMirU.frontier.cursorInBounds
      omega
    change mem'.bytes x = 0
    rw [hMemFrame x (.inr hAboveEnd)]
    exact alloc.zeroTail rel x hx1
  have hCap' : ({ b with mem := mem' } : Store Unit).mem.pages ≤
      ({ b with mem := mem' } : Store Unit).memoryCap n 0 := by
    change mem'.pages ≤ _
    rw [hPagesEq]
    exact alloc.cap rel
  exact alloc.keep rel hView' (alloc.startLe rel) (alloc.releasedAbove rel) hFrontS2
    (by simpa [hMem2Sz] using alloc.pageAlign rel) hZero'
    hCap' rfl rfl (fun _ _ => rfl)
    (fun x _ hxHi => hMemFrame x (.inl (by omega)))

/-! ## 5. `releaseConsumedTrusted` runs and preserves `R` (all 4 refcount cases) -/

/-- Execute `releaseConsumedTrusted` on a live resident `ByteArray` `addr` whose host
`releaseByteArray` succeeds with `t2`, covering persistent, sticky/frozen, shared
decrement, and unique free+recycle, and preserving `R` via `Allocating.keep`. -/
theorem releaseByteArray_runs_and_keeps_rel {V : Type} {sm : Fir.Wasm.Module} {n : Wasm.Module}
    {R : Store Host → Store Unit → Prop} {view : Store Unit → V}
    {full : Store Unit → Prop} {ends : Store Host → Prop}
    {start g relIdx recIdx : Nat} {gRel : Wasm.Function}
    {a : Store Host} {b : Store Unit}
    {addr : Word32} {hdr : Header} {t2 : MemoryState}
    (alloc : Allocating n R view full ends start g)
    (rel : R a b)
    (closed : n.imports = [])
    (recycler : ClosureRecycler sm n g)
    (hRecCall : FirTalos.callIndex? sm (.declaration recycleName) = some recIdx)
    (hRelAdapt : FirTalos.function sm releaseConsumedTrusted = .ok gRel)
    (hRelFound : n.funcs[relIdx]? = some gRel)
    (hRead : a.host.runtime.heap.readLiveHeader addr = .ok hdr)
    (hExact : hdr.ExactWords a.host.runtime.heap.memory addr)
    (hKind : hdr.kind = .byteArray)
    (hLimit : addr.value + hdr.allocationBytes.toNat ≤ a.host.runtime.heap.heapCursor)
    (hApart : ∀ blk ∈ a.host.runtime.heap.released, Apart blk ⟨addr, hdr.allocationBytes.toNat⟩)
    (hRelOk : releaseByteArray a.host.runtime.heap addr = .ok t2) :
    ∃ b3 : Store Unit,
      Wasm.TerminatesWith {} n relIdx b [.i32 (UInt32.ofNat addr.value)]
        (fun st' vs => st' = b3 ∧ vs = []) ∧
      R (setHeap (clearFailure a) t2 t2.released) b3 := by
  set s := a.host.runtime.heap
  set addrW : UInt32 := UInt32.ofNat addr.value
  have hU : UInt32.size = 4294967296 := rfl
  have hHB : headerBytes = 32 := rfl
  have sv := alloc.store rel
  have hSF := alloc.frontier rel
  have hFacts := MemoryState.PrefixExtension.readLiveHeader_facts s addr hdr hRead
  have hHeapClass : addr.classify = .heap := hFacts.1
  have hMin : headerBytes ≤ hdr.allocationBytes.toNat := hFacts.2.2.2.1
  have hCurFits : s.heapCursor < UInt32.size := sv.lists.fits
  obtain ⟨u, hRelU, hMirU⟩ := sv.memory
  have hCurU : u.heapCursor = s.heapCursor := hMirU.cursor
  have hAbove : start ≤ addr.value := hMirU.above hRead
  have hBaseAddr : heapBase ≤ addr.value := Nat.le_trans alloc.startBase hAbove
  have hAddrNat : addrW.toNat = addr.value := UInt32.toNat_ofNat_of_lt' (by omega)
  have hRegion : ClosureRegion s addr hdr := ⟨hRead, hExact, hLimit, fun blk hBlk => (hApart blk hBlk).symm⟩
  obtain ⟨hReadU, hExactU⟩ := hRegion.mirrored hMirU
  have hHdrBoundU : addr.value + headerBytes ≤ u.memory.size := by
    have := hMirU.frontier.cursorInBounds; omega
  have hInHdr : addrW.toNat + headerBytes ≤ b.mem.pages * wasmPageBytes := by
    rw [hAddrNat, ← hRelU.size_eq]; exact hHdrBoundU
  have hFlagsWord : b.mem.read32 (addrW + UInt32.ofNat headerFlagsOffset) = hdr.flags := by
    have hW := (residentHeaderWord hRelU hExactU hHdrBoundU (index := 1) (word := hdr.flags) (by simp [Header.words])).2
    have hOff : UInt32.ofNat addr.value + UInt32.ofNat (4 * 1) = addrW + UInt32.ofNat headerFlagsOffset := rfl
    rw [hOff] at hW; exact hW
  have hRcWord : b.mem.read32 (addrW + UInt32.ofNat headerRefCountOffset) = hdr.refCount := by
    have hW := (residentHeaderWord hRelU hExactU hHdrBoundU (index := 2) (word := hdr.refCount) (by simp [Header.words])).2
    have hOff : UInt32.ofNat addr.value + UInt32.ofNat (4 * 2) = addrW + UInt32.ofNat headerRefCountOffset := rfl
    rw [hOff] at hW; exact hW
  have hOwnedNil : readOwnedReferences s addr hdr #[] = .ok [] := by
    unfold readOwnedReferences; rw [hKind]
  have hNotProm : hdr.isPromotedTag = false := by
    unfold Header.isPromotedTag; rw [hKind]; rfl
  have hSetSame : setHeap (clearFailure a) s s.released = clearFailure a := by
    cases a with
    | mk _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ host =>
      cases host with
      | mk rt f e =>
        cases rt with
        | mk heap world trace => rfl
  by_cases hPers : hdr.persistent = true
  · -- Case 1: persistent
    have hPersMask : persistentFlag &&& hdr.flags = persistentFlag := by
      simp [Header.flags, hPers, hFacts.2.2.1]; decide
    have hNoChange : t2 = s := by
      unfold releaseByteArray releaseOnce releaseFuel decrementReferenceOnceFuel at hRelOk
      simp only [hHeapClass, hRead, hNotProm, hPers, Bool.true_or, Bool.or_true, ↓reduceIte,
        liftMemory, Bind.bind, Except.bind, pure, Except.pure, Except.map] at hRelOk
      exact (Except.ok.inj hRelOk).symm
    have hRun := releaseConsumed_persistent_runs (tail := []) closed hRecCall hRelAdapt hRelFound
      (by unfold headerFlagsOffset at *; omega) hFlagsWord hPersMask
    refine ⟨b, hRun, ?_⟩
    rw [hNoChange, hSetSame]; exact alloc.clear rel
  · have hPersF : hdr.persistent = false := Bool.eq_false_iff.mpr hPers
    have hNotPersMask : persistentFlag &&& hdr.flags ≠ persistentFlag := by
      simp [Header.flags, hPersF, hFacts.2.2.1]; decide
    by_cases hFroz : hdr.isFrozen = true
    · -- Case 2: sticky / frozen
      have hSticky : stickyRefCountThresholdU32.toNat < hdr.refCount.toNat := by
        unfold Header.isFrozen at hFroz
        exact decide_eq_true_eq.mp hFroz
      have hNoChange : t2 = s := by
        unfold releaseByteArray releaseOnce releaseFuel decrementReferenceOnceFuel at hRelOk
        simp only [hHeapClass, hRead, hNotProm, hPersF, hFroz, Bool.or_true, ↓reduceIte,
          liftMemory, Bind.bind, Except.bind, pure, Except.pure, Except.map] at hRelOk
        exact (Except.ok.inj hRelOk).symm
      have hRun := releaseConsumed_sticky_runs (tail := []) closed hRecCall hRelAdapt hRelFound
        hInHdr hFlagsWord hNotPersMask hRcWord hSticky
      refine ⟨b, hRun, ?_⟩
      rw [hNoChange, hSetSame]; exact alloc.clear rel
    · have hFrozF : hdr.isFrozen = false := Bool.eq_false_iff.mpr hFroz
      have hNotSticky : hdr.refCount.toNat ≤ stickyRefCountThresholdU32.toNat := by
        unfold Header.isFrozen at hFrozF
        have := of_decide_eq_false hFrozF
        change ¬ (stickyRefCountThresholdU32.toNat < hdr.refCount.toNat) at this
        omega
      by_cases hRc1 : hdr.refCount = 1
      · -- Case 3: unique (`rc = 1`): mark dead + recycle!
        have hRelRun : ∃ deadState, writeLiveHeader s addr hdr.forRelease = .ok deadState ∧
            t2 = { deadState with released := ReleasedBlockIndex.free s.released addr hdr } := by
          unfold releaseByteArray releaseOnce releaseFuel at hRelOk
          simp only [hHeapClass, hRead, hNotProm, hPersF, hFrozF, hRc1, Bool.false_or,
            bne_self_eq_false, Bool.false_eq_true, ↓reduceIte, hOwnedNil,
            Bind.bind, Except.bind] at hRelOk
          cases hWr : writeLiveHeader s addr hdr.forRelease with
          | error _ => rw [hWr] at hRelOk; cases hRelOk
          | ok dead =>
            rw [hWr] at hRelOk
            simp only [List.foldlM_nil, pure, Except.pure, Except.map] at hRelOk
            exact ⟨dead, rfl, (Except.ok.inj hRelOk).symm⟩
        obtain ⟨dead, hWroteDead, hT2Eq⟩ := hRelRun
        obtain ⟨svDead, hDeadBlock⟩ := ClosureRegion.markDead sv alloc.startBase hRegion hWroteDead
        have hDeadFields := FirTalos.Linking.headerWrite_fields hWroteDead
        have hApartDead : ∀ x ∈ s.released, Apart ⟨addr, hdr.allocationBytes.toNat⟩ x :=
          fun x hx => (hApart x hx).symm
        have hHereDead : AtFrontier { b with mem := releaseHeaderMemory b.mem addrW } g s.heapCursor := by
          have h := atFrontier_of_storeView svDead
            (by show heapBase ≤ dead.heapCursor; rw [hDeadFields.1]; exact Nat.le_trans alloc.startBase (alloc.startLe rel))
          simpa [setHeap, replaceHeap, clearFailure, hDeadFields.1] using h
        have hRecRun := recycleRun closed recycler hRecCall hHereDead
          (by simpa [setHeap, replaceHeap, clearFailure, hDeadFields.1, hDeadFields.2] using svDead.lists)
          (by simpa [hDeadFields.1] using hDeadBlock)
          hApartDead
        have hRcWord1 : b.mem.read32 (addrW + UInt32.ofNat headerRefCountOffset) = 1 := by
          rw [hRcWord, hRc1]
        have hFreeEq : writeFreedHeader32 b.mem addrW = releaseHeaderMemory b.mem addrW := rfl
        have hRelConsumedRun := releaseConsumed_unique_runs (tail := []) closed hRecCall hRelAdapt
          hRelFound hInHdr hFlagsWord hNotPersMask hRcWord1 (by rw [hFreeEq]; exact hRecRun)
        let memFinal : Wasm.Mem := recycled (releaseHeaderMemory b.mem addrW) ⟨addr, hdr.allocationBytes.toNat⟩
        have hViewPush := svDead.push (w := addr) (hdr := hdr)
          (by show DeadBlock _ dead.heapCursor _; rw [hDeadFields.1]; exact hDeadBlock)
          alloc.startBase (by show ∀ x ∈ dead.released, _; rw [hDeadFields.2]; exact hApartDead)
        have hViewFinal : StoreView start g
            (setHeap (clearFailure a) t2 t2.released) { b with mem := memFinal } := by
          rw [hT2Eq]
          simpa [setHeap, replaceHeap, clearFailure, hDeadFields.2, memFinal] using hViewPush
        have hDeadFront : ({ t2 with released := t2.released } : MemoryState).FrontierInvariant := by
          rw [hT2Eq]
          obtain ⟨deadMem, hW, hDeadEq⟩ : ∃ m, Header.write s.memory addr hdr.forRelease = .ok m ∧
              dead = { s with memory := m } := by
            unfold writeLiveHeader at hWroteDead
            cases hW : Header.write s.memory addr hdr.forRelease with
            | error _ => rw [hW] at hWroteDead; cases hWroteDead
            | ok m => rw [hW] at hWroteDead; simp [liftMemory] at hWroteDead; exact ⟨m, rfl, hWroteDead.symm⟩
          have hHdrB : addr.value + headerBytes ≤ s.memory.size := by
            have := hSF.cursorInBounds; omega
          have hMSz := Header.write_preserves_size s.memory deadMem addr hdr.forRelease hHdrB hW
          rw [hDeadEq]
          refine ⟨hSF.cursorAligned, by simpa [hMSz] using hSF.cursorInBounds, fun p hp1 hp2 => by
            dsimp only at hp1 hp2
            have hLt0 : p < s.memory.size := by omega
            have h1 := Header.readByte_of_write_eq_ok_other s.memory deadMem addr hdr.forRelease p hHdrB hW (by omega)
            unfold LinearMemory.readByte at h1
            rw [Array.getElem?_eq_getElem hp2, Array.getElem?_eq_getElem hLt0] at h1
            rw [Array.getElem?_eq_getElem hp2, Except.ok.inj h1, ← Array.getElem?_eq_getElem hLt0]
            exact hSF.unusedZero p hp1 hLt0⟩
        have hDeadMemSz : t2.memory.size = s.memory.size := by
          rw [hT2Eq]
          unfold writeLiveHeader at hWroteDead
          cases hW : Header.write s.memory addr hdr.forRelease with
          | error _ => rw [hW] at hWroteDead; cases hWroteDead
          | ok m =>
            rw [hW] at hWroteDead; simp [liftMemory] at hWroteDead; subst hWroteDead
            exact Header.write_preserves_size s.memory m addr hdr.forRelease (by have := hSF.cursorInBounds; omega) hW
        have hRestAbove : ∀ blk ∈ t2.released, start ≤ blk.address.value := by
          intro blk hBlk
          rw [hT2Eq] at hBlk
          change blk ∈ ReleasedBlockIndex.free s.released addr hdr at hBlk
          unfold ReleasedBlockIndex.free at hBlk
          split at hBlk
          · simp only [List.mem_cons] at hBlk
            rcases hBlk with rfl | hOld
            · exact hAbove
            · exact alloc.releasedAbove rel blk hOld
          · exact alloc.releasedAbove rel blk hBlk
        have hRoomU : addr.value + hdr.allocationBytes.toNat ≤ b.mem.pages * wasmPageBytes := by
          rw [← hRelU.size_eq]; have := hMirU.frontier.cursorInBounds; omega
        have hFitsBlock : addr.value + hdr.allocationBytes.toNat < UInt32.size := by omega
        have hKeeps1 := keeps_releaseHeader (held := []) hMin hFitsBlock (by simp) hAbove hRoomU
        have hRelPages : (releaseHeaderMemory b.mem addrW).pages = b.mem.pages := rfl
        have hKeeps2 := keeps_recycled (mem := releaseHeaderMemory b.mem addrW) (held := [])
          (by simpa [hDeadFields.1] using hDeadBlock)
          hCurFits (by simp) (by simp) hAbove (by rw [hRelPages]; exact hRoomU)
        have hMemPages : memFinal.pages = b.mem.pages := by
          unfold memFinal recycled releaseHeaderMemory
          split <;> rfl
        have hReport : ∀ x, heapBase ≤ x → x < start → memFinal.bytes x = b.mem.bytes x := by
          intro x hxLo hxHi
          exact (hKeeps2.other x hxLo (.inl hxHi)).trans (hKeeps1.other x hxLo (.inl hxHi))
        have hZeroFinal : ZeroTail { b with mem := memFinal } := by
          intro x hx1
          change memFinal.pages * wasmPageBytes ≤ x at hx1
          rw [hMemPages] at hx1
          have hxBase : heapBase ≤ x := by
            have hP := alloc.startLe rel
            have hB := alloc.startBase
            have hCurB := hMirU.frontier.cursorInBounds
            rw [hMirU.cursor, hRelU.size_eq] at hCurB
            omega
          have h1 := hKeeps2.other x hxBase (.inr (by rw [hRelPages]; exact hx1))
          have h2 := hKeeps1.other x hxBase (.inr hx1)
          change memFinal.bytes x = 0
          rw [show memFinal = recycled (releaseHeaderMemory b.mem addrW) ⟨addr, hdr.allocationBytes.toNat⟩ from rfl, h1, h2]
          exact alloc.zeroTail rel x hx1
        refine ⟨{ b with mem := memFinal }, hRelConsumedRun, ?_⟩
        exact alloc.keep rel hViewFinal (by rw [hT2Eq, hDeadFields.1]; exact alloc.startLe rel)
          hRestAbove hDeadFront (by rw [hDeadMemSz]; exact alloc.pageAlign rel) hZeroFinal
          (by simpa [hMemPages, Wasm.Store.memoryCap] using alloc.cap rel) rfl rfl (fun _ _ => rfl) hReport
      · -- Case 4: shared (`1 < rc ≤ stickyRefCountThresholdU32`)
        have hRcGt1 : 1 < hdr.refCount.toNat := by
          by_contra hLe
          have h0or1 : hdr.refCount = 0 ∨ hdr.refCount = 1 := by
            have : hdr.refCount.toNat = 0 ∨ hdr.refCount.toNat = 1 := by omega
            rcases this with h | h <;> [left; right] <;> exact UInt32.toNat_inj.mp h
          rcases h0or1 with h0 | h1
          · unfold releaseByteArray releaseOnce releaseFuel decrementReferenceOnceFuel at hRelOk
            simp only [hHeapClass, hRead, hNotProm, hPersF, hFrozF, h0, Bool.false_or,
              show ((0 : UInt32) != 1) = true by decide, Bool.or_true, ↓reduceIte,
              liftMemory, Bind.bind, Except.bind, Except.map] at hRelOk
            simp at hRelOk
          · exact hRc1 h1
        have hRcNe0 : hdr.refCount ≠ 0 := by
          intro h0; rw [h0] at hRcGt1; simp at hRcGt1
        let hdr' : Header := { hdr with refCount := hdr.refCount - 1 }
        have hHdrBound : addr.value + headerBytes ≤ s.memory.size := by
          have := hSF.cursorInBounds; omega
        obtain ⟨mem2, hWriteHdr, _⟩ := Header.write_spec s.memory addr hdr' hHdrBound
        have hMem2Sz : mem2.size = s.memory.size :=
          Header.write_preserves_size s.memory mem2 addr hdr' hHdrBound hWriteHdr
        have hT2Eq : t2 = { s with memory := mem2 } := by
          have hRcLtU : hdr.refCount.toNat < UInt32.size := hdr.refCount.toBitVec.isLt
          have hRcSub : UInt32.ofNat (hdr.refCount.toNat - 1) = hdr.refCount - 1 := by
            apply UInt32.toNat_inj.mp
            rw [UInt32.toNat_ofNat_of_lt' (by omega),
              UInt32.toNat_sub_of_le hdr.refCount 1 (show (1 : UInt32) ≤ hdr.refCount from Nat.le_of_lt hRcGt1),
              show (1 : UInt32).toNat = 1 by decide]
          have hHdr'Eq : { hdr with persistent := false, refCount := UInt32.ofNat (hdr.refCount.toNat - 1) } = hdr' := by
            dsimp only [hdr']
            cases hdr with
            | mk k p l rc ab a0 a1 a2 a3 =>
              dsimp only at hPersF
              subst hPersF
              rw [hRcSub]
          unfold releaseByteArray releaseOnce releaseFuel decrementReferenceOnceFuel at hRelOk
          simp only [hHeapClass, hRead, hNotProm, hPersF, hFrozF, Bool.false_or,
            show (hdr.refCount != 1) = true from bne_iff_ne.mpr hRc1, Bool.or_true, ↓reduceIte,
            show (hdr.refCount == 0) = false from beq_false_of_ne hRcNe0,
            Bool.false_eq_true, ↓reduceIte, hRcGt1, writeLiveHeader, liftMemory,
            Bind.bind, Except.bind, pure, Except.pure, Except.map] at hRelOk
          rw [hHdr'Eq, hWriteHdr] at hRelOk
          exact (Except.ok.inj hRelOk).symm
        let mem' : Wasm.Mem := b.mem.write32 (addrW + UInt32.ofNat headerRefCountOffset) (hdr.refCount - 1)
        have hRun := releaseConsumed_shared_runs (tail := []) closed hRecCall hRelAdapt hRelFound
          hInHdr hFlagsWord hNotPersMask hRcWord hRcGt1 hNotSticky
        have hHdrFacts := writeUInt32s_facts hWriteHdr
        have hRcPos : (addrW + UInt32.ofNat headerRefCountOffset).toNat = addr.value + headerRefCountOffset := by
          have hRcOff : headerRefCountOffset = 8 := rfl
          rw [UInt32.toNat_add, hAddrNat, UInt32.toNat_ofNat_of_lt' (by decide), Nat.mod_eq_of_lt (by omega)]
        have hMemFrame : ∀ x, x < addr.value ∨ addr.value + headerBytes ≤ x →
            mem'.bytes x = b.mem.bytes x := fun x hx =>
          write32_bytes_outside b.mem _ _ (by rw [hRcPos]; unfold headerRefCountOffset at *; omega)
        obtain ⟨uMem2, hUWriteHdr, _⟩ := Header.write_spec u.memory addr hdr' hHdrBoundU
        have hUMem2Sz : uMem2.size = u.memory.size :=
          Header.write_preserves_size u.memory uMem2 addr hdr' hHdrBoundU hUWriteHdr
        have hUHdrFacts := writeUInt32s_facts hUWriteHdr
        have hPagesEq : mem'.pages = b.mem.pages := by simp [mem', Wasm.Mem.write32]
        have hRelU' : ResidentMemoryRel { u with memory := uMem2 } mem' := by
          refine ⟨by change uMem2.size = _; rw [hUMem2Sz, hPagesEq]; exact hRelU.size_eq,
            by change uMem2.size ≤ _; rw [hUMem2Sz]; exact hRelU.size_le, ?_⟩
          intro x hx
          have hx2 : x < uMem2.size := hx
          symm
          show uMem2[x]'hx2 = mem'.bytes x
          by_cases hOut : x < addr.value ∨ addr.value + headerBytes ≤ x
          · rw [hMemFrame x hOut]
            have hLtU : x < u.memory.size := by omega
            have h1 := Header.readByte_of_write_eq_ok_other u.memory uMem2 addr hdr' x hHdrBoundU hUWriteHdr hOut
            unfold LinearMemory.readByte at h1
            rw [Array.getElem?_eq_getElem hx2, Array.getElem?_eq_getElem hLtU] at h1
            rw [Except.ok.inj h1]
            exact (hRelU.byte_eq x hLtU).symm
          · set off := x - addr.value
            have hOffLt : off < headerBytes := by omega
            have hXEq : x = addr.value + 4 * (off / 4) + off % 4 := by omega
            have hj : off / 4 < 8 := by omega
            have hr : off % 4 < 4 := by omega
            have hHdrWord := hUHdrFacts.2.2 (off / 4) (by simp [Header.words, hdr']; exact hj) (off % 4) hr
            rw [← hXEq, Array.getElem?_eq_getElem hx2] at hHdrWord
            rw [Option.some.inj hHdrWord]
            by_cases hIsRc : off / 4 = 2
            · have hWord2 : LinearMemory.byte32 hdr'.words[off / 4] (8 * (off % 4)) =
                  LinearMemory.byte32 (hdr.refCount - 1) (8 * (off % 4)) := by
                congr 1; simp [Header.words, hdr', hIsRc]
              refine hWord2.trans ?_
              unfold mem'
              rw [mem_write32_bytes_eq, hRcPos]
              have hInRc : addr.value + headerRefCountOffset ≤ x ∧ x < addr.value + headerRefCountOffset + 4 := by
                unfold headerRefCountOffset; omega
              rw [ite_eq_left hInRc]
              have hShift : x - (addr.value + headerRefCountOffset) = off % 4 := by
                unfold headerRefCountOffset; omega
              rw [hShift]
              exact byte32_eq_leByte32 (hdr.refCount - 1) hr
            · have hWordSame : LinearMemory.byte32 hdr'.words[off / 4] (8 * (off % 4)) =
                  LinearMemory.byte32 hdr.words[off / 4] (8 * (off % 4)) := by
                congr 1
                have hCases : off / 4 = 0 ∨ off / 4 = 1 ∨ off / 4 = 3 ∨ off / 4 = 4 ∨
                    off / 4 = 5 ∨ off / 4 = 6 ∨ off / 4 = 7 := by omega
                rcases hCases with h | h | h | h | h | h | h <;> simp [Header.words, Header.flags, hdr', h]
              refine hWordSame.trans ?_
              unfold mem'
              rw [write32_bytes_outside b.mem _ _ (by rw [hRcPos]; unfold headerRefCountOffset; omega)]
              have hLtU : x < u.memory.size := by omega
              rw [hRelU.byte_eq x hLtU]
              have hExactW := hExactU.wordAt (off / 4) hdr.words[off / 4]
                (List.getElem?_eq_getElem (by simp [Header.words]; exact hj))
              have hByteEq := readUInt32_byte_eq hExactW hr
              unfold LinearMemory.readByte at hByteEq
              rw [← hXEq, Array.getElem?_eq_getElem hLtU] at hByteEq
              exact (Except.ok.inj hByteEq).symm
        have hFrontS2 : ({ s with memory := mem2 } : MemoryState).FrontierInvariant :=
          ⟨hSF.cursorAligned, by simpa [hMem2Sz] using hSF.cursorInBounds, fun p hp1 hp2 => by
            dsimp only at hp1 hp2
            have hLt0 : p < s.memory.size := by omega
            have h1 := Header.readByte_of_write_eq_ok_other s.memory mem2 addr hdr' p hHdrBound hWriteHdr (by omega)
            unfold LinearMemory.readByte at h1
            rw [Array.getElem?_eq_getElem hp2, Array.getElem?_eq_getElem hLt0] at h1
            rw [Array.getElem?_eq_getElem hp2, Except.ok.inj h1, ← Array.getElem?_eq_getElem hLt0]
            exact hSF.unusedZero p hp1 hLt0⟩
        have hFrontU2 : ({ u with memory := uMem2 } : MemoryState).FrontierInvariant :=
          ⟨hMirU.frontier.cursorAligned, by simpa [hUMem2Sz] using hMirU.frontier.cursorInBounds, fun p hp1 hp2 => by
            dsimp only at hp1 hp2
            have hLt0 : p < u.memory.size := by omega
            have h1 := Header.readByte_of_write_eq_ok_other u.memory uMem2 addr hdr' p hHdrBoundU hUWriteHdr (by omega)
            unfold LinearMemory.readByte at h1
            rw [Array.getElem?_eq_getElem hp2, Array.getElem?_eq_getElem hLt0] at h1
            rw [Array.getElem?_eq_getElem hp2, Except.ok.inj h1, ← Array.getElem?_eq_getElem hLt0]
            exact hMirU.frontier.unusedZero p hp1 hLt0⟩
        have hMirU' : Mirrors start { s with memory := mem2 } { u with memory := uMem2 } := by
          refine ⟨?_, by change mem2.size ≤ uMem2.size; rw [hMem2Sz, hUMem2Sz]; exact hMirU.size,
            hMirU.cursor, hFrontU2, ?_, hMirU.aligned, hMirU.least⟩
          · intro x hOwn hxLt
            change x < mem2.size at hxLt
            have hxLtS : x < s.memory.size := by omega
            have hxLtU : x < u.memory.size := Nat.lt_of_lt_of_le hxLtS hMirU.size
            have hxLtU2 : x < uMem2.size := by omega
            by_cases hOut : x < addr.value ∨ addr.value + headerBytes ≤ x
            · have h1 := Header.readByte_of_write_eq_ok_other s.memory mem2 addr hdr' x hHdrBound hWriteHdr hOut
              have h2 := Header.readByte_of_write_eq_ok_other u.memory uMem2 addr hdr' x hHdrBoundU hUWriteHdr hOut
              unfold LinearMemory.readByte at h1 h2
              rw [Array.getElem?_eq_getElem hxLt, Array.getElem?_eq_getElem hxLtS] at h1
              rw [Array.getElem?_eq_getElem hxLtU2, Array.getElem?_eq_getElem hxLtU] at h2
              change uMem2[x]? = mem2[x]?
              rw [Array.getElem?_eq_getElem hxLtU2, Array.getElem?_eq_getElem hxLt,
                Except.ok.inj h1, Except.ok.inj h2, ← Array.getElem?_eq_getElem hxLtU,
                ← Array.getElem?_eq_getElem hxLtS]
              exact hMirU.bytes x hOwn hxLtS
            · set off := x - addr.value
              have hOffLt : off < headerBytes := by omega
              have hXEq : x = addr.value + 4 * (off / 4) + off % 4 := by omega
              have hj : off / 4 < 8 := by omega
              have hr : off % 4 < 4 := by omega
              have hW1 := hHdrFacts.2.2 (off / 4) (by simp [Header.words, hdr']; exact hj) (off % 4) hr
              have hW2 := hUHdrFacts.2.2 (off / 4) (by simp [Header.words, hdr']; exact hj) (off % 4) hr
              rw [← hXEq] at hW1 hW2
              change uMem2[x]? = mem2[x]?
              rw [hW1, hW2]
          · intro x hxLow v hv
            change mem2[x]? = some v at hv
            have hLt2 : x < mem2.size := (Array.getElem?_eq_some_iff.mp hv).1
            have hLt0 : x < s.memory.size := by omega
            have h1 := Header.readByte_of_write_eq_ok_other s.memory mem2 addr hdr' x hHdrBound hWriteHdr (.inl (by omega))
            unfold LinearMemory.readByte at h1
            rw [hv, Array.getElem?_eq_getElem hLt0] at h1
            exact hMirU.low x hxLow v (by rw [Array.getElem?_eq_getElem hLt0, ← Except.ok.inj h1])
        have hLists' : FreeLists mem' s.heapCursor s.released := by
          refine free_lists_frame sv.lists (Nat.le_refl _) sv.lists.fits ?_
          intro x hx
          have hOut : x < addr.value ∨ addr.value + headerBytes ≤ x := by
            rcases hx with hBelow | ⟨blk, hBlkMem, hLo, hHi⟩
            · left; omega
            · have hAp := hApart blk hBlkMem
              have hBlkLe := sv.lists.least blk hBlkMem
              change blk.address.value + blk.bytes ≤ addr.value ∨
                addr.value + hdr.allocationBytes.toNat ≤ blk.address.value at hAp
              rcases hAp with hL | hR
              · left; omega
              · right; omega
          exact hMemFrame x hOut
        have hView' : StoreView start g (setHeap (clearFailure a) { s with memory := mem2 } s.released)
            { b with mem := mem' } := ⟨⟨{ u with memory := uMem2 }, hRelU', hMirU'⟩, hLists', sv.frontier⟩
        have hZero' : ZeroTail { b with mem := mem' } := by
          intro x hx1
          change mem'.pages * wasmPageBytes ≤ x at hx1
          rw [hPagesEq] at hx1
          have hAboveEnd : addr.value + headerBytes ≤ x := by
            have hSzU : u.memory.size = b.mem.pages * wasmPageBytes := hRelU.size_eq
            have hCurIn : s.heapCursor ≤ b.mem.pages * wasmPageBytes := by
              rw [← hSzU, ← hCurU]; exact hMirU.frontier.cursorInBounds
            omega
          change mem'.bytes x = 0
          rw [hMemFrame x (.inr hAboveEnd)]
          exact alloc.zeroTail rel x hx1
        have hCap' : ({ b with mem := mem' } : Store Unit).mem.pages ≤
            ({ b with mem := mem' } : Store Unit).memoryCap n 0 := by
          change mem'.pages ≤ _
          rw [hPagesEq]
          exact alloc.cap rel
        refine ⟨{ b with mem := mem' }, hRun, ?_⟩
        rw [hT2Eq]
        exact alloc.keep rel hView' (alloc.startLe rel) (alloc.releasedAbove rel) hFrontS2
          (by simpa [hMem2Sz] using alloc.pageAlign rel) hZero'
          hCap' rfl rfl (fun _ _ => rfl)
          (fun x _ hxHi => hMemFrame x (.inl (by omega)))

end FirTalos.Binary.ByteArrayPushFrame
