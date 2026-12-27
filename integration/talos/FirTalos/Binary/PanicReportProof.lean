import FirTalos.ResidentArrayBang
import FirTalos.Binary.BinaryModel
import Batteries.Tactic.OpenPrivate

set_option autoImplicit false

/-!
# Tier 3 binary panic-report proof

Verification of the emitted resident panic-report helpers
`Fir.Wasm.Emit.ResidentPanicReport.appendBoundsFunction` and
`Fir.Wasm.Emit.ResidentPanicReport.resetFunction` against
`FirTalos.Binary.BinaryModel.readPanicReports`,
`FirTalos.Concrete.ResidentMemoryRel`, `LiveMappedHeapRel`,
`CanonicalHeaders`, and `BinaryModel.BinaryBlocks`, together with end-to-end
composition with `FirTalos.ResidentArrayBang.bang_implements`.
-/

namespace FirTalos.Binary.PanicReportProof

open Lean (FVarId Name)
open Fir.Wasm Fir.Wasm.Concrete Fir.Wasm.Concrete.SpecHeap
open Fir.Wasm.Emit Fir.Wasm.Emit.ResidentPanicReport
open Fir.LeanIR Fir.LeanIR.Spec Fir.Compiler Fir.Compiler.Contract Fir.Compiler.Primitives
open FirTalos.Concrete FirTalos.ResidentArrayReads FirTalos.ResidentArrayBang
open FirTalos.Binary.BinaryModel

open private u32 usedLocal remainingLocal recordLocal appendLocals appendRecord storeConstant
  from Fir.Wasm.Emit.ResidentPanicReport

/-! ## 1. Low-level `Wasm.Mem` byte and slice lemmas -/

private theorem uint8_and_ff (v : UInt8) : v &&& 0xff = v := by
  apply UInt8.toBitVec_inj.mp
  rw [UInt8.toBitVec_and, show (0xff : UInt8).toBitVec = BitVec.allOnes 8 by rfl]
  exact BitVec.and_allOnes

private theorem maskedByte64_extract (v : UInt64) :
    ((v &&& 0xff).toUInt8).toBitVec = v.toBitVec.extractLsb' 0 8 := by
  simp only [UInt64.toUInt8_and, show (0xff : UInt64).toUInt8 = 0xff by rfl,
    uint8_and_ff, UInt64.toBitVec_toUInt8, BitVec.setWidth_eq_extractLsb' (by decide : 8 ≤ 64)]

private theorem shiftedByte64_extract (v shift : UInt64) (off : Nat) :
    (v >>> shift).toBitVec.extractLsb' off 8 =
      v.toBitVec.extractLsb' (shift.toNat % 64 + off) 8 := by
  simp only [UInt64.toBitVec_shiftRight, BitVec.ushiftRight_eq', BitVec.toNat_umod]
  ext i hi
  simp only [BitVec.getElem_extractLsb', BitVec.getLsbD_ushiftRight, Nat.add_assoc]
  rfl

private theorem pack8_toBitVec (b0 b1 b2 b3 b4 b5 b6 b7 : UInt8) :
    ([b7, b6, b5, b4, b3, b2, b1, b0].foldl
        (fun (word : UInt64) byte => word <<< 8 ||| byte.toUInt64) 0).toBitVec =
      ((b7.toBitVec ++ b6.toBitVec ++ b5.toBitVec ++ b4.toBitVec) ++
        (b3.toBitVec ++ b2.toBitVec ++ b1.toBitVec ++ b0.toBitVec)) := by
  simp only [List.foldl_cons, List.foldl_nil]
  have hZero : ((0 : UInt64) <<< (8 : UInt64)) = 0 := by decide
  rw [hZero, show (0 : UInt64) ||| b7.toUInt64 = b7.toUInt64 by
    apply UInt64.toBitVec_inj.mp; simp]
  symm
  rw [← BitVec.setWidth_eq ((b7.toBitVec ++ b6.toBitVec ++ b5.toBitVec ++ b4.toBitVec) ++
      (b3.toBitVec ++ b2.toBitVec ++ b1.toBitVec ++ b0.toBitVec)),
    BitVec.setWidth_append_eq_shiftLeft_setWidth_or,
    BitVec.setWidth_append_append_append_eq_shiftLeft_setWidth_or,
    BitVec.setWidth_append_append_append_eq_shiftLeft_setWidth_or]
  simp only [BitVec.shiftLeft_or_distrib, ← BitVec.shiftLeft_add,
    UInt64.toBitVec_or, UInt64.toBitVec_shiftLeft, UInt8.toBitVec_toUInt64,
    UInt64.toBitVec_ofNat, BitVec.shiftLeft_eq', BitVec.toNat_umod,
    BitVec.toNat_ofNat, BitVec.reduceToNat, Nat.reduceMod, Nat.reducePow, Nat.reduceAdd,
    BitVec.or_assoc]

private theorem terminatesWith_mono {host : Type} {env : Wasm.HostEnv host} {m : Wasm.Module}
    {id : Nat} {initial : Wasm.Store host} {args : List Wasm.Value}
    {P Q : Wasm.Store host → List Wasm.Value → Prop}
    (h : Wasm.TerminatesWith env m id initial args P)
    (imp : ∀ st vs, P st vs → Q st vs) :
    Wasm.TerminatesWith env m id initial args Q := by
  obtain ⟨N, hN⟩ := h
  exact ⟨N, fun fuel hge => let ⟨vs, st, hrun, hp⟩ := hN fuel hge; ⟨vs, st, hrun, imp st vs hp⟩⟩

theorem write8_eq_writeBytes (m : Wasm.Mem) (addr : UInt32) (b : UInt8) :
    m.write8 addr b = m.writeBytes addr.toNat [b] := by
  cases m with
  | mk pages bytes =>
    simp only [Wasm.Mem.write8, Wasm.Mem.writeBytes, List.length_singleton, Wasm.Mem.mk.injEq,
      true_and]
    funext i
    by_cases h : i = addr.toNat
    · subst h; simp
    · have hNot : ¬ (addr.toNat ≤ i ∧ i < addr.toNat + 1) := by omega
      rw [ite_eq_right h, dite_eq_right hNot]

private theorem pack8_extract (b0 b1 b2 b3 b4 b5 b6 b7 : UInt8) (k : Nat) (hk : k < 8) :
    (((b7.toBitVec ++ b6.toBitVec ++ b5.toBitVec ++ b4.toBitVec) ++
      (b3.toBitVec ++ b2.toBitVec ++ b1.toBitVec ++ b0.toBitVec)).extractLsb' (8 * k) 8) =
      ([b0, b1, b2, b3, b4, b5, b6, b7][k]'(by simpa using hk)).toBitVec := by
  ext j hj
  simp only [← BitVec.getLsbD_eq_getElem, BitVec.getLsbD_extractLsb', hj, decide_true,
    Bool.true_and, BitVec.getLsbD_append]
  rcases k with _ | _ | _ | _ | _ | _ | _ | _ | k
  all_goals
    try omega
  all_goals
    simp only [List.getElem_cons_zero, List.getElem_cons_succ]
    repeat' (split <;> try omega)
    congr 1; omega

private theorem extract_pack8_byte (b0 b1 b2 b3 b4 b5 b6 b7 : UInt8) (k : Nat) (hk : k < 8) :
    let w := [b7, b6, b5, b4, b3, b2, b1, b0].foldl
      (fun (word : UInt64) byte => word <<< 8 ||| byte.toUInt64) 0
    (((w >>> UInt64.ofNat (8 * k)) &&& 0xff).toUInt8) =
      ([b0, b1, b2, b3, b4, b5, b6, b7][k]'(by simpa using hk)) := by
  intro w
  apply UInt8.toBitVec_inj.mp
  rw [maskedByte64_extract, shiftedByte64_extract, pack8_toBitVec]
  have hShift : (UInt64.ofNat (8 * k)).toNat % 64 + 0 = 8 * k := by
    rw [UInt64.toNat_ofNat_of_lt' (by unfold UInt64.size; omega)]
    omega
  rw [hShift]
  exact pack8_extract b0 b1 b2 b3 b4 b5 b6 b7 k hk

theorem write64_pack8 (m : Wasm.Mem) (addr : UInt32) (b0 b1 b2 b3 b4 b5 b6 b7 : UInt8) :
    m.write64 addr ([b7, b6, b5, b4, b3, b2, b1, b0].foldl
      (fun (word : UInt64) byte => word <<< 8 ||| byte.toUInt64) 0) =
    m.writeBytes addr.toNat [b0, b1, b2, b3, b4, b5, b6, b7] := by
  cases m with
  | mk pages bytes =>
    simp only [Wasm.Mem.write64, Wasm.Mem.writeBytes, List.length_cons, List.length_nil,
      Nat.reduceAdd, Wasm.Mem.mk.injEq, true_and]
    funext i
    have e0 := extract_pack8_byte b0 b1 b2 b3 b4 b5 b6 b7 0 (by decide)
    have e1 := extract_pack8_byte b0 b1 b2 b3 b4 b5 b6 b7 1 (by decide)
    have e2 := extract_pack8_byte b0 b1 b2 b3 b4 b5 b6 b7 2 (by decide)
    have e3 := extract_pack8_byte b0 b1 b2 b3 b4 b5 b6 b7 3 (by decide)
    have e4 := extract_pack8_byte b0 b1 b2 b3 b4 b5 b6 b7 4 (by decide)
    have e5 := extract_pack8_byte b0 b1 b2 b3 b4 b5 b6 b7 5 (by decide)
    have e6 := extract_pack8_byte b0 b1 b2 b3 b4 b5 b6 b7 6 (by decide)
    have e7 := extract_pack8_byte b0 b1 b2 b3 b4 b5 b6 b7 7 (by decide)
    simp only [Nat.mul_zero, Nat.mul_one, show UInt64.ofNat 0 = 0 from rfl, UInt64.shiftRight_zero,
      List.getElem_cons_zero, List.getElem_cons_succ] at e0 e1 e2 e3 e4 e5 e6 e7
    by_cases h0 : i = addr.toNat
    · subst h0
      rw [ite_eq_left rfl, dite_eq_left (by omega)]
      simpa using e0
    by_cases h1 : i = addr.toNat + 1
    · subst h1
      rw [ite_eq_right h0, ite_eq_left rfl, dite_eq_left (by omega)]
      simpa [show addr.toNat + 1 - addr.toNat = 1 by omega] using e1
    by_cases h2 : i = addr.toNat + 2
    · subst h2
      rw [ite_eq_right h0, ite_eq_right h1, ite_eq_left rfl, dite_eq_left (by omega)]
      simpa [show addr.toNat + 2 - addr.toNat = 2 by omega] using e2
    by_cases h3 : i = addr.toNat + 3
    · subst h3
      rw [ite_eq_right h0, ite_eq_right h1, ite_eq_right h2, ite_eq_left rfl,
        dite_eq_left (by omega)]
      simpa [show addr.toNat + 3 - addr.toNat = 3 by omega] using e3
    by_cases h4 : i = addr.toNat + 4
    · subst h4
      rw [ite_eq_right h0, ite_eq_right h1, ite_eq_right h2, ite_eq_right h3, ite_eq_left rfl,
        dite_eq_left (by omega)]
      simpa [show addr.toNat + 4 - addr.toNat = 4 by omega] using e4
    by_cases h5 : i = addr.toNat + 5
    · subst h5
      rw [ite_eq_right h0, ite_eq_right h1, ite_eq_right h2, ite_eq_right h3, ite_eq_right h4,
        ite_eq_left rfl, dite_eq_left (by omega)]
      simpa [show addr.toNat + 5 - addr.toNat = 5 by omega] using e5
    by_cases h6 : i = addr.toNat + 6
    · subst h6
      rw [ite_eq_right h0, ite_eq_right h1, ite_eq_right h2, ite_eq_right h3, ite_eq_right h4,
        ite_eq_right h5, ite_eq_left rfl, dite_eq_left (by omega)]
      simpa [show addr.toNat + 6 - addr.toNat = 6 by omega] using e6
    by_cases h7 : i = addr.toNat + 7
    · subst h7
      rw [ite_eq_right h0, ite_eq_right h1, ite_eq_right h2, ite_eq_right h3, ite_eq_right h4,
        ite_eq_right h5, ite_eq_right h6, ite_eq_left rfl, dite_eq_left (by omega)]
      simpa [show addr.toNat + 7 - addr.toNat = 7 by omega] using e7
    · have hOut : ¬ (addr.toNat ≤ i ∧ i < addr.toNat + 8) := by omega
      rw [ite_eq_right h0, ite_eq_right h1, ite_eq_right h2, ite_eq_right h3, ite_eq_right h4,
        ite_eq_right h5, ite_eq_right h6, ite_eq_right h7, dite_eq_right hOut]

theorem writeBytes_nil (m : Wasm.Mem) (base : Nat) :
    m.writeBytes base [] = m := by
  cases m with
  | mk pages bytes =>
    simp only [Wasm.Mem.writeBytes, List.length_nil, Nat.add_zero, Wasm.Mem.mk.injEq, true_and]
    funext i
    have hNot : ¬ (base ≤ i ∧ i < base) := by omega
    simp [hNot]

theorem writeBytes_append (m : Wasm.Mem) (base : Nat) (xs ys : List UInt8) :
    (m.writeBytes base xs).writeBytes (base + xs.length) ys = m.writeBytes base (xs ++ ys) := by
  cases m with
  | mk pages bytes =>
    simp only [Wasm.Mem.writeBytes, List.length_append, Wasm.Mem.mk.injEq, true_and]
    funext i
    by_cases hY : base + xs.length ≤ i ∧ i < base + xs.length + ys.length
    · have hXY : base ≤ i ∧ i < base + (xs.length + ys.length) := by omega
      rw [dite_eq_left hY, dite_eq_left hXY, List.getElem_append_right (by omega)]
      congr 1; omega
    · by_cases hX : base ≤ i ∧ i < base + xs.length
      · have hXY : base ≤ i ∧ i < base + (xs.length + ys.length) := by omega
        rw [dite_eq_right hY, dite_eq_left hX, dite_eq_left hXY, List.getElem_append_left (by omega)]
      · have hNotXY : ¬ (base ≤ i ∧ i < base + (xs.length + ys.length)) := by omega
        rw [dite_eq_right hY, dite_eq_right hX, dite_eq_right hNotXY]

@[simp] theorem writeBytes_pages (m : Wasm.Mem) (base : Nat) (xs : List UInt8) :
    (m.writeBytes base xs).pages = m.pages := rfl

theorem writeBytes_bytes_outside (m : Wasm.Mem) (base : Nat) (xs : List UInt8) (addr : Nat)
    (out : addr < base ∨ base + xs.length ≤ addr) :
    (m.writeBytes base xs).bytes addr = m.bytes addr := by
  have hNot : ¬ (base ≤ addr ∧ addr < base + xs.length) := by omega
  simp [Wasm.Mem.writeBytes, hNot]

theorem writeBytes_bytes_inside (m : Wasm.Mem) (base : Nat) (xs : List UInt8) (i : Nat)
    (hi : i < xs.length) :
    (m.writeBytes base xs).bytes (base + i) = xs[i] := by
  have hIn : base ≤ base + i ∧ base + i < base + xs.length := by omega
  simp [Wasm.Mem.writeBytes, hIn]

theorem read32_of_bytes_eq {m₁ m₂ : Wasm.Mem} {a : UInt32}
    (hEq : ∀ k < 4, m₁.bytes (a.toNat + k) = m₂.bytes (a.toNat + k)) :
    m₁.read32 a = m₂.read32 a := by
  simp only [Wasm.Mem.read32]
  have h0 := hEq 0 (by decide)
  have h1 := hEq 1 (by decide)
  have h2 := hEq 2 (by decide)
  have h3 := hEq 3 (by decide)
  simp only [Nat.add_zero] at h0
  rw [h0, h1, h2, h3]

theorem readMemSlice_of_bytes_eq {m₁ m₂ : Wasm.Mem} {base len : Nat}
    (hEq : ∀ k < len, m₁.bytes (base + k) = m₂.bytes (base + k)) :
    readMemSlice m₁ base len = readMemSlice m₂ base len := by
  unfold readMemSlice
  congr 1
  apply Array.ext
  · simp
  · intro i hi₁ hi₂
    simp only [Array.size_ofFn] at hi₁
    simp only [Array.getElem_ofFn]
    exact hEq i hi₁

theorem readMemSlice_writeBytes (m : Wasm.Mem) (base : Nat) (xs : List UInt8) :
    readMemSlice (m.writeBytes base xs) base xs.length = ⟨xs.toArray⟩ := by
  unfold readMemSlice
  congr 1
  apply Array.ext
  · simp
  · intro i hi₁ hi₂
    simp only [Array.size_ofFn] at hi₁
    simp only [Array.getElem_ofFn, writeBytes_bytes_inside m base xs i hi₁, List.getElem_toArray]

/-! ## 2. `decodeReportRecords` and `readPanicReports` lemmas -/

theorem decodeReportRecords_congr {m₁ m₂ : Wasm.Mem} {rangeStart endOffset offset : Nat}
    {acc : Array Observed}
    (hLe : offset ≤ endOffset)
    (hU32 : rangeStart + endOffset ≤ UInt32.size)
    (hEq : ∀ addr, rangeStart + offset ≤ addr → addr < rangeStart + endOffset →
      m₁.bytes addr = m₂.bytes addr) :
    decodeReportRecords m₁ rangeStart endOffset offset acc =
      decodeReportRecords m₂ rangeStart endOffset offset acc := by
  induction hDiff : endOffset - offset using Nat.strong_induction_on generalizing offset acc with
  | _ d ih =>
    rw [decodeReportRecords.eq_def, decodeReportRecords.eq_def]
    by_cases hLt : offset < endOffset
    · simp only [hLt, ↓reduceDIte]
      by_cases hHdr : recordHeaderBytes ≤ endOffset - offset
      · simp only [hHdr, ↓reduceDIte]
        have hAddrNat : (UInt32.ofNat (rangeStart + offset)).toNat = rangeStart + offset := by
          apply UInt32.toNat_ofNat_of_lt'
          unfold recordHeaderBytes at hHdr; omega
        have hLenEq : m₁.read32 (UInt32.ofNat (rangeStart + offset)) =
            m₂.read32 (UInt32.ofNat (rangeStart + offset)) := by
          apply read32_of_bytes_eq
          intro k hk
          rw [hAddrNat]
          apply hEq <;> (unfold recordHeaderBytes at hHdr; omega)
        rw [hLenEq]
        set len := (m₂.read32 (UInt32.ofNat (rangeStart + offset))).toNat
        by_cases hPay : len ≤ endOffset - (offset + recordHeaderBytes)
        · simp only [hPay, ↓reduceDIte]
          have hSliceEq : readMemSlice m₁ (rangeStart + (offset + recordHeaderBytes)) len =
              readMemSlice m₂ (rangeStart + (offset + recordHeaderBytes)) len := by
            apply readMemSlice_of_bytes_eq
            intro k hk
            apply hEq <;> omega
          rw [hSliceEq]
          cases String.fromUTF8? (readMemSlice m₂ (rangeStart + (offset + recordHeaderBytes)) len) with
          | none => rfl
          | some msg =>
            dsimp only
            exact ih (endOffset - (offset + recordHeaderBytes + len))
              (by unfold recordHeaderBytes; omega) (by omega)
              (fun addr lo hi => hEq addr (by omega) hi) rfl
        · simp only [hPay, ↓reduceDIte]
      · simp only [hHdr, ↓reduceDIte]
    · simp only [hLt, ↓reduceDIte]

theorem decodeReportRecords_extend {m₁ m₂ : Wasm.Mem} {rangeStart end1 end2 offset : Nat}
    {acc res : Array Observed}
    (hDec : decodeReportRecords m₁ rangeStart end1 offset acc = .ok res)
    (hLe1 : offset ≤ end1) (hLe2 : end1 ≤ end2)
    (hU32 : rangeStart + end1 ≤ UInt32.size)
    (hEq : ∀ addr, rangeStart + offset ≤ addr → addr < rangeStart + end1 →
      m₂.bytes addr = m₁.bytes addr) :
    decodeReportRecords m₂ rangeStart end2 offset acc =
      decodeReportRecords m₂ rangeStart end2 end1 res := by
  induction hDiff : end1 - offset using Nat.strong_induction_on generalizing offset acc with
  | _ d ih =>
    rw [decodeReportRecords.eq_def] at hDec
    by_cases hLt1 : offset < end1
    · simp only [hLt1, ↓reduceDIte] at hDec
      by_cases hHdr1 : recordHeaderBytes ≤ end1 - offset
      · simp only [hHdr1, ↓reduceDIte] at hDec
        have hLt2 : offset < end2 := by omega
        have hHdr2 : recordHeaderBytes ≤ end2 - offset := by omega
        have hAddrNat : (UInt32.ofNat (rangeStart + offset)).toNat = rangeStart + offset := by
          apply UInt32.toNat_ofNat_of_lt'
          unfold recordHeaderBytes at hHdr1; omega
        have hLenEq : m₂.read32 (UInt32.ofNat (rangeStart + offset)) =
            m₁.read32 (UInt32.ofNat (rangeStart + offset)) := by
          apply read32_of_bytes_eq
          intro k hk
          rw [hAddrNat]
          apply hEq <;> (unfold recordHeaderBytes at hHdr1; omega)
        set len := (m₁.read32 (UInt32.ofNat (rangeStart + offset))).toNat
        by_cases hPay1 : len ≤ end1 - (offset + recordHeaderBytes)
        · simp only [hPay1, ↓reduceDIte] at hDec
          have hPay2 : len ≤ end2 - (offset + recordHeaderBytes) := by omega
          have hSliceEq : readMemSlice m₂ (rangeStart + (offset + recordHeaderBytes)) len =
              readMemSlice m₁ (rangeStart + (offset + recordHeaderBytes)) len := by
            apply readMemSlice_of_bytes_eq
            intro k hk
            apply hEq <;> omega
          cases hUtf : String.fromUTF8? (readMemSlice m₁ (rangeStart + (offset + recordHeaderBytes)) len) with
          | none => simp [hUtf] at hDec
          | some msg =>
            simp only [hUtf] at hDec
            rw [decodeReportRecords.eq_def]
            dsimp only
            rw [dite_eq_left hLt2, dite_eq_left hHdr2]
            rw [hLenEq]
            have hPay2' : (m₁.read32 (UInt32.ofNat (rangeStart + offset))).toNat ≤
                end2 - (offset + recordHeaderBytes) := hPay2
            rw [dite_eq_left hPay2', hSliceEq, hUtf]
            exact ih (end1 - (offset + recordHeaderBytes + len))
              (by unfold recordHeaderBytes; omega) hDec (by omega)
              (fun addr lo hi => hEq addr (by omega) hi) rfl
        · simp [hPay1] at hDec
      · simp [hHdr1] at hDec
    · simp only [hLt1, ↓reduceDIte, Except.ok.injEq] at hDec
      have hOffEq : offset = end1 := by omega
      subst hOffEq hDec
      rfl

theorem readPanicReports_congr {m₁ m₂ : Wasm.Mem} {desc : Descriptor}
    (hPages : m₁.pages = m₂.pages)
    (hU32 : desc.finish ≤ UInt32.size)
    (hBytes : ∀ addr, desc.start ≤ addr → addr < desc.finish → m₁.bytes addr = m₂.bytes addr) :
    readPanicReports m₁ desc = readPanicReports m₂ desc := by
  unfold readPanicReports
  simp only [hPages, Bind.bind, Except.bind, Pure.pure, Except.pure, throw, throwThe,
    MonadExceptOf.throw]
  by_cases hFits : desc.finish ≤ m₂.pages * wasmPageBytes
  · rw [ite_eq_left hFits, ite_eq_left hFits]
    by_cases hHdrRoom : reportHeaderBytes ≤ desc.byteLength
    · have hUsedNat : (UInt32.ofNat desc.start).toNat = desc.start := by
        apply UInt32.toNat_ofNat_of_lt'
        unfold Descriptor.finish reportHeaderBytes at *; omega
      have hFlagNat : (UInt32.ofNat (desc.start + overflowOffset)).toNat =
          desc.start + overflowOffset := by
        apply UInt32.toNat_ofNat_of_lt'
        unfold Descriptor.finish reportHeaderBytes overflowOffset at *; omega
      have hUsedEq : m₁.read32 (UInt32.ofNat desc.start) = m₂.read32 (UInt32.ofNat desc.start) := by
        apply read32_of_bytes_eq
        intro k hk; rw [hUsedNat]
        apply hBytes <;> (unfold Descriptor.finish reportHeaderBytes at *; omega)
      have hFlagEq : m₁.read32 (UInt32.ofNat (desc.start + overflowOffset)) =
          m₂.read32 (UInt32.ofNat (desc.start + overflowOffset)) := by
        apply read32_of_bytes_eq
        intro k hk; rw [hFlagNat]
        apply hBytes <;> (unfold Descriptor.finish reportHeaderBytes overflowOffset at *; omega)
      rw [hUsedEq, hFlagEq]
      by_cases hValid :
          (decide (reportHeaderBytes + (m₂.read32 (UInt32.ofNat desc.start)).toNat ≤ desc.byteLength) &&
           decide ((m₂.read32 (UInt32.ofNat (desc.start + overflowOffset))).toNat ≤ 1)) = true
      · rw [ite_eq_left hValid, ite_eq_left hValid]
        simp only [Bool.and_eq_true, decide_eq_true_eq] at hValid
        rw [decodeReportRecords_congr (m₁ := m₁) (m₂ := m₂)
          (by omega) (by unfold Descriptor.finish at *; omega)
          (fun addr lo hi => hBytes addr (by omega) (by unfold Descriptor.finish at *; omega))]
      · rw [ite_eq_right hValid, ite_eq_right hValid]
    · have hFalse1 :
          ¬ ((decide (reportHeaderBytes + (m₁.read32 (UInt32.ofNat desc.start)).toNat ≤ desc.byteLength) &&
              decide ((m₁.read32 (UInt32.ofNat (desc.start + overflowOffset))).toNat ≤ 1)) = true) := by
        simp only [Bool.and_eq_true, decide_eq_true_eq]; omega
      have hFalse2 :
          ¬ ((decide (reportHeaderBytes + (m₂.read32 (UInt32.ofNat desc.start)).toNat ≤ desc.byteLength) &&
              decide ((m₂.read32 (UInt32.ofNat (desc.start + overflowOffset))).toNat ≤ 1)) = true) := by
        simp only [Bool.and_eq_true, decide_eq_true_eq]; omega
      rw [ite_eq_right hFalse1, ite_eq_right hFalse2]
  · rw [ite_eq_right hFits, ite_eq_right hFits]

structure ReportHeaderValid (mem : Wasm.Mem) (desc : Descriptor)
    (msgs : Array Observed) (overflow : Bool) : Prop where
  fits : desc.finish ≤ mem.pages * wasmPageBytes
  headerRoom : reportHeaderBytes ≤ desc.byteLength
  usedLe : (mem.read32 (UInt32.ofNat desc.start)).toNat ≤ desc.capacity
  flagLe : (mem.read32 (UInt32.ofNat (desc.start + overflowOffset))).toNat ≤ 1
  overflowEq : overflow = ((mem.read32 (UInt32.ofNat (desc.start + overflowOffset))).toNat == 1)
  records : decodeReportRecords mem desc.start
    (reportHeaderBytes + (mem.read32 (UInt32.ofNat desc.start)).toNat)
    reportHeaderBytes #[] = .ok msgs

theorem reportHeaderValid_of_readPanicReports {mem : Wasm.Mem} {desc : Descriptor}
    {msgs : Array Observed} {overflow : Bool}
    (hRead : readPanicReports mem desc = .ok (msgs, overflow)) :
    ReportHeaderValid mem desc msgs overflow := by
  unfold readPanicReports at hRead
  simp only [Bind.bind, Except.bind, Pure.pure, Except.pure, throw, throwThe,
    MonadExceptOf.throw] at hRead
  split at hRead
  · next hFits =>
    split at hRead
    · next hValid =>
      simp only [Bool.and_eq_true, decide_eq_true_eq] at hValid
      cases hDec : decodeReportRecords mem desc.start
          (reportHeaderBytes + (mem.read32 (UInt32.ofNat desc.start)).toNat)
          reportHeaderBytes #[] with
      | error e => simp [hDec] at hRead
      | ok res =>
        simp only [hDec, Except.ok.injEq, Prod.mk.injEq] at hRead
        obtain ⟨rfl, hOv⟩ := hRead
        exact {
          fits := hFits
          headerRoom := by omega
          usedLe := by unfold Descriptor.capacity; omega
          flagLe := hValid.2
          overflowEq := hOv.symm
          records := hDec }
    · cases hRead
  · cases hRead

theorem readPanicReports_set_overflow {mem : Wasm.Mem} {desc : Descriptor}
    {msgs : Array Observed}
    (hRead : readPanicReports mem desc = .ok (msgs, false))
    (hU32 : desc.finish ≤ UInt32.size) :
    readPanicReports (mem.write32 (UInt32.ofNat (desc.start + overflowOffset)) 1) desc =
      .ok (msgs, true) := by
  have hv := reportHeaderValid_of_readPanicReports hRead
  have hStartNat : (UInt32.ofNat desc.start).toNat = desc.start := by
    apply UInt32.toNat_ofNat_of_lt'
    have := hv.headerRoom; unfold Descriptor.finish reportHeaderBytes at *; omega
  have hFlagNat : (UInt32.ofNat (desc.start + overflowOffset)).toNat =
      desc.start + overflowOffset := by
    apply UInt32.toNat_ofNat_of_lt'
    have := hv.headerRoom; unfold Descriptor.finish reportHeaderBytes overflowOffset at *; omega
  set mem' := mem.write32 (UInt32.ofNat (desc.start + overflowOffset)) 1
  have hUsedEq : mem'.read32 (UInt32.ofNat desc.start) = mem.read32 (UInt32.ofNat desc.start) := by
    apply ResidentMemoryRel.read32_write32_disjoint
    rw [hStartNat, hFlagNat]; unfold overflowOffset; omega
  have hFlagEq : mem'.read32 (UInt32.ofNat (desc.start + overflowOffset)) = 1 :=
    ResidentMemoryRel.read32_write32_self mem _ 1
  have hBytesPay : ∀ addr, desc.start + reportHeaderBytes ≤ addr →
      addr < desc.start + (reportHeaderBytes + (mem.read32 (UInt32.ofNat desc.start)).toNat) →
      mem'.bytes addr = mem.bytes addr := by
    intro addr lo hi
    apply ResidentMemoryRel.bytes_write32_of_disjoint
    rw [hFlagNat]; unfold overflowOffset reportHeaderBytes at *; omega
  unfold readPanicReports
  have hFits' : desc.finish ≤ mem'.pages * wasmPageBytes := hv.fits
  have hEndLe : reportHeaderBytes + (mem.read32 (UInt32.ofNat desc.start)).toNat ≤ desc.byteLength := by
    have := hv.usedLe; have := hv.headerRoom; unfold Descriptor.capacity at *; omega
  simp only [hFits', hUsedEq, hFlagEq, UInt32.toNat_one, hEndLe, Nat.le_refl, decide_true,
    Bool.and_self, ↓reduceIte, Bind.bind, Except.bind, Pure.pure, Except.pure]
  rw [decodeReportRecords_congr (m₁ := mem') (m₂ := mem) (by omega)
    (by unfold Descriptor.finish at *; omega) hBytesPay, hv.records]
  rfl

private theorem boundsMessage_fromUTF8 :
    String.fromUTF8? boundsMessage.toUTF8 = some boundsMessage := by
  decide

private theorem byteArray_toList_loop_eq (bs : ByteArray) (i : Nat) (r : List UInt8) :
    ByteArray.toList.loop bs i r = r.reverse ++ bs.data.toList.drop i := by
  induction h : bs.size - i using Nat.strong_induction_on generalizing i r with
  | _ d ih =>
    rw [ByteArray.toList.loop.eq_def]
    by_cases hi : i < bs.size
    · rw [ite_eq_left hi]
      rw [ih (bs.size - (i + 1)) (by omega) (i + 1) (bs.get! i :: r) rfl]
      have hiData : i < bs.data.size := hi
      have hDrop : bs.data.toList.drop i = bs.data[i] :: bs.data.toList.drop (i + 1) := by
        rw [List.drop_eq_getElem_cons (by simpa using hiData)]
        simp
      have hGet : bs.get! i = bs.data[i] := by
        change bs.data[i]! = bs.data[i]
        exact getElem!_pos bs.data i hiData
      rw [hDrop, hGet, List.reverse_cons, List.append_assoc, List.singleton_append]
    · rw [ite_eq_right hi]
      have hGeData : bs.data.toList.length ≤ i := by
        rw [Array.length_toList]; exact Nat.le_of_not_lt hi
      rw [List.drop_eq_nil_of_le hGeData, List.append_nil]

private theorem byteArray_toList_eq_data_toList (bs : ByteArray) :
    bs.toList = bs.data.toList := by
  simpa [ByteArray.toList] using byteArray_toList_loop_eq bs 0 []

private theorem boundsMessage_size :
    boundsMessage.toUTF8.toList.length = 26 ∧ boundsMessage.utf8ByteSize = 26 := by
  have hUtf : boundsMessage.utf8ByteSize = 26 := by decide
  have hLen : boundsMessage.toUTF8.toList.length = boundsMessage.utf8ByteSize := by
    rw [byteArray_toList_eq_data_toList, Array.length_toList]
    simp [String.toUTF8_eq_toByteArray]
  exact ⟨hLen.trans hUtf, hUtf⟩

theorem readPanicReports_append_record {mem : Wasm.Mem} {desc : Descriptor}
    {msgs : Array Observed} {msg : String}
    (hRead : readPanicReports mem desc = .ok (msgs, false))
    (hU32 : desc.finish ≤ UInt32.size)
    (hUtf8 : String.fromUTF8? msg.toUTF8 = some msg)
    (hRoom : (mem.read32 (UInt32.ofNat desc.start)).toNat + recordHeaderBytes +
      msg.toUTF8.toList.length ≤ desc.capacity) :
    let used := (mem.read32 (UInt32.ofNat desc.start)).toNat
    let bs := msg.toUTF8.toList
    let m1 := mem.writeBytes (desc.start + reportHeaderBytes + used + recordHeaderBytes) bs
    let m2 := m1.write32 (UInt32.ofNat (desc.start + reportHeaderBytes + used)) (UInt32.ofNat bs.length)
    let m3 := m2.write32 (UInt32.ofNat desc.start) (UInt32.ofNat (used + recordHeaderBytes + bs.length))
    m3.pages = mem.pages ∧
    (∀ addr, addr < desc.start ∨ desc.finish ≤ addr → m3.bytes addr = mem.bytes addr) ∧
    readPanicReports m3 desc = .ok (msgs.push (.report msg), false) := by
  have hv := reportHeaderValid_of_readPanicReports hRead
  set used := (mem.read32 (UInt32.ofNat desc.start)).toNat
  set bs := msg.toUTF8.toList
  set m1 := mem.writeBytes (desc.start + reportHeaderBytes + used + recordHeaderBytes) bs
  set m2 := m1.write32 (UInt32.ofNat (desc.start + reportHeaderBytes + used)) (UInt32.ofNat bs.length)
  set m3 := m2.write32 (UInt32.ofNat desc.start) (UInt32.ofNat (used + recordHeaderBytes + bs.length))
  have hStartNat : (UInt32.ofNat desc.start).toNat = desc.start := by
    apply UInt32.toNat_ofNat_of_lt'
    have := hv.headerRoom; unfold Descriptor.finish reportHeaderBytes at *; omega
  have hFlagNat : (UInt32.ofNat (desc.start + overflowOffset)).toNat = desc.start + overflowOffset := by
    apply UInt32.toNat_ofNat_of_lt'
    have := hv.headerRoom; unfold Descriptor.finish reportHeaderBytes overflowOffset at *; omega
  have hRecNat : (UInt32.ofNat (desc.start + reportHeaderBytes + used)).toNat =
      desc.start + reportHeaderBytes + used := by
    apply UInt32.toNat_ofNat_of_lt'
    have := hv.headerRoom; unfold Descriptor.finish Descriptor.capacity reportHeaderBytes recordHeaderBytes at *
    omega
  have hLenNat : (UInt32.ofNat bs.length).toNat = bs.length := by
    apply UInt32.toNat_ofNat_of_lt'
    have := hv.headerRoom; unfold Descriptor.finish Descriptor.capacity reportHeaderBytes recordHeaderBytes at *
    omega
  have hNewUsedNat : (UInt32.ofNat (used + recordHeaderBytes + bs.length)).toNat =
      used + recordHeaderBytes + bs.length := by
    apply UInt32.toNat_ofNat_of_lt'
    have := hv.headerRoom; unfold Descriptor.finish Descriptor.capacity reportHeaderBytes recordHeaderBytes at *
    omega
  have hFrame : ∀ addr, addr < desc.start ∨ desc.finish ≤ addr → m3.bytes addr = mem.bytes addr := by
    intro addr hOut
    have hCap : desc.start + reportHeaderBytes + desc.capacity = desc.finish := by
      have := hv.headerRoom; unfold Descriptor.finish Descriptor.capacity; omega
    have h3 : m3.bytes addr = m2.bytes addr := by
      apply ResidentMemoryRel.bytes_write32_of_disjoint
      rw [hStartNat]; have := hv.headerRoom; unfold Descriptor.finish reportHeaderBytes at *; omega
    have h2 : m2.bytes addr = m1.bytes addr := by
      apply ResidentMemoryRel.bytes_write32_of_disjoint
      rw [hRecNat]; unfold reportHeaderBytes recordHeaderBytes at *; omega
    have h1 : m1.bytes addr = mem.bytes addr := by
      apply writeBytes_bytes_outside
      unfold reportHeaderBytes recordHeaderBytes at *; omega
    rw [h3, h2, h1]
  have hPrefixEq : ∀ addr, desc.start + overflowOffset ≤ addr →
      addr < desc.start + reportHeaderBytes + used → m3.bytes addr = mem.bytes addr := by
    intro addr lo hi
    have h3 : m3.bytes addr = m2.bytes addr := by
      apply ResidentMemoryRel.bytes_write32_of_disjoint
      rw [hStartNat]; unfold overflowOffset at *; omega
    have h2 : m2.bytes addr = m1.bytes addr := by
      apply ResidentMemoryRel.bytes_write32_of_disjoint
      rw [hRecNat]; omega
    have h1 : m1.bytes addr = mem.bytes addr := by
      apply writeBytes_bytes_outside
      omega
    rw [h3, h2, h1]
  have hFlagZero : mem.read32 (UInt32.ofNat (desc.start + overflowOffset)) = 0 := by
    have hOv := hv.overflowEq
    have hLe := hv.flagLe
    apply UInt32.toNat_inj.mp
    simp only [UInt32.toNat_zero]
    by_cases hEq1 : (mem.read32 (UInt32.ofNat (desc.start + overflowOffset))).toNat = 1
    · rw [hEq1] at hOv; cases hOv
    · omega
  have hNewUsedRead : m3.read32 (UInt32.ofNat desc.start) =
      UInt32.ofNat (used + recordHeaderBytes + bs.length) :=
    ResidentMemoryRel.read32_write32_self m2 _ _
  have hFlagRead : m3.read32 (UInt32.ofNat (desc.start + overflowOffset)) = 0 := by
    rw [← hFlagZero]
    apply read32_of_bytes_eq
    intro k hk
    rw [hFlagNat]
    apply hPrefixEq
    · unfold overflowOffset; omega
    · unfold overflowOffset reportHeaderBytes; omega
  have hRecLenRead : m3.read32 (UInt32.ofNat (desc.start + (reportHeaderBytes + used))) =
      UInt32.ofNat bs.length := by
    rw [← Nat.add_assoc]
    have h3 : m3.read32 (UInt32.ofNat (desc.start + reportHeaderBytes + used)) =
        m2.read32 (UInt32.ofNat (desc.start + reportHeaderBytes + used)) := by
      apply ResidentMemoryRel.read32_write32_disjoint
      rw [hStartNat, hRecNat]; unfold reportHeaderBytes; omega
    rw [h3]
    exact ResidentMemoryRel.read32_write32_self m1 _ _
  have hSliceRead : readMemSlice m3 (desc.start + (reportHeaderBytes + used + recordHeaderBytes)) bs.length =
      msg.toUTF8 := by
    have hEqM1 : readMemSlice m3 (desc.start + (reportHeaderBytes + used + recordHeaderBytes)) bs.length =
        readMemSlice m1 (desc.start + reportHeaderBytes + used + recordHeaderBytes) bs.length := by
      rw [show desc.start + (reportHeaderBytes + used + recordHeaderBytes) =
          desc.start + reportHeaderBytes + used + recordHeaderBytes by omega]
      apply readMemSlice_of_bytes_eq
      intro k hk
      have h3 : m3.bytes (desc.start + reportHeaderBytes + used + recordHeaderBytes + k) =
          m2.bytes (desc.start + reportHeaderBytes + used + recordHeaderBytes + k) := by
        apply ResidentMemoryRel.bytes_write32_of_disjoint
        rw [hStartNat]; unfold reportHeaderBytes recordHeaderBytes; omega
      have h2 : m2.bytes (desc.start + reportHeaderBytes + used + recordHeaderBytes + k) =
          m1.bytes (desc.start + reportHeaderBytes + used + recordHeaderBytes + k) := by
        apply ResidentMemoryRel.bytes_write32_of_disjoint
        rw [hRecNat]; unfold recordHeaderBytes; omega
      rw [h3, h2]
    rw [hEqM1, readMemSlice_writeBytes]
    cases hUtf : msg.toUTF8 with
    | mk data =>
      simp only [bs, hUtf]
      congr 1
      rw [byteArray_toList_eq_data_toList]
  refine ⟨rfl, hFrame, ?_⟩
  change readPanicReports m3 desc = .ok (msgs.push (.report msg), false)
  unfold readPanicReports
  have hFits3 : desc.finish ≤ m3.pages * wasmPageBytes := hv.fits
  have hEnd3Le : reportHeaderBytes + (used + recordHeaderBytes + bs.length) ≤ desc.byteLength := by
    have := hv.headerRoom; unfold Descriptor.capacity at *; omega
  simp only [Bind.bind, Except.bind, Pure.pure, Except.pure, hFits3, ↓reduceIte,
    hNewUsedRead, hFlagRead, hNewUsedNat, UInt32.toNat_zero, hEnd3Le, Nat.zero_le,
    decide_true, Bool.and_self]
  have hExt := decodeReportRecords_extend (m₁ := mem) (m₂ := m3)
    (end1 := reportHeaderBytes + used)
    (end2 := reportHeaderBytes + (used + recordHeaderBytes + bs.length))
    hv.records (by omega) (by omega)
    (by have := hv.usedLe; have := hv.headerRoom; unfold Descriptor.finish Descriptor.capacity at *; omega)
    (fun addr lo hi => hPrefixEq addr (by unfold overflowOffset reportHeaderBytes at *; omega) (by omega))
  rw [hExt]
  rw [decodeReportRecords.eq_def]
  have hLtEnd : reportHeaderBytes + used < reportHeaderBytes + (used + recordHeaderBytes + bs.length) := by
    unfold recordHeaderBytes; omega
  have hHdrRem : recordHeaderBytes ≤
      reportHeaderBytes + (used + recordHeaderBytes + bs.length) - (reportHeaderBytes + used) := by
    omega
  simp only [hLtEnd, hHdrRem, hRecLenRead, hLenNat, ↓reduceDIte]
  have hPayRem : bs.length ≤
      reportHeaderBytes + (used + recordHeaderBytes + bs.length) -
        (reportHeaderBytes + used + recordHeaderBytes) := by
    omega
  simp only [hPayRem, ↓reduceDIte, hSliceRead, hUtf8]
  rw [decodeReportRecords.eq_def]
  have hDone : ¬ (reportHeaderBytes + used + recordHeaderBytes + bs.length <
      reportHeaderBytes + (used + recordHeaderBytes + bs.length)) := by omega
  simp [hDone]

/-! ## 3. Adaptation and WP proofs of `resetFunction` and `appendBoundsFunction` -/

/-- Talos program for `ResidentPanicReport.resetFunction desc`. -/
def resetProgram (desc : Descriptor) : Wasm.Program := [
  .const (UInt32.ofNat desc.start), .const 0, .store32 (UInt32.ofNat usedOffset),
  .const (UInt32.ofNat desc.start), .const 0, .store32 (UInt32.ofNat overflowOffset),
  .ret]

theorem resetFunction_adapted {sm : Fir.Wasm.Module} {tf : Wasm.Function} {desc : Descriptor}
    (adapted : FirTalos.function sm (resetFunction desc) = .ok tf) :
    tf.body = resetProgram desc ++ FirTalos.functionTerminal sm (resetFunction desc) := by
  refine ResidentPrimitives.adaptedFunction_body_of_exact adapted ?_
  simp [resetFunction, resetProgram, u32, FirTalos.instructions, FirTalos.instruction,
    Bind.bind, Except.bind, pure, Except.pure]

/-- Executing `resetFunction desc` clears `used` and `overflow`, leaves all
bytes outside `[desc.start, desc.start + 8)` untouched, and establishes
`readPanicReports mem' desc = .ok (#[], false)`. -/
theorem resetFunction_runs {host : Type} {env : Wasm.HostEnv host} {module : Wasm.Module}
    {sm : Fir.Wasm.Module} {tf : Wasm.Function} {idx : Nat} {desc : Descriptor}
    {st : Wasm.Store host} {tail : List Wasm.Value}
    (adapted : FirTalos.function sm (resetFunction desc) = .ok tf)
    (notImport : module.imports[idx]? = none)
    (found : module.funcs[idx - module.imports.length]? = some tf)
    (fits : desc.finish ≤ st.mem.pages * wasmPageBytes)
    (hU32 : desc.finish ≤ UInt32.size)
    (headerRoom : reportHeaderBytes ≤ desc.byteLength) :
    Wasm.TerminatesWith env module idx st tail
      (fun final values =>
        values = tail ∧
        ∃ mem',
          final = { st with mem := mem' } ∧
          mem' = resetReportHeader st.mem desc ∧
          mem'.pages = st.mem.pages ∧
          (∀ addr : Nat, addr < desc.start ∨ desc.start + reportHeaderBytes ≤ addr →
            mem'.bytes addr = st.mem.bytes addr) ∧
          (∀ a : UInt32, a.toNat < desc.start ∨ desc.start + reportHeaderBytes ≤ a.toNat →
            mem'.read8 a = st.mem.read8 a) ∧
          readPanicReports mem' desc = .ok (#[], false)) := by
  obtain ⟨paramsEq, localsEq, resultsEq⟩ := FirTalos.Correctness.function_preserves_signature adapted
  apply FirTalos.Correctness.terminatesWith_of_wp_body_at notImport found
  rw [resetFunction_adapted adapted]
  have hParams : tf.params.length = 0 := by rw [paramsEq]; rfl
  have hLocals : tf.locals.map Wasm.ValueType.zero = [] := by rw [localsEq]; rfl
  have hResults : tf.results.length = 0 := by rw [resultsEq]; rfl
  have hStartNat : (UInt32.ofNat desc.start).toNat = desc.start := by
    apply UInt32.toNat_ofNat_of_lt'
    unfold Descriptor.finish reportHeaderBytes at *; omega
  have hBound0 : ¬ (UInt32.ofNat desc.start).toNat + (UInt32.ofNat usedOffset).toNat + 4 >
      st.mem.pages * 65536 := by
    rw [hStartNat, show (UInt32.ofNat usedOffset).toNat = 0 from rfl]
    unfold Descriptor.finish reportHeaderBytes wasmPageBytes at *; omega
  have hBound4 : ¬ (UInt32.ofNat desc.start).toNat + (UInt32.ofNat overflowOffset).toNat + 4 >
      st.mem.pages * 65536 := by
    rw [hStartNat, show (UInt32.ofNat overflowOffset).toNat = 4 from rfl]
    unfold Descriptor.finish reportHeaderBytes wasmPageBytes at *; omega
  simp only [Wasm.Function.numParams, hParams, Wasm.Function.toLocals, hLocals,
    List.take_zero, List.reverse_nil, resetProgram, List.cons_append, List.nil_append,
    Wasm.wp_const_cons, Wasm.wp_store32_cons, hBound0, hBound4, ite_false, Wasm.wp_ret_cons,
    ResidentMemoryRel.write32_pages]
  simp only [FirTalos.Correctness.FunctionBodyPost, Wasm.Function.numParams, hParams, hResults,
    List.take_zero, List.drop_zero, List.nil_append]
  have hAdd0 : UInt32.ofNat desc.start + UInt32.ofNat usedOffset = UInt32.ofNat desc.start := by
    simp [usedOffset]
  have hAdd4 : UInt32.ofNat desc.start + UInt32.ofNat overflowOffset =
      UInt32.ofNat (desc.start + overflowOffset) :=
    (UInt32.ofNat_add desc.start overflowOffset).symm
  rw [hAdd0, hAdd4]
  set mem' := (st.mem.write32 (UInt32.ofNat desc.start) 0).write32
    (UInt32.ofNat (desc.start + overflowOffset)) 0
  have hFlagNat : (UInt32.ofNat (desc.start + overflowOffset)).toNat = desc.start + overflowOffset := by
    apply UInt32.toNat_ofNat_of_lt'
    unfold Descriptor.finish reportHeaderBytes overflowOffset at *; omega
  have hFrameNat : ∀ addr : Nat, addr < desc.start ∨ desc.start + reportHeaderBytes ≤ addr →
      mem'.bytes addr = st.mem.bytes addr := by
    intro addr hOut
    have h2 : mem'.bytes addr = (st.mem.write32 (UInt32.ofNat desc.start) 0).bytes addr := by
      apply ResidentMemoryRel.bytes_write32_of_disjoint
      rw [hFlagNat]; unfold overflowOffset reportHeaderBytes at *; omega
    have h1 : (st.mem.write32 (UInt32.ofNat desc.start) 0).bytes addr = st.mem.bytes addr := by
      apply ResidentMemoryRel.bytes_write32_of_disjoint
      rw [hStartNat]; unfold reportHeaderBytes at *; omega
    rw [h2, h1]
  refine ⟨trivial, mem', rfl, ?_, rfl, hFrameNat, fun a hOut => hFrameNat a.toNat hOut, ?_⟩
  · simp [resetReportHeader, fits, mem']
  · apply readPanicReports_empty (mem := mem') fits headerRoom
    · rw [ResidentMemoryRel.read32_write32_disjoint _ _ _ _
        (by rw [hStartNat, hFlagNat]; unfold overflowOffset; omega)]
      exact ResidentMemoryRel.read32_write32_self st.mem _ 0
    · exact ResidentMemoryRel.read32_write32_self _ _ 0

/-- Talos program corresponding to `ResidentPanicReport.storeConstant`. -/
def storeConstantProgram (recIdx offset : Nat) : List UInt8 → Wasm.Program
  | b0 :: b1 :: b2 :: b3 :: b4 :: b5 :: b6 :: b7 :: rest =>
      let word := [b7, b6, b5, b4, b3, b2, b1, b0].foldl
        (fun (word : UInt64) byte => word <<< 8 ||| byte.toUInt64) 0
      [.localGet recIdx, .constI64 word, .store64 (UInt32.ofNat offset)] ++
        storeConstantProgram recIdx (offset + 8) rest
  | byte :: rest =>
      [.localGet recIdx, .const byte.toUInt32, .store8 (UInt32.ofNat offset)] ++
        storeConstantProgram recIdx (offset + 1) rest
  | [] => []

theorem storeConstant_adapted {sm : Fir.Wasm.Module} {f : Function}
    {labels : FirTalos.LabelContext} {recIdx : Nat}
    (found : FirTalos.findFVar? (f.params.toList ++ f.locals.toList) recordLocal = some recIdx)
    (offset : Nat) (bs : List UInt8) :
    FirTalos.instructions sm f labels (storeConstant offset bs) =
      .ok (storeConstantProgram recIdx offset bs) := by
  induction hLen : bs.length using Nat.strong_induction_on generalizing offset bs with
  | _ n ih =>
    match bs with
    | b0 :: b1 :: b2 :: b3 :: b4 :: b5 :: b6 :: b7 :: rest =>
      simp only [storeConstant, storeConstantProgram, u32]
      refine instructions_append ?_ (ih rest.length (by simp only [List.length_cons] at hLen; omega) _ _ rfl)
      simp [FirTalos.instructions, FirTalos.instruction, found,
        Bind.bind, Except.bind, pure, Except.pure]
    | [b0] =>
      simp [storeConstant, storeConstantProgram, u32, FirTalos.instructions, FirTalos.instruction,
        found, Bind.bind, Except.bind, pure, Except.pure]
    | [b0, b1] =>
      simp [storeConstant, storeConstantProgram, u32, FirTalos.instructions, FirTalos.instruction,
        found, Bind.bind, Except.bind, pure, Except.pure]
    | [b0, b1, b2] =>
      simp [storeConstant, storeConstantProgram, u32, FirTalos.instructions, FirTalos.instruction,
        found, Bind.bind, Except.bind, pure, Except.pure]
    | [b0, b1, b2, b3] =>
      simp [storeConstant, storeConstantProgram, u32, FirTalos.instructions, FirTalos.instruction,
        found, Bind.bind, Except.bind, pure, Except.pure]
    | [b0, b1, b2, b3, b4] =>
      simp [storeConstant, storeConstantProgram, u32, FirTalos.instructions, FirTalos.instruction,
        found, Bind.bind, Except.bind, pure, Except.pure]
    | [b0, b1, b2, b3, b4, b5] =>
      simp [storeConstant, storeConstantProgram, u32, FirTalos.instructions, FirTalos.instruction,
        found, Bind.bind, Except.bind, pure, Except.pure]
    | [b0, b1, b2, b3, b4, b5, b6] =>
      simp [storeConstant, storeConstantProgram, u32, FirTalos.instructions, FirTalos.instruction,
        found, Bind.bind, Except.bind, pure, Except.pure]
    | [] =>
      simp [storeConstant, storeConstantProgram, FirTalos.instructions, pure, Except.pure]

private theorem wp_storeConstant_byte {host : Type} {module : Wasm.Module} {env : Wasm.HostEnv host}
    {Q : Wasm.Assertion host} {st : Wasm.Store host} {locals : Wasm.Locals}
    {recIdx : Nat} {recAddr : UInt32} {vs : List Wasm.Value} {rest : Wasm.Program}
    (recFound : locals.get recIdx = some (.i32 recAddr))
    (offset : Nat) (byte : UInt8)
    (inBounds : recAddr.toNat + offset + 1 ≤ st.mem.pages * wasmPageBytes)
    (hU32 : recAddr.toNat + offset + 1 ≤ UInt32.size)
    (next : Wasm.wp module rest Q
      { st with mem := st.mem.writeBytes (recAddr.toNat + offset) [byte] }
      { locals with values := vs } env) :
    Wasm.wp module ([.localGet recIdx, .const byte.toUInt32, .store8 (UInt32.ofNat offset)] ++ rest) Q
      st { locals with values := vs } env := by
  simp only [List.cons_append, List.nil_append]
  have hGet : ({ locals with values := vs } : Wasm.Locals).get recIdx = some (.i32 recAddr) := by
    simpa using recFound
  have hOffNat : (UInt32.ofNat offset).toNat = offset := by
    apply UInt32.toNat_ofNat_of_lt'; omega
  have hBound : ¬ recAddr.toNat + (UInt32.ofNat offset).toNat + 1 > st.mem.pages * 65536 := by
    rw [hOffNat]; unfold wasmPageBytes at inBounds; omega
  have hAddrNat : (recAddr + UInt32.ofNat offset).toNat = recAddr.toNat + offset := by
    rw [UInt32.toNat_add, hOffNat, Nat.mod_eq_of_lt]; unfold UInt32.size at hU32; omega
  have hByteRound : byte.toUInt32.toUInt8 = byte := by
    apply UInt8.toNat_inj.mp
    rw [UInt32.toNat_toUInt8, UInt8.toNat_toUInt32, Nat.mod_eq_of_lt (by have := byte.toNat_lt; omega)]
  simp only [Wasm.wp_localGet_cons, hGet, Wasm.wp_const_cons, Wasm.wp_store8_cons,
    hBound, ite_false, hByteRound]
  rw [write8_eq_writeBytes, hAddrNat]
  exact next

theorem wp_storeConstant {host : Type} {module : Wasm.Module} {env : Wasm.HostEnv host}
    {Q : Wasm.Assertion host} {st : Wasm.Store host} {locals : Wasm.Locals}
    {recIdx : Nat} {recAddr : UInt32} {vs : List Wasm.Value} {rest : Wasm.Program}
    (recFound : locals.get recIdx = some (.i32 recAddr))
    (offset : Nat) (bs : List UInt8)
    (inBounds : recAddr.toNat + offset + bs.length ≤ st.mem.pages * wasmPageBytes)
    (hU32 : recAddr.toNat + offset + bs.length ≤ UInt32.size)
    (next : Wasm.wp module rest Q
      { st with mem := st.mem.writeBytes (recAddr.toNat + offset) bs }
      { locals with values := vs } env) :
    Wasm.wp module (storeConstantProgram recIdx offset bs ++ rest) Q
      st { locals with values := vs } env := by
  induction hLen : bs.length using Nat.strong_induction_on generalizing offset bs st with
  | _ n ih =>
    have stepByte : ∀ (byte : UInt8) (restBs : List UInt8),
        bs = byte :: restBs →
        storeConstantProgram recIdx offset (byte :: restBs) =
          [.localGet recIdx, .const byte.toUInt32, .store8 (UInt32.ofNat offset)] ++
            storeConstantProgram recIdx (offset + 1) restBs →
        Wasm.wp module (storeConstantProgram recIdx offset bs ++ rest) Q
          st { locals with values := vs } env := by
      intro byte restBs hBs hProg
      subst hBs
      rw [hProg, List.append_assoc]
      refine wp_storeConstant_byte recFound offset byte
        (by simp only [List.length_cons] at inBounds; omega)
        (by simp only [List.length_cons] at hU32; omega) ?_
      refine ih restBs.length (by simp only [List.length_cons] at hLen; omega)
        (offset + 1) restBs (st := { st with mem := st.mem.writeBytes (recAddr.toNat + offset) [byte] })
        (by simp only [writeBytes_pages]; simp only [List.length_cons] at inBounds; omega)
        (by simp only [List.length_cons] at hU32; omega) ?_ rfl
      have hApp : (st.mem.writeBytes (recAddr.toNat + offset) [byte]).writeBytes
          (recAddr.toNat + (offset + 1)) restBs =
          st.mem.writeBytes (recAddr.toNat + offset) (byte :: restBs) := by
        rw [show recAddr.toNat + (offset + 1) = (recAddr.toNat + offset) + [byte].length by rfl]
        exact writeBytes_append st.mem (recAddr.toNat + offset) [byte] restBs
      simpa only [hApp] using next
    match hEqBs : bs with
    | b0 :: b1 :: b2 :: b3 :: b4 :: b5 :: b6 :: b7 :: restBs =>
      subst hEqBs
      simp only [storeConstantProgram, List.cons_append, List.nil_append]
      have hGet : ({ locals with values := vs } : Wasm.Locals).get recIdx = some (.i32 recAddr) := by
        simpa using recFound
      have hOffNat : (UInt32.ofNat offset).toNat = offset := by
        apply UInt32.toNat_ofNat_of_lt'
        simp only [List.length_cons] at hU32; omega
      have hBound : ¬ recAddr.toNat + (UInt32.ofNat offset).toNat + 8 > st.mem.pages * 65536 := by
        rw [hOffNat]; unfold wasmPageBytes at inBounds
        simp only [List.length_cons] at inBounds; omega
      have hAddrNat : (recAddr + UInt32.ofNat offset).toNat = recAddr.toNat + offset := by
        rw [UInt32.toNat_add, hOffNat, Nat.mod_eq_of_lt]
        simp only [List.length_cons] at hU32; unfold UInt32.size at hU32; omega
      simp only [Wasm.wp_localGet_cons, hGet, Wasm.wp_constI64_cons, Wasm.wp_store64_cons,
        hBound, ite_false]
      have hW64 : st.mem.write64 (recAddr + UInt32.ofNat offset)
          ([b7, b6, b5, b4, b3, b2, b1, b0].foldl
            (fun (word : UInt64) byte => word <<< 8 ||| byte.toUInt64) 0) =
          st.mem.writeBytes (recAddr.toNat + offset) [b0, b1, b2, b3, b4, b5, b6, b7] := by
        rw [write64_pack8, hAddrNat]
      rw [hW64]
      let mem' := st.mem.writeBytes (recAddr.toNat + offset) [b0, b1, b2, b3, b4, b5, b6, b7]
      refine ih restBs.length (by simp only [List.length_cons] at hLen; omega)
        (offset + 8) restBs (st := { st with mem := mem' })
        (by simp only [mem', writeBytes_pages]; simp only [List.length_cons] at inBounds; omega)
        (by simp only [List.length_cons] at hU32; omega) ?_ rfl
      have hApp : mem'.writeBytes (recAddr.toNat + (offset + 8)) restBs =
          st.mem.writeBytes (recAddr.toNat + offset) (b0 :: b1 :: b2 :: b3 :: b4 :: b5 :: b6 :: b7 :: restBs) := by
        rw [show recAddr.toNat + (offset + 8) =
            (recAddr.toNat + offset) + [b0, b1, b2, b3, b4, b5, b6, b7].length by rfl]
        exact writeBytes_append st.mem (recAddr.toNat + offset)
          [b0, b1, b2, b3, b4, b5, b6, b7] restBs
      simpa only [hApp] using next
    | [b0] => rw [← hEqBs]; exact stepByte b0 [] hEqBs rfl
    | [b0, b1] => rw [← hEqBs]; exact stepByte b0 [b1] hEqBs rfl
    | [b0, b1, b2] => rw [← hEqBs]; exact stepByte b0 [b1, b2] hEqBs rfl
    | [b0, b1, b2, b3] => rw [← hEqBs]; exact stepByte b0 [b1, b2, b3] hEqBs rfl
    | [b0, b1, b2, b3, b4] => rw [← hEqBs]; exact stepByte b0 [b1, b2, b3, b4] hEqBs rfl
    | [b0, b1, b2, b3, b4, b5] => rw [← hEqBs]; exact stepByte b0 [b1, b2, b3, b4, b5] hEqBs rfl
    | [b0, b1, b2, b3, b4, b5, b6] => rw [← hEqBs]; exact stepByte b0 [b1, b2, b3, b4, b5, b6] hEqBs rfl
    | [] =>
      subst hEqBs
      simpa [storeConstantProgram, writeBytes_nil] using next

/-- Talos program for `ResidentPanicReport.appendBoundsFunction desc`. -/
def appendBoundsProgram (desc : Descriptor) : Wasm.Program :=
  let bs := boundsMessage.toUTF8.toList
  let hdr : Wasm.Instruction := .const (UInt32.ofNat desc.start)
  let setOverflow : Wasm.Program := [hdr, .const 1, .store32 (UInt32.ofNat overflowOffset), .ret]
  [hdr, .load32 (UInt32.ofNat overflowOffset), .iff 0 0 [.ret] [],
   hdr, .load32 (UInt32.ofNat usedOffset), .localSet 0,
   .const (UInt32.ofNat desc.capacity), .localGet 0, .sub, .localSet 1,
   .localGet 1, .const (UInt32.ofNat recordHeaderBytes), .ltU, .iff 0 0 setOverflow [],
   .localGet 1, .const (UInt32.ofNat recordHeaderBytes), .sub,
   .const (UInt32.ofNat bs.length), .ltU, .iff 0 0 setOverflow [],
   .localGet 0, .const (UInt32.ofNat (desc.start + reportHeaderBytes)), .add, .localSet 2] ++
  (storeConstantProgram 2 recordHeaderBytes bs ++
  [.localGet 2, .const (UInt32.ofNat bs.length), .store32 0,
   hdr, .localGet 0, .const (UInt32.ofNat recordHeaderBytes), .add,
   .const (UInt32.ofNat bs.length), .add, .store32 (UInt32.ofNat usedOffset), .ret])

theorem appendBoundsFunction_adapted {sm : Fir.Wasm.Module} {tf : Wasm.Function} {desc : Descriptor}
    (adapted : FirTalos.function sm (appendBoundsFunction desc) = .ok tf) :
    tf.body = appendBoundsProgram desc ++ FirTalos.functionTerminal sm (appendBoundsFunction desc) := by
  refine ResidentPrimitives.adaptedFunction_body_of_exact adapted ?_
  have hLocs : (appendBoundsFunction desc).params.toList ++ (appendBoundsFunction desc).locals.toList =
      [(usedLocal, .uint32), (remainingLocal, .uint32), (recordLocal, .uint32)] := rfl
  have l0 : FirTalos.findFVar? ((appendBoundsFunction desc).params.toList ++
      (appendBoundsFunction desc).locals.toList) usedLocal = some 0 := by rw [hLocs]; decide
  have l1 : FirTalos.findFVar? ((appendBoundsFunction desc).params.toList ++
      (appendBoundsFunction desc).locals.toList) remainingLocal = some 1 := by rw [hLocs]; decide
  have l2 : FirTalos.findFVar? ((appendBoundsFunction desc).params.toList ++
      (appendBoundsFunction desc).locals.toList) recordLocal = some 2 := by rw [hLocs]; decide
  have hBody : (appendBoundsFunction desc).body =
      ([.i32Const .uint32 (u32 desc.start), .i32Load .uint32 (u32 overflowOffset), .ifElse [.ret] [],
        .i32Const .uint32 (u32 desc.start), .i32Load .uint32 (u32 usedOffset), .localSet usedLocal,
        .i32Const .uint32 (u32 desc.capacity), .localGet usedLocal, .i32Sub, .localSet remainingLocal,
        .localGet remainingLocal, .i32Const .uint32 (u32 recordHeaderBytes), .i32LtU,
        .ifElse [.i32Const .uint32 (u32 desc.start), .i32Const .uint32 1,
          .i32Store .uint32 (u32 overflowOffset), .ret] [],
        .localGet remainingLocal, .i32Const .uint32 (u32 recordHeaderBytes), .i32Sub,
        .i32Const .uint32 (u32 boundsMessage.toUTF8.toList.length), .i32LtU,
        .ifElse [.i32Const .uint32 (u32 desc.start), .i32Const .uint32 1,
          .i32Store .uint32 (u32 overflowOffset), .ret] [],
        .localGet usedLocal, .i32Const .uint32 (u32 (desc.start + reportHeaderBytes)), .i32Add,
        .localSet recordLocal] ++
      (storeConstant recordHeaderBytes boundsMessage.toUTF8.toList ++
      [.localGet recordLocal, .i32Const .uint32 (u32 boundsMessage.toUTF8.toList.length),
        .i32Store .uint32 0,
        .i32Const .uint32 (u32 desc.start), .localGet usedLocal,
        .i32Const .uint32 (u32 recordHeaderBytes), .i32Add,
        .i32Const .uint32 (u32 boundsMessage.toUTF8.toList.length), .i32Add,
        .i32Store .uint32 (u32 usedOffset), .ret])) := by
    simp [appendBoundsFunction, appendRecord, appendRecord.header, appendRecord.overflowWhen]
  rw [hBody]
  unfold appendBoundsProgram
  refine instructions_append ?_ (instructions_append (storeConstant_adapted l2 _ _) ?_)
  · simp [FirTalos.instructions, FirTalos.instruction, u32, l0, l1, l2,
      Bind.bind, Except.bind, pure, Except.pure]
  · simp [FirTalos.instructions, FirTalos.instruction, u32, l0, l2,
      Bind.bind, Except.bind, pure, Except.pure]

/-- Exact post-call panic-report state after calling `appendBoundsFunction desc`
from a buffer initially decoding to `(msgs, overflow)` with `used` payload bytes. -/
def PanicReportNext (desc : Descriptor) (msgs : Array Observed) (overflow : Bool)
    (used : Nat) (mem' : Wasm.Mem) : Prop :=
  if overflow then
    readPanicReports mem' desc = .ok (msgs, true)
  else if used + recordHeaderBytes + boundsMessage.utf8ByteSize ≤ desc.capacity then
    readPanicReports mem' desc = .ok (msgs.push (.report boundsMessage), false)
  else
    readPanicReports mem' desc = .ok (msgs, true)

/-- Low-level correctness of `appendBoundsFunction desc`:
terminates preserving stack `tail`, all non-memory store fields, `mem.pages`,
every byte outside `[desc.start, desc.finish)`, and updating `readPanicReports`
exactly according to `PanicReportNext`. -/
theorem appendBoundsFunction_runs {host : Type} {env : Wasm.HostEnv host} {module : Wasm.Module}
    {sm : Fir.Wasm.Module} {tf : Wasm.Function} {idx : Nat} {desc : Descriptor}
    {st : Wasm.Store host} {tail : List Wasm.Value}
    {msgs : Array Observed} {overflow : Bool}
    (adapted : FirTalos.function sm (appendBoundsFunction desc) = .ok tf)
    (notImport : module.imports[idx]? = none)
    (found : module.funcs[idx - module.imports.length]? = some tf)
    (hU32 : desc.finish ≤ UInt32.size)
    (hRead : readPanicReports st.mem desc = .ok (msgs, overflow)) :
    Wasm.TerminatesWith env module idx st tail
      (fun final values =>
        values = tail ∧
        ∃ mem',
          final = { st with mem := mem' } ∧
          mem'.pages = st.mem.pages ∧
          (∀ addr : Nat, addr < desc.start ∨ desc.finish ≤ addr →
            mem'.bytes addr = st.mem.bytes addr) ∧
          (∀ a : UInt32, a.toNat < desc.start ∨ desc.finish ≤ a.toNat →
            mem'.read8 a = st.mem.read8 a) ∧
          PanicReportNext desc msgs overflow
            (st.mem.read32 (UInt32.ofNat desc.start)).toNat mem') := by
  have hv := reportHeaderValid_of_readPanicReports hRead
  obtain ⟨paramsEq, localsEq, resultsEq⟩ := FirTalos.Correctness.function_preserves_signature adapted
  apply FirTalos.Correctness.terminatesWith_of_wp_body_at notImport found
  rw [appendBoundsFunction_adapted adapted]
  have hParams : tf.params.length = 0 := by rw [paramsEq]; rfl
  have hLocals : tf.locals.map Wasm.ValueType.zero = [.i32 0, .i32 0, .i32 0] := by
    rw [localsEq]; rfl
  have hResults : tf.results.length = 0 := by rw [resultsEq]; rfl
  have hStartNat : (UInt32.ofNat desc.start).toNat = desc.start := by
    apply UInt32.toNat_ofNat_of_lt'
    have := hv.headerRoom; unfold Descriptor.finish reportHeaderBytes at *; omega
  have hFlagNat : (UInt32.ofNat (desc.start + overflowOffset)).toNat = desc.start + overflowOffset := by
    apply UInt32.toNat_ofNat_of_lt'
    have := hv.headerRoom; unfold Descriptor.finish reportHeaderBytes overflowOffset at *; omega
  have hBound0 : ¬ (UInt32.ofNat desc.start).toNat + (UInt32.ofNat usedOffset).toNat + 4 >
      st.mem.pages * 65536 := by
    rw [hStartNat, show (UInt32.ofNat usedOffset).toNat = 0 from rfl]
    have := hv.fits; have := hv.headerRoom
    unfold Descriptor.finish reportHeaderBytes wasmPageBytes at *; omega
  have hBound4 : ¬ (UInt32.ofNat desc.start).toNat + (UInt32.ofNat overflowOffset).toNat + 4 >
      st.mem.pages * 65536 := by
    rw [hStartNat, show (UInt32.ofNat overflowOffset).toNat = 4 from rfl]
    have := hv.fits; have := hv.headerRoom
    unfold Descriptor.finish reportHeaderBytes wasmPageBytes at *; omega
  have hAdd0 : UInt32.ofNat desc.start + UInt32.ofNat usedOffset = UInt32.ofNat desc.start := by
    simp [usedOffset]
  have hAdd4 : UInt32.ofNat desc.start + UInt32.ofNat overflowOffset =
      UInt32.ofNat (desc.start + overflowOffset) :=
    (UInt32.ofNat_add desc.start overflowOffset).symm
  simp only [Wasm.Function.numParams, hParams, Wasm.Function.toLocals, hLocals,
    List.take_zero, List.reverse_nil, appendBoundsProgram, List.append_assoc,
    List.cons_append, List.nil_append, Wasm.wp_const_cons, Wasm.wp_load32_cons,
    hBound4, ite_false, hAdd4]
  apply Wasm.wp_iff_cons rfl
  cases overflow with
  | true =>
    have hFlagOne : st.mem.read32 (UInt32.ofNat (desc.start + overflowOffset)) = 1 := by
      have hOv := hv.overflowEq
      rw [eq_comm, beq_iff_eq] at hOv
      apply UInt32.toNat_inj.mp; simpa using hOv
    rw [hFlagOne, ite_eq_left (by decide)]
    simp only [Wasm.wp_ret_cons, FirTalos.Correctness.FunctionBodyPost, Wasm.Function.numParams,
      hParams, hResults, List.take_zero, List.drop_zero, List.nil_append]
    exact ⟨trivial, st.mem, rfl, rfl, fun _ _ => rfl, fun _ _ => rfl, by
      simpa [PanicReportNext] using hRead⟩
  | false =>
    have hFlagZero : st.mem.read32 (UInt32.ofNat (desc.start + overflowOffset)) = 0 := by
      have hOv := hv.overflowEq
      have hLe := hv.flagLe
      apply UInt32.toNat_inj.mp
      simp only [UInt32.toNat_zero]
      by_cases h1 : (st.mem.read32 (UInt32.ofNat (desc.start + overflowOffset))).toNat = 1
      · rw [h1] at hOv; cases hOv
      · omega
    rw [hFlagZero, ite_eq_right (by decide)]
    simp only [Wasm.wp_nil, List.take_zero, List.drop_zero, List.nil_append]
    set usedW := st.mem.read32 (UInt32.ofNat desc.start)
    set used := usedW.toNat
    have hCapNat : (UInt32.ofNat desc.capacity).toNat = desc.capacity := by
      apply UInt32.toNat_ofNat_of_lt'
      have := hv.headerRoom; unfold Descriptor.finish Descriptor.capacity reportHeaderBytes at *
      omega
    have hUsedLe : used ≤ desc.capacity := hv.usedLe
    have hRemNat : (UInt32.ofNat desc.capacity - usedW).toNat = desc.capacity - used := by
      have hLe : usedW ≤ UInt32.ofNat desc.capacity := by
        rw [UInt32.le_iff_toNat_le, hCapNat]; exact hUsedLe
      rw [UInt32.toNat_sub_of_le (UInt32.ofNat desc.capacity) usedW hLe, hCapNat]
    have hSub4_lt_iff :
        (UInt32.ofNat desc.capacity - usedW < UInt32.ofNat recordHeaderBytes) ↔
          desc.capacity - used < recordHeaderBytes := by
      rw [UInt32.lt_iff_toNat_lt, hRemNat, show (UInt32.ofNat recordHeaderBytes).toNat = 4 from rfl]
      rfl
    simp only [Wasm.wp_const_cons, Wasm.wp_load32_cons, hBound0, ite_false, hAdd0,
      Wasm.wp_localSet_cons, Wasm.Locals.set?, Wasm.wp_localGet_cons, Wasm.Locals.get,
      List.length_nil, List.length_cons, Nat.zero_add, Nat.sub_zero, Nat.not_lt_zero,
      Nat.zero_lt_succ, Nat.succ_lt_succ_iff,
      ite_true, List.set, List.getElem?_cons_zero, List.getElem?_cons_succ,
      Wasm.wp_sub_cons, Wasm.wp_ltU_cons]
    apply Wasm.wp_iff_cons rfl
    by_cases hLt4 : desc.capacity - used < recordHeaderBytes
    · have hLt4W : UInt32.ofNat desc.capacity - usedW < UInt32.ofNat recordHeaderBytes :=
        hSub4_lt_iff.mpr hLt4
      change Wasm.wp module
        (if (if UInt32.ofNat desc.capacity - usedW < UInt32.ofNat recordHeaderBytes then (1 : UInt32) else 0) ≠ 0
         then _ else _) _ _ _ _
      rw [ite_eq_left (c := UInt32.ofNat desc.capacity - usedW < UInt32.ofNat recordHeaderBytes) hLt4W,
        ite_eq_left (by decide)]
      simp only [Wasm.wp_const_cons, Wasm.wp_store32_cons, hBound4, ite_false, hAdd4,
        Wasm.wp_ret_cons, FirTalos.Correctness.FunctionBodyPost, Wasm.Function.numParams,
        hParams, hResults, List.take_zero, List.drop_zero, List.nil_append]
      set mem' := st.mem.write32 (UInt32.ofNat (desc.start + overflowOffset)) 1
      have hFrameNat : ∀ addr : Nat, addr < desc.start ∨ desc.finish ≤ addr →
          mem'.bytes addr = st.mem.bytes addr := by
        intro addr hOut
        apply ResidentMemoryRel.bytes_write32_of_disjoint
        rw [hFlagNat]; have := hv.headerRoom
        unfold Descriptor.finish reportHeaderBytes overflowOffset at *; omega
      refine ⟨trivial, mem', rfl, rfl, hFrameNat, fun a hOut => hFrameNat a.toNat hOut, ?_⟩
      have hNoFit : ¬ (used + recordHeaderBytes + boundsMessage.utf8ByteSize ≤ desc.capacity) := by
        omega
      simp only [PanicReportNext, Bool.false_eq_true, ↓reduceIte, hNoFit]
      exact readPanicReports_set_overflow hRead hU32
    · have hGe4W : ¬ (UInt32.ofNat desc.capacity - usedW < UInt32.ofNat recordHeaderBytes) :=
        fun h => hLt4 (hSub4_lt_iff.mp h)
      change Wasm.wp module
        (if (if UInt32.ofNat desc.capacity - usedW < UInt32.ofNat recordHeaderBytes then (1 : UInt32) else 0) ≠ 0
         then _ else _) _ _ _ _
      rw [ite_eq_right (c := UInt32.ofNat desc.capacity - usedW < UInt32.ofNat recordHeaderBytes) hGe4W,
        ite_eq_right (by decide)]
      simp only [Wasm.wp_nil, List.take_zero, List.drop_zero, List.nil_append,
        Wasm.wp_localGet_cons, Wasm.Locals.get, List.length_nil, List.length_cons,
        Nat.zero_add, Nat.sub_zero, Nat.not_lt_zero, Nat.zero_lt_succ, Nat.succ_lt_succ_iff,
        ite_true, ite_false, List.getElem?_cons_zero, List.getElem?_cons_succ,
        Wasm.wp_const_cons, Wasm.wp_sub_cons, Wasm.wp_ltU_cons]
      have hRem4Nat : (UInt32.ofNat desc.capacity - usedW - UInt32.ofNat recordHeaderBytes).toNat =
          desc.capacity - used - recordHeaderBytes := by
        have hLe4 : UInt32.ofNat recordHeaderBytes ≤ UInt32.ofNat desc.capacity - usedW := by
          rw [UInt32.le_iff_toNat_le, hRemNat,
            show (UInt32.ofNat recordHeaderBytes).toNat = recordHeaderBytes from rfl]; omega
        rw [UInt32.toNat_sub_of_le (UInt32.ofNat desc.capacity - usedW)
            (UInt32.ofNat recordHeaderBytes) hLe4, hRemNat,
          show (UInt32.ofNat recordHeaderBytes).toNat = recordHeaderBytes from rfl]
      have hBsLenNat : (UInt32.ofNat boundsMessage.toUTF8.toList.length).toNat =
          boundsMessage.toUTF8.toList.length := by
        rw [boundsMessage_size.1]; decide
      have hLtMsg_iff :
          (UInt32.ofNat desc.capacity - usedW - UInt32.ofNat recordHeaderBytes <
            UInt32.ofNat boundsMessage.toUTF8.toList.length) ↔
            desc.capacity - used - recordHeaderBytes < boundsMessage.toUTF8.toList.length := by
        rw [UInt32.lt_iff_toNat_lt, hRem4Nat, hBsLenNat]
      apply Wasm.wp_iff_cons rfl
      by_cases hLtMsg : desc.capacity - used - recordHeaderBytes < boundsMessage.toUTF8.toList.length
      · have hLtMsgW := hLtMsg_iff.mpr hLtMsg
        rw [ite_eq_left (c := UInt32.ofNat desc.capacity - usedW - UInt32.ofNat recordHeaderBytes <
            UInt32.ofNat boundsMessage.toUTF8.toList.length) hLtMsgW, ite_eq_left (by decide)]
        simp only [Wasm.wp_const_cons, Wasm.wp_store32_cons, hBound4, ite_false, hAdd4,
          Wasm.wp_ret_cons, FirTalos.Correctness.FunctionBodyPost, Wasm.Function.numParams,
          hParams, hResults, List.take_zero, List.drop_zero, List.nil_append]
        set mem' := st.mem.write32 (UInt32.ofNat (desc.start + overflowOffset)) 1
        have hFrameNat : ∀ addr : Nat, addr < desc.start ∨ desc.finish ≤ addr →
            mem'.bytes addr = st.mem.bytes addr := by
          intro addr hOut
          apply ResidentMemoryRel.bytes_write32_of_disjoint
          rw [hFlagNat]; have := hv.headerRoom
          unfold Descriptor.finish reportHeaderBytes overflowOffset at *; omega
        refine ⟨trivial, mem', rfl, rfl, hFrameNat, fun a hOut => hFrameNat a.toNat hOut, ?_⟩
        have hNoFit : ¬ (used + recordHeaderBytes + boundsMessage.utf8ByteSize ≤ desc.capacity) := by
          rw [boundsMessage_size.2]; rw [boundsMessage_size.1] at hLtMsg; omega
        simp only [PanicReportNext, Bool.false_eq_true, ↓reduceIte, hNoFit]
        exact readPanicReports_set_overflow hRead hU32
      · have hGeMsgW := fun h => hLtMsg (hLtMsg_iff.mp h)
        rw [ite_eq_right (c := UInt32.ofNat desc.capacity - usedW - UInt32.ofNat recordHeaderBytes <
            UInt32.ofNat boundsMessage.toUTF8.toList.length) hGeMsgW, ite_eq_right (by decide)]
        have hRoom : used + recordHeaderBytes + boundsMessage.toUTF8.toList.length ≤ desc.capacity := by
          omega
        simp only [Wasm.wp_nil, List.take_zero, List.drop_zero, List.nil_append,
          Wasm.wp_localGet_cons, Wasm.Locals.get, List.length_nil, List.length_cons,
          Nat.zero_add, Nat.sub_zero, Nat.not_lt_zero, Nat.zero_lt_succ, Nat.succ_lt_succ_iff,
          ite_true, ite_false, List.set, List.getElem?_cons_zero,
          Wasm.wp_const_cons, Wasm.wp_add_cons, Wasm.wp_localSet_cons, Wasm.Locals.set?]
        have hRecEq : UInt32.ofNat (desc.start + reportHeaderBytes) + usedW =
            UInt32.ofNat (desc.start + reportHeaderBytes + used) := by
          apply UInt32.toNat_inj.mp
          have hHdrRoom := hv.headerRoom
          have hSumLt : desc.start + reportHeaderBytes + used < UInt32.size := by
            unfold Descriptor.finish Descriptor.capacity reportHeaderBytes recordHeaderBytes at *
            rw [boundsMessage_size.1] at hRoom; omega
          rw [UInt32.toNat_add,
            UInt32.toNat_ofNat_of_lt' (by omega),
            UInt32.toNat_ofNat_of_lt' hSumLt,
            Nat.mod_eq_of_lt (by unfold UInt32.size at hSumLt; omega)]
        have hRecNat : (UInt32.ofNat (desc.start + reportHeaderBytes + used)).toNat =
            desc.start + reportHeaderBytes + used := by
          apply UInt32.toNat_ofNat_of_lt'
          have hHdrRoom := hv.headerRoom
          unfold Descriptor.finish Descriptor.capacity reportHeaderBytes recordHeaderBytes at *
          rw [boundsMessage_size.1] at hRoom; omega
        rw [hRecEq]
        refine wp_storeConstant (st := st)
          (locals := ⟨[], [.i32 usedW, .i32 (UInt32.ofNat desc.capacity - usedW),
            .i32 (UInt32.ofNat (desc.start + reportHeaderBytes + used))], []⟩)
          (recIdx := 2) (recAddr := UInt32.ofNat (desc.start + reportHeaderBytes + used))
          (vs := []) (by rfl) recordHeaderBytes boundsMessage.toUTF8.toList
          (by
            rw [hRecNat]; have := hv.fits; have := hv.headerRoom
            unfold Descriptor.finish Descriptor.capacity at *; omega)
          (by
            rw [hRecNat]; have := hv.headerRoom
            unfold Descriptor.finish Descriptor.capacity at *; omega) ?_
        rw [hRecNat]
        set m1 := st.mem.writeBytes (desc.start + reportHeaderBytes + used + recordHeaderBytes)
          boundsMessage.toUTF8.toList
        have hBoundRec : ¬ (UInt32.ofNat (desc.start + reportHeaderBytes + used)).toNat +
            (0 : UInt32).toNat + 4 > st.mem.pages * 65536 := by
          rw [hRecNat, show (0 : UInt32).toNat = 0 from rfl]
          have := hv.fits; have := hv.headerRoom
          unfold Descriptor.finish Descriptor.capacity recordHeaderBytes wasmPageBytes at *; omega
        have hRecAdd0 : UInt32.ofNat (desc.start + reportHeaderBytes + used) + 0 =
            UInt32.ofNat (desc.start + reportHeaderBytes + used) := by
          simp
        have hM1Pages : m1.pages = st.mem.pages := rfl
        simp only [Wasm.wp_localGet_cons, Wasm.Locals.get, List.length_nil, List.length_cons,
          Nat.zero_add, Nat.sub_zero, Nat.not_lt_zero, Nat.lt_add_one,
          Nat.zero_lt_succ, ite_true, ite_false,
          List.getElem?_cons_zero, List.getElem?_cons_succ, Wasm.wp_const_cons,
          Wasm.wp_store32_cons, hM1Pages, hBoundRec, hRecAdd0, Wasm.wp_add_cons,
          ResidentMemoryRel.write32_pages,
          hBound0, hAdd0, Wasm.wp_ret_cons, FirTalos.Correctness.FunctionBodyPost,
          Wasm.Function.numParams, hParams, hResults, List.take_zero, List.drop_zero,
          List.nil_append]
        have hNewUsedEq : UInt32.ofNat boundsMessage.toUTF8.toList.length +
            (UInt32.ofNat recordHeaderBytes + usedW) =
            UInt32.ofNat (used + recordHeaderBytes + boundsMessage.toUTF8.toList.length) := by
          apply UInt32.toNat_inj.mp
          have hSumLt : used + recordHeaderBytes + boundsMessage.toUTF8.toList.length < UInt32.size := by
            have := hv.headerRoom; unfold Descriptor.finish Descriptor.capacity reportHeaderBytes at *; omega
          rw [UInt32.toNat_add, UInt32.toNat_add, hBsLenNat,
            show (UInt32.ofNat recordHeaderBytes).toNat = recordHeaderBytes from rfl,
            UInt32.toNat_ofNat_of_lt' hSumLt,
            Nat.mod_eq_of_lt (by unfold UInt32.size at *; omega),
            Nat.mod_eq_of_lt (by unfold UInt32.size at *; omega)]
          omega
        rw [hNewUsedEq]
        obtain ⟨hPages, hFrameNat, hReports⟩ :=
          readPanicReports_append_record hRead hU32 boundsMessage_fromUTF8 hRoom
        refine ⟨trivial, _, rfl, hPages, hFrameNat, fun a hOut => hFrameNat a.toNat hOut, ?_⟩
        have hFit : used + recordHeaderBytes + boundsMessage.utf8ByteSize ≤ desc.capacity := by
          rw [boundsMessage_size.2]; rw [boundsMessage_size.1] at hRoom; exact hRoom
        simpa only [PanicReportNext, Bool.false_eq_true, ↓reduceIte, hFit] using hReports

/-- Specialized corollary: when `overflow = false` and the record fits,
`appendBoundsFunction desc` appends `.report boundsMessage` and keeps `overflow = false`. -/
theorem appendBoundsFunction_runs_fit {host : Type} {env : Wasm.HostEnv host} {module : Wasm.Module}
    {sm : Fir.Wasm.Module} {tf : Wasm.Function} {idx : Nat} {desc : Descriptor}
    {st : Wasm.Store host} {tail : List Wasm.Value} {msgs : Array Observed}
    (adapted : FirTalos.function sm (appendBoundsFunction desc) = .ok tf)
    (notImport : module.imports[idx]? = none)
    (found : module.funcs[idx - module.imports.length]? = some tf)
    (hU32 : desc.finish ≤ UInt32.size)
    (hRead : readPanicReports st.mem desc = .ok (msgs, false))
    (hFit : (st.mem.read32 (UInt32.ofNat desc.start)).toNat + recordHeaderBytes +
      boundsMessage.utf8ByteSize ≤ desc.capacity) :
    Wasm.TerminatesWith env module idx st tail
      (fun final values =>
        values = tail ∧
        ∃ mem',
          final = { st with mem := mem' } ∧
          mem'.pages = st.mem.pages ∧
          (∀ addr : Nat, addr < desc.start ∨ desc.finish ≤ addr →
            mem'.bytes addr = st.mem.bytes addr) ∧
          readPanicReports mem' desc = .ok (msgs.push (.report boundsMessage), false)) := by
  refine terminatesWith_mono (appendBoundsFunction_runs adapted notImport found hU32 hRead) ?_
  rintro final values ⟨rfl, mem', rfl, hPages, hFrame, _, hNext⟩
  simp only [PanicReportNext, Bool.false_eq_true, ↓reduceIte, hFit] at hNext
  exact ⟨rfl, mem', rfl, hPages, hFrame, hNext⟩

/-- Specialized corollary: when `overflow = false` and the record does not fit,
`appendBoundsFunction desc` preserves the prefix `msgs` and sets `overflow = true`. -/
theorem appendBoundsFunction_runs_overflow {host : Type} {env : Wasm.HostEnv host} {module : Wasm.Module}
    {sm : Fir.Wasm.Module} {tf : Wasm.Function} {idx : Nat} {desc : Descriptor}
    {st : Wasm.Store host} {tail : List Wasm.Value} {msgs : Array Observed}
    (adapted : FirTalos.function sm (appendBoundsFunction desc) = .ok tf)
    (notImport : module.imports[idx]? = none)
    (found : module.funcs[idx - module.imports.length]? = some tf)
    (hU32 : desc.finish ≤ UInt32.size)
    (hRead : readPanicReports st.mem desc = .ok (msgs, false))
    (hNoFit : desc.capacity < (st.mem.read32 (UInt32.ofNat desc.start)).toNat +
      recordHeaderBytes + boundsMessage.utf8ByteSize) :
    Wasm.TerminatesWith env module idx st tail
      (fun final values =>
        values = tail ∧
        ∃ mem',
          final = { st with mem := mem' } ∧
          mem'.pages = st.mem.pages ∧
          (∀ addr : Nat, addr < desc.start ∨ desc.finish ≤ addr →
            mem'.bytes addr = st.mem.bytes addr) ∧
          readPanicReports mem' desc = .ok (msgs, true)) := by
  refine terminatesWith_mono (appendBoundsFunction_runs adapted notImport found hU32 hRead) ?_
  rintro final values ⟨rfl, mem', rfl, hPages, hFrame, _, hNext⟩
  have hNot : ¬ ((st.mem.read32 (UInt32.ofNat desc.start)).toNat +
      recordHeaderBytes + boundsMessage.utf8ByteSize ≤ desc.capacity) := by omega
  simp only [PanicReportNext, Bool.false_eq_true, ↓reduceIte, hNot] at hNext
  exact ⟨rfl, mem', rfl, hPages, hFrame, hNext⟩

/-- Specialized corollary: when `overflow = true`, `appendBoundsFunction desc` is a no-op
preserving `readPanicReports mem' desc = .ok (msgs, true)`. -/
theorem appendBoundsFunction_runs_already_overflow {host : Type} {env : Wasm.HostEnv host}
    {module : Wasm.Module} {sm : Fir.Wasm.Module} {tf : Wasm.Function} {idx : Nat}
    {desc : Descriptor} {st : Wasm.Store host} {tail : List Wasm.Value} {msgs : Array Observed}
    (adapted : FirTalos.function sm (appendBoundsFunction desc) = .ok tf)
    (notImport : module.imports[idx]? = none)
    (found : module.funcs[idx - module.imports.length]? = some tf)
    (hU32 : desc.finish ≤ UInt32.size)
    (hRead : readPanicReports st.mem desc = .ok (msgs, true)) :
    Wasm.TerminatesWith env module idx st tail
      (fun final values =>
        values = tail ∧
        ∃ mem',
          final = { st with mem := mem' } ∧
          mem'.pages = st.mem.pages ∧
          (∀ addr : Nat, addr < desc.start ∨ desc.finish ≤ addr →
            mem'.bytes addr = st.mem.bytes addr) ∧
          readPanicReports mem' desc = .ok (msgs, true)) := by
  refine terminatesWith_mono (appendBoundsFunction_runs adapted notImport found hU32 hRead) ?_
  rintro final values ⟨rfl, mem', rfl, hPages, hFrame, _, hNext⟩
  simp only [PanicReportNext, ↓reduceIte] at hNext
  exact ⟨rfl, mem', rfl, hPages, hFrame, hNext⟩

/-! ## 4. Heap-relation preservation under report-range updates -/

/-- Synchronize a W6 `MemoryState`'s finite byte array from a `Wasm.Mem` of the
same page count, keeping `heapCursor` unchanged. -/
def syncMemoryBytes (t : MemoryState) (mem : Wasm.Mem) : MemoryState :=
  { t with memory := Array.ofFn fun (i : Fin t.memory.size) => mem.bytes i.val }

@[simp] theorem syncMemoryBytes_heapCursor (t : MemoryState) (mem : Wasm.Mem) :
    (syncMemoryBytes t mem).heapCursor = t.heapCursor := rfl

@[simp] theorem syncMemoryBytes_size (t : MemoryState) (mem : Wasm.Mem) :
    (syncMemoryBytes t mem).memory.size = t.memory.size := by
  simp [syncMemoryBytes]

theorem syncMemoryBytes_residentMemoryRel {t : MemoryState} {mem : Wasm.Mem}
    (hSize : t.memory.size = mem.pages * wasmPageBytes)
    (hLe : t.memory.size ≤ UInt32.size) :
    ResidentMemoryRel (syncMemoryBytes t mem) mem where
  size_eq := by simpa [syncMemoryBytes] using hSize
  size_le := by simpa [syncMemoryBytes] using hLe
  byte_eq := by
    intro addr inBounds
    simp only [syncMemoryBytes, Array.size_ofFn] at inBounds
    simp [syncMemoryBytes]

theorem syncMemoryBytes_readByte_eq {t : MemoryState} {mem₀ mem : Wasm.Mem} {addr : Nat}
    (hRel : ResidentMemoryRel t mem₀)
    (hByte : mem.bytes addr = mem₀.bytes addr) :
    (syncMemoryBytes t mem).memory.readByte addr = t.memory.readByte addr := by
  unfold LinearMemory.readByte
  by_cases hIn : addr < t.memory.size
  · have hIn' : addr < (syncMemoryBytes t mem).memory.size := by simpa using hIn
    rw [Array.getElem?_eq_getElem hIn', Array.getElem?_eq_getElem hIn]
    simp only [syncMemoryBytes, Array.getElem_ofFn, hByte, hRel.byte_eq addr hIn]
  · have hOut' : ¬ addr < (syncMemoryBytes t mem).memory.size := by simpa using hIn
    rw [Array.getElem?_eq_none (Nat.le_of_not_lt hOut'),
      Array.getElem?_eq_none (Nat.le_of_not_lt hIn)]
    simp [syncMemoryBytes]

/-- Any memory update that leaves `heapCursor`, `memory.size`, and all bytes
at or above `bound` unchanged preserves `HeapRel`, `LiveMappedHeapRel`, and
`CanonicalHeaders` whenever the frontier and all mapped live objects lie at or
above `bound`. -/
theorem preserve_liveMappedHeapRel_of_disjoint_update
    {tables : ClosureTables} {h : Spec.Heap .bits32} {t t' : MemoryState} {am : AddrMap}
    {bound : Nat}
    (rel : LiveMappedHeapRel tables h t am)
    (hCursorAbove : bound ≤ t.heapCursor)
    (hAddrsAbove : ∀ l addr, am l = some addr → bound ≤ addr.value)
    (hCursorEq : t'.heapCursor = t.heapCursor)
    (hSizeEq : t'.memory.size = t.memory.size)
    (hBytesAbove : ∀ addr, bound ≤ addr → t'.memory.readByte addr = t.memory.readByte addr) :
    LiveMappedHeapRel tables h t' am := by
  have hFrontier : t'.FrontierInvariant := {
    cursorAligned := by rw [hCursorEq]; exact rel.1.frontier.cursorAligned
    cursorInBounds := by rw [hCursorEq, hSizeEq]; exact rel.1.frontier.cursorInBounds
    unusedZero := by
      intro addr hLo hHi
      have hHi0 : addr < t.memory.size := by omega
      have hLo0 : t.heapCursor ≤ addr := by omega
      have hReadEq := hBytesAbove addr (by omega)
      simp only [LinearMemory.readByte, Array.getElem?_eq_getElem hHi,
        Array.getElem?_eq_getElem hHi0, Except.ok.injEq] at hReadEq
      rw [Array.getElem?_eq_getElem hHi, hReadEq, ← Array.getElem?_eq_getElem hHi0]
      exact rel.1.frontier.unusedZero addr hLo0 hHi0 }
  have hReadHdr : ∀ l addr hdr, am l = some addr →
      (t.readLiveHeader addr = .ok hdr ↔ t'.readLiveHeader addr = .ok hdr) := by
    intro l addr hdr hMap
    have hGe := hAddrsAbove l addr hMap
    constructor
    · intro hOk
      exact readLiveHeader_of_bytes_eq (Nat.le_of_eq hSizeEq.symm) hOk
        (fun off lo _ => hBytesAbove off (by omega))
    · intro hOk
      exact readLiveHeader_of_bytes_eq (Nat.le_of_eq hSizeEq) hOk
        (fun off lo _ => (hBytesAbove off (by omega)).symm)
  refine ⟨{
    frontier := hFrontier
    cursorPos := by rw [hCursorEq]; exact rel.1.cursorPos
    domainBound := rel.1.domainBound
    live := by
      intro l cell hAt hLive
      obtain ⟨addr, hMap, hHeap, hCell⟩ := rel.1.live l cell hAt hLive
      have hGe := hAddrsAbove l addr hMap
      refine ⟨addr, hMap, hHeap, hCell.of_bytes_eq (.refl _) (Nat.le_of_eq hCursorEq.symm)
        (Nat.le_of_eq hSizeEq.symm) (fun hdr _ off lo _ => hBytesAbove off (by omega))⟩
    disjoint := by
      intro l₁ l₂ c₁ c₂ a₁ a₂ h₁ h₂ hNe at₁ live₁ at₂ live₂ map₁ map₂ r₁ r₂
      exact rel.1.disjoint l₁ l₂ c₁ c₂ a₁ a₂ h₁ h₂ hNe at₁ live₁ at₂ live₂ map₁ map₂
        ((hReadHdr l₁ a₁ h₁ map₁).mpr r₁) ((hReadHdr l₂ a₂ h₂ map₂).mpr r₂) },
    rel.2⟩

theorem preserve_canonicalHeaders_of_disjoint_update
    {h : Spec.Heap .bits32} {t t' : MemoryState} {am : AddrMap} {bound low : Nat}
    (canonical : CanonicalFrom low h t am)
    (hAddrsAbove : ∀ l addr, am l = some addr → bound ≤ addr.value)
    (hCursorEq : t'.heapCursor = t.heapCursor)
    (hSizeEq : t'.memory.size = t.memory.size)
    (hBytesAbove : ∀ addr, bound ≤ addr → t'.memory.readByte addr = t.memory.readByte addr) :
    CanonicalFrom low h t' am where
  cursor := by rw [hCursorEq]; exact canonical.cursor
  header l c addr hdr atCell alive map read' := by
    have hGe := hAddrsAbove l addr map
    have read : t.readLiveHeader addr = .ok hdr :=
      readLiveHeader_of_bytes_eq (Nat.le_of_eq hSizeEq) read'
        (fun off lo _ => (hBytesAbove off (by omega)).symm)
    obtain ⟨base, exact, zero⟩ := canonical.header l c addr hdr atCell alive map read
    exact ⟨base, exactWords_of_bytes_eq exact (fun off lo _ => hBytesAbove off (by omega)), zero⟩

/-- The relation stays, with the same released blocks, when only bytes of the report range change. -/
theorem preserve_binaryHeapRel_of_disjoint_update
    {art : BinaryArtifact} {blocks : ReleasedBlockIndex} {h : Spec.Heap .bits32} {t t' : MemoryState} {am : AddrMap}
    {desc : Descriptor}
    (rel : BinaryBlocks art blocks h t am)
    (hRoom : linkedReportFinish art.linked + floorBytes < wordModulus)
    (hDescLe : desc.finish ≤ linkedReportFinish art.linked)
    (hCursorEq : t'.heapCursor = t.heapCursor)
    (hSizeEq : t'.memory.size = t.memory.size)
    (hBytesBelow : ∀ addr, addr < heapBase → t'.memory.readByte addr = t.memory.readByte addr)
    (hBytesAbove : ∀ addr, desc.finish ≤ addr → t'.memory.readByte addr = t.memory.readByte addr) :
    BinaryBlocks art blocks h t' am := by
  obtain ⟨hLive, hDisj⟩ := rel
  obtain ⟨hCursorGe, hCursorLt, hSizeLe, hAddrsGe, hFree, hCanon, hNum⟩ := hDisj hRoom
  refine ⟨preserve_liveMappedHeapRel_of_disjoint_update hLive
      (Nat.le_trans hDescLe hCursorGe)
      (fun l a map => Nat.le_trans hDescLe (hAddrsGe l a map))
      hCursorEq hSizeEq hBytesAbove, ?_⟩
  intro _
  exact ⟨by rw [hCursorEq]; exact hCursorGe, by rw [hCursorEq]; exact hCursorLt,
    by rw [hSizeEq]; exact hSizeLe, hAddrsGe,
    hFree.frame hLive.1 (linkedReportFinish_ge_heapBase _) hCursorGe hAddrsGe hCursorEq (Nat.le_of_eq hSizeEq.symm)
      (fun addr place _ => place.elim (hBytesBelow addr) fun ge => hBytesAbove addr (Nat.le_trans hDescLe ge)),
    preserve_canonicalHeaders_of_disjoint_update hCanon (fun l a map => Nat.le_trans hDescLe (hAddrsGe l a map))
      hCursorEq hSizeEq hBytesAbove,
    hNum.of_kept hLive.1 fun l _ a _ _ _ map read => readLiveHeader_of_bytes_eq (Nat.le_of_eq hSizeEq.symm) read
      fun off lo _ => hBytesAbove off (Nat.le_trans (Nat.le_trans hDescLe (hAddrsGe l a map)) lo)⟩

/-- Corollary: `resetFunction desc` preserves `BinaryBlocks`, `LiveMappedHeapRel`,
`CanonicalHeaders`, and resets `readPanicReports` to `.ok (#[], false)`. -/
theorem resetFunction_preserves_binaryHeapRel {host : Type} {env : Wasm.HostEnv host}
    {module : Wasm.Module} {sm : Fir.Wasm.Module} {tf : Wasm.Function} {idx : Nat}
    {art : BinaryArtifact} {blocks : ReleasedBlockIndex} {desc : Descriptor} {h : Spec.Heap .bits32} {s : MemoryState}
    {am : AddrMap} {st : Wasm.Store host} {tail : List Wasm.Value}
    (adapted : FirTalos.function sm (resetFunction desc) = .ok tf)
    (notImport : module.imports[idx]? = none)
    (found : module.funcs[idx - module.imports.length]? = some tf)
    (rel : BinaryBlocks art blocks h s am)
    (canonical : CanonicalHeaders h s am)
    (memory : ResidentMemoryRel s st.mem)
    (hRoom : linkedReportFinish art.linked + floorBytes < wordModulus)
    (hDescGe : heapBase ≤ desc.start)
    (hDescLe : desc.finish ≤ linkedReportFinish art.linked)
    (fits : desc.finish ≤ st.mem.pages * wasmPageBytes)
    (hU32 : desc.finish ≤ UInt32.size)
    (headerRoom : reportHeaderBytes ≤ desc.byteLength) :
    Wasm.TerminatesWith env module idx st tail
      (fun final values =>
        values = tail ∧
        ∃ mem' s',
          final = { st with mem := mem' } ∧
          ResidentMemoryRel s' mem' ∧
          BinaryBlocks art blocks h s' am ∧
          CanonicalHeaders h s' am ∧
          readPanicReports mem' desc = .ok (#[], false)) := by
  refine terminatesWith_mono
    (resetFunction_runs adapted notImport found fits hU32 headerRoom) ?_
  rintro final values ⟨rfl, mem', rfl, _, hPages, hFrame, _, hEmpty⟩
  let s' := syncMemoryBytes s mem'
  have hRel' : ResidentMemoryRel s' mem' :=
    syncMemoryBytes_residentMemoryRel (by rw [hPages]; exact memory.size_eq) memory.size_le
  have hBytesAbove : ∀ addr, desc.finish ≤ addr → s'.memory.readByte addr = s.memory.readByte addr := by
    intro addr hGe
    apply syncMemoryBytes_readByte_eq memory
    apply hFrame
    right; unfold Descriptor.finish at *; omega
  have hBytesBelow : ∀ addr, addr < heapBase → s'.memory.readByte addr = s.memory.readByte addr := by
    intro addr hLt
    apply syncMemoryBytes_readByte_eq memory
    apply hFrame
    left; omega
  have ⟨_, hDisj⟩ := rel
  obtain ⟨_, _, _, hAddrsGe, _⟩ := hDisj hRoom
  refine ⟨rfl, mem', s', rfl, hRel',
    preserve_binaryHeapRel_of_disjoint_update rel hRoom hDescLe rfl
      (syncMemoryBytes_size s mem') hBytesBelow hBytesAbove,
    preserve_canonicalHeaders_of_disjoint_update canonical
      (fun l a map => Nat.le_trans hDescLe (hAddrsGe l a map)) rfl
      (syncMemoryBytes_size s mem') hBytesAbove,
    hEmpty⟩

/-! ## 5. `ResidentArrayBang.Reports` instantiation and end-to-end composition -/

theorem readPanicReports_of_residentMemoryRel_eq {s t : MemoryState} {m₁ m₂ : Wasm.Mem}
    {desc : Descriptor} {msgs : Array Observed} {overflow : Bool}
    (rel₁ : ResidentMemoryRel s m₁) (rel₂ : ResidentMemoryRel t m₂)
    (hSize : t.memory.size = s.memory.size)
    (hU32 : desc.finish ≤ UInt32.size)
    (hRead : readPanicReports m₁ desc = .ok (msgs, overflow))
    (hBytes : ∀ addr, desc.start ≤ addr → addr < desc.finish →
      t.memory.readByte addr = s.memory.readByte addr) :
    readPanicReports m₂ desc = .ok (msgs, overflow) ∧
    m₂.read32 (UInt32.ofNat desc.start) = m₁.read32 (UInt32.ofNat desc.start) := by
  have hv := reportHeaderValid_of_readPanicReports hRead
  have hFits : desc.finish ≤ s.memory.size := by rw [rel₁.size_eq]; exact hv.fits
  have hPages : m₂.pages = m₁.pages := by
    have h1 := rel₁.size_eq
    have h2 := rel₂.size_eq
    have hPos : 0 < wasmPageBytes := by decide
    have hMul : m₂.pages * wasmPageBytes = m₁.pages * wasmPageBytes := by omega
    exact Nat.eq_of_mul_eq_mul_right hPos hMul
  have hMemBytes : ∀ addr, desc.start ≤ addr → addr < desc.finish → m₂.bytes addr = m₁.bytes addr := by
    intro addr lo hi
    have hInS : addr < s.memory.size := by omega
    have hInT : addr < t.memory.size := by omega
    have hEq := hBytes addr lo hi
    simp only [LinearMemory.readByte, Array.getElem?_eq_getElem hInS,
      Array.getElem?_eq_getElem hInT, Except.ok.injEq] at hEq
    rw [rel₂.byte_eq addr hInT, rel₁.byte_eq addr hInS, hEq]
  refine ⟨by rw [readPanicReports_congr hPages hU32 hMemBytes, hRead], ?_⟩
  apply read32_of_bytes_eq
  intro k hk
  have hStartNat : (UInt32.ofNat desc.start).toNat = desc.start := by
    apply UInt32.toNat_ofNat_of_lt'
    have := hv.headerRoom; unfold Descriptor.finish reportHeaderBytes at *; omega
  rw [hStartNat]
  apply hMemBytes <;> (have := hv.headerRoom; unfold Descriptor.finish reportHeaderBytes at *; omega)

/-- Direct instantiation of `ResidentArrayBang.Reports` for `appendBoundsFunction desc`:
from any store satisfying `Holds st t` (where `t` agrees with `s` on `[desc.start, desc.finish)`
and `st.mem` initially decodes to `(msgs, overflow)`), calling `appendBoundsFunction desc`
terminates with an updated `Wasm.Mem` and synchronized `MemoryState` `t'` satisfying
`ResidentMemoryRel t' mem'`, exact frame outside `[desc.start, desc.finish)`, and
`PanicReportNext`. -/
theorem appendBounds_reports {host : Type} {env : Wasm.HostEnv host} {module : Wasm.Module}
    {sm : Fir.Wasm.Module} {tr : Wasm.Function} {rep : Nat} {desc : Descriptor}
    {st : Wasm.Store host} {s t : MemoryState} {msgs : Array Observed} {overflow : Bool}
    (adapted : FirTalos.function sm (appendBoundsFunction desc) = .ok tr)
    (notImport : module.imports[rep]? = none)
    (found : module.funcs[rep - module.imports.length]? = some tr)
    (memory : ResidentMemoryRel s st.mem)
    (hSize : t.memory.size = s.memory.size)
    (hRangeEq : ∀ addr, desc.start ≤ addr → addr < desc.finish →
      t.memory.readByte addr = s.memory.readByte addr)
    (hU32 : desc.finish ≤ UInt32.size)
    (hRead : readPanicReports st.mem desc = .ok (msgs, overflow)) :
    Reports env module (some rep) (Holds st t)
      (fun final =>
        ∃ mem' t',
          final = { st with mem := mem' } ∧
          mem'.pages = st.mem.pages ∧
          ResidentMemoryRel t' mem' ∧
          t'.heapCursor = t.heapCursor ∧
          t'.memory.size = t.memory.size ∧
          (∀ addr : Nat, addr < desc.start ∨ desc.finish ≤ addr →
            t'.memory.readByte addr = t.memory.readByte addr) ∧
          PanicReportNext desc msgs overflow
            (st.mem.read32 (UInt32.ofNat desc.start)).toNat mem') := by
  intro mid hHolds tail
  obtain ⟨midMem, rfl, hMidRel⟩ := hHolds
  obtain ⟨hMidRead, hMidUsed⟩ :=
    readPanicReports_of_residentMemoryRel_eq memory hMidRel hSize hU32 hRead hRangeEq
  have hMidPages : midMem.pages = st.mem.pages := by
    have h1 := memory.size_eq
    have h2 := hMidRel.size_eq
    have hPos : 0 < wasmPageBytes := by decide
    have hMul : midMem.pages * wasmPageBytes = st.mem.pages * wasmPageBytes := by omega
    exact Nat.eq_of_mul_eq_mul_right hPos hMul
  refine terminatesWith_mono
    (appendBoundsFunction_runs (st := { st with mem := midMem }) adapted notImport found hU32 hMidRead) ?_
  rintro final values ⟨rfl, mem', rfl, hPages, hFrame, _, hNext⟩
  let t' := syncMemoryBytes t mem'
  have hRel' : ResidentMemoryRel t' mem' :=
    syncMemoryBytes_residentMemoryRel (by rw [hPages]; exact hMidRel.size_eq) hMidRel.size_le
  refine ⟨rfl, mem', t', rfl, by rw [hPages, hMidPages], hRel', rfl, syncMemoryBytes_size t mem', ?_, ?_⟩
  · intro addr hOut
    exact syncMemoryBytes_readByte_eq hMidRel (hFrame addr hOut)
  · simpa only [hMidUsed] using hNext

/-- Instantiation of `ResidentArrayBang.Reports` that additionally preserves
`BinaryBlocks`, `LiveMappedHeapRel`, and `CanonicalHeaders` on the synchronized
post-report `MemoryState`. -/
theorem appendBounds_reports_binaryHeapRel {host : Type} {env : Wasm.HostEnv host}
    {module : Wasm.Module} {sm : Fir.Wasm.Module} {tr : Wasm.Function} {rep : Nat}
    {art : BinaryArtifact} {blocks : ReleasedBlockIndex} {desc : Descriptor} {h' : Spec.Heap .bits32}
    {st : Wasm.Store host} {s t : MemoryState} {am : AddrMap}
    {msgs : Array Observed} {overflow : Bool}
    (adapted : FirTalos.function sm (appendBoundsFunction desc) = .ok tr)
    (notImport : module.imports[rep]? = none)
    (found : module.funcs[rep - module.imports.length]? = some tr)
    (memory : ResidentMemoryRel s st.mem)
    (relT : BinaryBlocks art blocks h' t am)
    (canonicalT : CanonicalHeaders h' t am)
    (hRoom : linkedReportFinish art.linked + floorBytes < wordModulus)
    (hDescGe : heapBase ≤ desc.start)
    (hDescLe : desc.finish ≤ linkedReportFinish art.linked)
    (hSize : t.memory.size = s.memory.size)
    (hRangeEq : ∀ addr, desc.start ≤ addr → addr < desc.finish →
      t.memory.readByte addr = s.memory.readByte addr)
    (hU32 : desc.finish ≤ UInt32.size)
    (hRead : readPanicReports st.mem desc = .ok (msgs, overflow)) :
    Reports env module (some rep) (Holds st t)
      (fun final =>
        ∃ mem' t',
          final = { st with mem := mem' } ∧
          mem'.pages = st.mem.pages ∧
          ResidentMemoryRel t' mem' ∧
          BinaryBlocks art blocks h' t' am ∧
          CanonicalHeaders h' t' am ∧
          PanicReportNext desc msgs overflow
            (st.mem.read32 (UInt32.ofNat desc.start)).toNat mem') := by
  intro mid hHolds tail
  refine terminatesWith_mono
    (appendBounds_reports adapted notImport found memory hSize hRangeEq hU32 hRead mid hHolds tail) ?_
  rintro final values ⟨rfl, mem', t', rfl, hPages, hRel', hCursorEq, hSizeEq, hFrame, hNext⟩
  have ⟨_, hDisj⟩ := relT
  obtain ⟨_, _, _, hAddrsGe, _⟩ := hDisj hRoom
  have hBytesAbove : ∀ addr, desc.finish ≤ addr → t'.memory.readByte addr = t.memory.readByte addr :=
    fun addr hGe => hFrame addr (Or.inr hGe)
  exact ⟨rfl, mem', t', rfl, hPages, hRel',
    preserve_binaryHeapRel_of_disjoint_update relT hRoom hDescLe hCursorEq hSizeEq
      (fun addr hLt => hFrame addr (Or.inl (Nat.lt_of_lt_of_le hLt hDescGe))) hBytesAbove,
    preserve_canonicalHeaders_of_disjoint_update canonicalT
      (fun l a map => Nat.le_trans hDescLe (hAddrsGe l a map)) hCursorEq hSizeEq hBytesAbove,
    hNext⟩

/-- `incrementReference` preserves `heapCursor`, `memory.size`, and every byte
strictly below `bound` whenever any heap object it modifies lies at or above `bound`. -/
theorem incrementReference_preserves_below {s t : MemoryState} {obj : Word32}
    {amt : Nat} {check : Bool} {bound : Nat}
    (hInc : incrementReference s obj amt check = .ok t)
    (hAbove : obj.classify = .heap → bound ≤ obj.value) :
    t.heapCursor = s.heapCursor ∧
    t.memory.size = s.memory.size ∧
    (∀ addr < bound, t.memory.readByte addr = s.memory.readByte addr) := by
  unfold incrementReference at hInc
  cases hClass : obj.classify with
  | immediate =>
    simp only [hClass] at hInc
    split at hInc
    · simp only [Pure.pure, Except.pure, Except.ok.injEq] at hInc
      subst hInc; exact ⟨rfl, rfl, fun _ _ => rfl⟩
    · simp [throw, throwThe, MonadExceptOf.throw] at hInc
  | sentinel =>
    simp only [hClass] at hInc
    split at hInc
    · simp only [Pure.pure, Except.pure, Except.ok.injEq] at hInc
      subst hInc; exact ⟨rfl, rfl, fun _ _ => rfl⟩
    · simp [throw, throwThe, MonadExceptOf.throw] at hInc
  | invalid =>
    simp [hClass, throw, throwThe, MonadExceptOf.throw] at hInc
  | heap =>
    simp only [hClass, Bind.bind, Except.bind, liftMemory] at hInc
    cases hRead : s.readLiveHeader obj with
    | error e => simp [hRead] at hInc
    | ok hdr =>
      simp only [hRead] at hInc
      have hGe := hAbove hClass
      have hMin := (MemoryState.PrefixExtension.readLiveHeader_facts s obj hdr hRead).2.2.2.1
      have hInside := (MemoryState.PrefixExtension.readLiveHeader_facts s obj hdr hRead).2.2.2.2.2
      have hHdrBound : obj.value + headerBytes ≤ s.memory.size := by omega
      have hWrite : ∀ (newHdr : Header), writeLiveHeader s obj newHdr = .ok t →
          t.heapCursor = s.heapCursor ∧ t.memory.size = s.memory.size ∧
          (∀ addr < bound, t.memory.readByte addr = s.memory.readByte addr) := by
        intro newHdr hW
        unfold writeLiveHeader at hW
        simp only [Bind.bind, Except.bind, Pure.pure, Except.pure, liftMemory] at hW
        cases hHW : Header.write s.memory obj newHdr with
        | error e => simp [hHW] at hW
        | ok mem' =>
          simp only [hHW, Except.ok.injEq] at hW
          subst hW
          refine ⟨rfl, Header.write_preserves_size s.memory mem' obj newHdr hHdrBound hHW, ?_⟩
          intro addr hLt
          exact Header.readByte_of_write_eq_ok_other s.memory mem' obj newHdr addr hHdrBound hHW
            (Or.inl (by omega))
      split at hInc
      · split at hInc
        · simp only [Pure.pure, Except.pure, Except.ok.injEq] at hInc
          subst hInc; exact ⟨rfl, rfl, fun _ _ => rfl⟩
        · simp [throw, throwThe, MonadExceptOf.throw] at hInc
      · split at hInc
        · simp only [Pure.pure, Except.pure, Except.ok.injEq] at hInc
          subst hInc; exact ⟨rfl, rfl, fun _ _ => rfl⟩
        · split at hInc
          · exact hWrite _ hInc
          · exact hWrite _ hInc

/-- The host step `arrayAnswer s w (.item (!owned) (.word32 v) r) = .ok x t z event`
under `BinaryBlocks` and `CanonicalHeaders` preserves `BinaryBlocks`,
`CanonicalHeaders`, `memory.size`, `heapCursor`, and all bytes below
`linkedReportFinish art.linked` (for some post-step heap `h'`). -/
theorem arrayAnswer_preserves_binaryHeapRel_and_reportRange
    {art : BinaryArtifact} {blocks : ReleasedBlockIndex} {h : Spec.Heap .bits32} {s t : MemoryState} {am : AddrMap}
    {w z : Nat} {x : ConcreteValue} {event : Option Observed} {v : Word32}
    {r : Option String} {owned : Bool}
    (rel : BinaryBlocks art blocks h s am)
    (canonical : CanonicalHeaders h s am)
    (hRoom : linkedReportFinish art.linked + floorBytes < wordModulus)
    (val : ∃ y, SpecValueRel am (.word32 v) y ∧ y.matchesType .tobject = true)
    (answer : arrayAnswer s w (.item (!owned) (.word32 v) r) = .ok x t z event) :
    ∃ h',
      BinaryBlocks art blocks h' t am ∧
      CanonicalHeaders h' t am ∧
      t.heapCursor = s.heapCursor ∧
      t.memory.size = s.memory.size ∧
      (∀ addr < linkedReportFinish art.linked, t.memory.readByte addr = s.memory.readByte addr) := by
  cases owned with
  | false =>
    simp only [Bool.not_false, arrayAnswer, TargetReply.ok.injEq] at answer
    obtain ⟨rfl, rfl, rfl, rfl⟩ := answer
    exact ⟨h, rel, canonical, rfl, rfl, fun _ _ => rfl⟩
  | true =>
    simp only [Bool.not_true, arrayAnswer] at answer
    split at answer
    case h_2 => cases answer
    next t' hInc =>
    simp only [TargetReply.ok.injEq] at answer
    obtain ⟨rfl, rfl, rfl, rfl⟩ := answer
    obtain ⟨y, hVal, hTy⟩ := val
    have hObj : SpecObjectRel am v y := by
      cases hVal with
      | tagged p b => exact .tagged p b
      | heap l _ map heap => exact .heap l v map heap
      | erased => exact .erased
      | _ => cases hTy
    obtain ⟨hLive, hDisj⟩ := rel
    obtain ⟨hCursorGe, hCursorLt, hSizeLe, hAddrsGe, hFree, hCanon, hNum⟩ := hDisj hRoom
    have hAbove : v.classify = .heap → linkedReportFinish art.linked ≤ v.value := by
      intro hHeap
      cases hObj with
      | heap l _ map _ => exact hAddrsGe l v map
      | tagged p b => simp at hHeap
      | erased => simp at hHeap
    obtain ⟨hCursorEq, hSizeEq, hBytesBelow⟩ :=
      incrementReference_preserves_below hInc hAbove
    have hRetains : ∃ h', Spec.retains h y 1 true = .ok h' := by
      cases hObj with
      | heap l _ map _ =>
        obtain ⟨d, cell, live⟩ := hLive.2 l v map
        refine ⟨h.setIfInBounds l (d.retain 1), ?_⟩
        simp [Spec.retains, Spec.ensure, Spec.live, Spec.need, cell, live,
          Bind.bind, Except.bind, Pure.pure, Except.pure]
      | tagged =>
        exact ⟨h, by simp [Spec.retains, Spec.ensure, Bind.bind, Except.bind, Pure.pure, Except.pure]⟩
      | erased =>
        exact ⟨h, by simp [Spec.retains, Spec.ensure, Bind.bind, Except.bind, Pure.pure, Except.pure]⟩
    obtain ⟨h', hStep⟩ := hRetains
    obtain ⟨hHeap', hCan'⟩ := canonical.inc_value hLive.1 hObj hStep hInc
    have hFree' : ReleasedBlocks (linkedReportFinish art.linked) h' t' am blocks := by
      obtain ⟨t₂, hInc₂, _, _, hNext⟩ := hLive.1.inc_value_with
        (ReleasedBlocks.stable (linkedReportFinish_ge_heapBase _) hAddrsGe) hFree hObj hStep
      cases hInc.symm.trans hInc₂
      exact hNext
    have hNum' : Numbers h' t' am := by
      obtain ⟨t₂, hInc₂, _, _, hNext⟩ := hLive.1.inc_value_with (I := fun h s => Numbers h s am)
        Numbers.stable hNum hObj hStep
      cases hInc.symm.trans hInc₂
      exact hNext
    have hLiveMap' : ∀ l addr, am l = some addr → Spec.LiveAt h' l := by
      intro l addr map
      obtain ⟨d, cell, live⟩ := hLive.2 l addr map
      have hPos : decide (1 > 0) = true := rfl
      cases hObj with
      | tagged =>
        simp only [Spec.retains, Spec.ensure, Bind.bind, Except.bind, Pure.pure, Except.pure,
          hPos, ite_true, Except.ok.injEq] at hStep
        subst hStep; exact ⟨d, cell, live⟩
      | erased =>
        simp only [Spec.retains, Spec.ensure, Bind.bind, Except.bind, Pure.pure, Except.pure,
          hPos, ite_true, Except.ok.injEq] at hStep
        subst hStep; exact ⟨d, cell, live⟩
      | heap l0 _ map0 _ =>
        obtain ⟨d0, cell0, live0⟩ := hLive.2 l0 v map0
        simp only [Spec.retains, Spec.ensure, Spec.live, Spec.need, cell0, live0,
          Bind.bind, Except.bind, Pure.pure, Except.pure, hPos, ite_true,
          Except.ok.injEq] at hStep
        subst hStep
        have lt0 := (Array.getElem?_eq_some_iff.mp cell0).1
        by_cases hEq : l = l0
        · subst hEq
          refine ⟨d0.retain 1, array_getElem?_setIfInBounds_same h _ lt0, ?_⟩
          simp only [Spec.HeapCell.retain, live0, Bool.not_true, Bool.false_or]
          split
          · exact live0
          · split <;> rfl
        · exact ⟨d, (array_getElem?_setIfInBounds_other h _ hEq).trans cell, live⟩
    refine ⟨h', ⟨⟨hHeap', hLiveMap'⟩, fun _ => ⟨by rw [hCursorEq]; exact hCursorGe,
      by rw [hCursorEq]; exact hCursorLt, by rw [hSizeEq]; exact hSizeLe, hAddrsGe,
      hFree', hCan'.weaken, hNum'⟩⟩,
      hCan', hCursorEq, hSizeEq, hBytesBelow⟩

/-- **End-to-end Tier 3 composition with `ResidentArrayBang.bang_implements`:**
for both `Array.get!InternalBorrowed` (`owned = false`) and `Array.get!Internal`
(`owned = true`), checked or unchecked, with `appendBoundsFunction desc` installed
at `rep`:
- When the access is in bounds (`event = none`), the emitted function returns the
  element and leaves linear memory related to the host state `t` (preserving
  `BinaryBlocks` and `CanonicalHeaders`, with panic reports unchanged).
- When the access is out of bounds (`event = some (.report boundsMessage)`),
  the emitted function returns the default value `d`, preserves `BinaryBlocks`,
  `LiveMappedHeapRel`, and `CanonicalHeaders` on a synchronized `MemoryState` `t'`
  related by `ResidentMemoryRel t' mem'`, and updates `readPanicReports mem' desc`
  according to `PanicReportNext` (appending `boundsMessage` when room remains,
  or setting overflow while preserving the committed prefix). -/
theorem bang_implements_with_panicReport {host : Type} {env : Wasm.HostEnv host}
    {module : Wasm.Module} {sm : Fir.Wasm.Module} {tf tr : Wasm.Function}
    {idx inc rep : Nat} {checked owned : Bool} {declaration : Name}
    {art : BinaryArtifact} {blocks : ReleasedBlockIndex} {desc : Descriptor}
    {m : Spec.Module} {q : Request .bits32} {h : Spec.Heap .bits32}
    {s t : MemoryState} {am : AddrMap} {args : Array ConcreteValue} {x : ConcreteValue}
    {w z : Nat} {event : Option Observed} {st : Wasm.Store host}
    {tail : List Wasm.Value} {msgs : Array Observed} {overflow : Bool}
    (op : readOp q.name = some (.bang (!owned)))
    (index : q.params.toList[3]?.map paramType = some .tobject)
    (wf : q.wellFormed m)
    (rel : BinaryBlocks art blocks h s am)
    (canonical : CanonicalHeaders h s am)
    (large : LargeNaturals h)
    (memory : ResidentMemoryRel s st.mem)
    (vals : TraceRel (SpecValueRel am) args q.args)
    (answer : arrayHost m q.name args s w = .ok x t z event)
    (adapted : FirTalos.function sm
      (bang checked owned declaration (some appendBoundsName)) = .ok tf)
    (increment : owned = true → HasIncrement sm module inc)
    (reportResolved : FirTalos.callIndex? sm (.declaration appendBoundsName) = some rep)
    (reportAdapted : FirTalos.function sm (appendBoundsFunction desc) = .ok tr)
    (notImport : module.imports[idx]? = none)
    (found : module.funcs[idx - module.imports.length]? = some tf)
    (repNotImport : module.imports[rep]? = none)
    (repFound : module.funcs[rep - module.imports.length]? = some tr)
    (hRoom : linkedReportFinish art.linked + floorBytes < wordModulus)
    (hDescGe : heapBase ≤ desc.start)
    (hDescLe : desc.finish ≤ linkedReportFinish art.linked)
    (hU32 : desc.finish ≤ UInt32.size)
    (hRead : readPanicReports st.mem desc = .ok (msgs, overflow)) :
    z = w ∧ ∃ e d a i v,
      args.toList = [e, .word32 d, .word32 a, .word32 i] ∧ x = .word32 v ∧
      ((event = none ∧ ∃ h',
          BinaryBlocks art blocks h' t am ∧
          CanonicalHeaders h' t am ∧
          ∀ erased, Wasm.TerminatesWith env module idx st
            (.i32 (UInt32.ofNat i.value) :: .i32 (UInt32.ofNat a.value) ::
              .i32 (UInt32.ofNat d.value) :: erased :: tail)
            (fun final values =>
              Holds st t final ∧
              readPanicReports final.mem desc = .ok (msgs, overflow) ∧
              values = .i32 (UInt32.ofNat v.value) :: tail)) ∨
        (event = some (.report boundsMessage) ∧ v = d ∧ ∃ h',
          ∀ erased, Wasm.TerminatesWith env module idx st
            (.i32 (UInt32.ofNat i.value) :: .i32 (UInt32.ofNat a.value) ::
              .i32 (UInt32.ofNat d.value) :: erased :: tail)
            (fun final values =>
              (∃ mem' t',
                final = { st with mem := mem' } ∧
                mem'.pages = st.mem.pages ∧
                ResidentMemoryRel t' mem' ∧
                BinaryBlocks art blocks h' t' am ∧
                CanonicalHeaders h' t' am ∧
                PanicReportNext desc msgs overflow
                  (st.mem.read32 (UInt32.ofNat desc.start)).toNat mem') ∧
              values = .i32 (UInt32.ofNat d.value) :: tail))) := by
  have hReportMap : (some appendBoundsName).map
      (fun r => FirTalos.callIndex? sm (.declaration r)) = (some rep).map some := by
    simp [reportResolved]
  obtain ⟨v0, r0, ⟨slot⟩, val0, answer0⟩ :=
    bangSlot op index wf rel.1 canonical large memory vals answer
  obtain ⟨h', hRelT, hCanT, _, hSizeT, hBelowT⟩ :=
    arrayAnswer_preserves_binaryHeapRel_and_reportRange rel canonical hRoom val0 answer0
  have hRangeEq : ∀ addr, desc.start ≤ addr → addr < desc.finish →
      t.memory.readByte addr = s.memory.readByte addr :=
    fun addr _ hi => hBelowT addr (Nat.lt_of_lt_of_le hi hDescLe)
  obtain ⟨hWorld, e, d, a, i, v, hArgs, hX, hCases⟩ :=
    bang_implements (env := env) (module := module) (rep := some rep) (tail := tail)
      op index wf rel.1 canonical large memory vals answer adapted increment hReportMap
      notImport found
  refine ⟨hWorld, e, d, a, i, v, hArgs, hX, ?_⟩
  rcases hCases with ⟨hNone, hRun⟩ | ⟨hEv, hRun⟩
  · refine .inl ⟨hNone, h', hRelT, hCanT, fun erased => ?_⟩
    refine terminatesWith_mono (hRun erased) ?_
    rintro final values ⟨hHolds, rfl⟩
    obtain ⟨mem', rfl, hRel'⟩ := hHolds
    obtain ⟨hRead', _⟩ :=
      readPanicReports_of_residentMemoryRel_eq memory hRel' hSizeT hU32 hRead hRangeEq
    exact ⟨⟨mem', rfl, hRel'⟩, hRead', rfl⟩
  · have hVEqD : v = d := by
      have hArgsEq : [e, .word32 d, .word32 a, .word32 i] =
          [slot.e, .word32 slot.d, .word32 slot.a, .word32 slot.i] :=
        hArgs.symm.trans slot.args_eq
      simp only [List.cons.injEq, ConcreteValue.word32.injEq] at hArgsEq
      obtain ⟨_, hDEq, _, _⟩ := hArgsEq
      have hV0 : v0 = v := by
        cases owned with
        | false =>
          simp only [Bool.not_false, arrayAnswer, TargetReply.ok.injEq] at answer0
          rw [hX] at answer0
          exact ConcreteValue.word32.inj answer0.1
        | true =>
          simp only [Bool.not_true, arrayAnswer] at answer0
          split at answer0
          · simp only [TargetReply.ok.injEq] at answer0
            rw [hX] at answer0
            exact ConcreteValue.word32.inj answer0.1
          · cases answer0
      rcases slot.outcome with ⟨_, hRNone, _⟩ | ⟨_, _, hV0D⟩
      · subst hRNone
        cases owned with
        | false =>
          simp only [Bool.not_false, arrayAnswer, Option.map_none, TargetReply.ok.injEq] at answer0
          rw [hEv] at answer0; cases answer0.2.2.2
        | true =>
          simp only [Bool.not_true, arrayAnswer, Option.map_none] at answer0
          split at answer0
          · simp only [TargetReply.ok.injEq] at answer0
            rw [hEv] at answer0; cases answer0.2.2.2
          · cases answer0
      · rw [← hV0, hV0D, ← hDEq]
    subst hVEqD
    refine .inr ⟨hEv, rfl, h', fun erased => ?_⟩
    exact hRun _ (appendBounds_reports_binaryHeapRel reportAdapted repNotImport repFound
      memory hRelT hCanT hRoom hDescGe hDescLe hSizeT hRangeEq hU32 hRead) erased

end FirTalos.Binary.PanicReportProof
