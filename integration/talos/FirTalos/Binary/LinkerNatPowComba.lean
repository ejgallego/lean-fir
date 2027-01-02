import FirTalos.Binary.LinkerNatPowSub

/-!
# Comba Squaring, Multiply-by-Base, and Single-Bit Power Wasm Proofs

Provides the Wasm weakest-precondition (`Wasm.wp`) proofs for:
1. 32-bit word buffer accessors and `mem_eq_writeNaturalBytes_of_words` (connecting
   the packed 32-bit word array to `writeNaturalBytes` via `NatPowMath.naturalLimbs_of_wordsValue`).
2. `wp_powShiftLoop`: downward word shift `buf[shift + i] := buf[i]` (`i = m - 1 .. 0`).
3. `wp_powCombaSq`: in-place Comba squaring (`sqCol` + `sqInner` + final carry word) using
   `NatPowMath.comba_sq_zero_overlap`, `comba_acc_no_overflow`, and `combaRec_exact`.
4. `wp_powCombaMul`: in-place Comba multiply-by-base (`mulCol` + `mulInner`) using
   `NatPowMath.comba_mul_zero_overlap`, `comba_acc_no_overflow`, and `combaRec_invariant`.
5. `wp_powSingleBit`: power-of-two fast path + fallthrough to `powGeneric`.
-/

set_option autoImplicit false

namespace FirTalos.Linking.Joint.NatPow

open Lean Wasm Fir.LeanIR Fir.Compiler Fir.Compiler.Contract Fir.Compiler.Primitives
open Fir.Wasm Fir.Wasm.Emit Fir.Wasm.Concrete Fir.Wasm.Concrete.SpecHeap
open FirTalos.Concrete FirTalos.HostedSteps FirTalos.HostedTrace FirTalos.Correctness
open FirTalos.Binary FirTalos.Binary.BinaryModel FirTalos.Binary.CompiledDecode
open FirTalos.Binary.CompiledTransport FirTalos.Binary.HelperStays FirTalos.Binary.ExternalSlots
open FirTalos.Binary.ExternalWords FirTalos.Binary.ExternalOracleBridge
open FirTalos.Binary.NonAllocatingCoreContract FirTalos.Binary.NatDecisionContract
open FirTalos.Binary.LinkerNatArith FirTalos.Binary.LinkerNatAddSubAlloc
open FirTalos.Binary.LinkerStringPosRaw FirTalos.Binary.HelperExports
open FirTalos.Binary.LinkerStringRead
open FirTalos.Linking FirTalos.Linking.Headroom FirTalos.Linking.Joint
open FirTalos.Linking.Joint.NatBitwise
open FirTalos.Linking.NatPowMath
open FirTalos.Resident.Reuse

/-! ## Section 1: 32-Bit Word Buffer Helpers & `writeNaturalBytes` Equivalence -/

section WordBuffer

/-- Read the `j`-th little-endian 32-bit word from the payload of a natural block at `bufAddr`. -/
def readWordAt (mem : Wasm.Mem) (bufAddr j : Nat) : UInt32 :=
  mem.read32 (UInt32.ofNat (bufAddr + headerBytes + 4 * j))

/-- Extract the `j`-th 32-bit word of a natural `a` from its 64-bit limbs. -/
def naturalWordAt (a j : Nat) : UInt32 :=
  let limb := naturalLimbAt a (j / 2)
  if j % 2 = 0 then limb.toUInt32 else (limb >>> 32).toUInt32

theorem packLimb_naturalWordAt (a i : Nat) :
    packLimb (naturalWordAt a (2 * i)) (naturalWordAt a (2 * i + 1)) = naturalLimbAt a i := by
  have hEv : (2 * i) % 2 = 0 := Nat.mul_mod_right 2 i
  have hEvD : (2 * i) / 2 = i := Nat.mul_div_right i (by decide)
  have hOd : (2 * i + 1) % 2 = 1 := by omega
  have hOdD : (2 * i + 1) / 2 = i := by omega
  unfold naturalWordAt
  rw [hEv, hEvD, if_pos rfl, hOd, hOdD, if_neg (by decide)]
  apply UInt64.toNat_inj.mp
  rw [packLimb_toNat, UInt64.toNat_toUInt32, UInt64.toNat_toUInt32, UInt64.toNat_shiftRight,
    show (32 : UInt64).toNat % 64 = 32 from rfl, Nat.shiftRight_eq_div_pow]
  have hDivLt : (naturalLimbAt a i).toNat / 2 ^ 32 < 2 ^ 32 := by
    have hLt := (naturalLimbAt a i).toNat_lt
    exact (Nat.div_lt_iff_lt_mul (by decide : 0 < 2 ^ 32)).mpr (by simpa [show (2 ^ 32 : Nat) * 2 ^ 32 = 2 ^ 64 by decide] using hLt)
  rw [Nat.mod_eq_of_lt hDivLt]
  have hDM := Nat.div_add_mod (naturalLimbAt a i).toNat (2 ^ 32)
  omega

/-- The exact 32-bit word count of a nonzero natural `a`: `2 * cx` if top limb has high 32 bits,
else `2 * cx - 1`. -/
def naturalWordCount (a : Nat) : Nat :=
  let cx := (naturalLimbs a).length
  if ((naturalLimbAt a (cx - 1)) >>> 32).toUInt32 = 0 then 2 * cx - 1 else 2 * cx

theorem naturalWordCount_spec {a : Nat} (ha : 1 ≤ a) :
    let n := naturalWordCount a
    1 ≤ n ∧ n ≤ 2 * (naturalLimbs a).length ∧
    wordsValue (naturalWordAt a) n = a ∧
    naturalWordAt a (n - 1) ≠ 0 := by
  set cx := (naturalLimbs a).length
  have hCxPos : 1 ≤ cx := NatPowMath.naturalLimbs_length_pos a
  have hLimbsEq : wordsToLimbs (naturalWordAt a) cx = naturalLimbs a := by
    apply List.ext_getElem
    · rw [wordsToLimbs_length]
    · intro i hi1 hi2
      rw [wordsToLimbs_getElem _ (by rw [wordsToLimbs_length] at hi1; exact hi1),
        packLimb_naturalWordAt]
      simp [naturalLimbAt, List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hi2]
  have hFullVal : wordsValue (naturalWordAt a) (2 * cx) = a := by
    rw [← wordsToLimbs_value, hLimbsEq, naturalLimbs_value]
  have hTopLimbNe : naturalLimbAt a (cx - 1) ≠ 0 := by
    intro hZ
    have hVal0 : (naturalLimbAt a (cx - 1)).toNat = 0 := by rw [hZ]; rfl
    by_cases h1 : cx = 1
    · have hLt64 : a < UInt64.size := (naturalLimbs_length_eq_one_iff a).mp h1
      have hEq : naturalLimbAt a (cx - 1) = UInt64.ofNat a := by
        simp only [h1, Nat.sub_self]; unfold naturalLimbAt naturalLimbs
        rw [dite_eq_left hLt64]; rfl
      rw [hEq, UInt64.toNat_ofNat_of_lt' hLt64] at hVal0; omega
    · have hGe := naturalLimbs_ge_pow a (by omega)
      have hTake : naturalLimbs a = (naturalLimbs a).take (cx - 1) ++ [naturalLimbAt a (cx - 1)] := by
        have hSp := (List.take_append_drop (cx - 1) (naturalLimbs a)).symm
        have hD := List.drop_eq_getElem_cons (l := naturalLimbs a) (i := cx - 1) (by omega)
        rw [show cx - 1 + 1 = cx by omega, List.drop_eq_nil_of_le (Nat.le_refl _)] at hD
        rw [hD] at hSp
        have hAt : (naturalLimbs a)[cx - 1]'(by omega) = naturalLimbAt a (cx - 1) := by
          simp [naturalLimbAt, List.getD_eq_getElem?_getD, List.getElem?_eq_getElem (by omega : cx - 1 < cx)]
        rw [hAt] at hSp; exact hSp
      have hValLt : ∀ ls : List UInt64, naturalLimbsValue ls < (2 ^ 64) ^ ls.length := by
        intro ls; induction ls with
        | nil => simp [naturalLimbsValue]
        | cons u rest ih =>
          simp only [naturalLimbsValue, List.length_cons, Nat.pow_succ]
          have hu : u.toNat < 2 ^ 64 := u.toNat_lt
          change u.toNat + 2 ^ 64 * naturalLimbsValue rest < (2 ^ 64) ^ rest.length * 2 ^ 64
          rw [Nat.mul_comm ((2 ^ 64) ^ rest.length) (2 ^ 64)]
          have := Nat.mul_le_mul_left (2 ^ 64) ih; rw [Nat.mul_succ] at this; omega
      have hAVal : a = naturalLimbsValue ((naturalLimbs a).take (cx - 1)) := by
        have hR := naturalLimbs_value a
        conv_lhs => rw [← hR, hTake, hZ]
        have hApp0 : ∀ xs : List UInt64, naturalLimbsValue (xs ++ [0]) = naturalLimbsValue xs := by
          intro xs; induction xs with
          | nil => rfl
          | cons u rest ih => simp [naturalLimbsValue, ih]
        exact hApp0 _
      have hLt := hValLt ((naturalLimbs a).take (cx - 1))
      rw [List.length_take, Nat.min_eq_left (by omega), ← Nat.pow_mul] at hLt
      dsimp only [cx] at hLt hAVal; omega
  unfold naturalWordCount
  dsimp only
  by_cases hHi0 : ((naturalLimbAt a (cx - 1)) >>> 32).toUInt32 = 0
  · have hHi0' : ((naturalLimbAt a ((naturalLimbs a).length - 1)) >>> 32).toUInt32 = 0 := hHi0
    simp only [hHi0', ↓reduceIte]
    have hLastW0 : naturalWordAt a (2 * cx - 1) = 0 := by
      unfold naturalWordAt
      rw [show (2 * cx - 1) % 2 = 1 by omega, ite_eq_right (by decide), show (2 * cx - 1) / 2 = cx - 1 by omega]
      exact hHi0
    have hVal : wordsValue (naturalWordAt a) (2 * cx - 1) = a := by
      have hP := wordsValue_odd_pad (f := naturalWordAt a) (m := 2 * cx - 1) hLastW0
      rw [show 2 * cx - 1 + 1 = 2 * cx by omega, hFullVal] at hP
      exact hP.symm
    have hTopWNe : naturalWordAt a (2 * cx - 1 - 1) ≠ 0 := by
      intro hLo0
      apply hTopLimbNe
      rw [← packLimb_naturalWordAt a (cx - 1)]
      have hE1 : 2 * (cx - 1) = 2 * cx - 1 - 1 := by omega
      have hE2 : 2 * (cx - 1) + 1 = 2 * cx - 1 := by omega
      rw [hE2, hE1, hLo0, hLastW0]; rfl
    exact ⟨by omega, by omega, hVal, hTopWNe⟩
  · have hHi0' : ¬ ((naturalLimbAt a ((naturalLimbs a).length - 1)) >>> 32).toUInt32 = 0 := hHi0
    simp only [hHi0', ↓reduceIte]
    have hTopWNe : naturalWordAt a (2 * cx - 1) ≠ 0 := by
      unfold naturalWordAt
      rw [show (2 * cx - 1) % 2 = 1 by omega, ite_eq_right (by decide), show (2 * cx - 1) / 2 = cx - 1 by omega]
      exact hHi0
    exact ⟨by omega, Nat.le_refl _, hFullVal, hTopWNe⟩

/-- Pointwise byte equality of `write32` at `addr`: updates bytes `[addr .. addr + 3]`,
preserves all bytes outside. -/
theorem write32_readWordAt_eq (mem : Wasm.Mem) (bufAddr j : Nat) (v : UInt32)
    (hFit : bufAddr + headerBytes + 4 * j + 4 ≤ UInt32.size) :
    readWordAt (mem.write32 (UInt32.ofNat (bufAddr + headerBytes + 4 * j)) v) bufAddr j = v := by
  unfold readWordAt
  exact ResidentMemoryRel.read32_write32_self mem _ v

theorem write32_readWordAt_ne (mem : Wasm.Mem) (bufAddr j k : Nat) (v : UInt32)
    (hFitJ : bufAddr + headerBytes + 4 * j + 4 ≤ UInt32.size)
    (hFitK : bufAddr + headerBytes + 4 * k + 4 ≤ UInt32.size)
    (hNe : j ≠ k) :
    readWordAt (mem.write32 (UInt32.ofNat (bufAddr + headerBytes + 4 * j)) v) bufAddr k =
      readWordAt mem bufAddr k := by
  unfold readWordAt
  have hJ : (UInt32.ofNat (bufAddr + headerBytes + 4 * j)).toNat = bufAddr + headerBytes + 4 * j :=
    UInt32.toNat_ofNat_of_lt' (by omega)
  refine read32_congr (by omega) fun x hxLo hxHi => ?_
  exact FirTalos.Linking.mem_write32_byte_outside (by rw [hJ]; omega)

private theorem write64_bytes_outside (mem : Wasm.Mem) (addr : UInt32) (v : UInt64) {p : Nat}
    (hOut : p < addr.toNat ∨ addr.toNat + 8 ≤ p) :
    (mem.write64 addr v).bytes p = mem.bytes p := by
  have h0 : p ≠ addr.toNat := by omega
  have h1 : p ≠ addr.toNat + 1 := by omega
  have h2 : p ≠ addr.toNat + 2 := by omega
  have h3 : p ≠ addr.toNat + 3 := by omega
  have h4 : p ≠ addr.toNat + 4 := by omega
  have h5 : p ≠ addr.toNat + 5 := by omega
  have h6 : p ≠ addr.toNat + 6 := by omega
  have h7 : p ≠ addr.toNat + 7 := by omega
  simp [Wasm.Mem.write64, h0, h1, h2, h3, h4, h5, h6, h7]

private theorem writeHeader32_inside_eq (m1 m2 : Wasm.Mem) {addr kindCode aux0 aux1 allocBytes : UInt32} {p : Nat}
    (hFit : addr.toNat + headerBytes ≤ UInt32.size)
    (hLo : addr.toNat ≤ p) (hHi : p < addr.toNat + headerBytes) :
    (writeHeader32 m1 addr kindCode aux0 aux1 allocBytes).bytes p =
    (writeHeader32 m2 addr kindCode aux0 aux1 allocBytes).bytes p := by
  unfold writeHeader32
  have hFit' : addr.toNat + headerBytes ≤ 4294967296 := hFit
  have hAdd : ∀ off < headerBytes, (addr + UInt32.ofNat off).toNat = addr.toNat + off := fun off hoff => by
    rw [UInt32.toNat_add, UInt32.toNat_ofNat_of_lt' (by unfold headerBytes at hoff; change off < 4294967296; omega),
      Nat.mod_eq_of_lt (by change _ < 4294967296; omega)]
  have h0 := hAdd headerKindOffset (by decide)
  have h4 := hAdd headerFlagsOffset (by decide)
  have h8 := hAdd headerRefCountOffset (by decide)
  have h12 := hAdd headerAllocationBytesOffset (by decide)
  have h16 := hAdd headerAux0Offset (by decide)
  have h20 := hAdd headerAux1Offset (by decide)
  have h24 := hAdd headerAux2Offset (by decide)
  have h28 := hAdd headerAux3Offset (by decide)
  have hStep : ∀ (a1 a2 : Wasm.Mem) (pos v : UInt32),
      (pos.toNat ≤ p ∧ p < pos.toNat + 4 → (a1.write32 pos v).bytes p = (a2.write32 pos v).bytes p) ∧
      ((p < pos.toNat ∨ pos.toNat + 4 ≤ p) → a1.bytes p = a2.bytes p → (a1.write32 pos v).bytes p = (a2.write32 pos v).bytes p) := by
    intro a1 a2 pos v
    constructor
    · intro ⟨h1, h2⟩
      have hC : p = pos.toNat ∨ p = pos.toNat + 1 ∨ p = pos.toNat + 2 ∨ p = pos.toNat + 3 := by omega
      rcases hC with rfl | rfl | rfl | rfl <;> simp [Wasm.Mem.write32]
    · intro hOut hEq
      rw [ResidentMemoryRel.bytes_write32_of_disjoint a1 pos v p (by omega),
          ResidentMemoryRel.bytes_write32_of_disjoint a2 pos v p (by omega), hEq]
  unfold headerKindOffset headerFlagsOffset headerRefCountOffset headerAllocationBytesOffset
    headerAux0Offset headerAux1Offset headerAux2Offset headerAux3Offset headerBytes at *
  by_cases c7 : addr.toNat + 28 ≤ p
  · exact (hStep _ _ _ _).1 (by rw [h28]; omega)
  · refine (hStep _ _ _ _).2 (by rw [h28]; omega) ?_
    by_cases c6 : addr.toNat + 24 ≤ p
    · exact (hStep _ _ _ _).1 (by rw [h24]; omega)
    · refine (hStep _ _ _ _).2 (by rw [h24]; omega) ?_
      by_cases c5 : addr.toNat + 20 ≤ p
      · exact (hStep _ _ _ _).1 (by rw [h20]; omega)
      · refine (hStep _ _ _ _).2 (by rw [h20]; omega) ?_
        by_cases c4 : addr.toNat + 16 ≤ p
        · exact (hStep _ _ _ _).1 (by rw [h16]; omega)
        · refine (hStep _ _ _ _).2 (by rw [h16]; omega) ?_
          by_cases c3 : addr.toNat + 12 ≤ p
          · exact (hStep _ _ _ _).1 (by rw [h12]; omega)
          · refine (hStep _ _ _ _).2 (by rw [h12]; omega) ?_
            by_cases c2 : addr.toNat + 8 ≤ p
            · exact (hStep _ _ _ _).1 (by rw [h8]; omega)
            · refine (hStep _ _ _ _).2 (by rw [h8]; omega) ?_
              by_cases c1 : addr.toNat + 4 ≤ p
              · exact (hStep _ _ _ _).1 (by rw [h4]; omega)
              · refine (hStep _ _ _ _).2 (by rw [h4]; omega) ?_
                exact (hStep _ _ _ _).1 (by rw [h0]; omega)

/-- Four little-endian bytes of `w0` followed by four little-endian bytes of `w1` equal
the eight little-endian bytes of `packLimb w0 w1`. -/
private theorem bytes_packLimb_eq (mem : Wasm.Mem) (addr : Nat) (w0 w1 : UInt32)
    (hFit : addr + 8 ≤ UInt32.size)
    (h0 : mem.read32 (UInt32.ofNat addr) = w0)
    (h1 : mem.read32 (UInt32.ofNat (addr + 4)) = w1) :
    ∀ k < 8, mem.bytes (addr + k) =
      (Wasm.Mem.write64 mem (UInt32.ofNat addr) (packLimb w0 w1)).bytes (addr + k) := by
  have hToNat : (UInt32.ofNat addr).toNat = addr := UInt32.toNat_ofNat_of_lt' (by omega)
  have hToNat4 : (UInt32.ofNat (addr + 4)).toNat = addr + 4 := UInt32.toNat_ofNat_of_lt' (by omega)
  have hW0Self : mem = mem.write32 (UInt32.ofNat addr) w0 := by
    rw [← h0]; exact (ResidentMemoryRel.write32_read32_self mem (UInt32.ofNat addr)).symm
  have hW1Self : mem = mem.write32 (UInt32.ofNat (addr + 4)) w1 := by
    rw [← h1]; exact (ResidentMemoryRel.write32_read32_self mem (UInt32.ofNat (addr + 4))).symm
  have hPL := packLimb_toNat w0 w1
  have hw0Lt : w0.toNat < 2 ^ 32 := w0.toNat_lt
  have hw1Lt : w1.toNat < 2 ^ 32 := w1.toNat_lt
  have hByte32 : ∀ (x s : UInt32) (n : Nat), s.toNat = n → n < 32 →
      ((x >>> s) &&& 255).toNat = (x.toNat / 2 ^ n) % 256 := fun x s n hsn hs => by
    rw [UInt32.toNat_and, UInt32.toNat_shiftRight, hsn,
      Nat.mod_eq_of_lt hs, Nat.shiftRight_eq_div_pow, show (255 : UInt32).toNat = 2 ^ 8 - 1 from rfl,
      Nat.and_two_pow_sub_one_eq_mod]
  have hByte64 : ∀ (x s : UInt64) (n : Nat), s.toNat = n → n < 64 →
      ((x >>> s) &&& 255).toNat = (x.toNat / 2 ^ n) % 256 := fun x s n hsn hs => by
    rw [UInt64.toNat_and, UInt64.toNat_shiftRight, hsn,
      Nat.mod_eq_of_lt hs, Nat.shiftRight_eq_div_pow, show (255 : UInt64).toNat = 2 ^ 8 - 1 from rfl,
      Nat.and_two_pow_sub_one_eq_mod]
  intro k hk
  match k with
  | 0 =>
    conv_lhs => rw [hW0Self]
    simp only [Wasm.Mem.write32, Wasm.Mem.write64, hToNat, Nat.add_zero, ↓reduceIte]
    apply UInt8.toNat_inj.mp
    rw [UInt32.toNat_toUInt8, UInt64.toNat_toUInt8,
      show (w0 &&& 255).toNat = w0.toNat % 256 by rw [UInt32.toNat_and, show (255 : UInt32).toNat = 2^8-1 from rfl, Nat.and_two_pow_sub_one_eq_mod],
      show (packLimb w0 w1 &&& 255).toNat = (packLimb w0 w1).toNat % 256 by rw [UInt64.toNat_and, show (255 : UInt64).toNat = 2^8-1 from rfl, Nat.and_two_pow_sub_one_eq_mod],
      hPL]; omega
  | 1 =>
    conv_lhs => rw [hW0Self]
    have hNe : addr + 1 ≠ addr := by omega
    simp only [Wasm.Mem.write32, Wasm.Mem.write64, hToNat, hNe, ↓reduceIte]
    apply UInt8.toNat_inj.mp
    rw [UInt32.toNat_toUInt8, UInt64.toNat_toUInt8,
      hByte32 w0 8 8 rfl (by decide), hByte64 (packLimb w0 w1) 8 8 rfl (by decide), hPL]; omega
  | 2 =>
    conv_lhs => rw [hW0Self]
    have h1' : addr + 2 ≠ addr := by omega
    have h2' : addr + 2 ≠ addr + 1 := by omega
    simp only [Wasm.Mem.write32, Wasm.Mem.write64, hToNat, h1', h2', ↓reduceIte]
    apply UInt8.toNat_inj.mp
    rw [UInt32.toNat_toUInt8, UInt64.toNat_toUInt8,
      hByte32 w0 16 16 rfl (by decide), hByte64 (packLimb w0 w1) 16 16 rfl (by decide), hPL]; omega
  | 3 =>
    conv_lhs => rw [hW0Self]
    have h1' : addr + 3 ≠ addr := by omega
    have h2' : addr + 3 ≠ addr + 1 := by omega
    have h3' : addr + 3 ≠ addr + 2 := by omega
    simp only [Wasm.Mem.write32, Wasm.Mem.write64, hToNat, h1', h2', h3', ↓reduceIte]
    apply UInt8.toNat_inj.mp
    rw [UInt32.toNat_toUInt8, UInt64.toNat_toUInt8,
      hByte32 w0 24 24 rfl (by decide), hByte64 (packLimb w0 w1) 24 24 rfl (by decide), hPL]; omega
  | 4 =>
    conv_lhs => rw [hW1Self]
    have h1' : addr + 4 ≠ addr := by omega
    have h2' : addr + 4 ≠ addr + 1 := by omega
    have h3' : addr + 4 ≠ addr + 2 := by omega
    have h4' : addr + 4 ≠ addr + 3 := by omega
    simp only [Wasm.Mem.write32, Wasm.Mem.write64, hToNat, hToNat4, h1', h2', h3', h4', ↓reduceIte]
    apply UInt8.toNat_inj.mp
    rw [UInt32.toNat_toUInt8, UInt64.toNat_toUInt8,
      show (w1 &&& 255).toNat = w1.toNat % 256 by rw [UInt32.toNat_and, show (255 : UInt32).toNat = 2^8-1 from rfl, Nat.and_two_pow_sub_one_eq_mod],
      hByte64 (packLimb w0 w1) 32 32 rfl (by decide), hPL]; omega
  | 5 =>
    conv_lhs => rw [hW1Self]
    have h1' : addr + 5 ≠ addr := by omega
    have h2' : addr + 5 ≠ addr + 1 := by omega
    have h3' : addr + 5 ≠ addr + 2 := by omega
    have h4' : addr + 5 ≠ addr + 3 := by omega
    have h5' : addr + 5 ≠ addr + 4 := by omega
    have h5eq : addr + 5 = addr + 4 + 1 := by omega
    simp only [Wasm.Mem.write32, Wasm.Mem.write64, hToNat, hToNat4, h1', h2', h3', h4', h5', h5eq, ↓reduceIte]
    apply UInt8.toNat_inj.mp
    rw [UInt32.toNat_toUInt8, UInt64.toNat_toUInt8,
      hByte32 w1 8 8 rfl (by decide), hByte64 (packLimb w0 w1) 40 40 rfl (by decide), hPL]; omega
  | 6 =>
    conv_lhs => rw [hW1Self]
    have h1' : addr + 6 ≠ addr := by omega
    have h2' : addr + 6 ≠ addr + 1 := by omega
    have h3' : addr + 6 ≠ addr + 2 := by omega
    have h4' : addr + 6 ≠ addr + 3 := by omega
    have h5' : addr + 6 ≠ addr + 4 := by omega
    have h6' : addr + 6 ≠ addr + 5 := by omega
    have h6n1 : addr + 6 ≠ addr + 4 + 1 := by omega
    have h6eq : addr + 6 = addr + 4 + 2 := by omega
    simp only [Wasm.Mem.write32, Wasm.Mem.write64, hToNat, hToNat4, h1', h2', h3', h4', h5', h6', h6n1, h6eq, ↓reduceIte]
    apply UInt8.toNat_inj.mp
    rw [UInt32.toNat_toUInt8, UInt64.toNat_toUInt8,
      hByte32 w1 16 16 rfl (by decide), hByte64 (packLimb w0 w1) 48 48 rfl (by decide), hPL]; omega
  | 7 =>
    conv_lhs => rw [hW1Self]
    have h1' : addr + 7 ≠ addr := by omega
    have h2' : addr + 7 ≠ addr + 1 := by omega
    have h3' : addr + 7 ≠ addr + 2 := by omega
    have h4' : addr + 7 ≠ addr + 3 := by omega
    have h5' : addr + 7 ≠ addr + 4 := by omega
    have h6' : addr + 7 ≠ addr + 5 := by omega
    have h7' : addr + 7 ≠ addr + 6 := by omega
    have h7n1 : addr + 7 ≠ addr + 4 + 1 := by omega
    have h7n2 : addr + 7 ≠ addr + 4 + 2 := by omega
    have h7eq : addr + 7 = addr + 4 + 3 := by omega
    simp only [Wasm.Mem.write32, Wasm.Mem.write64, hToNat, hToNat4, h1', h2', h3', h4', h5', h6', h7', h7n1, h7n2, h7eq, ↓reduceIte]
    apply UInt8.toNat_inj.mp
    rw [UInt32.toNat_toUInt8, UInt64.toNat_toUInt8,
      hByte32 w1 24 24 rfl (by decide), hByte64 (packLimb w0 w1) 56 56 rfl (by decide), hPL]; omega

/-- **Master `writeNaturalBytes` equivalence:** if `mem` has the same `pages` as `baseMem`,
agrees with `writeHeader32 baseMem bufAddr ...` on `[bufAddr .. bufAddr + 32)`, agrees with
`baseMem` outside `[bufAddr .. bufAddr + 32 + 8 * L)`, and its `2 * L` payload words represent
`v` with nonzero top limb (`1 ≤ L`), then `mem = writeNaturalBytes baseMem (UInt32.ofNat bufAddr) v`! -/
theorem mem_eq_writeNaturalBytes_of_words {mem baseMem : Wasm.Mem} {bufAddr L v : Nat}
    (hPages : mem.pages = baseMem.pages)
    (hLPos : 1 ≤ L)
    (hFit : bufAddr + headerBytes + naturalLimbBytes * L ≤ UInt32.size)
    (hVal : wordsValue (readWordAt mem bufAddr) (2 * L) = v)
    (hTop : readWordAt mem bufAddr (2 * L - 2) ≠ 0 ∨ readWordAt mem bufAddr (2 * L - 1) ≠ 0)
    (hHdr : ∀ p, bufAddr ≤ p → p < bufAddr + headerBytes →
      mem.bytes p = (writeHeader32 baseMem (UInt32.ofNat bufAddr) ObjectKind.natural.code
        bigNaturalMarker (UInt32.ofNat L) (UInt32.ofNat (headerBytes + naturalLimbBytes * L))).bytes p)
    (hOut : ∀ p, p < bufAddr ∨ bufAddr + headerBytes + naturalLimbBytes * L ≤ p →
      mem.bytes p = baseMem.bytes p) :
    mem = writeNaturalBytes baseMem (UInt32.ofNat bufAddr) v := by
  have hLimbs : naturalLimbs v = wordsToLimbs (readWordAt mem bufAddr) L :=
    naturalLimbs_of_wordsValue hLPos hVal hTop
  have hLen : (naturalLimbs v).length = L := by rw [hLimbs, wordsToLimbs_length]
  have hAlign : align8 (headerBytes + naturalLimbBytes * L) = headerBytes + naturalLimbBytes * L := by
    unfold align8 headerBytes naturalLimbBytes; omega
  set allocSize := headerBytes + naturalLimbBytes * L
  set m0 := zeroMemWords baseMem (UInt32.ofNat bufAddr) (allocSize / 4)
  set hdrMem := writeHeader32 m0 (UInt32.ofNat bufAddr) ObjectKind.natural.code
    bigNaturalMarker (UInt32.ofNat L) (UInt32.ofNat allocSize)
  have hWN : writeNaturalBytes baseMem (UInt32.ofNat bufAddr) v =
      writeLimbsWasm hdrMem (UInt32.ofNat bufAddr) 0 (wordsToLimbs (readWordAt mem bufAddr) L) := by
    unfold writeNaturalBytes
    dsimp only
    rw [hLen, hAlign, hLimbs]
  rw [hWN]
  have hBufNat : (UInt32.ofNat bufAddr).toNat = bufAddr := UInt32.toNat_ofNat_of_lt' (by
    unfold headerBytes naturalLimbBytes at hFit; omega)
  -- Helper: bytes of `writeLimbsWasm m addr startIdx ls`
  have hLimbsByte : ∀ (m : Wasm.Mem) (startIdx : Nat) (ls : List UInt64) (p : Nat),
      bufAddr + headerBytes + 8 * (startIdx + ls.length) ≤ UInt32.size →
      (p < bufAddr + headerBytes + 8 * startIdx ∨
        bufAddr + headerBytes + 8 * (startIdx + ls.length) ≤ p →
        (writeLimbsWasm m (UInt32.ofNat bufAddr) startIdx ls).bytes p = m.bytes p) ∧
      (∀ i (hi : i < ls.length),
        bufAddr + headerBytes + 8 * (startIdx + i) ≤ p →
        p < bufAddr + headerBytes + 8 * (startIdx + i) + 8 →
        (writeLimbsWasm m (UInt32.ofNat bufAddr) startIdx ls).bytes p =
          (m.write64 (UInt32.ofNat (bufAddr + headerBytes + 8 * (startIdx + i))) ls[i]).bytes p) := by
    intro m startIdx ls
    induction ls generalizing m startIdx with
    | nil =>
      intro p _
      exact ⟨fun _ => rfl, fun _ hi => by simp at hi⟩
    | cons u rest ih =>
      intro p hF
      simp only [List.length_cons] at hF ⊢
      have hAddr : UInt32.ofNat bufAddr + UInt32.ofNat (headerBytes + naturalLimbBytes * startIdx) =
          UInt32.ofNat (bufAddr + headerBytes + 8 * startIdx) := by
        rw [← UInt32.ofNat_add]; unfold naturalLimbBytes; congr 1; omega
      have hSub := ih (m.write64 (UInt32.ofNat (bufAddr + headerBytes + 8 * startIdx)) u) (startIdx + 1)
        p (by omega)
      simp only [writeLimbsWasm, hAddr]
      constructor
      · intro hO
        have h1 := hSub.1 (hO.elim (fun hL => .inl (by omega)) (fun hR => .inr (by omega)))
        rw [h1]
        have hBaseNat : (UInt32.ofNat (bufAddr + headerBytes + 8 * startIdx)).toNat =
            bufAddr + headerBytes + 8 * startIdx := UInt32.toNat_ofNat_of_lt' (by omega)
        exact write64_bytes_outside _ _ _ (by rw [hBaseNat]; rcases hO with hL | hR <;> omega)
      · intro i hi hLo hHi
        cases i with
        | zero =>
          simp only [Nat.add_zero, List.getElem_cons_zero] at hLo hHi ⊢
          exact hSub.1 (.inl (by omega))
        | succ i' =>
          have h1 := hSub.2 i' (by omega) (by omega) (by omega)
          rw [show startIdx + 1 + i' = startIdx + (i' + 1) by omega] at h1
          rw [h1]
          have hBaseNat : (UInt32.ofNat (bufAddr + headerBytes + 8 * (startIdx + (i' + 1)))).toNat =
              bufAddr + headerBytes + 8 * (startIdx + (i' + 1)) := UInt32.toNat_ofNat_of_lt' (by omega)
          simp only [Wasm.Mem.write64, hBaseNat]
          have : p = bufAddr + headerBytes + 8 * (startIdx + (i' + 1)) ∨
                 p = bufAddr + headerBytes + 8 * (startIdx + (i' + 1)) + 1 ∨
                 p = bufAddr + headerBytes + 8 * (startIdx + (i' + 1)) + 2 ∨
                 p = bufAddr + headerBytes + 8 * (startIdx + (i' + 1)) + 3 ∨
                 p = bufAddr + headerBytes + 8 * (startIdx + (i' + 1)) + 4 ∨
                 p = bufAddr + headerBytes + 8 * (startIdx + (i' + 1)) + 5 ∨
                 p = bufAddr + headerBytes + 8 * (startIdx + (i' + 1)) + 6 ∨
                 p = bufAddr + headerBytes + 8 * (startIdx + (i' + 1)) + 7 := by omega
          rcases this with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> simp
  cases mem with | mk pM bM =>
  dsimp only at hOut hHdr
  cases hW : writeLimbsWasm hdrMem (UInt32.ofNat bufAddr) 0 (wordsToLimbs (readWordAt ⟨pM, bM⟩ bufAddr) L) with
  | mk pW bW =>
  have hPEq : pM = pW := by
    have hPW : (writeLimbsWasm hdrMem (UInt32.ofNat bufAddr) 0 (wordsToLimbs (readWordAt ⟨pM, bM⟩ bufAddr) L)).pages =
        baseMem.pages := by rw [writeLimbsWasm_pages]; simp [hdrMem, m0]
    rw [hW] at hPW; exact hPages.trans hPW.symm
  subst hPEq
  congr 1
  funext p
  have hF : bufAddr + headerBytes + 8 * (0 + (wordsToLimbs (readWordAt ⟨pM, bM⟩ bufAddr) L).length) ≤ UInt32.size := by
    rw [wordsToLimbs_length, Nat.zero_add]; unfold naturalLimbBytes at hFit; exact hFit
  have hLB := hLimbsByte hdrMem 0 (wordsToLimbs (readWordAt ⟨pM, bM⟩ bufAddr) L) p hF
  rw [hW] at hLB
  dsimp only at hLB
  by_cases hOutB : p < bufAddr ∨ bufAddr + headerBytes + naturalLimbBytes * L ≤ p
  · rw [hLB.1 (by rw [wordsToLimbs_length]; unfold headerBytes naturalLimbBytes at *; rcases hOutB with h1 | h2 <;> [exact .inl (by omega); exact .inr (by omega)])]
    rw [hOut p hOutB]
    have hHOut : hdrMem.bytes p = m0.bytes p :=
      writeHeader32_outside m0 (by rw [hBufNat]; unfold naturalLimbBytes at hFit; omega)
        (by rw [hBufNat]; unfold headerBytes naturalLimbBytes at *; rcases hOutB with h1 | h2 <;> omega)
    have hM0Out : m0.bytes p = baseMem.bytes p :=
      zeroMemWords_outside baseMem
        (by rw [hBufNat]; dsimp only [allocSize]; unfold headerBytes naturalLimbBytes at hFit ⊢; omega)
        (by rw [hBufNat]; dsimp only [allocSize]; unfold headerBytes naturalLimbBytes at hOutB ⊢; rcases hOutB with h1 | h2 <;> omega)
    exact (hHOut.trans hM0Out).symm
  · by_cases hInHdr : p < bufAddr + headerBytes
    · rw [hLB.1 (.inl (by omega)), hHdr p (by omega) hInHdr]
      exact writeHeader32_inside_eq baseMem m0 (by rw [hBufNat]; unfold naturalLimbBytes at hFit; omega)
        (by rw [hBufNat]; omega) (by rw [hBufNat]; exact hInHdr)
    · -- Inside payload `[bufAddr + 32 .. bufAddr + 32 + 8 * L)`!
      set off := p - (bufAddr + headerBytes)
      set i := off / 8
      set k := off % 8
      have hiLt : i < L := by unfold naturalLimbBytes at hOutB; omega
      have hkLt : k < 8 := Nat.mod_lt _ (by decide)
      have hPEq : p = bufAddr + headerBytes + 8 * i + k := by omega
      have hIn := hLB.2 i (by rw [wordsToLimbs_length]; exact hiLt) (by omega) (by omega)
      rw [Nat.zero_add, wordsToLimbs_getElem _ hiLt] at hIn
      rw [hIn]
      have hPack := bytes_packLimb_eq ⟨pM, bM⟩ (bufAddr + headerBytes + 8 * i)
        (readWordAt ⟨pM, bM⟩ bufAddr (2 * i)) (readWordAt ⟨pM, bM⟩ bufAddr (2 * i + 1))
        (by unfold naturalLimbBytes at hFit; omega)
        (by unfold readWordAt; congr 1; congr 1; omega)
        (by unfold readWordAt; congr 1; congr 1; omega) k hkLt
      rw [hPEq]
      have hW64Eq : (Wasm.Mem.write64 ⟨pM, bM⟩ (UInt32.ofNat (bufAddr + headerBytes + 8 * i))
          (packLimb (readWordAt ⟨pM, bM⟩ bufAddr (2 * i)) (readWordAt ⟨pM, bM⟩ bufAddr (2 * i + 1)))).bytes
          (bufAddr + headerBytes + 8 * i + k) =
        (Wasm.Mem.write64 hdrMem (UInt32.ofNat (bufAddr + headerBytes + 8 * i))
          (packLimb (readWordAt ⟨pM, bM⟩ bufAddr (2 * i)) (readWordAt ⟨pM, bM⟩ bufAddr (2 * i + 1)))).bytes
          (bufAddr + headerBytes + 8 * i + k) := by
        have hTN : (UInt32.ofNat (bufAddr + headerBytes + 8 * i)).toNat = bufAddr + headerBytes + 8 * i :=
          UInt32.toNat_ofNat_of_lt' (by unfold naturalLimbBytes at hFit; omega)
        simp only [Wasm.Mem.write64, hTN]
        match k with
        | 0 | 1 | 2 | 3 | 4 | 5 | 6 | 7 => simp
      exact hPack.trans hW64Eq

end WordBuffer

/-! ## Section 2: In-Place Word Shift & Comba Squaring / Multiply-by-Base Loops -/

section CombaLoops

/-- Adapted Wasm program for the downward word shift (`sqShift` / `mulShift`). -/
def powShiftLoopProg : Wasm.Program := [
  .loop 0 0 [
    .localGet pInner,
    .iff 0 0 ([
      .localGet pInner, .const 1, .sub, .localSet pInner,
      .localGet pShift, .localGet pInner, .add, .localSet pAux] ++
      powWordAddrProg pBuf pAux ++
      powWordAddrProg pBuf pInner ++ [
      .load32 0, .store32 0,
      .br 1]) []]]

/-- Helper: address arithmetic for `powWordAddrProg` at `bufAddr` and word index `idx`. -/
theorem powWordAddr_val {bufAddr idx : Nat} (hFit : bufAddr + headerBytes + 4 * idx + 4 ≤ UInt32.size) :
    let w := (UInt32.ofNat idx <<< (2 % 32 : UInt32)) + (UInt32.ofNat headerBytes + UInt32.ofNat bufAddr)
    w = UInt32.ofNat (bufAddr + headerBytes + 4 * idx) ∧ w.toNat = bufAddr + headerBytes + 4 * idx := by
  have hShl : UInt32.ofNat idx <<< (2 % 32 : UInt32) = UInt32.ofNat (4 * idx) := by
    apply UInt32.toNat_inj.mp
    rw [UInt32.toNat_shiftLeft, UInt32.toNat_ofNat_of_lt' (by omega),
      UInt32.toNat_ofNat_of_lt' (by omega)]
    change (idx <<< 2) % 4294967296 = 4 * idx
    rw [Nat.shiftLeft_eq]
    have hFit' : bufAddr + headerBytes + 4 * idx + 4 ≤ 4294967296 := hFit
    omega
  have hEq : (UInt32.ofNat idx <<< (2 % 32 : UInt32)) + (UInt32.ofNat headerBytes + UInt32.ofNat bufAddr) =
      UInt32.ofNat (bufAddr + headerBytes + 4 * idx) := by
    rw [hShl, UInt32.add_comm, UInt32.add_comm (UInt32.ofNat headerBytes),
      ← UInt32.ofNat_add, ← UInt32.ofNat_add]
  exact ⟨hEq, by rw [hEq, UInt32.toNat_ofNat_of_lt' (by omega)]⟩

/-- Execution of `powShiftLoopProg`: copies `buf[0 .. m - 1]` to `buf[shift .. shift + m - 1]`
in reverse order (`i = m - 1` down to `0`), modifying ONLY bytes in
`[bufAddr + 32 .. bufAddr + 32 + 4 * capWords)` and ONLY locals `{pInner, pAux}`. -/
theorem wp_powShiftLoop {n : Wasm.Module} {rest : Wasm.Program} {Q : Wasm.Assertion Unit}
    {b : Store Unit} {loc : Wasm.Locals} {bufAddr capWords m shift : Nat}
    (hSh : PowShape loc)
    (hShiftEq : shift + m = capWords)
    (hFit : bufAddr + headerBytes + 4 * capWords ≤ UInt32.size)
    (hIn : bufAddr + headerBytes + 4 * capWords ≤ b.mem.pages * wasmPageBytes)
    (hBuf : loc.get pBuf = some (.i32 (UInt32.ofNat bufAddr)))
    (hShift : loc.get pShift = some (.i32 (UInt32.ofNat shift)))
    (hInner : loc.get pInner = some (.i32 (UInt32.ofNat m)))
    (hCont : ∀ (loc' : Wasm.Locals) (mem' : Wasm.Mem),
      PowShape loc' →
      mem'.pages = b.mem.pages →
      (∀ p, p < bufAddr + headerBytes ∨ bufAddr + headerBytes + 4 * capWords ≤ p →
        mem'.bytes p = b.mem.bytes p) →
      (∀ i < m, readWordAt mem' bufAddr (shift + i) = readWordAt b.mem bufAddr i) →
      (∀ k, k ≠ pInner → k ≠ pAux → loc'.get k = loc.get k) →
      Wasm.wp n rest Q { b with mem := mem' } { loc' with values := [] } {}) :
    Wasm.wp n (powShiftLoopProg ++ rest) Q b { loc with values := [] } {} := by
  have hGetV : ∀ (l : Wasm.Locals) k vs, ({ l with values := vs } : Wasm.Locals).get k = l.get k :=
    fun _ _ _ => rfl
  let Inv : Wasm.AssertionF Unit := fun st s =>
    s.values = [] ∧ PowShape s ∧
    (∀ k, k ≠ pInner → k ≠ pAux → s.get k = loc.get k) ∧
    ∃ (mem' : Wasm.Mem) (rem : Nat),
      st = { b with mem := mem' } ∧
      rem ≤ m ∧
      s.get pInner = some (.i32 (UInt32.ofNat rem)) ∧
      mem'.pages = b.mem.pages ∧
      (∀ p, p < bufAddr + headerBytes ∨ bufAddr + headerBytes + 4 * capWords ≤ p →
        mem'.bytes p = b.mem.bytes p) ∧
      (∀ i < rem, readWordAt mem' bufAddr i = readWordAt b.mem bufAddr i) ∧
      (∀ i, rem ≤ i → i < m → readWordAt mem' bufAddr (shift + i) = readWordAt b.mem bufAddr i)
  let μ : Store Unit → Wasm.Locals → Nat := fun _ s =>
    match s.get pInner with
    | some (.i32 r) => r.toNat
    | _ => 0
  have hInv0 : Inv b { loc with values := [] } :=
    ⟨rfl, hSh, fun _ _ _ => rfl, b.mem, m, by cases b; rfl, Nat.le_refl _, hInner, rfl,
      fun _ _ => rfl, fun _ _ => rfl, fun _ h1 h2 => by omega⟩
  simp only [powShiftLoopProg, List.cons_append, List.nil_append]
  refine Wasm.wp_loop_cons Inv μ hInv0 ?_
  rintro cur s ⟨hVals, hShS, hSO, mem', rem, rfl, hRemLe, hSIn, hPg, hOut, hLow, hHigh⟩
  have hSVal : s = { s with values := [] } := by cases s; simp at hVals; subst hVals; rfl
  rw [hSVal]
  simp only [Wasm.wp_localGet_cons, hGetV, hSIn]
  cases rem with
  | zero =>
    apply Wasm.wp_iff_cons rfl
    rw [ite_eq_right (by decide : ¬ UInt32.ofNat 0 ≠ 0), Wasm.wp_nil]
    simp only [List.take_zero, List.drop_zero, List.nil_append, Wasm.wp_nil]
    exact hCont s mem' hShS hPg hOut (fun i hi => hHigh i (Nat.zero_le _) hi) hSO
  | succ r =>
    have hNe0 : UInt32.ofNat (r + 1) ≠ 0 := by
      intro hZ
      have := congrArg UInt32.toNat hZ
      rw [UInt32.toNat_ofNat_of_lt' (by omega), UInt32.toNat_zero] at this; omega
    have hSub : UInt32.ofNat (r + 1) - 1 = UInt32.ofNat r := by
      apply UInt32.toNat_inj.mp
      rw [UInt32.toNat_sub_of_le _ _ (by rw [UInt32.le_iff_toNat_le, UInt32.toNat_ofNat_of_lt' (by omega), UInt32.toNat_one]; omega),
        UInt32.toNat_ofNat_of_lt' (by omega), UInt32.toNat_ofNat_of_lt' (by omega)]; rfl
    have hAddS : UInt32.ofNat r + UInt32.ofNat shift = UInt32.ofNat (shift + r) := by
      rw [UInt32.add_comm, ← UInt32.ofNat_add]
    apply Wasm.wp_iff_cons rfl
    rw [ite_eq_left hNe0]
    simp only [List.take_zero, List.drop_zero, List.nil_append, List.cons_append,
      Wasm.wp_localGet_cons, hGetV, hSIn, Wasm.wp_const_cons, Wasm.wp_sub_cons, hSub]
    refine wp_set_pow hShS (by decide) fun s1 hSh1 h1 h1O => ?_
    have hS1Sh := (h1O pShift (by decide)).trans ((hSO pShift (by decide) (by decide)).trans hShift)
    simp only [Wasm.wp_localGet_cons, hGetV, hS1Sh, h1, Wasm.wp_add_cons, hAddS]
    refine wp_set_pow hSh1 (by decide) fun s2 hSh2 h2 h2O => ?_
    have hS2Buf := (h2O pBuf (by decide)).trans ((h1O pBuf (by decide)).trans ((hSO pBuf (by decide) (by decide)).trans hBuf))
    have hS2In := (h2O pInner (by decide)).trans h1
    obtain ⟨hDstEq, hDstNat⟩ := powWordAddr_val (bufAddr := bufAddr) (idx := shift + r) (by omega)
    obtain ⟨hSrcEq, hSrcNat⟩ := powWordAddr_val (bufAddr := bufAddr) (idx := r) (by omega)
    have hSrcIn : ¬ (mem'.pages * 65536 < (UInt32.ofNat (bufAddr + headerBytes + 4 * r)).toNat + 4) := by
      rw [hPg, ← hSrcEq, hSrcNat, ← show wasmPageBytes = 65536 from rfl]; omega
    have hDstIn : ¬ (mem'.pages * 65536 < (UInt32.ofNat (bufAddr + headerBytes + 4 * (shift + r))).toNat + 4) := by
      rw [hPg, ← hDstEq, hDstNat, ← show wasmPageBytes = 65536 from rfl]; omega
    set val := readWordAt mem' bufAddr r
    have hValEq : val = readWordAt b.mem bufAddr r := hLow r (by omega)
    set mem2 := mem'.write32 (UInt32.ofNat (bufAddr + headerBytes + 4 * (shift + r))) val
    simp only [powWordAddrProg, List.cons_append, List.nil_append, Wasm.wp_localGet_cons,
      hGetV, hS2Buf, h2, hS2In, Wasm.wp_const_cons, Wasm.wp_add_cons, Wasm.wp_shl_cons,
      hDstEq, hSrcEq, Wasm.wp_load32_cons, UInt32.add_zero, UInt32.toNat_zero, Nat.add_zero,
      ite_eq_right hSrcIn, Wasm.wp_store32_cons, ite_eq_right hDstIn, Wasm.wp_br_cons]
    have hO2 : ∀ p, p < bufAddr + headerBytes ∨ bufAddr + headerBytes + 4 * capWords ≤ p →
        mem2.bytes p = b.mem.bytes p := fun p hp => by
      have hDisj : p < (UInt32.ofNat (bufAddr + headerBytes + 4 * (shift + r))).toNat ∨
          (UInt32.ofNat (bufAddr + headerBytes + 4 * (shift + r))).toNat + 4 ≤ p := by
        rw [← hDstEq, hDstNat]; rcases hp with h1' | h2' <;> omega
      rw [FirTalos.Linking.mem_write32_byte_outside hDisj, hOut p hp]
    refine ⟨⟨rfl, hSh2, fun k hK1 hK2 => (h2O k hK2).trans ((h1O k hK1).trans (hSO k hK1 hK2)),
      mem2, r, rfl, by omega, hS2In, hPg, hO2, ?_, ?_⟩, ?_⟩
    · intro i hi
      have hNe : shift + r ≠ i := by omega
      rw [write32_readWordAt_ne mem' bufAddr (shift + r) i val (by omega) (by omega) hNe]
      exact hLow i (by omega)
    · intro i hLoI hHiI
      by_cases hEq : i = r
      · subst hEq
        rw [write32_readWordAt_eq mem' bufAddr (shift + i) val (by omega), hValEq]
      · have hNe : shift + r ≠ shift + i := by omega
        rw [write32_readWordAt_ne mem' bufAddr (shift + r) (shift + i) val (by omega) (by omega) hNe]
        exact hHigh i (by omega) hHiI
    · simp only [μ, hGetV, hSIn, hS2In, UInt32.toNat_ofNat_of_lt' (by omega : r + 1 < UInt32.size),
        UInt32.toNat_ofNat_of_lt' (by omega : r < UInt32.size)]; omega

/-- Adapted Wasm program for `sqCol` loop (columns `0 .. 2*m - 2`) and final carry store. -/
def powCombaSqProg : Wasm.Program := [
  .constI64 0, .localSet pAccLoM,
  .constI64 0, .localSet pAccLoB,
  .localGet pCurWords, .const 1, .shl, .const 1, .sub, .localSet pColLimit,
  .const 0, .localSet pCol,
  .loop 0 0 [
    .localGet pCol, .localGet pColLimit, .ltU,
    .iff 0 0 ([
      .localGet pCol, .localGet pCurWords, .ltU,
      .iff 0 0
        [.const 0, .localSet pInner, .localGet pCol, .localSet pInnerEnd]
        [.localGet pCol, .localGet pCurWords, .sub, .const 1, .add, .localSet pInner,
         .localGet pCurWords, .const 1, .sub, .localSet pInnerEnd],
      .loop 0 0 [
        .localGet pInner, .localGet pInnerEnd, .leU,
        .iff 0 0 ([
          .localGet pShift, .localGet pInner, .add, .localSet pAux,
          .localGet pShift, .localGet pCol, .localGet pInner, .sub, .add, .localSet pAux2] ++
          powWordAddrProg pBuf pAux ++ [.load32 0, .extendUI32] ++
          powWordAddrProg pBuf pAux2 ++ [.load32 0, .extendUI32,
          .mulI64, .localSet pAccHiM,
          .localGet pAccLoM, .localGet pAccHiM, .addI64, .localSet pAccHiB,
          .localGet pAccHiB, .localGet pAccLoM, .ltUI64,
          .iff 0 0 [.localGet pAccLoB, .constI64 1, .addI64, .localSet pAccLoB] [],
          .localGet pAccHiB, .localSet pAccLoM,
          .localGet pInner, .const 1, .add, .localSet pInner,
          .br 1]) []]] ++
      powWordAddrProg pBuf pCol ++ [
      .localGet pAccLoM, .wrapI64, .store32 0,
      .localGet pAccLoM, .constI64 32, .shrUI64,
      .localGet pAccLoB, .constI64 32, .shlI64, .orI64, .localSet pAccLoM,
      .localGet pAccLoB, .constI64 32, .shrUI64, .localSet pAccLoB,
      .localGet pCol, .const 1, .add, .localSet pCol,
      .br 1]) []],
  .localGet pAccLoM, .wrapI64, .localSet pAux,
  .localGet pAux,
  .iff 0 0
    (powWordAddrProg pBuf pColLimit ++ [
      .localGet pAux, .store32 0,
      .localGet pColLimit, .const 1, .add, .localSet pCurWords])
    [.localGet pColLimit, .localSet pCurWords]]

/-- 128-bit accumulator addition helper (`acc = accLo + 2^64 * accHi`). -/
private theorem acc128_add_spec (accLo accHi prod : UInt64)
    (hHiLt : accHi.toNat + 1 < 2 ^ 64) :
    let sum := accLo + prod
    let hi' := if sum < accLo then accHi + 1 else accHi
    sum.toNat + hi'.toNat * 2 ^ 64 = accLo.toNat + accHi.toNat * 2 ^ 64 + prod.toNat := by
  intro sum hi'
  have hL : accLo.toNat < 2 ^ 64 := accLo.toNat_lt
  have hP : prod.toNat < 2 ^ 64 := prod.toNat_lt
  have hSum : sum.toNat = (accLo.toNat + prod.toNat) % 2 ^ 64 := UInt64.toNat_add accLo prod
  by_cases hOv : 2 ^ 64 ≤ accLo.toNat + prod.toNat
  · have hSumEq : sum.toNat = accLo.toNat + prod.toNat - 2 ^ 64 := by
      conv_lhs => rw [hSum, ← Nat.sub_add_cancel hOv, Nat.add_mod_right, Nat.mod_eq_of_lt (by omega)]
    have hLt : sum < accLo := by rw [UInt64.lt_iff_toNat_lt, hSumEq]; omega
    simp only [hi', if_pos hLt, UInt64.toNat_add, UInt64.toNat_one, Nat.mod_eq_of_lt hHiLt, hSumEq]
    omega
  · have hSumEq : sum.toNat = accLo.toNat + prod.toNat := by rw [hSum, Nat.mod_eq_of_lt (by omega)]
    have hNotLt : ¬ (sum < accLo) := by rw [UInt64.lt_iff_toNat_lt, hSumEq]; omega
    simp only [hi', if_neg hNotLt, hSumEq]; omega

/-- 128-bit accumulator shift-right-by-32 helper (`acc >>> 32`). -/
private theorem acc128_shr32_spec (accLo accHi : UInt64) :
    let lo' := (accLo >>> 32) ||| (accHi <<< 32)
    let hi' := accHi >>> 32
    lo'.toNat + hi'.toNat * 2 ^ 64 = (accLo.toNat + accHi.toNat * 2 ^ 64) / 2 ^ 32 ∧
    accLo.toUInt32.toNat = (accLo.toNat + accHi.toNat * 2 ^ 64) % 2 ^ 32 := by
  intro lo' hi'
  have hLoShr : (accLo >>> (32 : UInt64)).toNat = accLo.toNat / 2 ^ 32 := by
    rw [UInt64.toNat_shiftRight, show (32 : UInt64).toNat % 64 = 32 from rfl, Nat.shiftRight_eq_div_pow]
  have hLoShrLt : (accLo >>> (32 : UInt64)).toNat < 2 ^ 32 := by
    rw [hLoShr]; have hLt := accLo.toNat_lt
    exact (Nat.div_lt_iff_lt_mul (by decide : 0 < 2 ^ 32)).mpr (by simpa [show (2 ^ 32 : Nat) * 2 ^ 32 = 2 ^ 64 by decide] using hLt)
  have hHiShr : hi'.toNat = accHi.toNat / 2 ^ 32 := by
    rw [UInt64.toNat_shiftRight, show (32 : UInt64).toNat % 64 = 32 from rfl, Nat.shiftRight_eq_div_pow]
  have hHiShl : (accHi <<< (32 : UInt64)).toNat = (accHi.toNat % 2 ^ 32) * 2 ^ 32 := by
    rw [UInt64.toNat_shiftLeft, show (32 : UInt64).toNat % 64 = 32 from rfl, Nat.shiftLeft_eq]
    have hP : 2 ^ 64 = 2 ^ 32 * 2 ^ 32 := by decide
    rw [hP, Nat.mul_mod_mul_right]
  have hLo' : lo'.toNat = accLo.toNat / 2 ^ 32 + (accHi.toNat % 2 ^ 32) * 2 ^ 32 := by
    rw [UInt64.toNat_or, hHiShl]
    have hOr : (accLo >>> 32).toNat ||| ((accHi.toNat % 2 ^ 32) * 2 ^ 32) =
        (accLo >>> 32).toNat + (accHi.toNat % 2 ^ 32) * 2 ^ 32 := by
      apply Nat.eq_of_testBit_eq; intro i
      rw [Nat.testBit_or, Nat.mul_comm _ (2 ^ 32), Nat.testBit_two_pow_mul,
        Nat.add_comm _ (2 ^ 32 * _), Nat.testBit_two_pow_mul_add _ hLoShrLt]
      by_cases hi : 32 ≤ i
      · have hB : (accLo >>> 32).toNat.testBit i = false :=
          Nat.testBit_lt_two_pow (Nat.lt_of_lt_of_le hLoShrLt (Nat.pow_le_pow_right (by omega) hi))
        rw [hB, ite_eq_right (Nat.not_lt.mpr hi)]
        simp [hi]
      · simp [hi]
    rw [hOr, hLoShr]
  constructor
  · rw [hLo', hHiShr]
    have hDM := Nat.div_add_mod accHi.toNat (2 ^ 32)
    have h264 : (2 ^ 64 : Nat) = 2 ^ 32 * 2 ^ 32 := by decide
    have hDiv : (accLo.toNat + accHi.toNat * 2 ^ 64) / 2 ^ 32 = accLo.toNat / 2 ^ 32 + accHi.toNat * 2 ^ 32 := by
      rw [h264, ← Nat.mul_assoc, Nat.add_mul_div_right _ _ (by decide : 0 < 2 ^ 32)]
    rw [hDiv]; omega
  · rw [UInt64.toNat_toUInt32]
    have h264 : (2 ^ 64 : Nat) = 2 ^ 32 * 2 ^ 32 := by decide
    rw [h264, ← Nat.mul_assoc, Nat.add_mul_mod_self_right]

/-- Execution of `powCombaSqProg`: computes `x * x` in-place in `[bufAddr + 32 .. bufAddr + 32 + 4*(2*m))`
from the shifted copy `u(i) = readWordAt b.mem bufAddr (shift + i)` (`0 ≤ i < m`),
updating ONLY `[bufAddr + 32 .. bufAddr + 32 + 4 * capWords)` and setting `pCurWords` to the exact
nonzero-top word count `m' ∈ {2*m - 1, 2*m}` of `x * x`! -/
theorem wp_powCombaSq {n : Wasm.Module} {rest : Wasm.Program} {Q : Wasm.Assertion Unit}
    {b : Store Unit} {loc : Wasm.Locals} {bufAddr capWords m shift x : Nat}
    (hSh : PowShape loc)
    (hmPos : 1 ≤ m) (hShiftEq : shift + m = capWords) (hRoom : 2 * m ≤ capWords)
    (hCapLt : capWords ≤ 2 * 536870907)
    (hFit : bufAddr + headerBytes + 4 * capWords ≤ UInt32.size)
    (hIn : bufAddr + headerBytes + 4 * capWords ≤ b.mem.pages * wasmPageBytes)
    (hBuf : loc.get pBuf = some (.i32 (UInt32.ofNat bufAddr)))
    (hCur : loc.get pCurWords = some (.i32 (UInt32.ofNat m)))
    (hShift : loc.get pShift = some (.i32 (UInt32.ofNat shift)))
    (hValX : wordsValue (fun i => readWordAt b.mem bufAddr (shift + i)) m = x)
    (hTopX : readWordAt b.mem bufAddr (shift + (m - 1)) ≠ 0)
    (hCont : ∀ (loc' : Wasm.Locals) (mem' : Wasm.Mem) (m' : Nat),
      PowShape loc' →
      mem'.pages = b.mem.pages →
      (∀ p, p < bufAddr + headerBytes ∨ bufAddr + headerBytes + 4 * capWords ≤ p →
        mem'.bytes p = b.mem.bytes p) →
      1 ≤ m' → m' ≤ 2 * m →
      loc'.get pCurWords = some (.i32 (UInt32.ofNat m')) →
      wordsValue (readWordAt mem' bufAddr) m' = x * x →
      readWordAt mem' bufAddr (m' - 1) ≠ 0 →
      (∀ k, k ∈ [pLeft, pRight, pLeftCnt, pBaseWords, pLoLimbs, pHiLimbs, pCapLimbs,
        pCapWords, pMode, pBuf, pBitIdx, pExp64] → loc'.get k = loc.get k) →
      Wasm.wp n rest Q { b with mem := mem' } { loc' with values := [] } {}) :
    Wasm.wp n (powCombaSqProg ++ rest) Q b { loc with values := [] } {} := by
  have hGetV : ∀ (l : Wasm.Locals) k vs, ({ l with values := vs } : Wasm.Locals).get k = l.get k :=
    fun _ _ _ => rfl
  let u : Nat → UInt32 := fun i => readWordAt b.mem bufAddr (shift + i)
  have hMlt32 : m < UInt32.size := by change m < 4294967296; omega
  have hLimLt32 : 2 * m - 1 < UInt32.size := by change _ < 4294967296; omega
  have hShl1 : UInt32.ofNat m <<< (1 % 32 : UInt32) = UInt32.ofNat (2 * m) := by
    apply UInt32.toNat_inj.mp
    rw [UInt32.toNat_shiftLeft, UInt32.toNat_ofNat_of_lt' hMlt32,
      UInt32.toNat_ofNat_of_lt' (by change 2 * m < 4294967296; omega)]
    change (m <<< 1) % 4294967296 = 2 * m; rw [Nat.shiftLeft_eq]; omega
  have hColLimEq : UInt32.ofNat (2 * m) - 1 = UInt32.ofNat (2 * m - 1) := by
    apply UInt32.toNat_inj.mp
    rw [UInt32.toNat_sub_of_le _ _ (by rw [UInt32.le_iff_toNat_le, UInt32.toNat_ofNat_of_lt' (by change _ < 4294967296; omega), UInt32.toNat_one]; omega),
      UInt32.toNat_ofNat_of_lt' (by change _ < 4294967296; omega), UInt32.toNat_one,
      UInt32.toNat_ofNat_of_lt' hLimLt32]
  have hMod32 : (32 : UInt64) % 64 = 32 := rfl
  -- Step initialization of `accLoM := 0`, `accLoB := 0`, `colLimit := 2*m - 1`, `col := 0`
  simp only [powCombaSqProg, List.cons_append, List.nil_append, Wasm.wp_constI64_cons]
  refine wp_set_pow hSh (by decide) fun l1 hSh1 h1 h1O => ?_
  simp only [Wasm.wp_constI64_cons]
  refine wp_set_pow hSh1 (by decide) fun l2 hSh2 h2 h2O => ?_
  have hL2Cur := (h2O pCurWords (by decide)).trans ((h1O pCurWords (by decide)).trans hCur)
  simp only [Wasm.wp_localGet_cons, hGetV, hL2Cur, Wasm.wp_const_cons, Wasm.wp_shl_cons,
    hShl1, Wasm.wp_sub_cons, hColLimEq]
  refine wp_set_pow hSh2 (by decide) fun l3 hSh3 h3 h3O => ?_
  simp only [Wasm.wp_const_cons]
  refine wp_set_pow hSh3 (by decide) fun l4 hSh4 h4 h4O => ?_
  let keepSet : List Nat := [pLeft, pRight, pLeftCnt, pBaseWords, pLoLimbs, pHiLimbs, pCapLimbs,
    pCapWords, pMode, pBuf, pBitIdx, pExp64, pShift, pCurWords, pColLimit]
  let InvCol : Wasm.AssertionF Unit := fun st s =>
    s.values = [] ∧ PowShape s ∧
    (∀ k, k ∈ [pLeft, pRight, pLeftCnt, pBaseWords, pLoLimbs, pHiLimbs, pCapLimbs,
      pCapWords, pMode, pBuf, pBitIdx, pExp64] → s.get k = loc.get k) ∧
    s.get pShift = some (.i32 (UInt32.ofNat shift)) ∧
    s.get pCurWords = some (.i32 (UInt32.ofNat m)) ∧
    s.get pColLimit = some (.i32 (UInt32.ofNat (2 * m - 1))) ∧
    ∃ (mem' : Wasm.Mem) (c : Nat) (accLo accHi : UInt64),
      st = { b with mem := mem' } ∧
      c ≤ 2 * m - 1 ∧
      s.get pCol = some (.i32 (UInt32.ofNat c)) ∧
      s.get pAccLoM = some (.i64 accLo) ∧
      s.get pAccLoB = some (.i64 accHi) ∧
      mem'.pages = b.mem.pages ∧
      (∀ p, p < bufAddr + headerBytes ∨ bufAddr + headerBytes + 4 * c ≤ p →
        mem'.bytes p = b.mem.bytes p) ∧
      (∀ j < c, readWordAt mem' bufAddr j = (combaRec u u m m c).1 j) ∧
      accLo.toNat + accHi.toNat * 2 ^ 64 = (combaRec u u m m c).2 ∧
      (combaRec u u m m c).2 < (m + 1) * 2 ^ 32
  let μCol : Store Unit → Wasm.Locals → Nat := fun _ s =>
    match s.get pCol with
    | some (.i32 c) => (2 * m - 1) - c.toNat
    | _ => 0
  have hL4Keep : ∀ k, k ∈ [pLeft, pRight, pLeftCnt, pBaseWords, pLoLimbs, pHiLimbs, pCapLimbs,
      pCapWords, pMode, pBuf, pBitIdx, pExp64] → l4.get k = loc.get k := by
    intro k hk
    have hNe : k ≠ pCol ∧ k ≠ pColLimit ∧ k ≠ pAccLoB ∧ k ≠ pAccLoM := by
      simp at hk; rcases hk with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> decide
    exact (h4O k hNe.1).trans ((h3O k hNe.2.1).trans ((h2O k hNe.2.2.1).trans (h1O k hNe.2.2.2)))
  have hInv0 : InvCol b { l4 with values := [] } :=
    ⟨rfl, hSh4, hL4Keep,
      (h4O pShift (by decide)).trans ((h3O pShift (by decide)).trans ((h2O pShift (by decide)).trans ((h1O pShift (by decide)).trans hShift))),
      (h4O pCurWords (by decide)).trans ((h3O pCurWords (by decide)).trans hL2Cur),
      (h4O pColLimit (by decide)).trans h3,
      b.mem, 0, 0, 0, by cases b; rfl, Nat.zero_le _, h4,
      (h4O pAccLoM (by decide)).trans ((h3O pAccLoM (by decide)).trans ((h2O pAccLoM (by decide)).trans h1)),
      (h4O pAccLoB (by decide)).trans ((h3O pAccLoB (by decide)).trans h2),
      rfl, fun _ _ => rfl, fun _ hj => by omega, rfl, by simp [combaRec]⟩
  refine Wasm.wp_loop_cons InvCol μCol hInv0 ?_
  rintro cur s ⟨hVals, hShS, hSKeep, hSSh, hSCur, hSLim, mem', c, accLo, accHi,
    rfl, hcLe, hSCol, hSALo, hSAHi, hPg, hOutC, hWordsC, hCarryC, hCarryBnd⟩
  have hSVal : s = { s with values := [] } := by cases s; simp at hVals; subst hVals; rfl
  rw [hSVal]
  have hcLt32 : c < UInt32.size := by change c < 4294967296; omega
  simp only [Wasm.wp_localGet_cons, hGetV, hSCol, hSLim, Wasm.wp_ltU_cons]
  by_cases hcLt : c < 2 * m - 1
  · have hLtU : UInt32.ofNat c < UInt32.ofNat (2 * m - 1) := by
      rw [UInt32.lt_iff_toNat_lt, UInt32.toNat_ofNat_of_lt' hcLt32,
        UInt32.toNat_ofNat_of_lt' hLimLt32]; exact hcLt
    rw [ite_eq_left hLtU]
    apply Wasm.wp_iff_cons rfl
    rw [ite_eq_left (by decide : (1 : UInt32) ≠ 0)]
    let iStart : Nat := if c < m then 0 else c - m + 1
    let iEnd : Nat := if c < m then c else m - 1
    have hiBounds : iStart ≤ iEnd ∧ iEnd < m := by
      dsimp only [iStart, iEnd]; split <;> omega
    -- Step the `c < m` range setup (`pInner := iStart`, `pInnerEnd := iEnd`)
    have hAfterRange : ∀ (Q_col : Wasm.Assertion Unit) (sR : Wasm.Locals), PowShape sR →
        sR.get pInner = some (.i32 (UInt32.ofNat iStart)) →
        sR.get pInnerEnd = some (.i32 (UInt32.ofNat iEnd)) →
        (∀ k, k ≠ pInner → k ≠ pInnerEnd → sR.get k = s.get k) →
        (∀ (st' : Store Unit) (s' : Wasm.Locals),
          InvCol st' { s' with values := [] } →
          μCol st' { s' with values := [] } < μCol { b with mem := mem' } { s with values := [] } →
          Q_col (.Break 1 st' { s' with values := [] })) →
        Wasm.wp n ([
          .loop 0 0 [
            .localGet pInner, .localGet pInnerEnd, .leU,
            .iff 0 0 ([
              .localGet pShift, .localGet pInner, .add, .localSet pAux,
              .localGet pShift, .localGet pCol, .localGet pInner, .sub, .add, .localSet pAux2] ++
              powWordAddrProg pBuf pAux ++ [.load32 0, .extendUI32] ++
              powWordAddrProg pBuf pAux2 ++ [.load32 0, .extendUI32,
              .mulI64, .localSet pAccHiM,
              .localGet pAccLoM, .localGet pAccHiM, .addI64, .localSet pAccHiB,
              .localGet pAccHiB, .localGet pAccLoM, .ltUI64,
              .iff 0 0 [.localGet pAccLoB, .constI64 1, .addI64, .localSet pAccLoB] [],
              .localGet pAccHiB, .localSet pAccLoM,
              .localGet pInner, .const 1, .add, .localSet pInner,
              .br 1]) []]] ++
          powWordAddrProg pBuf pCol ++ [
          .localGet pAccLoM, .wrapI64, .store32 0,
          .localGet pAccLoM, .constI64 32, .shrUI64,
          .localGet pAccLoB, .constI64 32, .shlI64, .orI64, .localSet pAccLoM,
          .localGet pAccLoB, .constI64 32, .shrUI64, .localSet pAccLoB,
          .localGet pCol, .const 1, .add, .localSet pCol,
          .br 1])
          Q_col { b with mem := mem' } { sR with values := [] } {} := by
      intro Q_col sR hShR hRIn hREnd hRO hQColBr
      let partialSum : Nat → Nat := fun k =>
        (List.range k).foldl (fun acc t =>
          let i := iStart + t
          acc + (u i).toNat * (u (c - i)).toNat) 0
      have hPartialStep : ∀ k, partialSum (k + 1) =
          partialSum k + (u (iStart + k)).toNat * (u (c - (iStart + k))).toNat := by
        intro k; simp [partialSum, List.range_succ, List.foldl_append]
      have hPartialFull : partialSum (iEnd + 1 - iStart) = colSum u u m m c := rfl
      have hPartialLe : ∀ k ≤ iEnd + 1 - iStart, partialSum k ≤ k * 2 ^ 64 := by
        intro k
        induction k with
        | zero => intro _; simp [partialSum]
        | succ k ih =>
          intro hk
          rw [hPartialStep]
          have h1 := ih (by omega)
          have hu1 : (u (iStart + k)).toNat < 2 ^ 32 := (u _).toNat_lt
          have hu2 : (u (c - (iStart + k))).toNat < 2 ^ 32 := (u _).toNat_lt
          have hP : (u (iStart + k)).toNat * (u (c - (iStart + k))).toNat < 2 ^ 64 := by
            have := Nat.mul_lt_mul_of_lt_of_lt hu1 hu2
            simpa [show (2 ^ 32 : Nat) * 2 ^ 32 = 2 ^ 64 by decide] using this
          rw [Nat.add_mul, Nat.one_mul]; omega
      let InvIn : Wasm.AssertionF Unit := fun st si =>
        st = { b with mem := mem' } ∧ si.values = [] ∧ PowShape si ∧
        (∀ k, k ∈ [pLeft, pRight, pLeftCnt, pBaseWords, pLoLimbs, pHiLimbs, pCapLimbs,
          pCapWords, pMode, pBuf, pBitIdx, pExp64] → si.get k = loc.get k) ∧
        si.get pShift = some (.i32 (UInt32.ofNat shift)) ∧
        si.get pCurWords = some (.i32 (UInt32.ofNat m)) ∧
        si.get pColLimit = some (.i32 (UInt32.ofNat (2 * m - 1))) ∧
        si.get pCol = some (.i32 (UInt32.ofNat c)) ∧
        si.get pInnerEnd = some (.i32 (UInt32.ofNat iEnd)) ∧
        ∃ (k : Nat) (aLo aHi : UInt64),
          k ≤ iEnd + 1 - iStart ∧
          si.get pInner = some (.i32 (UInt32.ofNat (iStart + k))) ∧
          si.get pAccLoM = some (.i64 aLo) ∧
          si.get pAccLoB = some (.i64 aHi) ∧
          aLo.toNat + aHi.toNat * 2 ^ 64 = (combaRec u u m m c).2 + partialSum k
      let μIn : Store Unit → Wasm.Locals → Nat := fun _ si =>
        match si.get pInner with
        | some (.i32 idx) => (iEnd + 1) - idx.toNat
        | _ => 0
      have hInvIn0 : InvIn { b with mem := mem' } { sR with values := [] } :=
        ⟨rfl, rfl, hShR,
          fun k hk => (hRO k (by simp at hk; rcases hk with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> decide)
            (by simp at hk; rcases hk with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> decide)).trans (hSKeep k hk),
          (hRO pShift (by decide) (by decide)).trans hSSh,
          (hRO pCurWords (by decide) (by decide)).trans hSCur,
          (hRO pColLimit (by decide) (by decide)).trans hSLim,
          (hRO pCol (by decide) (by decide)).trans hSCol,
          hREnd, 0, accLo, accHi, Nat.zero_le _, by simpa using hRIn,
          (hRO pAccLoM (by decide) (by decide)).trans hSALo,
          (hRO pAccLoB (by decide) (by decide)).trans hSAHi, by simp [partialSum]; exact hCarryC⟩
      simp only [List.cons_append, List.nil_append]
      refine Wasm.wp_loop_cons InvIn μIn hInvIn0 ?_
      rintro stI si ⟨hStI, hIVals, hShI, hIKeep, hISh, hICur, hILim, hICol, hIEnd,
        k, aLo, aHi, hkLe, hIIn, hIALo, hIAHi, hIAcc⟩
      subst stI
      have hSIVal : si = { si with values := [] } := by cases si; simp at hIVals; subst hIVals; rfl
      rw [hSIVal]
      have hIdxLt32 : iStart + k < UInt32.size := by change _ < 4294967296; omega
      have hEndLt32 : iEnd < UInt32.size := by change _ < 4294967296; omega
      simp only [Wasm.wp_localGet_cons, hGetV, hIIn, hIEnd, Wasm.wp_leU_cons]
      by_cases hkLt : k < iEnd + 1 - iStart
      · have hLeU : UInt32.ofNat (iStart + k) ≤ UInt32.ofNat iEnd := by
          rw [UInt32.le_iff_toNat_le, UInt32.toNat_ofNat_of_lt' hIdxLt32,
            UInt32.toNat_ofNat_of_lt' hEndLt32]; omega
        rw [ite_eq_left hLeU]
        apply Wasm.wp_iff_cons rfl
        rw [ite_eq_left (by decide : (1 : UInt32) ≠ 0)]
        set ii := iStart + k
        set jj := c - ii
        have hiiLt : ii < m := by omega
        have hjjLt : jj < m := by
          dsimp only [jj, ii, iStart, iEnd] at hkLt ⊢; by_cases hcm : c < m <;> simp only [hcm, ↓reduceIte] at hkLt ⊢ <;> omega
        -- Zero-overlap! Both `shift + ii ≥ c` and `shift + jj ≥ c`, so `mem'` still holds `b.mem` there!
        have hOv1 : c ≤ shift + ii := by
          dsimp only [ii, iStart]; split <;> omega
        have hOv2 : c ≤ shift + jj := by
          dsimp only [jj, ii, iStart, iEnd] at hkLt ⊢; by_cases hcm : c < m <;> simp only [hcm, ↓reduceIte] at hkLt ⊢ <;> omega
        have hRd1 : readWordAt mem' bufAddr (shift + ii) = u ii := by
          unfold u readWordAt
          refine read32_congr (by omega) fun x hxLo hxHi => hOutC x (.inr (by omega))
        have hRd2 : readWordAt mem' bufAddr (shift + jj) = u jj := by
          unfold u readWordAt
          refine read32_congr (by omega) fun x hxLo hxHi => hOutC x (.inr (by omega))
        have hAddA1 : UInt32.ofNat ii + UInt32.ofNat shift = UInt32.ofNat (shift + ii) := by
          rw [UInt32.add_comm, ← UInt32.ofNat_add]
        have hSubCJ : UInt32.ofNat c - UInt32.ofNat ii = UInt32.ofNat jj := by
          apply UInt32.toNat_inj.mp
          have hiiLeC : ii ≤ c := by
            dsimp only [ii, iStart, iEnd] at hkLt ⊢; by_cases hcm : c < m <;> simp only [hcm, ↓reduceIte] at hkLt ⊢ <;> omega
          rw [UInt32.toNat_sub_of_le _ _ (by
            rw [UInt32.le_iff_toNat_le, UInt32.toNat_ofNat_of_lt' hcLt32,
              UInt32.toNat_ofNat_of_lt' hIdxLt32]; exact hiiLeC),
            UInt32.toNat_ofNat_of_lt' hcLt32, UInt32.toNat_ofNat_of_lt' hIdxLt32,
            UInt32.toNat_ofNat_of_lt' (by change jj < 4294967296; omega)]
        have hAddA2 : UInt32.ofNat jj + UInt32.ofNat shift = UInt32.ofNat (shift + jj) := by
          rw [UInt32.add_comm, ← UInt32.ofNat_add]
        obtain ⟨hA1Eq, hA1Nat⟩ := powWordAddr_val (bufAddr := bufAddr) (idx := shift + ii) (by omega)
        obtain ⟨hA2Eq, hA2Nat⟩ := powWordAddr_val (bufAddr := bufAddr) (idx := shift + jj) (by omega)
        have hA1In : ¬ (mem'.pages * 65536 < (UInt32.ofNat (bufAddr + headerBytes + 4 * (shift + ii))).toNat + 4) := by
          rw [hPg, ← hA1Eq, hA1Nat, ← show wasmPageBytes = 65536 from rfl]; omega
        have hA2In : ¬ (mem'.pages * 65536 < (UInt32.ofNat (bufAddr + headerBytes + 4 * (shift + jj))).toNat + 4) := by
          rw [hPg, ← hA2Eq, hA2Nat, ← show wasmPageBytes = 65536 from rfl]; omega
        simp only [List.take_zero, List.drop_zero, List.nil_append, List.cons_append,
          Wasm.wp_localGet_cons, hGetV, hISh, hIIn, Wasm.wp_add_cons, hAddA1]
        refine wp_set_pow hShI (by decide) fun si1 hSh1 h1 h1O => ?_
        have h1Sh := (h1O pShift (by decide)).trans hISh
        have h1Col := (h1O pCol (by decide)).trans hICol
        have h1In := (h1O pInner (by decide)).trans hIIn
        simp only [Wasm.wp_localGet_cons, hGetV, h1Sh, h1Col, h1In, Wasm.wp_sub_cons,
          hSubCJ, Wasm.wp_add_cons, hAddA2]
        refine wp_set_pow hSh1 (by decide) fun si2 hSh2 h2 h2O => ?_
        have h2Buf := (h2O pBuf (by decide)).trans ((h1O pBuf (by decide)).trans ((hIKeep pBuf (by simp)).trans hBuf))
        have h2Aux := (h2O pAux (by decide)).trans h1
        set prod : UInt64 := UInt64.ofNat (u ii).toNat * UInt64.ofNat (u jj).toNat
        have hProdNat : prod.toNat = (u ii).toNat * (u jj).toNat := by
          rw [UInt64.toNat_mul,
            UInt64.toNat_ofNat_of_lt' (Nat.lt_trans (u ii).toNat_lt (by decide)),
            UInt64.toNat_ofNat_of_lt' (Nat.lt_trans (u jj).toNat_lt (by decide))]
          have h1' : (u ii).toNat < 2 ^ 32 := (u ii).toNat_lt
          have h2' : (u jj).toNat < 2 ^ 32 := (u jj).toNat_lt
          have hLt := Nat.mul_lt_mul_of_lt_of_lt h1' h2'
          exact Nat.mod_eq_of_lt (by simpa [show (2 ^ 32 : Nat) * 2 ^ 32 = 2 ^ 64 by decide] using hLt)
        simp only [powWordAddrProg, List.cons_append, List.nil_append, Wasm.wp_localGet_cons,
          hGetV, h2Buf, h2Aux, h2, Wasm.wp_const_cons, Wasm.wp_add_cons, Wasm.wp_shl_cons,
          hA1Eq, hA2Eq, Wasm.wp_load32_cons, UInt32.add_zero, UInt32.toNat_zero, Nat.add_zero,
          ite_eq_right hA1In, ite_eq_right hA2In, show mem'.read32 (UInt32.ofNat (bufAddr + headerBytes + 4 * (shift + ii))) = u ii from hRd1,
          show mem'.read32 (UInt32.ofNat (bufAddr + headerBytes + 4 * (shift + jj))) = u jj from hRd2,
          Wasm.wp_extendUI32_cons, Wasm.wp_mulI64_cons]
        refine wp_set_pow hSh2 (by decide) fun si3 hSh3 h3 h3O => ?_
        have h3ALo := (h3O pAccLoM (by decide)).trans ((h2O pAccLoM (by decide)).trans ((h1O pAccLoM (by decide)).trans hIALo))
        have h3AHi := (h3O pAccLoB (by decide)).trans ((h2O pAccLoB (by decide)).trans ((h1O pAccLoB (by decide)).trans hIAHi))
        simp only [Wasm.wp_localGet_cons, hGetV, h3ALo, h3, Wasm.wp_addI64_cons]
        refine wp_set_pow hSh3 (by decide) fun si4 hSh4 h4 h4O => ?_
        have h4ALo := (h4O pAccLoM (by decide)).trans h3ALo
        have h4AHi := (h4O pAccLoB (by decide)).trans h3AHi
        have hHiBnd : aHi.toNat + 1 < 2 ^ 64 := by
          have hP := hPartialLe k (by omega)
          have h264 : 2 ^ 64 = 2 ^ 32 * 2 ^ 32 := by decide
          have hSub' : (m + 1) * 2 ^ 32 < 2 ^ 64 := by
            rw [h264]; exact Nat.mul_lt_mul_of_pos_right (by omega) (by decide)
          have hMul : aHi.toNat * 2 ^ 64 < (k + 1) * 2 ^ 64 := by
            have h1 : aHi.toNat * 2 ^ 64 ≤ aLo.toNat + aHi.toNat * 2 ^ 64 := Nat.le_add_left _ _
            have h2 : (combaRec u u m m c).2 + partialSum k < 2 ^ 64 + k * 2 ^ 64 :=
              Nat.add_lt_add_of_lt_of_le (Nat.lt_trans hCarryBnd hSub') hP
            rw [Nat.add_mul, Nat.one_mul, Nat.add_comm (k * 2 ^ 64)]
            exact Nat.lt_of_le_of_lt (hIAcc ▸ h1) h2
          have hLtK : aHi.toNat < k + 1 := Nat.lt_of_mul_lt_mul_right hMul
          omega
        have hAccSpec := acc128_add_spec aLo aHi prod hHiBnd
        set aLo' := aLo + prod
        set aHi' := if aLo' < aLo then aHi + 1 else aHi
        have hAddIdx : (1 : UInt32) + UInt32.ofNat ii = UInt32.ofNat (iStart + (k + 1)) := by
          rw [UInt32.add_comm, show (1 : UInt32) = UInt32.ofNat 1 from rfl, ← UInt32.ofNat_add]
          dsimp only [ii]; rw [Nat.add_assoc]
        -- Finish the inner step cleanly after the carry branch
        have hAfterCarry : ∀ (Q_in : Wasm.Assertion Unit) (si5 : Wasm.Locals), PowShape si5 →
            si5.get pAccHiB = some (.i64 aLo') →
            si5.get pAccLoB = some (.i64 aHi') →
            (∀ r, r ≠ pAccLoB → si5.get r = si4.get r) →
            (∀ (st' : Store Unit) (s' : Wasm.Locals),
              InvIn st' { s' with values := [] } →
              μIn st' { s' with values := [] } < μIn { b with mem := mem' } { si with values := [] } →
              Q_in (.Break 1 st' { s' with values := [] })) →
            Wasm.wp n [.localGet pAccHiB, .localSet pAccLoM,
              .localGet pInner, .const 1, .add, .localSet pInner, .br 1]
              Q_in { b with mem := mem' } { si5 with values := [] } {} := by
          intro Q_in si5 hSh5 h5S h5H h5O hQInBr
          simp only [Wasm.wp_localGet_cons, hGetV, h5S]
          refine wp_set_pow hSh5 (by decide) fun si6 hSh6 h6 h6O => ?_
          have h6In := (h6O pInner (by decide)).trans ((h5O pInner (by decide)).trans
            ((h4O pInner (by decide)).trans ((h3O pInner (by decide)).trans
              ((h2O pInner (by decide)).trans h1In))))
          simp only [Wasm.wp_localGet_cons, hGetV, h6In, Wasm.wp_const_cons, Wasm.wp_add_cons, hAddIdx]
          refine wp_set_pow hSh6 (by decide) fun si7 hSh7 h7 h7O => ?_
          simp only [Wasm.wp_br_cons]
          have hSame : ∀ r, r ≠ pInner → r ≠ pAccLoM → r ≠ pAccLoB → r ≠ pAccHiB → r ≠ pAccHiM →
              r ≠ pAux2 → r ≠ pAux → si7.get r = si.get r := fun r r1 r2 r3 r4 r5 r6 r7 =>
            (h7O r r1).trans ((h6O r r2).trans ((h5O r r3).trans ((h4O r r4).trans
              ((h3O r r5).trans ((h2O r r6).trans (h1O r r7))))))
          refine hQInBr { b with mem := mem' } { si7 with values := [] } ⟨rfl, rfl, hSh7,
            fun r hr => by
              have hN : r ≠ pInner ∧ r ≠ pAccLoM ∧ r ≠ pAccLoB ∧ r ≠ pAccHiB ∧ r ≠ pAccHiM ∧ r ≠ pAux2 ∧ r ≠ pAux := by
                simp at hr; rcases hr with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> decide
              exact (hSame r hN.1 hN.2.1 hN.2.2.1 hN.2.2.2.1 hN.2.2.2.2.1 hN.2.2.2.2.2.1 hN.2.2.2.2.2.2).trans (hIKeep r hr),
            (hSame pShift (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)).trans hISh,
            (hSame pCurWords (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)).trans hICur,
            (hSame pColLimit (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)).trans hILim,
            (hSame pCol (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)).trans hICol,
            (hSame pInnerEnd (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)).trans hIEnd,
            k + 1, aLo', aHi', by omega, h7,
            (h7O pAccLoM (by decide)).trans h6,
            (h7O pAccLoB (by decide)).trans ((h6O pAccLoB (by decide)).trans h5H),
            by rw [hPartialStep, ← hProdNat, ← Nat.add_assoc, ← hIAcc]; exact hAccSpec⟩ ?_
          simp only [μIn, hGetV, hIIn, h7, ii, UInt32.toNat_ofNat_of_lt' hIdxLt32,
            UInt32.toNat_ofNat_of_lt' (by change iStart + (k + 1) < 4294967296; omega)]; omega
        simp only [Wasm.wp_localGet_cons, hGetV, h4, h4ALo, Wasm.wp_ltUI64_cons]
        apply Wasm.wp_iff_cons rfl
        by_cases hOv : aLo' < aLo
        · rw [ite_eq_left hOv, ite_eq_left (by decide : (1 : UInt32) ≠ 0)]
          simp only [List.take_zero, List.drop_zero, List.nil_append]
          rw [Wasm.wp_localGet_cons, hGetV, h4AHi]; dsimp only
          rw [Wasm.wp_constI64_cons, Wasm.wp_addI64_cons]
          refine wp_set_pow hSh4 (by decide) fun si5 hSh5 h5 h5O => ?_
          rw [Wasm.wp_nil]; simp only [List.take_zero, List.drop_zero, List.nil_append]
          exact hAfterCarry _ si5 hSh5 ((h5O pAccHiB (by decide)).trans h4)
            (by simpa [aHi', hOv, UInt64.add_comm] using h5) h5O (fun _ _ hI hM => ⟨hI, hM⟩)
        · rw [ite_eq_right hOv, ite_eq_right (by decide : ¬ (0 : UInt32) ≠ 0), Wasm.wp_nil]
          simp only [List.take_zero, List.drop_zero, List.nil_append]
          exact hAfterCarry _ si4 hSh4 h4 (by simpa [aHi', hOv] using h4AHi) (fun _ _ => rfl) (fun _ _ hI hM => ⟨hI, hM⟩)
      · -- Inner loop done (`k = iEnd + 1 - iStart`)! Store column `c`, shift carry right 32, advance `c`!
        have hkEq : k = iEnd + 1 - iStart := by omega
        have hNotLeU : ¬ (UInt32.ofNat (iStart + k) ≤ UInt32.ofNat iEnd) := by
          rw [UInt32.le_iff_toNat_le, UInt32.toNat_ofNat_of_lt' hIdxLt32,
            UInt32.toNat_ofNat_of_lt' hEndLt32]; omega
        rw [ite_eq_right hNotLeU]
        apply Wasm.wp_iff_cons rfl
        rw [ite_eq_right (by decide : ¬ (0 : UInt32) ≠ 0), Wasm.wp_nil]
        simp only [List.take_zero, List.drop_zero, List.nil_append, Wasm.wp_nil]
        obtain ⟨hColAddrEq, hColAddrNat⟩ := powWordAddr_val (bufAddr := bufAddr) (idx := c) (by omega)
        have hColIn : ¬ (mem'.pages * 65536 < (UInt32.ofNat (bufAddr + headerBytes + 4 * c)).toNat + 4) := by
          rw [hPg, ← hColAddrEq, hColAddrNat, ← show wasmPageBytes = 65536 from rfl]; omega
        have hShr := acc128_shr32_spec aLo aHi
        have hTotEq : aLo.toNat + aHi.toNat * 2 ^ 64 = (combaRec u u m m c).2 + colSum u u m m c := by
          rw [hIAcc, hkEq, hPartialFull]
        have hWordC : aLo.toUInt32 = (combaRec u u m m (c + 1)).1 c := by
          simp only [combaRec, beq_self_eq_true, ↓reduceIte]
          apply UInt32.toNat_inj.mp
          rw [hShr.2, hTotEq, UInt32.toNat_ofNat']
          have hMod : ((combaRec u u m m c).2 + colSum u u m m c) % 2 ^ 32 < 2 ^ 32 := Nat.mod_lt _ (by decide)
          exact (Nat.mod_eq_of_lt hMod).symm
        have hNextCarry : ((aLo >>> 32) ||| (aHi <<< 32)).toNat + (aHi >>> 32).toNat * 2 ^ 64 =
            (combaRec u u m m (c + 1)).2 := by
          simp only [combaRec]; rw [hShr.1, hTotEq]
        have hNextBnd : (combaRec u u m m (c + 1)).2 < (m + 1) * 2 ^ 32 := by
          simp only [combaRec]
          have h264 : (2 ^ 64 : Nat) = 2 ^ 32 * 2 ^ 32 := by decide
          have hA : (combaRec u u m m c).2 + colSum u u m m c < (m + 1) * 2 ^ 64 := by
            have hP := hPartialLe (iEnd + 1 - iStart) (Nat.le_refl _)
            rw [hPartialFull] at hP
            have hLenLe : iEnd + 1 - iStart ≤ m := by dsimp only [iStart, iEnd]; split <;> omega
            have h1' : (iEnd + 1 - iStart) * 2 ^ 64 ≤ m * 2 ^ 64 := Nat.mul_le_mul_right _ hLenLe
            have h2' : (m + 1) * 2 ^ 32 < 2 ^ 64 := by
              rw [h264]; exact Nat.mul_lt_mul_of_pos_right (by omega) (by decide)
            rw [Nat.add_mul, Nat.one_mul]; omega
          exact (Nat.div_lt_iff_lt_mul (by decide : 0 < 2 ^ 32)).mpr (by
            rw [Nat.mul_assoc, ← h264]; exact hA)
        have hIBuf := (hIKeep pBuf (by simp)).trans hBuf
        set mem2 := mem'.write32 (UInt32.ofNat (bufAddr + headerBytes + 4 * c)) aLo.toUInt32
        simp only [powWordAddrProg, List.take_zero, List.drop_zero, List.nil_append, List.cons_append,
          Wasm.wp_localGet_cons, hGetV, hIBuf, hICol, hIALo, Wasm.wp_const_cons, Wasm.wp_add_cons,
          Wasm.wp_shl_cons, hColAddrEq, Wasm.wp_wrapI64_cons, u64_wrap_eq_toUInt32,
          Wasm.wp_store32_cons, UInt32.add_zero, UInt32.toNat_zero, Nat.add_zero, ite_eq_right hColIn,
          hIAHi, Wasm.wp_constI64_cons, Wasm.wp_shrUI64_cons, Wasm.wp_shlI64_cons, Wasm.wp_orI64_cons, hMod32]
        refine wp_set_pow hShI (by decide) fun si1 hSh1 h1 h1O => ?_
        have h1Hi := (h1O pAccLoB (by decide)).trans hIAHi
        simp only [Wasm.wp_localGet_cons, hGetV, h1Hi, Wasm.wp_constI64_cons, Wasm.wp_shrUI64_cons, hMod32]
        refine wp_set_pow hSh1 (by decide) fun si2 hSh2 h2 h2O => ?_
        have h2Col := (h2O pCol (by decide)).trans ((h1O pCol (by decide)).trans hICol)
        have hAddC : (1 : UInt32) + UInt32.ofNat c = UInt32.ofNat (c + 1) := by
          rw [UInt32.add_comm, show (1 : UInt32) = UInt32.ofNat 1 from rfl, ← UInt32.ofNat_add]
        simp only [Wasm.wp_localGet_cons, hGetV, h2Col, Wasm.wp_const_cons, Wasm.wp_add_cons, hAddC]
        refine wp_set_pow hSh2 (by decide) fun si3 hSh3 h3 h3O => ?_
        simp only [Wasm.wp_br_cons]
        have hSame3 : ∀ r, r ≠ pCol → r ≠ pAccLoB → r ≠ pAccLoM → si3.get r = si.get r := fun r r1 r2 r3 =>
          (h3O r r1).trans ((h2O r r2).trans (h1O r r3))
        refine hQColBr { b with mem := mem2 } { si3 with values := [] } ⟨rfl, hSh3,
          fun r hr => by
            have hN : r ≠ pCol ∧ r ≠ pAccLoB ∧ r ≠ pAccLoM := by
              simp at hr; rcases hr with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> decide
            exact (hSame3 r hN.1 hN.2.1 hN.2.2).trans (hIKeep r hr),
          (hSame3 pShift (by decide) (by decide) (by decide)).trans hISh,
          (hSame3 pCurWords (by decide) (by decide) (by decide)).trans hICur,
          (hSame3 pColLimit (by decide) (by decide) (by decide)).trans hILim,
          mem2, c + 1, (aLo >>> 32) ||| (aHi <<< 32), aHi >>> 32, rfl, by omega, h3,
          (h3O pAccLoM (by decide)).trans ((h2O pAccLoM (by decide)).trans h1),
          (h3O pAccLoB (by decide)).trans h2, hPg, ?_, ?_, hNextCarry, hNextBnd⟩ ?_
        · intro p hp
          have hDisj : p < (UInt32.ofNat (bufAddr + headerBytes + 4 * c)).toNat ∨
              (UInt32.ofNat (bufAddr + headerBytes + 4 * c)).toNat + 4 ≤ p := by
            rw [← hColAddrEq, hColAddrNat]; rcases hp with hL' | hR' <;> omega
          rw [FirTalos.Linking.mem_write32_byte_outside hDisj]
          exact hOutC p (hp.elim (fun hL' => .inl hL') (fun hR' => .inr (by omega)))
        · intro j hj
          by_cases hjEq : j = c
          · subst hjEq
            rw [write32_readWordAt_eq mem' bufAddr j aLo.toUInt32 (by omega), hWordC]
          · rw [write32_readWordAt_ne mem' bufAddr c j aLo.toUInt32 (by omega) (by omega) (Ne.symm hjEq),
              hWordsC j (by omega)]
            simp [combaRec, hjEq]
        · simp only [μCol, hGetV, hSCol, h3, UInt32.toNat_ofNat_of_lt' hcLt32,
            UInt32.toNat_ofNat_of_lt' (by change c + 1 < 4294967296; omega)]; omega
    -- Compute `(iStart, iEnd)` via `c < m` branch
    simp only [List.take_zero, List.drop_zero, List.nil_append, List.cons_append,
      Wasm.wp_localGet_cons, hGetV, hSCol, hSCur, Wasm.wp_ltU_cons]
    apply Wasm.wp_iff_cons rfl
    by_cases hcm : c < m
    · have hLtM : UInt32.ofNat c < UInt32.ofNat m := by
        rw [UInt32.lt_iff_toNat_lt, UInt32.toNat_ofNat_of_lt' hcLt32,
          UInt32.toNat_ofNat_of_lt' hMlt32]; exact hcm
      rw [ite_eq_left hLtM, ite_eq_left (by decide : (1 : UInt32) ≠ 0)]
      simp only [List.take_zero, List.drop_zero, List.nil_append, Wasm.wp_const_cons]
      refine wp_set_pow hShS (by decide) fun s1 hSh1 h1 h1O => ?_
      have h1Col := (h1O pCol (by decide)).trans hSCol
      simp only [Wasm.wp_localGet_cons, hGetV, h1Col]
      refine wp_set_pow hSh1 (by decide) fun s2 hSh2 h2 h2O => ?_
      rw [Wasm.wp_nil]; simp only [List.take_zero, List.drop_zero, List.nil_append]
      exact hAfterRange _ s2 hSh2
        (by dsimp only [iStart]; rw [ite_eq_left hcm]; exact (h2O pInner (by decide)).trans h1)
        (by dsimp only [iEnd]; rw [ite_eq_left hcm]; exact h2)
        (fun k hk1 hk2 => (h2O k hk2).trans (h1O k hk1))
        (fun _ _ hI hM => ⟨hI, hM⟩)
    · have hNotLtM : ¬ (UInt32.ofNat c < UInt32.ofNat m) := by
        rw [UInt32.lt_iff_toNat_lt, UInt32.toNat_ofNat_of_lt' hcLt32,
          UInt32.toNat_ofNat_of_lt' hMlt32]; exact hcm
      rw [ite_eq_right hNotLtM, ite_eq_right (by decide : ¬ (0 : UInt32) ≠ 0)]
      have hSubCM : (1 : UInt32) + (UInt32.ofNat c - UInt32.ofNat m) = UInt32.ofNat (c - m + 1) := by
        apply UInt32.toNat_inj.mp
        rw [UInt32.add_comm, UInt32.toNat_add, UInt32.toNat_one,
          UInt32.toNat_sub_of_le _ _ (by rw [UInt32.le_iff_toNat_le, UInt32.toNat_ofNat_of_lt' hcLt32, UInt32.toNat_ofNat_of_lt' hMlt32]; omega),
          UInt32.toNat_ofNat_of_lt' hcLt32, UInt32.toNat_ofNat_of_lt' hMlt32,
          UInt32.toNat_ofNat_of_lt' (by change c - m + 1 < 4294967296; omega),
          Nat.mod_eq_of_lt (by change _ < 4294967296; omega)]
      have hSubM1 : UInt32.ofNat m - 1 = UInt32.ofNat (m - 1) := by
        apply UInt32.toNat_inj.mp
        rw [UInt32.toNat_sub_of_le _ _ (by rw [UInt32.le_iff_toNat_le, UInt32.toNat_ofNat_of_lt' hMlt32, UInt32.toNat_one]; omega),
          UInt32.toNat_ofNat_of_lt' hMlt32, UInt32.toNat_ofNat_of_lt' (by change m - 1 < 4294967296; omega)]; rfl
      simp only [List.take_zero, List.drop_zero, List.nil_append, Wasm.wp_localGet_cons,
        hGetV, hSCol, hSCur, Wasm.wp_sub_cons, Wasm.wp_const_cons, Wasm.wp_add_cons, hSubCM]
      refine wp_set_pow hShS (by decide) fun s1 hSh1 h1 h1O => ?_
      have h1Cur := (h1O pCurWords (by decide)).trans hSCur
      simp only [Wasm.wp_localGet_cons, hGetV, h1Cur, Wasm.wp_const_cons, Wasm.wp_sub_cons, hSubM1]
      refine wp_set_pow hSh1 (by decide) fun s2 hSh2 h2 h2O => ?_
      rw [Wasm.wp_nil]; simp only [List.take_zero, List.drop_zero, List.nil_append]
      exact hAfterRange _ s2 hSh2
        (by dsimp only [iStart]; rw [ite_eq_right hcm]; exact (h2O pInner (by decide)).trans h1)
        (by dsimp only [iEnd]; rw [ite_eq_right hcm]; exact h2)
        (fun k hk1 hk2 => (h2O k hk2).trans (h1O k hk1))
        (fun _ _ hI hM => ⟨hI, hM⟩)
  · -- All `2 * m - 1` columns done! Handle final carry word!
    have hcEq : c = 2 * m - 1 := by omega
    subst hcEq
    have hNotLtU : ¬ (UInt32.ofNat (2 * m - 1) < UInt32.ofNat (2 * m - 1)) := by
      rw [UInt32.lt_iff_toNat_lt]; omega
    rw [ite_eq_right hNotLtU]
    apply Wasm.wp_iff_cons rfl
    rw [ite_eq_right (by decide : ¬ (0 : UInt32) ≠ 0), Wasm.wp_nil]
    simp only [List.take_zero, List.drop_zero, List.nil_append, Wasm.wp_nil]
    have hInv0 : wordsValue (combaRec u u m m (2 * m - 1)).1 (2 * m - 1) +
        (combaRec u u m m (2 * m - 1)).2 * 2 ^ (32 * (2 * m - 1)) = x * x := by
      have h := (combaRec_invariant u u m m (m + m - 1)).trans (sum_colSum_eq_mul u u hmPos hmPos)
      rw [show m + m - 1 = 2 * m - 1 by omega, hValX] at h
      exact h
    have hCarryLt32 : (combaRec u u m m (2 * m - 1)).2 < 2 ^ 32 := by
      have h1 : x < 2 ^ (32 * m) := hValX ▸ wordsValue_lt u m
      have hProdLt : x * x < 2 ^ (32 * (2 * m)) := by
        have hPow : 2 ^ (32 * m) * 2 ^ (32 * m) = 2 ^ (32 * (2 * m)) := by
          rw [← Nat.pow_add]; congr 1; omega
        rw [← hPow]; exact Nat.mul_lt_mul'' h1 h1
      have hPow : 2 ^ (32 * (2 * m)) = 2 ^ (32 * (2 * m - 1)) * 2 ^ 32 := by
        rw [← Nat.pow_add]; congr 1; omega
      have hC : (combaRec u u m m (2 * m - 1)).2 * 2 ^ (32 * (2 * m - 1)) <
          2 ^ 32 * 2 ^ (32 * (2 * m - 1)) := by
        rw [Nat.mul_comm (2 ^ 32), ← hPow]; omega
      exact Nat.lt_of_mul_lt_mul_right hC
    have hHi0 : accHi.toNat = 0 := by omega
    have hLoEq : accLo.toNat = (combaRec u u m m (2 * m - 1)).2 := by omega
    have hWrapEq : accLo.toUInt32.toNat = (combaRec u u m m (2 * m - 1)).2 := by
      rw [UInt64.toNat_toUInt32, hLoEq, Nat.mod_eq_of_lt hCarryLt32]
    have hOutFull : ∀ p, p < bufAddr + headerBytes ∨ bufAddr + headerBytes + 4 * capWords ≤ p →
        mem'.bytes p = b.mem.bytes p := fun p hp =>
      hOutC p (hp.elim (fun h1 => .inl h1) (fun h2 => .inr (by omega)))
    simp only [List.take_zero, List.drop_zero, List.nil_append, Wasm.wp_localGet_cons,
      hGetV, hSALo, Wasm.wp_wrapI64_cons, u64_wrap_eq_toUInt32]
    refine wp_set_pow hShS (by decide) fun s1 hSh1 h1 h1O => ?_
    have h1Buf := (h1O pBuf (by decide)).trans ((hSKeep pBuf (by simp)).trans hBuf)
    have h1Lim := (h1O pColLimit (by decide)).trans hSLim
    have h1Keep : ∀ k, k ∈ [pLeft, pRight, pLeftCnt, pBaseWords, pLoLimbs, pHiLimbs, pCapLimbs,
        pCapWords, pMode, pBuf, pBitIdx, pExp64] → s1.get k = loc.get k := fun k hk =>
      (h1O k (by simp at hk; rcases hk with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> decide)).trans (hSKeep k hk)
    simp only [Wasm.wp_localGet_cons, hGetV, h1]
    apply Wasm.wp_iff_cons rfl
    by_cases hCarryNe : accLo.toUInt32 ≠ 0
    · rw [ite_eq_left hCarryNe]
      obtain ⟨hLimAddrEq, hLimAddrNat⟩ := powWordAddr_val (bufAddr := bufAddr) (idx := 2 * m - 1) (by omega)
      have hLimIn : ¬ (mem'.pages * 65536 < (UInt32.ofNat (bufAddr + headerBytes + 4 * (2 * m - 1))).toNat + 4) := by
        rw [hPg, ← hLimAddrEq, hLimAddrNat, ← show wasmPageBytes = 65536 from rfl]; omega
      have hAddLim : (1 : UInt32) + UInt32.ofNat (2 * m - 1) = UInt32.ofNat (2 * m) := by
        rw [UInt32.add_comm, show (1 : UInt32) = UInt32.ofNat 1 from rfl, ← UInt32.ofNat_add,
          show 2 * m - 1 + 1 = 2 * m by omega]
      set mem2 := mem'.write32 (UInt32.ofNat (bufAddr + headerBytes + 4 * (2 * m - 1))) accLo.toUInt32
      simp only [powWordAddrProg, List.take_zero, List.drop_zero, List.nil_append, List.cons_append,
        Wasm.wp_localGet_cons, hGetV, h1Buf, h1Lim, h1, Wasm.wp_const_cons, Wasm.wp_add_cons,
        Wasm.wp_shl_cons, hLimAddrEq, Wasm.wp_store32_cons, UInt32.add_zero, UInt32.toNat_zero,
        Nat.add_zero, ite_eq_right hLimIn, hAddLim]
      refine wp_set_pow hSh1 (by decide) fun s2 hSh2 h2 h2O => ?_
      rw [Wasm.wp_nil]
      have hVal2 : wordsValue (readWordAt mem2 bufAddr) (2 * m) = x * x := by
        rw [show 2 * m = (2 * m - 1) + 1 by omega, wordsValue]
        have hPre : wordsValue (readWordAt mem2 bufAddr) (2 * m - 1) =
            wordsValue (combaRec u u m m (2 * m - 1)).1 (2 * m - 1) := by
          refine wordsValue_congr fun j hj => ?_
          rw [write32_readWordAt_ne mem' bufAddr (2 * m - 1) j accLo.toUInt32 (by omega) (by omega) (by omega)]
          exact hWordsC j hj
        rw [hPre, write32_readWordAt_eq mem' bufAddr (2 * m - 1) accLo.toUInt32 (by omega), hWrapEq]
        exact hInv0
      have hTop2 : readWordAt mem2 bufAddr (2 * m - 1) ≠ 0 := by
        rw [write32_readWordAt_eq mem' bufAddr (2 * m - 1) accLo.toUInt32 (by omega)]
        exact hCarryNe
      have hOut2 : ∀ p, p < bufAddr + headerBytes ∨ bufAddr + headerBytes + 4 * capWords ≤ p →
          mem2.bytes p = b.mem.bytes p := fun p hp => by
        have hDisj : p < (UInt32.ofNat (bufAddr + headerBytes + 4 * (2 * m - 1))).toNat ∨
            (UInt32.ofNat (bufAddr + headerBytes + 4 * (2 * m - 1))).toNat + 4 ≤ p := by
          rw [← hLimAddrEq, hLimAddrNat]; rcases hp with h1' | h2' <;> omega
        rw [FirTalos.Linking.mem_write32_byte_outside hDisj, hOutFull p hp]
      exact hCont s2 mem2 (2 * m) hSh2 hPg hOut2 (by omega) (Nat.le_refl _) h2 hVal2 hTop2
        (fun k hk => (h2O k (by simp at hk; rcases hk with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> decide)).trans (h1Keep k hk))
    · rw [ite_eq_right hCarryNe]
      simp only [List.take_zero, List.drop_zero, List.nil_append, Wasm.wp_localGet_cons, hGetV, h1Lim]
      refine wp_set_pow hSh1 (by decide) fun s2 hSh2 h2 h2O => ?_
      rw [Wasm.wp_nil]
      have hCarry0 : (combaRec u u m m (2 * m - 1)).2 = 0 := by
        have h0 := Classical.not_not.mp hCarryNe
        rw [h0] at hWrapEq; exact hWrapEq.symm
      have hVal1 : wordsValue (readWordAt mem' bufAddr) (2 * m - 1) = x * x := by
        have hPre : wordsValue (readWordAt mem' bufAddr) (2 * m - 1) =
            wordsValue (combaRec u u m m (2 * m - 1)).1 (2 * m - 1) :=
          wordsValue_congr fun j hj => hWordsC j hj
        rw [hPre]; have := hInv0; rw [hCarry0, Nat.zero_mul, Nat.add_zero] at this; exact this
      have hTop1 : readWordAt mem' bufAddr (2 * m - 1 - 1) ≠ 0 := by
        intro hZ
        have hXGe := wordsValue_ge_of_top_ne_zero (w := u) hmPos hTopX
        rw [hValX] at hXGe
        have hSqGe : 2 ^ (32 * (2 * m - 2)) ≤ x * x := by
          have hMul := Nat.mul_le_mul hXGe hXGe
          rw [← Nat.pow_add] at hMul
          have : 32 * (m - 1) + 32 * (m - 1) = 32 * (2 * m - 2) := by omega
          rwa [this] at hMul
        have hSqLt : x * x < 2 ^ (32 * (2 * m - 2)) := by
          rw [← hVal1, show 2 * m - 1 = (2 * m - 2) + 1 by omega, wordsValue,
            show 2 * m - 2 = 2 * m - 1 - 1 by omega, hZ]
          simp only [UInt32.toNat_zero, Nat.zero_mul, Nat.add_zero]
          exact wordsValue_lt _ _
        omega
      exact hCont s2 mem' (2 * m - 1) hSh2 hPg hOutFull (by omega) (by omega) h2 hVal1 hTop1
        (fun k hk => (h2O k (by simp at hk; rcases hk with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> decide)).trans (h1Keep k hk))

/-- Frame preservation for `NaturalRep` when `mem'` agrees with `mem` on `w`'s block (for heap `w`)
and has `mem.pages ≤ mem'.pages` (with `mem'.pages * wasmPageBytes ≤ UInt32.size`). -/
theorem naturalRep_of_frame {t : MemoryState} {mem mem' : Wasm.Mem} {w : Word32} {a : Nat}
    (hMem : ResidentMemoryRel t mem) (hRep : NaturalRep t w a)
    (hPagesGe : mem.pages ≤ mem'.pages)
    (hCap : mem'.pages * wasmPageBytes ≤ UInt32.size)
    (hFrame : maxImmediatePayload < a →
      ∀ p, w.value ≤ p → p < w.value + (headerBytes + naturalLimbBytes * (naturalLimbs a).length) →
        mem'.bytes p = mem.bytes p) :
    ∃ t', ResidentMemoryRel t' mem' ∧ NaturalRep t' w a := by
  let t' := memStateOfWasm mem' t.heapCursor t.released
  refine ⟨t', memStateOfWasm_rel mem' t.heapCursor t.released hCap, ?_⟩
  cases hRep with
  | immediate hFits hW => exact .immediate hFits hW
  | heap hdr hAdm =>
    have hLarge : maxImmediatePayload < a := hAdm.heapBacked
    have hRead := hAdm.headerRead
    have hAlloc := hAdm.allocationBytes
    have hFacts := MemoryState.PrefixExtension.readLiveHeader_facts t w hdr hRead
    have hExt := hFacts.2.2.2.2.2
    have hSzLe : t.memory.size ≤ t'.memory.size := by
      simp only [t', memStateOfWasm, Array.size_ofFn, hMem.size_eq]
      exact Nat.mul_le_mul_right wasmPageBytes hPagesGe
    have hByteEq : ∀ x, w.value ≤ x → x < w.value + hdr.allocationBytes.toNat →
        t'.memory.readByte x = t.memory.readByte x := by
      intro x hLo hHi
      have hLtT : x < t.memory.size := by omega
      have hLtT' : x < t'.memory.size := Nat.lt_of_lt_of_le hLtT hSzLe
      have hLtM' : x < mem'.pages * wasmPageBytes := by simpa [t', memStateOfWasm] using hLtT'
      simp only [LinearMemory.readByte, t', memStateOfWasm, Array.getElem?_ofFn, hLtM', ↓reduceDIte]
      rw [Array.getElem?_eq_getElem hLtT, hFrame hLarge x hLo (by rwa [← hAlloc]), hMem.byte_eq x hLtT]
    have hRead' : t'.readLiveHeader w = .ok hdr :=
      readLiveHeader_of_bytes_eq hSzLe hRead fun x hLo hHi =>
        hByteEq x hLo (by have := hFacts.2.2.2.1; omega)
    have hRaw' : Header.ExactWords t'.memory w hdr :=
      Fir.Wasm.Concrete.SpecHeap.exactWords_of_bytes_eq hAdm.rawHeader fun x hLo hHi =>
        hByteEq x hLo (by have := hFacts.2.2.2.1; omega)
    refine .heap hdr {
      headerRead := hRead'
      rawHeader := hRaw'
      addressBase := hAdm.addressBase
      extent := hAdm.extent
      headerKind := hAdm.headerKind
      marker := hAdm.marker
      limbCount := hAdm.limbCount
      reserved2 := hAdm.reserved2
      reserved3 := hAdm.reserved3
      allocationBytes := hAdm.allocationBytes
      limbAt := fun i limb hAt => by
        have hRd := hAdm.limbAt i limb hAt
        have hiLt : i < (naturalLimbs a).length := (List.getElem?_eq_some_iff.mp hAt).1
        have hEq64 : t'.memory.readUInt64 (w.value + headerBytes + naturalLimbBytes * i) =
            t.memory.readUInt64 (w.value + headerBytes + naturalLimbBytes * i) := by
          unfold LinearMemory.readUInt64 LinearMemory.readUInt32
          have hB : ∀ k < 8, t'.memory.readByte (w.value + headerBytes + naturalLimbBytes * i + k) =
              t.memory.readByte (w.value + headerBytes + naturalLimbBytes * i + k) := fun k hk =>
            hByteEq _ (by omega) (by rw [hAlloc]; unfold headerBytes naturalLimbBytes at *; omega)
          have hB0 : t'.memory.readByte (w.value + headerBytes + naturalLimbBytes * i) =
              t.memory.readByte (w.value + headerBytes + naturalLimbBytes * i) := by
            simpa only [Nat.add_zero] using hB 0 (by decide)
          simp only [hB0, hB 1 (by decide), hB 2 (by decide), hB 3 (by decide),
            show w.value + headerBytes + naturalLimbBytes * i + 4 + 0 = w.value + headerBytes + naturalLimbBytes * i + 4 by omega,
            show w.value + headerBytes + naturalLimbBytes * i + 4 + 1 = w.value + headerBytes + naturalLimbBytes * i + 5 by omega,
            show w.value + headerBytes + naturalLimbBytes * i + 4 + 2 = w.value + headerBytes + naturalLimbBytes * i + 6 by omega,
            show w.value + headerBytes + naturalLimbBytes * i + 4 + 3 = w.value + headerBytes + naturalLimbBytes * i + 7 by omega,
            hB 4 (by decide), hB 5 (by decide), hB 6 (by decide), hB 7 (by decide)]
        rw [hEq64]; exact hRd
      heapBacked := hAdm.heapBacked
      ownership := hAdm.ownership }

/-- Adapted Wasm program for `naturalPart valIdx partIdx destIdx`. -/
def powNaturalPartProg (lowIdx highIdx valIdx partIdx destIdx : Nat) : Wasm.Program := [
  .localGet partIdx, .const 1, .and,
  .iff 0 0
    [.localGet valIdx, .localGet partIdx, .const 1, .shrU, .call highIdx, .localSet destIdx]
    [.localGet valIdx, .localGet partIdx, .const 1, .shrU, .call lowIdx, .localSet destIdx]]

/-- Execution of `powNaturalPartProg`: reads 32-bit word `j` of natural `a` into `destIdx`. -/
theorem wp_powNaturalPart {sm : FwModule} {n : Wasm.Module} {rest : Wasm.Program}
    {Q : Wasm.Assertion Unit} {t : MemoryState} {b : Store Unit} {loc : Wasm.Locals}
    {w : Word32} {a j valIdx partIdx destIdx : Nat}
    (core : NatCoreInstalled sm n)
    (hMem : ResidentMemoryRel t b.mem) (hRep : NaturalRep t w a)
    (hjLt : j / 2 < (naturalLimbs a).length)
    (hSh : PowShape loc) (hDestLt : destIdx < 47)
    (hVal : loc.get valIdx = some (.i32 (UInt32.ofNat w.value)))
    (hPart : loc.get partIdx = some (.i32 (UInt32.ofNat j)))
    (hCont : ∀ loc' : Wasm.Locals, PowShape loc' →
      loc'.get destIdx = some (.i32 (naturalWordAt a j)) →
      (∀ k, k ≠ destIdx → loc'.get k = loc.get k) →
      Wasm.wp n rest Q b { loc' with values := [] } {}) :
    Wasm.wp n (powNaturalPartProg core.naturalLowIdx core.naturalHighIdx valIdx partIdx destIdx ++ rest)
      Q b { loc with values := [] } {} := by
  have hGetV : ∀ (l : Wasm.Locals) k vs, ({ l with values := vs } : Wasm.Locals).get k = l.get k :=
    fun _ _ _ => rfl
  have hCxLt : (naturalLimbs a).length < 536870908 := naturalRep_limbCount_lt_max hMem hRep
  have hjLt32 : j < UInt32.size := by change j < 4294967296; omega
  have hShr1 : UInt32.ofNat j >>> (1 % 32 : UInt32) = UInt32.ofNat (j / 2) := by
    apply UInt32.toNat_inj.mp
    rw [UInt32.toNat_shiftRight, UInt32.toNat_ofNat_of_lt' hjLt32,
      UInt32.toNat_ofNat_of_lt' (by change j / 2 < 4294967296; omega),
      show ((1 % 32 : UInt32).toNat % 32) = 1 from rfl, Nat.shiftRight_eq_div_pow, Nat.pow_one]
  have hAnd1 : ((1 : UInt32) &&& UInt32.ofNat j) = UInt32.ofNat (j % 2) := by
    apply UInt32.toNat_inj.mp
    rw [UInt32.toNat_and, UInt32.toNat_ofNat_of_lt' hjLt32, UInt32.toNat_one,
      UInt32.toNat_ofNat_of_lt' (by change j % 2 < 4294967296; omega), Nat.and_comm]
    exact Nat.and_two_pow_sub_one_eq_mod j 1
  have hAt : (naturalLimbs a)[j / 2]? = some (naturalLimbAt a (j / 2)) := by
    unfold naturalLimbAt
    rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hjLt, Option.getD_some]
  simp only [powNaturalPartProg, List.cons_append, List.nil_append, Wasm.wp_localGet_cons,
    hGetV, hPart, Wasm.wp_const_cons, Wasm.wp_and_cons, hAnd1]
  apply Wasm.wp_iff_cons rfl
  by_cases hOdd : j % 2 = 0
  · rw [hOdd, ite_eq_right (by decide : ¬ UInt32.ofNat 0 ≠ 0)]
    simp only [List.take_zero, List.drop_zero, List.nil_append, Wasm.wp_localGet_cons,
      hGetV, hVal, hPart, Wasm.wp_const_cons, Wasm.wp_shrU_cons, hShr1]
    have hCall := core.naturalLimb (part := .low) (env := {}) (tail := []) hMem hRep hAt
    simp only [List.append_nil] at hCall
    apply Wasm.wp_call_tw hCall
    rintro _ _ ⟨rfl, rfl⟩
    refine wp_set_pow hSh hDestLt fun l1 hSh1 h1 h1O => ?_
    rw [Wasm.wp_nil]; simp only [List.take_zero, List.drop_zero, List.nil_append]
    have hW : naturalWordAt a j = (naturalLimbAt a (j / 2)).toUInt32 := by simp [naturalWordAt, hOdd]
    exact hCont l1 hSh1 (hW.symm ▸ h1) h1O
  · have hMod1 : j % 2 = 1 := by omega
    rw [hMod1, ite_eq_left (by decide : UInt32.ofNat 1 ≠ 0)]
    simp only [List.take_zero, List.drop_zero, List.nil_append, Wasm.wp_localGet_cons,
      hGetV, hVal, hPart, Wasm.wp_const_cons, Wasm.wp_shrU_cons, hShr1]
    have hCall := core.naturalLimb (part := .high) (env := {}) (tail := []) hMem hRep hAt
    simp only [List.append_nil] at hCall
    apply Wasm.wp_call_tw hCall
    rintro _ _ ⟨rfl, rfl⟩
    refine wp_set_pow hSh hDestLt fun l1 hSh1 h1 h1O => ?_
    rw [Wasm.wp_nil]; simp only [List.take_zero, List.drop_zero, List.nil_append]
    have hW : naturalWordAt a j = ((naturalLimbAt a (j / 2)) >>> 32).toUInt32 := by simp [naturalWordAt, hOdd]
    exact hCont l1 hSh1 (hW.symm ▸ h1) h1O

/-- Adapted Wasm program for `computePartCount pLeft pLeftCnt`. -/
def powComputePartCountProg (highIdx : Nat) : Wasm.Program := [
  .localGet pLeftCnt, .localGet pLeftCnt, .add, .localSet pPartCnt,
  .localGet pLeft, .localGet pLeftCnt, .const 1, .sub, .call highIdx,
  .const 0, .eq,
  .iff 0 0 [.localGet pPartCnt, .const 1, .sub, .localSet pPartCnt] []]

/-- Execution of `powComputePartCountProg`: sets `pPartCnt := naturalWordCount a`. -/
theorem wp_powComputePartCount {sm : FwModule} {n : Wasm.Module} {rest : Wasm.Program}
    {Q : Wasm.Assertion Unit} {t : MemoryState} {b : Store Unit} {loc : Wasm.Locals}
    {wL : Word32} {a : Nat}
    (core : NatCoreInstalled sm n)
    (hMem : ResidentMemoryRel t b.mem) (hRepL : NaturalRep t wL a)
    (hSh : PowShape loc)
    (hLeft : loc.get pLeft = some (.i32 (UInt32.ofNat wL.value)))
    (hCnt : loc.get pLeftCnt = some (.i32 (UInt32.ofNat (naturalLimbs a).length)))
    (hCont : ∀ loc' : Wasm.Locals, PowShape loc' →
      loc'.get pPartCnt = some (.i32 (UInt32.ofNat (naturalWordCount a))) →
      (∀ k, k ≠ pPartCnt → loc'.get k = loc.get k) →
      Wasm.wp n rest Q b { loc' with values := [] } {}) :
    Wasm.wp n (powComputePartCountProg core.naturalHighIdx ++ rest) Q b { loc with values := [] } {} := by
  have hGetV : ∀ (l : Wasm.Locals) k vs, ({ l with values := vs } : Wasm.Locals).get k = l.get k :=
    fun _ _ _ => rfl
  set cx := (naturalLimbs a).length
  have hCxPos : 1 ≤ cx := NatPowMath.naturalLimbs_length_pos a
  have hCxLt : cx < 536870908 := naturalRep_limbCount_lt_max hMem hRepL
  have hAdd2 : UInt32.ofNat cx + UInt32.ofNat cx = UInt32.ofNat (2 * cx) := by
    rw [← UInt32.ofNat_add, show cx + cx = 2 * cx by omega]
  have hSub1 : UInt32.ofNat cx - 1 = UInt32.ofNat (cx - 1) := by
    apply UInt32.toNat_inj.mp
    rw [UInt32.toNat_sub_of_le _ _ (by rw [UInt32.le_iff_toNat_le, UInt32.toNat_ofNat_of_lt' (by change cx < 4294967296; omega), UInt32.toNat_one]; omega),
      UInt32.toNat_ofNat_of_lt' (by change cx < 4294967296; omega), UInt32.toNat_one,
      UInt32.toNat_ofNat_of_lt' (by change cx - 1 < 4294967296; omega)]
  have hAt : (naturalLimbs a)[cx - 1]? = some (naturalLimbAt a (cx - 1)) := by
    unfold naturalLimbAt
    rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem (by omega), Option.getD_some]
  simp only [powComputePartCountProg, List.cons_append, List.nil_append, Wasm.wp_localGet_cons,
    hGetV, hCnt, Wasm.wp_add_cons, hAdd2]
  refine wp_set_pow hSh (by decide) fun l1 hSh1 h1 h1O => ?_
  have h1Left := (h1O pLeft (by decide)).trans hLeft
  have h1Cnt := (h1O pLeftCnt (by decide)).trans hCnt
  simp only [Wasm.wp_localGet_cons, hGetV, h1Left, h1Cnt, Wasm.wp_const_cons, Wasm.wp_sub_cons, hSub1]
  have hCall := core.naturalLimb (part := .high) (env := {}) (tail := []) hMem hRepL hAt
  simp only [List.append_nil] at hCall
  apply Wasm.wp_call_tw hCall
  rintro _ _ ⟨rfl, rfl⟩
  simp only [Wasm.wp_const_cons, Wasm.wp_eq_cons]
  apply Wasm.wp_iff_cons rfl
  by_cases hHi0 : ((naturalLimbAt a (cx - 1)) >>> 32).toUInt32 = 0
  · rw [ite_eq_left hHi0, ite_eq_left (by decide : (1 : UInt32) ≠ 0)]
    have hSub2 : UInt32.ofNat (2 * cx) - 1 = UInt32.ofNat (2 * cx - 1) := by
      apply UInt32.toNat_inj.mp
      rw [UInt32.toNat_sub_of_le _ _ (by rw [UInt32.le_iff_toNat_le, UInt32.toNat_ofNat_of_lt' (by change 2 * cx < 4294967296; omega), UInt32.toNat_one]; omega),
        UInt32.toNat_ofNat_of_lt' (by change 2 * cx < 4294967296; omega), UInt32.toNat_one,
        UInt32.toNat_ofNat_of_lt' (by change 2 * cx - 1 < 4294967296; omega)]
    simp only [List.take_zero, List.drop_zero, List.nil_append, Wasm.wp_localGet_cons, hGetV,
      h1, Wasm.wp_const_cons, Wasm.wp_sub_cons, hSub2]
    refine wp_set_pow hSh1 (by decide) fun l2 hSh2 h2 h2O => ?_
    rw [Wasm.wp_nil]; simp only [List.take_zero, List.drop_zero, List.nil_append]
    have hWC : naturalWordCount a = 2 * cx - 1 := by
      unfold naturalWordCount; dsimp only; exact ite_eq_left hHi0
    exact hCont l2 hSh2 (hWC.symm ▸ h2) (fun k hk => (h2O k hk).trans (h1O k hk))
  · rw [ite_eq_right hHi0, ite_eq_right (by decide : ¬ (0 : UInt32) ≠ 0), Wasm.wp_nil]
    simp only [List.take_zero, List.drop_zero, List.nil_append]
    have hWC : naturalWordCount a = 2 * cx := by
      unfold naturalWordCount; dsimp only; exact ite_eq_right hHi0
    exact hCont l1 hSh1 (hWC.symm ▸ h1) h1O

/-- Adapted Wasm program for `mulCol` loop (columns `0 .. m + n - 2`, leaving final carry in `pAccLoM`). -/
def powCombaMulProg (lowIdx highIdx : Nat) : Wasm.Program := [
  .constI64 0, .localSet pAccLoM,
  .constI64 0, .localSet pAccLoB,
  .const 0, .localSet pCol,
  .loop 0 0 [
    .localGet pCol, .localGet pColLimit, .ltU,
    .iff 0 0 ([
      .localGet pCol, .localGet pBaseWords, .ltU,
      .iff 0 0
        [.const 0, .localSet pInner]
        [.localGet pCol, .localGet pBaseWords, .sub, .const 1, .add, .localSet pInner],
      .localGet pCol, .localGet pCurWords, .ltU,
      .iff 0 0
        [.localGet pCol, .localSet pInnerEnd]
        [.localGet pCurWords, .const 1, .sub, .localSet pInnerEnd],
      .loop 0 0 [
        .localGet pInner, .localGet pInnerEnd, .leU,
        .iff 0 0 ([
          .localGet pShift, .localGet pInner, .add, .localSet pAux,
          .localGet pCol, .localGet pInner, .sub, .localSet pAux2] ++
          powNaturalPartProg lowIdx highIdx pLeft pAux2 pWord ++
          powWordAddrProg pBuf pAux ++ [
          .load32 0, .extendUI32,
          .localGet pWord, .extendUI32,
          .mulI64, .localSet pAccHiM,
          .localGet pAccLoM, .localGet pAccHiM, .addI64, .localSet pAccHiB,
          .localGet pAccHiB, .localGet pAccLoM, .ltUI64,
          .iff 0 0 [.localGet pAccLoB, .constI64 1, .addI64, .localSet pAccLoB] [],
          .localGet pAccHiB, .localSet pAccLoM,
          .localGet pInner, .const 1, .add, .localSet pInner,
          .br 1]) []]] ++
      powWordAddrProg pBuf pCol ++ [
      .localGet pAccLoM, .wrapI64, .store32 0,
      .localGet pAccLoM, .constI64 32, .shrUI64,
      .localGet pAccLoB, .constI64 32, .shlI64, .orI64, .localSet pAccLoM,
      .localGet pAccLoB, .constI64 32, .shrUI64, .localSet pAccLoB,
      .localGet pCol, .const 1, .add, .localSet pCol,
      .br 1]) []]]

/-- Execution of `powCombaMulProg`: computes the `m + nw - 1` low words of `x * a` in-place
into `buf[0 .. m + nw - 2]` and leaves the exact carry `carry < 2^32` in `pAccLoM` (with
`pAccLoB = 0`), updating ONLY `[bufAddr + 32 .. bufAddr + 32 + 4 * capWords)`! -/
theorem wp_powCombaMul {sm : FwModule} {n : Wasm.Module} {rest : Wasm.Program}
    {Q : Wasm.Assertion Unit} {t : MemoryState} {b : Store Unit} {loc : Wasm.Locals}
    {wL : Word32} {bufAddr capWords m nw shift x a : Nat}
    (core : NatCoreInstalled sm n)
    (hMem : ResidentMemoryRel t b.mem) (hRepL : NaturalRep t wL a)
    (haPos : 1 ≤ a) (hNwEq : nw = naturalWordCount a)
    (hDisjL : maxImmediatePayload < a →
      bufAddr + headerBytes + 4 * capWords ≤ wL.value ∨
      wL.value + (headerBytes + naturalLimbBytes * (naturalLimbs a).length) ≤ bufAddr + headerBytes)
    (hSh : PowShape loc)
    (hmPos : 1 ≤ m) (hShiftEq : shift + m = capWords) (hRoom : m + nw - 1 ≤ capWords)
    (hCapLt : capWords ≤ 2 * 536870907)
    (hFit : bufAddr + headerBytes + 4 * capWords ≤ UInt32.size)
    (hIn : bufAddr + headerBytes + 4 * capWords ≤ b.mem.pages * wasmPageBytes)
    (hLeft : loc.get pLeft = some (.i32 (UInt32.ofNat wL.value)))
    (hBuf : loc.get pBuf = some (.i32 (UInt32.ofNat bufAddr)))
    (hCur : loc.get pCurWords = some (.i32 (UInt32.ofNat m)))
    (hBaseW : loc.get pBaseWords = some (.i32 (UInt32.ofNat nw)))
    (hShift : loc.get pShift = some (.i32 (UInt32.ofNat shift)))
    (hColLim : loc.get pColLimit = some (.i32 (UInt32.ofNat (m + nw - 1))))
    (hValX : wordsValue (fun i => readWordAt b.mem bufAddr (shift + i)) m = x)
    (hCont : ∀ (loc' : Wasm.Locals) (mem' : Wasm.Mem) (carry : Nat),
      PowShape loc' →
      mem'.pages = b.mem.pages →
      (∀ p, p < bufAddr + headerBytes ∨ bufAddr + headerBytes + 4 * capWords ≤ p →
        mem'.bytes p = b.mem.bytes p) →
      carry < 2 ^ 32 →
      loc'.get pAccLoM = some (.i64 (UInt64.ofNat carry)) →
      wordsValue (readWordAt mem' bufAddr) (m + nw - 1) + carry * 2 ^ (32 * (m + nw - 1)) = x * a →
      carry = (combaRec (fun i => readWordAt b.mem bufAddr (shift + i)) (naturalWordAt a) m nw (m + nw - 1)).2 →
      (∀ k, k ∈ [pLeft, pRight, pLeftCnt, pBaseWords, pLoLimbs, pHiLimbs, pCapLimbs,
        pCapWords, pMode, pBuf, pBitIdx, pExp64, pColLimit] → loc'.get k = loc.get k) →
      Wasm.wp n rest Q { b with mem := mem' } { loc' with values := [] } {}) :
    Wasm.wp n (powCombaMulProg core.naturalLowIdx core.naturalHighIdx ++ rest) Q b { loc with values := [] } {} := by
  have hGetV : ∀ (l : Wasm.Locals) k vs, ({ l with values := vs } : Wasm.Locals).get k = l.get k :=
    fun _ _ _ => rfl
  let u : Nat → UInt32 := fun i => readWordAt b.mem bufAddr (shift + i)
  let v : Nat → UInt32 := naturalWordAt a
  obtain ⟨hnwPos, hnwLe2, hValA, _⟩ := naturalWordCount_spec haPos
  rw [← hNwEq] at hnwPos hnwLe2 hValA
  have hLimLt32 : m + nw - 1 < UInt32.size := by change _ < 4294967296; omega
  have hMlt32 : m < UInt32.size := by change _ < 4294967296; omega
  have hNwLt32 : nw < UInt32.size := by change _ < 4294967296; omega
  have hMod32 : (32 : UInt64) % 64 = 32 := rfl
  have hCapMem : b.mem.pages * wasmPageBytes ≤ UInt32.size := by
    rw [← hMem.size_eq]; exact hMem.size_le
  simp only [powCombaMulProg, List.cons_append, List.nil_append, Wasm.wp_constI64_cons]
  refine wp_set_pow hSh (by decide) fun l1 hSh1 h1 h1O => ?_
  simp only [Wasm.wp_constI64_cons]
  refine wp_set_pow hSh1 (by decide) fun l2 hSh2 h2 h2O => ?_
  simp only [Wasm.wp_const_cons]
  refine wp_set_pow hSh2 (by decide) fun l3 hSh3 h3 h3O => ?_
  let InvCol : Wasm.AssertionF Unit := fun st s =>
    s.values = [] ∧ PowShape s ∧
    (∀ k, k ∈ [pLeft, pRight, pLeftCnt, pBaseWords, pLoLimbs, pHiLimbs, pCapLimbs,
      pCapWords, pMode, pBuf, pBitIdx, pExp64, pColLimit] → s.get k = loc.get k) ∧
    s.get pShift = some (.i32 (UInt32.ofNat shift)) ∧
    s.get pCurWords = some (.i32 (UInt32.ofNat m)) ∧
    ∃ (mem' : Wasm.Mem) (c : Nat) (accLo accHi : UInt64),
      st = { b with mem := mem' } ∧
      c ≤ m + nw - 1 ∧
      s.get pCol = some (.i32 (UInt32.ofNat c)) ∧
      s.get pAccLoM = some (.i64 accLo) ∧
      s.get pAccLoB = some (.i64 accHi) ∧
      mem'.pages = b.mem.pages ∧
      (∀ p, p < bufAddr + headerBytes ∨ bufAddr + headerBytes + 4 * c ≤ p →
        mem'.bytes p = b.mem.bytes p) ∧
      (∀ j < c, readWordAt mem' bufAddr j = (combaRec u v m nw c).1 j) ∧
      accLo.toNat + accHi.toNat * 2 ^ 64 = (combaRec u v m nw c).2 ∧
      (combaRec u v m nw c).2 < (min m nw + 1) * 2 ^ 32
  let μCol : Store Unit → Wasm.Locals → Nat := fun _ s =>
    match s.get pCol with
    | some (.i32 c) => (m + nw - 1) - c.toNat
    | _ => 0
  have hL3Keep : ∀ k, k ∈ [pLeft, pRight, pLeftCnt, pBaseWords, pLoLimbs, pHiLimbs, pCapLimbs,
      pCapWords, pMode, pBuf, pBitIdx, pExp64, pColLimit] → l3.get k = loc.get k := by
    intro k hk
    have hNe : k ≠ pCol ∧ k ≠ pAccLoB ∧ k ≠ pAccLoM := by
      simp at hk; rcases hk with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> decide
    exact (h3O k hNe.1).trans ((h2O k hNe.2.1).trans (h1O k hNe.2.2))
  have hInv0 : InvCol b { l3 with values := [] } :=
    ⟨rfl, hSh3, hL3Keep,
      (h3O pShift (by decide)).trans ((h2O pShift (by decide)).trans ((h1O pShift (by decide)).trans hShift)),
      (h3O pCurWords (by decide)).trans ((h2O pCurWords (by decide)).trans ((h1O pCurWords (by decide)).trans hCur)),
      b.mem, 0, 0, 0, by cases b; rfl, Nat.zero_le _, h3,
      (h3O pAccLoM (by decide)).trans ((h2O pAccLoM (by decide)).trans h1),
      (h3O pAccLoB (by decide)).trans h2,
      rfl, fun _ _ => rfl, fun _ hj => by omega, rfl, by simp [combaRec]⟩
  refine Wasm.wp_loop_cons InvCol μCol hInv0 ?_
  rintro cur s ⟨hVals, hShS, hSKeep, hSSh, hSCur, mem', c, accLo, accHi,
    rfl, hcLe, hSCol, hSALo, hSAHi, hPg, hOutC, hWordsC, hCarryC, hCarryBnd⟩
  have hSVal : s = { s with values := [] } := by cases s; simp at hVals; subst hVals; rfl
  rw [hSVal]
  have hSLim := (hSKeep pColLimit (by simp)).trans hColLim
  have hSBaseW := (hSKeep pBaseWords (by simp)).trans hBaseW
  have hcLt32 : c < UInt32.size := by change c < 4294967296; omega
  simp only [Wasm.wp_localGet_cons, hGetV, hSCol, hSLim, Wasm.wp_ltU_cons]
  by_cases hcLt : c < m + nw - 1
  · have hLtU : UInt32.ofNat c < UInt32.ofNat (m + nw - 1) := by
      rw [UInt32.lt_iff_toNat_lt, UInt32.toNat_ofNat_of_lt' hcLt32,
        UInt32.toNat_ofNat_of_lt' hLimLt32]; exact hcLt
    rw [ite_eq_left hLtU]
    apply Wasm.wp_iff_cons rfl
    rw [ite_eq_left (by decide : (1 : UInt32) ≠ 0)]
    let iStart : Nat := if c < nw then 0 else c - nw + 1
    let iEnd : Nat := if c < m then c else m - 1
    have hiBounds : iStart ≤ iEnd ∧ iEnd < m ∧ iEnd + 1 - iStart ≤ min m nw := by
      dsimp only [iStart, iEnd]; by_cases h1 : c < nw <;> by_cases h2 : c < m <;> simp [h1, h2] <;> omega
    -- Recover `NaturalRep t' wL a` on `mem'` via `naturalRep_of_frame`!
    obtain ⟨t', hMem', hRepL'⟩ := naturalRep_of_frame hMem hRepL (Nat.le_of_eq hPg.symm)
      (by rw [hPg]; exact hCapMem) fun hBig p hLo hHi =>
        hOutC p ((hDisjL hBig).elim (fun hD1 => .inr (by omega)) (fun hD2 => .inl (by omega)))
    have hAfterRange : ∀ (Q_col : Wasm.Assertion Unit) (sR : Wasm.Locals), PowShape sR →
        sR.get pInner = some (.i32 (UInt32.ofNat iStart)) →
        sR.get pInnerEnd = some (.i32 (UInt32.ofNat iEnd)) →
        (∀ k, k ≠ pInner → k ≠ pInnerEnd → sR.get k = s.get k) →
        (∀ (st' : Store Unit) (s' : Wasm.Locals),
          InvCol st' { s' with values := [] } →
          μCol st' { s' with values := [] } < μCol { b with mem := mem' } { s with values := [] } →
          Q_col (.Break 1 st' { s' with values := [] })) →
        Wasm.wp n ([
          .loop 0 0 [
            .localGet pInner, .localGet pInnerEnd, .leU,
            .iff 0 0 ([
              .localGet pShift, .localGet pInner, .add, .localSet pAux,
              .localGet pCol, .localGet pInner, .sub, .localSet pAux2] ++
              powNaturalPartProg core.naturalLowIdx core.naturalHighIdx pLeft pAux2 pWord ++
              powWordAddrProg pBuf pAux ++ [
              .load32 0, .extendUI32,
              .localGet pWord, .extendUI32,
              .mulI64, .localSet pAccHiM,
              .localGet pAccLoM, .localGet pAccHiM, .addI64, .localSet pAccHiB,
              .localGet pAccHiB, .localGet pAccLoM, .ltUI64,
              .iff 0 0 [.localGet pAccLoB, .constI64 1, .addI64, .localSet pAccLoB] [],
              .localGet pAccHiB, .localSet pAccLoM,
              .localGet pInner, .const 1, .add, .localSet pInner,
              .br 1]) []]] ++
          powWordAddrProg pBuf pCol ++ [
          .localGet pAccLoM, .wrapI64, .store32 0,
          .localGet pAccLoM, .constI64 32, .shrUI64,
          .localGet pAccLoB, .constI64 32, .shlI64, .orI64, .localSet pAccLoM,
          .localGet pAccLoB, .constI64 32, .shrUI64, .localSet pAccLoB,
          .localGet pCol, .const 1, .add, .localSet pCol,
          .br 1])
          Q_col { b with mem := mem' } { sR with values := [] } {} := by
      intro Q_col sR hShR hRIn hREnd hRO hQColBr
      let partialSum : Nat → Nat := fun k =>
        (List.range k).foldl (fun acc idx =>
          let i := iStart + idx
          acc + (u i).toNat * (v (c - i)).toNat) 0
      have hPartialStep : ∀ k, partialSum (k + 1) =
          partialSum k + (u (iStart + k)).toNat * (v (c - (iStart + k))).toNat := by
        intro k; simp [partialSum, List.range_succ, List.foldl_append]
      have hPartialFull : partialSum (iEnd + 1 - iStart) = colSum u v m nw c := rfl
      have hPartialLe : ∀ k ≤ iEnd + 1 - iStart, partialSum k ≤ k * 2 ^ 64 := by
        intro k; induction k with
        | zero => intro _; simp [partialSum]
        | succ k ih =>
          intro hk; rw [hPartialStep]
          have h1 := ih (by omega)
          have hP : (u (iStart + k)).toNat * (v (c - (iStart + k))).toNat < 2 ^ 64 := by
            have := Nat.mul_lt_mul_of_lt_of_lt (u (iStart + k)).toNat_lt (v (c - (iStart + k))).toNat_lt
            simpa [show (2 ^ 32 : Nat) * 2 ^ 32 = 2 ^ 64 by decide] using this
          rw [Nat.add_mul, Nat.one_mul]; omega
      let InvIn : Wasm.AssertionF Unit := fun st si =>
        st = { b with mem := mem' } ∧ si.values = [] ∧ PowShape si ∧
        (∀ k, k ∈ [pLeft, pRight, pLeftCnt, pBaseWords, pLoLimbs, pHiLimbs, pCapLimbs,
          pCapWords, pMode, pBuf, pBitIdx, pExp64, pColLimit] → si.get k = loc.get k) ∧
        si.get pShift = some (.i32 (UInt32.ofNat shift)) ∧
        si.get pCurWords = some (.i32 (UInt32.ofNat m)) ∧
        si.get pCol = some (.i32 (UInt32.ofNat c)) ∧
        si.get pInnerEnd = some (.i32 (UInt32.ofNat iEnd)) ∧
        ∃ (k : Nat) (aLo aHi : UInt64),
          k ≤ iEnd + 1 - iStart ∧
          si.get pInner = some (.i32 (UInt32.ofNat (iStart + k))) ∧
          si.get pAccLoM = some (.i64 aLo) ∧
          si.get pAccLoB = some (.i64 aHi) ∧
          aLo.toNat + aHi.toNat * 2 ^ 64 = (combaRec u v m nw c).2 + partialSum k
      let μIn : Store Unit → Wasm.Locals → Nat := fun _ si =>
        match si.get pInner with
        | some (.i32 idx) => (iEnd + 1) - idx.toNat
        | _ => 0
      have hInvIn0 : InvIn { b with mem := mem' } { sR with values := [] } :=
        ⟨rfl, rfl, hShR,
          fun k hk => (hRO k (by simp at hk; rcases hk with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> decide)
            (by simp at hk; rcases hk with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> decide)).trans (hSKeep k hk),
          (hRO pShift (by decide) (by decide)).trans hSSh,
          (hRO pCurWords (by decide) (by decide)).trans hSCur,
          (hRO pCol (by decide) (by decide)).trans hSCol,
          hREnd, 0, accLo, accHi, Nat.zero_le _, by simpa using hRIn,
          (hRO pAccLoM (by decide) (by decide)).trans hSALo,
          (hRO pAccLoB (by decide) (by decide)).trans hSAHi, by simp [partialSum]; exact hCarryC⟩
      simp only [List.cons_append, List.nil_append]
      refine Wasm.wp_loop_cons InvIn μIn hInvIn0 ?_
      rintro stI si ⟨hStI, hIVals, hShI, hIKeep, hISh, hICur, hICol, hIEnd,
        k, aLo, aHi, hkLe, hIIn, hIALo, hIAHi, hIAcc⟩
      subst stI
      have hSIVal : si = { si with values := [] } := by cases si; simp at hIVals; subst hIVals; rfl
      rw [hSIVal]
      have hIdxLt32 : iStart + k < UInt32.size := by change _ < 4294967296; omega
      have hEndLt32 : iEnd < UInt32.size := by change _ < 4294967296; omega
      simp only [Wasm.wp_localGet_cons, hGetV, hIIn, hIEnd, Wasm.wp_leU_cons]
      by_cases hkLt : k < iEnd + 1 - iStart
      · have hLeU : UInt32.ofNat (iStart + k) ≤ UInt32.ofNat iEnd := by
          rw [UInt32.le_iff_toNat_le, UInt32.toNat_ofNat_of_lt' hIdxLt32,
            UInt32.toNat_ofNat_of_lt' hEndLt32]; omega
        rw [ite_eq_left hLeU]
        apply Wasm.wp_iff_cons rfl
        rw [ite_eq_left (by decide : (1 : UInt32) ≠ 0)]
        set ii := iStart + k
        set jj := c - ii
        have hiiLt : ii < m := by omega
        have hjjLt : jj < nw := by
          dsimp only [jj, ii, iStart, iEnd] at hkLt ⊢; by_cases h1 : c < nw <;> by_cases h2 : c < m <;> simp only [h1, h2, ↓reduceIte] at hkLt ⊢ <;> omega
        have hOv1 : c ≤ shift + ii := by
          dsimp only [ii, iStart]; split <;> omega
        have hRd1 : readWordAt mem' bufAddr (shift + ii) = u ii := by
          unfold u readWordAt
          refine read32_congr (by omega) fun x _ _ => hOutC x (.inr (by omega))
        have hAddA1 : UInt32.ofNat ii + UInt32.ofNat shift = UInt32.ofNat (shift + ii) := by
          rw [UInt32.add_comm, ← UInt32.ofNat_add]
        have hSubCJ : UInt32.ofNat c - UInt32.ofNat ii = UInt32.ofNat jj := by
          apply UInt32.toNat_inj.mp
          have hiiLeC : ii ≤ c := by
            dsimp only [ii, iStart, iEnd] at hkLt ⊢; by_cases h1 : c < nw <;> by_cases h2 : c < m <;> simp only [h1, h2, ↓reduceIte] at hkLt ⊢ <;> omega
          rw [UInt32.toNat_sub_of_le _ _ (by
            rw [UInt32.le_iff_toNat_le, UInt32.toNat_ofNat_of_lt' hcLt32,
              UInt32.toNat_ofNat_of_lt' hIdxLt32]; exact hiiLeC),
            UInt32.toNat_ofNat_of_lt' hcLt32, UInt32.toNat_ofNat_of_lt' hIdxLt32,
            UInt32.toNat_ofNat_of_lt' (by change jj < 4294967296; omega)]
        simp only [List.take_zero, List.drop_zero, List.nil_append, List.cons_append,
          Wasm.wp_localGet_cons, hGetV, hISh, hIIn, Wasm.wp_add_cons, hAddA1]
        refine wp_set_pow hShI (by decide) fun si1 hSh1 h1 h1O => ?_
        have h1Col := (h1O pCol (by decide)).trans hICol
        have h1In := (h1O pInner (by decide)).trans hIIn
        simp only [Wasm.wp_localGet_cons, hGetV, h1Col, h1In, Wasm.wp_sub_cons, hSubCJ]
        refine wp_set_pow hSh1 (by decide) fun si2 hSh2 h2 h2O => ?_
        have h2Left := (h2O pLeft (by decide)).trans ((h1O pLeft (by decide)).trans ((hIKeep pLeft (by simp)).trans hLeft))
        rw [List.append_assoc]
        refine wp_powNaturalPart core hMem' hRepL' (by omega) hSh2 (by decide) h2Left h2 fun siW hShW hW hWO => ?_
        have hWBuf := (hWO pBuf (by decide)).trans ((h2O pBuf (by decide)).trans ((h1O pBuf (by decide)).trans ((hIKeep pBuf (by simp)).trans hBuf)))
        have hWAux := (hWO pAux (by decide)).trans ((h2O pAux (by decide)).trans h1)
        obtain ⟨hA1Eq, hA1Nat⟩ := powWordAddr_val (bufAddr := bufAddr) (idx := shift + ii) (by omega)
        have hA1In : ¬ (mem'.pages * 65536 < (UInt32.ofNat (bufAddr + headerBytes + 4 * (shift + ii))).toNat + 4) := by
          rw [hPg, ← hA1Eq, hA1Nat, ← show wasmPageBytes = 65536 from rfl]; omega
        set prod : UInt64 := UInt64.ofNat (u ii).toNat * UInt64.ofNat (v jj).toNat
        have hProdNat : prod.toNat = (u ii).toNat * (v jj).toNat := by
          rw [UInt64.toNat_mul,
            UInt64.toNat_ofNat_of_lt' (Nat.lt_trans (u ii).toNat_lt (by decide)),
            UInt64.toNat_ofNat_of_lt' (Nat.lt_trans (v jj).toNat_lt (by decide))]
          have hLt := Nat.mul_lt_mul_of_lt_of_lt (u ii).toNat_lt (v jj).toNat_lt
          exact Nat.mod_eq_of_lt (by simpa [show (2 ^ 32 : Nat) * 2 ^ 32 = 2 ^ 64 by decide] using hLt)
        simp only [powWordAddrProg, List.cons_append, List.nil_append, Wasm.wp_localGet_cons,
          hGetV, hWBuf, hWAux, hW, Wasm.wp_const_cons, Wasm.wp_add_cons, Wasm.wp_shl_cons,
          hA1Eq, Wasm.wp_load32_cons, UInt32.add_zero, UInt32.toNat_zero, Nat.add_zero,
          ite_eq_right hA1In, show mem'.read32 (UInt32.ofNat (bufAddr + headerBytes + 4 * (shift + ii))) = u ii from hRd1,
          Wasm.wp_extendUI32_cons, Wasm.wp_mulI64_cons]
        refine wp_set_pow hShW (by decide) fun si3 hSh3 h3 h3O => ?_
        have h3ALo := (h3O pAccLoM (by decide)).trans ((hWO pAccLoM (by decide)).trans ((h2O pAccLoM (by decide)).trans ((h1O pAccLoM (by decide)).trans hIALo)))
        have h3AHi := (h3O pAccLoB (by decide)).trans ((hWO pAccLoB (by decide)).trans ((h2O pAccLoB (by decide)).trans ((h1O pAccLoB (by decide)).trans hIAHi)))
        simp only [Wasm.wp_localGet_cons, hGetV, h3ALo, h3, Wasm.wp_addI64_cons]
        refine wp_set_pow hSh3 (by decide) fun si4 hSh4 h4 h4O => ?_
        have h4ALo := (h4O pAccLoM (by decide)).trans h3ALo
        have h4AHi := (h4O pAccLoB (by decide)).trans h3AHi
        have hHiBnd : aHi.toNat + 1 < 2 ^ 64 := by
          have hP := hPartialLe k (by omega)
          have h264 : 2 ^ 64 = 2 ^ 32 * 2 ^ 32 := by decide
          have hSub' : (min m nw + 1) * 2 ^ 32 < 2 ^ 64 := by
            rw [h264]; exact Nat.mul_lt_mul_of_pos_right (by omega) (by decide)
          have hMul : aHi.toNat * 2 ^ 64 < (k + 1) * 2 ^ 64 := by
            have h1 : aHi.toNat * 2 ^ 64 ≤ aLo.toNat + aHi.toNat * 2 ^ 64 := Nat.le_add_left _ _
            have h2 : (combaRec u v m nw c).2 + partialSum k < 2 ^ 64 + k * 2 ^ 64 :=
              Nat.add_lt_add_of_lt_of_le (Nat.lt_trans hCarryBnd hSub') hP
            rw [Nat.add_mul, Nat.one_mul, Nat.add_comm (k * 2 ^ 64)]
            exact Nat.lt_of_le_of_lt (hIAcc ▸ h1) h2
          have hLtK : aHi.toNat < k + 1 := Nat.lt_of_mul_lt_mul_right hMul
          omega
        have hAccSpec := acc128_add_spec aLo aHi prod hHiBnd
        set aLo' := aLo + prod
        set aHi' := if aLo' < aLo then aHi + 1 else aHi
        have hAddIdx : (1 : UInt32) + UInt32.ofNat ii = UInt32.ofNat (iStart + (k + 1)) := by
          rw [UInt32.add_comm, show (1 : UInt32) = UInt32.ofNat 1 from rfl, ← UInt32.ofNat_add]
          dsimp only [ii]; rw [Nat.add_assoc]
        have hAfterCarry : ∀ (Q_in : Wasm.Assertion Unit) (si5 : Wasm.Locals), PowShape si5 →
            si5.get pAccHiB = some (.i64 aLo') →
            si5.get pAccLoB = some (.i64 aHi') →
            (∀ r, r ≠ pAccLoB → si5.get r = si4.get r) →
            (∀ (st' : Store Unit) (s' : Wasm.Locals),
              InvIn st' { s' with values := [] } →
              μIn st' { s' with values := [] } < μIn { b with mem := mem' } { si with values := [] } →
              Q_in (.Break 1 st' { s' with values := [] })) →
            Wasm.wp n [.localGet pAccHiB, .localSet pAccLoM,
              .localGet pInner, .const 1, .add, .localSet pInner, .br 1]
              Q_in { b with mem := mem' } { si5 with values := [] } {} := by
          intro Q_in si5 hSh5 h5S h5H h5O hQInBr
          simp only [Wasm.wp_localGet_cons, hGetV, h5S]
          refine wp_set_pow hSh5 (by decide) fun si6 hSh6 h6 h6O => ?_
          have h6In := (h6O pInner (by decide)).trans ((h5O pInner (by decide)).trans
            ((h4O pInner (by decide)).trans ((h3O pInner (by decide)).trans
              ((hWO pInner (by decide)).trans ((h2O pInner (by decide)).trans h1In)))))
          simp only [Wasm.wp_localGet_cons, hGetV, h6In, Wasm.wp_const_cons, Wasm.wp_add_cons, hAddIdx]
          refine wp_set_pow hSh6 (by decide) fun si7 hSh7 h7 h7O => ?_
          simp only [Wasm.wp_br_cons]
          have hSame : ∀ r, r ≠ pInner → r ≠ pAccLoM → r ≠ pAccLoB → r ≠ pAccHiB → r ≠ pAccHiM →
              r ≠ pWord → r ≠ pAux2 → r ≠ pAux → si7.get r = si.get r := fun r r1 r2 r3 r4 r5 r6 r7 r8 =>
            (h7O r r1).trans ((h6O r r2).trans ((h5O r r3).trans ((h4O r r4).trans
              ((h3O r r5).trans ((hWO r r6).trans ((h2O r r7).trans (h1O r r8)))))))
          refine hQInBr { b with mem := mem' } { si7 with values := [] } ⟨rfl, rfl, hSh7,
            fun r hr => by
              have hN : r ≠ pInner ∧ r ≠ pAccLoM ∧ r ≠ pAccLoB ∧ r ≠ pAccHiB ∧ r ≠ pAccHiM ∧ r ≠ pWord ∧ r ≠ pAux2 ∧ r ≠ pAux := by
                simp at hr; rcases hr with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> decide
              exact (hSame r hN.1 hN.2.1 hN.2.2.1 hN.2.2.2.1 hN.2.2.2.2.1 hN.2.2.2.2.2.1 hN.2.2.2.2.2.2.1 hN.2.2.2.2.2.2.2).trans (hIKeep r hr),
            (hSame pShift (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)).trans hISh,
            (hSame pCurWords (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)).trans hICur,
            (hSame pCol (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)).trans hICol,
            (hSame pInnerEnd (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)).trans hIEnd,
            k + 1, aLo', aHi', by omega, h7,
            (h7O pAccLoM (by decide)).trans h6,
            (h7O pAccLoB (by decide)).trans ((h6O pAccLoB (by decide)).trans h5H),
            by rw [hPartialStep, ← hProdNat, ← Nat.add_assoc, ← hIAcc]; exact hAccSpec⟩ ?_
          simp only [μIn, hGetV, hIIn, h7, ii, UInt32.toNat_ofNat_of_lt' hIdxLt32,
            UInt32.toNat_ofNat_of_lt' (by change iStart + (k + 1) < 4294967296; omega)]; omega
        simp only [Wasm.wp_localGet_cons, hGetV, h4, h4ALo, Wasm.wp_ltUI64_cons]
        apply Wasm.wp_iff_cons rfl
        by_cases hOv : aLo' < aLo
        · rw [ite_eq_left hOv, ite_eq_left (by decide : (1 : UInt32) ≠ 0)]
          simp only [List.take_zero, List.drop_zero, List.nil_append]
          rw [Wasm.wp_localGet_cons, hGetV, h4AHi]; dsimp only
          rw [Wasm.wp_constI64_cons, Wasm.wp_addI64_cons]
          refine wp_set_pow hSh4 (by decide) fun si5 hSh5 h5 h5O => ?_
          rw [Wasm.wp_nil]; simp only [List.take_zero, List.drop_zero, List.nil_append]
          exact hAfterCarry _ si5 hSh5 ((h5O pAccHiB (by decide)).trans h4)
            (by simpa [aHi', hOv, UInt64.add_comm] using h5) h5O (fun _ _ hI hM => ⟨hI, hM⟩)
        · rw [ite_eq_right hOv, ite_eq_right (by decide : ¬ (0 : UInt32) ≠ 0), Wasm.wp_nil]
          simp only [List.take_zero, List.drop_zero, List.nil_append]
          exact hAfterCarry _ si4 hSh4 h4 (by simpa [aHi', hOv] using h4AHi) (fun _ _ => rfl) (fun _ _ hI hM => ⟨hI, hM⟩)
      · have hkEq : k = iEnd + 1 - iStart := by omega
        have hNotLeU : ¬ (UInt32.ofNat (iStart + k) ≤ UInt32.ofNat iEnd) := by
          rw [UInt32.le_iff_toNat_le, UInt32.toNat_ofNat_of_lt' hIdxLt32,
            UInt32.toNat_ofNat_of_lt' hEndLt32]; omega
        rw [ite_eq_right hNotLeU]
        apply Wasm.wp_iff_cons rfl
        rw [ite_eq_right (by decide : ¬ (0 : UInt32) ≠ 0), Wasm.wp_nil]
        simp only [List.take_zero, List.drop_zero, List.nil_append, Wasm.wp_nil]
        obtain ⟨hColAddrEq, hColAddrNat⟩ := powWordAddr_val (bufAddr := bufAddr) (idx := c) (by omega)
        have hColIn : ¬ (mem'.pages * 65536 < (UInt32.ofNat (bufAddr + headerBytes + 4 * c)).toNat + 4) := by
          rw [hPg, ← hColAddrEq, hColAddrNat, ← show wasmPageBytes = 65536 from rfl]; omega
        have hShr := acc128_shr32_spec aLo aHi
        have hTotEq : aLo.toNat + aHi.toNat * 2 ^ 64 = (combaRec u v m nw c).2 + colSum u v m nw c := by
          rw [hIAcc, hkEq, hPartialFull]
        have hWordC : aLo.toUInt32 = (combaRec u v m nw (c + 1)).1 c := by
          simp only [combaRec, beq_self_eq_true, ↓reduceIte]
          apply UInt32.toNat_inj.mp
          rw [hShr.2, hTotEq, UInt32.toNat_ofNat']
          have hMod : ((combaRec u v m nw c).2 + colSum u v m nw c) % 2 ^ 32 < 2 ^ 32 := Nat.mod_lt _ (by decide)
          exact (Nat.mod_eq_of_lt hMod).symm
        have hNextCarry : ((aLo >>> 32) ||| (aHi <<< 32)).toNat + (aHi >>> 32).toNat * 2 ^ 64 =
            (combaRec u v m nw (c + 1)).2 := by
          simp only [combaRec]; rw [hShr.1, hTotEq]
        have hNextBnd : (combaRec u v m nw (c + 1)).2 < (min m nw + 1) * 2 ^ 32 := by
          simp only [combaRec]
          have h264 : (2 ^ 64 : Nat) = 2 ^ 32 * 2 ^ 32 := by decide
          have hA : (combaRec u v m nw c).2 + colSum u v m nw c < (min m nw + 1) * 2 ^ 64 := by
            have hP := hPartialLe (iEnd + 1 - iStart) (Nat.le_refl _)
            rw [hPartialFull] at hP
            have h1' : (iEnd + 1 - iStart) * 2 ^ 64 ≤ min m nw * 2 ^ 64 := Nat.mul_le_mul_right _ hiBounds.2.2
            have h2' : (min m nw + 1) * 2 ^ 32 < 2 ^ 64 := by
              rw [h264]; exact Nat.mul_lt_mul_of_pos_right (by omega) (by decide)
            rw [Nat.add_mul, Nat.one_mul]; omega
          exact (Nat.div_lt_iff_lt_mul (by decide : 0 < 2 ^ 32)).mpr (by rw [Nat.mul_assoc, ← h264]; exact hA)
        have hIBuf := (hIKeep pBuf (by simp)).trans hBuf
        set mem2 := mem'.write32 (UInt32.ofNat (bufAddr + headerBytes + 4 * c)) aLo.toUInt32
        simp only [powWordAddrProg, List.take_zero, List.drop_zero, List.nil_append, List.cons_append,
          Wasm.wp_localGet_cons, hGetV, hIBuf, hICol, hIALo, Wasm.wp_const_cons, Wasm.wp_add_cons,
          Wasm.wp_shl_cons, hColAddrEq, Wasm.wp_wrapI64_cons, u64_wrap_eq_toUInt32,
          Wasm.wp_store32_cons, UInt32.add_zero, UInt32.toNat_zero, Nat.add_zero, ite_eq_right hColIn,
          hIAHi, Wasm.wp_constI64_cons, Wasm.wp_shrUI64_cons, Wasm.wp_shlI64_cons, Wasm.wp_orI64_cons, hMod32]
        refine wp_set_pow hShI (by decide) fun si1 hSh1 h1 h1O => ?_
        have h1Hi := (h1O pAccLoB (by decide)).trans hIAHi
        simp only [Wasm.wp_localGet_cons, hGetV, h1Hi, Wasm.wp_constI64_cons, Wasm.wp_shrUI64_cons, hMod32]
        refine wp_set_pow hSh1 (by decide) fun si2 hSh2 h2 h2O => ?_
        have h2Col := (h2O pCol (by decide)).trans ((h1O pCol (by decide)).trans hICol)
        have hAddC : (1 : UInt32) + UInt32.ofNat c = UInt32.ofNat (c + 1) := by
          rw [UInt32.add_comm, show (1 : UInt32) = UInt32.ofNat 1 from rfl, ← UInt32.ofNat_add]
        simp only [Wasm.wp_localGet_cons, hGetV, h2Col, Wasm.wp_const_cons, Wasm.wp_add_cons, hAddC]
        refine wp_set_pow hSh2 (by decide) fun si3 hSh3 h3 h3O => ?_
        simp only [Wasm.wp_br_cons]
        have hSame3 : ∀ r, r ≠ pCol → r ≠ pAccLoB → r ≠ pAccLoM → si3.get r = si.get r := fun r r1 r2 r3 =>
          (h3O r r1).trans ((h2O r r2).trans (h1O r r3))
        refine hQColBr { b with mem := mem2 } { si3 with values := [] } ⟨rfl, hSh3,
          fun r hr => by
            have hN : r ≠ pCol ∧ r ≠ pAccLoB ∧ r ≠ pAccLoM := by
              simp at hr; rcases hr with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> decide
            exact (hSame3 r hN.1 hN.2.1 hN.2.2).trans (hIKeep r hr),
          (hSame3 pShift (by decide) (by decide) (by decide)).trans hISh,
          (hSame3 pCurWords (by decide) (by decide) (by decide)).trans hICur,
          mem2, c + 1, (aLo >>> 32) ||| (aHi <<< 32), aHi >>> 32, rfl, by omega, h3,
          (h3O pAccLoM (by decide)).trans ((h2O pAccLoM (by decide)).trans h1),
          (h3O pAccLoB (by decide)).trans h2, hPg, ?_, ?_, hNextCarry, hNextBnd⟩ ?_
        · intro p hp
          have hDisj : p < (UInt32.ofNat (bufAddr + headerBytes + 4 * c)).toNat ∨
              (UInt32.ofNat (bufAddr + headerBytes + 4 * c)).toNat + 4 ≤ p := by
            rw [← hColAddrEq, hColAddrNat]; rcases hp with hL' | hR' <;> omega
          rw [FirTalos.Linking.mem_write32_byte_outside hDisj]
          exact hOutC p (hp.elim (fun hL' => .inl hL') (fun hR' => .inr (by omega)))
        · intro j hj
          by_cases hjEq : j = c
          · subst hjEq; rw [write32_readWordAt_eq mem' bufAddr j aLo.toUInt32 (by omega), hWordC]
          · rw [write32_readWordAt_ne mem' bufAddr c j aLo.toUInt32 (by omega) (by omega) (Ne.symm hjEq),
              hWordsC j (by omega)]; simp [combaRec, hjEq]
        · simp only [μCol, hGetV, hSCol, h3, UInt32.toNat_ofNat_of_lt' hcLt32,
            UInt32.toNat_ofNat_of_lt' (by change c + 1 < 4294967296; omega)]; omega
    -- Compute `iStart` (`c < nw`) and `iEnd` (`c < m`)
    have hAfterStart : ∀ (Q_col : Wasm.Assertion Unit) (s1 : Wasm.Locals), PowShape s1 →
        s1.get pInner = some (.i32 (UInt32.ofNat iStart)) →
        (∀ k, k ≠ pInner → s1.get k = s.get k) →
        (∀ (st' : Store Unit) (s' : Wasm.Locals),
          InvCol st' { s' with values := [] } →
          μCol st' { s' with values := [] } < μCol { b with mem := mem' } { s with values := [] } →
          Q_col (.Break 1 st' { s' with values := [] })) →
        Wasm.wp n ([
          .localGet pCol, .localGet pCurWords, .ltU,
          .iff 0 0 [.localGet pCol, .localSet pInnerEnd] [.localGet pCurWords, .const 1, .sub, .localSet pInnerEnd],
          .loop 0 0 [
            .localGet pInner, .localGet pInnerEnd, .leU,
            .iff 0 0 ([
              .localGet pShift, .localGet pInner, .add, .localSet pAux,
              .localGet pCol, .localGet pInner, .sub, .localSet pAux2] ++
              powNaturalPartProg core.naturalLowIdx core.naturalHighIdx pLeft pAux2 pWord ++
              powWordAddrProg pBuf pAux ++ [
              .load32 0, .extendUI32, .localGet pWord, .extendUI32,
              .mulI64, .localSet pAccHiM,
              .localGet pAccLoM, .localGet pAccHiM, .addI64, .localSet pAccHiB,
              .localGet pAccHiB, .localGet pAccLoM, .ltUI64,
              .iff 0 0 [.localGet pAccLoB, .constI64 1, .addI64, .localSet pAccLoB] [],
              .localGet pAccHiB, .localSet pAccLoM,
              .localGet pInner, .const 1, .add, .localSet pInner,
              .br 1]) []]] ++
          powWordAddrProg pBuf pCol ++ [
          .localGet pAccLoM, .wrapI64, .store32 0,
          .localGet pAccLoM, .constI64 32, .shrUI64,
          .localGet pAccLoB, .constI64 32, .shlI64, .orI64, .localSet pAccLoM,
          .localGet pAccLoB, .constI64 32, .shrUI64, .localSet pAccLoB,
          .localGet pCol, .const 1, .add, .localSet pCol,
          .br 1]) Q_col { b with mem := mem' } { s1 with values := [] } {} := by
      intro Q_col s1 hSh1 h1In h1O hQColBr
      have h1Col := (h1O pCol (by decide)).trans hSCol
      have h1Cur := (h1O pCurWords (by decide)).trans hSCur
      simp only [List.cons_append, List.nil_append, Wasm.wp_localGet_cons, hGetV, h1Col, h1Cur, Wasm.wp_ltU_cons]
      apply Wasm.wp_iff_cons rfl
      by_cases hcm : c < m
      · have hLtM : UInt32.ofNat c < UInt32.ofNat m := by
          rw [UInt32.lt_iff_toNat_lt, UInt32.toNat_ofNat_of_lt' hcLt32, UInt32.toNat_ofNat_of_lt' hMlt32]; exact hcm
        rw [ite_eq_left hLtM, ite_eq_left (by decide : (1 : UInt32) ≠ 0)]
        simp only [List.take_zero, List.drop_zero, List.nil_append, Wasm.wp_localGet_cons, hGetV, h1Col]
        refine wp_set_pow hSh1 (by decide) fun s2 hSh2 h2 h2O => ?_
        rw [Wasm.wp_nil]; simp only [List.take_zero, List.drop_zero, List.nil_append]
        exact hAfterRange Q_col s2 hSh2 ((h2O pInner (by decide)).trans h1In)
          (by dsimp only [iEnd]; rw [ite_eq_left hcm]; exact h2) (fun k hk1 hk2 => (h2O k hk2).trans (h1O k hk1)) hQColBr
      · have hNotLtM : ¬ (UInt32.ofNat c < UInt32.ofNat m) := by
          rw [UInt32.lt_iff_toNat_lt, UInt32.toNat_ofNat_of_lt' hcLt32, UInt32.toNat_ofNat_of_lt' hMlt32]; exact hcm
        rw [ite_eq_right hNotLtM, ite_eq_right (by decide : ¬ (0 : UInt32) ≠ 0)]
        have hSubM1 : UInt32.ofNat m - 1 = UInt32.ofNat (m - 1) := by
          apply UInt32.toNat_inj.mp
          rw [UInt32.toNat_sub_of_le _ _ (by rw [UInt32.le_iff_toNat_le, UInt32.toNat_ofNat_of_lt' hMlt32, UInt32.toNat_one]; omega),
            UInt32.toNat_ofNat_of_lt' hMlt32, UInt32.toNat_one,
            UInt32.toNat_ofNat_of_lt' (by change m - 1 < 4294967296; omega)]
        simp only [List.take_zero, List.drop_zero, List.nil_append, Wasm.wp_localGet_cons, hGetV,
          h1Cur, Wasm.wp_const_cons, Wasm.wp_sub_cons, hSubM1]
        refine wp_set_pow hSh1 (by decide) fun s2 hSh2 h2 h2O => ?_
        rw [Wasm.wp_nil]; simp only [List.take_zero, List.drop_zero, List.nil_append]
        exact hAfterRange Q_col s2 hSh2 ((h2O pInner (by decide)).trans h1In)
          (by dsimp only [iEnd]; rw [ite_eq_right hcm]; exact h2) (fun k hk1 hk2 => (h2O k hk2).trans (h1O k hk1)) hQColBr
    simp only [List.take_zero, List.drop_zero, List.nil_append, List.cons_append,
      Wasm.wp_localGet_cons, hGetV, hSCol, hSBaseW, Wasm.wp_ltU_cons]
    apply Wasm.wp_iff_cons rfl
    by_cases hcn : c < nw
    · have hLtN : UInt32.ofNat c < UInt32.ofNat nw := by
        rw [UInt32.lt_iff_toNat_lt, UInt32.toNat_ofNat_of_lt' hcLt32, UInt32.toNat_ofNat_of_lt' hNwLt32]; exact hcn
      rw [ite_eq_left hLtN, ite_eq_left (by decide : (1 : UInt32) ≠ 0)]
      simp only [List.take_zero, List.drop_zero, List.nil_append, Wasm.wp_const_cons]
      refine wp_set_pow hShS (by decide) fun s1 hSh1 h1 h1O => ?_
      rw [Wasm.wp_nil]; simp only [List.take_zero, List.drop_zero, List.nil_append]
      exact hAfterStart _ s1 hSh1 (by dsimp only [iStart]; rw [ite_eq_left hcn]; exact h1) h1O
        (fun _ _ hI hM => ⟨hI, hM⟩)
    · have hNotLtN : ¬ (UInt32.ofNat c < UInt32.ofNat nw) := by
        rw [UInt32.lt_iff_toNat_lt, UInt32.toNat_ofNat_of_lt' hcLt32, UInt32.toNat_ofNat_of_lt' hNwLt32]; exact hcn
      rw [ite_eq_right hNotLtN, ite_eq_right (by decide : ¬ (0 : UInt32) ≠ 0)]
      have hSubCN : (1 : UInt32) + (UInt32.ofNat c - UInt32.ofNat nw) = UInt32.ofNat (c - nw + 1) := by
        apply UInt32.toNat_inj.mp
        rw [UInt32.add_comm, UInt32.toNat_add, UInt32.toNat_one,
          UInt32.toNat_sub_of_le _ _ (by rw [UInt32.le_iff_toNat_le, UInt32.toNat_ofNat_of_lt' hcLt32, UInt32.toNat_ofNat_of_lt' hNwLt32]; omega),
          UInt32.toNat_ofNat_of_lt' hcLt32, UInt32.toNat_ofNat_of_lt' hNwLt32,
          UInt32.toNat_ofNat_of_lt' (by change c - nw + 1 < 4294967296; omega),
          Nat.mod_eq_of_lt (by change _ < 4294967296; omega)]
      simp only [List.take_zero, List.drop_zero, List.nil_append]
      rw [Wasm.wp_localGet_cons, hGetV, hSCol]; dsimp only
      rw [Wasm.wp_localGet_cons, hGetV, hSBaseW]; dsimp only
      rw [Wasm.wp_sub_cons]; dsimp only
      rw [Wasm.wp_const_cons, Wasm.wp_add_cons]; dsimp only
      rw [hSubCN]
      refine wp_set_pow hShS (by decide) fun s1 hSh1 h1 h1O => ?_
      rw [Wasm.wp_nil]; simp only [List.take_zero, List.drop_zero, List.nil_append]
      exact hAfterStart _ s1 hSh1 (by dsimp only [iStart]; rw [ite_eq_right hcn]; exact h1) h1O
        (fun _ _ hI hM => ⟨hI, hM⟩)
  · -- All `m + nw - 1` columns done! Exit loop with `carry` in `pAccLoM`!
    have hcEq : c = m + nw - 1 := by omega
    subst hcEq
    have hNotLtU : ¬ (UInt32.ofNat (m + nw - 1) < UInt32.ofNat (m + nw - 1)) := by
      rw [UInt32.lt_iff_toNat_lt]; omega
    rw [ite_eq_right hNotLtU]
    apply Wasm.wp_iff_cons rfl
    rw [ite_eq_right (by decide : ¬ (0 : UInt32) ≠ 0), Wasm.wp_nil]
    simp only [List.take_zero, List.drop_zero, List.nil_append, Wasm.wp_nil]
    have hInv0 : wordsValue (combaRec u v m nw (m + nw - 1)).1 (m + nw - 1) +
        (combaRec u v m nw (m + nw - 1)).2 * 2 ^ (32 * (m + nw - 1)) = x * a := by
      have h := (combaRec_invariant u v m nw (m + nw - 1)).trans (sum_colSum_eq_mul u v hmPos hnwPos)
      rw [hValX, hValA] at h
      exact h
    set carry := (combaRec u v m nw (m + nw - 1)).2
    have hCarryLt : carry < 2 ^ 32 := by
      have h1 : x < 2 ^ (32 * m) := hValX ▸ wordsValue_lt u m
      have h2 : a < 2 ^ (32 * nw) := hValA ▸ wordsValue_lt v nw
      have hProdLt : x * a < 2 ^ (32 * (m + nw)) := by
        have hPow : 2 ^ (32 * m) * 2 ^ (32 * nw) = 2 ^ (32 * (m + nw)) := by
          rw [← Nat.pow_add, ← Nat.mul_add]
        rw [← hPow]; exact Nat.mul_lt_mul'' h1 h2
      have hPow : 2 ^ (32 * (m + nw)) = 2 ^ (32 * (m + nw - 1)) * 2 ^ 32 := by
        rw [← Nat.pow_add]; congr 1; omega
      have hC : carry * 2 ^ (32 * (m + nw - 1)) < 2 ^ 32 * 2 ^ (32 * (m + nw - 1)) := by
        rw [Nat.mul_comm (2 ^ 32), ← hPow]; omega
      exact Nat.lt_of_mul_lt_mul_right hC
    have hLoEq : accLo = UInt64.ofNat carry := by
      apply UInt64.toNat_inj.mp
      rw [UInt64.toNat_ofNat_of_lt' (by change carry < 18446744073709551616; omega)]; omega
    have hValPre : wordsValue (readWordAt mem' bufAddr) (m + nw - 1) =
        wordsValue (combaRec u v m nw (m + nw - 1)).1 (m + nw - 1) :=
      wordsValue_congr fun j hj => hWordsC j hj
    exact hCont s mem' carry hShS hPg
      (fun p hp => hOutC p (hp.elim (fun h1 => .inl h1) (fun h2 => .inr (by omega))))
      hCarryLt (hLoEq ▸ hSALo) (by rw [hValPre]; exact hInv0) rfl hSKeep

end CombaLoops

end FirTalos.Linking.Joint.NatPow
