import Batteries.Tactic.OpenPrivate
import Fir.Wasm.Emit.ResidentString
import Fir.Wasm.Emit.ResidentByteArray
import Fir.Wasm.Emit.ResidentBigNumeric
import Fir.Wasm.Emit.ResidentLinker
import Fir.Compiler.PrimitiveTable
import Fir.Compiler.PrimitiveHost
import FirTalos.Binary.CoreHelperStays
import FirTalos.Binary.HelperExports
import FirTalos.Binary.HostedStoreRel
import FirTalos.Binary.LinkerAllocBlock
import FirTalos.Binary.ContainerAlloc
import FirTalos.Binary.ContainerTail
import FirTalos.Binary.LinkerLiteral
import FirTalos.Binary.ExternalOperations
import FirTalos.Binary.ExternalSlots
import FirTalos.Binary.ExternalLiveGuard
import FirTalos.ConcreteResidentNat
import FirTalos.ConcreteResidentNatSub
import FirTalos.ResidentArrayReads

/-!
# Linked `String.Pos.Raw` and `ByteArray.emptyWithCapacity` primitives

Completes binary coverage of the remaining 6 primitives of `stringTable` in
`Fir/Compiler/PrimitiveTable.lean`:

1. `String.Pos.Raw.get` (`ResidentString.rawGetFunction`, non-allocating, returns `Char`/`UInt32`)
2. `String.Pos.Raw.isValid` (`ResidentString.rawIsValidFunction`, non-allocating, returns `Bool`/`UInt8`)
3. `String.Pos.Raw.next` (`ResidentString.rawNextFunction` → `nextFunction`, immediate or allocates `Nat`)
4. `String.Pos.Raw.prev` (`ResidentString.rawPrevFunction`, immediate or allocates `Nat`)
5. `String.Pos.Raw.extract` (`ResidentString.rawExtractFunction` → `extractFunction`, allocates `String`)
6. `ByteArray.emptyWithCapacity` (`ResidentByteArray.emptyWithCapacityFunction`, allocates `ByteArray`)
-/

set_option autoImplicit false

namespace FirTalos.Binary.LinkerStringPosRaw

open Lean Wasm Fir.LeanIR Fir.Wasm Fir.Wasm.Concrete Fir.Wasm.Concrete.SpecHeap Fir.Wasm.Emit
open Fir.Compiler Fir.Compiler.Contract Fir.Compiler.Primitives
open FirTalos.Concrete FirTalos.Correctness FirTalos.ExecSteps FirTalos.Resident.Reuse
open FirTalos.Linking FirTalos.Binary.HelperStays FirTalos.Binary.CoreHelperStays
open FirTalos.Linker (Free)

/-! ## Section 1: Pure UTF-8 & `String.Pos.Raw` mathematical bridge -/

/-- Pure byte-level model of `ResidentString.utf8WidthFunction`. -/
def wasmUtf8Width (b : UInt8) : Nat :=
  if b.toNat < 128 then 1
  else if b.toNat < 192 then 1
  else if b.toNat < 224 then 2
  else if b.toNat < 240 then 3
  else if b.toNat < 248 then 4
  else 1

/-- Pure byte-level model of `ResidentString.isBoundaryFunction` on a UTF-8 byte list. -/
def wasmIsBoundary (bs : List UInt8) (pos : Nat) : Bool :=
  if pos == bs.length then true
  else if pos < bs.length then
    ((bs.getD pos 0).toNat &&& 192) != 128
  else false

/-- Pure byte-level model of `ResidentString.decodeCharFunction` at `pos`. -/
def wasmDecodeChar (bs : List UInt8) (pos : Nat) : UInt32 :=
  let b0 := bs.getD pos 0
  let w := wasmUtf8Width b0
  if w == 1 then b0.toUInt32
  else if w == 2 then
    let b1 := bs.getD (pos + 1) 0
    UInt32.ofNat ((b0.toNat &&& 31) * 64 + (b1.toNat &&& 63))
  else if w == 3 then
    let b1 := bs.getD (pos + 1) 0
    let b2 := bs.getD (pos + 2) 0
    UInt32.ofNat (((b0.toNat &&& 15) * 64 + (b1.toNat &&& 63)) * 64 + (b2.toNat &&& 63))
  else if w == 4 then
    let b1 := bs.getD (pos + 1) 0
    let b2 := bs.getD (pos + 2) 0
    let b3 := bs.getD (pos + 3) 0
    UInt32.ofNat ((((b0.toNat &&& 7) * 64 + (b1.toNat &&& 63)) * 64 + (b2.toNat &&& 63)) * 64 +
      (b3.toNat &&& 63))
  else 65

/-- Pure byte-level model of the downward scan loop in `ResidentString.rawPrevFunction`. -/
def wasmPrevScan (bs : List UInt8) : Nat → Nat
  | 0 => 0
  | n + 1 => if wasmIsBoundary bs (n + 1) then n + 1 else wasmPrevScan bs n

/-- Pure byte-level model of `ResidentString.rawGetFunction`. -/
def wasmRawGet (bs : List UInt8) (pos : Nat) : UInt32 :=
  if pos < bs.length && wasmIsBoundary bs pos then wasmDecodeChar bs pos else 65

/-- Pure byte-level model of `ResidentString.nextFunction`. -/
def wasmRawNext (bs : List UInt8) (pos : Nat) : Nat :=
  if pos < bs.length then pos + wasmUtf8Width (bs.getD pos 0) else pos + 1

/-- Pure byte-level model of `ResidentString.rawPrevFunction`. -/
def wasmRawPrev (bs : List UInt8) (pos : Nat) : Nat :=
  if pos == 0 then 0
  else if bs.length < pos then pos - 1
  else wasmPrevScan bs (pos - 1)

/-- Pure byte-level model of `ResidentString.extractFunction`'s output byte slice. -/
def wasmRawExtract (bs : List UInt8) (b e : Nat) : List UInt8 :=
  if b < e && b < bs.length && wasmIsBoundary bs b then
    let effEnd := if e ≤ bs.length && wasmIsBoundary bs e then e else bs.length
    (bs.drop b).take (effEnd - b)
  else []

/-! ### Fundamental UTF-8 encoding properties of a single `Char` -/

theorem stringUtf8Bytes_eq_toByteArray (s : String) :
    stringUtf8Bytes s = s.toByteArray.data.toList := rfl

theorem stringUtf8Bytes_eq_flatMap (s : String) :
    stringUtf8Bytes s = s.toList.flatMap String.utf8EncodeChar := by
  rw [stringUtf8Bytes_eq_toByteArray]
  have h1 : s.toByteArray = s.toList.utf8Encode := by
    have h2 := String.toByteArray_ofList (l := s.toList)
    rwa [String.ofList_toList] at h2
  rw [h1]
  rfl

theorem stringUtf8Bytes_length (s : String) :
    (stringUtf8Bytes s).length = s.utf8ByteSize := by
  rw [stringUtf8Bytes_eq_toByteArray]
  rfl

theorem utf8EncodeChar_length (c : Char) :
    (String.utf8EncodeChar c).length = c.utf8Size := by
  unfold String.utf8EncodeChar Char.utf8Size
  simp only [UInt32.le_iff_toNat_le, UInt32.toNat_ofNatLT]
  by_cases h1 : c.val.toNat ≤ 127
  · rw [ite_eq_left h1, ite_eq_left h1]; rfl
  · rw [ite_eq_right h1, ite_eq_right h1]
    by_cases h2 : c.val.toNat ≤ 2047
    · rw [ite_eq_left h2, ite_eq_left h2]; rfl
    · rw [ite_eq_right h2, ite_eq_right h2]
      by_cases h3 : c.val.toNat ≤ 65535
      · rw [ite_eq_left h3, ite_eq_left h3]; rfl
      · rw [ite_eq_right h3, ite_eq_right h3]; rfl

private theorem uint8_and_192_lt128 (b : UInt8) (h : b.toNat < 128) : b.toNat &&& 192 ≠ 128 := by
  have hall : ∀ x : UInt8, x.toNat < 128 → x.toNat &&& 192 ≠ 128 := by decide
  exact hall b h

private theorem uint8_and_192_cont (b : UInt8) (h1 : 128 ≤ b.toNat) (h2 : b.toNat < 192) :
    b.toNat &&& 192 = 128 := by
  have hall : ∀ x : UInt8, 128 ≤ x.toNat → x.toNat < 192 → x.toNat &&& 192 = 128 := by decide
  exact hall b h1 h2

private theorem uint8_and_192_ge192 (b : UInt8) (h : 192 ≤ b.toNat) : b.toNat &&& 192 ≠ 128 := by
  have hall : ∀ x : UInt8, 192 ≤ x.toNat → x.toNat &&& 192 ≠ 128 := by decide
  exact hall b h

private theorem utf8FirstByte_iff_not_cont (b : UInt8) (h : b.toNat < 248) :
    b.IsUTF8FirstByte ↔ b.toNat &&& 192 ≠ 128 := by
  have hValid : ∀ x : UInt8, x.toNat < 248 →
      (x.IsUTF8FirstByte ↔ x.toNat &&& 192 ≠ 128) := by
    decide
  exact hValid b h

theorem utf8EncodeChar_props (c : Char) :
    let bs := String.utf8EncodeChar c
    bs.length = c.utf8Size ∧
    0 < bs.length ∧
    (bs.getD 0 0).toNat < 248 ∧
    ((bs.getD 0 0).toNat &&& 192) ≠ 128 ∧
    wasmUtf8Width (bs.getD 0 0) = c.utf8Size ∧
    (∀ k, 0 < k → k < bs.length →
      128 ≤ (bs.getD k 0).toNat ∧ (bs.getD k 0).toNat < 192 ∧
      ((bs.getD k 0).toNat &&& 192) = 128 ∧
      wasmUtf8Width (bs.getD k 0) = 1) ∧
    (∀ tail : List UInt8, wasmDecodeChar (bs ++ tail) 0 = c.val) := by
  have hLen := utf8EncodeChar_length c
  have hValid := c.valid
  unfold UInt32.isValidChar at hValid
  have hU8Sz : UInt8.size = 256 := rfl
  have hU32Sz : UInt32.size = 4294967296 := rfl
  have hvMax : c.val.toNat < 0x110000 := by
    simp only [Nat.isValidChar] at hValid
    omega
  have hAnd31 : ∀ x : Nat, x < 32 → (x + 192) &&& 31 = x := by decide
  have hAnd15 : ∀ x : Nat, x < 16 → (x + 224) &&& 15 = x := by decide
  have hAnd7 : ∀ x : Nat, x < 8 → (x + 240) &&& 7 = x := by decide
  have hAnd63 : ∀ x : Nat, x < 64 → (x + 128) &&& 63 = x := by decide
  by_cases h1 : c.val.toNat ≤ 127
  · have hEnc : String.utf8EncodeChar c = [UInt8.ofNat c.val.toNat] := by
      unfold String.utf8EncodeChar; exact ite_eq_left h1
    have hSz : c.utf8Size = 1 := by rw [← hLen, hEnc]; rfl
    have hb0 : (UInt8.ofNat c.val.toNat).toNat = c.val.toNat :=
      UInt8.toNat_ofNat_of_lt (by omega)
    refine ⟨hLen, by rw [hEnc]; simp, ?_, ?_, ?_, ?_, ?_⟩
    · simp only [hEnc, List.getD_cons_zero, hb0]; omega
    · simp only [hEnc, List.getD_cons_zero]
      exact uint8_and_192_lt128 _ (by rw [hb0]; omega)
    · simp only [hEnc, List.getD_cons_zero, wasmUtf8Width, hb0, hSz]
      exact ite_eq_left (by omega)
    · intro k hk1 hk2; simp [hEnc] at hk2; omega
    · intro tail
      simp only [hEnc, List.singleton_append, wasmDecodeChar, List.getD_cons_zero,
        wasmUtf8Width, hb0, show c.val.toNat < 128 by omega, ↓reduceIte, beq_self_eq_true]
      apply UInt32.toNat_inj.mp
      rw [UInt8.toNat_toUInt32, hb0]
  · by_cases h2 : c.val.toNat ≤ 2047
    · have hEnc : String.utf8EncodeChar c =
          [UInt8.ofNat (c.val.toNat / 64 % 32 + 192), UInt8.ofNat (c.val.toNat % 64 + 128)] := by
        unfold String.utf8EncodeChar; rw [ite_eq_right h1, ite_eq_left h2]
      have hSz : c.utf8Size = 2 := by rw [← hLen, hEnc]; rfl
      have hb0 : (UInt8.ofNat (c.val.toNat / 64 % 32 + 192)).toNat = c.val.toNat / 64 % 32 + 192 :=
        UInt8.toNat_ofNat_of_lt (by omega)
      have hb1 : (UInt8.ofNat (c.val.toNat % 64 + 128)).toNat = c.val.toNat % 64 + 128 :=
        UInt8.toNat_ofNat_of_lt (by omega)
      have hb0W : wasmUtf8Width (UInt8.ofNat (c.val.toNat / 64 % 32 + 192)) = 2 := by
        unfold wasmUtf8Width
        rw [hb0, ite_eq_right (by omega), ite_eq_right (by omega), ite_eq_left (by omega)]
      refine ⟨hLen, by rw [hEnc]; simp, ?_, ?_, ?_, ?_, ?_⟩
      · simp only [hEnc, List.getD_cons_zero, hb0]; omega
      · simp only [hEnc, List.getD_cons_zero]
        exact uint8_and_192_ge192 _ (by rw [hb0]; omega)
      · simp only [hEnc, List.getD_cons_zero, hSz, hb0W]
      · intro k hk1 hk2
        simp [hEnc] at hk2
        have hk : k = 1 := by omega
        subst hk
        simp only [hEnc, List.getD_cons_succ, List.getD_cons_zero]
        refine ⟨by rw [hb1]; omega, by rw [hb1]; omega,
          uint8_and_192_cont _ (by rw [hb1]; omega) (by rw [hb1]; omega),
          by unfold wasmUtf8Width; rw [hb1, ite_eq_right (by omega), ite_eq_left (by omega)]⟩
      · intro tail
        simp only [hEnc, List.cons_append, List.nil_append, wasmDecodeChar,
          List.getD_cons_zero, List.getD_cons_succ, hb0W]
        rw [ite_eq_right (by decide), ite_eq_left (by decide)]
        rw [hb0, hb1, hAnd31 _ (by omega), hAnd63 _ (by omega)]
        apply UInt32.toNat_inj.mp
        rw [UInt32.toNat_ofNat_of_lt' (by omega)]
        omega
    · by_cases h3 : c.val.toNat ≤ 65535
      · have hEnc : String.utf8EncodeChar c =
            [UInt8.ofNat (c.val.toNat / 4096 % 16 + 224),
             UInt8.ofNat (c.val.toNat / 64 % 64 + 128),
             UInt8.ofNat (c.val.toNat % 64 + 128)] := by
          unfold String.utf8EncodeChar; rw [ite_eq_right h1, ite_eq_right h2, ite_eq_left h3]
        have hSz : c.utf8Size = 3 := by rw [← hLen, hEnc]; rfl
        have hb0 : (UInt8.ofNat (c.val.toNat / 4096 % 16 + 224)).toNat = c.val.toNat / 4096 % 16 + 224 :=
          UInt8.toNat_ofNat_of_lt (by omega)
        have hb1 : (UInt8.ofNat (c.val.toNat / 64 % 64 + 128)).toNat = c.val.toNat / 64 % 64 + 128 :=
          UInt8.toNat_ofNat_of_lt (by omega)
        have hb2 : (UInt8.ofNat (c.val.toNat % 64 + 128)).toNat = c.val.toNat % 64 + 128 :=
          UInt8.toNat_ofNat_of_lt (by omega)
        have hb0W : wasmUtf8Width (UInt8.ofNat (c.val.toNat / 4096 % 16 + 224)) = 3 := by
          unfold wasmUtf8Width
          rw [hb0, ite_eq_right (by omega), ite_eq_right (by omega),
            ite_eq_right (by omega), ite_eq_left (by omega)]
        refine ⟨hLen, by rw [hEnc]; simp, ?_, ?_, ?_, ?_, ?_⟩
        · simp only [hEnc, List.getD_cons_zero, hb0]; omega
        · simp only [hEnc, List.getD_cons_zero]
          exact uint8_and_192_ge192 _ (by rw [hb0]; omega)
        · simp only [hEnc, List.getD_cons_zero, hSz, hb0W]
        · intro k hk1 hk2
          simp [hEnc] at hk2
          have hk : k = 1 ∨ k = 2 := by omega
          rcases hk with rfl | rfl
          · simp only [hEnc, List.getD_cons_succ, List.getD_cons_zero]
            exact ⟨by rw [hb1]; omega, by rw [hb1]; omega,
              uint8_and_192_cont _ (by rw [hb1]; omega) (by rw [hb1]; omega),
              by unfold wasmUtf8Width; rw [hb1, ite_eq_right (by omega), ite_eq_left (by omega)]⟩
          · simp only [hEnc, List.getD_cons_succ, List.getD_cons_zero]
            exact ⟨by rw [hb2]; omega, by rw [hb2]; omega,
              uint8_and_192_cont _ (by rw [hb2]; omega) (by rw [hb2]; omega),
              by unfold wasmUtf8Width; rw [hb2, ite_eq_right (by omega), ite_eq_left (by omega)]⟩
        · intro tail
          simp only [hEnc, List.cons_append, List.nil_append, wasmDecodeChar,
            List.getD_cons_zero, List.getD_cons_succ, hb0W]
          rw [ite_eq_right (by decide), ite_eq_right (by decide), ite_eq_left (by decide)]
          rw [hb0, hb1, hb2, hAnd15 _ (by omega), hAnd63 _ (by omega), hAnd63 _ (by omega)]
          apply UInt32.toNat_inj.mp
          rw [UInt32.toNat_ofNat_of_lt' (by omega)]
          omega
      · have hEnc : String.utf8EncodeChar c =
            [UInt8.ofNat (c.val.toNat / 262144 % 8 + 240),
             UInt8.ofNat (c.val.toNat / 4096 % 64 + 128),
             UInt8.ofNat (c.val.toNat / 64 % 64 + 128),
             UInt8.ofNat (c.val.toNat % 64 + 128)] := by
          unfold String.utf8EncodeChar; rw [ite_eq_right h1, ite_eq_right h2, ite_eq_right h3]
        have hSz : c.utf8Size = 4 := by rw [← hLen, hEnc]; rfl
        have hb0 : (UInt8.ofNat (c.val.toNat / 262144 % 8 + 240)).toNat = c.val.toNat / 262144 % 8 + 240 :=
          UInt8.toNat_ofNat_of_lt (by omega)
        have hb1 : (UInt8.ofNat (c.val.toNat / 4096 % 64 + 128)).toNat = c.val.toNat / 4096 % 64 + 128 :=
          UInt8.toNat_ofNat_of_lt (by omega)
        have hb2 : (UInt8.ofNat (c.val.toNat / 64 % 64 + 128)).toNat = c.val.toNat / 64 % 64 + 128 :=
          UInt8.toNat_ofNat_of_lt (by omega)
        have hb3 : (UInt8.ofNat (c.val.toNat % 64 + 128)).toNat = c.val.toNat % 64 + 128 :=
          UInt8.toNat_ofNat_of_lt (by omega)
        have hb0W : wasmUtf8Width (UInt8.ofNat (c.val.toNat / 262144 % 8 + 240)) = 4 := by
          unfold wasmUtf8Width
          rw [hb0, ite_eq_right (by omega), ite_eq_right (by omega),
            ite_eq_right (by omega), ite_eq_right (by omega), ite_eq_left (by omega)]
        refine ⟨hLen, by rw [hEnc]; simp, ?_, ?_, ?_, ?_, ?_⟩
        · simp only [hEnc, List.getD_cons_zero, hb0]; omega
        · simp only [hEnc, List.getD_cons_zero]
          exact uint8_and_192_ge192 _ (by rw [hb0]; omega)
        · simp only [hEnc, List.getD_cons_zero, hSz, hb0W]
        · intro k hk1 hk2
          simp [hEnc] at hk2
          have hk : k = 1 ∨ k = 2 ∨ k = 3 := by omega
          rcases hk with rfl | rfl | rfl
          · simp only [hEnc, List.getD_cons_succ, List.getD_cons_zero]
            exact ⟨by rw [hb1]; omega, by rw [hb1]; omega,
              uint8_and_192_cont _ (by rw [hb1]; omega) (by rw [hb1]; omega),
              by unfold wasmUtf8Width; rw [hb1, ite_eq_right (by omega), ite_eq_left (by omega)]⟩
          · simp only [hEnc, List.getD_cons_succ, List.getD_cons_zero]
            exact ⟨by rw [hb2]; omega, by rw [hb2]; omega,
              uint8_and_192_cont _ (by rw [hb2]; omega) (by rw [hb2]; omega),
              by unfold wasmUtf8Width; rw [hb2, ite_eq_right (by omega), ite_eq_left (by omega)]⟩
          · simp only [hEnc, List.getD_cons_succ, List.getD_cons_zero]
            exact ⟨by rw [hb3]; omega, by rw [hb3]; omega,
              uint8_and_192_cont _ (by rw [hb3]; omega) (by rw [hb3]; omega),
              by unfold wasmUtf8Width; rw [hb3, ite_eq_right (by omega), ite_eq_left (by omega)]⟩
        · intro tail
          simp only [hEnc, List.cons_append, List.nil_append, wasmDecodeChar,
            List.getD_cons_zero, List.getD_cons_succ, hb0W]
          rw [ite_eq_right (by decide), ite_eq_right (by decide),
            ite_eq_right (by decide), ite_eq_left (by decide)]
          rw [hb0, hb1, hb2, hb3, hAnd7 _ (by omega), hAnd63 _ (by omega),
            hAnd63 _ (by omega), hAnd63 _ (by omega)]
          apply UInt32.toNat_inj.mp
          rw [UInt32.toNat_ofNat_of_lt' (by omega)]
          omega

private theorem getD_append_left {α : Type} (xs ys : List α) (i : Nat) (d : α) (h : i < xs.length) :
    (xs ++ ys).getD i d = xs.getD i d := by
  simp [List.getD, List.getElem?_append_left h]

private theorem getD_append_right {α : Type} (xs ys : List α) (i : Nat) (d : α) (h : xs.length ≤ i) :
    (xs ++ ys).getD i d = ys.getD (i - xs.length) d := by
  simp [List.getD, List.getElem?_append_right h]

private theorem wasmDecodeChar_shift (xs ys : List UInt8) (pos : Nat) (h : xs.length ≤ pos) :
    wasmDecodeChar (xs ++ ys) pos = wasmDecodeChar ys (pos - xs.length) := by
  unfold wasmDecodeChar
  rw [getD_append_right xs ys pos 0 h,
      getD_append_right xs ys (pos + 1) 0 (by omega),
      getD_append_right xs ys (pos + 2) 0 (by omega),
      getD_append_right xs ys (pos + 3) 0 (by omega),
      show pos + 1 - xs.length = pos - xs.length + 1 by omega,
      show pos + 2 - xs.length = pos - xs.length + 2 by omega,
      show pos + 3 - xs.length = pos - xs.length + 3 by omega]

private theorem wasmIsBoundary_shift (xs ys : List UInt8) (pos : Nat) (h : xs.length ≤ pos) :
    wasmIsBoundary (xs ++ ys) pos = wasmIsBoundary ys (pos - xs.length) := by
  unfold wasmIsBoundary
  rw [List.length_append]
  by_cases hEq : pos = xs.length + ys.length
  · simp [hEq]
  · have hNe' : pos - xs.length ≠ ys.length := by omega
    simp only [beq_iff_eq, hEq, hNe', ↓reduceIte]
    by_cases hLt : pos < xs.length + ys.length
    · have hLt' : pos - xs.length < ys.length := by omega
      rw [ite_eq_left hLt, ite_eq_left hLt', getD_append_right xs ys pos 0 h]
    · have hLt' : ¬ (pos - xs.length < ys.length) := by omega
      rw [ite_eq_right hLt, ite_eq_right hLt']

private theorem utf8Bytes_all_lt_248 (cs : List Char) :
    ∀ i, i < (cs.flatMap String.utf8EncodeChar).length →
      ((cs.flatMap String.utf8EncodeChar).getD i 0).toNat < 248 := by
  induction cs with
  | nil => intro i hi; simp at hi
  | cons c cs ih =>
    intro i hi
    rw [List.flatMap_cons] at hi ⊢
    obtain ⟨_, _, hb0Lt, _, _, hCont, _⟩ := utf8EncodeChar_props c
    by_cases hIn : i < (String.utf8EncodeChar c).length
    · rw [getD_append_left _ _ _ _ hIn]
      cases i with
      | zero => exact hb0Lt
      | succ k => exact Nat.lt_trans (hCont (k + 1) (by omega) hIn).2.1 (by decide)
    · rw [getD_append_right _ _ _ _ (by omega)]
      rw [List.length_append] at hi
      exact ih (i - (String.utf8EncodeChar c).length) (by omega)

/-- 1. `wasmIsBoundary` agrees identically with `String.Pos.Raw.isValid` for all `s, p`. -/
theorem wasmIsBoundary_eq_isValid (s : String) (p : String.Pos.Raw) :
    wasmIsBoundary (stringUtf8Bytes s) p.byteIdx = String.Pos.Raw.isValid s p := by
  unfold wasmIsBoundary String.Pos.Raw.isValid
  have hLen : (stringUtf8Bytes s).length = s.rawEndPos.byteIdx := by
    rw [stringUtf8Bytes_length]; rfl
  by_cases hLt : p < s.rawEndPos
  · have hLt' : p.byteIdx < (stringUtf8Bytes s).length := by
      rw [hLen]; exact hLt
    have hNe : p.byteIdx ≠ (stringUtf8Bytes s).length := by omega
    rw [dite_eq_left hLt, ite_eq_right (by simp [hNe]), ite_eq_left hLt']
    have hByteEq : (stringUtf8Bytes s).getD p.byteIdx 0 = s.getUTF8Byte p hLt := by
      have hSz : p.byteIdx < s.toByteArray.data.size := hLt
      have hArr : (stringUtf8Bytes s)[p.byteIdx]? = some (s.getUTF8Byte p hLt) := by
        rw [stringUtf8Bytes_eq_toByteArray]
        change s.toByteArray.data.toList[p.byteIdx]? = some s.toByteArray.data[p.byteIdx]
        rw [List.getElem?_eq_getElem (by simpa using hSz)]
        rfl
      simp [List.getD, hArr]
    rw [hByteEq]
    have hLt248 : (s.getUTF8Byte p hLt).toNat < 248 := by
      rw [← hByteEq, stringUtf8Bytes_eq_flatMap]
      exact utf8Bytes_all_lt_248 s.toList p.byteIdx (by rw [← stringUtf8Bytes_eq_flatMap]; exact hLt')
    have hIff := utf8FirstByte_iff_not_cont (s.getUTF8Byte p hLt) hLt248
    by_cases hFirst : (s.getUTF8Byte p hLt).IsUTF8FirstByte
    · simp [hFirst, hIff.mp hFirst]
    · have hCont : ((s.getUTF8Byte p hLt).toNat &&& 192) = 128 := by
        by_contra hNeC; exact hFirst (hIff.mpr hNeC)
      simp [hFirst, hCont]
  · rw [dite_eq_right hLt]
    have hGe : (stringUtf8Bytes s).length ≤ p.byteIdx := by
      rw [hLen]; exact Nat.le_of_not_lt hLt
    by_cases hEq : p = s.rawEndPos
    · have hEq' : p.byteIdx = (stringUtf8Bytes s).length := by rw [hLen, hEq]
      rw [ite_eq_left (by simp [hEq'])]
      simp [hEq]
    · have hNe : p.byteIdx ≠ (stringUtf8Bytes s).length := by
        intro h; apply hEq
        cases p with | mk pb =>
        cases hEnd : s.rawEndPos with | mk m =>
        have hm : m = (stringUtf8Bytes s).length := by
          have := congrArg String.Pos.Raw.byteIdx hEnd; rw [← hLen] at this; exact this.symm
        simp only at h
        congr; omega
      have hNotLt : ¬ p.byteIdx < (stringUtf8Bytes s).length := by omega
      rw [ite_eq_right (by simp [hNe]), ite_eq_right hNotLt]
      simp [hEq]

private theorem pos_add_char_byteIdx (a : String.Pos.Raw) (c : Char) :
    (a + c).byteIdx = a.byteIdx + c.utf8Size := rfl

private theorem wasmRawGet_aux (cs : List Char) (acc p : String.Pos.Raw) (hLe : acc.byteIdx ≤ p.byteIdx) :
    wasmRawGet (cs.flatMap String.utf8EncodeChar) (p.byteIdx - acc.byteIdx) =
      (String.Pos.Raw.utf8GetAux cs acc p).val := by
  induction cs generalizing acc with
  | nil =>
    rw [List.flatMap_nil, String.Pos.Raw.utf8GetAux.eq_1]
    simp [wasmRawGet, default]
  | cons c cs ih =>
    rw [List.flatMap_cons, String.Pos.Raw.utf8GetAux.eq_2]
    obtain ⟨hCLen, hCPos, _, hCFirst, _, hCCont, hCDec⟩ := utf8EncodeChar_props c
    by_cases hEq : acc = p
    · subst hEq
      simp only [↓reduceIte, Nat.sub_self, wasmRawGet, List.length_append]
      have hLt : 0 < (String.utf8EncodeChar c).length + (cs.flatMap String.utf8EncodeChar).length := by omega
      have hBnd : wasmIsBoundary (String.utf8EncodeChar c ++ cs.flatMap String.utf8EncodeChar) 0 = true := by
        unfold wasmIsBoundary
        have hNe0 : (0 == (String.utf8EncodeChar c).length + (cs.flatMap String.utf8EncodeChar).length) = false :=
          beq_false_of_ne (by omega)
        rw [List.length_append, hNe0]
        simp only [Bool.false_eq_true, ↓reduceIte, hLt, getD_append_left _ _ _ _ hCPos]
        exact bne_iff_ne.mpr hCFirst
      have hCond : (decide (0 < (String.utf8EncodeChar c).length + (cs.flatMap String.utf8EncodeChar).length) &&
          wasmIsBoundary (String.utf8EncodeChar c ++ cs.flatMap String.utf8EncodeChar) 0) = true := by
        simp only [hLt, decide_true, hBnd, Bool.true_and]
      rw [ite_eq_left hCond, hCDec]
    · rw [ite_eq_right hEq]
      have hAccLt : acc.byteIdx < p.byteIdx := by
        have : acc.byteIdx ≠ p.byteIdx := fun h => hEq (by cases acc; cases p; simp_all)
        omega
      by_cases hInC : p.byteIdx - acc.byteIdx < (String.utf8EncodeChar c).length
      · have hNotBnd : wasmIsBoundary (String.utf8EncodeChar c ++ cs.flatMap String.utf8EncodeChar)
            (p.byteIdx - acc.byteIdx) = false := by
          unfold wasmIsBoundary
          have hNeLen : (p.byteIdx - acc.byteIdx ==
              (String.utf8EncodeChar c).length + (cs.flatMap String.utf8EncodeChar).length) = false :=
            beq_false_of_ne (by omega)
          rw [List.length_append, hNeLen]
          simp only [Bool.false_eq_true, ↓reduceIte, show p.byteIdx - acc.byteIdx <
              (String.utf8EncodeChar c).length + (cs.flatMap String.utf8EncodeChar).length by omega,
            getD_append_left _ _ _ _ hInC]
          have hCont := (hCCont (p.byteIdx - acc.byteIdx) (by omega) hInC).2.2.1
          rw [hCont]; decide
        have hDefault : String.Pos.Raw.utf8GetAux cs (acc + c) p = default := by
          have hGt : p.byteIdx < (acc + c).byteIdx := by rw [pos_add_char_byteIdx]; omega
          clear ih hNotBnd hInC hAccLt hEq hLe
          generalize (acc + c) = cur at hGt ⊢
          induction cs generalizing cur with
          | nil => exact String.Pos.Raw.utf8GetAux.eq_1 cur p
          | cons d ds ihd =>
            rw [String.Pos.Raw.utf8GetAux.eq_2, ite_eq_right (by intro h; subst h; omega)]
            exact ihd (cur + d) (by rw [pos_add_char_byteIdx]; omega)
        rw [hDefault]
        simp [wasmRawGet, hNotBnd, default]
      · have hGe : (String.utf8EncodeChar c).length ≤ p.byteIdx - acc.byteIdx := by omega
        have hSub : p.byteIdx - (acc + c).byteIdx = p.byteIdx - acc.byteIdx - (String.utf8EncodeChar c).length := by
          rw [pos_add_char_byteIdx]; omega
        have hStep := ih (acc + c) (by rw [pos_add_char_byteIdx]; omega)
        rw [← hStep, hSub]
        unfold wasmRawGet
        rw [List.length_append, wasmIsBoundary_shift _ _ _ hGe, wasmDecodeChar_shift _ _ _ hGe]
        by_cases hLt : p.byteIdx - acc.byteIdx <
            (String.utf8EncodeChar c).length + (cs.flatMap String.utf8EncodeChar).length
        · have hLt' : p.byteIdx - acc.byteIdx - (String.utf8EncodeChar c).length <
              (cs.flatMap String.utf8EncodeChar).length := by omega
          simp only [hLt, hLt', decide_true, Bool.true_and]
        · have hLt' : ¬ (p.byteIdx - acc.byteIdx - (String.utf8EncodeChar c).length <
              (cs.flatMap String.utf8EncodeChar).length) := by omega
          simp only [hLt, hLt', decide_false, Bool.false_and, Bool.false_eq_true, ↓reduceIte]

/-- 2. `wasmRawGet` agrees identically with `(String.Pos.Raw.get s p).val` for all `s, p`. -/
theorem wasmRawGet_eq_get (s : String) (p : String.Pos.Raw) :
    wasmRawGet (stringUtf8Bytes s) p.byteIdx = (String.Pos.Raw.get s p).val := by
  rw [stringUtf8Bytes_eq_flatMap]
  have h := wasmRawGet_aux s.toList 0 p (Nat.zero_le _)
  simpa [String.Pos.Raw.get] using h

private theorem wasmRawNext_aux (cs : List Char) (acc p : String.Pos.Raw) (hLe : acc.byteIdx ≤ p.byteIdx) :
    acc.byteIdx + wasmRawNext (cs.flatMap String.utf8EncodeChar) (p.byteIdx - acc.byteIdx) =
      p.byteIdx + (String.Pos.Raw.utf8GetAux cs acc p).utf8Size := by
  induction cs generalizing acc with
  | nil =>
    rw [List.flatMap_nil, String.Pos.Raw.utf8GetAux.eq_1]
    have hDefSz : (default : Char).utf8Size = 1 := by decide
    rw [hDefSz]
    simp [wasmRawNext]
    omega
  | cons c cs ih =>
    rw [List.flatMap_cons, String.Pos.Raw.utf8GetAux.eq_2]
    obtain ⟨hCLen, hCPos, _, _, hCW, hCCont, _⟩ := utf8EncodeChar_props c
    by_cases hEq : acc = p
    · subst hEq
      simp only [↓reduceIte, Nat.sub_self, wasmRawNext, List.length_append]
      rw [ite_eq_left (by omega), getD_append_left _ _ _ _ hCPos, hCW]
      omega
    · rw [ite_eq_right hEq]
      have hAccLt : acc.byteIdx < p.byteIdx := by
        have : acc.byteIdx ≠ p.byteIdx := fun h => hEq (by cases acc; cases p; simp_all)
        omega
      by_cases hInC : p.byteIdx - acc.byteIdx < (String.utf8EncodeChar c).length
      · have hW1 := (hCCont (p.byteIdx - acc.byteIdx) (by omega) hInC).2.2.2
        have hDefault : String.Pos.Raw.utf8GetAux cs (acc + c) p = default := by
          have hGt : p.byteIdx < (acc + c).byteIdx := by rw [pos_add_char_byteIdx]; omega
          clear ih hW1 hInC hAccLt hEq hLe
          generalize (acc + c) = cur at hGt ⊢
          induction cs generalizing cur with
          | nil => exact String.Pos.Raw.utf8GetAux.eq_1 cur p
          | cons d ds ihd =>
            rw [String.Pos.Raw.utf8GetAux.eq_2, ite_eq_right (by intro h; subst h; omega)]
            exact ihd (cur + d) (by rw [pos_add_char_byteIdx]; omega)
        rw [hDefault]
        have hDefSz : (default : Char).utf8Size = 1 := by decide
        rw [hDefSz]
        have hLtApp : p.byteIdx - acc.byteIdx <
            (String.utf8EncodeChar c).length + (cs.flatMap String.utf8EncodeChar).length := by omega
        simp only [wasmRawNext, List.length_append, ite_eq_left hLtApp,
          getD_append_left _ _ _ _ hInC, hW1]
        omega
      · have hGe : (String.utf8EncodeChar c).length ≤ p.byteIdx - acc.byteIdx := by omega
        have hSub : p.byteIdx - (acc + c).byteIdx = p.byteIdx - acc.byteIdx - (String.utf8EncodeChar c).length := by
          rw [pos_add_char_byteIdx]; omega
        have hStep := ih (acc + c) (by rw [pos_add_char_byteIdx]; omega)
        rw [← hStep, hSub, pos_add_char_byteIdx]
        unfold wasmRawNext
        rw [List.length_append]
        by_cases hLt : p.byteIdx - acc.byteIdx <
            (String.utf8EncodeChar c).length + (cs.flatMap String.utf8EncodeChar).length
        · have hLt' : p.byteIdx - acc.byteIdx - (String.utf8EncodeChar c).length <
              (cs.flatMap String.utf8EncodeChar).length := by omega
          rw [ite_eq_left hLt, ite_eq_left hLt', getD_append_right _ _ _ _ hGe]
          omega
        · have hLt' : ¬ (p.byteIdx - acc.byteIdx - (String.utf8EncodeChar c).length <
              (cs.flatMap String.utf8EncodeChar).length) := by omega
          rw [ite_eq_right hLt, ite_eq_right hLt']
          omega

/-- 3. `wasmRawNext` agrees identically with `(String.Pos.Raw.next s p).byteIdx` for all `s, p`. -/
theorem wasmRawNext_eq_next (s : String) (p : String.Pos.Raw) :
    wasmRawNext (stringUtf8Bytes s) p.byteIdx = (String.Pos.Raw.next s p).byteIdx := by
  rw [stringUtf8Bytes_eq_flatMap]
  have h := wasmRawNext_aux s.toList 0 p (Nat.zero_le _)
  simpa [String.Pos.Raw.next, String.Pos.Raw.get] using h

private theorem wasmPrevScan_shift (xs ys : List UInt8) (n : Nat)
    (hFirst : xs.length ≤ n) (hBnd0 : wasmIsBoundary ys 0 = true) :
    wasmPrevScan (xs ++ ys) n = xs.length + wasmPrevScan ys (n - xs.length) := by
  induction n with
  | zero =>
    have hEmpty : xs.length = 0 := by omega
    simp [wasmPrevScan, hEmpty]
  | succ k ih =>
    by_cases hEq : k + 1 = xs.length
    · rw [wasmPrevScan, wasmIsBoundary_shift xs ys (k + 1) hFirst, hEq, Nat.sub_self, hBnd0]
      simp [wasmPrevScan]
    · have hGe : xs.length ≤ k := by omega
      have hSub : k + 1 - xs.length = (k - xs.length) + 1 := by omega
      rw [wasmPrevScan, wasmIsBoundary_shift xs ys (k + 1) hFirst]
      conv_rhs => rw [hSub, wasmPrevScan]
      rw [← hSub]
      split
      · omega
      · exact ih hGe

private theorem wasmPrevScan_within_char (c : Char) (ys : List UInt8) (k : Nat)
    (hk : k < (String.utf8EncodeChar c).length) :
    wasmPrevScan (String.utf8EncodeChar c ++ ys) k = 0 := by
  obtain ⟨_, _, _, _, _, hCCont, _⟩ := utf8EncodeChar_props c
  induction k with
  | zero => rfl
  | succ j ih =>
    rw [wasmPrevScan]
    have hNeLen : (j + 1 == (String.utf8EncodeChar c).length + ys.length) = false :=
      beq_false_of_ne (by omega)
    have hNotBnd : wasmIsBoundary (String.utf8EncodeChar c ++ ys) (j + 1) = false := by
      unfold wasmIsBoundary
      rw [List.length_append, hNeLen]
      simp only [Bool.false_eq_true, ↓reduceIte, show j + 1 < (String.utf8EncodeChar c).length + ys.length by omega,
        getD_append_left _ _ _ _ hk]
      rw [(hCCont (j + 1) (by omega) hk).2.2.1]; decide
    simp only [hNotBnd, Bool.false_eq_true, ↓reduceIte]
    exact ih (by omega)

private theorem wasmIsBoundary_flatMap_zero (cs : List Char) :
    wasmIsBoundary (cs.flatMap String.utf8EncodeChar) 0 = true := by
  cases cs with
  | nil => simp [wasmIsBoundary]
  | cons c cs =>
    rw [List.flatMap_cons]
    obtain ⟨_, hPos, _, hFirst, _, _, _⟩ := utf8EncodeChar_props c
    unfold wasmIsBoundary
    have hNe : (0 == (String.utf8EncodeChar c).length + (cs.flatMap String.utf8EncodeChar).length) = false :=
      beq_false_of_ne (by omega)
    rw [List.length_append, hNe]
    simp only [Bool.false_eq_true, ↓reduceIte, show 0 < (String.utf8EncodeChar c).length +
      (cs.flatMap String.utf8EncodeChar).length by omega, getD_append_left _ _ _ _ hPos]
    exact bne_iff_ne.mpr hFirst

private theorem wasmRawPrev_aux (cs : List Char) (acc p : String.Pos.Raw)
    (hLt : acc.byteIdx < p.byteIdx) :
    acc.byteIdx + wasmRawPrev (cs.flatMap String.utf8EncodeChar) (p.byteIdx - acc.byteIdx) =
      (String.Pos.Raw.utf8PrevAux cs acc p).byteIdx := by
  induction cs generalizing acc with
  | nil =>
    rw [List.flatMap_nil, String.Pos.Raw.utf8PrevAux.eq_1]
    simp only [wasmRawPrev, List.length_nil]
    rw [ite_eq_right (by simp; omega), ite_eq_left (by omega)]
    omega
  | cons c cs ih =>
    rw [List.flatMap_cons, String.Pos.Raw.utf8PrevAux.eq_2]
    obtain ⟨hCLen, hCPos, _, _, _, _, _⟩ := utf8EncodeChar_props c
    by_cases hLeNext : p ≤ acc + c
    · rw [ite_eq_left hLeNext]
      have hDiff : p.byteIdx - acc.byteIdx ≤ (String.utf8EncodeChar c).length := by
        have hLe' : p.byteIdx ≤ (acc + c).byteIdx := hLeNext
        rw [pos_add_char_byteIdx] at hLe'; omega
      simp only [wasmRawPrev, List.length_append]
      rw [ite_eq_right (by simp; omega), ite_eq_right (by omega)]
      rw [wasmPrevScan_within_char c _ (p.byteIdx - acc.byteIdx - 1) (by omega)]
      omega
    · rw [ite_eq_right hLeNext]
      have hGtNext : (acc + c).byteIdx < p.byteIdx := by
        have hNotLe : ¬ (p.byteIdx ≤ (acc + c).byteIdx) := hLeNext
        omega
      have hStep := ih (acc + c) hGtNext
      rw [← hStep]
      have hSub : p.byteIdx - (acc + c).byteIdx = p.byteIdx - acc.byteIdx - (String.utf8EncodeChar c).length := by
        rw [pos_add_char_byteIdx]; omega
      rw [hSub, pos_add_char_byteIdx]
      simp only [wasmRawPrev, List.length_append]
      have hGtNext' : acc.byteIdx + (String.utf8EncodeChar c).length < p.byteIdx := by
        rw [pos_add_char_byteIdx] at hGtNext; omega
      have hNe0a : (p.byteIdx - acc.byteIdx == 0) = false := beq_false_of_ne (by omega)
      have hNe0b : (p.byteIdx - acc.byteIdx - (String.utf8EncodeChar c).length == 0) = false :=
        beq_false_of_ne (by omega)
      rw [hNe0a, hNe0b]
      simp only [Bool.false_eq_true, ↓reduceIte]
      by_cases hPast : (String.utf8EncodeChar c).length + (cs.flatMap String.utf8EncodeChar).length <
          p.byteIdx - acc.byteIdx
      · have hPast' : (cs.flatMap String.utf8EncodeChar).length <
            p.byteIdx - acc.byteIdx - (String.utf8EncodeChar c).length := by omega
        rw [ite_eq_left hPast, ite_eq_left hPast']
        omega
      · have hPast' : ¬ ((cs.flatMap String.utf8EncodeChar).length <
            p.byteIdx - acc.byteIdx - (String.utf8EncodeChar c).length) := by omega
        rw [ite_eq_right hPast, ite_eq_right hPast']
        have hGe1 : (String.utf8EncodeChar c).length ≤ p.byteIdx - acc.byteIdx - 1 := by omega
        rw [wasmPrevScan_shift _ _ _ hGe1 (wasmIsBoundary_flatMap_zero cs)]
        have hEqSub : p.byteIdx - acc.byteIdx - 1 - (String.utf8EncodeChar c).length =
            p.byteIdx - acc.byteIdx - (String.utf8EncodeChar c).length - 1 := by omega
        rw [hEqSub]
        omega

/-- 4. `wasmRawPrev` agrees identically with `(String.Pos.Raw.prev s p).byteIdx` for all `s, p`. -/
theorem wasmRawPrev_eq_prev (s : String) (p : String.Pos.Raw) :
    wasmRawPrev (stringUtf8Bytes s) p.byteIdx = (String.Pos.Raw.prev s p).byteIdx := by
  rw [stringUtf8Bytes_eq_flatMap]
  by_cases hZero : p.byteIdx = 0
  · have hp0 : p = 0 := by cases p; simp_all
    subst hp0
    simp only [wasmRawPrev, String.Pos.Raw.byteIdx_zero, beq_self_eq_true, ↓reduceIte,
      String.Pos.Raw.prev]
    cases s.toList with
    | nil => simp [String.Pos.Raw.utf8PrevAux.eq_1]
    | cons c cs =>
      rw [String.Pos.Raw.utf8PrevAux.eq_2]
      have hle : (0 : String.Pos.Raw) ≤ (0 : String.Pos.Raw) + c := by
        change (0 : Nat) ≤ 0 + c.utf8Size; omega
      rw [ite_eq_left hle]; rfl
  · have h := wasmRawPrev_aux s.toList 0 p (by change 0 < p.byteIdx; omega)
    simpa [String.Pos.Raw.prev] using h

private theorem wasmExtract_go2 (cs : List Char) (acc e : String.Pos.Raw) (hLe : acc.byteIdx ≤ e.byteIdx) :
    (let bs := cs.flatMap String.utf8EncodeChar
     let effEnd := if e.byteIdx - acc.byteIdx ≤ bs.length && wasmIsBoundary bs (e.byteIdx - acc.byteIdx)
       then e.byteIdx - acc.byteIdx else bs.length
     bs.take effEnd) =
      (String.Pos.Raw.extract.go₂ cs acc e).flatMap String.utf8EncodeChar := by
  induction cs generalizing acc with
  | nil =>
    rw [List.flatMap_nil, String.Pos.Raw.extract.go₂.eq_1, List.flatMap_nil]
    simp
  | cons c cs ih =>
    rw [List.flatMap_cons, String.Pos.Raw.extract.go₂.eq_2]
    obtain ⟨hCLen, hCPos, _, _, _, hCCont, _⟩ := utf8EncodeChar_props c
    by_cases hEq : acc = e
    · subst hEq
      have hBnd : wasmIsBoundary (String.utf8EncodeChar c ++ cs.flatMap String.utf8EncodeChar) 0 = true := by
        rw [← List.flatMap_cons]; exact wasmIsBoundary_flatMap_zero (c :: cs)
      simp [hBnd]
    · rw [ite_eq_right hEq, List.flatMap_cons]
      have hAccLt : acc.byteIdx < e.byteIdx := by
        have : acc.byteIdx ≠ e.byteIdx := fun h => hEq (by cases acc; cases e; simp_all)
        omega
      by_cases hInC : e.byteIdx - acc.byteIdx < (String.utf8EncodeChar c).length
      · have hNeLen : (e.byteIdx - acc.byteIdx ==
            (String.utf8EncodeChar c).length + (cs.flatMap String.utf8EncodeChar).length) = false :=
          beq_false_of_ne (by omega)
        have hNotBnd : wasmIsBoundary (String.utf8EncodeChar c ++ cs.flatMap String.utf8EncodeChar)
            (e.byteIdx - acc.byteIdx) = false := by
          unfold wasmIsBoundary
          rw [List.length_append, hNeLen]
          simp only [Bool.false_eq_true, ↓reduceIte, show e.byteIdx - acc.byteIdx <
              (String.utf8EncodeChar c).length + (cs.flatMap String.utf8EncodeChar).length by omega,
            getD_append_left _ _ _ _ hInC]
          rw [(hCCont (e.byteIdx - acc.byteIdx) (by omega) hInC).2.2.1]; decide
        have hAll : String.Pos.Raw.extract.go₂ cs (acc + c) e = cs := by
          have hGt : e.byteIdx < (acc + c).byteIdx := by rw [pos_add_char_byteIdx]; omega
          clear ih hNotBnd hNeLen hInC hAccLt hEq hLe
          generalize (acc + c) = cur at hGt ⊢
          induction cs generalizing cur with
          | nil => exact String.Pos.Raw.extract.go₂.eq_1 cur e
          | cons d ds ihd =>
            rw [String.Pos.Raw.extract.go₂.eq_2, ite_eq_right (by intro h; subst h; omega),
              ihd (cur + d) (by rw [pos_add_char_byteIdx]; omega)]
        rw [hAll]
        simp [hNotBnd]
      · have hGe : (String.utf8EncodeChar c).length ≤ e.byteIdx - acc.byteIdx := by omega
        have hSub : e.byteIdx - (acc + c).byteIdx = e.byteIdx - acc.byteIdx - (String.utf8EncodeChar c).length := by
          rw [pos_add_char_byteIdx]; omega
        have hStep := ih (acc + c) (by rw [pos_add_char_byteIdx]; omega)
        rw [hSub] at hStep
        rw [← hStep]
        dsimp only
        rw [wasmIsBoundary_shift _ _ _ hGe, List.length_append]
        by_cases hCond : e.byteIdx - acc.byteIdx - (String.utf8EncodeChar c).length ≤
            (cs.flatMap String.utf8EncodeChar).length ∧
            wasmIsBoundary (cs.flatMap String.utf8EncodeChar)
              (e.byteIdx - acc.byteIdx - (String.utf8EncodeChar c).length) = true
        · have hCond1 : e.byteIdx - acc.byteIdx ≤
              (String.utf8EncodeChar c).length + (cs.flatMap String.utf8EncodeChar).length ∧
              wasmIsBoundary (cs.flatMap String.utf8EncodeChar)
                (e.byteIdx - acc.byteIdx - (String.utf8EncodeChar c).length) = true :=
            ⟨by omega, hCond.2⟩
          simp only [Bool.and_eq_true, decide_eq_true_eq, hCond, hCond1, and_self, ↓reduceIte]
          rw [List.take_append, List.take_of_length_le hGe]
        · have hNot1 : ¬ (e.byteIdx - acc.byteIdx ≤
              (String.utf8EncodeChar c).length + (cs.flatMap String.utf8EncodeChar).length ∧
              wasmIsBoundary (cs.flatMap String.utf8EncodeChar)
                (e.byteIdx - acc.byteIdx - (String.utf8EncodeChar c).length) = true) := by
            intro ⟨h1, h2⟩; exact hCond ⟨by omega, h2⟩
          simp only [Bool.and_eq_true, decide_eq_true_eq, hCond, hNot1, ↓reduceIte]
          rw [← List.length_append, List.take_length, List.take_length]

private theorem wasmExtract_go1 (cs : List Char) (acc b e : String.Pos.Raw)
    (hAccB : acc.byteIdx ≤ b.byteIdx) (hBE : b.byteIdx < e.byteIdx) :
    wasmRawExtract (cs.flatMap String.utf8EncodeChar) (b.byteIdx - acc.byteIdx) (e.byteIdx - acc.byteIdx) =
      (String.Pos.Raw.extract.go₁ cs acc b e).flatMap String.utf8EncodeChar := by
  induction cs generalizing acc with
  | nil =>
    rw [List.flatMap_nil, String.Pos.Raw.extract.go₁.eq_1, List.flatMap_nil]
    simp [wasmRawExtract]
  | cons c cs ih =>
    rw [List.flatMap_cons, String.Pos.Raw.extract.go₁.eq_2]
    obtain ⟨hCLen, hCPos, _, hCFirst, _, hCCont, _⟩ := utf8EncodeChar_props c
    by_cases hEq : acc = b
    · subst hEq
      rw [ite_eq_left rfl]
      have hBnd0 : wasmIsBoundary (String.utf8EncodeChar c ++ cs.flatMap String.utf8EncodeChar) 0 = true := by
        rw [← List.flatMap_cons]; exact wasmIsBoundary_flatMap_zero (c :: cs)
      have hLt0 : 0 < (String.utf8EncodeChar c ++ cs.flatMap String.utf8EncodeChar).length := by
        rw [List.length_append]; omega
      have hGo2 := wasmExtract_go2 (c :: cs) acc e (by omega)
      rw [List.flatMap_cons] at hGo2
      simp only [wasmRawExtract, Nat.sub_self, List.drop_zero, Nat.sub_zero,
        Bool.and_eq_true, decide_eq_true_eq, hBnd0, hLt0, show 0 < e.byteIdx - acc.byteIdx by omega,
        and_self, ↓reduceIte]
      simpa using hGo2
    · rw [ite_eq_right hEq]
      have hAccLt : acc.byteIdx < b.byteIdx := by
        have : acc.byteIdx ≠ b.byteIdx := fun h => hEq (by cases acc; cases b; simp_all)
        omega
      by_cases hInC : b.byteIdx - acc.byteIdx < (String.utf8EncodeChar c).length
      · have hNeLen : (b.byteIdx - acc.byteIdx ==
            (String.utf8EncodeChar c).length + (cs.flatMap String.utf8EncodeChar).length) = false :=
          beq_false_of_ne (by omega)
        have hNotBnd : wasmIsBoundary (String.utf8EncodeChar c ++ cs.flatMap String.utf8EncodeChar)
            (b.byteIdx - acc.byteIdx) = false := by
          unfold wasmIsBoundary
          rw [List.length_append, hNeLen]
          simp only [Bool.false_eq_true, ↓reduceIte, show b.byteIdx - acc.byteIdx <
              (String.utf8EncodeChar c).length + (cs.flatMap String.utf8EncodeChar).length by omega,
            getD_append_left _ _ _ _ hInC]
          have hCont := (hCCont (b.byteIdx - acc.byteIdx) (by omega) hInC).2.2.1
          rw [hCont]; decide
        have hEmpty : String.Pos.Raw.extract.go₁ cs (acc + c) b e = [] := by
          have hGt : b.byteIdx < (acc + c).byteIdx := by rw [pos_add_char_byteIdx]; omega
          clear ih hNotBnd hNeLen hInC hAccLt hEq hAccB hBE
          generalize (acc + c) = cur at hGt ⊢
          induction cs generalizing cur with
          | nil => exact String.Pos.Raw.extract.go₁.eq_1 cur b e
          | cons d ds ihd =>
            rw [String.Pos.Raw.extract.go₁.eq_2, ite_eq_right (by intro h; subst h; omega)]
            exact ihd (cur + d) (by rw [pos_add_char_byteIdx]; omega)
        rw [hEmpty, List.flatMap_nil]
        simp [wasmRawExtract, hNotBnd]
      · have hGeB : (String.utf8EncodeChar c).length ≤ b.byteIdx - acc.byteIdx := by omega
        have hGeE : (String.utf8EncodeChar c).length ≤ e.byteIdx - acc.byteIdx := by omega
        have hSubB : b.byteIdx - (acc + c).byteIdx = b.byteIdx - acc.byteIdx - (String.utf8EncodeChar c).length := by
          rw [pos_add_char_byteIdx]; omega
        have hSubE : e.byteIdx - (acc + c).byteIdx = e.byteIdx - acc.byteIdx - (String.utf8EncodeChar c).length := by
          rw [pos_add_char_byteIdx]; omega
        have hStep := ih (acc + c) (by rw [pos_add_char_byteIdx]; omega)
        rw [hSubB, hSubE] at hStep
        rw [← hStep]
        unfold wasmRawExtract
        rw [List.length_append, wasmIsBoundary_shift _ _ _ hGeB, wasmIsBoundary_shift _ _ _ hGeE,
          List.drop_append, List.drop_of_length_le hGeB, List.nil_append]
        by_cases hGuard : b.byteIdx - acc.byteIdx - (String.utf8EncodeChar c).length <
            e.byteIdx - acc.byteIdx - (String.utf8EncodeChar c).length ∧
            b.byteIdx - acc.byteIdx - (String.utf8EncodeChar c).length <
            (cs.flatMap String.utf8EncodeChar).length ∧
            wasmIsBoundary (cs.flatMap String.utf8EncodeChar)
              (b.byteIdx - acc.byteIdx - (String.utf8EncodeChar c).length) = true
        · have hG : (decide (b.byteIdx - acc.byteIdx - (String.utf8EncodeChar c).length <
              e.byteIdx - acc.byteIdx - (String.utf8EncodeChar c).length) &&
              decide (b.byteIdx - acc.byteIdx - (String.utf8EncodeChar c).length <
                (cs.flatMap String.utf8EncodeChar).length) &&
              wasmIsBoundary (cs.flatMap String.utf8EncodeChar)
                (b.byteIdx - acc.byteIdx - (String.utf8EncodeChar c).length)) = true := by
            simp only [Bool.and_eq_true, decide_eq_true_eq]
            exact ⟨⟨hGuard.1, hGuard.2.1⟩, hGuard.2.2⟩
          have hG1 : (decide (b.byteIdx - acc.byteIdx < e.byteIdx - acc.byteIdx) &&
              decide (b.byteIdx - acc.byteIdx <
                (String.utf8EncodeChar c).length + (cs.flatMap String.utf8EncodeChar).length) &&
              wasmIsBoundary (cs.flatMap String.utf8EncodeChar)
                (b.byteIdx - acc.byteIdx - (String.utf8EncodeChar c).length)) = true := by
            simp only [Bool.and_eq_true, decide_eq_true_eq]
            exact ⟨⟨by omega, by omega⟩, hGuard.2.2⟩
          rw [hG, hG1]
          simp only [↓reduceIte]
          by_cases hEnd : e.byteIdx - acc.byteIdx - (String.utf8EncodeChar c).length ≤
              (cs.flatMap String.utf8EncodeChar).length ∧
              wasmIsBoundary (cs.flatMap String.utf8EncodeChar)
                (e.byteIdx - acc.byteIdx - (String.utf8EncodeChar c).length) = true
          · have hE : (decide (e.byteIdx - acc.byteIdx - (String.utf8EncodeChar c).length ≤
                (cs.flatMap String.utf8EncodeChar).length) &&
                wasmIsBoundary (cs.flatMap String.utf8EncodeChar)
                  (e.byteIdx - acc.byteIdx - (String.utf8EncodeChar c).length)) = true := by
              simp only [Bool.and_eq_true, decide_eq_true_eq]; exact hEnd
            have hE1 : (decide (e.byteIdx - acc.byteIdx ≤
                (String.utf8EncodeChar c).length + (cs.flatMap String.utf8EncodeChar).length) &&
                wasmIsBoundary (cs.flatMap String.utf8EncodeChar)
                  (e.byteIdx - acc.byteIdx - (String.utf8EncodeChar c).length)) = true := by
              simp only [Bool.and_eq_true, decide_eq_true_eq]; exact ⟨by omega, hEnd.2⟩
            rw [hE, hE1]
            simp only [↓reduceIte]
            congr 1; omega
          · have hE : (decide (e.byteIdx - acc.byteIdx - (String.utf8EncodeChar c).length ≤
                (cs.flatMap String.utf8EncodeChar).length) &&
                wasmIsBoundary (cs.flatMap String.utf8EncodeChar)
                  (e.byteIdx - acc.byteIdx - (String.utf8EncodeChar c).length)) = false := by
              rw [Bool.eq_false_iff]; intro h
              simp only [Bool.and_eq_true, decide_eq_true_eq] at h; exact hEnd h
            have hE1 : (decide (e.byteIdx - acc.byteIdx ≤
                (String.utf8EncodeChar c).length + (cs.flatMap String.utf8EncodeChar).length) &&
                wasmIsBoundary (cs.flatMap String.utf8EncodeChar)
                  (e.byteIdx - acc.byteIdx - (String.utf8EncodeChar c).length)) = false := by
              rw [Bool.eq_false_iff]; intro h
              simp only [Bool.and_eq_true, decide_eq_true_eq] at h; exact hEnd ⟨by omega, h.2⟩
            rw [hE, hE1]
            simp only [Bool.false_eq_true, ↓reduceIte]
            congr 1; omega
        · have hG : (decide (b.byteIdx - acc.byteIdx - (String.utf8EncodeChar c).length <
              e.byteIdx - acc.byteIdx - (String.utf8EncodeChar c).length) &&
              decide (b.byteIdx - acc.byteIdx - (String.utf8EncodeChar c).length <
                (cs.flatMap String.utf8EncodeChar).length) &&
              wasmIsBoundary (cs.flatMap String.utf8EncodeChar)
                (b.byteIdx - acc.byteIdx - (String.utf8EncodeChar c).length)) = false := by
            rw [Bool.eq_false_iff]; intro h
            simp only [Bool.and_eq_true, decide_eq_true_eq] at h
            exact hGuard ⟨h.1.1, h.1.2, h.2⟩
          have hG1 : (decide (b.byteIdx - acc.byteIdx < e.byteIdx - acc.byteIdx) &&
              decide (b.byteIdx - acc.byteIdx <
                (String.utf8EncodeChar c).length + (cs.flatMap String.utf8EncodeChar).length) &&
              wasmIsBoundary (cs.flatMap String.utf8EncodeChar)
                (b.byteIdx - acc.byteIdx - (String.utf8EncodeChar c).length)) = false := by
            rw [Bool.eq_false_iff]; intro h
            simp only [Bool.and_eq_true, decide_eq_true_eq] at h
            exact hGuard ⟨by omega, by omega, h.2⟩
          rw [hG, hG1]
          simp only [Bool.false_eq_true, ↓reduceIte]

/-- 5. `wasmRawExtract` agrees identically with `stringUtf8Bytes (String.Pos.Raw.extract s b e)`. -/
theorem wasmRawExtract_eq_extract (s : String) (b e : String.Pos.Raw) :
    wasmRawExtract (stringUtf8Bytes s) b.byteIdx e.byteIdx =
      stringUtf8Bytes (String.Pos.Raw.extract s b e) := by
  rw [stringUtf8Bytes_eq_flatMap, stringUtf8Bytes_eq_flatMap]
  unfold String.Pos.Raw.extract
  by_cases hGe : b.byteIdx ≥ e.byteIdx
  · simp only [hGe, ↓reduceIte]
    have hNotLt : ¬ b.byteIdx < e.byteIdx := by omega
    simp [wasmRawExtract, hNotLt]
  · simp only [hGe, ↓reduceIte, String.toList_ofList]
    have h := wasmExtract_go1 s.toList 0 b e (Nat.zero_le _) (by omega)
    simpa using h

/-! ## Section 1b: Kernel-free evaluation of `String.replace "." "_"` on ASCII names -/

section AsciiReplace

private theorem ascii_encode_char (c : Char) (h : c.toNat < 128) :
    String.utf8EncodeChar c = [UInt8.ofNat c.toNat] := by
  unfold String.utf8EncodeChar
  have hle : c.toNat ≤ 127 := by omega
  change (if c.toNat ≤ 127 then [UInt8.ofNat c.toNat] else _) = [UInt8.ofNat c.toNat]
  exact ite_eq_left hle

private theorem ascii_flatMap_eq (cs : List Char) (h : ∀ c ∈ cs, c.toNat < 128) :
    cs.flatMap String.utf8EncodeChar = cs.map (fun c => UInt8.ofNat c.toNat) := by
  induction cs with
  | nil => rfl
  | cons c cs ih =>
    rw [List.flatMap_cons, List.map_cons, ascii_encode_char c (h c (by simp)),
      List.singleton_append, ih (fun d hd => h d (by simp [hd]))]

private theorem ascii_bytes (s : String) (h : ∀ c ∈ s.toList, c.toNat < 128) :
    s.toByteArray.data.toList = s.toList.map (fun c => UInt8.ofNat c.toNat) := by
  have h1 : s.toByteArray = s.toList.utf8Encode := by
    have h2 := String.toByteArray_ofList (l := s.toList)
    rwa [String.ofList_toList] at h2
  rw [h1]
  exact ascii_flatMap_eq s.toList h

private theorem ascii_utf8ByteSize (s : String) (h : ∀ c ∈ s.toList, c.toNat < 128) :
    s.utf8ByteSize = s.toList.length := by
  have hb := congrArg List.length (ascii_bytes s h)
  change s.toByteArray.data.size = s.toList.length
  simpa using hb

private theorem ascii_getUTF8Byte (s : String) (h : ∀ c ∈ s.toList, c.toNat < 128)
    (k : Nat) (hk : k < s.toList.length) (hk' : (⟨k⟩ : String.Pos.Raw) < s.rawEndPos) :
    s.getUTF8Byte ⟨k⟩ hk' = UInt8.ofNat s.toList[k].toNat := by
  have hb := congrArg (·[k]?) (ascii_bytes s h)
  have hSz : k < s.toByteArray.data.size := hk'
  have hL : s.toByteArray.data.toList[k]? = some (s.getUTF8Byte ⟨k⟩ hk') := by
    change s.toByteArray.data.toList[k]? = some s.toByteArray.data[k]
    rw [List.getElem?_eq_getElem (by simpa using hSz)]
    rfl
  rw [hL, List.getElem?_map, List.getElem?_eq_getElem hk] at hb
  exact Option.some.inj hb

private theorem ascii_isValid (s : String) (h : ∀ c ∈ s.toList, c.toNat < 128)
    (k : Nat) (hk : k ≤ s.utf8ByteSize) : String.Pos.Raw.IsValid s ⟨k⟩ := by
  rw [← String.Pos.Raw.isValid_eq_true_iff]
  unfold String.Pos.Raw.isValid
  by_cases hlt : (⟨k⟩ : String.Pos.Raw) < s.rawEndPos
  · rw [dite_eq_left hlt]
    have hlen := ascii_utf8ByteSize s h
    have hkl : k < s.toList.length := by
      have : k < s.utf8ByteSize := hlt; omega
    rw [ascii_getUTF8Byte s h k hkl hlt]
    have hlt128 : s.toList[k].toNat < 128 := h _ (List.getElem_mem hkl)
    have hfirst : (UInt8.ofNat s.toList[k].toNat).IsUTF8FirstByte := by
      have : ∀ n : Nat, n < 128 → (UInt8.ofNat n).IsUTF8FirstByte := by decide
      exact this _ hlt128
    simp [hfirst]
  · rw [dite_eq_right hlt]
    have hEq : (⟨k⟩ : String.Pos.Raw) = s.rawEndPos := by
      have h1 : ¬ (k < s.utf8ByteSize) := hlt
      have h2 : k = s.utf8ByteSize := by omega
      cases hEnd : s.rawEndPos with | mk m =>
      have : m = s.utf8ByteSize := by
        have := congrArg String.Pos.Raw.byteIdx hEnd; simpa using this.symm
      congr; omega
    simp [hEq]

private theorem ascii_slice_one_copy (s : String) (h : ∀ c ∈ s.toList, c.toNat < 128)
    (k : Nat) (hk : k < s.toList.length)
    (h1 : (⟨k⟩ : String.Pos.Raw).IsValidForSlice s.toSlice)
    (h2 : (⟨k + 1⟩ : String.Pos.Raw).IsValidForSlice s.toSlice) :
    (s.toSlice.slice! (s.toSlice.pos ⟨k⟩ h1) (s.toSlice.pos ⟨k + 1⟩ h2)).copy =
      String.ofList [s.toList[k]] := by
  have hLe : s.toSlice.pos ⟨k⟩ h1 ≤ s.toSlice.pos ⟨k + 1⟩ h2 := by
    change k ≤ k + 1; omega
  rw [String.Slice.slice!, dite_eq_left hLe]
  apply String.toByteArray_inj.mp
  rw [String.Slice.toByteArray_copy]
  have hLen := ascii_utf8ByteSize s h
  have hS : s.toByteArray.size = s.toList.length := hLen
  have hRhs : (String.ofList [s.toList[k]]).toByteArray = ByteArray.mk #[UInt8.ofNat s.toList[k].toNat] := by
    rw [String.toByteArray_ofList]
    have hf := ascii_flatMap_eq [s.toList[k]] (fun d hd => by simp at hd; subst hd; exact h _ (List.getElem_mem hk))
    apply ByteArray.ext
    apply Array.ext_iff.mpr
    simp [List.utf8Encode, hf]
  rw [hRhs]
  simp only [String.Slice.slice, String.Slice.pos, String.Slice.Pos.str, String.toSlice,
    String.Pos.Raw.offsetBy, String.offset_startPos, String.Pos.Raw.byteIdx_zero, Nat.zero_add]
  apply ByteArray.ext
  apply Array.ext_iff.mpr
  change (s.toByteArray.extract k (k + 1)).size = 1 ∧ _
  refine ⟨by rw [ByteArray.size_extract]; omega, ?_⟩
  intro i hi1 hi2
  have hi0 : i = 0 := by simp at hi2; omega
  subst hi0
  change (s.toByteArray.extract k (k + 1))[0]'(by rw [ByteArray.size_extract]; omega) = UInt8.ofNat s.toList[k].toNat
  rw [ByteArray.getElem_extract]
  have hlt' : (⟨k⟩ : String.Pos.Raw) < s.rawEndPos := by change k < s.utf8ByteSize; omega
  have hgb := ascii_getUTF8Byte s h k hk hlt'
  simpa [String.getUTF8Byte] using hgb

theorem replace_dot_ascii (s : String) (hAscii : ∀ c ∈ s.toList, c.toNat < 128) :
    s.replace "." "_" = String.ofList (s.toList.map fun c => if c == '.' then '_' else c) := by
  have hLen := ascii_utf8ByteSize s hAscii
  simp only [String.replace, String.Slice.replace,
    String.Slice.Pattern.ToForwardSearcher.toSearcher,
    String.Slice.Pattern.ForwardSliceSearcher.iter]
  rw [dite_eq_right (by decide)]
  suffices ∀ rem (acc : String) (k : Nat) (pos p : String.Pos.Raw)
      (hp : p < ".".toSlice.rawEndPos), k ≤ s.utf8ByteSize → rem = s.utf8ByteSize - k →
      pos = ⟨k⟩ → p = 0 →
      Std.Iter.fold
        (fun (x : String) (x_1 : String.Slice.Pattern.SearchStep s.toSlice) =>
          match x, x_1 with
          | sofar, .matched _ _ => sofar ++ String.ToSlice.toSlice "_"
          | sofar, .rejected start stop => sofar ++ s.toSlice.slice! start stop)
        acc
        { internalState := String.Slice.Pattern.ForwardSliceSearcher.proper
            ".".toSlice (String.Slice.Pattern.ForwardSliceSearcher.buildTable ".".toSlice) rfl
            pos p hp }
      = acc ++ String.ofList ((s.toList.drop k).map fun c => if c == '.' then '_' else c) by
    have h0 := this s.utf8ByteSize "" 0 s.toSlice.startPos.offset ".".toSlice.startPos.offset
      (by decide) (Nat.zero_le _) (by omega) rfl rfl
    rw [List.drop_zero, String.empty_append] at h0
    convert h0 using 1
    congr 1
    funext x y
    cases y <;> rfl
  intro rem
  induction rem with
  | zero =>
    intro acc k pos p hp hK hk hpos hp0
    subst hpos; subst hp0
    rw [Std.Iter.fold_eq_match_step]
    have hkEq : k = s.utf8ByteSize := by omega
    subst hkEq
    have hDrop : s.toList.drop s.utf8ByteSize = [] := by rw [hLen, List.drop_length]
    rw [hDrop]
    simp only [List.map_nil, String.ofList_nil, String.append_empty]
    have hCond : ¬ ((((String.Pos.Raw.mk s.utf8ByteSize).unoffsetBy 0).increaseBy ".".toSlice.utf8ByteSize) ≤ s.toSlice.rawEndPos) := by
      change ¬ (s.utf8ByteSize + 1 ≤ s.utf8ByteSize); omega
    have hCond2 : ¬ (((String.Pos.Raw.mk s.utf8ByteSize).unoffsetBy 0) < s.toSlice.rawEndPos) := by
      change ¬ (s.utf8ByteSize < s.utf8ByteSize); omega
    simp only [Std.Iter.step, Std.Iter.toIterM, Std.IterM.step, Std.Iterator.step]
    rw [dite_eq_right hCond, ite_eq_right hCond2]
    simp only [pure, Id.run, Std.Shrink.inflate_deflate, Std.IterM.Step.toPure, Std.IterStep.mapIterator]
  | succ rem ih =>
    intro acc k pos p hp hK hk hpos hp0
    subst hpos; subst hp0
    by_cases hLt : k < s.utf8ByteSize
    · rw [Std.Iter.fold_eq_match_step]
      have hkl : k < s.toList.length := by omega
      have hCond : (((String.Pos.Raw.mk k).unoffsetBy 0).increaseBy ".".toSlice.utf8ByteSize) ≤ s.toSlice.rawEndPos := by
        change k + 1 ≤ s.utf8ByteSize; omega
      have hLtRaw : (⟨k⟩ : String.Pos.Raw) < s.rawEndPos := hLt
      have hByte : s.toSlice.getUTF8Byte ⟨k⟩ hLt = UInt8.ofNat s.toList[k].toNat := by
        have hgb := ascii_getUTF8Byte s hAscii k hkl hLtRaw
        simpa [String.Slice.getUTF8Byte, String.getUTF8Byte, String.toSlice] using hgb
      have hPatByte : ".".toSlice.getUTF8Byte 0 (by decide) = UInt8.ofNat '.'.toNat := rfl
      have hCharLt : s.toList[k].toNat < 128 := hAscii _ (List.getElem_mem hkl)
      have hDropCons : s.toList.drop k = s.toList[k] :: s.toList.drop (k + 1) :=
        List.drop_eq_getElem_cons hkl
      simp only [Std.Iter.step, Std.Iter.toIterM, Std.IterM.step, Std.Iterator.step]
      rw [dite_eq_left hCond]
      by_cases hDot : s.toList[k] = '.'
      · have hByteEq : s.toSlice.getUTF8Byte ⟨k⟩ hLt = ".".toSlice.getUTF8Byte 0 (by decide) := by
          rw [hByte, hPatByte, hDot]
        rw [ite_eq_left hByteEq]
        have hEndPat : (0 : String.Pos.Raw).inc = ".".toSlice.rawEndPos := rfl
        rw [dite_eq_left hEndPat]
        simp only [pure, Id.run, Std.Shrink.inflate_deflate, Std.IterM.Step.toPure,
          Std.IterStep.mapIterator, Std.IterM.toIter, String.Pos.Raw.inc]
        have hNext := ih (acc ++ String.ToSlice.toSlice "_") (k + 1) ⟨k + 1⟩ 0 (by decide) (by omega) (by omega) rfl rfl
        rw [hNext, hDropCons, List.map_cons, hDot]
        have hStr : acc ++ String.ToSlice.toSlice "_" = acc ++ "_" := rfl
        rw [hStr, String.append_assoc]
        congr 1
      · have hByteNe : s.toSlice.getUTF8Byte ⟨k⟩ hLt ≠ ".".toSlice.getUTF8Byte 0 (by decide) := by
          rw [hByte, hPatByte]
          intro heq
          apply hDot
          have h1 := congrArg UInt8.toNat heq
          have h2 : (UInt8.ofNat s.toList[k].toNat).toNat = s.toList[k].toNat :=
            UInt8.toNat_ofNat_of_lt (by unfold UInt8.size; omega)
          have h3 : (UInt8.ofNat '.'.toNat).toNat = '.'.toNat := by decide
          rw [h2, h3] at h1
          exact Char.ext (UInt32.toNat_inj.mp h1)
        rw [ite_eq_right hByteNe]
        simp only [↓reduceDIte, pure, Id.run, Std.Shrink.inflate_deflate, Std.IterM.Step.toPure,
          Std.IterStep.mapIterator, Std.IterM.toIter]
        have hv1 : (⟨k⟩ : String.Pos.Raw).IsValidForSlice s.toSlice :=
          (String.Pos.Raw.isValidForSlice_toSlice_iff).mpr (ascii_isValid s hAscii k (by omega))
        have hv2 : (⟨k + 1⟩ : String.Pos.Raw).IsValidForSlice s.toSlice :=
          (String.Pos.Raw.isValidForSlice_toSlice_iff).mpr (ascii_isValid s hAscii (k + 1) (by omega))
        have hPosGT : s.toSlice.posGT ⟨k⟩ hLt = s.toSlice.pos ⟨k + 1⟩ hv2 := by
          unfold String.Slice.posGT
          exact String.Slice.posGE_eq_pos hv2
        have hPosBang : s.toSlice.pos! ⟨k⟩ = s.toSlice.pos ⟨k⟩ hv1 := by
          unfold String.Slice.pos!
          have hv1b : (⟨k⟩ : String.Pos.Raw).isValidForSlice s.toSlice = true := by
            rw [String.Pos.Raw.isValidForSlice_eq_true_iff]; exact hv1
          rw [dite_eq_left hv1b]
        rw [hPosGT, hPosBang]
        have hOff : (s.toSlice.pos ⟨k + 1⟩ hv2).offset = ⟨k + 1⟩ := rfl
        rw [hOff]
        have hNext := ih (acc ++ s.toSlice.slice! (s.toSlice.pos ⟨k⟩ hv1) (s.toSlice.pos ⟨k + 1⟩ hv2))
          (k + 1) ⟨k + 1⟩ 0 (by decide) (by omega) (by omega) rfl rfl
        rw [hNext, hDropCons, List.map_cons]
        have hBeqFalse : (s.toList[k] == '.') = false := beq_false_of_ne hDot
        rw [hBeqFalse]
        simp only [Bool.false_eq_true, ↓reduceIte]
        have hApp : acc ++ s.toSlice.slice! (s.toSlice.pos ⟨k⟩ hv1) (s.toSlice.pos ⟨k + 1⟩ hv2) =
            acc ++ (s.toSlice.slice! (s.toSlice.pos ⟨k⟩ hv1) (s.toSlice.pos ⟨k + 1⟩ hv2)).copy := rfl
        rw [hApp, ascii_slice_one_copy s hAscii k hkl hv1 hv2, String.append_assoc]
        congr 1
        rw [← String.ofList_append]; rfl
    · exact ih acc k ⟨k⟩ 0 hp hK (by omega) rfl rfl

open private Lean.Name.needsNoEscape Lean.Name.toStringWithSep.maybeEscape
  from Init.Data.ToString.Name

private theorem maybeEscape_eq_self (escape : Bool) (s : String)
    (hPos : s.utf8ByteSize > 0)
    (hFirst : Lean.isIdFirst s.front = true)
    (hRest : ((s.toRawSubstring.drop 1).toSlice?.get!.copy.toList.all Lean.isIdRest) = true) :
    Lean.Name.toStringWithSep.maybeEscape escape s false = s := by
  cases escape
  · rfl
  · simp only [Lean.Name.toStringWithSep.maybeEscape, Lean.Name.escapePart, ↓reduceIte,
      hPos, ↓reduceDIte, Bool.not_false, Bool.true_and]
    have hNoEsc : Lean.Name.needsNoEscape s hPos = true := by
      unfold Lean.Name.needsNoEscape
      rw [hFirst, Substring.Raw.all, String.Slice.all_bool_eq, hRest, Bool.and_self, Bool.or_true]
    rw [hNoEsc]; rfl

private theorem name_toStringWithSep_step (p : Name) (s ps : String) (hp : p ≠ .anonymous)
    (hpt : ∀ esc, Name.toStringWithSep "." esc p (fun _ => false) = ps)
    (hPos : s.utf8ByteSize > 0) (hF : Lean.isIdFirst s.front = true)
    (hR : ((s.toRawSubstring.drop 1).toSlice?.get!.copy.toList.all Lean.isIdRest) = true) :
    ∀ esc, Name.toStringWithSep "." esc (p.str s) (fun _ => false) = ps ++ "." ++ s := by
  intro esc
  rw [Name.toStringWithSep.eq_4 _ _ _ _ _ hp]
  simp only [hpt esc, maybeEscape_eq_self esc s hPos hF hR, Bool.and_false,
    Bool.false_eq_true, ↓reduceIte]

private theorem name_toString_2 (a b : String)
    (haP : a.utf8ByteSize > 0) (haF : Lean.isIdFirst a.front = true)
    (haR : ((a.toRawSubstring.drop 1).toSlice?.get!.copy.toList.all Lean.isIdRest) = true)
    (hbP : b.utf8ByteSize > 0) (hbF : Lean.isIdFirst b.front = true)
    (hbR : ((b.toRawSubstring.drop 1).toSlice?.get!.copy.toList.all Lean.isIdRest) = true) :
    (Name.str (Name.str .anonymous a) b).toString = a ++ "." ++ b := by
  have h1 : ∀ esc, Name.toStringWithSep "." esc (Name.str .anonymous a) (fun _ => false) = a :=
    fun esc => by rw [Name.toStringWithSep.eq_2]; exact maybeEscape_eq_self esc a haP haF haR
  exact name_toStringWithSep_step _ b a (by intro h; cases h) h1 hbP hbF hbR _

private theorem name_toString_3 (a b c : String)
    (haP : a.utf8ByteSize > 0) (haF : Lean.isIdFirst a.front = true)
    (haR : ((a.toRawSubstring.drop 1).toSlice?.get!.copy.toList.all Lean.isIdRest) = true)
    (hbP : b.utf8ByteSize > 0) (hbF : Lean.isIdFirst b.front = true)
    (hbR : ((b.toRawSubstring.drop 1).toSlice?.get!.copy.toList.all Lean.isIdRest) = true)
    (hcP : c.utf8ByteSize > 0) (hcF : Lean.isIdFirst c.front = true)
    (hcR : ((c.toRawSubstring.drop 1).toSlice?.get!.copy.toList.all Lean.isIdRest) = true) :
    (Name.str (Name.str (Name.str .anonymous a) b) c).toString = a ++ "." ++ b ++ "." ++ c := by
  have h1 : ∀ esc, Name.toStringWithSep "." esc (Name.str .anonymous a) (fun _ => false) = a :=
    fun esc => by rw [Name.toStringWithSep.eq_2]; exact maybeEscape_eq_self esc a haP haF haR
  have h2 := name_toStringWithSep_step _ b a (by intro h; cases h) h1 hbP hbF hbR
  exact name_toStringWithSep_step _ c (a ++ "." ++ b) (by intro h; cases h) h2 hcP hcF hcR _

private theorem name_toString_4 (a b c d : String)
    (haP : a.utf8ByteSize > 0) (haF : Lean.isIdFirst a.front = true)
    (haR : ((a.toRawSubstring.drop 1).toSlice?.get!.copy.toList.all Lean.isIdRest) = true)
    (hbP : b.utf8ByteSize > 0) (hbF : Lean.isIdFirst b.front = true)
    (hbR : ((b.toRawSubstring.drop 1).toSlice?.get!.copy.toList.all Lean.isIdRest) = true)
    (hcP : c.utf8ByteSize > 0) (hcF : Lean.isIdFirst c.front = true)
    (hcR : ((c.toRawSubstring.drop 1).toSlice?.get!.copy.toList.all Lean.isIdRest) = true)
    (hdP : d.utf8ByteSize > 0) (hdF : Lean.isIdFirst d.front = true)
    (hdR : ((d.toRawSubstring.drop 1).toSlice?.get!.copy.toList.all Lean.isIdRest) = true) :
    (Name.str (Name.str (Name.str (Name.str .anonymous a) b) c) d).toString =
      a ++ "." ++ b ++ "." ++ c ++ "." ++ d := by
  have h1 : ∀ esc, Name.toStringWithSep "." esc (Name.str .anonymous a) (fun _ => false) = a :=
    fun esc => by rw [Name.toStringWithSep.eq_2]; exact maybeEscape_eq_self esc a haP haF haR
  have h2 := name_toStringWithSep_step _ b a (by intro h; cases h) h1 hbP hbF hbR
  have h3 := name_toStringWithSep_step _ c (a ++ "." ++ b) (by intro h; cases h) h2 hcP hcF hcR
  exact name_toStringWithSep_step _ d (a ++ "." ++ b ++ "." ++ c) (by intro h; cases h) h3 hdP hdF hdR _

private theorem ascii_of_all_lt128 (s : String) (h : s.toList.all (fun c => c.toNat < 128) = true) :
    ∀ c ∈ s.toList, c.toNat < 128 := by
  intro c hc
  have h1 := List.all_eq_true.mp h c hc
  exact of_decide_eq_true h1

private theorem extName_eq_of_cs (d : Name) (s res : String) (cs : List Char)
    (hd : d.toString = s) (hCs : s = String.ofList cs)
    (hAscii : cs.all (fun c => c.toNat < 128) = true)
    (hRes : "fir_ext_" ++ String.ofList (cs.map fun c => if c == '.' then '_' else c) = res) :
    ResidentNumeric.externalName d = Name.mkSimple res := by
  have hL : s.toList = cs := by rw [hCs, String.toList_ofList]
  have hA : ∀ c ∈ s.toList, c.toNat < 128 := by
    rw [hL]; intro c hc; exact of_decide_eq_true (List.all_eq_true.mp hAscii c hc)
  unfold ResidentNumeric.externalName
  rw [hd, replace_dot_ascii s hA, hL]
  change Name.mkSimple ("fir_ext_" ++ toString _) = Name.mkSimple res
  simp only [toString]
  rw [hRes]

private theorem char_ofNat_toNat_of_lt128 (b : UInt8) (hlt : b.toNat < 128) :
    (Char.ofNat b.toNat).toNat = b.toNat := by
  have hAll : ∀ n : Nat, n < 128 → (Char.ofNat n).toNat = n := by decide
  exact hAll b.toNat hlt

private theorem extName_from_bytes (d : Name) (s res : String)
    (hd : d.toString = s)
    (hBytes : s.toByteArray.data.toList.all (fun b => b.toNat < 128) = true)
    (hRes : "fir_ext_" ++ String.ofList
        ((s.toByteArray.data.toList.map fun b => Char.ofNat b.toNat).map fun c => if c == '.' then '_' else c) = res) :
    ResidentNumeric.externalName d = Name.mkSimple res := by
  have hCs : s = String.ofList (s.toByteArray.data.toList.map fun b => Char.ofNat b.toNat) := by
    apply String.toByteArray_inj.mp
    rw [String.toByteArray_ofList]
    have hA : ∀ c ∈ s.toByteArray.data.toList.map (fun b => Char.ofNat b.toNat), c.toNat < 128 := by
      intro c hc
      obtain ⟨b, hb, rfl⟩ := List.mem_map.mp hc
      have hlt : b.toNat < 128 := of_decide_eq_true (List.all_eq_true.mp hBytes b hb)
      rw [char_ofNat_toNat_of_lt128 b hlt]; exact hlt
    apply ByteArray.ext
    apply Array.toList_inj.mp
    have hf := ascii_flatMap_eq _ hA
    change s.toByteArray.data.toList = (List.flatMap String.utf8EncodeChar _)
    rw [hf, List.map_map]
    symm
    conv_rhs => rw [← List.map_id s.toByteArray.data.toList]
    refine List.map_congr_left fun b hb => ?_
    have hlt : b.toNat < 128 := of_decide_eq_true (List.all_eq_true.mp hBytes b hb)
    simp only [Function.comp_apply, id_eq, char_ofNat_toNat_of_lt128 b hlt, UInt8.ofNat_toNat]
  have hAll : (s.toByteArray.data.toList.map fun b => Char.ofNat b.toNat).all (fun c => c.toNat < 128) = true := by
    rw [List.all_eq_true]
    intro c hc
    obtain ⟨b, hb, rfl⟩ := List.mem_map.mp hc
    have hlt : b.toNat < 128 := of_decide_eq_true (List.all_eq_true.mp hBytes b hb)
    rw [char_ofNat_toNat_of_lt128 b hlt]; exact decide_eq_true hlt
  exact extName_eq_of_cs d s res _ hd hCs hAll hRes

theorem numericExternalNames_eq :
    ResidentNumeric.externalDeclarations.map ResidentNumeric.externalName = #[
      `fir_ext_Int_ofNat, `fir_ext_Int_decLt, `fir_ext_Int_natAbs, `fir_ext_Int_sub,
      `fir_ext_Nat_add, `fir_ext_Nat_decEq, `fir_ext_Nat_sub, `fir_ext_Int_add,
      `fir_ext_Nat_decLt, `fir_ext_Nat_decLe, `fir_ext_Int_negSucc, `fir_ext_Int_neg,
      `fir_ext_Int_decEq, `fir_ext_Int_decLe] := by
  have hMap : ∀ a b res,
      a.utf8ByteSize > 0 → Lean.isIdFirst a.front = true →
      ((a.toRawSubstring.drop 1).toSlice?.get!.copy.toList.all Lean.isIdRest) = true →
      b.utf8ByteSize > 0 → Lean.isIdFirst b.front = true →
      ((b.toRawSubstring.drop 1).toSlice?.get!.copy.toList.all Lean.isIdRest) = true →
      (a ++ "." ++ b).toByteArray.data.toList.all (fun x => x.toNat < 128) = true →
      "fir_ext_" ++ String.ofList
        (((a ++ "." ++ b).toByteArray.data.toList.map fun x => Char.ofNat x.toNat).map
          fun c => if c == '.' then '_' else c) = res →
      ResidentNumeric.externalName (Name.str (Name.str .anonymous a) b) = Name.mkSimple res := by
    intro a b res haP haF haR hbP hbF hbR hB hR
    exact extName_from_bytes _ _ res (name_toString_2 a b haP haF haR hbP hbF hbR) hB hR
  have hList : ResidentNumeric.externalDeclarations.map ResidentNumeric.externalName =
      Array.mk ([`Int.ofNat, `Int.decLt, `Int.natAbs, `Int.sub, `Nat.add, `Nat.decEq, `Nat.sub,
        `Int.add, `Nat.decLt, `Nat.decLe, `Int.negSucc, `Int.neg, `Int.decEq, `Int.decLe].map
        ResidentNumeric.externalName) := by
    simp [ResidentNumeric.externalDeclarations, ResidentNumeric.requiredExternalDeclarations,
      ResidentNumeric.additionalExternalDeclarations]
  rw [hList]
  congr 1
  simp only [List.map_cons, List.map_nil, List.cons.injEq, and_true]
  refine ⟨hMap "Int" "ofNat" _ (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide),
    hMap "Int" "decLt" _ (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide),
    hMap "Int" "natAbs" _ (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide),
    hMap "Int" "sub" _ (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide),
    hMap "Nat" "add" _ (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide),
    hMap "Nat" "decEq" _ (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide),
    hMap "Nat" "sub" _ (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide),
    hMap "Int" "add" _ (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide),
    hMap "Nat" "decLt" _ (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide),
    hMap "Nat" "decLe" _ (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide),
    hMap "Int" "negSucc" _ (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide),
    hMap "Int" "neg" _ (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide),
    hMap "Int" "decEq" _ (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide),
    hMap "Int" "decLe" _ (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)⟩

open private setBangFunctionFor from Fir.Wasm.Emit.ResidentArray
open Fir.Wasm.Emit.ResidentArray (getBangFunction)

theorem arrayBoundsNames_eq :
    ResidentArray.boundsFunctions.map (·.name) = #[
      `fir_ext_Array_get!InternalBorrowed, `fir_ext_Array_get!Internal, `fir_ext_Array_set!,
      `fir_ext_Array_get!InternalBorrowed, `fir_ext_Array_get!Internal, `fir_ext_Array_set!] := by
  have hArr : ∀ a b res,
      a.utf8ByteSize > 0 → Lean.isIdFirst a.front = true →
      ((a.toRawSubstring.drop 1).toSlice?.get!.copy.toList.all Lean.isIdRest) = true →
      b.utf8ByteSize > 0 → Lean.isIdFirst b.front = true →
      ((b.toRawSubstring.drop 1).toSlice?.get!.copy.toList.all Lean.isIdRest) = true →
      (a ++ "." ++ b).toByteArray.data.toList.all (fun x => x.toNat < 128) = true →
      "fir_ext_" ++ String.ofList
        (((a ++ "." ++ b).toByteArray.data.toList.map fun x => Char.ofNat x.toNat).map
          fun c => if c == '.' then '_' else c) = res →
      ResidentArray.externalName (Name.str (Name.str .anonymous a) b) = Name.mkSimple res := by
    intro a b res haP haF haR hbP hbF hbR hB hR
    exact extName_from_bytes (Name.str (Name.str .anonymous a) b) (a ++ "." ++ b) res
      (name_toString_2 a b haP haF haR hbP hbF hbR) hB hR
  have hNames : ResidentArray.boundsFunctions.map (·.name) = #[
      ResidentArray.externalName `Array.get!InternalBorrowed,
      ResidentArray.externalName `Array.get!Internal,
      ResidentArray.externalName `Array.set!,
      ResidentArray.externalName `Array.get!InternalBorrowed,
      ResidentArray.externalName `Array.get!Internal,
      ResidentArray.externalName `Array.set!] := by
    simp [ResidentArray.boundsFunctions, getBangFunction, setBangFunctionFor]
  rw [hNames]
  congr 1
  simp only [List.cons.injEq, and_true]
  exact ⟨hArr "Array" "get!InternalBorrowed" _ (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide),
    hArr "Array" "get!Internal" _ (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide),
    hArr "Array" "set!" _ (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide),
    hArr "Array" "get!InternalBorrowed" _ (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide),
    hArr "Array" "get!Internal" _ (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide),
    hArr "Array" "set!" _ (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)⟩

theorem stringExtName_decodeChar :
    ResidentString.externalName `String.decodeChar = `fir_ext_String_decodeChar :=
  extName_from_bytes _ _ _ (name_toString_2 "String" "decodeChar"
    (by decide) (by decide) (by decide) (by decide) (by decide) (by decide))
    (by decide) (by decide)

theorem stringExtName_rawGet :
    ResidentString.externalName `String.Pos.Raw.get = `fir_ext_String_Pos_Raw_get :=
  extName_from_bytes _ _ _ (name_toString_4 "String" "Pos" "Raw" "get"
    (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide) (by decide))
    (by decide) (by decide)

theorem stringExtName_rawIsValid :
    ResidentString.externalName `String.Pos.Raw.isValid = `fir_ext_String_Pos_Raw_isValid :=
  extName_from_bytes _ _ _ (name_toString_4 "String" "Pos" "Raw" "isValid"
    (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide) (by decide))
    (by decide) (by decide)

theorem stringExtName_internalNext :
    ResidentString.externalName `String.Internal.next = `fir_ext_String_Internal_next :=
  extName_from_bytes _ _ _ (name_toString_3 "String" "Internal" "next"
    (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide))
    (by decide) (by decide)

theorem stringExtName_rawNext :
    ResidentString.externalName `String.Pos.Raw.next = `fir_ext_String_Pos_Raw_next :=
  extName_from_bytes _ _ _ (name_toString_4 "String" "Pos" "Raw" "next"
    (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide) (by decide))
    (by decide) (by decide)

theorem stringExtName_rawPrev :
    ResidentString.externalName `String.Pos.Raw.prev = `fir_ext_String_Pos_Raw_prev :=
  extName_from_bytes _ _ _ (name_toString_4 "String" "Pos" "Raw" "prev"
    (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide) (by decide))
    (by decide) (by decide)

theorem stringExtName_internalExtract :
    ResidentString.externalName `String.Internal.extract = `fir_ext_String_Internal_extract :=
  extName_from_bytes _ _ _ (name_toString_3 "String" "Internal" "extract"
    (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide))
    (by decide) (by decide)

theorem stringExtName_rawExtract :
    ResidentString.externalName `String.Pos.Raw.extract = `fir_ext_String_Pos_Raw_extract :=
  extName_from_bytes _ _ _ (name_toString_4 "String" "Pos" "Raw" "extract"
    (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide) (by decide))
    (by decide) (by decide)

theorem byteArrayExtName_emptyWithCapacity :
    ResidentByteArray.externalName `ByteArray.emptyWithCapacity = `fir_ext_ByteArray_emptyWithCapacity :=
  extName_from_bytes _ _ _ (name_toString_2 "ByteArray" "emptyWithCapacity"
    (by decide) (by decide) (by decide) (by decide) (by decide) (by decide))
    (by decide) (by decide)

end AsciiReplace

/-! ## Section 2: Helper properties (`Still`, `Free`, `isHelper`, `Settled`, closed `Group`) -/

section HelperProperties

open Fir.Wasm.Emit.TailCall (containsDirectSelfTailCall instructionContainsDirectSelfTailCall)
open private extractAliasFunction from Fir.Wasm.Emit.ResidentString

mutual
private theorem noSelfTail_of_callsNe {f : Fir.Wasm.Function} :
    ∀ p : List Fir.Wasm.Instruction, Calls (fun n => n ≠ f.name) p →
      containsDirectSelfTailCall f p = false
  | p, h => by
    rw [containsDirectSelfTailCall.eq_def]
    split
    · next callee =>
      rw [Calls, CallsOne] at h
      exact beq_false_of_ne h.1
    · next callee _ _ =>
      rw [Calls, CallsOne] at h
      simp [beq_false_of_ne h.1]
    · next i rest _ _ =>
      rw [Calls] at h
      rw [noSelfTailOne_of_callsNe i h.1, noSelfTail_of_callsNe rest h.2]
      rfl
    · rfl
termination_by p => sizeOf p

private theorem noSelfTailOne_of_callsNe {f : Fir.Wasm.Function} :
    ∀ i : Fir.Wasm.Instruction, CallsOne (fun n => n ≠ f.name) i →
      instructionContainsDirectSelfTailCall f i = false
  | i, h => by
    cases i
    case block l b => rw [CallsOne] at h; exact noSelfTail_of_callsNe b h
    case loop l b => rw [CallsOne] at h; exact noSelfTail_of_callsNe b h
    case ifElse a b =>
      rw [CallsOne] at h
      simp only [instructionContainsDirectSelfTailCall]
      rw [noSelfTail_of_callsNe a h.1, noSelfTail_of_callsNe b h.2]; rfl
    all_goals simp only [instructionContainsDirectSelfTailCall]
termination_by i => sizeOf i
end

mutual
/-- Decidable check that an instruction list contains no `global.get` or `global.set`. -/
private def noGlobals : List Fir.Wasm.Instruction → Bool
  | [] => true
  | i :: rest => noGlobalsOne i && noGlobals rest

private def noGlobalsOne : Fir.Wasm.Instruction → Bool
  | .globalGet _ _ => false
  | .globalSet _ _ => false
  | .block _ b => noGlobals b
  | .loop _ b => noGlobals b
  | .ifElse a b => noGlobals a && noGlobals b
  | _ => true
end

mutual
private theorem still_of_noGlobals : ∀ p : List Fir.Wasm.Instruction, noGlobals p = true → Still p
  | [], _ => fun _ => by rw [FirTalos.Linker.regl]
  | i :: rest, h => by
    simp only [noGlobals, Bool.and_eq_true] at h
    exact fun ρ => by
      rw [FirTalos.Linker.regl, stillOne_of_noGlobalsOne i h.1 ρ, still_of_noGlobals rest h.2 ρ]

private theorem stillOne_of_noGlobalsOne : ∀ i : Fir.Wasm.Instruction, noGlobalsOne i = true →
    ∀ ρ, FirTalos.Linker.reglOne ρ i = i
  | i, h, ρ => by
    cases i
    case globalGet _ _ => simp [noGlobalsOne] at h
    case globalSet _ _ => simp [noGlobalsOne] at h
    case block l b =>
      simp only [noGlobalsOne] at h
      rw [FirTalos.Linker.reglOne, still_of_noGlobals b h ρ]
    case loop l b =>
      simp only [noGlobalsOne] at h
      rw [FirTalos.Linker.reglOne, still_of_noGlobals b h ρ]
    case ifElse a b =>
      simp only [noGlobalsOne, Bool.and_eq_true] at h
      rw [FirTalos.Linker.reglOne, still_of_noGlobals a h.1 ρ, still_of_noGlobals b h.2 ρ]
    all_goals simp only [FirTalos.Linker.reglOne]
end

mutual
/-- Collect all direct `.call (.declaration n)` targets in an instruction list. -/
private def directCallees : List Fir.Wasm.Instruction → List Name
  | [] => []
  | i :: rest => directCalleesOne i ++ directCallees rest

private def directCalleesOne : Fir.Wasm.Instruction → List Name
  | .call (.declaration n) => [n]
  | .block _ b => directCallees b
  | .loop _ b => directCallees b
  | .ifElse a b => directCallees a ++ directCallees b
  | _ => []
end

mutual
private def noRuntimeCalls : List Fir.Wasm.Instruction → Bool
  | [] => true
  | i :: rest => noRuntimeCallsOne i && noRuntimeCalls rest

private def noRuntimeCallsOne : Fir.Wasm.Instruction → Bool
  | .call (.runtime _) => false
  | .block _ b => noRuntimeCalls b
  | .loop _ b => noRuntimeCalls b
  | .ifElse a b => noRuntimeCalls a && noRuntimeCalls b
  | _ => true
end

mutual
private theorem calls_of_directCallees (p : List Fir.Wasm.Instruction) (hNoRt : noRuntimeCalls p = true) :
    Calls (fun n => n ∈ directCallees p) p := by
  cases p with
  | nil => rw [Calls]; trivial
  | cons i rest =>
    simp only [noRuntimeCalls, Bool.and_eq_true] at hNoRt
    rw [Calls]
    refine ⟨CallsOne.imp (fun n hn => ?_) i (callsOne_of_directCalleesOne i hNoRt.1),
      Calls.imp (fun n hn => ?_) rest (calls_of_directCallees rest hNoRt.2)⟩
    · simp only [directCallees, List.mem_append]; exact Or.inl hn
    · simp only [directCallees, List.mem_append]; exact Or.inr hn
termination_by sizeOf p

private theorem callsOne_of_directCalleesOne (i : Fir.Wasm.Instruction) (hNoRt : noRuntimeCallsOne i = true) :
    CallsOne (fun n => n ∈ directCalleesOne i) i := by
  cases i
  case call t =>
    cases t with
    | declaration n => rw [CallsOne]; simp [directCalleesOne]
    | runtime _ => simp [noRuntimeCallsOne] at hNoRt
  case block l b => rw [CallsOne]; exact calls_of_directCallees b hNoRt
  case loop l b => rw [CallsOne]; exact calls_of_directCallees b hNoRt
  case ifElse a b =>
    simp only [noRuntimeCallsOne, Bool.and_eq_true] at hNoRt
    rw [CallsOne]
    refine ⟨Calls.imp (fun n hn => ?_) a (calls_of_directCallees a hNoRt.1),
      Calls.imp (fun n hn => ?_) b (calls_of_directCallees b hNoRt.2)⟩
    · simp only [directCalleesOne, List.mem_append]; exact Or.inl hn
    · simp only [directCalleesOne, List.mem_append]; exact Or.inr hn
  all_goals (rw [CallsOne] <;> simp)
termination_by sizeOf i
end

private theorem calls_of_callees_mem {P : Name → Prop} (p : List Fir.Wasm.Instruction)
    (hNoRt : noRuntimeCalls p = true) (h : ∀ n ∈ directCallees p, P n) : Calls P p :=
  Calls.imp h p (calls_of_directCallees p hNoRt)

private theorem isHelper_of_name (n : Name) (s : String) (heq : n = .str .anonymous s)
    (hPref : "fir_".toList.isPrefixOf s.toList = true)
    (hNotNum : !([
      `fir_ext_Int_ofNat, `fir_ext_Int_decLt, `fir_ext_Int_natAbs, `fir_ext_Int_sub,
      `fir_ext_Nat_add, `fir_ext_Nat_decEq, `fir_ext_Nat_sub, `fir_ext_Int_add,
      `fir_ext_Nat_decLt, `fir_ext_Nat_decLe, `fir_ext_Int_negSucc, `fir_ext_Int_neg,
      `fir_ext_Int_decEq, `fir_ext_Int_decLe] : List Name).contains (.str .anonymous s) = true) :
    isHelper n = true := by
  rw [heq]
  unfold isHelper
  rw [numericExternalNames_eq, hPref]
  have hArr : (#[
      `fir_ext_Int_ofNat, `fir_ext_Int_decLt, `fir_ext_Int_natAbs, `fir_ext_Int_sub,
      `fir_ext_Nat_add, `fir_ext_Nat_decEq, `fir_ext_Nat_sub, `fir_ext_Int_add,
      `fir_ext_Nat_decLt, `fir_ext_Nat_decLe, `fir_ext_Int_negSucc, `fir_ext_Int_neg,
      `fir_ext_Int_decEq, `fir_ext_Int_decLe] : Array Name).contains (.str .anonymous s) = false := by
    rw [Bool.eq_false_iff]
    intro hMem
    have hInList : Name.str .anonymous s ∈ ([
      `fir_ext_Int_ofNat, `fir_ext_Int_decLt, `fir_ext_Int_natAbs, `fir_ext_Int_sub,
      `fir_ext_Nat_add, `fir_ext_Nat_decEq, `fir_ext_Nat_sub, `fir_ext_Int_add,
      `fir_ext_Nat_decLt, `fir_ext_Nat_decLe, `fir_ext_Int_negSucc, `fir_ext_Int_neg,
      `fir_ext_Int_decEq, `fir_ext_Int_decLe] : List Name) := by
      simpa using Array.contains_iff_mem.mp hMem
    have hT := List.contains_iff_mem.mpr hInList
    rw [hT] at hNotNum; cases hNotNum
  rw [hArr]; rfl

private theorem free_of_name (n : Name) (s : String) (heq : n = .str .anonymous s)
    (h1 : Name.str .anonymous s ≠ ResidentAllocator.rewindName)
    (h2 : Name.str .anonymous s ≠ ResidentPanicReport.appendBoundsName)
    (h3 : (([`fir_ext_Array_get!InternalBorrowed, `fir_ext_Array_get!Internal, `fir_ext_Array_set!,
      `fir_ext_Array_get!InternalBorrowed, `fir_ext_Array_get!Internal, `fir_ext_Array_set!] : List Name).all
      fun g => g != .str .anonymous s) = true) :
    Free n := by
  rw [heq]
  refine ⟨h1, h2, fun g hg => ?_⟩
  have hMem : g.name ∈ ResidentArray.boundsFunctions.map (·.name) := Array.mem_map_of_mem hg
  rw [arrayBoundsNames_eq] at hMem
  have hMemL : g.name ∈ [`fir_ext_Array_get!InternalBorrowed, `fir_ext_Array_get!Internal, `fir_ext_Array_set!,
      `fir_ext_Array_get!InternalBorrowed, `fir_ext_Array_get!Internal, `fir_ext_Array_set!] := by
    simpa using hMem
  have h4 := List.all_eq_true.mp h3 g.name hMemL
  simpa [bne_iff_ne] using h4

/-- Non-allocating `String.Pos.Raw` read group (`String.Pos.Raw.get` and `String.Pos.Raw.isValid`
plus all their internal callees, including the arbitrary-limb `ResidentBigNumeric` position
validators/counters): completely self-contained, zero allocator calls. -/
def stringPosRawReadGroup : List Fir.Wasm.Function := [
  ResidentBigNumeric.validateCommonFunction,
  ResidentBigNumeric.validateNaturalFunction,
  ResidentBigNumeric.naturalCountFunction,
  ResidentBigNumeric.naturalLowFunction,
  ResidentBigNumeric.naturalHighFunction,
  ResidentNumeric.validateNaturalFunction,
  ResidentNumeric.naturalLowFunction,
  ResidentNumeric.naturalHighFunction,
  ResidentString.expectedAllocationFunction,
  ResidentString.validateFunction,
  ResidentString.byteLengthFunction,
  ResidentString.utf8WidthFunction,
  ResidentString.isBoundaryFunction,
  ResidentString.decodeCharFunction,
  ResidentString.rawGetFunction,
  ResidentString.rawIsValidFunction]

theorem stringPosRawReadGroup_isHelper :
    ∀ f ∈ stringPosRawReadGroup, isHelper f.name = true := by
  intro f hf
  simp only [stringPosRawReadGroup, List.mem_cons, List.not_mem_nil, or_false] at hf
  rcases hf with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact isHelper_of_name _ "fir_big_numeric_validate_common" rfl (by decide) (by decide)
  · exact isHelper_of_name _ "fir_big_numeric_validate_natural" rfl (by decide) (by decide)
  · exact isHelper_of_name _ "fir_big_numeric_natural_count" rfl (by decide) (by decide)
  · exact isHelper_of_name _ "fir_big_numeric_natural_low" rfl (by decide) (by decide)
  · exact isHelper_of_name _ "fir_big_numeric_natural_high" rfl (by decide) (by decide)
  · exact isHelper_of_name _ "fir_numeric_validate_natural" rfl (by decide) (by decide)
  · exact isHelper_of_name _ "fir_numeric_natural_low" rfl (by decide) (by decide)
  · exact isHelper_of_name _ "fir_numeric_natural_high" rfl (by decide) (by decide)
  · exact isHelper_of_name _ "fir_string_expected_allocation" rfl (by decide) (by decide)
  · exact isHelper_of_name _ "fir_string_validate" rfl (by decide) (by decide)
  · exact isHelper_of_name _ "fir_string_byte_length" rfl (by decide) (by decide)
  · exact isHelper_of_name _ "fir_string_utf8_width" rfl (by decide) (by decide)
  · exact isHelper_of_name _ "fir_string_is_boundary" rfl (by decide) (by decide)
  · exact isHelper_of_name _ "fir_ext_String_decodeChar" stringExtName_decodeChar (by decide) (by decide)
  · exact isHelper_of_name _ "fir_ext_String_Pos_Raw_get" stringExtName_rawGet (by decide) (by decide)
  · exact isHelper_of_name _ "fir_ext_String_Pos_Raw_isValid" stringExtName_rawIsValid (by decide) (by decide)

theorem stringPosRawReadGroup_free :
    ∀ f ∈ stringPosRawReadGroup, Free f.name := by
  intro f hf
  simp only [stringPosRawReadGroup, List.mem_cons, List.not_mem_nil, or_false] at hf
  rcases hf with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact free_of_name _ "fir_big_numeric_validate_common" rfl (by decide) (by decide) (by decide)
  · exact free_of_name _ "fir_big_numeric_validate_natural" rfl (by decide) (by decide) (by decide)
  · exact free_of_name _ "fir_big_numeric_natural_count" rfl (by decide) (by decide) (by decide)
  · exact free_of_name _ "fir_big_numeric_natural_low" rfl (by decide) (by decide) (by decide)
  · exact free_of_name _ "fir_big_numeric_natural_high" rfl (by decide) (by decide) (by decide)
  · exact free_of_name _ "fir_numeric_validate_natural" rfl (by decide) (by decide) (by decide)
  · exact free_of_name _ "fir_numeric_natural_low" rfl (by decide) (by decide) (by decide)
  · exact free_of_name _ "fir_numeric_natural_high" rfl (by decide) (by decide) (by decide)
  · exact free_of_name _ "fir_string_expected_allocation" rfl (by decide) (by decide) (by decide)
  · exact free_of_name _ "fir_string_validate" rfl (by decide) (by decide) (by decide)
  · exact free_of_name _ "fir_string_byte_length" rfl (by decide) (by decide) (by decide)
  · exact free_of_name _ "fir_string_utf8_width" rfl (by decide) (by decide) (by decide)
  · exact free_of_name _ "fir_string_is_boundary" rfl (by decide) (by decide) (by decide)
  · exact free_of_name _ "fir_ext_String_decodeChar" stringExtName_decodeChar (by decide) (by decide) (by decide)
  · exact free_of_name _ "fir_ext_String_Pos_Raw_get" stringExtName_rawGet (by decide) (by decide) (by decide)
  · exact free_of_name _ "fir_ext_String_Pos_Raw_isValid" stringExtName_rawIsValid (by decide) (by decide) (by decide)

theorem stringPosRawReadGroup_nonempty :
    ∀ f ∈ stringPosRawReadGroup, f.body ≠ [] := by
  intro f hf
  simp only [stringPosRawReadGroup, List.mem_cons, List.not_mem_nil, or_false] at hf
  rcases hf with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
    intro h <;> cases h

theorem stringPosRawReadGroup_still :
    ∀ f ∈ stringPosRawReadGroup, Still f.body := by
  intro f hf
  simp only [stringPosRawReadGroup, List.mem_cons, List.not_mem_nil, or_false] at hf
  rcases hf with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
    exact still_of_noGlobals _ (by decide)

private theorem callsIn_of_list_eq {f : Fir.Wasm.Function} {ns : List Name} {cs : List Name}
    {fname : Name} (hF : f.name = fname) (hNoRt : noRuntimeCalls f.body = true)
    (hCs : directCallees f.body = cs)
    (hCheck : (cs.all fun n => ns.contains n && n != fname) = true) :
    Calls (fun n => n ∈ ns ∧ n ≠ f.name) f.body := by
  apply calls_of_callees_mem _ hNoRt
  intro n hn
  rw [hCs] at hn
  have h1 := List.all_eq_true.mp hCheck n hn
  simp only [Bool.and_eq_true, List.contains_eq_mem, decide_eq_true_eq, bne_iff_ne] at h1
  exact ⟨h1.1, by rw [hF]; exact h1.2⟩

set_option maxRecDepth 2048 in
theorem stringPosRawReadGroup_group : Group stringPosRawReadGroup := by
  have hNames : stringPosRawReadGroup.map (·.name) = [
      `fir_big_numeric_validate_common, `fir_big_numeric_validate_natural,
      `fir_big_numeric_natural_count, `fir_big_numeric_natural_low, `fir_big_numeric_natural_high,
      `fir_numeric_validate_natural, `fir_numeric_natural_low, `fir_numeric_natural_high,
      `fir_string_expected_allocation, `fir_string_validate, `fir_string_byte_length,
      `fir_string_utf8_width, `fir_string_is_boundary, `fir_ext_String_decodeChar,
      `fir_ext_String_Pos_Raw_get, `fir_ext_String_Pos_Raw_isValid] := by
    simp [stringPosRawReadGroup,
      ResidentBigNumeric.validateCommonFunction, ResidentBigNumeric.validateNaturalFunction,
      ResidentBigNumeric.naturalCountFunction, ResidentBigNumeric.naturalLowFunction,
      ResidentBigNumeric.naturalHighFunction,
      ResidentNumeric.validateNaturalFunction, ResidentNumeric.naturalLowFunction,
      ResidentNumeric.naturalHighFunction, ResidentString.expectedAllocationFunction,
      ResidentString.validateFunction, ResidentString.byteLengthFunction,
      ResidentString.utf8WidthFunction, ResidentString.isBoundaryFunction,
      ResidentString.decodeCharFunction, ResidentString.rawGetFunction,
      ResidentString.rawIsValidFunction,
      ResidentBigNumeric.validateCommonName, ResidentBigNumeric.validateNaturalName,
      ResidentBigNumeric.naturalCountName, ResidentBigNumeric.naturalLowName,
      ResidentBigNumeric.naturalHighName,
      ResidentNumeric.validateNaturalName,
      ResidentNumeric.naturalLowName, ResidentNumeric.naturalHighName,
      ResidentString.expectedAllocationName, ResidentString.validateName,
      ResidentString.byteLengthName, ResidentString.utf8WidthName,
      ResidentString.isBoundaryName, stringExtName_decodeChar,
      stringExtName_rawGet, stringExtName_rawIsValid]
    exact ⟨rfl, rfl⟩
  have hMem : ∀ name,
      name ∈ stringPosRawReadGroup.map (·.name) →
      ∃ g ∈ stringPosRawReadGroup, g.name = name := by
    intro name h
    obtain ⟨g, hg, rfl⟩ := List.mem_map.mp h
    exact ⟨g, hg, rfl⟩
  intro f hf
  have hFree := stringPosRawReadGroup_free f hf
  have hCallsIn : Calls (fun n => n ∈ stringPosRawReadGroup.map (·.name) ∧ n ≠ f.name) f.body := by
    rw [hNames]
    simp only [stringPosRawReadGroup, List.mem_cons, List.not_mem_nil, or_false] at hf
    rcases hf with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · exact callsIn_of_list_eq rfl (by decide) rfl (by decide)
    · exact callsIn_of_list_eq rfl (by decide) rfl (by decide)
    · exact callsIn_of_list_eq rfl (by decide) rfl (by decide)
    · exact callsIn_of_list_eq rfl (by decide) rfl (by decide)
    · exact callsIn_of_list_eq rfl (by decide) rfl (by decide)
    · exact callsIn_of_list_eq rfl (by decide) rfl (by decide)
    · exact callsIn_of_list_eq rfl (by decide) rfl (by decide)
    · exact callsIn_of_list_eq rfl (by decide) rfl (by decide)
    · exact callsIn_of_list_eq rfl (by decide) rfl (by decide)
    · exact callsIn_of_list_eq rfl (by decide) rfl (by decide)
    · exact callsIn_of_list_eq rfl (by decide) rfl (by decide)
    · exact callsIn_of_list_eq rfl (by decide) rfl (by decide)
    · exact callsIn_of_list_eq rfl (by decide) rfl (by decide)
    · exact callsIn_of_list_eq stringExtName_decodeChar (by decide) rfl (by decide)
    · exact callsIn_of_list_eq stringExtName_rawGet (by decide) (by
        change [ResidentString.validateName, ResidentBigNumeric.validateNaturalName,
          ResidentBigNumeric.naturalCountName,
          ResidentNumeric.naturalLowName, ResidentNumeric.naturalHighName,
          ResidentString.byteLengthName, ResidentString.isBoundaryName,
          ResidentString.externalName `String.decodeChar] = _
        rw [stringExtName_decodeChar]) (by decide)
    · exact callsIn_of_list_eq stringExtName_rawIsValid (by decide) rfl (by decide)
  have hCallsHelper : Calls (fun n => isHelper n = true) f.body :=
    Calls.imp (fun n hn => by
      obtain ⟨g, hg, rfl⟩ := hMem n hn.1
      exact stringPosRawReadGroup_isHelper g hg) _ hCallsIn
  have hCallsGroup : Calls (fun n => ∃ g ∈ stringPosRawReadGroup, g.name = n) f.body :=
    Calls.imp (fun n hn => hMem n hn.1) _ hCallsIn
  have hNoSelf : containsDirectSelfTailCall f f.body = false :=
    noSelfTail_of_callsNe f.body (Calls.imp (fun _ hn => hn.2) _ hCallsIn)
  exact ⟨⟨hFree.1, hCallsHelper, hNoSelf⟩, hCallsGroup⟩

/-- Allocating `String.Pos.Raw.extract` closed helper group (parameterized by allocator global `g`). -/
def stringExtractGroup (g : Nat) : List Fir.Wasm.Function := [
  ResidentAllocator.allocateFunction g,
  ResidentAllocator.oomTrapFunction g,
  ResidentBigNumeric.validateCommonFunction,
  ResidentBigNumeric.validateNaturalFunction,
  ResidentBigNumeric.naturalCountFunction,
  ResidentBigNumeric.naturalLowFunction,
  ResidentBigNumeric.naturalHighFunction,
  ResidentNumeric.naturalLowFunction,
  ResidentNumeric.naturalHighFunction,
  ResidentString.expectedAllocationFunction,
  ResidentString.validateFunction,
  ResidentString.byteLengthFunction,
  ResidentString.isBoundaryFunction,
  ResidentString.allocateCapacityFunction,
  ResidentString.allocateFunction,
  ResidentString.copyBytesFunction,
  ResidentString.extractFunction,
  ResidentString.rawExtractFunction]

/-- Allocating `ByteArray.emptyWithCapacity` closed helper group (parameterized by allocator global `g`). -/
def byteArrayEmptyWithCapacityGroup (g : Nat) : List Fir.Wasm.Function := [
  ResidentAllocator.allocateFunction g,
  ResidentAllocator.oomTrapFunction g,
  ResidentByteArray.expectedAllocationFunction,
  ResidentByteArray.allocateFunction,
  ResidentByteArray.retypeObjectFunction,
  ResidentByteArray.emptyWithCapacityFunction]

theorem oomTrapFunction_settled (g : Nat) : Settled (ResidentAllocator.oomTrapFunction g) where
  name := by show ResidentAllocator.oomTrapName ≠ _; decide +kernel
  calls := calls_of_callees_mem _ rfl (by intro n hn; cases hn)
  tail := noSelfTail_of_callsNe _ (calls_of_callees_mem _ rfl (by intro n hn; cases hn))

theorem oomTrapFunction_free : Free ResidentAllocator.oomTrapName :=
  free_of_name _ "fir_heap_oom" rfl (by decide) (by decide) (by decide)

theorem isHelper_oomTrapName : isHelper ResidentAllocator.oomTrapName = true :=
  isHelper_of_name _ "fir_heap_oom" rfl (by decide) (by decide)

set_option maxRecDepth 2048 in
theorem stringExtractGroup_group (g : Nat) : Group (stringExtractGroup g) := by
  have hNames : (stringExtractGroup g).map (·.name) = [
      `fir_heap_alloc, `fir_heap_oom,
      `fir_big_numeric_validate_common, `fir_big_numeric_validate_natural,
      `fir_big_numeric_natural_count, `fir_big_numeric_natural_low, `fir_big_numeric_natural_high,
      `fir_numeric_natural_low, `fir_numeric_natural_high,
      `fir_string_expected_allocation, `fir_string_validate,
      `fir_string_byte_length, `fir_string_is_boundary, `fir_string_allocate_capacity,
      `fir_string_allocate, `fir_string_copy_bytes, `fir_ext_String_Internal_extract,
      `fir_ext_String_Pos_Raw_extract] := by
    simp [stringExtractGroup, ResidentAllocator.allocateFunction, ResidentAllocator.oomTrapFunction,
      ResidentBigNumeric.validateCommonFunction, ResidentBigNumeric.validateNaturalFunction,
      ResidentBigNumeric.naturalCountFunction, ResidentBigNumeric.naturalLowFunction,
      ResidentBigNumeric.naturalHighFunction,
      ResidentNumeric.naturalLowFunction, ResidentNumeric.naturalHighFunction,
      ResidentString.expectedAllocationFunction,
      ResidentString.validateFunction, ResidentString.byteLengthFunction,
      ResidentString.isBoundaryFunction, ResidentString.allocateCapacityFunction,
      ResidentString.allocateFunction, ResidentString.copyBytesFunction,
      ResidentString.extractFunction, ResidentString.rawExtractFunction, extractAliasFunction,
      ResidentAllocator.allocateName, ResidentAllocator.oomTrapName,
      ResidentBigNumeric.validateCommonName, ResidentBigNumeric.validateNaturalName,
      ResidentBigNumeric.naturalCountName, ResidentBigNumeric.naturalLowName,
      ResidentBigNumeric.naturalHighName,
      ResidentNumeric.naturalLowName, ResidentNumeric.naturalHighName,
      ResidentString.expectedAllocationName,
      ResidentString.validateName, ResidentString.byteLengthName,
      ResidentString.isBoundaryName, ResidentString.allocateCapacityName,
      ResidentString.allocateName, ResidentString.copyBytesName,
      stringExtName_internalExtract, stringExtName_rawExtract]
    exact ⟨rfl, rfl⟩
  have hMem : ∀ name,
      name ∈ (stringExtractGroup g).map (·.name) →
      ∃ fn ∈ stringExtractGroup g, fn.name = name := by
    intro name h
    obtain ⟨fn, hfn, rfl⟩ := List.mem_map.mp h
    exact ⟨fn, hfn, rfl⟩
  have hIsHelper : ∀ fn ∈ stringExtractGroup g, isHelper fn.name = true := by
    intro fn hfn
    simp only [stringExtractGroup, List.mem_cons, List.not_mem_nil, or_false] at hfn
    rcases hfn with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · exact isHelper_allocateName
    · exact isHelper_oomTrapName
    · exact isHelper_of_name _ "fir_big_numeric_validate_common" rfl (by decide) (by decide)
    · exact isHelper_of_name _ "fir_big_numeric_validate_natural" rfl (by decide) (by decide)
    · exact isHelper_of_name _ "fir_big_numeric_natural_count" rfl (by decide) (by decide)
    · exact isHelper_of_name _ "fir_big_numeric_natural_low" rfl (by decide) (by decide)
    · exact isHelper_of_name _ "fir_big_numeric_natural_high" rfl (by decide) (by decide)
    · exact isHelper_of_name _ "fir_numeric_natural_low" rfl (by decide) (by decide)
    · exact isHelper_of_name _ "fir_numeric_natural_high" rfl (by decide) (by decide)
    · exact isHelper_of_name _ "fir_string_expected_allocation" rfl (by decide) (by decide)
    · exact isHelper_of_name _ "fir_string_validate" rfl (by decide) (by decide)
    · exact isHelper_of_name _ "fir_string_byte_length" rfl (by decide) (by decide)
    · exact isHelper_of_name _ "fir_string_is_boundary" rfl (by decide) (by decide)
    · exact isHelper_of_name _ "fir_string_allocate_capacity" rfl (by decide) (by decide)
    · exact isHelper_of_name _ "fir_string_allocate" rfl (by decide) (by decide)
    · exact isHelper_of_name _ "fir_string_copy_bytes" rfl (by decide) (by decide)
    · exact isHelper_of_name _ "fir_ext_String_Internal_extract" stringExtName_internalExtract (by decide) (by decide)
    · exact isHelper_of_name _ "fir_ext_String_Pos_Raw_extract" stringExtName_rawExtract (by decide) (by decide)
  intro f hf
  have hCallsIn : Calls (fun n => n ∈ (stringExtractGroup g).map (·.name) ∧ n ≠ f.name) f.body := by
    rw [hNames]
    simp only [stringExtractGroup, List.mem_cons, List.not_mem_nil, or_false] at hf
    rcases hf with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · exact Calls.imp (fun _ => False.elim) _ (allocateFunction_silent g)
    · exact calls_of_callees_mem _ rfl (by intro n hn; cases hn)
    · exact callsIn_of_list_eq rfl (by decide) rfl (by decide)
    · exact callsIn_of_list_eq rfl (by decide) rfl (by decide)
    · exact callsIn_of_list_eq rfl (by decide) rfl (by decide)
    · exact callsIn_of_list_eq rfl (by decide) rfl (by decide)
    · exact callsIn_of_list_eq rfl (by decide) rfl (by decide)
    · exact callsIn_of_list_eq rfl (by decide) rfl (by decide)
    · exact callsIn_of_list_eq rfl (by decide) rfl (by decide)
    · exact callsIn_of_list_eq rfl (by decide) rfl (by decide)
    · exact callsIn_of_list_eq rfl (by decide) rfl (by decide)
    · exact callsIn_of_list_eq rfl (by decide) rfl (by decide)
    · exact callsIn_of_list_eq rfl (by decide) rfl (by decide)
    · exact callsIn_of_list_eq rfl (by decide) rfl (by decide)
    · exact callsIn_of_list_eq rfl (by decide) rfl (by decide)
    · exact callsIn_of_list_eq rfl (by decide) rfl (by decide)
    · exact callsIn_of_list_eq stringExtName_internalExtract (by decide) rfl (by decide)
    · exact callsIn_of_list_eq stringExtName_rawExtract (by decide) (by
        change [ResidentString.externalName `String.Internal.extract] = _
        rw [stringExtName_internalExtract]) (by decide)
  have hNotRew : f.name ≠ ResidentAllocator.rewindName := by
    have hIn : f.name ∈ (stringExtractGroup g).map (·.name) := List.mem_map_of_mem hf
    rw [hNames] at hIn
    intro hEq; rw [hEq] at hIn; exact absurd hIn (by decide +kernel)
  exact ⟨⟨hNotRew,
      Calls.imp (fun n hn => by obtain ⟨fn, hfn, rfl⟩ := hMem n hn.1; exact hIsHelper fn hfn) _ hCallsIn,
      noSelfTail_of_callsNe f.body (Calls.imp (fun _ hn => hn.2) _ hCallsIn)⟩,
      Calls.imp (fun n hn => hMem n hn.1) _ hCallsIn⟩

theorem byteArrayEmptyWithCapacityGroup_group (g : Nat) :
    Group (byteArrayEmptyWithCapacityGroup g) := by
  have hNames : (byteArrayEmptyWithCapacityGroup g).map (·.name) = [
      `fir_heap_alloc, `fir_heap_oom, `fir_byte_array_expected_allocation,
      `fir_byte_array_allocate, `fir_byte_array_retype_object,
      `fir_ext_ByteArray_emptyWithCapacity] := by
    simp [byteArrayEmptyWithCapacityGroup, ResidentAllocator.allocateFunction,
      ResidentAllocator.oomTrapFunction, ResidentByteArray.expectedAllocationFunction,
      ResidentByteArray.allocateFunction, ResidentByteArray.retypeObjectFunction,
      ResidentByteArray.emptyWithCapacityFunction, ResidentAllocator.allocateName,
      ResidentAllocator.oomTrapName, ResidentByteArray.expectedAllocationName,
      ResidentByteArray.allocateName, ResidentByteArray.retypeObjectName,
      byteArrayExtName_emptyWithCapacity]
  have hMem : ∀ name,
      name ∈ (byteArrayEmptyWithCapacityGroup g).map (·.name) →
      ∃ fn ∈ byteArrayEmptyWithCapacityGroup g, fn.name = name := by
    intro name h
    obtain ⟨fn, hfn, rfl⟩ := List.mem_map.mp h
    exact ⟨fn, hfn, rfl⟩
  have hIsHelper : ∀ fn ∈ byteArrayEmptyWithCapacityGroup g, isHelper fn.name = true := by
    intro fn hfn
    simp only [byteArrayEmptyWithCapacityGroup, List.mem_cons, List.not_mem_nil, or_false] at hfn
    rcases hfn with rfl | rfl | rfl | rfl | rfl | rfl
    · exact isHelper_allocateName
    · exact isHelper_oomTrapName
    · exact isHelper_of_name _ "fir_byte_array_expected_allocation" rfl (by decide) (by decide)
    · exact isHelper_of_name _ "fir_byte_array_allocate" rfl (by decide) (by decide)
    · exact isHelper_of_name _ "fir_byte_array_retype_object" rfl (by decide) (by decide)
    · exact isHelper_of_name _ "fir_ext_ByteArray_emptyWithCapacity" byteArrayExtName_emptyWithCapacity
        (by decide) (by decide)
  intro f hf
  have hCallsIn : Calls (fun n => n ∈ (byteArrayEmptyWithCapacityGroup g).map (·.name) ∧ n ≠ f.name) f.body := by
    rw [hNames]
    simp only [byteArrayEmptyWithCapacityGroup, List.mem_cons, List.not_mem_nil, or_false] at hf
    rcases hf with rfl | rfl | rfl | rfl | rfl | rfl
    · exact Calls.imp (fun _ => False.elim) _ (allocateFunction_silent g)
    · exact calls_of_callees_mem _ rfl (by intro n hn; cases hn)
    · exact callsIn_of_list_eq rfl (by decide) rfl (by decide)
    · exact callsIn_of_list_eq rfl (by decide) rfl (by decide)
    · exact callsIn_of_list_eq rfl (by decide) rfl (by decide)
    · exact callsIn_of_list_eq byteArrayExtName_emptyWithCapacity (by decide) rfl (by decide)
  have hNotRew : f.name ≠ ResidentAllocator.rewindName := by
    have hIn : f.name ∈ (byteArrayEmptyWithCapacityGroup g).map (·.name) := List.mem_map_of_mem hf
    rw [hNames] at hIn
    intro hEq; rw [hEq] at hIn; exact absurd hIn (by decide +kernel)
  exact ⟨⟨hNotRew,
      Calls.imp (fun n hn => by obtain ⟨fn, hfn, rfl⟩ := hMem n hn.1; exact hIsHelper fn hfn) _ hCallsIn,
      noSelfTail_of_callsNe f.body (Calls.imp (fun _ hn => hn.2) _ hCallsIn)⟩,
      Calls.imp (fun n hn => hMem n hn.1) _ hCallsIn⟩

theorem still_allSixHelpers :
    Still ResidentString.rawGetFunction.body ∧
    Still ResidentString.rawIsValidFunction.body ∧
    Still ResidentString.rawNextFunction.body ∧
    Still ResidentString.nextFunction.body ∧
    Still ResidentString.rawPrevFunction.body ∧
    Still ResidentString.rawExtractFunction.body ∧
    Still ResidentString.extractFunction.body ∧
    Still ResidentByteArray.emptyWithCapacityFunction.body :=
  ⟨still_of_noGlobals _ (by decide),
   still_of_noGlobals _ (by decide),
   still_of_noGlobals _ (by decide),
   still_of_noGlobals _ (by decide),
   still_of_noGlobals _ (by decide),
   still_of_noGlobals _ (by decide),
   still_of_noGlobals _ (by decide),
   still_of_noGlobals _ (by decide)⟩

theorem free_allSixHelpers :
    Free ResidentString.rawGetFunction.name ∧
    Free ResidentString.rawIsValidFunction.name ∧
    Free ResidentString.rawNextFunction.name ∧
    Free ResidentString.nextFunction.name ∧
    Free ResidentString.rawPrevFunction.name ∧
    Free ResidentString.rawExtractFunction.name ∧
    Free ResidentString.extractFunction.name ∧
    Free ResidentByteArray.emptyWithCapacityFunction.name :=
  ⟨free_of_name _ "fir_ext_String_Pos_Raw_get" stringExtName_rawGet (by decide) (by decide) (by decide),
   free_of_name _ "fir_ext_String_Pos_Raw_isValid" stringExtName_rawIsValid (by decide) (by decide) (by decide),
   free_of_name _ "fir_ext_String_Pos_Raw_next" stringExtName_rawNext (by decide) (by decide) (by decide),
   free_of_name _ "fir_ext_String_Internal_next" stringExtName_internalNext (by decide) (by decide) (by decide),
   free_of_name _ "fir_ext_String_Pos_Raw_prev" stringExtName_rawPrev (by decide) (by decide) (by decide),
   free_of_name _ "fir_ext_String_Pos_Raw_extract" stringExtName_rawExtract (by decide) (by decide) (by decide),
   free_of_name _ "fir_ext_String_Internal_extract" stringExtName_internalExtract (by decide) (by decide) (by decide),
   free_of_name _ "fir_ext_ByteArray_emptyWithCapacity" byteArrayExtName_emptyWithCapacity (by decide) (by decide) (by decide)⟩

theorem isHelper_allSixHelpers :
    isHelper ResidentString.rawGetFunction.name = true ∧
    isHelper ResidentString.rawIsValidFunction.name = true ∧
    isHelper ResidentString.rawNextFunction.name = true ∧
    isHelper ResidentString.nextFunction.name = true ∧
    isHelper ResidentString.rawPrevFunction.name = true ∧
    isHelper ResidentString.rawExtractFunction.name = true ∧
    isHelper ResidentString.extractFunction.name = true ∧
    isHelper ResidentByteArray.emptyWithCapacityFunction.name = true :=
  ⟨isHelper_of_name _ "fir_ext_String_Pos_Raw_get" stringExtName_rawGet (by decide) (by decide),
   isHelper_of_name _ "fir_ext_String_Pos_Raw_isValid" stringExtName_rawIsValid (by decide) (by decide),
   isHelper_of_name _ "fir_ext_String_Pos_Raw_next" stringExtName_rawNext (by decide) (by decide),
   isHelper_of_name _ "fir_ext_String_Internal_next" stringExtName_internalNext (by decide) (by decide),
   isHelper_of_name _ "fir_ext_String_Pos_Raw_prev" stringExtName_rawPrev (by decide) (by decide),
   isHelper_of_name _ "fir_ext_String_Pos_Raw_extract" stringExtName_rawExtract (by decide) (by decide),
   isHelper_of_name _ "fir_ext_String_Internal_extract" stringExtName_internalExtract (by decide) (by decide),
   isHelper_of_name _ "fir_ext_ByteArray_emptyWithCapacity" byteArrayExtName_emptyWithCapacity (by decide) (by decide)⟩

end HelperProperties

/-! ## Section 2b: Linker installation & shipping through `applyStepsPlanned` / pruning -/

section LinkerShipping

open FirTalos.Binary.ExternalSlots (Slots)
open FirTalos.Linker (bind_ok installBounds_keeps reserveRange_keeps)

section StringInstall

open private rewriteInstruction rewriteFunction from Fir.Wasm.Emit.ResidentString
open Fir.Wasm.Emit.ResidentString (internalizeSelected implementationHelperNames)

private theorem string_rewriteFunctions_slots (ds : Array Name) (d : Name)
    (fs extra : Array Fir.Wasm.Function) :
    Slots d (if ds.contains d then ResidentString.externalName d else d)
      fs (fs.map (rewriteFunction ds) ++ extra) :=
  (Slots.mapBody (φ := rewriteInstruction ds) (Rewriter.mapCalls _ _).block
    (by rw [rewriteInstruction, Instruction.mapCalls]) fs).append extra

private theorem string_internalizeSelected_post {m out : Fir.Wasm.Module} {ds : Array Name}
    (hNoOfList : ds.contains `String.ofList = false)
    (ok : internalizeSelected m ds false = .ok out) :
    ∃ (selectedExt : Array Fir.Wasm.Function),
      selectedExt = ResidentString.externalFunctions.filter
        (fun fn => (implementationHelperNames ds).contains fn.name) ∧
      out.functions = m.functions.map (rewriteFunction ds) ++
        ResidentString.internalFunctions ++ selectedExt := by
  unfold internalizeSelected at ok
  simp only [Bool.false_eq_true, ↓reduceIte, hNoOfList, Bool.false_and] at ok
  simp only [Bind.bind, Except.bind, pure, Except.pure, throw, throwThe, MonadExceptOf.throw] at ok
  repeat' (first
    | (split at ok; · cases ok)
    | (split at ok; rotate_left; · cases ok)
    | (cases ok; exact ⟨_, rfl, rfl⟩))

/-- For any of the 5 `String.Pos.Raw.*` declarations, if `ResidentString.internalizeAvailable`
succeeds on a module without `String.ofList`, then:
- when `d` is imported, every source call to `d` is rewritten to `ResidentString.externalName d`,
  and all `ResidentString.internalFunctions` plus the target helper(s) for `d` are installed in
  `out.functions`;
- when `d` is not imported, every probe slot for `d` stays untouched (`Slots d d`). -/
theorem string_internalizeAvailable_installs {m out : Fir.Wasm.Module} {d : Name}
    (hAvail : ResidentString.availableExternalDeclarations.contains d = true)
    (hNoOfList : m.imports.any (·.declaration? == some `String.ofList) = false)
    (ok : ResidentString.internalizeAvailable m false = .ok out) :
    (m.imports.any (·.declaration? == some d) = true →
      Slots d (ResidentString.externalName d) m.functions out.functions ∧
      (∀ f ∈ ResidentString.internalFunctions, f ∈ out.functions) ∧
      (∀ f ∈ ResidentString.externalFunctions,
        f.name = ResidentString.externalName d → f ∈ out.functions) ∧
      (d = `String.Pos.Raw.get → ResidentString.decodeCharFunction ∈ out.functions) ∧
      (d = `String.Pos.Raw.next → ResidentString.nextFunction ∈ out.functions) ∧
      (d = `String.Pos.Raw.extract → ResidentString.extractFunction ∈ out.functions)) ∧
    (m.imports.any (·.declaration? == some d) = false →
      Slots d d m.functions out.functions) := by
  unfold ResidentString.internalizeAvailable at ok
  dsimp only at ok
  set ds := ResidentString.availableExternalDeclarations.filter fun decl =>
    m.imports.any (·.declaration? == some decl)
  have hDsMem : ∀ x, ds.contains x = true ↔
      ResidentString.availableExternalDeclarations.contains x = true ∧
      m.imports.any (·.declaration? == some x) = true := by
    intro x
    rw [Array.contains_iff_mem, Array.mem_filter, Array.contains_iff_mem]
  have hNoOfListDs : ds.contains `String.ofList = false := by
    rw [Bool.eq_false_iff]; intro h
    have h2 := (hDsMem `String.ofList).mp h
    rw [hNoOfList] at h2; cases h2.2
  split at ok
  · next hEmpty =>
    cases ok
    refine ⟨fun hImp => ?_, fun _ => Slots.refl d m.functions⟩
    have hIn : d ∈ ds := Array.contains_iff_mem.mp ((hDsMem d).mpr ⟨hAvail, hImp⟩)
    rw [Array.isEmpty_iff] at hEmpty
    rw [hEmpty] at hIn; simp at hIn
  · obtain ⟨selExt, hSelEq, hFns⟩ := string_internalizeSelected_post hNoOfListDs ok
    constructor
    · intro hImp
      have hInDs : ds.contains d = true := (hDsMem d).mpr ⟨hAvail, hImp⟩
      have hSlots := string_rewriteFunctions_slots ds d m.functions
        (ResidentString.internalFunctions ++ selExt)
      simp only [hInDs, ↓reduceIte, ← Array.append_assoc, ← hFns] at hSlots
      have hAdd : ∀ (xs : Array Name) (y n : Name),
          xs.contains n = true → (Fir.Wasm.addUnique xs y).contains n = true := by
        intro xs y n h
        unfold Fir.Wasm.addUnique
        split
        · exact h
        · exact Array.contains_iff_mem.mpr (Array.mem_push_of_mem _ (Array.contains_iff_mem.mp h))
      have hAddIf : ∀ (c : Bool) (xs : Array Name) (y n : Name),
          xs.contains n = true → (if c = true then Fir.Wasm.addUnique xs y else xs).contains n = true := by
        intro c xs y n h; cases c
        · exact h
        · exact hAdd xs y n h
      have hAddSelf : ∀ (xs : Array Name) (y : Name),
          (Fir.Wasm.addUnique xs y).contains y = true := by
        intro xs y; unfold Fir.Wasm.addUnique; split
        · assumption
        · exact Array.contains_iff_mem.mpr Array.mem_push_self
      have hImpNames_has : ∀ n, (ds.map ResidentString.externalName).contains n = true →
          (implementationHelperNames ds).contains n = true := by
        intro n hn
        unfold implementationHelperNames
        exact hAddIf _ _ _ _ (hAddIf _ _ _ _ (hAddIf _ _ _ _ (hAddIf _ _ _ _
          (hAddIf _ _ _ _ (hAddIf _ _ _ _ (hAddIf _ _ _ _ hn))))))
      refine ⟨hSlots, fun f hf => ?_, fun f hf hfn => ?_, ?_, ?_, ?_⟩
      · rw [hFns]
        exact Array.mem_append_left _ (Array.mem_append_right _ hf)
      · rw [hFns]
        apply Array.mem_append_right
        rw [hSelEq]
        refine Array.mem_filter.mpr ⟨hf, ?_⟩
        rw [hfn]
        exact hImpNames_has _ (Array.contains_iff_mem.mpr (Array.mem_map_of_mem (Array.contains_iff_mem.mp hInDs)))
      · rintro rfl
        rw [hFns]
        apply Array.mem_append_right
        rw [hSelEq]
        refine Array.mem_filter.mpr ⟨by simp [ResidentString.externalFunctions], ?_⟩
        unfold implementationHelperNames
        simp only [hInDs, ↓reduceIte]
        exact hAddSelf _ _
      · rintro rfl
        rw [hFns]
        apply Array.mem_append_right
        rw [hSelEq]
        refine Array.mem_filter.mpr ⟨by simp [ResidentString.externalFunctions], ?_⟩
        unfold implementationHelperNames
        apply hAddIf; apply hAddIf
        simp only [hInDs, Bool.or_true, ↓reduceIte]
        exact hAddSelf _ _
      · rintro rfl
        rw [hFns]
        apply Array.mem_append_right
        rw [hSelEq]
        refine Array.mem_filter.mpr ⟨by simp [ResidentString.externalFunctions], ?_⟩
        unfold implementationHelperNames
        apply hAddIf
        simp only [hInDs, Bool.true_or, ↓reduceIte]
        exact hAddSelf _ _
    · intro hNoImp
      have hNotInDs : ds.contains d = false := by
        rw [Bool.eq_false_iff]; intro h
        have h2 := (hDsMem d).mp h
        rw [hNoImp] at h2; cases h2.2
      have hSlots := string_rewriteFunctions_slots ds d m.functions
        (ResidentString.internalFunctions ++ selExt)
      simp only [hNotInDs, Bool.false_eq_true, ↓reduceIte, ← Array.append_assoc, ← hFns] at hSlots
      exact hSlots

end StringInstall

section ByteArrayInstall

open private rewriteInstruction checkedCalls from Fir.Wasm.Emit.ResidentByteArray
open Fir.Wasm.Emit.ResidentByteArray (internalizeSelected selectedInternalHelperNames trustedCalls
  functionsFor)

private def byteArrayRewriteFn (ds : Array Name) (f : Fir.Wasm.Function) : Fir.Wasm.Function :=
  { f with body := f.body.map (rewriteInstruction ds) }

private theorem byteArray_rewriteFunctions_slots (ds : Array Name) (d : Name)
    (fs extra : Array Fir.Wasm.Function) :
    Slots d (if ds.contains d then ResidentByteArray.externalName d else d)
      fs (fs.map (byteArrayRewriteFn ds) ++ extra) :=
  (Slots.mapBody (φ := rewriteInstruction ds) (Rewriter.mapCalls _ _).block
    (by rw [rewriteInstruction, Instruction.mapCalls]) fs).append extra

open FirTalos.Binary.HelperExports (Post)

private theorem byteArray_internalizeSelected_post {m out : Fir.Wasm.Module} {ds : Array Name}
    {cv} (ok : internalizeSelected m ds cv false = .ok out) :
    out.functions = m.functions.map (byteArrayRewriteFn ds) ++
      (functionsFor cv).filter (fun fn =>
        (selectedInternalHelperNames ds cv ++ ds.map ResidentByteArray.externalName).contains fn.name) := by
  have h : Post (fun r => r.functions = m.functions.map (byteArrayRewriteFn ds) ++
      (functionsFor cv).filter (fun fn =>
        (selectedInternalHelperNames ds cv ++ ds.map ResidentByteArray.externalName).contains fn.name))
      (internalizeSelected m ds cv false) := by
    unfold internalizeSelected
    simp only [Bool.false_eq_true, ite_false]
    post
    all_goals rfl
  exact h out ok

/-- Both `ResidentByteArray.internalizeAvailable` (checked) and `internalizeAvailableTrusted`
install the exact same 4 helpers (`expectedAllocation`, `allocate`, `retypeObject`,
`emptyWithCapacity`) and rewrite source calls to `ByteArray.emptyWithCapacity`! -/
theorem byteArray_internalizeSelected_emptyWithCapacity {m out : Fir.Wasm.Module} {ds : Array Name}
    {cv} (hIn : ds.contains `ByteArray.emptyWithCapacity = true)
    (ok : internalizeSelected m ds cv false = .ok out) :
    Slots `ByteArray.emptyWithCapacity
      (ResidentByteArray.externalName `ByteArray.emptyWithCapacity) m.functions out.functions ∧
    ResidentByteArray.expectedAllocationFunction ∈ out.functions ∧
    ResidentByteArray.allocateFunction ∈ out.functions ∧
    ResidentByteArray.retypeObjectFunction ∈ out.functions ∧
    ResidentByteArray.emptyWithCapacityFunction ∈ out.functions := by
  have hFns := byteArray_internalizeSelected_post ok
  have hSlots := byteArray_rewriteFunctions_slots ds `ByteArray.emptyWithCapacity m.functions
    ((functionsFor cv).filter (fun fn =>
      (selectedInternalHelperNames ds cv ++ ds.map ResidentByteArray.externalName).contains fn.name))
  simp only [hIn, ↓reduceIte, ← hFns] at hSlots
  have hPush : ∀ (xs : Array Name) (y n : Name),
      xs.contains n = true → (xs.push y).contains n = true := fun xs y n h =>
    Array.contains_iff_mem.mpr (Array.mem_push_of_mem _ (Array.contains_iff_mem.mp h))
  have hPushIf : ∀ (c : Bool) (xs : Array Name) (y n : Name),
      xs.contains n = true → (if c = true then xs.push y else xs).contains n = true := by
    intro c xs y n h; cases c
    · exact h
    · exact hPush xs y n h
  have hPushIf2 : ∀ (c : Bool) (xs : Array Name) (y1 y2 n : Name),
      xs.contains n = true → (if c = true then (xs.push y1).push y2 else xs).contains n = true := by
    intro c xs y1 y2 n h; cases c
    · exact h
    · exact hPush _ y2 n (hPush xs y1 n h)
  have hPushSelf : ∀ (xs : Array Name) (y : Name), (xs.push y).contains y = true := fun _ _ =>
    Array.contains_iff_mem.mpr Array.mem_push_self
  have hSel : (selectedInternalHelperNames ds cv).contains ResidentByteArray.expectedAllocationName = true ∧
      (selectedInternalHelperNames ds cv).contains ResidentByteArray.allocateName = true ∧
      (selectedInternalHelperNames ds cv).contains ResidentByteArray.retypeObjectName = true := by
    unfold selectedInternalHelperNames
    simp only [hIn, Bool.true_or, Bool.or_true, ↓reduceIte]
    refine ⟨?_, ?_, ?_⟩
    · exact hPushIf2 _ _ _ _ _ (hPushIf _ _ _ _ (hPush _ _ _ (hPush _ _ _ (hPushSelf _ _))))
    · exact hPushIf2 _ _ _ _ _ (hPushIf _ _ _ _ (hPush _ _ _ (hPushSelf _ _)))
    · exact hPushIf2 _ _ _ _ _ (hPushIf _ _ _ _ (hPushSelf _ _))
  refine ⟨hSlots, ?_, ?_, ?_, ?_⟩
  · rw [hFns]; apply Array.mem_append_right
    refine Array.mem_filter.mpr ⟨by simp [functionsFor], ?_⟩
    exact Array.contains_iff_mem.mpr (Array.mem_append_left _ (Array.contains_iff_mem.mp hSel.1))
  · rw [hFns]; apply Array.mem_append_right
    refine Array.mem_filter.mpr ⟨by simp [functionsFor], ?_⟩
    exact Array.contains_iff_mem.mpr (Array.mem_append_left _ (Array.contains_iff_mem.mp hSel.2.1))
  · rw [hFns]; apply Array.mem_append_right
    refine Array.mem_filter.mpr ⟨by simp [functionsFor], ?_⟩
    exact Array.contains_iff_mem.mpr (Array.mem_append_left _ (Array.contains_iff_mem.mp hSel.2.2))
  · rw [hFns]; apply Array.mem_append_right
    refine Array.mem_filter.mpr ⟨by simp [functionsFor], ?_⟩
    exact Array.contains_iff_mem.mpr
      (Array.mem_append_right _ (Array.mem_map_of_mem (Array.contains_iff_mem.mp hIn)))

/-- Top-level `ResidentByteArray.internalizeAvailable` installs the 4 `emptyWithCapacity` helpers
and rewrites source calls when `ByteArray.emptyWithCapacity` is imported (and `ByteArray.mk` is not
imported or `unboxUInt8` is already present). -/
theorem byteArray_internalizeAvailable_emptyWithCapacity {m out : Fir.Wasm.Module}
    (hImp : m.imports.any (·.declaration? == some `ByteArray.emptyWithCapacity) = true)
    (hNoMk : m.imports.any (·.declaration? == some `ByteArray.mk) = false ∨
      m.functions.any (·.name == ResidentScalarBox.unboxUInt8Name) = true)
    (ok : ResidentByteArray.internalizeAvailable m false = .ok out) :
    Slots `ByteArray.emptyWithCapacity
      (ResidentByteArray.externalName `ByteArray.emptyWithCapacity) m.functions out.functions ∧
    ResidentByteArray.expectedAllocationFunction ∈ out.functions ∧
    ResidentByteArray.allocateFunction ∈ out.functions ∧
    ResidentByteArray.retypeObjectFunction ∈ out.functions ∧
    ResidentByteArray.emptyWithCapacityFunction ∈ out.functions := by
  unfold ResidentByteArray.internalizeAvailable at ok
  dsimp only at ok
  set ds := ResidentByteArray.externalDeclarations.filter fun decl =>
    m.imports.any (·.declaration? == some decl)
  have hIn : ds.contains `ByteArray.emptyWithCapacity = true := by
    rw [Array.contains_iff_mem, Array.mem_filter]
    exact ⟨by simp [ResidentByteArray.externalDeclarations], hImp⟩
  have hNonEmpty : ds.isEmpty = false := by
    rw [Bool.eq_false_iff]
    intro hE
    rw [Array.isEmpty_iff] at hE
    have hm := Array.contains_iff_mem.mp hIn
    rw [hE] at hm; simp at hm
  simp only [hNonEmpty, Bool.false_eq_true, ↓reduceIte] at ok
  have hSkip : ((!ds.contains `ByteArray.mk) ||
      m.functions.any (·.name == ResidentScalarBox.unboxUInt8Name)) = true := by
    rw [Bool.or_eq_true, Bool.not_eq_true']
    rcases hNoMk with hNo | hHas
    · left
      rw [Bool.eq_false_iff]; intro hC
      have hM := (Array.mem_filter.mp (Array.contains_iff_mem.mp hC)).2
      rw [hNo] at hM; cases hM
    · exact Or.inr hHas
  simp only [hSkip, ↓reduceIte, Bind.bind, Except.bind, pure, Except.pure] at ok
  exact byteArray_internalizeSelected_emptyWithCapacity hIn ok

/-- Identical installation guarantee for `ResidentByteArray.internalizeAvailableTrusted`. -/
theorem byteArray_internalizeAvailableTrusted_emptyWithCapacity {m out : Fir.Wasm.Module}
    (hImp : m.imports.any (·.declaration? == some `ByteArray.emptyWithCapacity) = true)
    (hNoMk : m.imports.any (·.declaration? == some `ByteArray.mk) = false ∨
      m.functions.any (·.name == ResidentScalarBox.unboxUInt8Name) = true)
    (ok : ResidentByteArray.internalizeAvailableTrusted m false = .ok out) :
    Slots `ByteArray.emptyWithCapacity
      (ResidentByteArray.externalName `ByteArray.emptyWithCapacity) m.functions out.functions ∧
    ResidentByteArray.expectedAllocationFunction ∈ out.functions ∧
    ResidentByteArray.allocateFunction ∈ out.functions ∧
    ResidentByteArray.retypeObjectFunction ∈ out.functions ∧
    ResidentByteArray.emptyWithCapacityFunction ∈ out.functions := by
  unfold ResidentByteArray.internalizeAvailableTrusted at ok
  dsimp only at ok
  set ds := ResidentByteArray.externalDeclarations.filter fun decl =>
    m.imports.any (·.declaration? == some decl)
  have hIn : ds.contains `ByteArray.emptyWithCapacity = true := by
    rw [Array.contains_iff_mem, Array.mem_filter]
    exact ⟨by simp [ResidentByteArray.externalDeclarations], hImp⟩
  have hNonEmpty : ds.isEmpty = false := by
    rw [Bool.eq_false_iff]
    intro hE
    rw [Array.isEmpty_iff] at hE
    have hm := Array.contains_iff_mem.mp hIn
    rw [hE] at hm; simp at hm
  simp only [hNonEmpty, Bool.false_eq_true, ↓reduceIte] at ok
  have hSkip : ((!ds.contains `ByteArray.mk) ||
      m.functions.any (·.name == ResidentScalarBox.unboxUInt8Name)) = true := by
    rw [Bool.or_eq_true, Bool.not_eq_true']
    rcases hNoMk with hNo | hHas
    · left
      rw [Bool.eq_false_iff]; intro hC
      have hM := (Array.mem_filter.mp (Array.contains_iff_mem.mp hC)).2
      rw [hNo] at hM; cases hM
    · exact Or.inr hHas
  simp only [hSkip, ↓reduceIte, Bind.bind, Except.bind, pure, Except.pure] at ok
  exact byteArray_internalizeSelected_emptyWithCapacity hIn ok

end ByteArrayInstall

open Fir.Wasm.Emit.ResidentLinker (applyStepsPlanned)

/-- Closed helper groups (`stringPosRawReadGroup`, `stringExtractGroup g`,
`byteArrayEmptyWithCapacityGroup g`) survive `applyStepsPlanned`, `pruneToExports`,
`installBounds`, and `reserveRange` unchanged up to `Same` / `Moved ρ`. -/
theorem stringPosRawReadGroup_planned_stays {n : Nat} {steps : List ResidentLinker.Step}
    {pending : Array ResidentLinker.Step} {m out : Fir.Wasm.Module}
    (hHas : Has m.functions stringPosRawReadGroup)
    (hOk : applyStepsPlanned n steps pending m = .ok out) :
    Has out.functions stringPosRawReadGroup :=
  HelperStays.planned_keeps n stringPosRawReadGroup_group steps pending m out hOk hHas

theorem stringExtractGroup_planned_stays {g n : Nat} {steps : List ResidentLinker.Step}
    {pending : Array ResidentLinker.Step} {m out : Fir.Wasm.Module}
    (hHas : Has m.functions (stringExtractGroup g))
    (hOk : applyStepsPlanned n steps pending m = .ok out) :
    Has out.functions (stringExtractGroup g) :=
  HelperStays.planned_keeps n (stringExtractGroup_group g) steps pending m out hOk hHas

theorem byteArrayEmptyWithCapacityGroup_planned_stays {g n : Nat} {steps : List ResidentLinker.Step}
    {pending : Array ResidentLinker.Step} {m out : Fir.Wasm.Module}
    (hHas : Has m.functions (byteArrayEmptyWithCapacityGroup g))
    (hOk : applyStepsPlanned n steps pending m = .ok out) :
    Has out.functions (byteArrayEmptyWithCapacityGroup g) :=
  HelperStays.planned_keeps n (byteArrayEmptyWithCapacityGroup_group g) steps pending m out hOk hHas

theorem stringPosRawReadGroup_ships {m pruned final : Fir.Wasm.Module}
    {exports : Array Name} {d : ResidentPanicReport.Descriptor}
    (hHas : Has m.functions stringPosRawReadGroup)
    (hPrune : ResidentDeadCode.pruneToExports m exports false = .ok pruned)
    (hReserve : ResidentPanicReport.reserveRange d (ResidentPanicReport.installBounds d pruned) = .ok final) :
    Kept final.functions stringPosRawReadGroup :=
  CoreHelperStays.kept_post_link_free
    (CoreHelperStays.kept_prune_still hHas stringPosRawReadGroup_still hPrune)
    stringPosRawReadGroup_free hReserve

end LinkerShipping

/-! ## Section 3: Shared callee Wasm execution proofs & multi-limb Nat trap -/

section SharedCallees

open FirTalos.ResidentArrayReads (HeaderAt headerAt LiveHeader wp_field wp_unless wp_when)
open FirTalos.Concrete.ResidentAllocator (setFrontierStore)
open FirTalos.Concrete.ResidentNat (retypeRawObjectResultProgram wp_retypeRawObjectResultProgram)

/- Structurally recursive evaluator mirroring `FirTalos.instructions` on a concrete call-index map.
Because it uses structural recursion, `adaptInstrs ... f.body = some prog` reduces by `rfl` even
when `f.body` calls private emitter helpers or free `Nat` function indices! -/
mutual
def adaptInstr (locals : List (FVarId × AbiKind)) (calls : List (Name × Nat))
    (labels : FirTalos.LabelContext) : Fir.Wasm.Instruction → Option Wasm.Instruction
  | .i32Const _ v => some (.const v)
  | .i64Const _ v => some (.constI64 v)
  | .localGet fv => (FirTalos.findFVar? locals fv).map .localGet
  | .localGetObject fv => (FirTalos.findFVar? locals fv).map .localGet
  | .localSet fv => (FirTalos.findFVar? locals fv).map .localSet
  | .globalGet i _ => some (.globalGet i)
  | .globalSet i _ => some (.globalSet i)
  | .call (.declaration n) => (calls.lookup n).map .call
  | .i32Eqz => some .eqz
  | .i32Eq => some .eq
  | .i32Ne => some .ne
  | .i32LtU => some .ltU
  | .i32GtU => some .gtU
  | .i32Add => some .add
  | .i32Sub => some .sub
  | .i32Mul => some .mul
  | .i32And => some .and
  | .i32ShrU => some .shrU
  | .i32Load _ off => some (.load32 off)
  | .i32Load8U _ off => some (.load8U off)
  | .i32Store _ off => some (.store32 off)
  | .i32Store8 _ off => some (.store8 off)
  | .i64Store _ off => some (.store64 off)
  | .block l body => (adaptInstrs locals calls (some l :: labels) body).map (.block 0 0)
  | .loop l body => (adaptInstrs locals calls (some l :: labels) body).map (.loop 0 0)
  | .ifElse t e =>
      match adaptInstrs locals calls (none :: labels) t, adaptInstrs locals calls (none :: labels) e with
      | some t', some e' => some (.iff 0 0 t' e')
      | _, _ => none
  | .br l => (FirTalos.findLabel? labels l).map .br
  | .ret => some .ret
  | .unreachable => some .unreachable
  | _ => none

def adaptInstrs (locals : List (FVarId × AbiKind)) (calls : List (Name × Nat))
    (labels : FirTalos.LabelContext) : List Fir.Wasm.Instruction → Option Wasm.Program
  | [] => some []
  | i :: is =>
      match adaptInstr locals calls labels i, adaptInstrs locals calls labels is with
      | some w, some ws => some (w :: ws)
      | _, _ => none
end

private theorem lookup_mem {α β : Type} [BEq α] [LawfulBEq α] :
    ∀ (l : List (α × β)) (k : α) (v : β), l.lookup k = some v → (k, v) ∈ l
  | [], _, _, h => by cases h
  | (a, b) :: xs, k, v, h => by
      simp only [List.lookup] at h
      by_cases hk : (k == a) = true
      · simp only [hk, Option.some.injEq] at h
        have ha : k = a := eq_of_beq hk
        subst ha; subst h; exact List.mem_cons_self
      · simp only [hk] at h
        exact List.mem_cons_of_mem _ (lookup_mem xs k v h)

mutual
private theorem adaptInstr_sound (sm : Fir.Wasm.Module) (f : Fir.Wasm.Function)
    (calls : List (Name × Nat))
    (hCalls : ∀ p ∈ calls, FirTalos.callIndex? sm (.declaration p.1) = some p.2)
    (L : FirTalos.LabelContext) : ∀ (i : Fir.Wasm.Instruction) (w : Wasm.Instruction),
    adaptInstr (f.params.toList ++ f.locals.toList) calls L i = some w →
    FirTalos.instruction sm f L i = .ok w
  | .i32Const _ v, w, h => by cases h; simp [FirTalos.instruction, pure, Except.pure]
  | .localGet fv, w, h => by
      simp only [adaptInstr, Option.map_eq_some_iff] at h
      obtain ⟨idx, hIdx, rfl⟩ := h
      simp [FirTalos.instruction, hIdx, pure, Except.pure]
  | .localGetObject fv, w, h => by
      simp only [adaptInstr, Option.map_eq_some_iff] at h
      obtain ⟨idx, hIdx, rfl⟩ := h
      simp [FirTalos.instruction, hIdx, pure, Except.pure]
  | .localSet fv, w, h => by
      simp only [adaptInstr, Option.map_eq_some_iff] at h
      obtain ⟨idx, hIdx, rfl⟩ := h
      simp [FirTalos.instruction, hIdx, pure, Except.pure]
  | .globalGet i _, w, h => by cases h; unfold FirTalos.instruction; rfl
  | .globalSet i _, w, h => by cases h; unfold FirTalos.instruction; rfl
  | .call (.declaration n), w, h => by
      simp only [adaptInstr, Option.map_eq_some_iff] at h
      obtain ⟨idx, hLk, rfl⟩ := h
      have hMem : (n, idx) ∈ calls := lookup_mem calls n idx hLk
      simp [FirTalos.instruction, hCalls _ hMem, pure, Except.pure]
  | .i32Eqz, w, h => by cases h; simp [FirTalos.instruction, pure, Except.pure]
  | .i32Eq, w, h => by cases h; simp [FirTalos.instruction, pure, Except.pure]
  | .i32Ne, w, h => by cases h; simp [FirTalos.instruction, pure, Except.pure]
  | .i32LtU, w, h => by cases h; simp [FirTalos.instruction, pure, Except.pure]
  | .i32GtU, w, h => by cases h; simp [FirTalos.instruction, pure, Except.pure]
  | .i32Add, w, h => by cases h; simp [FirTalos.instruction, pure, Except.pure]
  | .i32Sub, w, h => by cases h; simp [FirTalos.instruction, pure, Except.pure]
  | .i32Mul, w, h => by cases h; simp [FirTalos.instruction, pure, Except.pure]
  | .i32And, w, h => by cases h; simp [FirTalos.instruction, pure, Except.pure]
  | .i32ShrU, w, h => by cases h; simp [FirTalos.instruction, pure, Except.pure]
  | .i32Load _ off, w, h => by cases h; simp [FirTalos.instruction, pure, Except.pure]
  | .i32Load8U _ off, w, h => by cases h; simp [FirTalos.instruction, pure, Except.pure]
  | .i32Store _ off, w, h => by cases h; simp [FirTalos.instruction, pure, Except.pure]
  | .i32Store8 _ off, w, h => by cases h; simp [FirTalos.instruction, pure, Except.pure]
  | .block l body, w, h => by
      simp only [adaptInstr, Option.map_eq_some_iff] at h
      obtain ⟨b', hb, rfl⟩ := h
      simp [FirTalos.instruction, adaptInstrs_sound sm f calls hCalls (some l :: L) body b' hb,
        Bind.bind, Except.bind, pure, Except.pure]
  | .loop l body, w, h => by
      simp only [adaptInstr, Option.map_eq_some_iff] at h
      obtain ⟨b', hb, rfl⟩ := h
      simp [FirTalos.instruction, adaptInstrs_sound sm f calls hCalls (some l :: L) body b' hb,
        Bind.bind, Except.bind, pure, Except.pure]
  | .ifElse t e, w, h => by
      simp only [adaptInstr] at h
      cases ht : adaptInstrs (f.params.toList ++ f.locals.toList) calls (none :: L) t with
      | none => simp [ht] at h
      | some t' =>
        cases he : adaptInstrs (f.params.toList ++ f.locals.toList) calls (none :: L) e with
        | none => simp [ht, he] at h
        | some e' =>
          simp only [ht, he, Option.some.injEq] at h; subst h
          simp [FirTalos.instruction,
            adaptInstrs_sound sm f calls hCalls (none :: L) t t' ht,
            adaptInstrs_sound sm f calls hCalls (none :: L) e e' he,
            Bind.bind, Except.bind, pure, Except.pure]
  | .br l, w, h => by
      simp only [adaptInstr, Option.map_eq_some_iff] at h
      obtain ⟨idx, hIdx, rfl⟩ := h
      simp [FirTalos.instruction, hIdx, pure, Except.pure]
  | .i64Const _ _, w, h => by
      cases h; simp [FirTalos.instruction, pure, Except.pure]
  | .i64Store _ _, w, h => by
      cases h; simp [FirTalos.instruction, pure, Except.pure]
  | .ret, w, h => by cases h; simp [FirTalos.instruction, pure, Except.pure]
  | .unreachable, w, h => by cases h; simp [FirTalos.instruction, pure, Except.pure]
  | .f32Const _, _, h | .f64Const _, _, h | .call (.runtime _), _, h
  | .i32LtS, _, h | .i32GtS, _, h | .i32LeS, _, h | .i32LeU, _, h | .i32GeS, _, h | .i32GeU, _, h
  | .i32Clz, _, h | .i32Ctz, _, h | .i32Popcnt, _, h | .i32DivS, _, h | .i32DivU, _, h
  | .i32RemS, _, h | .i32RemU, _, h | .i32Or, _, h | .i32Xor, _, h | .i32Shl, _, h | .i32ShrS, _, h
  | .i32Rotl, _, h | .i32Rotr, _, h | .i64Eqz, _, h | .i64Eq, _, h | .i64Ne, _, h | .i64LtS, _, h
  | .i64LtU, _, h | .i64GtS, _, h | .i64GtU, _, h | .i64LeS, _, h | .i64LeU, _, h | .i64GeS, _, h
  | .i64GeU, _, h | .i64Clz, _, h | .i64Ctz, _, h | .i64Popcnt, _, h | .i64Add, _, h | .i64Sub, _, h
  | .i64Mul, _, h | .i64DivS, _, h | .i64DivU, _, h | .i64RemS, _, h | .i64RemU, _, h | .i64And, _, h
  | .i64Or, _, h | .i64Xor, _, h | .i64Shl, _, h | .i64ShrS, _, h | .i64ShrU, _, h | .i64Rotl, _, h
  | .i64Rotr, _, h | .f32Eq, _, h | .f32Ne, _, h | .f32Lt, _, h | .f32Gt, _, h | .f32Le, _, h
  | .f32Ge, _, h | .f32Abs, _, h | .f32Neg, _, h | .f32Ceil, _, h | .f32Floor, _, h | .f32Trunc, _, h
  | .f32Nearest, _, h | .f32Sqrt, _, h | .f32Add, _, h | .f32Sub, _, h | .f32Mul, _, h | .f32Div, _, h
  | .f32Min, _, h | .f32Max, _, h | .f32Copysign, _, h | .f64Eq, _, h | .f64Ne, _, h | .f64Lt, _, h
  | .f64Gt, _, h | .f64Le, _, h | .f64Ge, _, h | .f64Abs, _, h | .f64Neg, _, h | .f64Ceil, _, h
  | .f64Floor, _, h | .f64Trunc, _, h | .f64Nearest, _, h | .f64Sqrt, _, h | .f64Add, _, h
  | .f64Sub, _, h | .f64Mul, _, h | .f64Div, _, h | .f64Min, _, h | .f64Max, _, h | .f64Copysign, _, h
  | .i32Load8S _ _, _, h | .i32Load16S _ _, _, h | .i32Load16U _ _, _, h | .i64Load _ _, _, h
  | .i64Load8S _ _, _, h | .i64Load8U _ _, _, h | .i64Load16S _ _, _, h | .i64Load16U _ _, _, h
  | .i64Load32S _ _, _, h | .i64Load32U _ _, _, h | .f32Load _, _, h | .f64Load _, _, h
  | .i32Store16 _ _, _, h | .i64Store8 _ _, _, h | .i64Store16 _ _, _, h
  | .i64Store32 _ _, _, h | .f32Store _, _, h | .f64Store _, _, h | .memorySize, _, h | .memoryGrow, _, h
  | .i32WrapI64 _, _, h | .i64ExtendI32S _, _, h | .i64ExtendI32U _, _, h | .i32Extend8S _, _, h
  | .i32Extend16S _, _, h | .i64Extend8S _, _, h | .i64Extend16S _, _, h | .i64Extend32S _, _, h
  | .f32ConvertI32S, _, h | .f32ConvertI32U, _, h | .f32ConvertI64S, _, h | .f32ConvertI64U, _, h
  | .f64ConvertI32S, _, h | .f64ConvertI32U, _, h | .f64ConvertI64S, _, h | .f64ConvertI64U, _, h
  | .i32TruncF32S _, _, h | .i32TruncF32U _, _, h | .i32TruncF64S _, _, h | .i32TruncF64U _, _, h
  | .i64TruncF32S _, _, h | .i64TruncF32U _, _, h | .i64TruncF64S _, _, h | .i64TruncF64U _, _, h
  | .i32TruncSatF32S _, _, h | .i32TruncSatF32U _, _, h | .i32TruncSatF64S _, _, h
  | .i32TruncSatF64U _, _, h | .i64TruncSatF32S _, _, h | .i64TruncSatF32U _, _, h
  | .i64TruncSatF64S _, _, h | .i64TruncSatF64U _, _, h | .f32DemoteF64, _, h | .f64PromoteF32, _, h
  | .i32ReinterpretF32 _, _, h | .i64ReinterpretF64 _, _, h | .f32ReinterpretI32 _, _, h
  | .f64ReinterpretI64 _, _, h => by cases h

private theorem adaptInstrs_sound (sm : Fir.Wasm.Module) (f : Fir.Wasm.Function)
    (calls : List (Name × Nat))
    (hCalls : ∀ p ∈ calls, FirTalos.callIndex? sm (.declaration p.1) = some p.2)
    (L : FirTalos.LabelContext) : ∀ (xs : List Fir.Wasm.Instruction) (ws : Wasm.Program),
    adaptInstrs (f.params.toList ++ f.locals.toList) calls L xs = some ws →
    FirTalos.instructions sm f L xs = .ok ws
  | [], ws, h => by cases h; simp [FirTalos.instructions, pure, Except.pure]
  | i :: is, ws, h => by
      simp only [adaptInstrs] at h
      cases hi : adaptInstr (f.params.toList ++ f.locals.toList) calls L i with
      | none => simp [hi] at h
      | some w =>
        cases his : adaptInstrs (f.params.toList ++ f.locals.toList) calls L is with
        | none => simp [hi, his] at h
        | some ws' =>
          simp only [hi, his, Option.some.injEq] at h; subst h
          simp [FirTalos.instructions, adaptInstr_sound sm f calls hCalls L i w hi,
            adaptInstrs_sound sm f calls hCalls L is ws' his,
            Bind.bind, Except.bind, pure, Except.pure]
end

theorem adapted_body_of_map {sm : Fir.Wasm.Module} {f : Fir.Wasm.Function} {g : Wasm.Function}
    {prog : Wasm.Program} (calls : List (Name × Nat))
    (hAdapt : FirTalos.function sm f = .ok g)
    (hCalls : ∀ p ∈ calls, FirTalos.callIndex? sm (.declaration p.1) = some p.2)
    (hEq : adaptInstrs (f.params.toList ++ f.locals.toList) calls [] f.body = some prog) :
    g.body = prog ++ FirTalos.functionTerminal sm f :=
  adapted_body_eq hAdapt (adaptInstrs_sound sm f calls hCalls [] f.body prog hEq)

private theorem wp_containerTail_then_return
    {n : Wasm.Module} {g : Wasm.Function}
    {Post : Wasm.Store Unit → List Wasm.Value → Prop}
    {initial : Wasm.Store Unit} {p0 p1 addr cursor endOffset : UInt32}
    {tail : List Wasm.Value}
    (hNP : g.numParams = 2) (hNR : g.results.length = 1)
    (hTail : Wasm.wp n (FirTalos.Binary.ContainerTail.zeroTailBytesProgram 2 4 3)
      (FirTalos.Binary.ContainerTail.zeroTailPost initial
        ⟨[.i32 p0, .i32 p1], [.i32 addr, .i32 endOffset, .i32 cursor], []⟩
        4 addr cursor endOffset)
      initial ⟨[.i32 p0, .i32 p1], [.i32 addr, .i32 endOffset, .i32 cursor], []⟩ {})
    (hPost : Post
      { initial with mem := FirTalos.Binary.ContainerTail.zeroTailFill initial.mem addr cursor endOffset }
      (.i32 addr :: tail)) :
    Wasm.wp n
      (FirTalos.Binary.ContainerTail.zeroTailBytesProgram 2 4 3 ++ [.localGet 2, .ret])
      (FirTalos.Correctness.FunctionBodyPost g ([.i32 p1, .i32 p0] ++ tail) Post)
      initial ⟨[.i32 p0, .i32 p1], [.i32 addr, .i32 endOffset, .i32 cursor], []⟩ {} := by
  let frame : Wasm.Locals :=
    ⟨[.i32 p0, .i32 p1], [.i32 addr, .i32 endOffset, .i32 cursor], []⟩
  let finalFrame : Wasm.Locals :=
    ⟨[.i32 p0, .i32 p1], [.i32 addr, .i32 endOffset, .i32 endOffset], []⟩
  let finalStore : Wasm.Store Unit :=
    { initial with mem := FirTalos.Binary.ContainerTail.zeroTailFill initial.mem addr cursor endOffset }
  have hSet : frame.set? 4 (.i32 endOffset) = some finalFrame := by
    simp [frame, finalFrame, Wasm.Locals.set?]
  have hTailExact : Wasm.wp n (FirTalos.Binary.ContainerTail.zeroTailBytesProgram 2 4 3)
      (fun result => result = .Fallthrough finalStore finalFrame)
      initial frame {} := by
    apply Wasm.wp.conseq (Q := FirTalos.Binary.ContainerTail.zeroTailPost initial frame 4 addr cursor endOffset)
    · intro result resultPost
      rcases resultPost with ⟨locals', hSet', hResult⟩
      have hLocals : locals' = finalFrame := Option.some.inj (hSet'.symm.trans hSet)
      subst locals'
      simpa [finalStore] using hResult
    · simpa [frame] using hTail
  have hSuffix : Wasm.wp n [.localGet 2, .ret]
      (FirTalos.Correctness.FunctionBodyPost g ([.i32 p1, .i32 p0] ++ tail) Post)
      finalStore finalFrame {} := by
    simp [Wasm.wp_localGet_cons, Wasm.wp_ret_cons,
      FirTalos.Correctness.FunctionBodyPost, Wasm.Locals.get, hNP, hNR,
      finalStore, finalFrame]
    exact hPost
  exact FirTalos.Binary.ContainerTail.wp_append_exact_fallthrough hTailExact hSuffix


/-- Explicit-fields wrapper around `wp_when` so `refine wp_when_eq ?_` unifies cleanly
with `{ params := ..., locals := ..., values := .i32 0 :: ... }`. -/
theorem wp_when_eq {n : Wasm.Module} {rest : Wasm.Program} {Q : Wasm.Assertion Unit}
    {st : Wasm.Store Unit} {ps ls vs : List Wasm.Value}
    (next : Wasm.wp n rest Q st { params := ps, locals := ls, values := vs } {}) :
    Wasm.wp n (.iff 0 0 [.unreachable] [] :: rest) Q st
      { params := ps, locals := ls, values := .i32 0 :: vs } {} :=
  wp_when (locals := { params := ps, locals := ls, values := vs }) next

/-- Explicit-fields wrapper around `wp_field`. -/
theorem wp_field_eq {n : Wasm.Module} {rest : Wasm.Program} {Q : Wasm.Assertion Unit}
    {st : Wasm.Store Unit} {ps ls vs : List Wasm.Value} {hdr : Header} {a w : UInt32} {x i : Nat}
    (at_ : HeaderAt st.mem a hdr)
    (local_ : ({ params := ps, locals := ls, values := vs } : Wasm.Locals).get x = some (.i32 a))
    (word : hdr.words[i]? = some w)
    (next : Wasm.wp n rest Q st { params := ps, locals := ls, values := .i32 w :: vs } {}) :
    Wasm.wp n (.localGet x :: .load32 (UInt32.ofNat (4 * i)) :: rest) Q st
      { params := ps, locals := ls, values := vs } {} :=
  wp_field at_ local_ word next

/-- Compact helper: for any `Post`, if `Wasm.wp` of a function's body establishes `FunctionBodyPost`
at `(args.take g.numParams).reverse`, we get `Wasm.TerminatesWith {} n idx b args Post`. -/
theorem terminatesWith_of_wp_closed {n : Wasm.Module} {idx : Nat} {g : Wasm.Function}
    {b : Wasm.Store Unit} {args : List Wasm.Value} {Post : Wasm.Store Unit → List Wasm.Value → Prop}
    (hClosed : n.imports = [])
    (hFound : n.funcs[idx]? = some g)
    (hWp : Wasm.wp n g.body (FunctionBodyPost g args Post) b
      (g.toLocals (args.take g.numParams).reverse) {}) :
    Wasm.TerminatesWith {} n idx b args Post := by
  have hNotImp : n.imports[idx]? = none := by rw [hClosed]; simp
  have hAt : n.funcs[idx - n.imports.length]? = some g := by rw [hClosed]; simpa using hFound
  exact terminatesWith_of_wp_body_at hNotImp hAt hWp

/-- Analogous trap lemma for a closed module (`n.imports = []`): if `Wasm.wp` of the
function body proves `fun c => c = .Trap b' msg`, then `Wasm.run` traps with `b'` and `msg`. -/
theorem run_trap_of_wp_closed {n : Wasm.Module} {idx : Nat} {g : Wasm.Function}
    {b b' : Wasm.Store Unit} {args : List Wasm.Value} {msg : String}
    (hClosed : n.imports = [])
    (hFound : n.funcs[idx]? = some g)
    (hWp : Wasm.wp n g.body (fun c => c = .Trap b' msg) b
      (g.toLocals (args.take g.numParams).reverse) {}) :
    ∃ N, ∀ fuel ≥ N, Wasm.run fuel n idx b args {} = .Trap b' msg := by
  unfold Wasm.wp at hWp
  obtain ⟨N, hN⟩ := hWp
  refine ⟨N, fun fuel hle => ?_⟩
  have hNotImp : n.imports[idx]? = none := by rw [hClosed]; simp
  have hAt : n.funcs[idx - n.imports.length]? = some g := by rw [hClosed]; simpa using hFound
  have hExec : Wasm.exec fuel n b (g.toLocals (args.take g.numParams).reverse) g.body {} = .Trap b' msg :=
    hN fuel hle
  simp only [Wasm.run, hNotImp, hAt, hExec]

/-- Executing `retypeRawObjectResultProgram` followed by any dead tail `rest` returns `raw`
and restores linear memory bit-for-bit whenever `0 < st.mem.pages`. -/
theorem wp_retypeRaw_append {n : Wasm.Module} {rest : Wasm.Program}
    {Q : Wasm.Assertion Unit} {st : Wasm.Store Unit} {ps ls : List Wasm.Value}
    {rawIdx savedIdx resIdx : Nat} {raw : UInt32} {tail : List Wasm.Value}
    {l1 l2 l3 : Wasm.Locals}
    (hPages : 0 < st.mem.pages)
    (h1 : ({ params := ps, locals := ls, values := .i32 raw :: tail } : Wasm.Locals).set?
      rawIdx (.i32 raw) = some l1)
    (h2 : ({ l1 with values := .i32 (st.mem.read32 0) :: tail }).set?
      savedIdx (.i32 (st.mem.read32 0)) = some l2)
    (hGetRaw : ({ l2 with values := .i32 0 :: tail }).get rawIdx = some (.i32 raw))
    (h3 : ({ l2 with values := .i32 raw :: tail }).set? resIdx (.i32 raw) = some l3)
    (hGetSaved : ({ l3 with values := .i32 0 :: tail }).get savedIdx = some (.i32 (st.mem.read32 0)))
    (hGetRes : ({ l3 with values := tail }).get resIdx = some (.i32 raw))
    (hQ : Q (.Return st (.i32 raw :: tail))) :
    Wasm.wp n (retypeRawObjectResultProgram rawIdx savedIdx resIdx ++ rest) Q st
      { params := ps, locals := ls, values := .i32 raw :: tail } {} := by
  have hBound0 : ¬ ((0 : UInt32).toNat + (0 : UInt32).toNat + 4 > st.mem.pages * 65536) := by
    simp; omega
  have hBoundW : ¬ ((0 : UInt32).toNat + (0 : UInt32).toNat + 4 > (st.mem.write32 0 raw).pages * 65536) := by
    simpa [Wasm.Mem.write32] using hBound0
  have hReadSelf : (st.mem.write32 0 raw).read32 0 = raw :=
    ResidentMemoryRel.read32_write32_self st.mem 0 raw
  have hRestore : ((st.mem.write32 0 raw).write32 0 (st.mem.read32 0)) = st.mem :=
    ResidentMemoryRel.write32_restore st.mem 0 raw
  simp only [retypeRawObjectResultProgram, List.cons_append, List.nil_append,
    Wasm.wp_localSet_cons, h1, Wasm.wp_const_cons, Wasm.wp_load32_cons, ite_eq_right hBound0,
    UInt32.add_zero, h2, Wasm.wp_localGet_cons, hGetRaw, Wasm.wp_store32_cons,
    ite_eq_right hBoundW, hReadSelf, h3, hGetSaved, hRestore, hGetRes, Wasm.wp_ret_cons]
  exact hQ

/-- Executing `ResidentAllocator.oomTrapFunction g` writes `oomFrontierMark` to global `g`
and traps with `"unreachable"`. -/
theorem oomTrap_traps {sm : Fir.Wasm.Module} {n : Wasm.Module} {g idx : Nat}
    {gf : Wasm.Function} {b : Wasm.Store Unit} {args : List Wasm.Value}
    (hClosed : n.imports = [])
    (hAdapt : FirTalos.function sm (ResidentAllocator.oomTrapFunction g) = .ok gf)
    (hFound : n.funcs[idx]? = some gf)
    (hGlobal : ∃ v, b.globals.globals[g]? = some v) :
    ∃ N, ∀ fuel ≥ N, Wasm.run fuel n idx b args {} =
      .Trap (setFrontierStore b g ResidentAllocator.oomFrontierMark) "unreachable" := by
  have hBody : gf.body = [.const ResidentAllocator.oomFrontierMark, .globalSet g, .unreachable] ++
      FirTalos.functionTerminal sm (ResidentAllocator.oomTrapFunction g) :=
    adapted_body_eq hAdapt (by
      simp [ResidentAllocator.oomTrapFunction, FirTalos.instructions, FirTalos.instruction,
        Bind.bind, Except.bind, pure, Except.pure])
  refine run_trap_of_wp_closed hClosed hFound ?_
  rw [hBody]
  obtain ⟨v, hv⟩ := hGlobal
  simp only [List.cons_append, Wasm.wp_const_cons, Wasm.wp_globalSet_cons, hv,
    Wasm.wp_unreachable_cons]
  rfl

/-- Concrete memory representation of a valid 64-bit `Nat` (`< 2^64`): either an immediate
tagged word (`≤ maxImmediatePayload`), or a canonical live 1-limb `ObjectKind.natural`
heap object whose 64-bit payload exceeds `maxImmediatePayload`. -/
def Nat64At (mem : Wasm.Mem) (w : Word32) (v : Nat) : Prop :=
  (∃ (h : v ≤ maxImmediatePayload), w = Word32.encodeImmediate v h) ∨
  (maxImmediatePayload < v ∧ v < 2 ^ 64 ∧ w.value % 2 = 0 ∧
    ∃ hdr : Header,
      HeaderAt mem (UInt32.ofNat w.value) hdr ∧
      LiveHeader (UInt32.ofNat w.value) hdr ∧
      hdr.kind = .natural ∧
      hdr.allocationBytes = UInt32.ofNat (headerBytes + naturalLimbBytes) ∧
      hdr.aux0 = bigNaturalMarker ∧
      hdr.aux1 = 1 ∧
      hdr.aux3 = 0 ∧
      (UInt32.ofNat w.value).toNat + headerBytes + naturalLimbBytes ≤ mem.pages * wasmPageBytes ∧
      mem.read32 (UInt32.ofNat w.value + UInt32.ofNat headerBytes) = UInt32.ofNat (v % UInt32.size) ∧
      mem.read32 (UInt32.ofNat w.value + UInt32.ofNat (headerBytes + 4)) = UInt32.ofNat (v / UInt32.size))

/-- Concrete memory representation of a valid multi-limb `Nat` (`≥ 2^64`): a live
`ObjectKind.natural` heap object with `hdr.aux1.toNat ≥ 2` limbs. -/
def NatMultiLimbAt (mem : Wasm.Mem) (w : Word32) : Prop :=
  w.value % 2 = 0 ∧
  ∃ hdr : Header,
    HeaderAt mem (UInt32.ofNat w.value) hdr ∧
    LiveHeader (UInt32.ofNat w.value) hdr ∧
    hdr.kind = .natural ∧
    2 ≤ hdr.aux1.toNat

/-- Concrete memory representation of a valid live UTF-8 `String` object with header `hdr`. -/
structure StringHeaderAt (mem : Wasm.Mem) (w : Word32) (s : String) (hdr : Header) : Prop where
  headerAt : HeaderAt mem (UInt32.ofNat w.value) hdr
  live : LiveHeader (UInt32.ofNat w.value) hdr
  kind : hdr.kind = .string
  marker : hdr.aux0 = stringUtf8Marker
  len : hdr.aux1 = UInt32.ofNat s.utf8ByteSize
  aux2 : hdr.aux2 = 0
  aux3 : hdr.aux3 = 0
  lenFits : s.utf8ByteSize ≤ UInt32.size - (headerBytes + target.heapAlignment)
  short : s.utf8ByteSize ≤ maxImmediatePayload
  allocGe : align8 (headerBytes + s.utf8ByteSize) ≤ hdr.allocationBytes.toNat
  inAddrSpace : (UInt32.ofNat w.value).toNat + hdr.allocationBytes.toNat ≤ UInt32.size
  inPages : (UInt32.ofNat w.value).toNat + hdr.allocationBytes.toNat ≤ mem.pages * wasmPageBytes
  byteAt : ∀ i (hi : i < s.utf8ByteSize),
    mem.bytes ((UInt32.ofNat w.value).toNat + headerBytes + i) = s.toByteArray.data[i]

/-- Existential wrapper hiding the header witness of a live UTF-8 `String`. -/
def StringAt (mem : Wasm.Mem) (w : Word32) (s : String) : Prop :=
  ∃ hdr, StringHeaderAt mem w s hdr

/-- Low 32-bit word of a 64-bit natural `v`. -/
theorem nat64_low_high {v : Nat} (hv : v < 2 ^ 64) :
    v = (UInt32.ofNat (v / UInt32.size)).toNat * UInt32.size +
      (UInt32.ofNat (v % UInt32.size)).toNat := by
  have hU : UInt32.size = 4294967296 := rfl
  have hMod : (UInt32.ofNat (v % UInt32.size)).toNat = v % UInt32.size :=
    UInt32.toNat_ofNat_of_lt' (Nat.mod_lt _ (by change 0 < 4294967296; omega))
  have hDiv : (UInt32.ofNat (v / UInt32.size)).toNat = v / UInt32.size :=
    UInt32.toNat_ofNat_of_lt' (by rw [hU]; omega)
  rw [hMod, hDiv, hU]
  omega

/-- `ResidentNumeric.validateNaturalFunction` succeeds with unchanged store on any `Nat64At`. -/
theorem validateNatural_runs {sm : Fir.Wasm.Module} {n : Wasm.Module} {idx : Nat}
    {gf : Wasm.Function} {b : Wasm.Store Unit} {w : Word32} {v : Nat} {tail : List Wasm.Value}
    (hClosed : n.imports = [])
    (hAdapt : FirTalos.function sm ResidentNumeric.validateNaturalFunction = .ok gf)
    (hFound : n.funcs[idx]? = some gf)
    (hNat : Nat64At b.mem w v) :
    Wasm.TerminatesWith {} n idx b (.i32 (UInt32.ofNat w.value) :: tail)
      (fun b' out => b' = b ∧ out = tail) := by
  have hBody : gf.body = [
      .localGet 0, .const 1, .and,
      .iff 0 0 [.ret] [
        .localGet 0, .const (UInt32.ofNat heapBase), .ltU, .iff 0 0 [.unreachable] [],
        .localGet 0, .const (UInt32.ofNat (target.heapAlignment - 1)), .and, .iff 0 0 [.unreachable] [],
        .localGet 0, .load32 (UInt32.ofNat headerFlagsOffset), .const liveFlag, .and,
          .const 0, .eq, .iff 0 0 [.unreachable] [],
        .localGet 0, .load32 (UInt32.ofNat headerAllocationBytesOffset),
          .const (UInt32.ofNat (headerBytes + naturalLimbBytes)), .eq,
          .const 0, .eq, .iff 0 0 [.unreachable] [],
        .localGet 0, .load32 (UInt32.ofNat headerAux1Offset), .const 1, .eq,
          .const 0, .eq, .iff 0 0 [.unreachable] [],
        .localGet 0, .load32 (UInt32.ofNat headerAux3Offset), .iff 0 0 [.unreachable] [],
        .localGet 0, .load32 (UInt32.ofNat headerKindOffset), .const ObjectKind.natural.code, .eq,
          .const 0, .eq, .iff 0 0 [.unreachable] [],
        .localGet 0, .load32 (UInt32.ofNat headerAux0Offset), .const bigNaturalMarker, .eq,
          .const 0, .eq, .iff 0 0 [.unreachable] [],
        .localGet 0, .load32 (UInt32.ofNat headerFlagsOffset), .const (liveFlag + persistentFlag), .eq,
          .iff 0 0
            [.localGet 0, .load32 (UInt32.ofNat headerRefCountOffset), .iff 0 0 [.unreachable] []]
            [.localGet 0, .load32 (UInt32.ofNat headerFlagsOffset), .const liveFlag, .eq,
              .const 0, .eq, .iff 0 0 [.unreachable] [],
              .localGet 0, .load32 (UInt32.ofNat headerRefCountOffset),
              .const 0, .eq, .iff 0 0 [.unreachable] []],
        .localGet 0, .load32 (UInt32.ofNat (headerBytes + 4)), .const 0, .eq,
          .iff 0 0
            [.localGet 0, .load32 (UInt32.ofNat headerBytes), .const 2147483648, .ltU,
              .iff 0 0 [.unreachable] []]
            [],
        .ret]] ++ FirTalos.functionTerminal sm ResidentNumeric.validateNaturalFunction :=
    adapted_body_of_map [] hAdapt (by simp) rfl
  have hSig := FirTalos.Correctness.function_preserves_signature hAdapt
  have hNP : gf.numParams = 1 := by simp [Wasm.Function.numParams, hSig.1, ResidentNumeric.validateNaturalFunction]
  have hNR : gf.results.length = 0 := by simp [hSig.2.2, ResidentNumeric.validateNaturalFunction]
  have hLoc : gf.locals = [] := by simp [hSig.2.1, ResidentNumeric.validateNaturalFunction]
  refine terminatesWith_of_wp_closed hClosed hFound ?_
  rw [hBody]
  set initL := gf.toLocals ((.i32 (UInt32.ofNat w.value) :: tail).take gf.numParams).reverse
  have hInitEq : initL = { params := [.i32 (UInt32.ofNat w.value)], locals := [], values := [] } := by
    simp [initL, Wasm.Function.toLocals, hNP, hLoc]
  rw [hInitEq]
  have hGet0 : ∀ vs, ({ params := [.i32 (UInt32.ofNat w.value)], locals := [], values := vs } : Wasm.Locals).get 0 =
      some (.i32 (UInt32.ofNat w.value)) := fun _ => rfl
  rcases hNat with ⟨hLe, rfl⟩ | ⟨hGt, hLt64, hEven, hdr, hAt, hLive, hKind, hAlloc, hAux0, hAux1, hAux3, hPages, hLow, hHigh⟩
  · -- Immediate branch: lowest bit is 1
    have hV : (Word32.encodeImmediate v hLe).value = 2 * v + 1 := by
      unfold Word32.encodeImmediate; dsimp only; omega
    have hOdd : (1 &&& UInt32.ofNat (Word32.encodeImmediate v hLe).value) ≠ 0 := by
      intro hZ
      have h1 := congrArg UInt32.toNat hZ
      rw [UInt32.toNat_and, UInt32.toNat_ofNat_of_lt' (by simpa [wordModulus] using (Word32.encodeImmediate v hLe).isLt), hV] at h1
      change 1 &&& (2 * v + 1) = 0 at h1
      rw [Nat.and_comm, Nat.and_one_is_mod] at h1; omega
    simp only [List.cons_append, Wasm.wp_localGet_cons, hGet0, Wasm.wp_const_cons, Wasm.wp_and_cons]
    apply Wasm.wp_iff_cons rfl
    rw [ite_eq_left hOdd]
    simp only [Wasm.wp_ret_cons, FunctionBodyPost, hNP, hNR, List.drop_succ_cons, List.drop_zero,
      List.take_zero, List.nil_append]
    exact ⟨trivial, trivial⟩
  · -- 1-limb heap natural branch: lowest bit is 0
    set a := UInt32.ofNat w.value
    have hBit0 : (1 &&& a) = 0 := by
      apply UInt32.toNat_inj.mp
      rw [UInt32.toNat_and, UInt32.toNat_ofNat_of_lt' (by simpa [wordModulus] using w.isLt)]
      change 1 &&& w.value = 0
      rw [Nat.and_comm, Nat.and_one_is_mod]; exact hEven
    have hAligned : (UInt32.ofNat (target.heapAlignment - 1) &&& a) = 0 := by
      rw [UInt32.and_comm]; exact hLive.aligned
    have hGet0' : ∀ vs, ({ params := [.i32 a], locals := [], values := vs } : Wasm.Locals).get 0 = some (.i32 a) := fun _ => rfl
    have hNotLtBase : ¬ (a < UInt32.ofNat heapBase) := by
      have hBase : heapBase ≤ a.toNat := hLive.base
      have hB : (UInt32.ofNat heapBase).toNat = heapBase := by decide
      rw [UInt32.lt_iff_toNat_lt, hB]; omega
    have hFlagsEq : hdr.flags = liveFlag ∨ hdr.flags = liveFlag + persistentFlag := by
      cases hp : hdr.persistent
      · left; unfold Header.flags; rw [hLive.live, hp]; decide
      · right; unfold Header.flags; rw [hLive.live, hp]; decide
    have hLiveAnd : (liveFlag &&& hdr.flags) ≠ 0 := by
      rcases hFlagsEq with hF | hF <;> rw [hF] <;> decide
    have hKindCode : hdr.kind.code = ObjectKind.natural.code := congrArg ObjectKind.code hKind
    have hW0 : hdr.words[0]? = some hdr.kind.code := rfl
    have hW1 : hdr.words[1]? = some hdr.flags := rfl
    have hW2 : hdr.words[2]? = some hdr.refCount := rfl
    have hW3 : hdr.words[3]? = some hdr.allocationBytes := rfl
    have hW4 : hdr.words[4]? = some hdr.aux0 := rfl
    have hW5 : hdr.words[5]? = some hdr.aux1 := rfl
    have hW7 : hdr.words[7]? = some hdr.aux3 := rfl
    simp only [List.cons_append, Wasm.wp_localGet_cons, hGet0', Wasm.wp_const_cons, Wasm.wp_and_cons, hBit0]
    apply Wasm.wp_iff_cons rfl
    rw [ite_eq_right (by decide)]
    simp only [Wasm.wp_localGet_cons, hGet0', Wasm.wp_const_cons, Wasm.wp_ltU_cons,
      ite_eq_right hNotLtBase]
    refine wp_when_eq ?_
    simp only [Wasm.wp_localGet_cons, hGet0', Wasm.wp_const_cons, Wasm.wp_and_cons, hAligned]
    refine wp_when_eq ?_
    refine wp_field_eq (i := 1) hAt (hGet0' []) hW1 ?_
    simp only [Wasm.wp_const_cons, Wasm.wp_and_cons, Wasm.wp_eq_cons, ite_eq_right hLiveAnd]
    refine wp_when_eq ?_
    refine wp_field_eq (i := 3) hAt (hGet0' []) hW3 ?_
    simp only [Wasm.wp_const_cons, Wasm.wp_eq_cons, hAlloc, ↓reduceIte]
    refine wp_when_eq ?_
    refine wp_field_eq (i := 5) hAt (hGet0' []) hW5 ?_
    simp only [Wasm.wp_const_cons, Wasm.wp_eq_cons, hAux1, ↓reduceIte]
    refine wp_when_eq ?_
    refine wp_field_eq (i := 7) hAt (hGet0' []) hW7 ?_
    rw [hAux3]
    refine wp_when_eq ?_
    refine wp_field_eq (i := 0) hAt (hGet0' []) hW0 ?_
    simp only [Wasm.wp_const_cons, Wasm.wp_eq_cons, hKindCode, ↓reduceIte]
    refine wp_when_eq ?_
    refine wp_field_eq (i := 4) hAt (hGet0' []) hW4 ?_
    simp only [Wasm.wp_const_cons, Wasm.wp_eq_cons, hAux0, ↓reduceIte]
    refine wp_when_eq ?_
    -- Ordinary vs persistent refcount branch
    refine wp_field_eq (i := 1) hAt (hGet0' []) hW1 ?_
    simp only [Wasm.wp_const_cons, Wasm.wp_eq_cons]
    have hAfterRC : ∀ (Q' : Wasm.Assertion Unit),
        (∀ st' vs, Q' (.Return st' vs) =
          FunctionBodyPost gf (.i32 a :: tail) (fun b' out => b' = b ∧ out = tail) (.Return st' vs)) →
        Wasm.wp n [
        .localGet 0, .load32 (UInt32.ofNat (headerBytes + 4)), .const 0, .eq,
        .iff 0 0
          [.localGet 0, .load32 (UInt32.ofNat headerBytes), .const 2147483648, .ltU,
            .iff 0 0 [.unreachable] []]
          [],
        .ret]
        Q' b { params := [.i32 a], locals := [], values := [] } {} := by
      intro Q' hQRet
      have hInHi : ¬ (a.toNat + (UInt32.ofNat (headerBytes + 4)).toNat + 4 > b.mem.pages * 65536) := by
        have h36 : (UInt32.ofNat (headerBytes + 4)).toNat = 36 := by decide
        rw [h36]; unfold headerBytes naturalLimbBytes wasmPageBytes at hPages; omega
      have hInLo : ¬ (a.toNat + (UInt32.ofNat headerBytes).toNat + 4 > b.mem.pages * 65536) := by
        have h32 : (UInt32.ofNat headerBytes).toNat = 32 := by decide
        rw [h32]; unfold headerBytes naturalLimbBytes wasmPageBytes at hPages; omega
      simp only [Wasm.wp_localGet_cons, hGet0', Wasm.wp_load32_cons, ite_eq_right hInHi, hHigh,
        Wasm.wp_const_cons, Wasm.wp_eq_cons]
      apply Wasm.wp_iff_cons rfl
      by_cases hHi0 : UInt32.ofNat (v / UInt32.size) = 0
      · rw [ite_eq_left (by simp [hHi0])]
        have hU : UInt32.size = 4294967296 := rfl
        have hDiv0 : v / UInt32.size = 0 := by
          have := congrArg UInt32.toNat hHi0
          rw [UInt32.toNat_ofNat_of_lt' (by rw [hU]; omega)] at this
          exact this
        have hModEq : v % UInt32.size = v := Nat.mod_eq_of_lt (by rw [hU] at *; omega)
        have hNotSmall : ¬ (UInt32.ofNat (v % UInt32.size) < 2147483648) := by
          rw [hModEq, UInt32.lt_iff_toNat_lt, UInt32.toNat_ofNat_of_lt' (by rw [hU] at *; omega)]
          unfold maxImmediatePayload at hGt; change ¬ (v < 2147483648); omega
        simp only [Wasm.wp_localGet_cons, hGet0', Wasm.wp_load32_cons, ite_eq_right hInLo, hLow,
          Wasm.wp_const_cons, Wasm.wp_ltU_cons, ite_eq_right hNotSmall]
        refine wp_when_eq ?_
        rw [Wasm.wp_nil]
        simp only [List.take_zero, List.drop_zero, List.nil_append, Wasm.wp_ret_cons, hQRet,
          FunctionBodyPost, hNP, hNR, List.drop_succ_cons, List.drop_zero]
        exact ⟨trivial, trivial⟩
      · rw [ite_eq_right (by simp [hHi0])]
        rw [Wasm.wp_nil]
        simp only [List.take_zero, List.drop_zero, List.nil_append, Wasm.wp_ret_cons, hQRet,
          FunctionBodyPost, hNP, hNR, List.drop_succ_cons, List.drop_zero]
        exact ⟨trivial, trivial⟩
    apply Wasm.wp_iff_cons rfl
    cases hp : hdr.persistent with
    | true =>
      have hFl : hdr.flags = liveFlag + persistentFlag := by
        unfold Header.flags; rw [hLive.live, hp]; decide
      have hRc : hdr.refCount = 0 := hLive.count.mp hp
      rw [hFl, ite_eq_left (by decide)]
      refine wp_field_eq (i := 2) hAt (hGet0' []) (hRc ▸ hW2) ?_
      refine wp_when_eq ?_
      rw [Wasm.wp_nil]
      exact hAfterRC _ (fun _ _ => rfl)
    | false =>
      have hFl : hdr.flags = liveFlag := by
        unfold Header.flags; rw [hLive.live, hp]; decide
      have hRcNe : hdr.refCount ≠ 0 := fun z => by simp [hLive.count.mpr z] at hp
      rw [hFl, ite_eq_right (by decide)]
      refine wp_field_eq (i := 1) hAt (hGet0' []) (hFl ▸ hW1) ?_
      simp only [Wasm.wp_const_cons, Wasm.wp_eq_cons, ↓reduceIte]
      refine wp_when_eq ?_
      refine wp_field_eq (i := 2) hAt (hGet0' []) hW2 ?_
      simp only [Wasm.wp_const_cons, Wasm.wp_eq_cons, ite_eq_right hRcNe]
      refine wp_when_eq ?_
      rw [Wasm.wp_nil]
      exact hAfterRC _ (fun _ _ => rfl)

/-- **Bug-witness execution lemma**: on ANY valid live multi-limb `Nat` (`hdr.aux1.toNat ≥ 2`,
i.e., `n ≥ 2^64`), `ResidentNumeric.validateNaturalFunction` traps unmarked (`"unreachable"`)
with store `b` completely unchanged — NOT marking `oomFrontierMark`! -/
theorem validateNatural_multilimb_traps {sm : Fir.Wasm.Module} {n : Wasm.Module} {idx : Nat}
    {gf : Wasm.Function} {b : Wasm.Store Unit} {w : Word32} {tail : List Wasm.Value}
    (hClosed : n.imports = [])
    (hAdapt : FirTalos.function sm ResidentNumeric.validateNaturalFunction = .ok gf)
    (hFound : n.funcs[idx]? = some gf)
    (hMulti : NatMultiLimbAt b.mem w) :
    ∃ N, ∀ fuel ≥ N, Wasm.run fuel n idx b (.i32 (UInt32.ofNat w.value) :: tail) {} =
      .Trap b "unreachable" := by
  obtain ⟨hEven, hdr, hAt, hLive, _, hGe2⟩ := hMulti
  have hBody : gf.body = [
      .localGet 0, .const 1, .and,
      .iff 0 0 [.ret] [
        .localGet 0, .const (UInt32.ofNat heapBase), .ltU, .iff 0 0 [.unreachable] [],
        .localGet 0, .const (UInt32.ofNat (target.heapAlignment - 1)), .and, .iff 0 0 [.unreachable] [],
        .localGet 0, .load32 (UInt32.ofNat headerFlagsOffset), .const liveFlag, .and,
          .const 0, .eq, .iff 0 0 [.unreachable] [],
        .localGet 0, .load32 (UInt32.ofNat headerAllocationBytesOffset),
          .const (UInt32.ofNat (headerBytes + naturalLimbBytes)), .eq,
          .const 0, .eq, .iff 0 0 [.unreachable] [],
        .localGet 0, .load32 (UInt32.ofNat headerAux1Offset), .const 1, .eq,
          .const 0, .eq, .iff 0 0 [.unreachable] [],
        .localGet 0, .load32 (UInt32.ofNat headerAux3Offset), .iff 0 0 [.unreachable] [],
        .localGet 0, .load32 (UInt32.ofNat headerKindOffset), .const ObjectKind.natural.code, .eq,
          .const 0, .eq, .iff 0 0 [.unreachable] [],
        .localGet 0, .load32 (UInt32.ofNat headerAux0Offset), .const bigNaturalMarker, .eq,
          .const 0, .eq, .iff 0 0 [.unreachable] [],
        .localGet 0, .load32 (UInt32.ofNat headerFlagsOffset), .const (liveFlag + persistentFlag), .eq,
          .iff 0 0
            [.localGet 0, .load32 (UInt32.ofNat headerRefCountOffset), .iff 0 0 [.unreachable] []]
            [.localGet 0, .load32 (UInt32.ofNat headerFlagsOffset), .const liveFlag, .eq,
              .const 0, .eq, .iff 0 0 [.unreachable] [],
              .localGet 0, .load32 (UInt32.ofNat headerRefCountOffset),
              .const 0, .eq, .iff 0 0 [.unreachable] []],
        .localGet 0, .load32 (UInt32.ofNat (headerBytes + 4)), .const 0, .eq,
          .iff 0 0
            [.localGet 0, .load32 (UInt32.ofNat headerBytes), .const 2147483648, .ltU,
              .iff 0 0 [.unreachable] []]
            [],
        .ret]] ++ FirTalos.functionTerminal sm ResidentNumeric.validateNaturalFunction :=
    adapted_body_of_map [] hAdapt (by simp) rfl
  have hSig := FirTalos.Correctness.function_preserves_signature hAdapt
  have hNP : gf.numParams = 1 := by simp [Wasm.Function.numParams, hSig.1, ResidentNumeric.validateNaturalFunction]
  have hLoc : gf.locals = [] := by simp [hSig.2.1, ResidentNumeric.validateNaturalFunction]
  refine run_trap_of_wp_closed hClosed hFound ?_
  rw [hBody]
  set a := UInt32.ofNat w.value
  have hInitEq : gf.toLocals ((.i32 a :: tail).take gf.numParams).reverse =
      { params := [.i32 a], locals := [], values := [] } := by
    simp [Wasm.Function.toLocals, hNP, hLoc]
  rw [hInitEq]
  have hGet0' : ∀ vs, ({ params := [.i32 a], locals := [], values := vs } : Wasm.Locals).get 0 = some (.i32 a) := fun _ => rfl
  have hBit0 : (1 &&& a) = 0 := by
    apply UInt32.toNat_inj.mp
    rw [UInt32.toNat_and, UInt32.toNat_ofNat_of_lt' (by simpa [wordModulus] using w.isLt)]
    change 1 &&& w.value = 0
    rw [Nat.and_comm, Nat.and_one_is_mod]; exact hEven
  have hAligned : (UInt32.ofNat (target.heapAlignment - 1) &&& a) = 0 := by
    rw [UInt32.and_comm]; exact hLive.aligned
  have hNotLtBase : ¬ (a < UInt32.ofNat heapBase) := by
    have hBase : heapBase ≤ a.toNat := hLive.base
    have hB : (UInt32.ofNat heapBase).toNat = heapBase := by decide
    rw [UInt32.lt_iff_toNat_lt, hB]; omega
  have hLiveAnd : (liveFlag &&& hdr.flags) ≠ 0 := by
    cases hp : hdr.persistent <;> (unfold Header.flags; rw [hLive.live, hp]; decide)
  have hW1 : hdr.words[1]? = some hdr.flags := rfl
  have hW3 : hdr.words[3]? = some hdr.allocationBytes := rfl
  have hW5 : hdr.words[5]? = some hdr.aux1 := rfl
  have hAux1Ne : hdr.aux1 ≠ 1 := fun h => by
    have := congrArg UInt32.toNat h; simp at this; omega
  simp only [List.cons_append, Wasm.wp_localGet_cons, hGet0', Wasm.wp_const_cons, Wasm.wp_and_cons, hBit0]
  apply Wasm.wp_iff_cons rfl
  rw [ite_eq_right (by decide)]
  simp only [Wasm.wp_localGet_cons, hGet0', Wasm.wp_const_cons, Wasm.wp_ltU_cons,
    ite_eq_right hNotLtBase]
  refine wp_when_eq ?_
  simp only [Wasm.wp_localGet_cons, hGet0', Wasm.wp_const_cons, Wasm.wp_and_cons, hAligned]
  refine wp_when_eq ?_
  refine wp_field_eq (i := 1) hAt (hGet0' []) hW1 ?_
  simp only [Wasm.wp_const_cons, Wasm.wp_and_cons, Wasm.wp_eq_cons, ite_eq_right hLiveAnd]
  refine wp_when_eq ?_
  refine wp_field_eq (i := 3) hAt (hGet0' []) hW3 ?_
  simp only [Wasm.wp_const_cons, Wasm.wp_eq_cons]
  by_cases hAllocEq : hdr.allocationBytes = UInt32.ofNat (headerBytes + naturalLimbBytes)
  · rw [ite_eq_left hAllocEq]
    simp only [show (1 : UInt32) ≠ 0 by decide, ↓reduceIte]
    refine wp_when_eq ?_
    refine wp_field_eq (i := 5) hAt (hGet0' []) hW5 ?_
    simp only [Wasm.wp_const_cons, Wasm.wp_eq_cons, ite_eq_right hAux1Ne, ↓reduceIte]
    apply Wasm.wp_iff_cons rfl
    rw [ite_eq_left (by decide)]
    simp only [Wasm.wp_unreachable_cons]
  · rw [ite_eq_right hAllocEq]
    simp only [↓reduceIte]
    apply Wasm.wp_iff_cons rfl
    rw [ite_eq_left (by decide)]
    simp only [Wasm.wp_unreachable_cons]

/-- `ResidentNumeric.naturalLowFunction` returns `v % 2^32` with unchanged store on `Nat64At`. -/
theorem naturalLow_runs {sm : Fir.Wasm.Module} {n : Wasm.Module} {idx : Nat}
    {gf : Wasm.Function} {b : Wasm.Store Unit} {w : Word32} {v : Nat} {tail : List Wasm.Value}
    (hClosed : n.imports = [])
    (hAdapt : FirTalos.function sm ResidentNumeric.naturalLowFunction = .ok gf)
    (hFound : n.funcs[idx]? = some gf)
    (hNat : Nat64At b.mem w v) :
    Wasm.TerminatesWith {} n idx b (.i32 (UInt32.ofNat w.value) :: tail)
      (fun b' out => b' = b ∧ out = .i32 (UInt32.ofNat (v % UInt32.size)) :: tail) := by
  have hBody : gf.body = [
      .localGet 0, .const 1, .and,
      .iff 0 0
        [.localGet 0, .const 1, .shrU, .ret]
        [.localGet 0, .load32 (UInt32.ofNat headerBytes), .ret]] ++
      FirTalos.functionTerminal sm ResidentNumeric.naturalLowFunction :=
    adapted_body_of_map [] hAdapt (by simp) rfl
  have hSig := FirTalos.Correctness.function_preserves_signature hAdapt
  have hNP : gf.numParams = 1 := by simp [Wasm.Function.numParams, hSig.1, ResidentNumeric.naturalLowFunction]
  have hNR : gf.results.length = 1 := by simp [hSig.2.2, ResidentNumeric.naturalLowFunction]
  have hLoc : gf.locals = [] := by simp [hSig.2.1, ResidentNumeric.naturalLowFunction]
  refine terminatesWith_of_wp_closed hClosed hFound ?_
  rw [hBody]
  set a := UInt32.ofNat w.value
  have hInitEq : gf.toLocals ((.i32 a :: tail).take gf.numParams).reverse =
      { params := [.i32 a], locals := [], values := [] } := by
    simp [Wasm.Function.toLocals, hNP, hLoc]
  rw [hInitEq]
  have hGet0' : ∀ vs, ({ params := [.i32 a], locals := [], values := vs } : Wasm.Locals).get 0 = some (.i32 a) := fun _ => rfl
  rcases hNat with ⟨hLe, rfl⟩ | ⟨_, _, hEven, hdr, _, _, _, _, _, _, _, hPages, hLow, _⟩
  · have hV : (Word32.encodeImmediate v hLe).value = 2 * v + 1 := by
      unfold Word32.encodeImmediate; dsimp only; omega
    have hOdd : (1 &&& a) ≠ 0 := by
      intro hZ; have h1 := congrArg UInt32.toNat hZ
      rw [UInt32.toNat_and, UInt32.toNat_ofNat_of_lt' (by simpa [wordModulus] using (Word32.encodeImmediate v hLe).isLt), hV] at h1
      change 1 &&& (2 * v + 1) = 0 at h1; rw [Nat.and_comm, Nat.and_one_is_mod] at h1; omega
    have hShr : a >>> (1 % 32) = UInt32.ofNat (v % UInt32.size) := by
      rw [show (1 : UInt32) % 32 = 1 by decide]
      apply UInt32.toNat_inj.mp
      rw [UInt32.toNat_shiftRight, UInt32.toNat_ofNat_of_lt' (by simpa [wordModulus] using (Word32.encodeImmediate v hLe).isLt),
        hV, UInt32.toNat_ofNat_of_lt' (Nat.mod_lt _ (by change 0 < 4294967296; omega))]
      change (2 * v + 1) >>> 1 = v % UInt32.size
      have hU : UInt32.size = 4294967296 := rfl
      rw [Nat.shiftRight_eq_div_pow, hU]; unfold maxImmediatePayload at hLe; omega
    simp only [List.cons_append, Wasm.wp_localGet_cons, hGet0', Wasm.wp_const_cons, Wasm.wp_and_cons]
    apply Wasm.wp_iff_cons rfl
    rw [ite_eq_left hOdd]
    simp only [Wasm.wp_localGet_cons, hGet0', Wasm.wp_const_cons, Wasm.wp_shrU_cons, hShr,
      Wasm.wp_ret_cons, FunctionBodyPost, hNP, hNR, List.drop_succ_cons, List.drop_zero,
      List.take_succ_cons, List.take_zero, List.cons_append, List.nil_append]
    exact ⟨trivial, trivial⟩
  · have hBit0 : (1 &&& a) = 0 := by
      apply UInt32.toNat_inj.mp
      rw [UInt32.toNat_and, UInt32.toNat_ofNat_of_lt' (by simpa [wordModulus] using w.isLt)]
      change 1 &&& w.value = 0; rw [Nat.and_comm, Nat.and_one_is_mod]; exact hEven
    have hInLo : ¬ (a.toNat + (UInt32.ofNat headerBytes).toNat + 4 > b.mem.pages * 65536) := by
      have h32 : (UInt32.ofNat headerBytes).toNat = 32 := by decide
      have hB : headerBytes = 32 := rfl; have hNL : naturalLimbBytes = 8 := rfl
      have hP : wasmPageBytes = 65536 := rfl
      dsimp only [a]; rw [h32]; rw [hB, hNL, hP] at hPages; omega
    have hLow' : b.mem.read32 (a + UInt32.ofNat headerBytes) = UInt32.ofNat (v % UInt32.size) := hLow
    simp only [List.cons_append, Wasm.wp_localGet_cons, hGet0', Wasm.wp_const_cons, Wasm.wp_and_cons, hBit0]
    apply Wasm.wp_iff_cons rfl
    rw [ite_eq_right (by decide)]
    simp only [Wasm.wp_localGet_cons, hGet0', Wasm.wp_load32_cons, ite_eq_right hInLo, hLow',
      Wasm.wp_ret_cons, FunctionBodyPost, hNP, hNR, List.drop_succ_cons, List.drop_zero,
      List.take_succ_cons, List.take_zero, List.cons_append, List.nil_append]
    exact ⟨trivial, trivial⟩

/-- `ResidentNumeric.naturalHighFunction` returns `v / 2^32` with unchanged store on `Nat64At`. -/
theorem naturalHigh_runs {sm : Fir.Wasm.Module} {n : Wasm.Module} {idx : Nat}
    {gf : Wasm.Function} {b : Wasm.Store Unit} {w : Word32} {v : Nat} {tail : List Wasm.Value}
    (hClosed : n.imports = [])
    (hAdapt : FirTalos.function sm ResidentNumeric.naturalHighFunction = .ok gf)
    (hFound : n.funcs[idx]? = some gf)
    (hNat : Nat64At b.mem w v) :
    Wasm.TerminatesWith {} n idx b (.i32 (UInt32.ofNat w.value) :: tail)
      (fun b' out => b' = b ∧ out = .i32 (UInt32.ofNat (v / UInt32.size)) :: tail) := by
  have hBody : gf.body = [
      .localGet 0, .const 1, .and,
      .iff 0 0
        [.const 0, .ret]
        [.localGet 0, .load32 (UInt32.ofNat (headerBytes + 4)), .ret]] ++
      FirTalos.functionTerminal sm ResidentNumeric.naturalHighFunction :=
    adapted_body_of_map [] hAdapt (by simp) rfl
  have hSig := FirTalos.Correctness.function_preserves_signature hAdapt
  have hNP : gf.numParams = 1 := by simp [Wasm.Function.numParams, hSig.1, ResidentNumeric.naturalHighFunction]
  have hNR : gf.results.length = 1 := by simp [hSig.2.2, ResidentNumeric.naturalHighFunction]
  have hLoc : gf.locals = [] := by simp [hSig.2.1, ResidentNumeric.naturalHighFunction]
  refine terminatesWith_of_wp_closed hClosed hFound ?_
  rw [hBody]
  set a := UInt32.ofNat w.value
  have hInitEq : gf.toLocals ((.i32 a :: tail).take gf.numParams).reverse =
      { params := [.i32 a], locals := [], values := [] } := by
    simp [Wasm.Function.toLocals, hNP, hLoc]
  rw [hInitEq]
  have hGet0' : ∀ vs, ({ params := [.i32 a], locals := [], values := vs } : Wasm.Locals).get 0 = some (.i32 a) := fun _ => rfl
  rcases hNat with ⟨hLe, rfl⟩ | ⟨_, _, hEven, hdr, _, _, _, _, _, _, _, hPages, _, hHigh⟩
  · have hV : (Word32.encodeImmediate v hLe).value = 2 * v + 1 := by
      unfold Word32.encodeImmediate; dsimp only; omega
    have hOdd : (1 &&& a) ≠ 0 := by
      intro hZ; have h1 := congrArg UInt32.toNat hZ
      rw [UInt32.toNat_and, UInt32.toNat_ofNat_of_lt' (by simpa [wordModulus] using (Word32.encodeImmediate v hLe).isLt), hV] at h1
      change 1 &&& (2 * v + 1) = 0 at h1; rw [Nat.and_comm, Nat.and_one_is_mod] at h1; omega
    have hDiv0 : v / UInt32.size = 0 := by
      have hU : UInt32.size = 4294967296 := rfl; rw [hU]; unfold maxImmediatePayload at hLe; omega
    simp only [List.cons_append, Wasm.wp_localGet_cons, hGet0', Wasm.wp_const_cons, Wasm.wp_and_cons]
    apply Wasm.wp_iff_cons rfl
    rw [ite_eq_left hOdd]
    simp only [Wasm.wp_const_cons, Wasm.wp_ret_cons, FunctionBodyPost, hNP, hNR, hDiv0,
      List.drop_succ_cons, List.drop_zero, List.take_succ_cons, List.take_zero,
      List.cons_append, List.nil_append]
    exact ⟨trivial, rfl⟩
  · have hBit0 : (1 &&& a) = 0 := by
      apply UInt32.toNat_inj.mp
      rw [UInt32.toNat_and, UInt32.toNat_ofNat_of_lt' (by simpa [wordModulus] using w.isLt)]
      change 1 &&& w.value = 0; rw [Nat.and_comm, Nat.and_one_is_mod]; exact hEven
    have hInHi : ¬ (a.toNat + (UInt32.ofNat (headerBytes + 4)).toNat + 4 > b.mem.pages * 65536) := by
      have h36 : (UInt32.ofNat (headerBytes + 4)).toNat = 36 := by decide
      have hB : headerBytes = 32 := rfl; have hNL : naturalLimbBytes = 8 := rfl
      have hP : wasmPageBytes = 65536 := rfl
      dsimp only [a]; rw [h36]; rw [hB, hNL, hP] at hPages; omega
    have hHigh' : b.mem.read32 (a + UInt32.ofNat (headerBytes + 4)) = UInt32.ofNat (v / UInt32.size) := hHigh
    simp only [List.cons_append, Wasm.wp_localGet_cons, hGet0', Wasm.wp_const_cons, Wasm.wp_and_cons, hBit0]
    apply Wasm.wp_iff_cons rfl
    rw [ite_eq_right (by decide)]
    simp only [Wasm.wp_localGet_cons, hGet0', Wasm.wp_load32_cons, ite_eq_right hInHi, hHigh',
      Wasm.wp_ret_cons, FunctionBodyPost, hNP, hNR, List.drop_succ_cons, List.drop_zero,
      List.take_succ_cons, List.take_zero, List.cons_append, List.nil_append]
    exact ⟨trivial, trivial⟩

/-- Pure arithmetic identity matching `expectedAllocationFunction` (both String and ByteArray). -/
private theorem expectedAllocation_arith {cnt : Nat}
    (hFits : cnt ≤ UInt32.size - (headerBytes + target.heapAlignment)) :
    let c : UInt32 := UInt32.ofNat cnt
    let a0 : UInt32 := UInt32.ofNat (headerBytes + target.heapAlignment - 1) + c
    let u : UInt32 := a0 >>> (3 % 32)
    let a1 : UInt32 := u + u
    let a2 : UInt32 := a1 + a1
    let a3 : UInt32 := a2 + a2
    ¬ (a0 < c) ∧ a3 = UInt32.ofNat (align8 (headerBytes + cnt)) := by
  have hB : headerBytes = 32 := rfl
  have hA : target.heapAlignment = 8 := rfl
  have hU : UInt32.size = 4294967296 := rfl
  have h3 : (3 : UInt32) % 32 = 3 := by decide
  rw [h3]
  have hc : (UInt32.ofNat cnt).toNat = cnt := UInt32.toNat_ofNat_of_lt' (by omega)
  have ha0 : (UInt32.ofNat (headerBytes + target.heapAlignment - 1) + UInt32.ofNat cnt).toNat =
      cnt + 39 := by
    rw [UInt32.toNat_add, hc, UInt32.toNat_ofNat_of_lt' (by omega), Nat.mod_eq_of_lt (by omega)]; omega
  have hu : ((UInt32.ofNat (headerBytes + target.heapAlignment - 1) + UInt32.ofNat cnt) >>> 3).toNat =
      (cnt + 39) / 8 := by
    rw [UInt32.toNat_shiftRight, ha0]; change (cnt + 39) >>> 3 = _; rw [Nat.shiftRight_eq_div_pow]
  refine ⟨?_, ?_⟩
  · rw [UInt32.lt_iff_toNat_lt, ha0, hc]; omega
  · apply UInt32.toNat_inj.mp
    have hAlign : align8 (headerBytes + cnt) = ((cnt + 39) / 8) * 8 := by
      unfold align8; omega
    have hAlignLt : ((cnt + 39) / 8) * 8 < UInt32.size := by omega
    rw [UInt32.toNat_ofNat_of_lt' (by rw [hAlign]; exact hAlignLt), hAlign]
    rw [UInt32.toNat_add, UInt32.toNat_add, UInt32.toNat_add, hu]
    omega

/-- `ResidentString.expectedAllocationFunction` returns `align8 (32 + cnt)` with unchanged store. -/
theorem stringExpectedAllocation_runs {sm : Fir.Wasm.Module} {n : Wasm.Module} {idx : Nat}
    {gf : Wasm.Function} {b : Wasm.Store Unit} {cnt : Nat} {tail : List Wasm.Value}
    (hClosed : n.imports = [])
    (hAdapt : FirTalos.function sm ResidentString.expectedAllocationFunction = .ok gf)
    (hFound : n.funcs[idx]? = some gf)
    (hFits : cnt ≤ UInt32.size - (headerBytes + target.heapAlignment)) :
    Wasm.TerminatesWith {} n idx b (.i32 (UInt32.ofNat cnt) :: tail)
      (fun b' out => b' = b ∧ out = .i32 (UInt32.ofNat (align8 (headerBytes + cnt))) :: tail) := by
  have hBody : gf.body = [
      .localGet 0, .const (UInt32.ofNat (headerBytes + target.heapAlignment - 1)), .add,
      .localSet 1,
      .localGet 1, .localGet 0, .ltU, .iff 0 0 [.unreachable] [],
      .localGet 1, .const 3, .shrU, .localSet 2,
      .localGet 2, .localGet 2, .add, .localSet 1,
      .localGet 1, .localGet 1, .add, .localSet 1,
      .localGet 1, .localGet 1, .add, .ret] ++
      FirTalos.functionTerminal sm ResidentString.expectedAllocationFunction :=
    adapted_body_of_map [] hAdapt (by simp) rfl
  have hSig := FirTalos.Correctness.function_preserves_signature hAdapt
  have hNP : gf.numParams = 1 := by simp [Wasm.Function.numParams, hSig.1, ResidentString.expectedAllocationFunction]
  have hNR : gf.results.length = 1 := by simp [hSig.2.2, ResidentString.expectedAllocationFunction]
  have hLoc : gf.locals = [.i32, .i32] := by
    simp [hSig.2.1, ResidentString.expectedAllocationFunction, FirTalos.abiKind, FirTalos.valueType, AbiKind.valueType]
  obtain ⟨hNotLt, hRes⟩ := expectedAllocation_arith hFits
  refine terminatesWith_of_wp_closed hClosed hFound ?_
  rw [hBody]
  have hInitEq : gf.toLocals ((.i32 (UInt32.ofNat cnt) :: tail).take gf.numParams).reverse =
      { params := [.i32 (UInt32.ofNat cnt)], locals := [.i32 0, .i32 0], values := [] } := by
    simp [Wasm.Function.toLocals, hNP, hLoc, Wasm.ValueType.zero]
  rw [hInitEq]
  simp only [List.cons_append, List.nil_append, Wasm.wp_localGet_cons, Wasm.Locals.get,
    List.length_cons, List.length_nil, Wasm.wp_const_cons, Wasm.wp_add_cons,
    Wasm.wp_localSet_cons, Wasm.Locals.set?, List.getElem?_cons_zero,
    List.set_cons_zero, Wasm.wp_ltU_cons, ite_eq_right hNotLt,
    show ¬ (1 < 1) by decide, show 1 < 1 + 2 by decide, show 0 < 1 by decide,
    show 1 - 1 = 0 by decide, ↓reduceIte]
  refine wp_when_eq ?_
  simp only [Wasm.wp_localGet_cons, Wasm.Locals.get, List.length_cons, List.length_nil,
    Wasm.wp_const_cons, Wasm.wp_shrU_cons, Wasm.wp_localSet_cons, Wasm.Locals.set?, Wasm.wp_add_cons,
    List.getElem?_cons_zero, List.getElem?_cons_succ, List.set_cons_zero, List.set_cons_succ,
    show ¬ (1 < 1) by decide, show 1 < 1 + 2 by decide, show ¬ (2 < 1) by decide,
    show 2 < 1 + 2 by decide, show 1 - 1 = 0 by decide, show 2 - 1 = 1 by decide, ↓reduceIte,
    hRes, Wasm.wp_ret_cons, FunctionBodyPost, hNP, hNR, List.drop_succ_cons, List.drop_zero,
    List.take_succ_cons, List.take_zero, List.cons_append, List.nil_append]
  exact ⟨trivial, trivial⟩

/-- `ResidentByteArray.expectedAllocationFunction` returns `align8 (32 + cnt)` with unchanged store. -/
theorem byteArrayExpectedAllocation_runs {sm : Fir.Wasm.Module} {n : Wasm.Module} {idx : Nat}
    {gf : Wasm.Function} {b : Wasm.Store Unit} {cnt : Nat} {tail : List Wasm.Value}
    (hClosed : n.imports = [])
    (hAdapt : FirTalos.function sm ResidentByteArray.expectedAllocationFunction = .ok gf)
    (hFound : n.funcs[idx]? = some gf)
    (hFits : cnt ≤ UInt32.size - (headerBytes + target.heapAlignment)) :
    Wasm.TerminatesWith {} n idx b (.i32 (UInt32.ofNat cnt) :: tail)
      (fun b' out => b' = b ∧ out = .i32 (UInt32.ofNat (align8 (headerBytes + cnt))) :: tail) := by
  have hBody : gf.body = [
      .localGet 0, .const (UInt32.ofNat (headerBytes + target.heapAlignment - 1)), .add,
      .localSet 1,
      .localGet 1, .localGet 0, .ltU, .iff 0 0 [.unreachable] [],
      .localGet 1, .const 3, .shrU, .localSet 2,
      .localGet 2, .localGet 2, .add, .localSet 1,
      .localGet 1, .localGet 1, .add, .localSet 1,
      .localGet 1, .localGet 1, .add, .ret] ++
      FirTalos.functionTerminal sm ResidentByteArray.expectedAllocationFunction :=
    adapted_body_of_map [] hAdapt (by simp) rfl
  have hSig := FirTalos.Correctness.function_preserves_signature hAdapt
  have hNP : gf.numParams = 1 := by simp [Wasm.Function.numParams, hSig.1, ResidentByteArray.expectedAllocationFunction]
  have hNR : gf.results.length = 1 := by simp [hSig.2.2, ResidentByteArray.expectedAllocationFunction]
  have hLoc : gf.locals = [.i32, .i32] := by
    simp [hSig.2.1, ResidentByteArray.expectedAllocationFunction, FirTalos.abiKind, FirTalos.valueType, AbiKind.valueType]
  obtain ⟨hNotLt, hRes⟩ := expectedAllocation_arith hFits
  refine terminatesWith_of_wp_closed hClosed hFound ?_
  rw [hBody]
  have hInitEq : gf.toLocals ((.i32 (UInt32.ofNat cnt) :: tail).take gf.numParams).reverse =
      { params := [.i32 (UInt32.ofNat cnt)], locals := [.i32 0, .i32 0], values := [] } := by
    simp [Wasm.Function.toLocals, hNP, hLoc, Wasm.ValueType.zero]
  rw [hInitEq]
  simp only [List.cons_append, List.nil_append, Wasm.wp_localGet_cons, Wasm.Locals.get,
    List.length_cons, List.length_nil, Wasm.wp_const_cons, Wasm.wp_add_cons,
    Wasm.wp_localSet_cons, Wasm.Locals.set?, List.getElem?_cons_zero,
    List.set_cons_zero, Wasm.wp_ltU_cons, ite_eq_right hNotLt,
    show ¬ (1 < 1) by decide, show 1 < 1 + 2 by decide, show 0 < 1 by decide,
    show 1 - 1 = 0 by decide, ↓reduceIte]
  refine wp_when_eq ?_
  simp only [Wasm.wp_localGet_cons, Wasm.Locals.get, List.length_cons, List.length_nil,
    Wasm.wp_const_cons, Wasm.wp_shrU_cons, Wasm.wp_localSet_cons, Wasm.Locals.set?, Wasm.wp_add_cons,
    List.getElem?_cons_zero, List.getElem?_cons_succ, List.set_cons_zero, List.set_cons_succ,
    show ¬ (1 < 1) by decide, show 1 < 1 + 2 by decide, show ¬ (2 < 1) by decide,
    show 2 < 1 + 2 by decide, show 1 - 1 = 0 by decide, show 2 - 1 = 1 by decide, ↓reduceIte,
    hRes, Wasm.wp_ret_cons, FunctionBodyPost, hNP, hNR, List.drop_succ_cons, List.drop_zero,
    List.take_succ_cons, List.take_zero, List.cons_append, List.nil_append]
  exact ⟨trivial, trivial⟩

/-- `ResidentString.validateFunction` succeeds with unchanged store on any `StringAt`. -/
theorem stringValidate_runs {sm : Fir.Wasm.Module} {n : Wasm.Module} {idx expIdx : Nat}
    {gf gExp : Wasm.Function} {b : Wasm.Store Unit} {w : Word32} {s : String} {tail : List Wasm.Value}
    (hClosed : n.imports = [])
    (hExpCall : FirTalos.callIndex? sm (.declaration ResidentString.expectedAllocationName) = some expIdx)
    (hAdapt : FirTalos.function sm ResidentString.validateFunction = .ok gf)
    (hFound : n.funcs[idx]? = some gf)
    (hExpAdapt : FirTalos.function sm ResidentString.expectedAllocationFunction = .ok gExp)
    (hExpFound : n.funcs[expIdx]? = some gExp)
    (hStr : StringAt b.mem w s) :
    Wasm.TerminatesWith {} n idx b (.i32 (UInt32.ofNat w.value) :: tail)
      (fun b' out => b' = b ∧ out = tail) := by
  obtain ⟨hdr, hStr⟩ := hStr
  have hBody : gf.body = [
      .localGet 0, .const (UInt32.ofNat heapBase), .ltU, .iff 0 0 [.unreachable] [],
      .localGet 0, .const (UInt32.ofNat (target.heapAlignment - 1)), .and, .iff 0 0 [.unreachable] [],
      .localGet 0, .load32 (UInt32.ofNat headerKindOffset), .const ObjectKind.string.code, .eq,
        .const 0, .eq, .iff 0 0 [.unreachable] [],
      .localGet 0, .load32 (UInt32.ofNat headerAux0Offset), .const stringUtf8Marker, .eq,
        .const 0, .eq, .iff 0 0 [.unreachable] [],
      .localGet 0, .load32 (UInt32.ofNat headerAux2Offset), .iff 0 0 [.unreachable] [],
      .localGet 0, .load32 (UInt32.ofNat headerAux3Offset), .iff 0 0 [.unreachable] [],
      .localGet 0, .load32 (UInt32.ofNat headerAux1Offset), .localSet 1,
      .localGet 0, .load32 (UInt32.ofNat headerAllocationBytesOffset), .localGet 1, .call expIdx,
        .ltU, .iff 0 0 [.unreachable] [],
      .localGet 0, .load32 (UInt32.ofNat headerFlagsOffset), .const liveFlag, .eq,
      .iff 0 0
        [.localGet 0, .load32 (UInt32.ofNat headerRefCountOffset), .const 0, .eq,
          .const 0, .eq, .const 0, .eq, .iff 0 0 [.unreachable] [], .ret]
        [.localGet 0, .load32 (UInt32.ofNat headerFlagsOffset), .const (liveFlag + persistentFlag), .eq,
          .const 0, .eq, .iff 0 0 [.unreachable] [],
          .localGet 0, .load32 (UInt32.ofNat headerRefCountOffset), .iff 0 0 [.unreachable] [], .ret]] ++
      FirTalos.functionTerminal sm ResidentString.validateFunction :=
    adapted_body_of_map [(ResidentString.expectedAllocationName, expIdx)] hAdapt
      (by simp [hExpCall]) rfl
  have hSig := FirTalos.Correctness.function_preserves_signature hAdapt
  have hNP : gf.numParams = 1 := by simp [Wasm.Function.numParams, hSig.1, ResidentString.validateFunction]
  have hNR : gf.results.length = 0 := by simp [hSig.2.2, ResidentString.validateFunction]
  have hLoc : gf.locals = [.i32] := by
    simp [hSig.2.1, ResidentString.validateFunction, FirTalos.abiKind, FirTalos.valueType, AbiKind.valueType]
  set a := UInt32.ofNat w.value
  have hNotLtBase : ¬ (a < UInt32.ofNat heapBase) := by
    have hBase : heapBase ≤ a.toNat := hStr.live.base
    have hB : (UInt32.ofNat heapBase).toNat = heapBase := by decide
    rw [UInt32.lt_iff_toNat_lt, hB]; omega
  have hKindCode : hdr.kind.code = ObjectKind.string.code := congrArg ObjectKind.code hStr.kind
  have hNotLtAlloc : ¬ (hdr.allocationBytes < UInt32.ofNat (align8 (headerBytes + s.utf8ByteSize))) := by
    rw [UInt32.lt_iff_toNat_lt]
    have hU : UInt32.size = 4294967296 := rfl
    have hA : target.heapAlignment = 8 := rfl
    have hB : headerBytes = 32 := rfl
    have hAlignLt : align8 (headerBytes + s.utf8ByteSize) < UInt32.size := by
      have := hStr.lenFits; unfold align8; rw [hU, hA, hB] at *; omega
    rw [UInt32.toNat_ofNat_of_lt' hAlignLt]; have := hStr.allocGe; omega
  refine terminatesWith_of_wp_closed hClosed hFound ?_
  rw [hBody]
  have hInitEq : gf.toLocals ((.i32 a :: tail).take gf.numParams).reverse =
      { params := [.i32 a], locals := [.i32 0], values := [] } := by
    simp [Wasm.Function.toLocals, hNP, hLoc, Wasm.ValueType.zero]
  rw [hInitEq]
  have hAt := hStr.headerAt
  have hAligned : (UInt32.ofNat (target.heapAlignment - 1) &&& a) = 0 := by
    rw [UInt32.and_comm]; exact hStr.live.aligned
  have hG0 : ∀ x vs, ({ params := [.i32 a], locals := [x], values := vs } : Wasm.Locals).get 0 = some (.i32 a) :=
    fun _ _ => rfl
  simp only [List.cons_append, Wasm.wp_localGet_cons, hG0, Wasm.wp_const_cons, Wasm.wp_ltU_cons,
    ite_eq_right hNotLtBase]
  refine wp_when_eq ?_
  simp only [Wasm.wp_localGet_cons, hG0, Wasm.wp_const_cons, Wasm.wp_and_cons, hAligned]
  refine wp_when_eq ?_
  refine wp_field_eq (i := 0) hAt (hG0 _ _) rfl ?_
  simp only [Wasm.wp_const_cons, Wasm.wp_eq_cons, hKindCode, ↓reduceIte]
  refine wp_when_eq ?_
  refine wp_field_eq (i := 4) hAt (hG0 _ _) rfl ?_
  simp only [Wasm.wp_const_cons, Wasm.wp_eq_cons, hStr.marker, ↓reduceIte]
  refine wp_when_eq ?_
  refine wp_field_eq (i := 6) hAt (hG0 _ _) rfl ?_
  rw [hStr.aux2]; refine wp_when_eq ?_
  refine wp_field_eq (i := 7) hAt (hG0 _ _) rfl ?_
  rw [hStr.aux3]; refine wp_when_eq ?_
  refine wp_field_eq (i := 5) hAt (hG0 _ _) rfl ?_
  rw [hStr.len]
  simp only [Wasm.wp_localSet_cons, Wasm.Locals.set?, List.length_cons, List.length_nil,
    show ¬ (1 < 1) by decide, show 1 < 1 + 1 by decide, show 1 - 1 = 0 by decide,
    ↓reduceIte, List.set_cons_zero]
  refine wp_field_eq (i := 3) hAt (hG0 _ _) rfl ?_
  simp only [Wasm.wp_localGet_cons, Wasm.Locals.get, List.length_cons, List.length_nil,
    show ¬ (1 < 1) by decide, show 1 < 1 + 1 by decide, show 1 - 1 = 0 by decide,
    ↓reduceIte, List.getElem?_cons_zero]
  refine Wasm.wp_call_tw (stringExpectedAllocation_runs hClosed hExpAdapt hExpFound hStr.lenFits) ?_
  rintro b' vs ⟨rfl, rfl⟩
  simp only [Wasm.wp_ltU_cons, ite_eq_right hNotLtAlloc]
  refine wp_when_eq ?_
  refine wp_field_eq (i := 1) hAt (hG0 _ _) rfl ?_
  simp only [Wasm.wp_const_cons, Wasm.wp_eq_cons]
  apply Wasm.wp_iff_cons rfl
  cases hp : hdr.persistent with
  | false =>
    have hFl : hdr.flags = liveFlag := by unfold Header.flags; rw [hStr.live.live, hp]; decide
    have hRcNe : hdr.refCount ≠ 0 := fun z => by simp [hStr.live.count.mpr z] at hp
    rw [hFl, ite_eq_left (by decide)]
    refine wp_field_eq (i := 2) hAt (hG0 _ _) rfl ?_
    simp only [Wasm.wp_const_cons, Wasm.wp_eq_cons, ite_eq_right hRcNe, ↓reduceIte]
    refine wp_when_eq ?_
    simp only [Wasm.wp_ret_cons, FunctionBodyPost, hNP, hNR, List.drop_succ_cons, List.drop_zero,
      List.take_zero, List.nil_append]
    exact ⟨trivial, trivial⟩
  | true =>
    have hFl : hdr.flags = liveFlag + persistentFlag := by
      unfold Header.flags; rw [hStr.live.live, hp]; decide
    have hRc0 : hdr.refCount = 0 := hStr.live.count.mp hp
    rw [hFl, ite_eq_right (by decide)]
    refine wp_field_eq (i := 1) hAt (hG0 _ _) rfl ?_
    simp only [hFl, Wasm.wp_const_cons, Wasm.wp_eq_cons, ↓reduceIte]
    refine wp_when_eq ?_
    refine wp_field_eq (i := 2) hAt (hG0 _ _) rfl ?_
    rw [hRc0]; refine wp_when_eq ?_
    simp only [Wasm.wp_ret_cons, FunctionBodyPost, hNP, hNR, List.drop_succ_cons, List.drop_zero,
      List.take_zero, List.nil_append]
    exact ⟨trivial, trivial⟩

/-- `ResidentString.byteLengthFunction` returns `s.utf8ByteSize` with unchanged store. -/
theorem byteLength_runs {sm : Fir.Wasm.Module} {n : Wasm.Module} {idx : Nat}
    {gf : Wasm.Function} {b : Wasm.Store Unit} {w : Word32} {s : String} {tail : List Wasm.Value}
    (hClosed : n.imports = [])
    (hAdapt : FirTalos.function sm ResidentString.byteLengthFunction = .ok gf)
    (hFound : n.funcs[idx]? = some gf)
    (hStr : StringAt b.mem w s) :
    Wasm.TerminatesWith {} n idx b (.i32 (UInt32.ofNat w.value) :: tail)
      (fun b' out => b' = b ∧ out = .i32 (UInt32.ofNat s.utf8ByteSize) :: tail) := by
  obtain ⟨hdr, hStr⟩ := hStr
  have hBody : gf.body = [.localGet 0, .load32 (UInt32.ofNat headerAux1Offset), .ret] ++
      FirTalos.functionTerminal sm ResidentString.byteLengthFunction :=
    adapted_body_of_map [] hAdapt (by simp) rfl
  have hSig := FirTalos.Correctness.function_preserves_signature hAdapt
  have hNP : gf.numParams = 1 := by simp [Wasm.Function.numParams, hSig.1, ResidentString.byteLengthFunction]
  have hNR : gf.results.length = 1 := by simp [hSig.2.2, ResidentString.byteLengthFunction]
  have hLoc : gf.locals = [] := by simp [hSig.2.1, ResidentString.byteLengthFunction]
  refine terminatesWith_of_wp_closed hClosed hFound ?_
  rw [hBody]
  have hInitEq : gf.toLocals ((.i32 (UInt32.ofNat w.value) :: tail).take gf.numParams).reverse =
      { params := [.i32 (UInt32.ofNat w.value)], locals := [], values := [] } := by
    simp [Wasm.Function.toLocals, hNP, hLoc]
  rw [hInitEq]
  simp only [List.cons_append]
  refine wp_field_eq (x := 0) (i := 5) hStr.headerAt rfl rfl ?_
  rw [hStr.len]
  simp only [Wasm.wp_ret_cons, FunctionBodyPost, hNP, hNR, List.drop_succ_cons, List.drop_zero,
    List.take_succ_cons, List.take_zero, List.cons_append, List.nil_append]
  exact ⟨trivial, trivial⟩

/-- `ResidentString.utf8WidthFunction` computes `wasmUtf8Width byte` with unchanged store. -/
theorem utf8Width_runs {sm : Fir.Wasm.Module} {n : Wasm.Module} {idx : Nat}
    {gf : Wasm.Function} {b : Wasm.Store Unit} {byte : UInt8} {tail : List Wasm.Value}
    (hClosed : n.imports = [])
    (hAdapt : FirTalos.function sm ResidentString.utf8WidthFunction = .ok gf)
    (hFound : n.funcs[idx]? = some gf) :
    Wasm.TerminatesWith {} n idx b (.i32 byte.toUInt32 :: tail)
      (fun b' out => b' = b ∧ out = .i32 (UInt32.ofNat (wasmUtf8Width byte)) :: tail) := by
  have hBody : gf.body = [
      .localGet 0, .const 128, .ltU, .iff 0 0 [.const 1, .ret] [
        .localGet 0, .const 192, .ltU, .iff 0 0 [.const 1, .ret] [
          .localGet 0, .const 224, .ltU, .iff 0 0 [.const 2, .ret] [
            .localGet 0, .const 240, .ltU, .iff 0 0 [.const 3, .ret] [
              .localGet 0, .const 248, .ltU, .iff 0 0 [.const 4, .ret] [.const 1, .ret]]]]]] ++
      FirTalos.functionTerminal sm ResidentString.utf8WidthFunction :=
    adapted_body_of_map [] hAdapt (by simp) rfl
  have hSig := FirTalos.Correctness.function_preserves_signature hAdapt
  have hNP : gf.numParams = 1 := by simp [Wasm.Function.numParams, hSig.1, ResidentString.utf8WidthFunction]
  have hNR : gf.results.length = 1 := by simp [hSig.2.2, ResidentString.utf8WidthFunction]
  have hLoc : gf.locals = [] := by simp [hSig.2.1, ResidentString.utf8WidthFunction]
  refine terminatesWith_of_wp_closed hClosed hFound ?_
  rw [hBody]
  have hInitEq : gf.toLocals ((.i32 byte.toUInt32 :: tail).take gf.numParams).reverse =
      { params := [.i32 byte.toUInt32], locals := [], values := [] } := by
    simp [Wasm.Function.toLocals, hNP, hLoc]
  rw [hInitEq]
  have hLtU : ∀ k : Nat, k < 256 → ((byte.toUInt32 < UInt32.ofNat k) ↔ byte.toNat < k) := fun k hk => by
    rw [UInt32.lt_iff_toNat_lt, UInt8.toNat_toUInt32, UInt32.toNat_ofNat_of_lt' (by unfold UInt32.size; omega)]
  unfold wasmUtf8Width
  simp only [List.cons_append, Wasm.wp_localGet_cons, Wasm.Locals.get, List.length_cons, List.length_nil,
    show 0 < 1 by decide, ↓reduceIte, List.getElem?_cons_zero, Wasm.wp_const_cons, Wasm.wp_ltU_cons]
  apply Wasm.wp_iff_cons rfl
  by_cases h128 : byte.toNat < 128
  · simp only [h128, ↓reduceIte, show byte.toUInt32 < 128 from (hLtU 128 (by decide)).mpr h128]
    rw [ite_eq_left (by decide)]
    simp only [Wasm.wp_const_cons, Wasm.wp_ret_cons, FunctionBodyPost, hNP, hNR,
      List.drop_succ_cons, List.drop_zero, List.take_succ_cons, List.take_zero, List.cons_append, List.nil_append]
    exact ⟨trivial, rfl⟩
  · simp only [h128, ↓reduceIte, show ¬ (byte.toUInt32 < 128) from mt (hLtU 128 (by decide)).mp h128]
    rw [ite_eq_right (by decide)]
    simp only [Wasm.wp_localGet_cons, Wasm.Locals.get, List.length_cons, List.length_nil,
      show 0 < 1 by decide, ↓reduceIte, List.getElem?_cons_zero, Wasm.wp_const_cons, Wasm.wp_ltU_cons]
    apply Wasm.wp_iff_cons rfl
    by_cases h192 : byte.toNat < 192
    · simp only [h192, ↓reduceIte, show byte.toUInt32 < 192 from (hLtU 192 (by decide)).mpr h192]
      rw [ite_eq_left (by decide)]
      simp only [Wasm.wp_const_cons, Wasm.wp_ret_cons, FunctionBodyPost, hNP, hNR,
        List.drop_succ_cons, List.drop_zero, List.take_succ_cons, List.take_zero, List.cons_append, List.nil_append]
      exact ⟨trivial, rfl⟩
    · simp only [h192, ↓reduceIte, show ¬ (byte.toUInt32 < 192) from mt (hLtU 192 (by decide)).mp h192]
      rw [ite_eq_right (by decide)]
      simp only [Wasm.wp_localGet_cons, Wasm.Locals.get, List.length_cons, List.length_nil,
        show 0 < 1 by decide, ↓reduceIte, List.getElem?_cons_zero, Wasm.wp_const_cons, Wasm.wp_ltU_cons]
      apply Wasm.wp_iff_cons rfl
      by_cases h224 : byte.toNat < 224
      · simp only [h224, ↓reduceIte, show byte.toUInt32 < 224 from (hLtU 224 (by decide)).mpr h224]
        rw [ite_eq_left (by decide)]
        simp only [Wasm.wp_const_cons, Wasm.wp_ret_cons, FunctionBodyPost, hNP, hNR,
          List.drop_succ_cons, List.drop_zero, List.take_succ_cons, List.take_zero, List.cons_append, List.nil_append]
        exact ⟨trivial, rfl⟩
      · simp only [h224, ↓reduceIte, show ¬ (byte.toUInt32 < 224) from mt (hLtU 224 (by decide)).mp h224]
        rw [ite_eq_right (by decide)]
        simp only [Wasm.wp_localGet_cons, Wasm.Locals.get, List.length_cons, List.length_nil,
          show 0 < 1 by decide, ↓reduceIte, List.getElem?_cons_zero, Wasm.wp_const_cons, Wasm.wp_ltU_cons]
        apply Wasm.wp_iff_cons rfl
        by_cases h240 : byte.toNat < 240
        · simp only [h240, ↓reduceIte, show byte.toUInt32 < 240 from (hLtU 240 (by decide)).mpr h240]
          rw [ite_eq_left (by decide)]
          simp only [Wasm.wp_const_cons, Wasm.wp_ret_cons, FunctionBodyPost, hNP, hNR,
            List.drop_succ_cons, List.drop_zero, List.take_succ_cons, List.take_zero, List.cons_append, List.nil_append]
          exact ⟨trivial, rfl⟩
        · simp only [h240, ↓reduceIte, show ¬ (byte.toUInt32 < 240) from mt (hLtU 240 (by decide)).mp h240]
          rw [ite_eq_right (by decide)]
          simp only [Wasm.wp_localGet_cons, Wasm.Locals.get, List.length_cons, List.length_nil,
            show 0 < 1 by decide, ↓reduceIte, List.getElem?_cons_zero, Wasm.wp_const_cons, Wasm.wp_ltU_cons]
          apply Wasm.wp_iff_cons rfl
          by_cases h248 : byte.toNat < 248
          · simp only [h248, ↓reduceIte, show byte.toUInt32 < 248 from (hLtU 248 (by decide)).mpr h248]
            rw [ite_eq_left (by decide)]
            simp only [Wasm.wp_const_cons, Wasm.wp_ret_cons, FunctionBodyPost, hNP, hNR,
              List.drop_succ_cons, List.drop_zero, List.take_succ_cons, List.take_zero, List.cons_append, List.nil_append]
            exact ⟨trivial, rfl⟩
          · simp only [h248, ↓reduceIte, show ¬ (byte.toUInt32 < 248) from mt (hLtU 248 (by decide)).mp h248]
            rw [ite_eq_right (by decide)]
            simp only [Wasm.wp_const_cons, Wasm.wp_ret_cons, FunctionBodyPost, hNP, hNR,
              List.drop_succ_cons, List.drop_zero, List.take_succ_cons, List.take_zero, List.cons_append, List.nil_append]
            exact ⟨trivial, rfl⟩

/-- `ResidentString.isBoundaryFunction` computes `wasmIsBoundary s.toByteArray.data.toList pos`
with unchanged store for any `pos < 2^32`. -/
theorem isBoundary_runs {sm : Fir.Wasm.Module} {n : Wasm.Module} {idx : Nat}
    {gf : Wasm.Function} {b : Wasm.Store Unit} {w : Word32} {s : String} {pos : Nat}
    {tail : List Wasm.Value}
    (hClosed : n.imports = [])
    (hAdapt : FirTalos.function sm ResidentString.isBoundaryFunction = .ok gf)
    (hFound : n.funcs[idx]? = some gf)
    (hStr : StringAt b.mem w s)
    (hPosLt : pos < UInt32.size) :
    Wasm.TerminatesWith {} n idx b
      ([.i32 (UInt32.ofNat pos), .i32 (UInt32.ofNat s.utf8ByteSize),
        .i32 (UInt32.ofNat w.value)] ++ tail)
      (fun b' out => b' = b ∧
        out = .i32 (if wasmIsBoundary s.toByteArray.data.toList pos then 1 else 0) :: tail) := by
  obtain ⟨hdr, hStr⟩ := hStr
  have hBody : gf.body = [
      .localGet 2, .localGet 1, .eq,
      .iff 0 0 [.const 1, .ret] [
        .localGet 2, .localGet 1, .ltU,
        .iff 0 0 [
          .localGet 0, .localGet 2, .add, .load8U (UInt32.ofNat headerBytes),
          .const 192, .and, .const 128, .eq, .const 0, .eq, .ret]
        [.const 0, .ret]]] ++
      FirTalos.functionTerminal sm ResidentString.isBoundaryFunction :=
    adapted_body_of_map [] hAdapt (by simp) rfl
  have hSig := FirTalos.Correctness.function_preserves_signature hAdapt
  have hNP : gf.numParams = 3 := by simp [Wasm.Function.numParams, hSig.1, ResidentString.isBoundaryFunction]
  have hNR : gf.results.length = 1 := by simp [hSig.2.2, ResidentString.isBoundaryFunction]
  have hLoc : gf.locals = [] := by simp [hSig.2.1, ResidentString.isBoundaryFunction]
  have hU : UInt32.size = 4294967296 := rfl
  have hA : target.heapAlignment = 8 := rfl
  have hB : headerBytes = 32 := rfl
  have hLenLt : s.utf8ByteSize < UInt32.size := by have := hStr.lenFits; rw [hU, hA, hB] at *; omega
  have hLenEq : s.toByteArray.data.toList.length = s.utf8ByteSize := by
    rw [Array.length_toList]; exact s.size_toByteArray
  have hPosNat : (UInt32.ofNat pos).toNat = pos := UInt32.toNat_ofNat_of_lt' hPosLt
  have hLenNat : (UInt32.ofNat s.utf8ByteSize).toNat = s.utf8ByteSize := UInt32.toNat_ofNat_of_lt' hLenLt
  refine terminatesWith_of_wp_closed hClosed hFound ?_
  rw [hBody]
  have hInitEq : gf.toLocals (([Wasm.Value.i32 (UInt32.ofNat pos),
      Wasm.Value.i32 (UInt32.ofNat s.utf8ByteSize),
      Wasm.Value.i32 (UInt32.ofNat w.value)] ++ tail).take gf.numParams).reverse =
      { params := [Wasm.Value.i32 (UInt32.ofNat w.value),
          Wasm.Value.i32 (UInt32.ofNat s.utf8ByteSize), Wasm.Value.i32 (UInt32.ofNat pos)],
        locals := [], values := [] } := by
    simp [Wasm.Function.toLocals, hNP, hLoc]
  rw [hInitEq]
  simp only [List.cons_append, Wasm.wp_localGet_cons, Wasm.Locals.get, List.length_cons, List.length_nil,
    show 1 < 3 by decide, show 2 < 3 by decide, ↓reduceIte,
    List.getElem?_cons_zero, List.getElem?_cons_succ, Wasm.wp_eq_cons]
  apply Wasm.wp_iff_cons rfl
  unfold wasmIsBoundary
  rw [hLenEq]
  by_cases hEq : pos = s.utf8ByteSize
  · subst hEq
    simp only [beq_self_eq_true, ↓reduceIte]
    rw [ite_eq_left (by decide)]
    simp only [Wasm.wp_const_cons, Wasm.wp_ret_cons, FunctionBodyPost, hNP, hNR,
      List.drop_succ_cons, List.drop_zero, List.take_succ_cons, List.take_zero,
      List.cons_append, List.nil_append]
    exact ⟨trivial, trivial⟩
  · have hNeU : UInt32.ofNat pos ≠ UInt32.ofNat s.utf8ByteSize := fun h =>
      hEq (by have := congrArg UInt32.toNat h; rw [hPosNat, hLenNat] at this; exact this)
    simp only [beq_eq_false_iff_ne.mpr hEq, Bool.false_eq_true, ↓reduceIte, ite_eq_right hNeU]
    rw [ite_eq_right (by decide)]
    simp only [Wasm.wp_localGet_cons, Wasm.Locals.get, List.length_cons, List.length_nil,
      show 1 < 3 by decide, show 2 < 3 by decide, ↓reduceIte,
      List.getElem?_cons_zero, List.getElem?_cons_succ, Wasm.wp_ltU_cons]
    apply Wasm.wp_iff_cons rfl
    by_cases hLt : pos < s.utf8ByteSize
    · have hLtU : UInt32.ofNat pos < UInt32.ofNat s.utf8ByteSize := by
        rw [UInt32.lt_iff_toNat_lt, hPosNat, hLenNat]; exact hLt
      simp only [hLt, ↓reduceIte, hLtU]
      rw [ite_eq_left (by decide)]
      set a := UInt32.ofNat w.value
      have h32p : headerBytes + s.utf8ByteSize ≤ hdr.allocationBytes.toNat :=
        Nat.le_trans (align8_ge (headerBytes + s.utf8ByteSize)) hStr.allocGe
      have hAS : a.toNat + hdr.allocationBytes.toNat ≤ UInt32.size := hStr.inAddrSpace
      have hP : a.toNat + hdr.allocationBytes.toNat ≤ b.mem.pages * wasmPageBytes := hStr.inPages
      have hAdd : (UInt32.ofNat pos + a).toNat = a.toNat + pos := by
        rw [UInt32.toNat_add, hPosNat, Nat.mod_eq_of_lt (by omega)]; omega
      have h32 : (UInt32.ofNat headerBytes).toNat = headerBytes := by decide
      have hInMem : ¬ ((UInt32.ofNat pos + a).toNat + (UInt32.ofNat headerBytes).toNat + 1 >
          b.mem.pages * 65536) := by
        rw [hAdd, h32]; unfold wasmPageBytes at hP; omega
      have hPosData : pos < s.toByteArray.data.toList.length := by rw [hLenEq]; exact hLt
      have hPosArr : pos < s.toByteArray.data.size := by rw [← Array.length_toList]; exact hPosData
      have hReadByte : b.mem.read8 (UInt32.ofNat pos + a + UInt32.ofNat headerBytes) =
          s.toByteArray.data[pos]'hPosArr := by
        unfold Wasm.Mem.read8
        have hSum : (UInt32.ofNat pos + a + UInt32.ofNat headerBytes).toNat = a.toNat + headerBytes + pos := by
          rw [UInt32.toNat_add, hAdd, h32, Nat.mod_eq_of_lt (by omega)]; omega
        rw [hSum]
        exact hStr.byteAt pos hLt
      have hGetD : s.toByteArray.data.toList.getD pos 0 = s.toByteArray.data[pos]'hPosArr := by
        simp only [List.getD, List.getElem?_eq_getElem hPosData, Option.getD_some, Array.getElem_toList]
      set byte := s.toByteArray.data[pos]'hPosArr
      have hAnd : ((192 &&& byte.toUInt32) = 128) ↔ (byte.toNat &&& 192 = 128) := by
        constructor
        · intro h; have := congrArg UInt32.toNat h
          rw [UInt32.toNat_and, UInt8.toNat_toUInt32, Nat.and_comm] at this
          simpa using this
        · intro h; apply UInt32.toNat_inj.mp
          rw [UInt32.toNat_and, UInt8.toNat_toUInt32, Nat.and_comm]
          simpa using h
      simp only [Wasm.wp_localGet_cons, Wasm.Locals.get, List.length_cons, List.length_nil,
        show 0 < 3 by decide, show 2 < 3 by decide, ↓reduceIte,
        List.getElem?_cons_zero, List.getElem?_cons_succ,
        Wasm.wp_add_cons, Wasm.wp_load8U_cons, ite_eq_right hInMem, hReadByte, Wasm.wp_const_cons,
        Wasm.wp_and_cons, Wasm.wp_eq_cons, Wasm.wp_ret_cons, FunctionBodyPost, hNP, hNR,
        List.drop_succ_cons, List.drop_zero, List.take_succ_cons, List.take_zero,
        List.cons_append, List.nil_append, hGetD]
      refine ⟨trivial, ?_⟩
      congr 2
      by_cases hCont : byte.toNat &&& 192 = 128
      · simp [hCont, hAnd.mpr hCont]
      · simp [hCont, mt hAnd.mp hCont]
    · have hNotLtU : ¬ (UInt32.ofNat pos < UInt32.ofNat s.utf8ByteSize) := by
        rw [UInt32.lt_iff_toNat_lt, hPosNat, hLenNat]; exact hLt
      simp only [hLt, ↓reduceIte, hNotLtU]
      rw [ite_eq_right (by decide)]
      simp only [Wasm.wp_const_cons, Wasm.wp_ret_cons, FunctionBodyPost, hNP, hNR,
        List.drop_succ_cons, List.drop_zero, List.take_succ_cons, List.take_zero,
        List.cons_append, List.nil_append]
      exact ⟨trivial, rfl⟩

/-- `ResidentString.retypeObjectFunction` returns the same raw `i32` word with unchanged store
when `0 < b.mem.pages`. -/
theorem stringRetypeObject_runs {sm : Fir.Wasm.Module} {n : Wasm.Module} {idx : Nat}
    {gf : Wasm.Function} {b : Wasm.Store Unit} {raw : UInt32} {tail : List Wasm.Value}
    (hClosed : n.imports = [])
    (hAdapt : FirTalos.function sm ResidentString.retypeObjectFunction = .ok gf)
    (hFound : n.funcs[idx]? = some gf)
    (hPages : 0 < b.mem.pages) :
    Wasm.TerminatesWith {} n idx b (.i32 raw :: tail)
      (fun b' out => b' = b ∧ out = .i32 raw :: tail) := by
  have hBody : gf.body = [.localGet 0] ++ retypeRawObjectResultProgram 1 2 3 ++
      FirTalos.functionTerminal sm ResidentString.retypeObjectFunction :=
    adapted_body_of_map [] hAdapt (by simp) rfl
  have hSig := FirTalos.Correctness.function_preserves_signature hAdapt
  have hNP : gf.numParams = 1 := by simp [Wasm.Function.numParams, hSig.1, ResidentString.retypeObjectFunction]
  have hNR : gf.results.length = 1 := by simp [hSig.2.2, ResidentString.retypeObjectFunction]
  have hLoc : gf.locals = [.i32, .i32, .i32] := by
    simp [hSig.2.1, ResidentString.retypeObjectFunction, FirTalos.abiKind, FirTalos.valueType, AbiKind.valueType]
  refine terminatesWith_of_wp_closed hClosed hFound ?_
  rw [hBody, List.append_assoc]
  have hInitEq : gf.toLocals ((.i32 raw :: tail).take gf.numParams).reverse =
      { params := [.i32 raw], locals := [.i32 0, .i32 0, .i32 0], values := [] } := by
    simp [Wasm.Function.toLocals, hNP, hLoc, Wasm.ValueType.zero]
  rw [hInitEq]
  simp only [List.cons_append, List.nil_append, Wasm.wp_localGet_cons, Wasm.Locals.get,
    List.length_cons, List.length_nil, show 0 < 1 by decide, ↓reduceIte, List.getElem?_cons_zero]
  refine wp_retypeRaw_append hPages rfl rfl rfl rfl rfl rfl ?_
  simp only [FunctionBodyPost, hNP, hNR, List.drop_succ_cons, List.drop_zero,
    List.take_succ_cons, List.take_zero, List.cons_append, List.nil_append]
  exact ⟨trivial, trivial⟩

/-- `ResidentByteArray.retypeObjectFunction` returns the same raw `i32` word with unchanged store
when `0 < b.mem.pages`. -/
theorem byteArrayRetypeObject_runs {sm : Fir.Wasm.Module} {n : Wasm.Module} {idx : Nat}
    {gf : Wasm.Function} {b : Wasm.Store Unit} {raw : UInt32} {tail : List Wasm.Value}
    (hClosed : n.imports = [])
    (hAdapt : FirTalos.function sm ResidentByteArray.retypeObjectFunction = .ok gf)
    (hFound : n.funcs[idx]? = some gf)
    (hPages : 0 < b.mem.pages) :
    Wasm.TerminatesWith {} n idx b (.i32 raw :: tail)
      (fun b' out => b' = b ∧ out = .i32 raw :: tail) := by
  have hBody : gf.body = [.localGet 0] ++ retypeRawObjectResultProgram 1 2 3 ++
      FirTalos.functionTerminal sm ResidentByteArray.retypeObjectFunction :=
    adapted_body_of_map [] hAdapt (by simp) rfl
  have hSig := FirTalos.Correctness.function_preserves_signature hAdapt
  have hNP : gf.numParams = 1 := by simp [Wasm.Function.numParams, hSig.1, ResidentByteArray.retypeObjectFunction]
  have hNR : gf.results.length = 1 := by simp [hSig.2.2, ResidentByteArray.retypeObjectFunction]
  have hLoc : gf.locals = [.i32, .i32, .i32] := by
    simp [hSig.2.1, ResidentByteArray.retypeObjectFunction, FirTalos.abiKind, FirTalos.valueType, AbiKind.valueType]
  refine terminatesWith_of_wp_closed hClosed hFound ?_
  rw [hBody, List.append_assoc]
  have hInitEq : gf.toLocals ((.i32 raw :: tail).take gf.numParams).reverse =
      { params := [.i32 raw], locals := [.i32 0, .i32 0, .i32 0], values := [] } := by
    simp [Wasm.Function.toLocals, hNP, hLoc, Wasm.ValueType.zero]
  rw [hInitEq]
  simp only [List.cons_append, List.nil_append, Wasm.wp_localGet_cons, Wasm.Locals.get,
    List.length_cons, List.length_nil, show 0 < 1 by decide, ↓reduceIte, List.getElem?_cons_zero]
  refine wp_retypeRaw_append hPages rfl rfl rfl rfl rfl rfl ?_
  simp only [FunctionBodyPost, hNP, hNR, List.drop_succ_cons, List.drop_zero,
    List.take_succ_cons, List.take_zero, List.cons_append, List.nil_append]
  exact ⟨trivial, trivial⟩

/-- `ResidentString.makeNatural32Function` returns `encodeImmediate v` with unchanged store
when `v ≤ maxImmediatePayload` and `0 < b.mem.pages`. -/
theorem makeNatural32_immediate_runs {sm : Fir.Wasm.Module} {n : Wasm.Module} {idx makeIdx : Nat}
    {gf gMake : Wasm.Function} {b : Wasm.Store Unit} {v : Nat} {tail : List Wasm.Value}
    (hClosed : n.imports = [])
    (hMakeCall : FirTalos.callIndex? sm (.declaration ResidentNumeric.makeNaturalName) = some makeIdx)
    (hAdapt : FirTalos.function sm ResidentString.makeNatural32Function = .ok gf)
    (hFound : n.funcs[idx]? = some gf)
    (hMakeAdapt : FirTalos.function sm ResidentNumeric.makeNaturalFunction = .ok gMake)
    (hMakeFound : n.funcs[makeIdx]? = some gMake)
    (hFits : v ≤ maxImmediatePayload)
    (hPages : 0 < b.mem.pages) :
    Wasm.TerminatesWith {} n idx b (.i32 (UInt32.ofNat v) :: tail)
      (fun b' out => b' = b ∧ out = .i32 (UInt32.ofNat (Word32.encodeImmediate v hFits).value) :: tail) := by
  have hBody : gf.body = [.localGet 0, .const 0, .call makeIdx] ++
      retypeRawObjectResultProgram 1 2 3 ++
      FirTalos.functionTerminal sm ResidentString.makeNatural32Function :=
    adapted_body_of_map [(ResidentNumeric.makeNaturalName, makeIdx)] hAdapt
      (by simp [hMakeCall]) rfl
  have hSig := FirTalos.Correctness.function_preserves_signature hAdapt
  have hNP : gf.numParams = 1 := by simp [Wasm.Function.numParams, hSig.1, ResidentString.makeNatural32Function]
  have hNR : gf.results.length = 1 := by simp [hSig.2.2, ResidentString.makeNatural32Function]
  have hLoc : gf.locals = [.i32, .i32, .i32] := by
    simp [hSig.2.1, ResidentString.makeNatural32Function, FirTalos.abiKind, FirTalos.valueType, AbiKind.valueType]
  have hMakeNotImp : n.imports[makeIdx]? = none := by rw [hClosed]; simp
  have hMakeAt : n.funcs[makeIdx - n.imports.length]? = some gMake := by rw [hClosed]; simpa using hMakeFound
  have hMakeRun := FirTalos.Concrete.ResidentNat.terminatesWith_makeNaturalImmediate_of_adapted
    (env := ({} : Wasm.HostEnv Unit)) (store := b) (tail := [])
    hMakeAdapt hFits hMakeNotImp hMakeAt
  refine terminatesWith_of_wp_closed hClosed hFound ?_
  rw [hBody, List.append_assoc]
  have hInitEq : gf.toLocals ((.i32 (UInt32.ofNat v) :: tail).take gf.numParams).reverse =
      { params := [.i32 (UInt32.ofNat v)], locals := [.i32 0, .i32 0, .i32 0], values := [] } := by
    simp [Wasm.Function.toLocals, hNP, hLoc, Wasm.ValueType.zero]
  rw [hInitEq]
  simp only [List.cons_append, List.nil_append, Wasm.wp_localGet_cons, Wasm.Locals.get,
    List.length_cons, List.length_nil, show 0 < 1 by decide, ↓reduceIte, List.getElem?_cons_zero,
    Wasm.wp_const_cons]
  refine Wasm.wp_call_tw (by simpa using hMakeRun) ?_
  rintro b' vs ⟨rfl, rfl⟩
  refine wp_retypeRaw_append hPages rfl rfl rfl rfl rfl rfl ?_
  simp only [FunctionBodyPost, hNP, hNR, List.drop_succ_cons, List.drop_zero,
    List.take_succ_cons, List.take_zero, List.cons_append, List.nil_append]
  exact ⟨trivial, trivial⟩

private theorem utf8Bytes_boundary_width_le (cs : List Char) :
    ∀ p, p < (cs.flatMap String.utf8EncodeChar).length →
      wasmIsBoundary (cs.flatMap String.utf8EncodeChar) p = true →
      p + wasmUtf8Width ((cs.flatMap String.utf8EncodeChar).getD p 0) ≤
        (cs.flatMap String.utf8EncodeChar).length := by
  induction cs with
  | nil => intro p hp; simp at hp
  | cons c cs ih =>
    intro p hp hb
    rw [List.flatMap_cons, List.length_append] at hp ⊢
    obtain ⟨hLenChar, hLenPos, _, _, hWidth, hCont, _⟩ := utf8EncodeChar_props c
    by_cases hIn : p < (String.utf8EncodeChar c).length
    · cases p with
      | zero =>
        rw [getD_append_left _ _ _ _ hIn, hWidth, hLenChar]; omega
      | succ k =>
        exfalso
        rw [List.flatMap_cons] at hb
        unfold wasmIsBoundary at hb
        rw [List.length_append] at hb
        have hNe : k + 1 ≠ (String.utf8EncodeChar c).length + (cs.flatMap String.utf8EncodeChar).length := by omega
        have hLtA : k + 1 < (String.utf8EncodeChar c).length + (cs.flatMap String.utf8EncodeChar).length := by omega
        simp only [beq_eq_false_iff_ne.mpr hNe, Bool.false_eq_true, ↓reduceIte, hLtA] at hb
        rw [getD_append_left _ _ _ _ hIn] at hb
        have hc := (hCont (k + 1) (by omega) hIn).2.2.1
        rw [hc] at hb
        simp at hb
    · rw [getD_append_right _ _ _ _ (by omega)]
      rw [List.flatMap_cons, wasmIsBoundary_shift _ _ _ (by omega)] at hb
      have hRec := ih (p - (String.utf8EncodeChar c).length) (by omega) hb
      omega

set_option maxRecDepth 2000 in
/-- `ResidentString.decodeCharFunction` computes `wasmDecodeChar s.toByteArray.data.toList p`
with unchanged store at any valid UTF-8 boundary `p < s.utf8ByteSize`. -/
theorem decodeChar_runs {sm : Fir.Wasm.Module} {n : Wasm.Module}
    {idx valStrIdx valNatIdx lowIdx highIdx lenIdx widthIdx : Nat}
    {gf gValNat gLow gHigh gLen gWidth : Wasm.Function}
    {b : Wasm.Store Unit} {ws wp : Word32} {s : String} {p : Nat} {proof : UInt32}
    {tail : List Wasm.Value}
    (hClosed : n.imports = [])
    (hValStrCall : FirTalos.callIndex? sm (.declaration ResidentString.validateName) = some valStrIdx)
    (hValNatCall : FirTalos.callIndex? sm (.declaration ResidentNumeric.validateNaturalName) = some valNatIdx)
    (hLowCall : FirTalos.callIndex? sm (.declaration ResidentNumeric.naturalLowName) = some lowIdx)
    (hHighCall : FirTalos.callIndex? sm (.declaration ResidentNumeric.naturalHighName) = some highIdx)
    (hLenCall : FirTalos.callIndex? sm (.declaration ResidentString.byteLengthName) = some lenIdx)
    (hWidthCall : FirTalos.callIndex? sm (.declaration ResidentString.utf8WidthName) = some widthIdx)
    (hAdapt : FirTalos.function sm ResidentString.decodeCharFunction = .ok gf)
    (hFound : n.funcs[idx]? = some gf)
    (hValStrRun : ∀ vs, Wasm.TerminatesWith {} n valStrIdx b (.i32 (UInt32.ofNat ws.value) :: vs)
      (fun b' out => b' = b ∧ out = vs))
    (hValNatAdapt : FirTalos.function sm ResidentNumeric.validateNaturalFunction = .ok gValNat)
    (hValNatFound : n.funcs[valNatIdx]? = some gValNat)
    (hLowAdapt : FirTalos.function sm ResidentNumeric.naturalLowFunction = .ok gLow)
    (hLowFound : n.funcs[lowIdx]? = some gLow)
    (hHighAdapt : FirTalos.function sm ResidentNumeric.naturalHighFunction = .ok gHigh)
    (hHighFound : n.funcs[highIdx]? = some gHigh)
    (hLenAdapt : FirTalos.function sm ResidentString.byteLengthFunction = .ok gLen)
    (hLenFound : n.funcs[lenIdx]? = some gLen)
    (hWidthAdapt : FirTalos.function sm ResidentString.utf8WidthFunction = .ok gWidth)
    (hWidthFound : n.funcs[widthIdx]? = some gWidth)
    (hStr : StringAt b.mem ws s)
    (hNat : Nat64At b.mem wp p)
    (hLt : p < s.utf8ByteSize)
    (hBound : wasmIsBoundary s.toByteArray.data.toList p = true) :
    Wasm.TerminatesWith {} n idx b
      ([.i32 proof, .i32 (UInt32.ofNat wp.value), .i32 (UInt32.ofNat ws.value)] ++ tail)
      (fun b' out => b' = b ∧ out = .i32 (wasmDecodeChar s.toByteArray.data.toList p) :: tail) := by
  have hStrExist := hStr
  obtain ⟨hdr, hStr⟩ := hStr
  -- Helper: scaling by 64 via six consecutive doublings equals `x * 64`
  have hDouble6 : ∀ x : UInt32,
      ((((((x + x) + (x + x)) + ((x + x) + (x + x))) +
        (((x + x) + (x + x)) + ((x + x) + (x + x)))) +
        ((((x + x) + (x + x)) + ((x + x) + (x + x))) +
          (((x + x) + (x + x)) + ((x + x) + (x + x))))) +
        (((((x + x) + (x + x)) + ((x + x) + (x + x))) +
          (((x + x) + (x + x)) + ((x + x) + (x + x)))) +
          ((((x + x) + (x + x)) + ((x + x) + (x + x))) +
            (((x + x) + (x + x)) + ((x + x) + (x + x)))))) =
      x * 64 := by
    intro x; apply UInt32.toNat_inj.mp
    simp only [UInt32.toNat_add, UInt32.toNat_mul, show (64 : UInt32).toNat = 64 by decide]
    omega
  have hU : UInt32.size = 4294967296 := rfl
  have hA : target.heapAlignment = 8 := rfl
  have hB : headerBytes = 32 := rfl
  have hLenLt : s.utf8ByteSize < UInt32.size := by
    have := hStr.lenFits; rw [hU, hA, hB] at *; omega
  have hPLt32 : p < UInt32.size := by omega
  have hDiv0 : p / UInt32.size = 0 := Nat.div_eq_of_lt hPLt32
  have hModEq : p % UInt32.size = p := Nat.mod_eq_of_lt hPLt32
  have h32p : headerBytes + s.utf8ByteSize ≤ hdr.allocationBytes.toNat :=
    Nat.le_trans (align8_ge (headerBytes + s.utf8ByteSize)) hStr.allocGe
  have hAS := hStr.inAddrSpace
  have hP := hStr.inPages
  have h32 : (UInt32.ofNat headerBytes).toNat = headerBytes := by decide
  have hValidUTF8 : s.toByteArray.IsValidUTF8 := s.isValidUTF8
  have hLenEq : s.toByteArray.data.toList.length = s.utf8ByteSize := by
    rw [Array.length_toList]; exact s.size_toByteArray
  -- Helper for reading byte `p + off.toNat` when `p + off.toNat < s.utf8ByteSize`
  have hByteRead : ∀ (off : UInt32), p + off.toNat < s.utf8ByteSize →
      (off + UInt32.ofNat p).toNat = p + off.toNat ∧
      off + UInt32.ofNat p < UInt32.ofNat s.utf8ByteSize ∧
      ¬ ((off + UInt32.ofNat p + UInt32.ofNat ws.value).toNat +
          (UInt32.ofNat headerBytes).toNat + 1 > b.mem.pages * 65536) ∧
      b.mem.read8 (off + UInt32.ofNat p + UInt32.ofNat ws.value +
          UInt32.ofNat headerBytes) = s.toByteArray.data.toList.getD (p + off.toNat) 0 := by
    intro off hk
    have hpk : (off + UInt32.ofNat p).toNat = p + off.toNat := by
      rw [UInt32.toNat_add, UInt32.toNat_ofNat_of_lt' hPLt32, Nat.mod_eq_of_lt (by omega)]; omega
    have hLtU : off + UInt32.ofNat p < UInt32.ofNat s.utf8ByteSize := by
      rw [UInt32.lt_iff_toNat_lt, hpk, UInt32.toNat_ofNat_of_lt' hLenLt]; exact hk
    have hAdd1 : (off + UInt32.ofNat p + UInt32.ofNat ws.value).toNat =
        (UInt32.ofNat ws.value).toNat + (p + off.toNat) := by
      rw [UInt32.toNat_add, hpk, Nat.mod_eq_of_lt (by omega)]; omega
    have hIn : ¬ ((off + UInt32.ofNat p + UInt32.ofNat ws.value).toNat +
        (UInt32.ofNat headerBytes).toNat + 1 > b.mem.pages * 65536) := by
      rw [hAdd1, h32]; unfold wasmPageBytes at hP; omega
    have hRd : b.mem.read8 (off + UInt32.ofNat p + UInt32.ofNat ws.value +
        UInt32.ofNat headerBytes) = s.toByteArray.data.toList.getD (p + off.toNat) 0 := by
      unfold Wasm.Mem.read8
      have hSum : (off + UInt32.ofNat p + UInt32.ofNat ws.value +
          UInt32.ofNat headerBytes).toNat = (UInt32.ofNat ws.value).toNat + headerBytes + (p + off.toNat) := by
        rw [UInt32.toNat_add, hAdd1, h32, Nat.mod_eq_of_lt (by omega)]; omega
      rw [hSum, hStr.byteAt (p + off.toNat) hk]
      have hpkL : p + off.toNat < s.toByteArray.data.toList.length := by rw [hLenEq]; exact hk
      simp only [List.getD, List.getElem?_eq_getElem hpkL, Option.getD_some, Array.getElem_toList]
    exact ⟨hpk, hLtU, hIn, hRd⟩
  -- Valid UTF-8 guarantees `p + wasmUtf8Width b0 ≤ s.utf8ByteSize` at any boundary `p < len`!
  have hWidthBounds : p + wasmUtf8Width (s.toByteArray.data.toList.getD p 0) ≤ s.utf8ByteSize := by
    have hFlat : s.toByteArray.data.toList = s.toList.flatMap String.utf8EncodeChar := by
      rw [← stringUtf8Bytes_eq_toByteArray, stringUtf8Bytes_eq_flatMap]
    have hRes := utf8Bytes_boundary_width_le s.toList p (by rw [← hFlat, hLenEq]; exact hLt)
      (by rw [← hFlat]; exact hBound)
    rw [← hFlat, hLenEq] at hRes
    exact hRes
  -- Now symbolically execute `decodeCharFunction`
  let loadByteProg (off : UInt32) (tgt : Nat) : Wasm.Program := [
    .localGet 4, .const off, .add, .localSet 6,
    .localGet 6, .localGet 3, .ltU, .const 0, .eq, .iff 0 0 [.unreachable] [],
    .localGet 0, .localGet 6, .add, .load8U (UInt32.ofNat headerBytes), .localSet tgt]
  let dbl : Wasm.Program := [.localGet 12, .localGet 12, .add, .localSet 12]
  let appCont (reg : Nat) : Wasm.Program :=
    dbl ++ dbl ++ dbl ++ dbl ++ dbl ++ dbl ++ [
      .localGet 12, .localGet reg, .const 63, .and, .add, .localSet 12]
  let dec2 : Wasm.Program :=
    [.localGet 8, .const 31, .and, .localSet 12] ++ loadByteProg 1 9 ++ appCont 9 ++ [.localGet 12, .ret]
  let dec3 : Wasm.Program :=
    [.localGet 8, .const 15, .and, .localSet 12] ++ loadByteProg 1 9 ++ appCont 9 ++
    loadByteProg 2 10 ++ appCont 10 ++ [.localGet 12, .ret]
  let dec4 : Wasm.Program :=
    [.localGet 8, .const 7, .and, .localSet 12] ++ loadByteProg 1 9 ++ appCont 9 ++
    loadByteProg 2 10 ++ appCont 10 ++ loadByteProg 3 11 ++ appCont 11 ++ [.localGet 12, .ret]
  have hBody : gf.body = [
      .localGet 0, .call valStrIdx,
      .localGet 1, .call valNatIdx,
      .localGet 1, .call lowIdx, .localSet 4,
      .localGet 1, .call highIdx, .localSet 5,
      .localGet 5, .const 0, .eq, .const 0, .eq, .iff 0 0 [.unreachable] [],
      .localGet 0, .call lenIdx, .localSet 3] ++
      loadByteProg 0 8 ++ [
      .localGet 8, .call widthIdx, .localSet 7,
      .localGet 7, .const 1, .eq, .iff 0 0 [.localGet 8, .ret] [
        .localGet 7, .const 2, .eq, .iff 0 0 dec2 [
          .localGet 7, .const 3, .eq, .iff 0 0 dec3 [
            .localGet 7, .const 4, .eq, .iff 0 0 dec4 [.unreachable]]]]] ++
      FirTalos.functionTerminal sm ResidentString.decodeCharFunction :=
    adapted_body_of_map [
      (ResidentString.validateName, valStrIdx),
      (ResidentNumeric.validateNaturalName, valNatIdx),
      (ResidentNumeric.naturalLowName, lowIdx),
      (ResidentNumeric.naturalHighName, highIdx),
      (ResidentString.byteLengthName, lenIdx),
      (ResidentString.utf8WidthName, widthIdx)] hAdapt
      (by simp [hValStrCall, hValNatCall, hLowCall, hHighCall, hLenCall, hWidthCall]) rfl
  have hSig := FirTalos.Correctness.function_preserves_signature hAdapt
  have hNP : gf.numParams = 3 := by simp [Wasm.Function.numParams, hSig.1, ResidentString.decodeCharFunction]
  have hNR : gf.results.length = 1 := by simp [hSig.2.2, ResidentString.decodeCharFunction]
  have hLoc : gf.locals = List.replicate 10 .i32 := by
    simp [hSig.2.1, ResidentString.decodeCharFunction, FirTalos.abiKind, FirTalos.valueType, AbiKind.valueType]
  refine terminatesWith_of_wp_closed hClosed hFound ?_
  rw [hBody]
  have hInitEq : gf.toLocals (([Wasm.Value.i32 proof, Wasm.Value.i32 (UInt32.ofNat wp.value),
      Wasm.Value.i32 (UInt32.ofNat ws.value)] ++ tail).take gf.numParams).reverse =
      { params := [Wasm.Value.i32 (UInt32.ofNat ws.value), Wasm.Value.i32 (UInt32.ofNat wp.value),
          Wasm.Value.i32 proof],
        locals := List.replicate 10 (Wasm.Value.i32 0), values := [] } := by
    simp [Wasm.Function.toLocals, hNP, hLoc, Wasm.ValueType.zero]
  rw [hInitEq]
  simp only [List.append_assoc, List.cons_append, List.nil_append, List.replicate]
  simp only [Wasm.wp_localGet_cons, Wasm.Locals.get, List.length_cons, List.length_nil,
    show 0 < 3 by decide, ↓reduceIte, List.getElem?_cons_zero]
  refine Wasm.wp_call_tw (hValStrRun []) ?_; rintro b1 _ ⟨hB1, rfl⟩; subst b1
  simp only [Wasm.wp_localGet_cons, Wasm.Locals.get, List.length_cons, List.length_nil,
    show 1 < 3 by decide, ↓reduceIte, List.getElem?_cons_succ, List.getElem?_cons_zero]
  refine Wasm.wp_call_tw (validateNatural_runs hClosed hValNatAdapt hValNatFound hNat) ?_; rintro b2 _ ⟨hB2, rfl⟩; subst b2
  simp only [Wasm.wp_localGet_cons, Wasm.Locals.get, List.length_cons, List.length_nil,
    show 1 < 3 by decide, ↓reduceIte, List.getElem?_cons_succ, List.getElem?_cons_zero]
  refine Wasm.wp_call_tw (naturalLow_runs hClosed hLowAdapt hLowFound hNat) ?_; rintro b3 _ ⟨hB3, rfl⟩; subst b3
  rw [hModEq]
  simp only [Wasm.wp_localSet_cons, Wasm.Locals.set?, Wasm.wp_localGet_cons, Wasm.Locals.get,
    List.length_cons, List.length_nil, List.getElem?_cons_zero, List.getElem?_cons_succ,
    List.set_cons_zero, List.set_cons_succ, show ¬ (4 < 3) by decide, show 4 < 3 + 10 by decide,
    show 4 - 3 = 1 by decide, show 1 < 3 by decide, ↓reduceIte]
  refine Wasm.wp_call_tw (naturalHigh_runs hClosed hHighAdapt hHighFound hNat) ?_; rintro b4 _ ⟨hB4, rfl⟩; subst b4
  rw [hDiv0]
  simp only [Wasm.wp_localSet_cons, Wasm.Locals.set?, Wasm.wp_localGet_cons, Wasm.Locals.get,
    List.length_cons, List.length_nil, List.getElem?_cons_zero, List.getElem?_cons_succ,
    List.set_cons_zero, List.set_cons_succ, show ¬ (5 < 3) by decide, show 5 < 3 + 10 by decide,
    show 5 - 3 = 2 by decide, ↓reduceIte, Wasm.wp_const_cons, Wasm.wp_eq_cons,
    show UInt32.ofNat 0 = 0 from rfl]
  refine wp_when_eq ?_
  simp only [Wasm.wp_localGet_cons, Wasm.Locals.get, List.length_cons, List.length_nil,
    show 0 < 3 by decide, ↓reduceIte, List.getElem?_cons_zero]
  refine Wasm.wp_call_tw (byteLength_runs hClosed hLenAdapt hLenFound hStrExist) ?_; rintro b5 _ ⟨hB5, rfl⟩; subst b5
  simp only [Wasm.wp_localSet_cons, Wasm.Locals.set?, List.length_cons, List.length_nil,
    show ¬ (3 < 3) by decide, show 3 < 3 + 10 by decide, show 3 - 3 = 0 by decide,
    ↓reduceIte, List.set_cons_zero]
  -- Load byte 0
  obtain ⟨_, hLt0, hIn0, hRd0⟩ := hByteRead 0 (by simp; omega)
  set b0 := s.toByteArray.data.toList.getD p 0
  have hRd0' : b.mem.read8 (0 + UInt32.ofNat p + UInt32.ofNat ws.value + UInt32.ofNat headerBytes) = b0 := by
    simpa [b0] using hRd0
  simp only [loadByteProg, List.cons_append, List.nil_append, Wasm.wp_localGet_cons, Wasm.Locals.get,
    Wasm.wp_const_cons, Wasm.wp_add_cons, Wasm.wp_localSet_cons, Wasm.Locals.set?,
    List.length_cons, List.length_nil, List.getElem?_cons_zero, List.getElem?_cons_succ,
    List.set_cons_zero, List.set_cons_succ,
    show ¬ (3 < 3) by decide, show 3 < 3 + 10 by decide, show 3 - 3 = 0 by decide,
    show ¬ (4 < 3) by decide, show 4 < 3 + 10 by decide, show 4 - 3 = 1 by decide,
    show ¬ (6 < 3) by decide, show 6 < 3 + 10 by decide, show 6 - 3 = 3 by decide,
    ↓reduceIte, Wasm.wp_ltU_cons, hLt0, Wasm.wp_eq_cons]
  refine wp_when_eq ?_
  simp only [Wasm.wp_localGet_cons, Wasm.Locals.get, Wasm.wp_add_cons, Wasm.wp_load8U_cons,
    Wasm.wp_localSet_cons, Wasm.Locals.set?, List.length_cons, List.length_nil,
    List.getElem?_cons_zero, List.getElem?_cons_succ, List.set_cons_zero, List.set_cons_succ,
    show 0 < 3 by decide, show ¬ (6 < 3) by decide, show 6 < 3 + 10 by decide, show 6 - 3 = 3 by decide,
    show ¬ (8 < 3) by decide, show 8 < 3 + 10 by decide, show 8 - 3 = 5 by decide,
    ↓reduceIte, ite_eq_right hIn0, hRd0']
  refine Wasm.wp_call_tw (utf8Width_runs hClosed hWidthAdapt hWidthFound) ?_; rintro b6 _ ⟨hB6, rfl⟩; subst b6
  simp only [Wasm.wp_localSet_cons, Wasm.Locals.set?, Wasm.wp_localGet_cons, Wasm.Locals.get,
    List.length_cons, List.length_nil, List.getElem?_cons_zero, List.getElem?_cons_succ,
    List.set_cons_zero, List.set_cons_succ,
    show ¬ (7 < 3) by decide, show 7 < 3 + 10 by decide, show 7 - 3 = 4 by decide,
    ↓reduceIte, Wasm.wp_const_cons, Wasm.wp_eq_cons]
  have hWRange : wasmUtf8Width b0 = 1 ∨ wasmUtf8Width b0 = 2 ∨ wasmUtf8Width b0 = 3 ∨ wasmUtf8Width b0 = 4 := by
    unfold wasmUtf8Width; split <;> [left; split <;> [left; split <;> [right; split <;> [right; split <;> [right; left]]]]]
    all_goals first | rfl | (right; left; rfl) | (right; right; rfl) | (left; rfl)
  unfold wasmDecodeChar
  have hB0Eq : s.toByteArray.data.toList.getD p 0 = b0 := rfl
  have hMaskNat : ∀ (y : UInt8) (m : UInt32),
      (m &&& y.toUInt32).toNat = y.toNat &&& m.toNat := by
    intro y m
    rw [UInt32.and_comm, UInt32.toNat_and, UInt8.toNat_toUInt32]
  have hAndLe : ∀ (y : UInt8) (m : Nat), y.toNat &&& m ≤ m := fun _ _ => Nat.and_le_right
  have hIdx := (show 0 < 3 ∧ ¬ (3 < 3) ∧ 3 < 3 + 10 ∧ 3 - 3 = 0 ∧
      ¬ (4 < 3) ∧ 4 < 3 + 10 ∧ 4 - 3 = 1 ∧
      ¬ (6 < 3) ∧ 6 < 3 + 10 ∧ 6 - 3 = 3 ∧
      ¬ (7 < 3) ∧ 7 < 3 + 10 ∧ 7 - 3 = 4 ∧
      ¬ (8 < 3) ∧ 8 < 3 + 10 ∧ 8 - 3 = 5 ∧
      ¬ (9 < 3) ∧ 9 < 3 + 10 ∧ 9 - 3 = 6 ∧
      ¬ (10 < 3) ∧ 10 < 3 + 10 ∧ 10 - 3 = 7 ∧
      ¬ (11 < 3) ∧ 11 < 3 + 10 ∧ 11 - 3 = 8 ∧
      ¬ (12 < 3) ∧ 12 < 3 + 10 ∧ 12 - 3 = 9 by decide)
  rcases hIdx with ⟨hi0, hi3a, hi3b, hi3c, hi4a, hi4b, hi4c, hi6a, hi6b, hi6c, hi7a, hi7b, hi7c,
    hi8a, hi8b, hi8c, hi9a, hi9b, hi9c, hi10a, hi10b, hi10c, hi11a, hi11b, hi11c, hi12a, hi12b, hi12c⟩
  rcases hWRange with hW1 | hW2 | hW3 | hW4
  · -- width = 1
    rw [hB0Eq, hW1]
    apply Wasm.wp_iff_cons rfl
    rw [ite_eq_left (by decide)]
    simp only [Wasm.wp_localGet_cons, Wasm.Locals.get, List.length_cons, List.length_nil,
      hi8a, hi8b, hi8c, ↓reduceIte, List.getElem?_cons_zero, List.getElem?_cons_succ,
      Wasm.wp_ret_cons, FunctionBodyPost, hNP, hNR, List.drop_succ_cons, List.drop_zero,
      List.take_succ_cons, List.take_zero, List.cons_append, List.nil_append]
    exact ⟨trivial, by rw [hW1]; rfl⟩
  · -- width = 2
    rw [hW2] at hWidthBounds
    rw [hB0Eq, hW2]
    obtain ⟨_, hLt1, hIn1, hRd1⟩ := hByteRead 1 (by change p + 1 < _; omega)
    set b1 := s.toByteArray.data.toList.getD (p + 1) 0
    have hB1Eq : s.toByteArray.data.toList.getD (p + 1) 0 = b1 := rfl
    have hRd1' : b.mem.read8 (1 + UInt32.ofNat p + UInt32.ofNat ws.value + UInt32.ofNat headerBytes) = b1 := by
      simpa [b1] using hRd1
    apply Wasm.wp_iff_cons rfl; rw [ite_eq_right (by decide)]
    simp only [Wasm.wp_localGet_cons, Wasm.Locals.get, List.length_cons, List.length_nil,
      hi7a, hi7b, hi7c, ↓reduceIte, List.getElem?_cons_zero, List.getElem?_cons_succ,
      Wasm.wp_const_cons, Wasm.wp_eq_cons]
    apply Wasm.wp_iff_cons rfl; rw [ite_eq_left (by decide)]
    simp only [dec2, loadByteProg, appCont, dbl, List.append_assoc, List.cons_append, List.nil_append,
      Wasm.wp_localGet_cons, Wasm.Locals.get, Wasm.wp_const_cons, Wasm.wp_and_cons,
      Wasm.wp_localSet_cons, Wasm.Locals.set?, List.length_cons, List.length_nil,
      hi3a, hi3b, hi3c, hi4a, hi4b, hi4c, hi6a, hi6b, hi6c, hi8a, hi8b, hi8c,
      hi12a, hi12b, hi12c, List.getElem?_cons_zero, List.getElem?_cons_succ,
      List.set_cons_zero, List.set_cons_succ, Wasm.wp_add_cons, Wasm.wp_ltU_cons, hLt1, ↓reduceIte,
      Wasm.wp_eq_cons]
    refine wp_when_eq ?_
    simp only [Wasm.wp_localGet_cons, Wasm.Locals.get, Wasm.wp_add_cons, Wasm.wp_load8U_cons,
      Wasm.wp_localSet_cons, Wasm.Locals.set?, List.length_cons, List.length_nil,
      hi0, hi6a, hi6b, hi6c, hi9a, hi9b, hi9c, hi12a, hi12b, hi12c, ↓reduceIte,
      List.getElem?_cons_zero, List.getElem?_cons_succ, List.set_cons_zero, List.set_cons_succ,
      ite_eq_right hIn1, hRd1', Wasm.wp_const_cons, Wasm.wp_and_cons,
      hDouble6, Wasm.wp_ret_cons, FunctionBodyPost, hNP, hNR, List.drop_succ_cons, List.drop_zero,
      List.take_succ_cons, List.take_zero, List.cons_append, List.nil_append]
    refine ⟨trivial, ?_⟩
    rw [hW2]
    simp only [show ((2 : Nat) == 1) = false by decide, show ((2 : Nat) == 2) = true by decide,
      Bool.false_eq_true, ↓reduceIte]
    congr 2
    apply UInt32.toNat_inj.mp
    have h0 := hMaskNat b0 31
    have h1 := hMaskNat b1 63
    have h0b := hAndLe b0 31; have h1b := hAndLe b1 63
    rw [UInt32.toNat_add, UInt32.toNat_mul, show (64 : UInt32).toNat = 64 by decide,
      h0, h1, show (31 : UInt32).toNat = 31 by decide, show (63 : UInt32).toNat = 63 by decide,
      UInt32.toNat_ofNat_of_lt' (by rw [hU]; omega)]
    omega
  · -- width = 3
    rw [hW3] at hWidthBounds
    rw [hB0Eq, hW3]
    obtain ⟨_, hLt1, hIn1, hRd1⟩ := hByteRead 1 (by change p + 1 < _; omega)
    obtain ⟨_, hLt2, hIn2, hRd2⟩ := hByteRead 2 (by change p + 2 < _; omega)
    set b1 := s.toByteArray.data.toList.getD (p + 1) 0
    set b2 := s.toByteArray.data.toList.getD (p + 2) 0
    have hB1Eq : s.toByteArray.data.toList.getD (p + 1) 0 = b1 := rfl
    have hB2Eq : s.toByteArray.data.toList.getD (p + 2) 0 = b2 := rfl
    have hRd1' : b.mem.read8 (1 + UInt32.ofNat p + UInt32.ofNat ws.value + UInt32.ofNat headerBytes) = b1 := by
      simpa [b1] using hRd1
    have hRd2' : b.mem.read8 (2 + UInt32.ofNat p + UInt32.ofNat ws.value + UInt32.ofNat headerBytes) = b2 := by
      simpa [b2] using hRd2
    apply Wasm.wp_iff_cons rfl; rw [ite_eq_right (by decide)]
    simp only [Wasm.wp_localGet_cons, Wasm.Locals.get, List.length_cons, List.length_nil,
      hi7a, hi7b, hi7c, ↓reduceIte, List.getElem?_cons_zero, List.getElem?_cons_succ,
      Wasm.wp_const_cons, Wasm.wp_eq_cons]
    apply Wasm.wp_iff_cons rfl; rw [ite_eq_right (by decide)]
    simp only [Wasm.wp_localGet_cons, Wasm.Locals.get, List.length_cons, List.length_nil,
      hi7a, hi7b, hi7c, ↓reduceIte, List.getElem?_cons_zero, List.getElem?_cons_succ,
      Wasm.wp_const_cons, Wasm.wp_eq_cons]
    apply Wasm.wp_iff_cons rfl; rw [ite_eq_left (by decide)]
    simp only [dec3, loadByteProg, appCont, dbl, List.append_assoc, List.cons_append, List.nil_append,
      Wasm.wp_localGet_cons, Wasm.Locals.get, Wasm.wp_const_cons, Wasm.wp_and_cons,
      Wasm.wp_localSet_cons, Wasm.Locals.set?, List.length_cons, List.length_nil,
      hi3a, hi3b, hi3c, hi4a, hi4b, hi4c, hi6a, hi6b, hi6c, hi8a, hi8b, hi8c,
      hi12a, hi12b, hi12c, List.getElem?_cons_zero, List.getElem?_cons_succ,
      List.set_cons_zero, List.set_cons_succ, Wasm.wp_add_cons, Wasm.wp_ltU_cons, hLt1, ↓reduceIte,
      Wasm.wp_eq_cons]
    refine wp_when_eq ?_
    simp only [Wasm.wp_localGet_cons, Wasm.Locals.get, Wasm.wp_add_cons, Wasm.wp_load8U_cons,
      Wasm.wp_localSet_cons, Wasm.Locals.set?, List.length_cons, List.length_nil,
      hi0, hi3a, hi3b, hi3c, hi4a, hi4b, hi4c, hi6a, hi6b, hi6c, hi9a, hi9b, hi9c,
      hi12a, hi12b, hi12c, List.getElem?_cons_zero, List.getElem?_cons_succ,
      List.set_cons_zero, List.set_cons_succ, ite_eq_right hIn1, hRd1', Wasm.wp_const_cons,
      Wasm.wp_and_cons, hDouble6, Wasm.wp_ltU_cons, hLt2, ↓reduceIte, Wasm.wp_eq_cons]
    refine wp_when_eq ?_
    simp only [Wasm.wp_localGet_cons, Wasm.Locals.get, Wasm.wp_add_cons, Wasm.wp_load8U_cons,
      Wasm.wp_localSet_cons, Wasm.Locals.set?, List.length_cons, List.length_nil,
      hi0, hi6a, hi6b, hi6c, hi10a, hi10b, hi10c, hi12a, hi12b, hi12c, ↓reduceIte,
      List.getElem?_cons_zero, List.getElem?_cons_succ, List.set_cons_zero, List.set_cons_succ,
      ite_eq_right hIn2, hRd2', Wasm.wp_const_cons, Wasm.wp_and_cons, hDouble6, Wasm.wp_ret_cons,
      FunctionBodyPost, hNP, hNR, List.drop_succ_cons, List.drop_zero,
      List.take_succ_cons, List.take_zero, List.cons_append, List.nil_append]
    refine ⟨trivial, ?_⟩
    rw [hW3]
    simp only [show ((3 : Nat) == 1) = false by decide, show ((3 : Nat) == 2) = false by decide,
      show ((3 : Nat) == 3) = true by decide, Bool.false_eq_true, ↓reduceIte]
    congr 2
    apply UInt32.toNat_inj.mp
    have h0 := hMaskNat b0 15
    have h1 := hMaskNat b1 63
    have h2 := hMaskNat b2 63
    have h0b := hAndLe b0 15; have h1b := hAndLe b1 63; have h2b := hAndLe b2 63
    rw [UInt32.toNat_add, UInt32.toNat_mul, UInt32.toNat_add, UInt32.toNat_mul,
      show (64 : UInt32).toNat = 64 by decide, h0, h1, h2,
      show (15 : UInt32).toNat = 15 by decide, show (63 : UInt32).toNat = 63 by decide,
      UInt32.toNat_ofNat_of_lt' (by rw [hU]; omega)]
    omega
  · -- width = 4
    rw [hW4] at hWidthBounds
    rw [hB0Eq, hW4]
    obtain ⟨_, hLt1, hIn1, hRd1⟩ := hByteRead 1 (by change p + 1 < _; omega)
    obtain ⟨_, hLt2, hIn2, hRd2⟩ := hByteRead 2 (by change p + 2 < _; omega)
    obtain ⟨_, hLt3, hIn3, hRd3⟩ := hByteRead 3 (by change p + 3 < _; omega)
    set b1 := s.toByteArray.data.toList.getD (p + 1) 0
    set b2 := s.toByteArray.data.toList.getD (p + 2) 0
    set b3 := s.toByteArray.data.toList.getD (p + 3) 0
    have hB1Eq : s.toByteArray.data.toList.getD (p + 1) 0 = b1 := rfl
    have hB2Eq : s.toByteArray.data.toList.getD (p + 2) 0 = b2 := rfl
    have hB3Eq : s.toByteArray.data.toList.getD (p + 3) 0 = b3 := rfl
    have hRd1' : b.mem.read8 (1 + UInt32.ofNat p + UInt32.ofNat ws.value + UInt32.ofNat headerBytes) = b1 := by
      simpa [b1] using hRd1
    have hRd2' : b.mem.read8 (2 + UInt32.ofNat p + UInt32.ofNat ws.value + UInt32.ofNat headerBytes) = b2 := by
      simpa [b2] using hRd2
    have hRd3' : b.mem.read8 (3 + UInt32.ofNat p + UInt32.ofNat ws.value + UInt32.ofNat headerBytes) = b3 := by
      simpa [b3] using hRd3
    apply Wasm.wp_iff_cons rfl; rw [ite_eq_right (by decide)]
    simp only [Wasm.wp_localGet_cons, Wasm.Locals.get, List.length_cons, List.length_nil,
      hi7a, hi7b, hi7c, ↓reduceIte, List.getElem?_cons_zero, List.getElem?_cons_succ,
      Wasm.wp_const_cons, Wasm.wp_eq_cons]
    apply Wasm.wp_iff_cons rfl; rw [ite_eq_right (by decide)]
    simp only [Wasm.wp_localGet_cons, Wasm.Locals.get, List.length_cons, List.length_nil,
      hi7a, hi7b, hi7c, ↓reduceIte, List.getElem?_cons_zero, List.getElem?_cons_succ,
      Wasm.wp_const_cons, Wasm.wp_eq_cons]
    apply Wasm.wp_iff_cons rfl; rw [ite_eq_right (by decide)]
    simp only [Wasm.wp_localGet_cons, Wasm.Locals.get, List.length_cons, List.length_nil,
      hi7a, hi7b, hi7c, ↓reduceIte, List.getElem?_cons_zero, List.getElem?_cons_succ,
      Wasm.wp_const_cons, Wasm.wp_eq_cons]
    apply Wasm.wp_iff_cons rfl; rw [ite_eq_left (by decide)]
    simp only [dec4, loadByteProg, appCont, dbl, List.append_assoc, List.cons_append, List.nil_append,
      Wasm.wp_localGet_cons, Wasm.Locals.get, Wasm.wp_const_cons, Wasm.wp_and_cons,
      Wasm.wp_localSet_cons, Wasm.Locals.set?, List.length_cons, List.length_nil,
      hi3a, hi3b, hi3c, hi4a, hi4b, hi4c, hi6a, hi6b, hi6c, hi8a, hi8b, hi8c,
      hi12a, hi12b, hi12c,
      List.getElem?_cons_zero, List.getElem?_cons_succ, List.set_cons_zero, List.set_cons_succ,
      Wasm.wp_add_cons, Wasm.wp_ltU_cons, hLt1, ↓reduceIte, Wasm.wp_eq_cons]
    refine wp_when_eq ?_
    simp only [Wasm.wp_localGet_cons, Wasm.Locals.get, Wasm.wp_add_cons, Wasm.wp_load8U_cons,
      Wasm.wp_localSet_cons, Wasm.Locals.set?, List.length_cons, List.length_nil,
      hi0, hi3a, hi3b, hi3c, hi4a, hi4b, hi4c, hi6a, hi6b, hi6c, hi9a, hi9b, hi9c,
      hi12a, hi12b, hi12c,
      List.getElem?_cons_zero, List.getElem?_cons_succ, List.set_cons_zero, List.set_cons_succ,
      ite_eq_right hIn1, hRd1', Wasm.wp_const_cons, Wasm.wp_and_cons, hDouble6,
      Wasm.wp_ltU_cons, hLt2, ↓reduceIte, Wasm.wp_eq_cons]
    refine wp_when_eq ?_
    simp only [Wasm.wp_localGet_cons, Wasm.Locals.get, Wasm.wp_add_cons, Wasm.wp_load8U_cons,
      Wasm.wp_localSet_cons, Wasm.Locals.set?, List.length_cons, List.length_nil,
      hi0, hi3a, hi3b, hi3c, hi4a, hi4b, hi4c, hi6a, hi6b, hi6c,
      hi10a, hi10b, hi10c, hi12a, hi12b, hi12c,
      List.getElem?_cons_zero, List.getElem?_cons_succ, List.set_cons_zero, List.set_cons_succ,
      ite_eq_right hIn2, hRd2', Wasm.wp_const_cons, Wasm.wp_and_cons, hDouble6,
      Wasm.wp_ltU_cons, hLt3, ↓reduceIte, Wasm.wp_eq_cons]
    refine wp_when_eq ?_
    simp only [Wasm.wp_localGet_cons, Wasm.Locals.get, Wasm.wp_add_cons, Wasm.wp_load8U_cons,
      Wasm.wp_localSet_cons, Wasm.Locals.set?, List.length_cons, List.length_nil,
      hi0, hi6a, hi6b, hi6c, hi11a, hi11b, hi11c, hi12a, hi12b, hi12c, ↓reduceIte,
      List.getElem?_cons_zero, List.getElem?_cons_succ, List.set_cons_zero, List.set_cons_succ,
      ite_eq_right hIn3, hRd3', Wasm.wp_const_cons, Wasm.wp_and_cons, hDouble6, Wasm.wp_ret_cons,
      FunctionBodyPost, hNP, hNR, List.drop_succ_cons, List.drop_zero,
      List.take_succ_cons, List.take_zero, List.cons_append, List.nil_append]
    refine ⟨trivial, ?_⟩
    rw [hW4]
    simp only [show ((4 : Nat) == 1) = false by decide, show ((4 : Nat) == 2) = false by decide,
      show ((4 : Nat) == 3) = false by decide, show ((4 : Nat) == 4) = true by decide,
      Bool.false_eq_true, ↓reduceIte]
    congr 2
    apply UInt32.toNat_inj.mp
    have h0 := hMaskNat b0 7
    have h1 := hMaskNat b1 63
    have h2 := hMaskNat b2 63
    have h3 := hMaskNat b3 63
    have h0b := hAndLe b0 7; have h1b := hAndLe b1 63; have h2b := hAndLe b2 63; have h3b := hAndLe b3 63
    rw [UInt32.toNat_add, UInt32.toNat_mul, UInt32.toNat_add, UInt32.toNat_mul,
      UInt32.toNat_add, UInt32.toNat_mul, show (64 : UInt32).toNat = 64 by decide,
      h0, h1, h2, h3, show (7 : UInt32).toNat = 7 by decide, show (63 : UInt32).toNat = 63 by decide,
      UInt32.toNat_ofNat_of_lt' (by rw [hU]; omega)]
    omega

end SharedCallees

/-! ## Section 3b: Memory bridge (`HeapRel` → `StringAt`/`Nat64At`/`NatMultiLimbAt`) and allocating shared callees -/

section MemoryBridgeAndAllocCallees

open FirTalos.ResidentArrayReads (HeaderAt headerAt LiveHeader)
open FirTalos.Concrete.ResidentAllocator (setFrontierStore)
open Fir.Wasm.Emit.ResidentAllocator (oomFrontierMark)

/-- Derive `LiveHeader` from `readLiveHeader`, `SpecRcRel`, `hdr.persistent = true → hdr.refCount = 0`,
and `heapBase ≤ w.value`. -/
private theorem liveHeader_of_readLiveHeader {s : MemoryState} {w : Word32} {hdr : Header}
    {cell : Spec.HeapCell .bits32}
    (hRead : s.readLiveHeader w = .ok hdr)
    (hRc : SpecRcRel hdr cell)
    (hPersZero : hdr.persistent = true → hdr.refCount = 0)
    (hBase : heapBase ≤ w.value) :
    LiveHeader (UInt32.ofNat w.value) hdr := by
  have hFacts := MemoryState.PrefixExtension.readLiveHeader_facts s w hdr hRead
  have hHeap : w.classify = .heap := hFacts.1
  have hMod8 : w.value % 8 = 0 := by
    unfold Word32.classify at hHeap
    split at hHeap
    · cases hHeap
    · split at hHeap
      · cases hHeap
      · split at hHeap
        · assumption
        · cases hHeap
  have hToNat : (UInt32.ofNat w.value).toNat = w.value :=
    UInt32.toNat_ofNat_of_lt' (by simpa [wordModulus] using w.isLt)
  refine ⟨by rw [hToNat]; exact hBase, ?_, hFacts.2.2.1, ?_⟩
  · apply UInt32.toNat_inj.mp
    rw [UInt32.toNat_and, hToNat]
    change w.value &&& 7 = 0
    have := Nat.and_two_pow_sub_one_eq_mod w.value 3
    change w.value &&& 7 = w.value % 8 at this
    rw [this]; exact hMod8
  · constructor
    · exact hPersZero
    · intro hrc
      obtain ⟨hPersEq, hFrozEq, hDisj⟩ := hRc
      rcases hDisj with ⟨hCP, _, _⟩ | ⟨_, hCF⟩ | ⟨_, _, hGe1, _, hEqRc⟩
      · rw [hPersEq, hCP]
      · exfalso
        have hFroz : hdr.isFrozen = true := by rw [hFrozEq, hCF]
        have hNotFroz : hdr.isFrozen = false := by
          rw [Header.isFrozen_eq_false_iff, hrc, stickyRefCountThreshold_eq]; decide
        rw [hNotFroz] at hFroz; cases hFroz
      · exfalso; rw [hrc] at hEqRc; simp at hEqRc; omega

/-- Bridge from hosted/mirrored `HeapRel` + `Free` to `StringAt b.mem w str`. -/
theorem stringAt_of_heapRel {tables : ClosureTables} {start : Nat}
    {h : Spec.Heap .bits32} {s t : MemoryState} {am : AddrMap}
    {b : Wasm.Store Unit} {l : Spec.Location} {c : Spec.HeapCell .bits32}
    {w : Word32} {str : String}
    (hStartBase : heapBase ≤ start)
    (hMemRel : ResidentMemoryRel t b.mem)
    (hMir : Mirrors start s t)
    (hFree : Free s.released h s am)
    (hHeap : HeapRel tables h s am)
    (hCell : h[l]? = some c)
    (hLiveCell : c.live = true)
    (hObjStr : c.object = .string str)
    (hMap : am l = some w) :
    StringAt b.mem w str := by
  have hHeapT : HeapRel tables h t am := hMir.heapRel hHeap hFree.blocks
  obtain ⟨hdr, hReadS, hExtS, hRcS, hObjS⟩ := hHeap.at_live hCell hLiveCell hMap
  have hReadT : t.readLiveHeader w = .ok hdr := hMir.sameHeader hFree.blocks hCell hLiveCell hMap hReadS
  have hExact : hdr.ExactWords t.memory w :=
    hMir.exactWords hFree (.inr ⟨l, c, hCell, hLiveCell, hMap⟩) hHeap hReadT
  have hFactsT := MemoryState.PrefixExtension.readLiveHeader_facts t w hdr hReadT
  have hAbove : start ≤ w.value := hMir.above hReadS
  have hBase : heapBase ≤ w.value := Nat.le_trans hStartBase hAbove
  obtain ⟨hdr', hReadT', hExtT, hRcT, hObjT⟩ := hHeapT.at_live hCell hLiveCell hMap
  cases hReadT.symm.trans hReadT'
  simp only [ObjectRel, hObjStr] at hObjT
  obtain ⟨hKind, hAux0, hAux1, hShort, hAux2, hAux3, hAllocGeRaw, hBytesRel⟩ := hObjT
  have hLenBytes : (stringUtf8Bytes str).length = str.utf8ByteSize := by
    rw [stringUtf8Bytes_eq_toByteArray, Array.length_toList]; exact str.size_toByteArray
  have hWToNat : (UInt32.ofNat w.value).toNat = w.value :=
    UInt32.toNat_ofNat_of_lt' (by simpa [wordModulus] using w.isLt)
  have hCurInMem : t.heapCursor ≤ t.memory.size := hMir.frontier.cursorInBounds
  have hSzEq : t.memory.size = b.mem.pages * wasmPageBytes := hMemRel.size_eq
  have hSzLe : t.memory.size ≤ UInt32.size := hMemRel.size_le
  have hEndInMem : w.value + hdr.allocationBytes.toNat ≤ t.memory.size :=
    Nat.le_trans hExtT hCurInMem
  have hHeaderInMem : w.value + headerBytes ≤ t.memory.size := by
    have := hFactsT.2.2.2.1; omega
  have hAllocAlign : hdr.allocationBytes.toNat % 8 = 0 := hFactsT.2.2.2.2.1
  have hAllocGe : align8 (headerBytes + str.utf8ByteSize) ≤ hdr.allocationBytes.toNat := by
    rw [hLenBytes] at hAllocGeRaw
    unfold align8; omega
  have hLenFits : str.utf8ByteSize ≤ UInt32.size - (headerBytes + target.heapAlignment) := by
    have hHB : headerBytes + target.heapAlignment ≤ heapBase := by decide
    have hB : headerBytes = 32 := rfl
    have hA : target.heapAlignment = 8 := rfl
    have hU : UInt32.size = 4294967296 := rfl
    rw [hLenBytes] at hAllocGeRaw
    omega
  refine ⟨hdr, {
    headerAt := headerAt hMemRel hExact hHeaderInMem
    live := liveHeader_of_readLiveHeader hReadT hRcT
      (hFree.headers.header l c w hdr hCell hLiveCell hMap hReadS).2.2 hBase
    kind := hKind
    marker := hAux0
    len := by
      apply UInt32.toNat_inj.mp
      rw [hAux1, hLenBytes, UInt32.toNat_ofNat_of_lt' (by
        have hB : headerBytes = 32 := rfl; have hA : target.heapAlignment = 8 := rfl; omega)]
    aux2 := hAux2
    aux3 := hAux3
    lenFits := hLenFits
    short := by rw [← hLenBytes]; exact hShort
    allocGe := hAllocGe
    inAddrSpace := by rw [hWToNat]; exact Nat.le_trans hEndInMem hSzLe
    inPages := by rw [hWToNat, ← hSzEq]; exact hEndInMem
    byteAt := fun i hi => by
      have hiArr : i < str.toByteArray.data.size := by
        have hSzBA : str.toByteArray.data.size = str.utf8ByteSize := by
          cases hBA : str.toByteArray
          have := str.size_toByteArray
          simpa [ByteArray.size, hBA] using this
        omega
      have hGet : (stringUtf8Bytes str)[i]? = some (str.toByteArray.data[i]'hiArr) := by
        rw [stringUtf8Bytes_eq_toByteArray, List.getElem?_eq_getElem (by rw [Array.length_toList]; exact hiArr),
          Array.getElem_toList]
      have hRb := hBytesRel i (str.toByteArray.data[i]'hiArr) hGet
      have hLtMem : w.value + headerBytes + i < t.memory.size := by
        rw [hLenBytes] at hAllocGeRaw; omega
      have hByteEq := hMemRel.byte_eq (w.value + headerBytes + i) hLtMem
      simp only [LinearMemory.readByte, Array.getElem?_eq_getElem hLtMem, Except.ok.injEq] at hRb
      rw [hWToNat, hByteEq, hRb] }⟩

/-- Bridge from immediate tagged `Nat` (`v ≤ maxImmediatePayload`) to `Nat64At`. -/
theorem nat64At_of_immediate (mem : Wasm.Mem) {v : Nat} (hLe : v ≤ maxImmediatePayload) :
    Nat64At mem (Word32.encodeImmediate v hLe) v :=
  Or.inl ⟨hLe, rfl⟩

private theorem readNaturalLimbs_one {m : LinearMemory} {base v : Nat} {limb : UInt64}
    (hRd : m.readUInt64 (base + headerBytes) = .ok limb)
    (hLimbs : readNaturalLimbs m base 0 1 = .ok v) : limb.toNat = v := by
  have hStep : readNaturalLimbs m base 0 1 =
      (do let x ← m.readUInt64 (base + headerBytes + naturalLimbBytes * 0)
          let r ← readNaturalLimbs m base 1 0
          return x.toNat + UInt64.size * r) := rfl
  rw [hStep, Nat.mul_zero, Nat.add_zero, hRd] at hLimbs
  have hZero : readNaturalLimbs m base 1 0 = .ok 0 := rfl
  change (do let r ← readNaturalLimbs m base 1 0; return limb.toNat + UInt64.size * r) = .ok v at hLimbs
  rw [hZero] at hLimbs
  change Except.ok (limb.toNat + UInt64.size * 0) = .ok v at hLimbs
  rw [Nat.mul_zero, Nat.add_zero] at hLimbs
  exact Except.ok.inj hLimbs

/-- Bridge from a canonical live 1-limb heap `.natural v` (`maxImmediatePayload < v < 2^64`)
to `Nat64At b.mem w v`. -/
theorem nat64At_of_canonical_one_limb {tables : ClosureTables} {start : Nat}
    {h : Spec.Heap .bits32} {s t : MemoryState} {am : AddrMap}
    {b : Wasm.Store Unit} {l : Spec.Location} {c : Spec.HeapCell .bits32}
    {w : Word32} {v : Nat} {hdr : Header}
    (hStartBase : heapBase ≤ start)
    (hMemRel : ResidentMemoryRel t b.mem)
    (hMir : Mirrors start s t)
    (hFree : Free s.released h s am)
    (hHeap : HeapRel tables h s am)
    (hCell : h[l]? = some c)
    (hLiveCell : c.live = true)
    (hObjNat : c.object = .natural v)
    (hMap : am l = some w)
    (hReadS : s.readLiveHeader w = .ok hdr)
    (hGtImm : maxImmediatePayload < v)
    (hLt64 : v < UInt64.size)
    (hCanonAlloc : hdr.allocationBytes = UInt32.ofNat (headerBytes + naturalLimbBytes))
    (hCanonLimbs : hdr.aux1 = 1)
    (hCanonAux3 : hdr.aux3 = 0) :
    Nat64At b.mem w v := by
  have hHeapT : HeapRel tables h t am := hMir.heapRel hHeap hFree.blocks
  have hReadT : t.readLiveHeader w = .ok hdr := hMir.sameHeader hFree.blocks hCell hLiveCell hMap hReadS
  have hExact : hdr.ExactWords t.memory w :=
    hMir.exactWords hFree (.inr ⟨l, c, hCell, hLiveCell, hMap⟩) hHeap hReadT
  obtain ⟨hdr', hReadT', hExtT, hRcT, hObjT⟩ := hHeapT.at_live hCell hLiveCell hMap
  cases hReadT.symm.trans hReadT'
  simp only [ObjectRel, hObjNat] at hObjT
  obtain ⟨hKind, hAux0, _, hLimbs⟩ := hObjT
  have hBase : heapBase ≤ w.value := Nat.le_trans hStartBase (hMir.above hReadS)
  have hFactsT := MemoryState.PrefixExtension.readLiveHeader_facts t w hdr hReadT
  have hLiveHdr := liveHeader_of_readLiveHeader hReadT hRcT
    (hFree.headers.header l c w hdr hCell hLiveCell hMap hReadS).2.2 hBase
  have hEven : w.value % 2 = 0 := by
    have hHeapW := hFactsT.1
    unfold Word32.classify at hHeapW
    split at hHeapW
    · cases hHeapW
    · split at hHeapW
      · cases hHeapW
      · split at hHeapW
        · omega
        · cases hHeapW
  have hU32 : UInt32.size = 2 ^ 32 := rfl
  have hU64 : UInt64.size = 2 ^ 64 := rfl
  have hAlloc40 : hdr.allocationBytes.toNat = headerBytes + naturalLimbBytes := by
    rw [hCanonAlloc]; rfl
  have hCurInMem : t.heapCursor ≤ t.memory.size := hMir.frontier.cursorInBounds
  have hEndInMem : w.value + headerBytes + naturalLimbBytes ≤ t.memory.size := by omega
  have hWToNat : (UInt32.ofNat w.value).toNat = w.value :=
    UInt32.toNat_ofNat_of_lt' (by simpa [wordModulus] using w.isLt)
  have hLimbCount : hdr.aux1.toNat = 1 := by rw [hCanonLimbs]; rfl
  rw [hLimbCount] at hLimbs
  have hInLo : (w.value + headerBytes) + 3 < t.memory.size := by
    have hB : headerBytes = 32 := rfl; have hNL : naturalLimbBytes = 8 := rfl; omega
  have hInHi : (w.value + headerBytes + 4) + 3 < t.memory.size := by
    have hB : headerBytes = 32 := rfl; have hNL : naturalLimbBytes = 8 := rfl; omega
  set lo := b.mem.read32 (UInt32.ofNat (w.value + headerBytes))
  set hi := b.mem.read32 (UInt32.ofNat (w.value + headerBytes + 4))
  have hRd64' : t.memory.readUInt64 (w.value + headerBytes) =
      .ok (lo.toUInt64 + hi.toUInt64 * 4294967296) := by
    unfold LinearMemory.readUInt64
    rw [hMemRel.readUInt32_eq_read32 hInLo, hMemRel.readUInt32_eq_read32 hInHi]
    simp only [Bind.bind, Except.bind, pure, Except.pure]; rfl
  have hLimbEq := readNaturalLimbs_one hRd64' hLimbs
  have hLoLt : lo.toNat < UInt32.size := UInt32.toNat_lt lo
  have hHiLt : hi.toNat < UInt32.size := UInt32.toNat_lt hi
  have hVSum : lo.toNat + UInt32.size * hi.toNat = v := by
    rw [← hLimbEq]
    simp only [UInt64.toNat_add, UInt64.toNat_mul, UInt32.toNat_toUInt64, UInt64.reduceToNat]
    have hPow : (2 : Nat) ^ 32 = 4294967296 := rfl
    have hP64 : (2 : Nat) ^ 64 = 18446744073709551616 := rfl
    rw [hU32] at hLoLt hHiLt ⊢
    omega
  have hLoEq : lo.toNat = v % UInt32.size := by
    rw [← hVSum, Nat.mul_comm, Nat.add_mul_mod_self_right, Nat.mod_eq_of_lt hLoLt]
  have hHiEq : hi.toNat = v / UInt32.size := by
    rw [← hVSum, Nat.mul_comm, Nat.add_mul_div_right _ _ (by rw [hU32]; decide),
      Nat.div_eq_of_lt hLoLt, Nat.zero_add]
  have hAddrLo : UInt32.ofNat w.value + UInt32.ofNat headerBytes = UInt32.ofNat (w.value + headerBytes) := by
    rw [← UInt32.ofNat_add]
  have hAddrHi : UInt32.ofNat w.value + UInt32.ofNat (headerBytes + 4) =
      UInt32.ofNat (w.value + headerBytes + 4) := by
    rw [← UInt32.ofNat_add, Nat.add_assoc]
  refine Or.inr ⟨hGtImm, hLt64, hEven, hdr,
    headerAt hMemRel hExact (by have hB : headerBytes = 32 := rfl; have hNL : naturalLimbBytes = 8 := rfl; omega),
    hLiveHdr, hKind, hCanonAlloc, hAux0, hCanonLimbs, hCanonAux3, ?_, ?_, ?_⟩
  · rw [hWToNat, ← hMemRel.size_eq]; exact hEndInMem
  · rw [hAddrLo]
    apply UInt32.toNat_inj.mp
    rw [UInt32.toNat_ofNat_of_lt' (Nat.mod_lt _ (by rw [hU32]; decide))]
    exact hLoEq
  · rw [hAddrHi]
    apply UInt32.toNat_inj.mp
    rw [UInt32.toNat_ofNat_of_lt' (by rw [hU32]; rw [hU64] at hLt64; omega)]
    exact hHiEq

/-- Bridge from ANY live heap `.natural v` with `v ≥ 2^64` to `NatMultiLimbAt b.mem w`!
Used to construct genuine multi-limb counterexamples for all 5 `String.Pos.Raw.*` helpers. -/
theorem natMultiLimbAt_of_heapRel {tables : ClosureTables} {start : Nat}
    {h : Spec.Heap .bits32} {s t : MemoryState} {am : AddrMap}
    {b : Wasm.Store Unit} {l : Spec.Location} {c : Spec.HeapCell .bits32}
    {w : Word32} {v : Nat}
    (hStartBase : heapBase ≤ start)
    (hMemRel : ResidentMemoryRel t b.mem)
    (hMir : Mirrors start s t)
    (hFree : Free s.released h s am)
    (hHeap : HeapRel tables h s am)
    (hCell : h[l]? = some c)
    (hLiveCell : c.live = true)
    (hObjNat : c.object = .natural v)
    (hMap : am l = some w)
    (hGe64 : UInt64.size ≤ v) :
    NatMultiLimbAt b.mem w := by
  have hHeapT : HeapRel tables h t am := hMir.heapRel hHeap hFree.blocks
  obtain ⟨hdr, hReadS, _, _, _⟩ := hHeap.at_live hCell hLiveCell hMap
  have hReadT : t.readLiveHeader w = .ok hdr := hMir.sameHeader hFree.blocks hCell hLiveCell hMap hReadS
  have hExact : hdr.ExactWords t.memory w :=
    hMir.exactWords hFree (.inr ⟨l, c, hCell, hLiveCell, hMap⟩) hHeap hReadT
  obtain ⟨hdr', hReadT', hExtT, hRcT, hObjT⟩ := hHeapT.at_live hCell hLiveCell hMap
  cases hReadT.symm.trans hReadT'
  simp only [ObjectRel, hObjNat] at hObjT
  obtain ⟨hKind, _, hAllocGe, hLimbs⟩ := hObjT
  have hFactsT := MemoryState.PrefixExtension.readLiveHeader_facts t w hdr hReadT
  have hBase : heapBase ≤ w.value := Nat.le_trans hStartBase (hMir.above hReadS)
  have hEven : w.value % 2 = 0 := by
    have hHeapW := hFactsT.1
    unfold Word32.classify at hHeapW
    split at hHeapW
    · cases hHeapW
    · split at hHeapW
      · cases hHeapW
      · split at hHeapW
        · omega
        · cases hHeapW
  have hGe2 : 2 ≤ hdr.aux1.toNat := by
    by_contra hLt2
    have hCases : hdr.aux1.toNat = 0 ∨ hdr.aux1.toNat = 1 := by omega
    rcases hCases with h0 | h1
    · rw [h0] at hLimbs; simp [readNaturalLimbs] at hLimbs; unfold UInt64.size at hGe64; omega
    · rw [h1] at hLimbs
      unfold readNaturalLimbs at hLimbs
      simp only [Bind.bind, Except.bind, pure, Except.pure] at hLimbs
      split at hLimbs
      · cases hLimbs
      · next limb _ =>
        simp only [readNaturalLimbs, Nat.mul_zero, Nat.add_zero, Except.ok.injEq] at hLimbs
        have hLimbLt : limb.toNat < UInt64.size := UInt64.toNat_lt limb
        omega
  have hEndInMem : w.value + hdr.allocationBytes.toNat ≤ t.memory.size :=
    Nat.le_trans hExtT hMir.frontier.cursorInBounds
  have hHeaderInMem : w.value + headerBytes ≤ t.memory.size := by
    have := hFactsT.2.2.2.1; omega
  exact ⟨hEven, hdr, headerAt hMemRel hExact hHeaderInMem,
    liveHeader_of_readLiveHeader hReadT hRcT
      (hFree.headers.header l c w hdr hCell hLiveCell hMap hReadS).2.2 hBase,
    hKind, hGe2⟩

/-- Pure model of copying `cnt` bytes from `src` to `dst` using source byte function `f`. -/
def copyMemBytes (mem : Wasm.Mem) (dst : UInt32) (f : Nat → UInt8) : Nat → Wasm.Mem
  | 0 => mem
  | k + 1 => (copyMemBytes mem dst f k).write8 (dst + UInt32.ofNat k) (f k)

@[simp] theorem copyMemBytes_pages (mem : Wasm.Mem) (dst : UInt32) (f : Nat → UInt8) (k : Nat) :
    (copyMemBytes mem dst f k).pages = mem.pages := by
  induction k with
  | zero => rfl
  | succ k ih => simpa [copyMemBytes, Wasm.Mem.write8] using ih

theorem copyMemBytes_outside (mem : Wasm.Mem) {dst : UInt32} {f : Nat → UInt8} {k x : Nat}
    (hFit : dst.toNat + k ≤ UInt32.size)
    (out : x < dst.toNat ∨ dst.toNat + k ≤ x) :
    (copyMemBytes mem dst f k).bytes x = mem.bytes x := by
  have hU : UInt32.size = 4294967296 := rfl
  induction k with
  | zero => rfl
  | succ k ih =>
    have hOff : (dst + UInt32.ofNat k).toNat = dst.toNat + k := by
      rw [UInt32.toNat_add, UInt32.toNat_ofNat_of_lt' (by omega), Nat.mod_eq_of_lt (by omega)]
    rw [copyMemBytes, Wasm.Mem.write8]
    simp only [hOff, show x ≠ dst.toNat + k by omega, ↓reduceIte]
    exact ih (by omega) (by omega)

theorem copyMemBytes_inside (mem : Wasm.Mem) {dst : UInt32} {f : Nat → UInt8} {k i : Nat}
    (hFit : dst.toNat + k ≤ UInt32.size)
    (hi : i < k) :
    (copyMemBytes mem dst f k).bytes (dst.toNat + i) = f i := by
  have hU : UInt32.size = 4294967296 := rfl
  induction k with
  | zero => omega
  | succ k ih =>
    have hOff : (dst + UInt32.ofNat k).toNat = dst.toNat + k := by
      rw [UInt32.toNat_add, UInt32.toNat_ofNat_of_lt' (by omega), Nat.mod_eq_of_lt (by omega)]
    by_cases hLast : i = k
    · subst hLast
      rw [copyMemBytes, Wasm.Mem.write8]
      simp [hOff]
    · rw [copyMemBytes, Wasm.Mem.write8]
      simp only [hOff, show dst.toNat + i ≠ dst.toNat + k by omega, ↓reduceIte]
      exact ih (by omega) (by omega)

/-- `ResidentString.copyBytesFunction` copies `cnt` bytes from `[src, src + cnt)` to
disjoint `[dst, dst + cnt)` preserving all bytes outside `[dst, dst + cnt)` and globals. -/
theorem copyBytes_runs {sm : Fir.Wasm.Module} {n : Wasm.Module} {idx : Nat}
    {gf : Wasm.Function} {b : Wasm.Store Unit} {dst src : UInt32} {cnt : Nat}
    {tail : List Wasm.Value}
    (hClosed : n.imports = [])
    (hAdapt : FirTalos.function sm ResidentString.copyBytesFunction = .ok gf)
    (hFound : n.funcs[idx]? = some gf)
    (hCntLt : cnt < UInt32.size)
    (hDstFit : dst.toNat + cnt ≤ b.mem.pages * wasmPageBytes)
    (hSrcFit : src.toNat + cnt ≤ b.mem.pages * wasmPageBytes)
    (hDstU32 : dst.toNat + cnt ≤ UInt32.size)
    (hSrcU32 : src.toNat + cnt ≤ UInt32.size)
    (hDisj : dst.toNat + cnt ≤ src.toNat ∨ src.toNat + cnt ≤ dst.toNat) :
    Wasm.TerminatesWith {} n idx b
      ([.i32 (UInt32.ofNat cnt), .i32 src, .i32 dst] ++ tail)
      (fun b' out =>
        b' = { b with mem := copyMemBytes b.mem dst (fun i => b.mem.bytes (src.toNat + i)) cnt } ∧
        out = tail) := by
  have hBody : gf.body = [
      .loop 0 0 [
        .localGet 2, .const 0, .eq, .iff 0 0 [.ret] [],
        .localGet 0, .localGet 1, .load8U 0, .store8 0,
        .localGet 0, .const 1, .add, .localSet 0,
        .localGet 1, .const 1, .add, .localSet 1,
        .localGet 2, .const 1, .sub, .localSet 2,
        .br 0]] ++ FirTalos.functionTerminal sm ResidentString.copyBytesFunction :=
    adapted_body_of_map [] hAdapt (by simp) rfl
  have hSig := FirTalos.Correctness.function_preserves_signature hAdapt
  have hNP : gf.numParams = 3 := by simp [Wasm.Function.numParams, hSig.1, ResidentString.copyBytesFunction]
  have hNR : gf.results.length = 0 := by simp [hSig.2.2, ResidentString.copyBytesFunction]
  have hLoc : gf.locals = [] := by simp [hSig.2.1, ResidentString.copyBytesFunction]
  let f : Nat → UInt8 := fun i => b.mem.bytes (src.toNat + i)
  refine terminatesWith_of_wp_closed hClosed hFound ?_
  rw [hBody]
  have hInitEq : gf.toLocals (([Wasm.Value.i32 (UInt32.ofNat cnt), Wasm.Value.i32 src,
      Wasm.Value.i32 dst] ++ tail).take gf.numParams).reverse =
      { params := [Wasm.Value.i32 dst, Wasm.Value.i32 src, Wasm.Value.i32 (UInt32.ofNat cnt)],
        locals := [], values := [] } := by
    simp [Wasm.Function.toLocals, hNP, hLoc]
  rw [hInitEq]
  let Inv : Wasm.AssertionF Unit := fun st s =>
    ∃ k, k ≤ cnt ∧
      st = { b with mem := copyMemBytes b.mem dst f k } ∧
      s = { params := [.i32 (dst + UInt32.ofNat k), .i32 (src + UInt32.ofNat k),
            .i32 (UInt32.ofNat (cnt - k))],
            locals := [], values := [] }
  let μ : Wasm.Store Unit → Wasm.Locals → Nat := fun _ s =>
    match s.params with
    | [_, _, .i32 rem] => rem.toNat
    | _ => 0
  refine Wasm.wp_loop_cons Inv μ ⟨0, Nat.zero_le _, rfl, by simp⟩ ?_
  rintro st s ⟨k, hkLe, rfl, rfl⟩
  simp only [Wasm.wp_localGet_cons, Wasm.Locals.get, List.length_cons, List.length_nil,
    show 2 < 3 by decide, ↓reduceIte, List.getElem?_cons_succ, List.getElem?_cons_zero,
    Wasm.wp_const_cons, Wasm.wp_eq_cons]
  apply Wasm.wp_iff_cons rfl
  by_cases hDone : k = cnt
  · subst hDone
    rw [Nat.sub_self, ite_eq_left (by decide)]
    simp only [Wasm.wp_ret_cons, FunctionBodyPost, hNP, hNR, List.cons_append,
      List.drop_succ_cons, List.drop_zero, List.take_zero, List.nil_append]
    exact ⟨rfl, trivial⟩
  · have hU : UInt32.size = 4294967296 := rfl
    have hRemPos : 0 < cnt - k := by omega
    have hRemNe : UInt32.ofNat (cnt - k) ≠ 0 := by
      intro h0
      have := congrArg UInt32.toNat h0
      rw [UInt32.toNat_ofNat_of_lt' (by omega), show (0 : UInt32).toNat = 0 from rfl] at this
      omega
    rw [ite_eq_right (by simp [hRemNe])]
    rw [Wasm.wp_nil]
    dsimp only
    have hDstK : (dst + UInt32.ofNat k).toNat = dst.toNat + k := by
      rw [UInt32.toNat_add, UInt32.toNat_ofNat_of_lt' (by omega), Nat.mod_eq_of_lt (by omega)]
    have hSrcK : (src + UInt32.ofNat k).toNat = src.toNat + k := by
      rw [UInt32.toNat_add, UInt32.toNat_ofNat_of_lt' (by omega), Nat.mod_eq_of_lt (by omega)]
    have hInSrc : ¬ ((src + UInt32.ofNat k).toNat + (0 : UInt32).toNat + 1 >
        (copyMemBytes b.mem dst f k).pages * 65536) := by
      rw [copyMemBytes_pages, hSrcK]; unfold wasmPageBytes at hSrcFit; simp; omega
    have hInDst : ¬ ((dst + UInt32.ofNat k).toNat + (0 : UInt32).toNat + 1 >
        (copyMemBytes b.mem dst f k).pages * 65536) := by
      rw [copyMemBytes_pages, hDstK]; unfold wasmPageBytes at hDstFit; simp; omega
    have hReadSrc : (copyMemBytes b.mem dst f k).read8 (src + UInt32.ofNat k) = f k := by
      unfold Wasm.Mem.read8
      rw [hSrcK]
      exact copyMemBytes_outside b.mem (by omega) (by omega)
    have hByteRt : ∀ x : UInt8, x.toUInt32.toUInt8 = x := fun x => by
      apply UInt8.toNat_inj.mp; simp
    have hNextU32 (base : UInt32) :
        (1 : UInt32) + (base + UInt32.ofNat k) = base + UInt32.ofNat (k + 1) := by
      change UInt32.ofNat 1 + (base + UInt32.ofNat k) = base + UInt32.ofNat (k + 1)
      calc
        UInt32.ofNat 1 + (base + UInt32.ofNat k) =
            (UInt32.ofNat 1 + base) + UInt32.ofNat k := by
          exact (UInt32.add_assoc _ _ _).symm
        _ = (base + UInt32.ofNat 1) + UInt32.ofNat k := by
          rw [UInt32.add_comm (UInt32.ofNat 1) base]
        _ = base + (UInt32.ofNat 1 + UInt32.ofNat k) := by
          exact UInt32.add_assoc _ _ _
        _ = base + UInt32.ofNat (k + 1) := by
          rw [← UInt32.ofNat_add]
          congr 1
          congr 1
          exact Nat.add_comm _ _
    have hNextDst := hNextU32 dst
    have hNextSrc := hNextU32 src
    have hNextRem : UInt32.ofNat (cnt - k) - 1 = UInt32.ofNat (cnt - (k + 1)) := by
      apply UInt32.toNat_inj.mp
      rw [UInt32.toNat_sub, UInt32.toNat_ofNat_of_lt' (by omega),
        UInt32.toNat_ofNat_of_lt' (by omega), show (1 : UInt32).toNat = 1 by decide]
      omega
    simp only [List.take_zero, List.drop_zero, List.nil_append,
      Wasm.wp_localGet_cons, Wasm.Locals.get, Wasm.wp_load8U_cons, ite_eq_right hInSrc,
      Wasm.wp_store8_cons, ite_eq_right hInDst, UInt32.add_zero, hReadSrc, hByteRt,
      Wasm.wp_const_cons, Wasm.wp_add_cons, Wasm.wp_sub_cons, Wasm.wp_localSet_cons, Wasm.Locals.set?,
      Wasm.wp_br_cons, List.length_cons, List.length_nil,
      show 0 < 3 by decide, show 1 < 3 by decide, show 2 < 3 by decide, ↓reduceIte,
      List.getElem?_cons_zero, List.getElem?_cons_succ, List.set_cons_zero, List.set_cons_succ,
      hNextDst, hNextSrc, hNextRem]
    refine ⟨⟨k + 1, by omega, rfl, rfl⟩, ?_⟩
    dsimp only [μ]
    rw [UInt32.toNat_ofNat_of_lt' (by omega), UInt32.toNat_ofNat_of_lt' (by omega)]
    omega

/-- Write the 8-word concrete object header at `addr` with arbitrary `aux2`
(generalizing `LinkerLiteral.writeHeader32` to cover both `String` (`aux2 = 0`) and `ByteArray` (`aux2 = cap`)). -/
def writeHeader32Aux2 (mem : Wasm.Mem) (addr kindCode aux0 aux1 aux2 allocBytes : UInt32) : Wasm.Mem :=
  let m0 := mem.write32 (addr + UInt32.ofNat headerKindOffset) kindCode
  let m1 := m0.write32 (addr + UInt32.ofNat headerFlagsOffset) liveFlag
  let m2 := m1.write32 (addr + UInt32.ofNat headerRefCountOffset) 1
  let m3 := m2.write32 (addr + UInt32.ofNat headerAllocationBytesOffset) allocBytes
  let m4 := m3.write32 (addr + UInt32.ofNat headerAux0Offset) aux0
  let m5 := m4.write32 (addr + UInt32.ofNat headerAux1Offset) aux1
  let m6 := m5.write32 (addr + UInt32.ofNat headerAux2Offset) aux2
  m6.write32 (addr + UInt32.ofNat headerAux3Offset) 0

def containerAllocationStore (initial : Wasm.Store Unit)
    (addr kind marker len extra allocationBytes cursor : UInt32) : Wasm.Store Unit :=
  let allocatedMem := writeHeader32Aux2 initial.mem addr kind marker len extra allocationBytes
  let clearedMem := FirTalos.Binary.ContainerTail.zeroTailFill allocatedMem addr cursor allocationBytes
  { initial with mem := clearedMem }

private def containerHeaderProgram (kind marker extra : UInt32) : Wasm.Program := [
  .localGet 2, .const kind, .store32 (UInt32.ofNat headerKindOffset),
  .localGet 2, .const liveFlag, .store32 (UInt32.ofNat headerFlagsOffset),
  .localGet 2, .const 1, .store32 (UInt32.ofNat headerRefCountOffset),
  .localGet 2, .localGet 3, .store32 (UInt32.ofNat headerAllocationBytesOffset),
  .localGet 2, .const marker, .store32 (UInt32.ofNat headerAux0Offset),
  .localGet 2, .localGet 0, .store32 (UInt32.ofNat headerAux1Offset),
  .localGet 2, .const extra, .store32 (UInt32.ofNat headerAux2Offset),
  .localGet 2, .const 0, .store32 (UInt32.ofNat headerAux3Offset),
  .const (UInt32.ofNat headerBytes), .localGet 0, .add, .localSet 4]

private theorem wp_containerHeaderProgram
    {n : Wasm.Module} {initial : Wasm.Store Unit}
    {len cap addr allocationBytes cursor : UInt32}
    (kind marker extra : UInt32)
    (addressInMemory : addr.toNat + allocationBytes.toNat ≤ initial.mem.pages * wasmPageBytes)
    (headerFits : headerBytes ≤ allocationBytes.toNat)
    (cursorCalc : len + UInt32.ofNat headerBytes = cursor) :
    Wasm.wp n (containerHeaderProgram kind marker extra)
      (fun result => result = .Fallthrough
        { initial with mem := writeHeader32Aux2 initial.mem addr kind marker len extra allocationBytes }
        ⟨[.i32 len, .i32 cap], [.i32 addr, .i32 allocationBytes, .i32 cursor], []⟩)
      initial ⟨[.i32 len, .i32 cap], [.i32 addr, .i32 allocationBytes, .i32 0], []⟩ {} := by
  have hU : UInt32.size = 4294967296 := rfl
  have hB : headerBytes = 32 := rfl
  have hIn : ∀ off : Nat, off ≤ 28 →
      ¬ (addr.toNat + (UInt32.ofNat off).toNat + 4 > initial.mem.pages * 65536) := by
    intro off hoff
    rw [UInt32.toNat_ofNat_of_lt' (by omega : off < UInt32.size)]
    have hEndWithinHeader : off + 4 ≤ headerBytes := by rw [hB]; omega
    have hEndWithinAllocation : off + 4 ≤ allocationBytes.toNat := le_trans hEndWithinHeader headerFits
    unfold wasmPageBytes at addressInMemory
    omega
  have hIn0 := hIn headerKindOffset (by decide)
  have hIn4 := hIn headerFlagsOffset (by decide)
  have hIn8 := hIn headerRefCountOffset (by decide)
  have hIn12 := hIn headerAllocationBytesOffset (by decide)
  have hIn16 := hIn headerAux0Offset (by decide)
  have hIn20 := hIn headerAux1Offset (by decide)
  have hIn24 := hIn headerAux2Offset (by decide)
  have hIn28 := hIn headerAux3Offset (by decide)
  have hWrPages : ∀ (m : Wasm.Mem) (a v : UInt32), (m.write32 a v).pages = m.pages := fun _ _ _ => rfl
  have hCursorCalc : len + UInt32.ofNat 32 = cursor := by simpa [hB] using cursorCalc
  simp only [containerHeaderProgram, Wasm.wp_localGet_cons, Wasm.Locals.get,
    Wasm.wp_const_cons, Wasm.wp_store32_cons, Wasm.wp_add_cons, Wasm.wp_localSet_cons,
    Wasm.Locals.set?, List.length_cons, List.length_nil,
    show 0 < 2 by decide,
    show ¬ (2 < 2) by decide, show 2 < 2 + 3 by decide, show 2 - 2 = 0 by decide,
    show ¬ (3 < 2) by decide, show 3 < 2 + 3 by decide, show 3 - 2 = 1 by decide,
    show ¬ (4 < 2) by decide, show 4 < 2 + 3 by decide, show 4 - 2 = 2 by decide,
    ↓reduceIte, List.getElem?_cons_zero, List.getElem?_cons_succ,
    List.set_cons_zero, List.set_cons_succ,
    hWrPages, ite_eq_right hIn0, ite_eq_right hIn4, ite_eq_right hIn8, ite_eq_right hIn12,
    ite_eq_right hIn16, ite_eq_right hIn20, ite_eq_right hIn24, ite_eq_right hIn28,
    hB]
  rw [Wasm.wp_nil]
  simp only [hCursorCalc]
  rfl

private theorem maxContainerBytes_lt_u32 :
    Fir.Wasm.Emit.ResidentContainerLayout.maxContainerBytes < UInt32.size := by
  have hU : UInt32.size = 4294967296 := rfl
  unfold Fir.Wasm.Emit.ResidentContainerLayout.maxContainerBytes
  omega

private theorem containerTailInputBounds {size cap : Nat} {addr : UInt32}
    (hSize : size ≤ cap)
    (hCap : cap ≤ Fir.Wasm.Emit.ResidentContainerLayout.maxContainerBytes)
    (hAddrFit : addr.toNat + align8 (headerBytes + cap) ≤ UInt32.size)
    (extentBound : Nat)
    (hAddrIn : addr.toNat + align8 (headerBytes + cap) ≤ extentBound) :
    (UInt32.ofNat (align8 (headerBytes + cap))).toNat = align8 (headerBytes + cap) ∧
    (UInt32.ofNat (headerBytes + size)).toNat = headerBytes + size ∧
    (UInt32.ofNat (headerBytes + size)).toNat ≤
      (UInt32.ofNat (align8 (headerBytes + cap))).toNat ∧
    headerBytes ≤ (UInt32.ofNat (align8 (headerBytes + cap))).toNat ∧
    addr.toNat + (UInt32.ofNat (align8 (headerBytes + cap))).toNat ≤ UInt32.size ∧
    addr.toNat + (UInt32.ofNat (align8 (headerBytes + cap))).toNat ≤ extentBound ∧
    (UInt32.ofNat (align8 (headerBytes + cap))).toNat % 8 = 0 := by
  have hB : headerBytes = 32 := rfl
  have hEndNat : (UInt32.ofNat (align8 (headerBytes + cap))).toNat =
      align8 (headerBytes + cap) := by
    simpa [hB, Fir.Wasm.Bits32.headerBytes, Fir.Wasm.Bits32.align8,
      Fir.Wasm.Concrete.headerBytes, Fir.Wasm.Concrete.align8] using
      FirTalos.Binary.ContainerAlloc.containerAllocation_end_toNat hCap
  have hPayloadNat : (UInt32.ofNat (headerBytes + size)).toNat = headerBytes + size :=
    by
      simpa [hB, Fir.Wasm.Bits32.headerBytes, Fir.Wasm.Bits32.align8,
        Fir.Wasm.Concrete.headerBytes, Fir.Wasm.Concrete.align8] using
        FirTalos.Binary.ContainerAlloc.containerPayloadEnd_toNat hSize hCap
  refine ⟨hEndNat, hPayloadNat, ?_, ?_, ?_, ?_, ?_⟩
  · rw [hPayloadNat, hEndNat]
    simpa [hB, Fir.Wasm.Bits32.headerBytes, Fir.Wasm.Bits32.align8,
      Fir.Wasm.Concrete.headerBytes, Fir.Wasm.Concrete.align8] using
      FirTalos.Binary.ContainerAlloc.containerPayloadEnd_le_allocation hSize
  · rw [hEndNat]
    exact Nat.le_trans (by omega : headerBytes ≤ headerBytes + cap)
      (align8_ge (headerBytes + cap))
  · rw [hEndNat]
    exact hAddrFit
  · rw [hEndNat]
    exact hAddrIn
  · rw [hEndNat]
    exact align8_mod _

private theorem functionTerminal_nil_of_last_ret
    {sm : Fir.Wasm.Module} {f : Fir.Wasm.Function}
    (hLast : f.body.getLast? = some .ret) :
    FirTalos.functionTerminal sm f = [] := by
  unfold FirTalos.functionTerminal
  dsimp only
  cases hCheck : Fir.Wasm.checkInstructions
      { module := sm, function := f, locals := (f.params ++ f.locals).toList }
      (some []) f.body with
  | error err => rfl
  | ok flow =>
      by_cases hNone : flow.fallthrough.isNone
      · simp [hNone, hLast]
      · simp [hNone]

@[simp] theorem writeHeader32Aux2_pages (mem : Wasm.Mem) (addr kindCode aux0 aux1 aux2 allocBytes : UInt32) :
    (writeHeader32Aux2 mem addr kindCode aux0 aux1 aux2 allocBytes).pages = mem.pages := rfl

theorem writeHeader32Aux2_outside (mem : Wasm.Mem)
    {addr kindCode aux0 aux1 aux2 allocBytes : UInt32} {x : Nat}
    (hFit : addr.toNat + headerBytes ≤ UInt32.size)
    (out : x < addr.toNat ∨ addr.toNat + headerBytes ≤ x) :
    (writeHeader32Aux2 mem addr kindCode aux0 aux1 aux2 allocBytes).bytes x = mem.bytes x := by
  unfold writeHeader32Aux2
  have hU : UInt32.size = 4294967296 := rfl
  have hB : headerBytes = 32 := rfl
  have hAdd : ∀ off, off < 32 → (addr + UInt32.ofNat off).toNat = addr.toNat + off := fun off ho => by
    rw [UInt32.toNat_add, UInt32.toNat_ofNat_of_lt' (by omega), Nat.mod_eq_of_lt (by omega)]
  have h0 : (addr + UInt32.ofNat headerKindOffset).toNat = addr.toNat + 0 := hAdd 0 (by decide)
  have h4 : (addr + UInt32.ofNat headerFlagsOffset).toNat = addr.toNat + 4 := hAdd 4 (by decide)
  have h8 : (addr + UInt32.ofNat headerRefCountOffset).toNat = addr.toNat + 8 := hAdd 8 (by decide)
  have h12 : (addr + UInt32.ofNat headerAllocationBytesOffset).toNat = addr.toNat + 12 := hAdd 12 (by decide)
  have h16 : (addr + UInt32.ofNat headerAux0Offset).toNat = addr.toNat + 16 := hAdd 16 (by decide)
  have h20 : (addr + UInt32.ofNat headerAux1Offset).toNat = addr.toNat + 20 := hAdd 20 (by decide)
  have h24 : (addr + UInt32.ofNat headerAux2Offset).toNat = addr.toNat + 24 := hAdd 24 (by decide)
  have h28 : (addr + UInt32.ofNat headerAux3Offset).toNat = addr.toNat + 28 := hAdd 28 (by decide)
  rw [mem_write32_byte_outside (by omega),
      mem_write32_byte_outside (by omega),
      mem_write32_byte_outside (by omega),
      mem_write32_byte_outside (by omega),
      mem_write32_byte_outside (by omega),
      mem_write32_byte_outside (by omega),
      mem_write32_byte_outside (by omega),
      mem_write32_byte_outside (by omega)]

theorem writeHeader32Aux2_inside (mem : Wasm.Mem)
    {addr kindCode aux0 aux1 aux2 allocBytes : UInt32} {j r : Nat}
    (hFit : addr.toNat + headerBytes ≤ UInt32.size)
    (hj : j < 8) (hr : r < 4) :
    (writeHeader32Aux2 mem addr kindCode aux0 aux1 aux2 allocBytes).bytes (addr.toNat + 4 * j + r) =
      LinearMemory.byte32
        ([kindCode, liveFlag, 1, allocBytes, aux0, aux1, aux2, 0][j]'(by simp; exact hj))
        (8 * r) := by
  unfold writeHeader32Aux2
  have hU : UInt32.size = 4294967296 := rfl
  have hB : headerBytes = 32 := rfl
  have hAdd : ∀ off, off < 32 → (addr + UInt32.ofNat off).toNat = addr.toNat + off := fun off ho => by
    rw [UInt32.toNat_add, UInt32.toNat_ofNat_of_lt' (by omega), Nat.mod_eq_of_lt (by omega)]
  have h0 : (addr + UInt32.ofNat headerKindOffset).toNat = addr.toNat + 0 := hAdd 0 (by decide)
  have h4 : (addr + UInt32.ofNat headerFlagsOffset).toNat = addr.toNat + 4 := hAdd 4 (by decide)
  have h8 : (addr + UInt32.ofNat headerRefCountOffset).toNat = addr.toNat + 8 := hAdd 8 (by decide)
  have h12 : (addr + UInt32.ofNat headerAllocationBytesOffset).toNat = addr.toNat + 12 := hAdd 12 (by decide)
  have h16 : (addr + UInt32.ofNat headerAux0Offset).toNat = addr.toNat + 16 := hAdd 16 (by decide)
  have h20 : (addr + UInt32.ofNat headerAux1Offset).toNat = addr.toNat + 20 := hAdd 20 (by decide)
  have h24 : (addr + UInt32.ofNat headerAux2Offset).toNat = addr.toNat + 24 := hAdd 24 (by decide)
  have h28 : (addr + UInt32.ofNat headerAux3Offset).toNat = addr.toNat + 28 := hAdd 28 (by decide)
  interval_cases j
  · rw [mem_write32_byte_outside (by omega), mem_write32_byte_outside (by omega),
        mem_write32_byte_outside (by omega), mem_write32_byte_outside (by omega),
        mem_write32_byte_outside (by omega), mem_write32_byte_outside (by omega),
        mem_write32_byte_outside (by omega)]
    rw [show addr.toNat + 4 * 0 + r = (addr + UInt32.ofNat headerKindOffset).toNat + r by omega]
    exact mem_write32_byte_inside hr
  · rw [mem_write32_byte_outside (by omega), mem_write32_byte_outside (by omega),
        mem_write32_byte_outside (by omega), mem_write32_byte_outside (by omega),
        mem_write32_byte_outside (by omega), mem_write32_byte_outside (by omega)]
    rw [show addr.toNat + 4 * 1 + r = (addr + UInt32.ofNat headerFlagsOffset).toNat + r by omega]
    exact mem_write32_byte_inside hr
  · rw [mem_write32_byte_outside (by omega), mem_write32_byte_outside (by omega),
        mem_write32_byte_outside (by omega), mem_write32_byte_outside (by omega),
        mem_write32_byte_outside (by omega)]
    rw [show addr.toNat + 4 * 2 + r = (addr + UInt32.ofNat headerRefCountOffset).toNat + r by omega]
    exact mem_write32_byte_inside hr
  · rw [mem_write32_byte_outside (by omega), mem_write32_byte_outside (by omega),
        mem_write32_byte_outside (by omega), mem_write32_byte_outside (by omega)]
    rw [show addr.toNat + 4 * 3 + r = (addr + UInt32.ofNat headerAllocationBytesOffset).toNat + r by omega]
    exact mem_write32_byte_inside hr
  · rw [mem_write32_byte_outside (by omega), mem_write32_byte_outside (by omega),
        mem_write32_byte_outside (by omega)]
    rw [show addr.toNat + 4 * 4 + r = (addr + UInt32.ofNat headerAux0Offset).toNat + r by omega]
    exact mem_write32_byte_inside hr
  · rw [mem_write32_byte_outside (by omega), mem_write32_byte_outside (by omega)]
    rw [show addr.toNat + 4 * 5 + r = (addr + UInt32.ofNat headerAux1Offset).toNat + r by omega]
    exact mem_write32_byte_inside hr
  · rw [mem_write32_byte_outside (by omega)]
    rw [show addr.toNat + 4 * 6 + r = (addr + UInt32.ofNat headerAux2Offset).toNat + r by omega]
    exact mem_write32_byte_inside hr
  · rw [show addr.toNat + 4 * 7 + r = (addr + UInt32.ofNat headerAux3Offset).toNat + r by omega]
    exact mem_write32_byte_inside hr

/-- `ResidentString.allocateCapacityFunction` allocates a block of `align8 (32 + cap)` bytes via
`ResidentAllocator.allocateFunction` and initializes the 8-word string header. -/
theorem stringAllocateCapacity_runs {sm : Fir.Wasm.Module} {n : Wasm.Module}
    {idx oomIdx expIdx allocIdx : Nat} {gf gExp : Wasm.Function}
    {b b1 : Wasm.Store Unit} {len cap : Nat} {addr : UInt32} {tail : List Wasm.Value}
    (hClosed : n.imports = [])
    (hOomCall : FirTalos.callIndex? sm (.declaration ResidentAllocator.oomTrapName) = some oomIdx)
    (hExpCall : FirTalos.callIndex? sm (.declaration ResidentString.expectedAllocationName) = some expIdx)
    (hAllocCall : FirTalos.callIndex? sm (.declaration ResidentAllocator.allocateName) = some allocIdx)
    (hAdapt : FirTalos.function sm ResidentString.allocateCapacityFunction = .ok gf)
    (hFound : n.funcs[idx]? = some gf)
    (hExpAdapt : FirTalos.function sm ResidentString.expectedAllocationFunction = .ok gExp)
    (hExpFound : n.funcs[expIdx]? = some gExp)
    (hLe : len ≤ cap)
    (hFits : cap ≤ Fir.Wasm.Emit.ResidentContainerLayout.maxContainerBytes)
    (hAllocRun : Wasm.TerminatesWith {} n allocIdx b
      [.i32 (UInt32.ofNat (align8 (headerBytes + cap)))]
      (fun st' vs => st' = b1 ∧ vs = [.i32 addr] ∧
        addr.toNat % target.heapAlignment = 0 ∧
        addr.toNat + align8 (headerBytes + cap) ≤ UInt32.size ∧
        addr.toNat + align8 (headerBytes + cap) ≤ b1.mem.pages * wasmPageBytes))
    :
    Wasm.TerminatesWith {} n idx b
      ([.i32 (UInt32.ofNat cap), .i32 (UInt32.ofNat len)] ++ tail)
      (fun b' out =>
        b' = containerAllocationStore b1 addr ObjectKind.string.code stringUtf8Marker
          (UInt32.ofNat len) 0 (UInt32.ofNat (align8 (headerBytes + cap)))
          (UInt32.ofNat (headerBytes + len)) ∧
        out = .i32 addr :: tail ∧
        addr.toNat + align8 (headerBytes + cap) ≤ UInt32.size ∧
        addr.toNat + align8 (headerBytes + cap) ≤ b1.mem.pages * wasmPageBytes ∧
        addr.toNat % target.heapAlignment = 0) := by
  have hBody : gf.body = [
      .localGet 1, .localGet 0, .ltU, .iff 0 0 [.unreachable] [],
      .const (UInt32.ofNat Fir.Wasm.Emit.ResidentContainerLayout.maxContainerBytes),
      .localGet 1, .ltU, .iff 0 0 [.call oomIdx] [],
      .localGet 1, .call expIdx, .localSet 3,
      .localGet 3, .call allocIdx, .localSet 2,
      .localGet 2, .const ObjectKind.string.code, .store32 (UInt32.ofNat headerKindOffset),
      .localGet 2, .const liveFlag, .store32 (UInt32.ofNat headerFlagsOffset),
      .localGet 2, .const 1, .store32 (UInt32.ofNat headerRefCountOffset),
      .localGet 2, .localGet 3, .store32 (UInt32.ofNat headerAllocationBytesOffset),
      .localGet 2, .const stringUtf8Marker, .store32 (UInt32.ofNat headerAux0Offset),
      .localGet 2, .localGet 0, .store32 (UInt32.ofNat headerAux1Offset),
      .localGet 2, .const 0, .store32 (UInt32.ofNat headerAux2Offset),
      .localGet 2, .const 0, .store32 (UInt32.ofNat headerAux3Offset),
      .const (UInt32.ofNat headerBytes), .localGet 0, .add, .localSet 4] ++
      FirTalos.Binary.ContainerTail.zeroTailBytesProgram 2 4 3 ++ [.localGet 2, .ret] ++
      FirTalos.functionTerminal sm ResidentString.allocateCapacityFunction :=
    adapted_body_of_map [
      (ResidentAllocator.oomTrapName, oomIdx),
      (ResidentString.expectedAllocationName, expIdx),
      (ResidentAllocator.allocateName, allocIdx)] hAdapt
      (by simp [hOomCall, hExpCall, hAllocCall]) rfl
  have hSig := FirTalos.Correctness.function_preserves_signature hAdapt
  have hNP : gf.numParams = 2 := by simp [Wasm.Function.numParams, hSig.1, ResidentString.allocateCapacityFunction]
  have hNR : gf.results.length = 1 := by simp [hSig.2.2, ResidentString.allocateCapacityFunction]
  have hLoc : gf.locals = [.i32, .i32, .i32] := by
    simp [hSig.2.1, ResidentString.allocateCapacityFunction, FirTalos.abiKind, FirTalos.valueType, AbiKind.valueType]
  have hU : UInt32.size = 4294967296 := rfl
  have hB : headerBytes = 32 := rfl
  have hA : target.heapAlignment = 8 := rfl
  have hAllocBounds :
      addr.toNat % target.heapAlignment = 0 ∧
      addr.toNat + align8 (headerBytes + cap) ≤ UInt32.size ∧
      addr.toNat + align8 (headerBytes + cap) ≤ b1.mem.pages * wasmPageBytes := by
    obtain ⟨N, hN⟩ := hAllocRun
    obtain ⟨vs, st, _, hPost⟩ := hN N (by omega)
    rcases hPost with ⟨_, _, hAligned, hFit, hIn⟩
    exact ⟨hAligned, hFit, hIn⟩
  rcases hAllocBounds with ⟨hAddrAligned, hAddrFit, hAddrIn⟩
  have hCapLtU32 : cap < UInt32.size := Nat.lt_of_le_of_lt hFits maxContainerBytes_lt_u32
  have hLenLtU32 : len < UInt32.size := Nat.lt_of_le_of_lt (by omega) hCapLtU32
  have hExpectedFits : cap ≤ UInt32.size - (headerBytes + target.heapAlignment) :=
    FirTalos.Binary.ContainerAlloc.containerCap_le_expectedAllocationBound hFits
  have hCapNotLtLen : ¬ (UInt32.ofNat cap < UInt32.ofNat len) := by
    rw [UInt32.lt_iff_toNat_lt, UInt32.toNat_ofNat_of_lt' hCapLtU32,
      UInt32.toNat_ofNat_of_lt' hLenLtU32]; omega
  have hMaxNotLtCap : ¬ (UInt32.ofNat Fir.Wasm.Emit.ResidentContainerLayout.maxContainerBytes <
      UInt32.ofNat cap) := by
    rw [UInt32.lt_iff_toNat_lt, UInt32.toNat_ofNat_of_lt' maxContainerBytes_lt_u32,
      UInt32.toNat_ofNat_of_lt' hCapLtU32]; omega
  refine terminatesWith_of_wp_closed hClosed hFound ?_
  rw [hBody]
  have hInitEq : gf.toLocals (([Wasm.Value.i32 (UInt32.ofNat cap),
      Wasm.Value.i32 (UInt32.ofNat len)] ++ tail).take gf.numParams).reverse =
      { params := [Wasm.Value.i32 (UInt32.ofNat len), Wasm.Value.i32 (UInt32.ofNat cap)],
        locals := [Wasm.Value.i32 0, Wasm.Value.i32 0, Wasm.Value.i32 0], values := [] } := by
    simp [Wasm.Function.toLocals, hNP, hLoc, Wasm.ValueType.zero]
  rw [hInitEq]
  simp only [List.cons_append, Wasm.wp_localGet_cons, Wasm.Locals.get, List.length_cons, List.length_nil,
    show 0 < 2 by decide, show 1 < 2 by decide, ↓reduceIte,
    List.getElem?_cons_zero, List.getElem?_cons_succ, Wasm.wp_ltU_cons, ite_eq_right hCapNotLtLen]
  refine wp_when_eq ?_
  simp only [Wasm.wp_const_cons, Wasm.wp_localGet_cons, Wasm.Locals.get, List.length_cons, List.length_nil,
    show 1 < 2 by decide, ↓reduceIte, List.getElem?_cons_succ, List.getElem?_cons_zero,
    Wasm.wp_ltU_cons, ite_eq_right hMaxNotLtCap]
  apply Wasm.wp_iff_cons rfl; rw [ite_eq_right (by decide)]; rw [Wasm.wp_nil]; dsimp only
  simp only [List.take_zero, List.drop_zero, List.nil_append, Wasm.wp_localGet_cons, Wasm.Locals.get,
    List.length_cons, List.length_nil, show 1 < 2 by decide, ↓reduceIte,
    List.getElem?_cons_succ, List.getElem?_cons_zero]
  refine Wasm.wp_call_tw (stringExpectedAllocation_runs hClosed hExpAdapt hExpFound hExpectedFits) ?_
  rintro b0 _ ⟨hB0, rfl⟩; subst b0
  simp only [Wasm.wp_localSet_cons, Wasm.Locals.set?, Wasm.wp_localGet_cons, Wasm.Locals.get,
    List.length_cons, List.length_nil, show ¬ (3 < 2) by decide, show 3 < 2 + 3 by decide,
    show 3 - 2 = 1 by decide, ↓reduceIte, List.set_cons_succ, List.set_cons_zero,
    List.getElem?_cons_succ, List.getElem?_cons_zero]
  refine Wasm.wp_call_tw hAllocRun ?_
  rintro b1' vs hRunPost
  rcases hRunPost with ⟨hStore, hValues, _, _, _⟩
  subst b1'
  subst vs
  simp only [Wasm.wp_localSet_cons, Wasm.Locals.set?, List.length_cons, List.length_nil,
    show ¬ (2 < 2) by decide, show 2 < 2 + 3 by decide, show 2 - 2 = 0 by decide,
    ↓reduceIte, List.set_cons_zero]
  obtain ⟨hEndNat, hPayloadNat, hCursorLe, hHeaderFits, hAddressNoWrap,
    hAddressIn, hEndAligned⟩ :=
    containerTailInputBounds hLe hFits hAddrFit (b1.mem.pages * wasmPageBytes) hAddrIn
  have hCursorCalc : UInt32.ofNat len + UInt32.ofNat headerBytes =
      UInt32.ofNat (headerBytes + len) := by
    rw [← UInt32.ofNat_add, Nat.add_comm]
  let headerMem := writeHeader32Aux2 b1.mem addr ObjectKind.string.code
      stringUtf8Marker (UInt32.ofNat len) 0 (UInt32.ofNat (align8 (headerBytes + cap)))
  let headerStore : Wasm.Store Unit := { b1 with mem := headerMem }
  let startLocals : Wasm.Locals :=
    ⟨[.i32 (UInt32.ofNat len), .i32 (UInt32.ofNat cap)],
      [.i32 addr, .i32 (UInt32.ofNat (align8 (headerBytes + cap))), .i32 0], []⟩
  let headerLocals : Wasm.Locals :=
    ⟨[.i32 (UInt32.ofNat len), .i32 (UInt32.ofNat cap)],
      [.i32 addr, .i32 (UInt32.ofNat (align8 (headerBytes + cap))),
        .i32 (UInt32.ofNat (headerBytes + len))], []⟩
  have hPrefix : Wasm.wp n (containerHeaderProgram ObjectKind.string.code stringUtf8Marker 0)
      (fun result => result = .Fallthrough headerStore headerLocals) b1 startLocals {} := by
    exact wp_containerHeaderProgram ObjectKind.string.code stringUtf8Marker 0
      hAddressIn hHeaderFits hCursorCalc
  have hTail := FirTalos.Binary.ContainerTail.wp_zeroTailBytesBody
      (module := n) (env := {}) (initial := headerStore) (locals := headerLocals)
      (addressIndex := 2) (cursorIndex := 4) (endIndex := 3)
      (by rfl) (by rfl) (by rfl) (by decide) (by rfl)
      hCursorLe hEndAligned hAddressNoWrap
      (by simpa [headerStore, headerMem, writeHeader32Aux2_pages] using hAddressIn)
  let post : Wasm.Store Unit → List Wasm.Value → Prop := fun final out =>
    final = containerAllocationStore b1 addr ObjectKind.string.code stringUtf8Marker
        (UInt32.ofNat len) 0 (UInt32.ofNat (align8 (headerBytes + cap)))
        (UInt32.ofNat (headerBytes + len)) ∧
      out = .i32 addr :: tail ∧
      addr.toNat + align8 (headerBytes + cap) ≤ UInt32.size ∧
      addr.toNat + align8 (headerBytes + cap) ≤ b1.mem.pages * wasmPageBytes ∧
      addr.toNat % target.heapAlignment = 0
  have hFinalPost : post (containerAllocationStore b1 addr ObjectKind.string.code stringUtf8Marker
      (UInt32.ofNat len) 0 (UInt32.ofNat (align8 (headerBytes + cap)))
      (UInt32.ofNat (headerBytes + len))) (.i32 addr :: tail) := by
    exact ⟨rfl, rfl, hAddrFit, hAddrIn, hAddrAligned⟩
  have hTailReturn := wp_containerTail_then_return
      (g := gf) (Post := post) (initial := headerStore)
      (p0 := UInt32.ofNat len) (p1 := UInt32.ofNat cap) (addr := addr)
      (cursor := UInt32.ofNat (headerBytes + len))
      (endOffset := UInt32.ofNat (align8 (headerBytes + cap))) (tail := tail)
      hNP hNR hTail hFinalPost
  have hAfterAlloc : Wasm.wp n
      (containerHeaderProgram ObjectKind.string.code stringUtf8Marker 0 ++
        (FirTalos.Binary.ContainerTail.zeroTailBytesProgram 2 4 3 ++ [.localGet 2, .ret]))
      (FirTalos.Correctness.FunctionBodyPost gf
        ([.i32 (UInt32.ofNat cap), .i32 (UInt32.ofNat len)] ++ tail) post)
      b1 startLocals {} := by
    exact FirTalos.Binary.ContainerTail.wp_append_exact_fallthrough hPrefix hTailReturn
  have hLastRet : ResidentString.allocateCapacityFunction.body.getLast? = some .ret := by
    change (_ ++ [Fir.Wasm.Instruction.localGet ⟨`address⟩,
      Fir.Wasm.Instruction.ret]).getLast? = some Fir.Wasm.Instruction.ret
    rw [List.getLast?_append_of_ne_nil _ (by simp)]
    rfl
  have hTerminal := functionTerminal_nil_of_last_ret (sm := sm)
    (f := ResidentString.allocateCapacityFunction) hLastRet
  simpa [containerHeaderProgram, startLocals, headerStore, post,
    containerAllocationStore, List.append_assoc, hCursorCalc, hTerminal] using hAfterAlloc

/-- OOM trap of `ResidentString.allocateCapacityFunction` when `ResidentAllocator.allocateFunction` traps. -/
theorem stringAllocateCapacity_oom_runs {sm : Fir.Wasm.Module} {n : Wasm.Module}
    {idx oomIdx expIdx allocIdx : Nat} {gf gExp : Wasm.Function}
    {b bOom : Wasm.Store Unit} {len cap : Nat} {tail : List Wasm.Value}
    (hClosed : n.imports = [])
    (hOomCall : FirTalos.callIndex? sm (.declaration ResidentAllocator.oomTrapName) = some oomIdx)
    (hExpCall : FirTalos.callIndex? sm (.declaration ResidentString.expectedAllocationName) = some expIdx)
    (hAllocCall : FirTalos.callIndex? sm (.declaration ResidentAllocator.allocateName) = some allocIdx)
    (hAdapt : FirTalos.function sm ResidentString.allocateCapacityFunction = .ok gf)
    (hFound : n.funcs[idx]? = some gf)
    (hExpAdapt : FirTalos.function sm ResidentString.expectedAllocationFunction = .ok gExp)
    (hExpFound : n.funcs[expIdx]? = some gExp)
    (hLe : len ≤ cap)
    (hFits : cap ≤ Fir.Wasm.Emit.ResidentContainerLayout.maxContainerBytes)
    (hAllocOom : ∃ N, ∀ fuel ≥ N,
      Wasm.run fuel n allocIdx b [.i32 (UInt32.ofNat (align8 (headerBytes + cap)))] {} =
        .Trap bOom "unreachable") :
    ∃ N, ∀ fuel ≥ N,
      Wasm.run fuel n idx b ([.i32 (UInt32.ofNat cap), .i32 (UInt32.ofNat len)] ++ tail) {} =
        .Trap bOom "unreachable" := by
  have hBody : gf.body = [
      .localGet 1, .localGet 0, .ltU, .iff 0 0 [.unreachable] [],
      .const (UInt32.ofNat Fir.Wasm.Emit.ResidentContainerLayout.maxContainerBytes),
      .localGet 1, .ltU, .iff 0 0 [.call oomIdx] [],
      .localGet 1, .call expIdx, .localSet 3,
      .localGet 3, .call allocIdx, .localSet 2,
      .localGet 2, .const ObjectKind.string.code, .store32 (UInt32.ofNat headerKindOffset),
      .localGet 2, .const liveFlag, .store32 (UInt32.ofNat headerFlagsOffset),
      .localGet 2, .const 1, .store32 (UInt32.ofNat headerRefCountOffset),
      .localGet 2, .localGet 3, .store32 (UInt32.ofNat headerAllocationBytesOffset),
      .localGet 2, .const stringUtf8Marker, .store32 (UInt32.ofNat headerAux0Offset),
      .localGet 2, .localGet 0, .store32 (UInt32.ofNat headerAux1Offset),
      .localGet 2, .const 0, .store32 (UInt32.ofNat headerAux2Offset),
      .localGet 2, .const 0, .store32 (UInt32.ofNat headerAux3Offset),
      .const (UInt32.ofNat headerBytes), .localGet 0, .add, .localSet 4] ++
      FirTalos.Binary.ContainerTail.zeroTailBytesProgram 2 4 3 ++ [.localGet 2, .ret] ++
      FirTalos.functionTerminal sm ResidentString.allocateCapacityFunction :=
    adapted_body_of_map [
      (ResidentAllocator.oomTrapName, oomIdx),
      (ResidentString.expectedAllocationName, expIdx),
      (ResidentAllocator.allocateName, allocIdx)] hAdapt
      (by simp [hOomCall, hExpCall, hAllocCall]) rfl
  have hSig := FirTalos.Correctness.function_preserves_signature hAdapt
  have hNP : gf.numParams = 2 := by simp [Wasm.Function.numParams, hSig.1, ResidentString.allocateCapacityFunction]
  have hLoc : gf.locals = [.i32, .i32, .i32] := by
    simp [hSig.2.1, ResidentString.allocateCapacityFunction, FirTalos.abiKind, FirTalos.valueType, AbiKind.valueType]
  have hU : UInt32.size = 4294967296 := rfl
  have hB : headerBytes = 32 := rfl
  have hA : target.heapAlignment = 8 := rfl
  have hCapLtU32 : cap < UInt32.size := Nat.lt_of_le_of_lt hFits maxContainerBytes_lt_u32
  have hLenLtU32 : len < UInt32.size := Nat.lt_of_le_of_lt (by omega) hCapLtU32
  have hCapNotLtLen : ¬ (UInt32.ofNat cap < UInt32.ofNat len) := by
    rw [UInt32.lt_iff_toNat_lt, UInt32.toNat_ofNat_of_lt' hCapLtU32,
      UInt32.toNat_ofNat_of_lt' hLenLtU32]; omega
  have hMaxNotLtCap : ¬ (UInt32.ofNat Fir.Wasm.Emit.ResidentContainerLayout.maxContainerBytes <
      UInt32.ofNat cap) := by
    rw [UInt32.lt_iff_toNat_lt, UInt32.toNat_ofNat_of_lt' maxContainerBytes_lt_u32,
      UInt32.toNat_ofNat_of_lt' hCapLtU32]; omega
  refine run_trap_of_wp_closed hClosed hFound ?_
  rw [hBody]
  have hInitEq : gf.toLocals (([Wasm.Value.i32 (UInt32.ofNat cap),
      Wasm.Value.i32 (UInt32.ofNat len)] ++ tail).take gf.numParams).reverse =
      { params := [Wasm.Value.i32 (UInt32.ofNat len), Wasm.Value.i32 (UInt32.ofNat cap)],
        locals := [Wasm.Value.i32 0, Wasm.Value.i32 0, Wasm.Value.i32 0], values := [] } := by
    simp [Wasm.Function.toLocals, hNP, hLoc, Wasm.ValueType.zero]
  rw [hInitEq]
  simp only [List.cons_append, Wasm.wp_localGet_cons, Wasm.Locals.get, List.length_cons, List.length_nil,
    show 0 < 2 by decide, show 1 < 2 by decide, ↓reduceIte,
    List.getElem?_cons_zero, List.getElem?_cons_succ, Wasm.wp_ltU_cons, ite_eq_right hCapNotLtLen]
  refine wp_when_eq ?_
  simp only [Wasm.wp_const_cons, Wasm.wp_localGet_cons, Wasm.Locals.get, List.length_cons, List.length_nil,
    show 1 < 2 by decide, ↓reduceIte, List.getElem?_cons_succ, List.getElem?_cons_zero,
    Wasm.wp_ltU_cons, ite_eq_right hMaxNotLtCap]
  apply Wasm.wp_iff_cons rfl; rw [ite_eq_right (by decide)]; rw [Wasm.wp_nil]; dsimp only
  simp only [List.take_zero, List.drop_zero, List.nil_append, Wasm.wp_localGet_cons, Wasm.Locals.get,
    List.length_cons, List.length_nil, show 1 < 2 by decide, ↓reduceIte,
    List.getElem?_cons_succ, List.getElem?_cons_zero]
  have hExpectedFits : cap ≤ UInt32.size - (headerBytes + target.heapAlignment) :=
    FirTalos.Binary.ContainerAlloc.containerCap_le_expectedAllocationBound hFits
  refine Wasm.wp_call_tw (stringExpectedAllocation_runs hClosed hExpAdapt hExpFound hExpectedFits) ?_
  rintro b0 _ ⟨hB0, rfl⟩; subst b0
  simp only [Wasm.wp_localSet_cons, Wasm.Locals.set?, Wasm.wp_localGet_cons, Wasm.Locals.get,
    List.length_cons, List.length_nil, show ¬ (3 < 2) by decide, show 3 < 2 + 3 by decide,
    show 3 - 2 = 1 by decide, ↓reduceIte, List.set_cons_succ, List.set_cons_zero,
    List.getElem?_cons_succ, List.getElem?_cons_zero]
  exact wp_call_trap hAllocOom rfl

/-- Oversize string capacity traps through the shared marked OOM helper before
the expected-allocation or heap allocator calls. -/
theorem stringAllocateCapacity_oom_cap_runs {sm : Fir.Wasm.Module} {n : Wasm.Module}
    {idx oomIdx expIdx allocIdx g : Nat} {gf gOom : Wasm.Function}
    {b : Wasm.Store Unit} {len cap : Nat} {tail : List Wasm.Value}
    (hClosed : n.imports = [])
    (hOomCall : FirTalos.callIndex? sm (.declaration ResidentAllocator.oomTrapName) = some oomIdx)
    (hExpCall : FirTalos.callIndex? sm (.declaration ResidentString.expectedAllocationName) = some expIdx)
    (hAllocCall : FirTalos.callIndex? sm (.declaration ResidentAllocator.allocateName) = some allocIdx)
    (hAdapt : FirTalos.function sm ResidentString.allocateCapacityFunction = .ok gf)
    (hFound : n.funcs[idx]? = some gf)
    (hOomAdapt : FirTalos.function sm (ResidentAllocator.oomTrapFunction g) = .ok gOom)
    (hOomFound : n.funcs[oomIdx]? = some gOom)
    (hGlobal : g < b.globals.globals.length)
    (hLe : len ≤ cap)
    (hCapTooBig : Fir.Wasm.Emit.ResidentContainerLayout.maxContainerBytes < cap)
    (hCapLt : cap < UInt32.size) :
    ∃ N, ∀ fuel ≥ N,
      Wasm.run fuel n idx b ([.i32 (UInt32.ofNat cap), .i32 (UInt32.ofNat len)] ++ tail) {} =
        .Trap (setFrontierStore b g oomFrontierMark) "unreachable" := by
  have hBody : gf.body = [
      .localGet 1, .localGet 0, .ltU, .iff 0 0 [.unreachable] [],
      .const (UInt32.ofNat Fir.Wasm.Emit.ResidentContainerLayout.maxContainerBytes),
      .localGet 1, .ltU, .iff 0 0 [.call oomIdx] [],
      .localGet 1, .call expIdx, .localSet 3,
      .localGet 3, .call allocIdx, .localSet 2,
      .localGet 2, .const ObjectKind.string.code, .store32 (UInt32.ofNat headerKindOffset),
      .localGet 2, .const liveFlag, .store32 (UInt32.ofNat headerFlagsOffset),
      .localGet 2, .const 1, .store32 (UInt32.ofNat headerRefCountOffset),
      .localGet 2, .localGet 3, .store32 (UInt32.ofNat headerAllocationBytesOffset),
      .localGet 2, .const stringUtf8Marker, .store32 (UInt32.ofNat headerAux0Offset),
      .localGet 2, .localGet 0, .store32 (UInt32.ofNat headerAux1Offset),
      .localGet 2, .const 0, .store32 (UInt32.ofNat headerAux2Offset),
      .localGet 2, .const 0, .store32 (UInt32.ofNat headerAux3Offset),
      .const (UInt32.ofNat headerBytes), .localGet 0, .add, .localSet 4] ++
      FirTalos.Binary.ContainerTail.zeroTailBytesProgram 2 4 3 ++ [.localGet 2, .ret] ++
      FirTalos.functionTerminal sm ResidentString.allocateCapacityFunction :=
    adapted_body_of_map [
      (ResidentAllocator.oomTrapName, oomIdx),
      (ResidentString.expectedAllocationName, expIdx),
      (ResidentAllocator.allocateName, allocIdx)] hAdapt
      (by simp [hOomCall, hExpCall, hAllocCall]) rfl
  have hSig := FirTalos.Correctness.function_preserves_signature hAdapt
  have hNP : gf.numParams = 2 := by
    simp [Wasm.Function.numParams, hSig.1, ResidentString.allocateCapacityFunction]
  have hLoc : gf.locals = [.i32, .i32, .i32] := by
    simp [hSig.2.1, ResidentString.allocateCapacityFunction, FirTalos.abiKind,
      FirTalos.valueType, AbiKind.valueType]
  have hCapNotLtLen : ¬ (UInt32.ofNat cap < UInt32.ofNat len) := by
    rw [UInt32.lt_iff_toNat_lt, UInt32.toNat_ofNat_of_lt' hCapLt,
      UInt32.toNat_ofNat_of_lt' (by omega)]
    omega
  have hMaxLtCap : UInt32.ofNat Fir.Wasm.Emit.ResidentContainerLayout.maxContainerBytes <
      UInt32.ofNat cap := by
    rw [UInt32.lt_iff_toNat_lt, UInt32.toNat_ofNat_of_lt' maxContainerBytes_lt_u32,
      UInt32.toNat_ofNat_of_lt' hCapLt]
    exact hCapTooBig
  refine run_trap_of_wp_closed hClosed hFound ?_
  rw [hBody]
  have hInitEq : gf.toLocals (([Wasm.Value.i32 (UInt32.ofNat cap),
      Wasm.Value.i32 (UInt32.ofNat len)] ++ tail).take gf.numParams).reverse =
      { params := [Wasm.Value.i32 (UInt32.ofNat len), Wasm.Value.i32 (UInt32.ofNat cap)],
        locals := [Wasm.Value.i32 0, Wasm.Value.i32 0, Wasm.Value.i32 0], values := [] } := by
    simp [Wasm.Function.toLocals, hNP, hLoc, Wasm.ValueType.zero]
  rw [hInitEq]
  simp only [List.cons_append, Wasm.wp_localGet_cons, Wasm.Locals.get,
    List.length_cons, List.length_nil, show 0 < 2 by decide, show 1 < 2 by decide,
    ↓reduceIte, List.getElem?_cons_zero, List.getElem?_cons_succ,
    Wasm.wp_ltU_cons, ite_eq_right hCapNotLtLen]
  refine wp_when_eq ?_
  simp only [Wasm.wp_const_cons, Wasm.wp_localGet_cons, Wasm.Locals.get,
    List.length_cons, List.length_nil, show 1 < 2 by decide, ↓reduceIte,
    List.getElem?_cons_succ, List.getElem?_cons_zero, Wasm.wp_ltU_cons,
    hMaxLtCap, ↓reduceIte]
  apply Wasm.wp_iff_cons rfl
  rw [ite_eq_left (by decide)]
  exact wp_call_trap (oomTrap_traps hClosed hOomAdapt hOomFound
    ⟨b.globals.globals[g], List.getElem?_eq_getElem hGlobal⟩ (args := [])) rfl

/-- `ResidentString.allocateFunction` delegates to `allocateCapacityFunction(len, len)`. -/
theorem stringAllocate_runs {sm : Fir.Wasm.Module} {n : Wasm.Module}
    {idx capIdx : Nat} {gf : Wasm.Function}
    {b b1 : Wasm.Store Unit} {len : Nat} {addr : UInt32} {tail : List Wasm.Value}
    (hClosed : n.imports = [])
    (hCapCall : FirTalos.callIndex? sm (.declaration ResidentString.allocateCapacityName) = some capIdx)
    (hAdapt : FirTalos.function sm ResidentString.allocateFunction = .ok gf)
    (hFound : n.funcs[idx]? = some gf)
    (hCapRun : Wasm.TerminatesWith {} n capIdx b
      [.i32 (UInt32.ofNat len), .i32 (UInt32.ofNat len)]
      (fun st' vs => st' = b1 ∧ vs = [.i32 addr])) :
    Wasm.TerminatesWith {} n idx b (.i32 (UInt32.ofNat len) :: tail)
      (fun b' out => b' = b1 ∧ out = .i32 addr :: tail) := by
  have hBody : gf.body = [.localGet 0, .localGet 0, .call capIdx, .ret] ++
      FirTalos.functionTerminal sm ResidentString.allocateFunction :=
    adapted_body_of_map [(ResidentString.allocateCapacityName, capIdx)] hAdapt
      (by simp [hCapCall]) rfl
  have hSig := FirTalos.Correctness.function_preserves_signature hAdapt
  have hNP : gf.numParams = 1 := by simp [Wasm.Function.numParams, hSig.1, ResidentString.allocateFunction]
  have hNR : gf.results.length = 1 := by simp [hSig.2.2, ResidentString.allocateFunction]
  have hLoc : gf.locals = [] := by simp [hSig.2.1, ResidentString.allocateFunction]
  refine terminatesWith_of_wp_closed hClosed hFound ?_
  rw [hBody]
  have hInitEq : gf.toLocals ((.i32 (UInt32.ofNat len) :: tail).take gf.numParams).reverse =
      { params := [.i32 (UInt32.ofNat len)], locals := [], values := [] } := by
    simp [Wasm.Function.toLocals, hNP, hLoc]
  rw [hInitEq]
  simp only [List.cons_append, Wasm.wp_localGet_cons, Wasm.Locals.get, List.length_cons, List.length_nil,
    show 0 < 1 by decide, ↓reduceIte, List.getElem?_cons_zero]
  refine Wasm.wp_call_tw hCapRun ?_
  rintro b1' _ ⟨hB1', rfl⟩; subst b1'
  simp only [Wasm.wp_ret_cons, FunctionBodyPost, hNP, hNR, List.drop_succ_cons, List.drop_zero,
    List.take_succ_cons, List.take_zero, List.cons_append, List.nil_append]
  exact ⟨trivial, trivial⟩

/-- OOM trap propagation through `ResidentString.allocateFunction`. -/
theorem stringAllocate_oom_runs {sm : Fir.Wasm.Module} {n : Wasm.Module}
    {idx capIdx : Nat} {gf : Wasm.Function}
    {b bOom : Wasm.Store Unit} {len : Nat} {tail : List Wasm.Value}
    (hClosed : n.imports = [])
    (hCapCall : FirTalos.callIndex? sm (.declaration ResidentString.allocateCapacityName) = some capIdx)
    (hAdapt : FirTalos.function sm ResidentString.allocateFunction = .ok gf)
    (hFound : n.funcs[idx]? = some gf)
    (hCapOom : ∃ N, ∀ fuel ≥ N,
      Wasm.run fuel n capIdx b [.i32 (UInt32.ofNat len), .i32 (UInt32.ofNat len)] {} =
        .Trap bOom "unreachable") :
    ∃ N, ∀ fuel ≥ N,
      Wasm.run fuel n idx b (.i32 (UInt32.ofNat len) :: tail) {} =
        .Trap bOom "unreachable" := by
  have hBody : gf.body = [.localGet 0, .localGet 0, .call capIdx, .ret] ++
      FirTalos.functionTerminal sm ResidentString.allocateFunction :=
    adapted_body_of_map [(ResidentString.allocateCapacityName, capIdx)] hAdapt
      (by simp [hCapCall]) rfl
  have hSig := FirTalos.Correctness.function_preserves_signature hAdapt
  have hNP : gf.numParams = 1 := by simp [Wasm.Function.numParams, hSig.1, ResidentString.allocateFunction]
  have hLoc : gf.locals = [] := by simp [hSig.2.1, ResidentString.allocateFunction]
  refine run_trap_of_wp_closed hClosed hFound ?_
  rw [hBody]
  have hInitEq : gf.toLocals ((.i32 (UInt32.ofNat len) :: tail).take gf.numParams).reverse =
      { params := [.i32 (UInt32.ofNat len)], locals := [], values := [] } := by
    simp [Wasm.Function.toLocals, hNP, hLoc]
  rw [hInitEq]
  simp only [List.cons_append, Wasm.wp_localGet_cons, Wasm.Locals.get, List.length_cons, List.length_nil,
    show 0 < 1 by decide, ↓reduceIte, List.getElem?_cons_zero]
  exact wp_call_trap hCapOom rfl

/-- `ResidentByteArray.allocateFunction` allocates a block of `align8 (32 + cap)` bytes and
writes the 8-word `ByteArray` header (`aux0 = byteArrayMarker, aux1 = size, aux2 = cap`). -/
theorem byteArrayAllocate_runs {sm : Fir.Wasm.Module} {n : Wasm.Module}
    {idx oomIdx expIdx allocIdx : Nat} {gf gExp : Wasm.Function}
    {b b1 : Wasm.Store Unit} {size cap : Nat} {addr : UInt32} {tail : List Wasm.Value}
    (hClosed : n.imports = [])
    (hOomCall : FirTalos.callIndex? sm (.declaration ResidentAllocator.oomTrapName) = some oomIdx)
    (hExpCall : FirTalos.callIndex? sm (.declaration ResidentByteArray.expectedAllocationName) = some expIdx)
    (hAllocCall : FirTalos.callIndex? sm (.declaration ResidentAllocator.allocateName) = some allocIdx)
    (hAdapt : FirTalos.function sm ResidentByteArray.allocateFunction = .ok gf)
    (hFound : n.funcs[idx]? = some gf)
    (hExpAdapt : FirTalos.function sm ResidentByteArray.expectedAllocationFunction = .ok gExp)
    (hExpFound : n.funcs[expIdx]? = some gExp)
    (hLe : size ≤ cap)
    (hFits : cap ≤ Fir.Wasm.Emit.ResidentContainerLayout.maxContainerBytes)
    (hAllocRun : Wasm.TerminatesWith {} n allocIdx b
      [.i32 (UInt32.ofNat (align8 (headerBytes + cap)))]
      (fun st' vs => st' = b1 ∧ vs = [.i32 addr] ∧
        addr.toNat % target.heapAlignment = 0 ∧
        addr.toNat + align8 (headerBytes + cap) ≤ UInt32.size ∧
        addr.toNat + align8 (headerBytes + cap) ≤ b1.mem.pages * wasmPageBytes))
    :
    Wasm.TerminatesWith {} n idx b
      ([.i32 (UInt32.ofNat cap), .i32 (UInt32.ofNat size)] ++ tail)
      (fun b' out =>
        b' = containerAllocationStore b1 addr ObjectKind.byteArray.code
          ResidentByteArray.byteArrayMarker (UInt32.ofNat size) (UInt32.ofNat cap)
          (UInt32.ofNat (align8 (headerBytes + cap))) (UInt32.ofNat (headerBytes + size)) ∧
        out = .i32 addr :: tail ∧
        addr.toNat + align8 (headerBytes + cap) ≤ UInt32.size ∧
        addr.toNat + align8 (headerBytes + cap) ≤ b1.mem.pages * wasmPageBytes ∧
        addr.toNat % target.heapAlignment = 0) := by
  have hBody : gf.body = [
      .localGet 1, .localGet 0, .ltU, .iff 0 0 [.unreachable] [],
      .const (UInt32.ofNat Fir.Wasm.Emit.ResidentContainerLayout.maxContainerBytes),
      .localGet 1, .ltU, .iff 0 0 [.call oomIdx] [],
      .localGet 1, .call expIdx, .localSet 3,
      .localGet 3, .call allocIdx, .localSet 2,
      .localGet 2, .const ObjectKind.byteArray.code, .store32 (UInt32.ofNat headerKindOffset),
      .localGet 2, .const liveFlag, .store32 (UInt32.ofNat headerFlagsOffset),
      .localGet 2, .const 1, .store32 (UInt32.ofNat headerRefCountOffset),
      .localGet 2, .localGet 3, .store32 (UInt32.ofNat headerAllocationBytesOffset),
      .localGet 2, .const ResidentByteArray.byteArrayMarker, .store32 (UInt32.ofNat headerAux0Offset),
      .localGet 2, .localGet 0, .store32 (UInt32.ofNat headerAux1Offset),
      .localGet 2, .localGet 1, .store32 (UInt32.ofNat headerAux2Offset),
      .localGet 2, .const 0, .store32 (UInt32.ofNat headerAux3Offset),
      .const (UInt32.ofNat headerBytes), .localGet 0, .add, .localSet 4] ++
      FirTalos.Binary.ContainerTail.zeroTailBytesProgram 2 4 3 ++ [.localGet 2, .ret] ++
      FirTalos.functionTerminal sm ResidentByteArray.allocateFunction :=
    adapted_body_of_map [
      (ResidentAllocator.oomTrapName, oomIdx),
      (ResidentByteArray.expectedAllocationName, expIdx),
      (ResidentAllocator.allocateName, allocIdx)] hAdapt
      (by simp [hOomCall, hExpCall, hAllocCall]) rfl
  have hSig := FirTalos.Correctness.function_preserves_signature hAdapt
  have hNP : gf.numParams = 2 := by simp [Wasm.Function.numParams, hSig.1, ResidentByteArray.allocateFunction]
  have hNR : gf.results.length = 1 := by simp [hSig.2.2, ResidentByteArray.allocateFunction]
  have hLoc : gf.locals = [.i32, .i32, .i32] := by
    simp [hSig.2.1, ResidentByteArray.allocateFunction, FirTalos.abiKind, FirTalos.valueType, AbiKind.valueType]
  have hU : UInt32.size = 4294967296 := rfl
  have hB : headerBytes = 32 := rfl
  have hA : target.heapAlignment = 8 := rfl
  have hAllocBounds :
      addr.toNat % target.heapAlignment = 0 ∧
      addr.toNat + align8 (headerBytes + cap) ≤ UInt32.size ∧
      addr.toNat + align8 (headerBytes + cap) ≤ b1.mem.pages * wasmPageBytes := by
    obtain ⟨N, hN⟩ := hAllocRun
    obtain ⟨vs, st, _, hPost⟩ := hN N (by omega)
    rcases hPost with ⟨_, _, hAligned, hFit, hIn⟩
    exact ⟨hAligned, hFit, hIn⟩
  rcases hAllocBounds with ⟨hAddrAligned, hAddrFit, hAddrIn⟩
  have hCapLtU32 : cap < UInt32.size := Nat.lt_of_le_of_lt hFits maxContainerBytes_lt_u32
  have hSizeLtU32 : size < UInt32.size := Nat.lt_of_le_of_lt (by omega) hCapLtU32
  have hCapNotLtSize : ¬ (UInt32.ofNat cap < UInt32.ofNat size) := by
    rw [UInt32.lt_iff_toNat_lt, UInt32.toNat_ofNat_of_lt' hCapLtU32,
      UInt32.toNat_ofNat_of_lt' hSizeLtU32]; omega
  have hMaxNotLtCap : ¬ (UInt32.ofNat Fir.Wasm.Emit.ResidentContainerLayout.maxContainerBytes <
      UInt32.ofNat cap) := by
    rw [UInt32.lt_iff_toNat_lt, UInt32.toNat_ofNat_of_lt' maxContainerBytes_lt_u32,
      UInt32.toNat_ofNat_of_lt' hCapLtU32]; omega
  refine terminatesWith_of_wp_closed hClosed hFound ?_
  rw [hBody]
  have hInitEq : gf.toLocals (([Wasm.Value.i32 (UInt32.ofNat cap),
      Wasm.Value.i32 (UInt32.ofNat size)] ++ tail).take gf.numParams).reverse =
      { params := [Wasm.Value.i32 (UInt32.ofNat size), Wasm.Value.i32 (UInt32.ofNat cap)],
        locals := [Wasm.Value.i32 0, Wasm.Value.i32 0, Wasm.Value.i32 0], values := [] } := by
    simp [Wasm.Function.toLocals, hNP, hLoc, Wasm.ValueType.zero]
  rw [hInitEq]
  simp only [List.cons_append, Wasm.wp_localGet_cons, Wasm.Locals.get, List.length_cons, List.length_nil,
    show 0 < 2 by decide, show 1 < 2 by decide, ↓reduceIte,
    List.getElem?_cons_zero, List.getElem?_cons_succ, Wasm.wp_ltU_cons, ite_eq_right hCapNotLtSize]
  refine wp_when_eq ?_
  simp only [Wasm.wp_const_cons, Wasm.wp_localGet_cons, Wasm.Locals.get, List.length_cons, List.length_nil,
    show 1 < 2 by decide, ↓reduceIte, List.getElem?_cons_succ, List.getElem?_cons_zero,
    Wasm.wp_ltU_cons, ite_eq_right hMaxNotLtCap]
  apply Wasm.wp_iff_cons rfl; rw [ite_eq_right (by decide)]; rw [Wasm.wp_nil]; dsimp only
  simp only [List.take_zero, List.drop_zero, List.nil_append, Wasm.wp_localGet_cons, Wasm.Locals.get,
    List.length_cons, List.length_nil, show 1 < 2 by decide, ↓reduceIte,
    List.getElem?_cons_succ, List.getElem?_cons_zero]
  have hExpectedFits : cap ≤ UInt32.size - (headerBytes + target.heapAlignment) :=
    FirTalos.Binary.ContainerAlloc.containerCap_le_expectedAllocationBound hFits
  refine Wasm.wp_call_tw (byteArrayExpectedAllocation_runs hClosed hExpAdapt hExpFound hExpectedFits) ?_
  rintro b0 _ ⟨hB0, rfl⟩; subst b0
  simp only [Wasm.wp_localSet_cons, Wasm.Locals.set?, Wasm.wp_localGet_cons, Wasm.Locals.get,
    List.length_cons, List.length_nil, show ¬ (3 < 2) by decide, show 3 < 2 + 3 by decide,
    show 3 - 2 = 1 by decide, ↓reduceIte, List.set_cons_succ, List.set_cons_zero,
    List.getElem?_cons_succ, List.getElem?_cons_zero]
  refine Wasm.wp_call_tw hAllocRun ?_
  rintro b1' vs hRunPost
  rcases hRunPost with ⟨hStore, hValues, _, _, _⟩
  subst b1'
  subst vs
  simp only [Wasm.wp_localSet_cons, Wasm.Locals.set?, List.length_cons, List.length_nil,
    show ¬ (2 < 2) by decide, show 2 < 2 + 3 by decide, show 2 - 2 = 0 by decide,
    ↓reduceIte, List.set_cons_zero]
  obtain ⟨hEndNat, hPayloadNat, hCursorLe, hHeaderFits, hAddressNoWrap,
    hAddressIn, hEndAligned⟩ :=
    containerTailInputBounds hLe hFits hAddrFit (b1.mem.pages * wasmPageBytes) hAddrIn
  have hCursorCalc : UInt32.ofNat size + UInt32.ofNat headerBytes =
      UInt32.ofNat (headerBytes + size) := by
    rw [← UInt32.ofNat_add, Nat.add_comm]
  let headerMem := writeHeader32Aux2 b1.mem addr ObjectKind.byteArray.code
      ResidentByteArray.byteArrayMarker (UInt32.ofNat size) (UInt32.ofNat cap)
      (UInt32.ofNat (align8 (headerBytes + cap)))
  let headerStore : Wasm.Store Unit := { b1 with mem := headerMem }
  let startLocals : Wasm.Locals :=
    ⟨[.i32 (UInt32.ofNat size), .i32 (UInt32.ofNat cap)],
      [.i32 addr, .i32 (UInt32.ofNat (align8 (headerBytes + cap))), .i32 0], []⟩
  let headerLocals : Wasm.Locals :=
    ⟨[.i32 (UInt32.ofNat size), .i32 (UInt32.ofNat cap)],
      [.i32 addr, .i32 (UInt32.ofNat (align8 (headerBytes + cap))),
        .i32 (UInt32.ofNat (headerBytes + size))], []⟩
  have hPrefix : Wasm.wp n (containerHeaderProgram ObjectKind.byteArray.code
      ResidentByteArray.byteArrayMarker (UInt32.ofNat cap))
      (fun result => result = .Fallthrough headerStore headerLocals) b1 startLocals {} := by
    exact wp_containerHeaderProgram ObjectKind.byteArray.code ResidentByteArray.byteArrayMarker
      (UInt32.ofNat cap) hAddressIn hHeaderFits hCursorCalc
  have hTail := FirTalos.Binary.ContainerTail.wp_zeroTailBytesBody
      (module := n) (env := {}) (initial := headerStore) (locals := headerLocals)
      (addressIndex := 2) (cursorIndex := 4) (endIndex := 3)
      (by rfl) (by rfl) (by rfl) (by decide) (by rfl)
      hCursorLe hEndAligned hAddressNoWrap
      (by simpa [headerStore, headerMem, writeHeader32Aux2_pages] using hAddressIn)
  let post : Wasm.Store Unit → List Wasm.Value → Prop := fun final out =>
    final = containerAllocationStore b1 addr ObjectKind.byteArray.code
        ResidentByteArray.byteArrayMarker (UInt32.ofNat size) (UInt32.ofNat cap)
        (UInt32.ofNat (align8 (headerBytes + cap))) (UInt32.ofNat (headerBytes + size)) ∧
      out = .i32 addr :: tail ∧
      addr.toNat + align8 (headerBytes + cap) ≤ UInt32.size ∧
      addr.toNat + align8 (headerBytes + cap) ≤ b1.mem.pages * wasmPageBytes ∧
      addr.toNat % target.heapAlignment = 0
  have hFinalPost : post (containerAllocationStore b1 addr ObjectKind.byteArray.code
      ResidentByteArray.byteArrayMarker (UInt32.ofNat size) (UInt32.ofNat cap)
      (UInt32.ofNat (align8 (headerBytes + cap))) (UInt32.ofNat (headerBytes + size)))
      (.i32 addr :: tail) := by
    exact ⟨rfl, rfl, hAddrFit, hAddrIn, hAddrAligned⟩
  have hTailReturn := wp_containerTail_then_return
      (g := gf) (Post := post) (initial := headerStore)
      (p0 := UInt32.ofNat size) (p1 := UInt32.ofNat cap) (addr := addr)
      (cursor := UInt32.ofNat (headerBytes + size))
      (endOffset := UInt32.ofNat (align8 (headerBytes + cap))) (tail := tail)
      hNP hNR hTail hFinalPost
  have hAfterAlloc : Wasm.wp n
      (containerHeaderProgram ObjectKind.byteArray.code ResidentByteArray.byteArrayMarker
        (UInt32.ofNat cap) ++
        (FirTalos.Binary.ContainerTail.zeroTailBytesProgram 2 4 3 ++ [.localGet 2, .ret]))
      (FirTalos.Correctness.FunctionBodyPost gf
        ([.i32 (UInt32.ofNat cap), .i32 (UInt32.ofNat size)] ++ tail) post)
      b1 startLocals {} := by
    exact FirTalos.Binary.ContainerTail.wp_append_exact_fallthrough hPrefix hTailReturn
  have hLastRet : ResidentByteArray.allocateFunction.body.getLast? = some .ret := by
    change (_ ++ [Fir.Wasm.Instruction.localGet ⟨`address⟩,
      Fir.Wasm.Instruction.ret]).getLast? = some Fir.Wasm.Instruction.ret
    rw [List.getLast?_append_of_ne_nil _ (by simp)]
    rfl
  have hTerminal := functionTerminal_nil_of_last_ret (sm := sm)
    (f := ResidentByteArray.allocateFunction) hLastRet
  simpa [containerHeaderProgram, startLocals, headerStore, post,
    containerAllocationStore, List.append_assoc, hCursorCalc, hTerminal] using hAfterAlloc

/-- Clean marked OOM trap of `ResidentByteArray.allocateFunction` when
`cap > UInt32.size - 40` (routes through `ResidentAllocator.oomTrapName`, setting `oomFrontierMark`). -/
theorem byteArrayAllocate_oom_cap_runs {sm : Fir.Wasm.Module} {n : Wasm.Module}
    {idx oomIdx expIdx allocIdx g : Nat} {gf gOom : Wasm.Function}
    {b : Wasm.Store Unit} {size cap : Nat} {tail : List Wasm.Value}
    (hClosed : n.imports = [])
    (hOomCall : FirTalos.callIndex? sm (.declaration ResidentAllocator.oomTrapName) = some oomIdx)
    (hExpCall : FirTalos.callIndex? sm (.declaration ResidentByteArray.expectedAllocationName) = some expIdx)
    (hAllocCall : FirTalos.callIndex? sm (.declaration ResidentAllocator.allocateName) = some allocIdx)
    (hAdapt : FirTalos.function sm ResidentByteArray.allocateFunction = .ok gf)
    (hFound : n.funcs[idx]? = some gf)
    (hOomAdapt : FirTalos.function sm (ResidentAllocator.oomTrapFunction g) = .ok gOom)
    (hOomFound : n.funcs[oomIdx]? = some gOom)
    (hGlobal : g < b.globals.globals.length)
    (hLe : size ≤ cap)
    (hCapTooBig : Fir.Wasm.Emit.ResidentContainerLayout.maxContainerBytes < cap)
    (hCapLt : cap < UInt32.size) :
    ∃ N, ∀ fuel ≥ N,
      Wasm.run fuel n idx b ([.i32 (UInt32.ofNat cap), .i32 (UInt32.ofNat size)] ++ tail) {} =
        .Trap (setFrontierStore b g oomFrontierMark) "unreachable" := by
  have hBody : gf.body = [
      .localGet 1, .localGet 0, .ltU, .iff 0 0 [.unreachable] [],
      .const (UInt32.ofNat Fir.Wasm.Emit.ResidentContainerLayout.maxContainerBytes),
      .localGet 1, .ltU, .iff 0 0 [.call oomIdx] [],
      .localGet 1, .call expIdx, .localSet 3,
      .localGet 3, .call allocIdx, .localSet 2,
      .localGet 2, .const ObjectKind.byteArray.code, .store32 (UInt32.ofNat headerKindOffset),
      .localGet 2, .const liveFlag, .store32 (UInt32.ofNat headerFlagsOffset),
      .localGet 2, .const 1, .store32 (UInt32.ofNat headerRefCountOffset),
      .localGet 2, .localGet 3, .store32 (UInt32.ofNat headerAllocationBytesOffset),
      .localGet 2, .const ResidentByteArray.byteArrayMarker, .store32 (UInt32.ofNat headerAux0Offset),
      .localGet 2, .localGet 0, .store32 (UInt32.ofNat headerAux1Offset),
      .localGet 2, .localGet 1, .store32 (UInt32.ofNat headerAux2Offset),
      .localGet 2, .const 0, .store32 (UInt32.ofNat headerAux3Offset),
      .const (UInt32.ofNat headerBytes), .localGet 0, .add, .localSet 4] ++
      FirTalos.Binary.ContainerTail.zeroTailBytesProgram 2 4 3 ++ [.localGet 2, .ret] ++
      FirTalos.functionTerminal sm ResidentByteArray.allocateFunction :=
    adapted_body_of_map [
      (ResidentAllocator.oomTrapName, oomIdx),
      (ResidentByteArray.expectedAllocationName, expIdx),
      (ResidentAllocator.allocateName, allocIdx)] hAdapt
      (by simp [hOomCall, hExpCall, hAllocCall]) rfl
  have hSig := FirTalos.Correctness.function_preserves_signature hAdapt
  have hNP : gf.numParams = 2 := by simp [Wasm.Function.numParams, hSig.1, ResidentByteArray.allocateFunction]
  have hLoc : gf.locals = [.i32, .i32, .i32] := by
    simp [hSig.2.1, ResidentByteArray.allocateFunction, FirTalos.abiKind, FirTalos.valueType, AbiKind.valueType]
  have hU : UInt32.size = 4294967296 := rfl
  have hB : headerBytes = 32 := rfl
  have hA : target.heapAlignment = 8 := rfl
  have hCapNotLtSize : ¬ (UInt32.ofNat cap < UInt32.ofNat size) := by
    rw [UInt32.lt_iff_toNat_lt, UInt32.toNat_ofNat_of_lt' hCapLt,
      UInt32.toNat_ofNat_of_lt' (by omega)]; omega
  have hMaxLtCap : UInt32.ofNat Fir.Wasm.Emit.ResidentContainerLayout.maxContainerBytes <
      UInt32.ofNat cap := by
    rw [UInt32.lt_iff_toNat_lt, UInt32.toNat_ofNat_of_lt' (by omega),
      UInt32.toNat_ofNat_of_lt' hCapLt]; exact hCapTooBig
  refine run_trap_of_wp_closed hClosed hFound ?_
  rw [hBody]
  have hInitEq : gf.toLocals (([Wasm.Value.i32 (UInt32.ofNat cap),
      Wasm.Value.i32 (UInt32.ofNat size)] ++ tail).take gf.numParams).reverse =
      { params := [Wasm.Value.i32 (UInt32.ofNat size), Wasm.Value.i32 (UInt32.ofNat cap)],
        locals := [Wasm.Value.i32 0, Wasm.Value.i32 0, Wasm.Value.i32 0], values := [] } := by
    simp [Wasm.Function.toLocals, hNP, hLoc, Wasm.ValueType.zero]
  rw [hInitEq]
  simp only [List.cons_append, Wasm.wp_localGet_cons, Wasm.Locals.get, List.length_cons, List.length_nil,
    show 0 < 2 by decide, show 1 < 2 by decide, ↓reduceIte,
    List.getElem?_cons_zero, List.getElem?_cons_succ, Wasm.wp_ltU_cons, ite_eq_right hCapNotLtSize]
  refine wp_when_eq ?_
  simp only [Wasm.wp_const_cons, Wasm.wp_localGet_cons, Wasm.Locals.get, List.length_cons, List.length_nil,
    show 1 < 2 by decide, ↓reduceIte, List.getElem?_cons_succ, List.getElem?_cons_zero,
    Wasm.wp_ltU_cons, hMaxLtCap, ↓reduceIte]
  apply Wasm.wp_iff_cons rfl; rw [ite_eq_left (by decide)]
  exact wp_call_trap (oomTrap_traps hClosed hOomAdapt hOomFound
    ⟨b.globals.globals[g], List.getElem?_eq_getElem hGlobal⟩ (args := [])) rfl

/-- OOM trap of `ResidentByteArray.allocateFunction` when `ResidentAllocator.allocateFunction` traps. -/
theorem byteArrayAllocate_oom_alloc_runs {sm : Fir.Wasm.Module} {n : Wasm.Module}
    {idx oomIdx expIdx allocIdx : Nat} {gf gExp : Wasm.Function}
    {b bOom : Wasm.Store Unit} {size cap : Nat} {tail : List Wasm.Value}
    (hClosed : n.imports = [])
    (hOomCall : FirTalos.callIndex? sm (.declaration ResidentAllocator.oomTrapName) = some oomIdx)
    (hExpCall : FirTalos.callIndex? sm (.declaration ResidentByteArray.expectedAllocationName) = some expIdx)
    (hAllocCall : FirTalos.callIndex? sm (.declaration ResidentAllocator.allocateName) = some allocIdx)
    (hAdapt : FirTalos.function sm ResidentByteArray.allocateFunction = .ok gf)
    (hFound : n.funcs[idx]? = some gf)
    (hExpAdapt : FirTalos.function sm ResidentByteArray.expectedAllocationFunction = .ok gExp)
    (hExpFound : n.funcs[expIdx]? = some gExp)
    (hLe : size ≤ cap)
    (hFits : cap ≤ Fir.Wasm.Emit.ResidentContainerLayout.maxContainerBytes)
    (hAllocOom : ∃ N, ∀ fuel ≥ N,
      Wasm.run fuel n allocIdx b [.i32 (UInt32.ofNat (align8 (headerBytes + cap)))] {} =
        .Trap bOom "unreachable") :
    ∃ N, ∀ fuel ≥ N,
      Wasm.run fuel n idx b ([.i32 (UInt32.ofNat cap), .i32 (UInt32.ofNat size)] ++ tail) {} =
        .Trap bOom "unreachable" := by
  have hBody : gf.body = [
      .localGet 1, .localGet 0, .ltU, .iff 0 0 [.unreachable] [],
      .const (UInt32.ofNat Fir.Wasm.Emit.ResidentContainerLayout.maxContainerBytes),
      .localGet 1, .ltU, .iff 0 0 [.call oomIdx] [],
      .localGet 1, .call expIdx, .localSet 3,
      .localGet 3, .call allocIdx, .localSet 2,
      .localGet 2, .const ObjectKind.byteArray.code, .store32 (UInt32.ofNat headerKindOffset),
      .localGet 2, .const liveFlag, .store32 (UInt32.ofNat headerFlagsOffset),
      .localGet 2, .const 1, .store32 (UInt32.ofNat headerRefCountOffset),
      .localGet 2, .localGet 3, .store32 (UInt32.ofNat headerAllocationBytesOffset),
      .localGet 2, .const ResidentByteArray.byteArrayMarker, .store32 (UInt32.ofNat headerAux0Offset),
      .localGet 2, .localGet 0, .store32 (UInt32.ofNat headerAux1Offset),
      .localGet 2, .localGet 1, .store32 (UInt32.ofNat headerAux2Offset),
      .localGet 2, .const 0, .store32 (UInt32.ofNat headerAux3Offset),
      .const (UInt32.ofNat headerBytes), .localGet 0, .add, .localSet 4] ++
      FirTalos.Binary.ContainerTail.zeroTailBytesProgram 2 4 3 ++ [.localGet 2, .ret] ++
      FirTalos.functionTerminal sm ResidentByteArray.allocateFunction :=
    adapted_body_of_map [
      (ResidentAllocator.oomTrapName, oomIdx),
      (ResidentByteArray.expectedAllocationName, expIdx),
      (ResidentAllocator.allocateName, allocIdx)] hAdapt
      (by simp [hOomCall, hExpCall, hAllocCall]) rfl
  have hSig := FirTalos.Correctness.function_preserves_signature hAdapt
  have hNP : gf.numParams = 2 := by simp [Wasm.Function.numParams, hSig.1, ResidentByteArray.allocateFunction]
  have hLoc : gf.locals = [.i32, .i32, .i32] := by
    simp [hSig.2.1, ResidentByteArray.allocateFunction, FirTalos.abiKind, FirTalos.valueType, AbiKind.valueType]
  have hU : UInt32.size = 4294967296 := rfl
  have hB : headerBytes = 32 := rfl
  have hA : target.heapAlignment = 8 := rfl
  have hCapLtU32 : cap < UInt32.size := Nat.lt_of_le_of_lt hFits maxContainerBytes_lt_u32
  have hSizeLtU32 : size < UInt32.size := Nat.lt_of_le_of_lt (by omega) hCapLtU32
  have hCapNotLtSize : ¬ (UInt32.ofNat cap < UInt32.ofNat size) := by
    rw [UInt32.lt_iff_toNat_lt, UInt32.toNat_ofNat_of_lt' hCapLtU32,
      UInt32.toNat_ofNat_of_lt' hSizeLtU32]; omega
  have hMaxNotLtCap : ¬ (UInt32.ofNat Fir.Wasm.Emit.ResidentContainerLayout.maxContainerBytes <
      UInt32.ofNat cap) := by
    rw [UInt32.lt_iff_toNat_lt, UInt32.toNat_ofNat_of_lt' maxContainerBytes_lt_u32,
      UInt32.toNat_ofNat_of_lt' hCapLtU32]; omega
  refine run_trap_of_wp_closed hClosed hFound ?_
  rw [hBody]
  have hInitEq : gf.toLocals (([Wasm.Value.i32 (UInt32.ofNat cap),
      Wasm.Value.i32 (UInt32.ofNat size)] ++ tail).take gf.numParams).reverse =
      { params := [Wasm.Value.i32 (UInt32.ofNat size), Wasm.Value.i32 (UInt32.ofNat cap)],
        locals := [Wasm.Value.i32 0, Wasm.Value.i32 0, Wasm.Value.i32 0], values := [] } := by
    simp [Wasm.Function.toLocals, hNP, hLoc, Wasm.ValueType.zero]
  rw [hInitEq]
  simp only [List.cons_append, Wasm.wp_localGet_cons, Wasm.Locals.get, List.length_cons, List.length_nil,
    show 0 < 2 by decide, show 1 < 2 by decide, ↓reduceIte,
    List.getElem?_cons_zero, List.getElem?_cons_succ, Wasm.wp_ltU_cons, ite_eq_right hCapNotLtSize]
  refine wp_when_eq ?_
  simp only [Wasm.wp_const_cons, Wasm.wp_localGet_cons, Wasm.Locals.get, List.length_cons, List.length_nil,
    show 1 < 2 by decide, ↓reduceIte, List.getElem?_cons_succ, List.getElem?_cons_zero,
    Wasm.wp_ltU_cons, ite_eq_right hMaxNotLtCap]
  apply Wasm.wp_iff_cons rfl; rw [ite_eq_right (by decide)]; rw [Wasm.wp_nil]; dsimp only
  simp only [List.take_zero, List.drop_zero, List.nil_append, Wasm.wp_localGet_cons, Wasm.Locals.get,
    List.length_cons, List.length_nil, show 1 < 2 by decide, ↓reduceIte,
    List.getElem?_cons_succ, List.getElem?_cons_zero]
  have hExpectedFits : cap ≤ UInt32.size - (headerBytes + target.heapAlignment) :=
    FirTalos.Binary.ContainerAlloc.containerCap_le_expectedAllocationBound hFits
  refine Wasm.wp_call_tw (byteArrayExpectedAllocation_runs hClosed hExpAdapt hExpFound hExpectedFits) ?_
  rintro b0 _ ⟨hB0, rfl⟩; subst b0
  simp only [Wasm.wp_localSet_cons, Wasm.Locals.set?, Wasm.wp_localGet_cons, Wasm.Locals.get,
    List.length_cons, List.length_nil, show ¬ (3 < 2) by decide, show 3 < 2 + 3 by decide,
    show 3 - 2 = 1 by decide, ↓reduceIte, List.set_cons_succ, List.set_cons_zero,
    List.getElem?_cons_succ, List.getElem?_cons_zero]
  exact wp_call_trap hAllocOom rfl

end MemoryBridgeAndAllocCallees

end FirTalos.Binary.LinkerStringPosRaw
