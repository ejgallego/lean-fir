import Batteries.Tactic.OpenPrivate
import Fir.Wasm.Emit.ResidentString
import Fir.Wasm.Emit.ResidentByteArray
import Fir.Wasm.Emit.ResidentLinker
import Fir.Compiler.Contract
import FirTalos.Binary.CoreHelperStays
import FirTalos.Binary.ExternalNameArrays
import FirTalos.Binary.ExternalSlots
import FirTalos.Binary.HelperExports
import FirTalos.Binary.HelperStays
import FirTalos.Binary.HostedView
import FirTalos.Binary.LinkerByteArray
import FirTalos.Binary.LinkerNatArith
import FirTalos.Binary.LinkerStringPosRaw
import FirTalos.Binary.LinkerStringRead
import FirTalos.Binary.StringTailGrowth
import FirTalos.Binary.StringTailFrame
import FirTalos.Resident.FreeListsCode
import FirTalos.ResidentUnbox

/-!
# Linked `ResidentString` mutating, search, and constructor helpers — placement, bounds, reuse audit, and Wasm execution

Completes binary-linker coverage of all 27 declarations in
`Fir.Wasm.Emit.ResidentString.availableExternalDeclarations` alongside
`LinkerStringRead` (`compare`, `decEq`, `decidableLT`, `utf8ByteSize`,
`Internal.length`, `length`, `getUTF8Byte`, `decodeChar`),
`LinkerStringPosRaw` (`Pos.Raw.{get, isValid, next, prev, extract}`,
`Internal.{next, extract}`), and `LinkerFixedWidthNat` (`USize.repr`),
covering the remaining **11 declarations**:

1. `String.Internal.posOf` (owned `source` decrement verified per `FIR-BUG-wasm-none-string-posof-offsetofpos-leak`)
2. `String.Internal.offsetOfPos` (arbitrary multi-limb `Nat` position + BOTH owned `source` and `position` decrements verified)
3. `String.Internal.contains` (pure UTF-8 search)
4. `String.Slice.Pattern.Internal.memcmpStr` (pure UTF-8 slice comparison)
5. `String.Internal.append` & `String.append` (exclusive in-place reuse, aliasing guard, shared/growth copy, owned `left` release)
6. `String.Internal.pushn` & `String.push` (multi-limb OOM, zero fast path, owned `count` & `source` release, exclusive in-place fill, shared/growth copy)
7. `String.ofList` (two-pass `List Char` traversal, `unboxUInt32`, tail move + `checkedDecrementLocal` cons release)
8. `String.Pos.next` & `String.extract` (public wrappers over `String.Internal.{next, extract}`)

Also provides mechanized reuse-padding counterexample theorems backing
`bugs/FIR-BUG-wasm-none-string-reuse-padding.md` for both
`ResidentString.allocateCapacityFunction` and `ResidentByteArray.allocateFunction`.
-/

set_option autoImplicit false

namespace FirTalos.Binary.LinkerStringWrite

open Lean Wasm Fir.LeanIR Fir.Compiler Fir.Compiler.Contract
open Fir.Wasm Fir.Wasm.Concrete Fir.Wasm.Concrete.SpecHeap Fir.Wasm.Emit
open FirTalos.Concrete FirTalos.Correctness FirTalos.ExecSteps
open FirTalos.Linking FirTalos.Resident.Reuse
open FirTalos.Binary.HelperStays FirTalos.Binary.CoreHelperStays
open FirTalos.Binary.ExternalSlots
open FirTalos.Binary.HelperExports (Post)
open FirTalos.Binary.LinkerStringPosRaw
open FirTalos.Binary.LinkerByteArray (adapted_ba_body
  checkedDecProg memmoveMem mem_write8_bytes_eq mem_write32_bytes_eq)
open FirTalos.Linker (Free)

open private rewriteInstruction rewriteFunction extractAliasFunction
  from Fir.Wasm.Emit.ResidentString
open Fir.Wasm.Emit.ResidentString (internalizeSelected implementationHelperNames)
open Fir.Wasm.Emit.ResidentLinker (applyStepsPlanned isTailCallStep)
open private declCalls calls_of_declCalls hasRuntimeCall from FirTalos.Binary.LinkerNatArith
open private free_of_name still_of_noGlobals isHelper_of_name extName_from_bytes
  name_toString_2 name_toString_3 name_toString_4 name_toStringWithSep_step
  maybeEscape_eq_self noSelfTail_of_callsNe
  from FirTalos.Binary.LinkerStringPosRaw
open private wp_checkedDec from FirTalos.Binary.LinkerByteArray

/-! ## Section 1: Pure UTF-8 models, exact `Contract.objectBytes` headroom bounds, and reuse-padding witnesses -/

/-- Exact 5-tuple `(width, b0, b1, b2, b3)` returned by `ResidentString.encodeCodePointFunction`
for any valid Unicode scalar `c : Char`. -/
def wasmEncodeChar (c : Char) : Nat × UInt8 × UInt8 × UInt8 × UInt8 :=
  let n := c.toNat
  if n < 128 then
    (1, UInt8.ofNat n, 0, 0, 0)
  else if n < 2048 then
    (2, UInt8.ofNat (192 + ((n >>> 6) &&& 31)),
        UInt8.ofNat (128 + (n &&& 63)), 0, 0)
  else if n < 65536 then
    (3, UInt8.ofNat (224 + ((n >>> 12) &&& 15)),
        UInt8.ofNat (128 + ((n >>> 6) &&& 63)),
        UInt8.ofNat (128 + (n &&& 63)), 0)
  else
    (4, UInt8.ofNat (240 + ((n >>> 18) &&& 7)),
        UInt8.ofNat (128 + ((n >>> 12) &&& 63)),
        UInt8.ofNat (128 + ((n >>> 6) &&& 63)),
        UInt8.ofNat (128 + (n &&& 63)))

/-- Byte list extracted from `wasmEncodeChar c`. -/
def wasmEncodeCharBytes (c : Char) : List UInt8 :=
  let (w, b0, b1, b2, b3) := wasmEncodeChar c
  match w with
  | 1 => [b0]
  | 2 => [b0, b1]
  | 3 => [b0, b1, b2]
  | _ => [b0, b1, b2, b3]

private theorem shift_and_mod (n k m : Nat) :
    (n >>> k) &&& (2 ^ m - 1) = (n / 2 ^ k) % 2 ^ m := by
  rw [Nat.shiftRight_eq_div_pow, Nat.and_two_pow_sub_one_eq_mod]

/-- `wasmEncodeCharBytes c` agrees byte-for-byte with `String.utf8EncodeChar c` for every `c : Char`. -/
theorem wasmEncodeCharBytes_eq_utf8EncodeChar (c : Char) :
    wasmEncodeCharBytes c = String.utf8EncodeChar c := by
  unfold wasmEncodeCharBytes wasmEncodeChar
  have hNat : c.toNat = c.val.toNat := rfl
  have hAnd7 : ∀ x, x &&& 7 = x % 8 := fun x => by
    rw [show (7 : Nat) = 2 ^ 3 - 1 by decide, Nat.and_two_pow_sub_one_eq_mod]
  have hAnd15 : ∀ x, x &&& 15 = x % 16 := fun x => by
    rw [show (15 : Nat) = 2 ^ 4 - 1 by decide, Nat.and_two_pow_sub_one_eq_mod]
  have hAnd31 : ∀ x, x &&& 31 = x % 32 := fun x => by
    rw [show (31 : Nat) = 2 ^ 5 - 1 by decide, Nat.and_two_pow_sub_one_eq_mod]
  have hAnd63 : ∀ x, x &&& 63 = x % 64 := fun x => by
    rw [show (63 : Nat) = 2 ^ 6 - 1 by decide, Nat.and_two_pow_sub_one_eq_mod]
  by_cases h1 : c.val.toNat ≤ 127
  · have hEnc : String.utf8EncodeChar c = [UInt8.ofNat c.val.toNat] := by
      unfold String.utf8EncodeChar; exact ite_eq_left h1
    rw [hEnc, hNat, ite_eq_left (by omega)]; rfl
  · by_cases h2 : c.val.toNat ≤ 2047
    · have hEnc : String.utf8EncodeChar c =
          [UInt8.ofNat (c.val.toNat / 64 % 32 + 192), UInt8.ofNat (c.val.toNat % 64 + 128)] := by
        unfold String.utf8EncodeChar; rw [ite_eq_right h1, ite_eq_left h2]
      rw [hEnc, hNat, ite_eq_right (by omega), ite_eq_left (by omega)]
      simp only [List.cons.injEq, and_true, hAnd31, hAnd63, Nat.shiftRight_eq_div_pow]
      exact ⟨congrArg UInt8.ofNat (by omega), congrArg UInt8.ofNat (by omega)⟩
    · by_cases h3 : c.val.toNat ≤ 65535
      · have hEnc : String.utf8EncodeChar c =
            [UInt8.ofNat (c.val.toNat / 4096 % 16 + 224),
             UInt8.ofNat (c.val.toNat / 64 % 64 + 128),
             UInt8.ofNat (c.val.toNat % 64 + 128)] := by
          unfold String.utf8EncodeChar; rw [ite_eq_right h1, ite_eq_right h2, ite_eq_left h3]
        rw [hEnc, hNat, ite_eq_right (by omega), ite_eq_right (by omega), ite_eq_left (by omega)]
        simp only [List.cons.injEq, and_true, hAnd15, hAnd63, Nat.shiftRight_eq_div_pow]
        exact ⟨congrArg UInt8.ofNat (by omega), congrArg UInt8.ofNat (by omega),
          congrArg UInt8.ofNat (by omega)⟩
      · have hEnc : String.utf8EncodeChar c =
            [UInt8.ofNat (c.val.toNat / 262144 % 8 + 240),
             UInt8.ofNat (c.val.toNat / 4096 % 64 + 128),
             UInt8.ofNat (c.val.toNat / 64 % 64 + 128),
             UInt8.ofNat (c.val.toNat % 64 + 128)] := by
          unfold String.utf8EncodeChar; rw [ite_eq_right h1, ite_eq_right h2, ite_eq_right h3]
        rw [hEnc, hNat, ite_eq_right (by omega), ite_eq_right (by omega), ite_eq_right (by omega)]
        simp only [List.cons.injEq, and_true, hAnd7, hAnd63, Nat.shiftRight_eq_div_pow]
        exact ⟨congrArg UInt8.ofNat (by omega), congrArg UInt8.ofNat (by omega),
          congrArg UInt8.ofNat (by omega), congrArg UInt8.ofNat (by omega)⟩

/-- Exact width `∈ {1, 2, 3, 4}` produced by `wasmEncodeChar c`. -/
theorem wasmEncodeChar_width_eq (c : Char) :
    (wasmEncodeChar c).1 = (String.utf8EncodeChar c).length := by
  rw [← wasmEncodeCharBytes_eq_utf8EncodeChar]
  unfold wasmEncodeCharBytes wasmEncodeChar
  by_cases h1 : c.toNat < 128
  · simp [h1]
  · by_cases h2 : c.toNat < 2048
    · simp [h1, h2]
    · by_cases h3 : c.toNat < 65536
      · simp [h1, h2, h3]
      · simp [h1, h2, h3]

/-- Byte-slice match predicate at offset `idx` for `wasmEncodeChar c`. -/
def matchEncodedAt (bs : List UInt8) (idx : Nat)
    (w : Nat) (b0 b1 b2 b3 : UInt8) : Bool :=
  (bs[idx]?.getD 0 == b0) &&
  (if 1 < w then bs[idx + 1]?.getD 0 == b1 else true) &&
  (if 2 < w then bs[idx + 2]?.getD 0 == b2 else true) &&
  (if 3 < w then bs[idx + 3]?.getD 0 == b3 else true)

/-- Exact loop specification of `ResidentString.findCodePointFunction` starting at `idx`. -/
def wasmFindCodePoint (bs : List UInt8) (w : Nat) (b0 b1 b2 b3 : UInt8) (idx : Nat) : Nat :=
  if h : w = 0 ∨ bs.length - idx < w then
    bs.length
  else if matchEncodedAt bs idx w b0 b1 b2 b3 then
    idx
  else
    wasmFindCodePoint bs w b0 b1 b2 b3 (idx + 1)
termination_by bs.length - idx
decreasing_by omega

theorem wasmFindCodePoint_le (bs : List UInt8) (w : Nat) (b0 b1 b2 b3 : UInt8) (idx : Nat)
    (hw : 0 < w) (hIdx : idx ≤ bs.length) :
    wasmFindCodePoint bs w b0 b1 b2 b3 idx ≤ bs.length := by
  unfold wasmFindCodePoint
  split
  · exact Nat.le_refl _
  · split
    · exact hIdx
    · exact wasmFindCodePoint_le bs w b0 b1 b2 b3 (idx + 1) hw (by omega)
termination_by bs.length - idx
decreasing_by omega

/-- Exact specification of `ResidentString.offsetOfPosFunction` on UTF-8 bytes `bs` and arbitrary `Nat` `pos`. -/
def wasmOffsetOfPos (bs : List UInt8) (pos : Nat) : Nat :=
  (bs.take (min pos bs.length)).countP (fun b => (b &&& 192) != 128)

theorem wasmOffsetOfPos_le (bs : List UInt8) (pos : Nat) :
    wasmOffsetOfPos bs pos ≤ bs.length := by
  unfold wasmOffsetOfPos
  calc (bs.take (min pos bs.length)).countP _
      ≤ (bs.take (min pos bs.length)).length := List.countP_le_length
    _ ≤ bs.length := by simp

/-- Exact byte-slice comparison specification of `ResidentString.memcmpStrFunction`. -/
def wasmMemcmp (bs1 bs2 : List UInt8) (p1 p2 len : Nat) : Bool :=
  (List.range len).all fun i => bs1[p1 + i]?.getD 0 == bs2[p2 + i]?.getD 0

theorem wasmMemcmp_iff (bs1 bs2 : List UInt8) (p1 p2 len : Nat) :
    wasmMemcmp bs1 bs2 p1 p2 len = true ↔
      ∀ i < len, bs1[p1 + i]?.getD 0 = bs2[p2 + i]?.getD 0 := by
  simp [wasmMemcmp, List.all_eq_true]

/-- Repeated UTF-8 encoding of `c` concatenated `count` times (spec for `fillCodePointFunction`). -/
def repeatEncoded (c : Char) : Nat → List UInt8
  | 0 => []
  | k + 1 => String.utf8EncodeChar c ++ repeatEncoded c k

theorem repeatEncoded_length (c : Char) (k : Nat) :
    (repeatEncoded c k).length = k * (String.utf8EncodeChar c).length := by
  induction k with
  | zero => simp [repeatEncoded]
  | succ k ih =>
    simp only [repeatEncoded, List.length_append, ih, Nat.succ_mul, Nat.add_comm]

theorem stringUtf8Bytes_append (s1 s2 : String) :
    stringUtf8Bytes (s1 ++ s2) = stringUtf8Bytes s1 ++ stringUtf8Bytes s2 := by
  rw [stringUtf8Bytes_eq_flatMap, stringUtf8Bytes_eq_flatMap, stringUtf8Bytes_eq_flatMap,
    String.toList_append, List.flatMap_append]

theorem stringUtf8Bytes_push (s : String) (c : Char) :
    stringUtf8Bytes (s.push c) = stringUtf8Bytes s ++ String.utf8EncodeChar c := by
  rw [stringUtf8Bytes_eq_flatMap, stringUtf8Bytes_eq_flatMap, String.toList_push,
    List.flatMap_append, List.flatMap_singleton]

theorem stringUtf8Bytes_ofList (cs : List Char) :
    stringUtf8Bytes (String.ofList cs) = cs.flatMap String.utf8EncodeChar := by
  rw [stringUtf8Bytes_eq_flatMap, String.toList_ofList]

/-! ### Exact `Contract.objectBytes` headroom bounds for all allocating `ResidentString` operations -/

/-- Both growth branches of `ResidentString.selectGrowthCapacity` satisfy
`newCap ≤ 2 * totalLen`, hence `align8 (headerBytes + newCap) ≤ Contract.objectBytes (.string out)`.
In the exclusive branch (`exclusive = true`), `selectGrowthCapacity` is only entered when
`oldCap < totalLen`, so `oldCap + totalLen < 2 * totalLen`. -/
theorem string_growth_alloc_le_objectBytes (out : String) {oldCap totalLen : Nat}
    (hLen : out.utf8ByteSize = totalLen) (exclusive : Bool)
    (hGrow : exclusive = true → oldCap < totalLen) :
    align8 (headerBytes + (if exclusive then oldCap + totalLen else totalLen + totalLen)) ≤
      Contract.objectBytes (.string out) := by
  have hCap : (if exclusive then oldCap + totalLen else totalLen + totalLen) ≤ 2 * totalLen := by
    cases exclusive
    · simp; omega
    · simp only [↓reduceIte]; have := hGrow rfl; omega
  have hBound := ResidentString.sharedStringAllocation_le totalLen _ hCap
  simpa [Contract.objectBytes, hLen] using hBound

/-- `String.Internal.append` / `String.append` allocation fits within `Contract.objectBytes`. -/
theorem string_append_alloc_le_objectBytes (s1 s2 : String) {oldCap : Nat} (exclusive : Bool)
    (hGrow : exclusive = true → oldCap < (s1 ++ s2).utf8ByteSize) :
    align8 (headerBytes +
      (if exclusive then oldCap + (s1 ++ s2).utf8ByteSize
       else (s1 ++ s2).utf8ByteSize + (s1 ++ s2).utf8ByteSize)) ≤
      Contract.objectBytes (.string (s1 ++ s2)) :=
  string_growth_alloc_le_objectBytes (s1 ++ s2) rfl exclusive hGrow

/-- `String.Internal.pushn` / `String.push` allocation fits within `Contract.objectBytes`. -/
theorem string_pushn_alloc_le_objectBytes (out : String) {oldCap : Nat} (exclusive : Bool)
    (hGrow : exclusive = true → oldCap < out.utf8ByteSize) :
    align8 (headerBytes +
      (if exclusive then oldCap + out.utf8ByteSize
       else out.utf8ByteSize + out.utf8ByteSize)) ≤
      Contract.objectBytes (.string out) :=
  string_growth_alloc_le_objectBytes out rfl exclusive hGrow

/-- Exact-size allocation (`String.ofList`, `String.extract`, `String.Pos.Raw.extract`) fits
within `Contract.objectBytes (.string out)`. -/
theorem string_exact_alloc_le_objectBytes (out : String) :
    align8 (headerBytes + out.utf8ByteSize) ≤ Contract.objectBytes (.string out) := by
  have h := ResidentString.sharedStringAllocation_le out.utf8ByteSize out.utf8ByteSize (by omega)
  simpa [Contract.objectBytes] using h

/-! ### Mechanized reuse-padding mismatch witnesses (`FIR-BUG-wasm-none-string-reuse-padding`) -/

/-- **Mechanized witness (`FIR-BUG-wasm-none-string-reuse-padding`, String side)**:
When `ResidentString.allocateCapacityFunction` reuses a released 40-byte block at `addr`
carrying stale byte `0xAB` at `addr + 33`, writing the 32-byte String header (`aux1 = 1`)
and the 1-byte payload `'a'` at `addr + 32` (as in `extractFunction`, `ofListFunction`,
`appendFunction`, `pushnFunction`, or `usizeReprFunction`) leaves `mem[addr + 33] = 0xAB ≠ 0`.
By contrast, `Concrete.allocateString` / `MemoryState.allocateObject` zeroes all 8 bytes
`[addr + 32 .. addr + 40)`, breaking `HostedView.Mirrors.bytes`. -/
theorem string_allocateCapacity_reuse_padding_mismatch (addr : UInt32)
    (hFits : addr.toNat + 40 ≤ 65536) :
    let staleMem : Wasm.Mem := { pages := 1, bytes := fun x => if x = addr.toNat + 33 then 0xAB else 0 }
    let afterHdr := writeHeader32Aux2 staleMem addr ObjectKind.string.code
      stringUtf8Marker 1 0 40
    let afterCopy := copyMemBytes afterHdr (addr + UInt32.ofNat headerBytes)
      (fun _ => 0x61) 1
    afterCopy.bytes (addr.toNat + 33) = 0xAB ∧ (0xAB : UInt8) ≠ 0 := by
  dsimp only
  have hU32 : UInt32.size = 4294967296 := rfl
  have hHdr : headerBytes = 32 := rfl
  have hNoWrap : (addr + UInt32.ofNat headerBytes).toNat = addr.toNat + 32 := by
    rw [UInt32.toNat_add, show (UInt32.ofNat headerBytes).toNat = 32 by decide]
    rw [Nat.mod_eq_of_lt (by omega)]
  set staleMem : Wasm.Mem := { pages := 1, bytes := fun x => if x = addr.toNat + 33 then 0xAB else 0 }
  have hCopyOut := copyMemBytes_outside
    (writeHeader32Aux2 staleMem addr ObjectKind.string.code stringUtf8Marker 1 0 40)
    (dst := addr + UInt32.ofNat headerBytes) (f := fun _ => 0x61) (k := 1) (x := addr.toNat + 33)
    (by rw [hNoWrap]; omega) (Or.inr (by rw [hNoWrap]))
  have hHdrOut := writeHeader32Aux2_outside staleMem (addr := addr)
    (kindCode := ObjectKind.string.code) (aux0 := stringUtf8Marker) (aux1 := 1) (aux2 := 0)
    (allocBytes := 40) (x := addr.toNat + 33) (by omega) (Or.inr (by omega))
  exact ⟨by rw [hCopyOut, hHdrOut]; simp [staleMem], by decide⟩

/-- **Mechanized witness (`FIR-BUG-wasm-none-string-reuse-padding`, ByteArray side)**:
`ResidentByteArray.allocateFunction` writes only the 32-byte header `[addr .. addr + 32)`.
When reusing a released 40-byte block whose payload starts with a nonzero free-list link byte
`0xCD` at `addr + 32` (`freeListLinkOffset`) and stale padding `0xAB` at `addr + 33`:
1. `ByteArray.emptyWithCapacity 1` (`size = 0, capacity = 1`) leaves BOTH `addr + 32` (`0xCD`)
   and `addr + 33` (`0xAB`) stale;
2. `ByteArray.mk` / `push` / `copySlice` with `size = 1, capacity = 1` overwrites `addr + 32`
   but leaves trailing alignment padding `addr + 33` (`0xAB`) stale.
Both violate `HostedView.Mirrors.bytes` against `MemoryState.allocateObject`. -/
theorem byteArray_allocate_reuse_padding_mismatch (addr : UInt32)
    (hFits : addr.toNat + 40 ≤ 65536) :
    let staleMem : Wasm.Mem := {
      pages := 1
      bytes := fun x =>
        if x = addr.toNat + 32 then 0xCD
        else if x = addr.toNat + 33 then 0xAB
        else 0 }
    let emptyAfter := writeHeader32Aux2 staleMem addr ObjectKind.byteArray.code
      ResidentByteArray.byteArrayMarker 0 1 40
    let oneByteAfter := copyMemBytes
      (writeHeader32Aux2 staleMem addr ObjectKind.byteArray.code
        ResidentByteArray.byteArrayMarker 1 1 40)
      (addr + UInt32.ofNat headerBytes) (fun _ => 0x42) 1
    emptyAfter.bytes (addr.toNat + 32) = 0xCD ∧
    emptyAfter.bytes (addr.toNat + 33) = 0xAB ∧
    oneByteAfter.bytes (addr.toNat + 33) = 0xAB := by
  dsimp only
  have hU32 : UInt32.size = 4294967296 := rfl
  have hHdr : headerBytes = 32 := rfl
  set staleMem : Wasm.Mem := {
    pages := 1
    bytes := fun x =>
      if x = addr.toNat + 32 then 0xCD
      else if x = addr.toNat + 33 then 0xAB
      else 0 }
  have hE32 := writeHeader32Aux2_outside staleMem (addr := addr)
    (kindCode := ObjectKind.byteArray.code) (aux0 := ResidentByteArray.byteArrayMarker)
    (aux1 := 0) (aux2 := 1) (allocBytes := 40) (x := addr.toNat + 32) (by omega) (Or.inr (by omega))
  have hE33 := writeHeader32Aux2_outside staleMem (addr := addr)
    (kindCode := ObjectKind.byteArray.code) (aux0 := ResidentByteArray.byteArrayMarker)
    (aux1 := 0) (aux2 := 1) (allocBytes := 40) (x := addr.toNat + 33) (by omega) (Or.inr (by omega))
  have hNoWrap : (addr + UInt32.ofNat headerBytes).toNat = addr.toNat + 32 := by
    rw [UInt32.toNat_add, show (UInt32.ofNat headerBytes).toNat = 32 by decide]
    rw [Nat.mod_eq_of_lt (by omega)]
  have hO33Copy := copyMemBytes_outside
    (writeHeader32Aux2 staleMem addr ObjectKind.byteArray.code
      ResidentByteArray.byteArrayMarker 1 1 40)
    (dst := addr + UInt32.ofNat headerBytes) (f := fun _ => 0x42) (k := 1) (x := addr.toNat + 33)
    (by rw [hNoWrap]; omega) (Or.inr (by rw [hNoWrap]))
  have hO33Hdr := writeHeader32Aux2_outside staleMem (addr := addr)
    (kindCode := ObjectKind.byteArray.code) (aux0 := ResidentByteArray.byteArrayMarker)
    (aux1 := 1) (aux2 := 1) (allocBytes := 40) (x := addr.toNat + 33) (by omega) (Or.inr (by omega))
  refine ⟨by rw [hE32]; simp [staleMem],
    by rw [hE33]; simp [staleMem],
    by rw [hO33Copy, hO33Hdr]; simp [staleMem]⟩

/-! ## Section 2: Linker names, `Free`/`Still`/`isHelper`/`Settled`, installation, and closed `Group`s -/

/-- The 11 remaining `ResidentString` external declarations not proved in `LinkerStringRead` or
`LinkerStringPosRaw`. Together with `LinkerStringRead` (8), `LinkerStringPosRaw` (6), and
`LinkerFixedWidthNat` (`USize.repr`), this covers 27/27 of
`ResidentString.availableExternalDeclarations`. -/
def StringWriteDecl (d : Name) : Prop :=
  d = `String.Internal.posOf ∨
  d = `String.Internal.offsetOfPos ∨
  d = `String.Internal.contains ∨
  d = `String.Slice.Pattern.Internal.memcmpStr ∨
  d = `String.Internal.append ∨
  d = `String.append ∨
  d = `String.Internal.pushn ∨
  d = `String.push ∨
  d = `String.ofList ∨
  d = `String.Pos.next ∨
  d = `String.extract

/-- Target `ResidentString` helper function for each `StringWriteDecl`. -/
def stringWriteHelper (d : Name) : Fir.Wasm.Function :=
  if d == `String.Internal.posOf then ResidentString.posOfFunction
  else if d == `String.Internal.offsetOfPos then ResidentString.offsetOfPosFunction
  else if d == `String.Internal.contains then ResidentString.containsFunction
  else if d == `String.Slice.Pattern.Internal.memcmpStr then ResidentString.memcmpStrFunction
  else if d == `String.Internal.append then ResidentString.appendFunction
  else if d == `String.append then ResidentString.publicAppendFunction
  else if d == `String.Internal.pushn then ResidentString.pushnFunction
  else if d == `String.push then ResidentString.publicPushFunction
  else if d == `String.ofList then ResidentString.ofListFunction
  else if d == `String.Pos.next then ResidentString.positionNextFunction
  else ResidentString.publicExtractFunction

private theorem name_toString_5 (a b c d e : String)
    (haP : a.utf8ByteSize > 0) (haF : Lean.isIdFirst a.front = true)
    (haR : ((a.toRawSubstring.drop 1).toSlice?.get!.copy.toList.all Lean.isIdRest) = true)
    (hbP : b.utf8ByteSize > 0) (hbF : Lean.isIdFirst b.front = true)
    (hbR : ((b.toRawSubstring.drop 1).toSlice?.get!.copy.toList.all Lean.isIdRest) = true)
    (hcP : c.utf8ByteSize > 0) (hcF : Lean.isIdFirst c.front = true)
    (hcR : ((c.toRawSubstring.drop 1).toSlice?.get!.copy.toList.all Lean.isIdRest) = true)
    (hdP : d.utf8ByteSize > 0) (hdF : Lean.isIdFirst d.front = true)
    (hdR : ((d.toRawSubstring.drop 1).toSlice?.get!.copy.toList.all Lean.isIdRest) = true)
    (heP : e.utf8ByteSize > 0) (heF : Lean.isIdFirst e.front = true)
    (heR : ((e.toRawSubstring.drop 1).toSlice?.get!.copy.toList.all Lean.isIdRest) = true) :
    (Name.str (Name.str (Name.str (Name.str (Name.str .anonymous a) b) c) d) e).toString =
      a ++ "." ++ b ++ "." ++ c ++ "." ++ d ++ "." ++ e := by
  have h1 : ∀ esc, Name.toStringWithSep "." esc (Name.str .anonymous a) (fun _ => false) = a :=
    fun esc => by rw [Name.toStringWithSep.eq_2]; exact maybeEscape_eq_self esc a haP haF haR
  have h2 := name_toStringWithSep_step _ b a (by intro h; cases h) h1 hbP hbF hbR
  have h3 := name_toStringWithSep_step _ c (a ++ "." ++ b) (by intro h; cases h) h2 hcP hcF hcR
  have h4 := name_toStringWithSep_step _ d (a ++ "." ++ b ++ "." ++ c) (by intro h; cases h) h3 hdP hdF hdR
  exact name_toStringWithSep_step _ e (a ++ "." ++ b ++ "." ++ c ++ "." ++ d) (by intro h; cases h) h4 heP heF heR _

theorem stringExtName_posOf :
    ResidentString.externalName `String.Internal.posOf = `fir_ext_String_Internal_posOf :=
  extName_from_bytes _ _ _ (name_toString_3 "String" "Internal" "posOf"
    (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide)) (by decide) (by decide)

theorem stringExtName_offsetOfPos :
    ResidentString.externalName `String.Internal.offsetOfPos = `fir_ext_String_Internal_offsetOfPos :=
  extName_from_bytes _ _ _ (name_toString_3 "String" "Internal" "offsetOfPos"
    (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide)) (by decide) (by decide)

theorem stringExtName_contains :
    ResidentString.externalName `String.Internal.contains = `fir_ext_String_Internal_contains :=
  extName_from_bytes _ _ _ (name_toString_3 "String" "Internal" "contains"
    (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide)) (by decide) (by decide)

theorem stringExtName_memcmpStr :
    ResidentString.externalName `String.Slice.Pattern.Internal.memcmpStr =
      `fir_ext_String_Slice_Pattern_Internal_memcmpStr :=
  extName_from_bytes _ _ _ (name_toString_5 "String" "Slice" "Pattern" "Internal" "memcmpStr"
    (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide)) (by decide) (by decide)

theorem stringExtName_internalAppend :
    ResidentString.externalName `String.Internal.append = `fir_ext_String_Internal_append :=
  extName_from_bytes _ _ _ (name_toString_3 "String" "Internal" "append"
    (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide)) (by decide) (by decide)

theorem stringExtName_append :
    ResidentString.externalName `String.append = `fir_ext_String_append :=
  extName_from_bytes _ _ _ (name_toString_2 "String" "append"
    (by decide) (by decide) (by decide) (by decide) (by decide) (by decide))
    (by decide) (by decide)

theorem stringExtName_pushn :
    ResidentString.externalName `String.Internal.pushn = `fir_ext_String_Internal_pushn :=
  extName_from_bytes _ _ _ (name_toString_3 "String" "Internal" "pushn"
    (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide)) (by decide) (by decide)

theorem stringExtName_push :
    ResidentString.externalName `String.push = `fir_ext_String_push :=
  extName_from_bytes _ _ _ (name_toString_2 "String" "push"
    (by decide) (by decide) (by decide) (by decide) (by decide) (by decide))
    (by decide) (by decide)

theorem stringExtName_ofList :
    ResidentString.externalName `String.ofList = `fir_ext_String_ofList :=
  extName_from_bytes _ _ _ (name_toString_2 "String" "ofList"
    (by decide) (by decide) (by decide) (by decide) (by decide) (by decide))
    (by decide) (by decide)

theorem stringExtName_posNext :
    ResidentString.externalName `String.Pos.next = `fir_ext_String_Pos_next :=
  extName_from_bytes _ _ _ (name_toString_3 "String" "Pos" "next"
    (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide)) (by decide) (by decide)

theorem stringExtName_extract :
    ResidentString.externalName `String.extract = `fir_ext_String_extract :=
  extName_from_bytes _ _ _ (name_toString_2 "String" "extract"
    (by decide) (by decide) (by decide) (by decide) (by decide) (by decide))
    (by decide) (by decide)

theorem stringWriteHelper_name {d : Name} (h : StringWriteDecl d) :
    (stringWriteHelper d).name = ResidentString.externalName d := by
  rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
    simp [stringWriteHelper, ResidentString.posOfFunction, ResidentString.offsetOfPosFunction,
      ResidentString.containsFunction, ResidentString.memcmpStrFunction,
      ResidentString.appendFunction, ResidentString.publicAppendFunction,
      ResidentString.pushnFunction, ResidentString.publicPushFunction,
      ResidentString.ofListFunction, ResidentString.positionNextFunction,
      ResidentString.publicExtractFunction, extractAliasFunction]

theorem stringWriteDecl_mem_available {d : Name} (h : StringWriteDecl d) :
    ResidentString.availableExternalDeclarations.contains d = true := by
  rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
    exact Array.contains_iff_mem.mpr (by simp [ResidentString.availableExternalDeclarations,
      ResidentString.externalDeclarations])

theorem stringWriteHelper_mem_external {d : Name} (h : StringWriteDecl d) :
    stringWriteHelper d ∈ ResidentString.externalFunctions := by
  rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
    simp [stringWriteHelper, ResidentString.externalFunctions]

private theorem isHelper_decrementOnce :
    isHelper ResidentRelease.decrementOnceName = true :=
  isHelper_of_name _ "fir_dec_once" rfl (by decide) (by decide)

private theorem isHelper_unboxUInt32 :
    isHelper ResidentScalarBox.unboxUInt32Name = true :=
  isHelper_of_name _ "fir_unbox_uint32" rfl (by decide) (by decide)

theorem stringWrite_free_and_still {d : Name} (h : StringWriteDecl d) :
    Free (stringWriteHelper d).name ∧ Still (stringWriteHelper d).body ∧
    isHelper (stringWriteHelper d).name = true := by
  rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · refine ⟨free_of_name _ "fir_ext_String_Internal_posOf" stringExtName_posOf (by decide) (by decide) (by decide),
      still_of_noGlobals _ (by decide +kernel),
      isHelper_of_name _ "fir_ext_String_Internal_posOf" stringExtName_posOf (by decide) (by decide)⟩
  · refine ⟨free_of_name _ "fir_ext_String_Internal_offsetOfPos" stringExtName_offsetOfPos (by decide) (by decide) (by decide),
      still_of_noGlobals _ (by decide +kernel),
      isHelper_of_name _ "fir_ext_String_Internal_offsetOfPos" stringExtName_offsetOfPos (by decide) (by decide)⟩
  · refine ⟨free_of_name _ "fir_ext_String_Internal_contains" stringExtName_contains (by decide) (by decide) (by decide),
      still_of_noGlobals _ (by decide +kernel),
      isHelper_of_name _ "fir_ext_String_Internal_contains" stringExtName_contains (by decide) (by decide)⟩
  · refine ⟨free_of_name _ "fir_ext_String_Slice_Pattern_Internal_memcmpStr" stringExtName_memcmpStr (by decide) (by decide) (by decide),
      still_of_noGlobals _ (by decide +kernel),
      isHelper_of_name _ "fir_ext_String_Slice_Pattern_Internal_memcmpStr" stringExtName_memcmpStr (by decide) (by decide)⟩
  · refine ⟨free_of_name _ "fir_ext_String_Internal_append" stringExtName_internalAppend (by decide) (by decide) (by decide),
      still_of_noGlobals _ (by decide +kernel),
      isHelper_of_name _ "fir_ext_String_Internal_append" stringExtName_internalAppend (by decide) (by decide)⟩
  · refine ⟨free_of_name _ "fir_ext_String_append" stringExtName_append (by decide) (by decide) (by decide),
      still_of_noGlobals _ (by decide +kernel),
      isHelper_of_name _ "fir_ext_String_append" stringExtName_append (by decide) (by decide)⟩
  · refine ⟨free_of_name _ "fir_ext_String_Internal_pushn" stringExtName_pushn (by decide) (by decide) (by decide),
      still_of_noGlobals _ (by decide +kernel),
      isHelper_of_name _ "fir_ext_String_Internal_pushn" stringExtName_pushn (by decide) (by decide)⟩
  · refine ⟨free_of_name _ "fir_ext_String_push" stringExtName_push (by decide) (by decide) (by decide),
      still_of_noGlobals _ (by decide +kernel),
      isHelper_of_name _ "fir_ext_String_push" stringExtName_push (by decide) (by decide)⟩
  · refine ⟨free_of_name _ "fir_ext_String_ofList" stringExtName_ofList (by decide) (by decide) (by decide),
      still_of_noGlobals _ (by decide +kernel),
      isHelper_of_name _ "fir_ext_String_ofList" stringExtName_ofList (by decide) (by decide)⟩
  · refine ⟨free_of_name _ "fir_ext_String_Pos_next" stringExtName_posNext (by decide) (by decide) (by decide),
      still_of_noGlobals _ (by decide +kernel),
      isHelper_of_name _ "fir_ext_String_Pos_next" stringExtName_posNext (by decide) (by decide)⟩
  · refine ⟨free_of_name _ "fir_ext_String_extract" stringExtName_extract (by decide) (by decide) (by decide),
      still_of_noGlobals _ (by decide +kernel),
      isHelper_of_name _ "fir_ext_String_extract" stringExtName_extract (by decide) (by decide)⟩

/-- Helper lemma proving `Settled f` from exact `declCalls f.body` list. -/
private theorem settled_of_declCalls {f : Fir.Wasm.Function} (hFree : Free f.name)
    {cs : List Name} (hNoRt : hasRuntimeCall f.body = false)
    (hEq : declCalls f.body = cs)
    (hHelpers : ∀ n ∈ cs, isHelper n = true)
    (hNoSelf : f.name ∉ cs) :
    Settled f := by
  have hCalls : Calls (fun n => n ∈ cs) f.body :=
    calls_of_declCalls f.body hNoRt (fun n hn => hEq ▸ hn)
  exact ⟨hFree.1, hCalls.imp hHelpers _,
    noSelfTail_of_callsNe _ (hCalls.imp (fun n hn (hE : n = f.name) => hNoSelf (hE ▸ hn)) _)⟩

/-- All 11 remaining `ResidentString` external helpers are `Settled` (every callee is a
`fir_*` helper and none has self tail calls). -/
theorem stringWrite_settled {d : Name} (h : StringWriteDecl d) :
    Settled (stringWriteHelper d) := by
  have hFree := (stringWrite_free_and_still h).1
  rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · refine settled_of_declCalls hFree (by decide +kernel) (cs := [
        ResidentString.validateName, ResidentString.encodeCodePointName,
        ResidentString.byteLengthName, ResidentString.findCodePointName,
        ResidentRelease.decrementOnceName, ResidentString.makeNatural32Name])
      rfl (fun n hn => ?_) (by rw [stringWriteHelper_name (.inl rfl), stringExtName_posOf]; decide)
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hn
    rcases hn with rfl | rfl | rfl | rfl | rfl | rfl
    · exact isHelper_of_name _ "fir_string_validate" rfl (by decide) (by decide)
    · exact isHelper_of_name _ "fir_string_encode_code_point" rfl (by decide) (by decide)
    · exact isHelper_of_name _ "fir_string_byte_length" rfl (by decide) (by decide)
    · exact isHelper_of_name _ "fir_string_find_code_point" rfl (by decide) (by decide)
    · exact isHelper_decrementOnce
    · exact isHelper_of_name _ "fir_string_make_natural32" rfl (by decide) (by decide)
  · refine settled_of_declCalls hFree (by decide +kernel) (cs := [
        ResidentString.validateName, ResidentBigNumeric.validateNaturalName,
        ResidentBigNumeric.naturalCountName, ResidentNumeric.naturalLowName,
        ResidentNumeric.naturalHighName, ResidentString.byteLengthName,
        ResidentString.countLeadingName, ResidentRelease.decrementOnceName,
        ResidentRelease.decrementOnceName, ResidentString.makeNatural32Name])
      (by decide +kernel) (fun n hn => ?_)
      (by rw [stringWriteHelper_name (.inr (.inl rfl)), stringExtName_offsetOfPos]; decide)
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hn
    rcases hn with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · exact isHelper_of_name _ "fir_string_validate" rfl (by decide) (by decide)
    · exact isHelper_of_name _ "fir_big_numeric_validate_natural" rfl (by decide) (by decide)
    · exact isHelper_of_name _ "fir_big_numeric_natural_count" rfl (by decide) (by decide)
    · exact isHelper_of_name _ "fir_numeric_natural_low" rfl (by decide) (by decide)
    · exact isHelper_of_name _ "fir_numeric_natural_high" rfl (by decide) (by decide)
    · exact isHelper_of_name _ "fir_string_byte_length" rfl (by decide) (by decide)
    · exact isHelper_of_name _ "fir_string_count_leading_bytes" rfl (by decide) (by decide)
    · exact isHelper_decrementOnce
    · exact isHelper_decrementOnce
    · exact isHelper_of_name _ "fir_string_make_natural32" rfl (by decide) (by decide)
  · refine settled_of_declCalls hFree (by decide +kernel) (cs := [
        ResidentString.validateName, ResidentString.encodeCodePointName,
        ResidentString.byteLengthName, ResidentString.findCodePointName,
        ResidentRelease.decrementOnceName])
      (by decide +kernel) (fun n hn => ?_)
      (by rw [stringWriteHelper_name (.inr (.inr (.inl rfl))), stringExtName_contains]; decide)
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hn
    rcases hn with rfl | rfl | rfl | rfl | rfl
    · exact isHelper_of_name _ "fir_string_validate" rfl (by decide) (by decide)
    · exact isHelper_of_name _ "fir_string_encode_code_point" rfl (by decide) (by decide)
    · exact isHelper_of_name _ "fir_string_byte_length" rfl (by decide) (by decide)
    · exact isHelper_of_name _ "fir_string_find_code_point" rfl (by decide) (by decide)
    · exact isHelper_decrementOnce
  · refine settled_of_declCalls hFree (by decide +kernel) (cs := [
        ResidentString.validateName, ResidentString.validateName,
        ResidentNumeric.validateNaturalName, ResidentNumeric.validateNaturalName,
        ResidentNumeric.validateNaturalName, ResidentNumeric.naturalLowName,
        ResidentNumeric.naturalHighName, ResidentNumeric.naturalLowName,
        ResidentNumeric.naturalHighName, ResidentNumeric.naturalLowName,
        ResidentNumeric.naturalHighName, ResidentString.byteLengthName,
        ResidentString.byteLengthName])
      (by decide +kernel) (fun n hn => ?_)
      (by rw [stringWriteHelper_name (.inr (.inr (.inr (.inl rfl)))), stringExtName_memcmpStr]; decide)
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hn
    rcases hn with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · exact isHelper_of_name _ "fir_string_validate" rfl (by decide) (by decide)
    · exact isHelper_of_name _ "fir_string_validate" rfl (by decide) (by decide)
    · exact isHelper_of_name _ "fir_numeric_validate_natural" rfl (by decide) (by decide)
    · exact isHelper_of_name _ "fir_numeric_validate_natural" rfl (by decide) (by decide)
    · exact isHelper_of_name _ "fir_numeric_validate_natural" rfl (by decide) (by decide)
    · exact isHelper_of_name _ "fir_numeric_natural_low" rfl (by decide) (by decide)
    · exact isHelper_of_name _ "fir_numeric_natural_high" rfl (by decide) (by decide)
    · exact isHelper_of_name _ "fir_numeric_natural_low" rfl (by decide) (by decide)
    · exact isHelper_of_name _ "fir_numeric_natural_high" rfl (by decide) (by decide)
    · exact isHelper_of_name _ "fir_numeric_natural_low" rfl (by decide) (by decide)
    · exact isHelper_of_name _ "fir_numeric_natural_high" rfl (by decide) (by decide)
    · exact isHelper_of_name _ "fir_string_byte_length" rfl (by decide) (by decide)
    · exact isHelper_of_name _ "fir_string_byte_length" rfl (by decide) (by decide)
  · refine settled_of_declCalls hFree (by decide +kernel) (cs := [
        ResidentString.validateName, ResidentString.validateName,
        ResidentString.byteLengthName, ResidentString.byteLengthName,
        ResidentAllocator.oomTrapName, ResidentString.capacityName,
        ResidentString.copyBytesName, ResidentAllocator.oomTrapName,
        ResidentString.allocateCapacityName, ResidentString.copyBytesName,
        ResidentString.copyBytesName, ResidentRelease.decrementOnceName])
      (by decide +kernel) (fun n hn => ?_)
      (by rw [stringWriteHelper_name (.inr (.inr (.inr (.inr (.inl rfl))))), stringExtName_internalAppend]; decide)
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hn
    rcases hn with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · exact isHelper_of_name _ "fir_string_validate" rfl (by decide) (by decide)
    · exact isHelper_of_name _ "fir_string_validate" rfl (by decide) (by decide)
    · exact isHelper_of_name _ "fir_string_byte_length" rfl (by decide) (by decide)
    · exact isHelper_of_name _ "fir_string_byte_length" rfl (by decide) (by decide)
    · exact isHelper_oomTrapName
    · exact isHelper_of_name _ "fir_string_capacity" rfl (by decide) (by decide)
    · exact isHelper_of_name _ "fir_string_copy_bytes" rfl (by decide) (by decide)
    · exact isHelper_oomTrapName
    · exact isHelper_of_name _ "fir_string_allocate_capacity" rfl (by decide) (by decide)
    · exact isHelper_of_name _ "fir_string_copy_bytes" rfl (by decide) (by decide)
    · exact isHelper_of_name _ "fir_string_copy_bytes" rfl (by decide) (by decide)
    · exact isHelper_decrementOnce
  · refine settled_of_declCalls hFree (by decide +kernel) (cs := [
        ResidentString.externalName `String.Internal.append])
      rfl (fun n hn => ?_)
      (by rw [stringWriteHelper_name (.inr (.inr (.inr (.inr (.inr (.inl rfl)))))),
        stringExtName_append, stringExtName_internalAppend]; decide)
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hn; subst hn
    exact isHelper_of_name _ "fir_ext_String_Internal_append" stringExtName_internalAppend (by decide) (by decide)
  · refine settled_of_declCalls hFree (by decide +kernel) (cs := [
        ResidentString.validateName, ResidentBigNumeric.validateNaturalName,
        ResidentBigNumeric.naturalCountName, ResidentAllocator.oomTrapName,
        ResidentNumeric.naturalLowName, ResidentNumeric.naturalHighName,
        ResidentRelease.decrementOnceName, ResidentAllocator.oomTrapName,
        ResidentString.encodeCodePointName, ResidentString.byteLengthName,
        ResidentString.scaledCountName, ResidentAllocator.oomTrapName,
        ResidentString.capacityName, ResidentString.fillCodePointName,
        ResidentAllocator.oomTrapName, ResidentString.allocateCapacityName,
        ResidentString.copyBytesName, ResidentString.fillCodePointName,
        ResidentRelease.decrementOnceName])
      (by decide +kernel) (fun n hn => ?_)
      (by rw [stringWriteHelper_name (.inr (.inr (.inr (.inr (.inr (.inr (.inl rfl))))))),
        stringExtName_pushn]; decide)
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hn
    rcases hn with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl |
      rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · exact isHelper_of_name _ "fir_string_validate" rfl (by decide) (by decide)
    · exact isHelper_of_name _ "fir_big_numeric_validate_natural" rfl (by decide) (by decide)
    · exact isHelper_of_name _ "fir_big_numeric_natural_count" rfl (by decide) (by decide)
    · exact isHelper_oomTrapName
    · exact isHelper_of_name _ "fir_numeric_natural_low" rfl (by decide) (by decide)
    · exact isHelper_of_name _ "fir_numeric_natural_high" rfl (by decide) (by decide)
    · exact isHelper_decrementOnce
    · exact isHelper_oomTrapName
    · exact isHelper_of_name _ "fir_string_encode_code_point" rfl (by decide) (by decide)
    · exact isHelper_of_name _ "fir_string_byte_length" rfl (by decide) (by decide)
    · exact isHelper_of_name _ "fir_string_scaled_count" rfl (by decide) (by decide)
    · exact isHelper_oomTrapName
    · exact isHelper_of_name _ "fir_string_capacity" rfl (by decide) (by decide)
    · exact isHelper_of_name _ "fir_string_fill_code_point" rfl (by decide) (by decide)
    · exact isHelper_oomTrapName
    · exact isHelper_of_name _ "fir_string_allocate_capacity" rfl (by decide) (by decide)
    · exact isHelper_of_name _ "fir_string_copy_bytes" rfl (by decide) (by decide)
    · exact isHelper_of_name _ "fir_string_fill_code_point" rfl (by decide) (by decide)
    · exact isHelper_decrementOnce
  · refine settled_of_declCalls hFree (by decide +kernel) (cs := [
        ResidentString.externalName `String.Internal.pushn])
      rfl (fun n hn => ?_)
      (by rw [stringWriteHelper_name (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inl rfl)))))))),
        stringExtName_push, stringExtName_pushn]; decide)
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hn; subst hn
    exact isHelper_of_name _ "fir_ext_String_Internal_pushn" stringExtName_pushn (by decide) (by decide)
  · refine settled_of_declCalls hFree (by decide +kernel) (cs := [
        ResidentScalarBox.unboxUInt32Name, ResidentString.encodeCodePointName,
        ResidentAllocator.oomTrapName, ResidentString.allocateName,
        ResidentScalarBox.unboxUInt32Name, ResidentString.encodeCodePointName,
        ResidentRelease.decrementOnceName, ResidentString.retypeObjectName])
      rfl (fun n hn => ?_)
      (by rw [stringWriteHelper_name (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inl rfl))))))))),
        stringExtName_ofList]; decide)
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hn
    rcases hn with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · exact isHelper_unboxUInt32
    · exact isHelper_of_name _ "fir_string_encode_code_point" rfl (by decide) (by decide)
    · exact isHelper_oomTrapName
    · exact isHelper_of_name _ "fir_string_allocate" rfl (by decide) (by decide)
    · exact isHelper_unboxUInt32
    · exact isHelper_of_name _ "fir_string_encode_code_point" rfl (by decide) (by decide)
    · exact isHelper_decrementOnce
    · exact isHelper_of_name _ "fir_string_retype_object" rfl (by decide) (by decide)
  · refine settled_of_declCalls hFree (by decide +kernel) (cs := [
        ResidentString.externalName `String.Internal.next])
      rfl (fun n hn => ?_)
      (by rw [stringWriteHelper_name (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inl rfl)))))))))),
        stringExtName_posNext, stringExtName_internalNext]; decide)
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hn; subst hn
    exact isHelper_of_name _ "fir_ext_String_Internal_next" stringExtName_internalNext (by decide) (by decide)
  · refine settled_of_declCalls hFree (by decide +kernel) (cs := [
        ResidentString.externalName `String.Internal.extract])
      rfl (fun n hn => ?_)
      (by rw [stringWriteHelper_name (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr rfl)))))))))),
        stringExtName_extract, stringExtName_internalExtract]; decide)
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hn; subst hn
    exact isHelper_of_name _ "fir_ext_String_Internal_extract" stringExtName_internalExtract (by decide) (by decide)

/-- Non-allocating closed `Group` for `String.Slice.Pattern.Internal.memcmpStr`.
(`String.Internal.contains` decrements its owned string via `ResidentRelease.decrementOnceName`
and is covered by `stringWrite_settled` / `stringWrite_internalizeAvailable_installs`.) -/
def stringSearchGroup : List Fir.Wasm.Function := [
  ResidentNumeric.validateNaturalFunction,
  ResidentNumeric.naturalLowFunction,
  ResidentNumeric.naturalHighFunction,
  ResidentString.expectedAllocationFunction,
  ResidentString.validateFunction,
  ResidentString.byteLengthFunction,
  ResidentString.memcmpStrFunction]

theorem stringSearchGroup_still : ∀ f ∈ stringSearchGroup, Still f.body := by
  intro f hf
  simp only [stringSearchGroup, List.mem_cons, List.not_mem_nil, or_false] at hf
  rcases hf with rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
    exact still_of_noGlobals _ (by decide +kernel)

theorem stringSearchGroup_group : Group stringSearchGroup := by
  have hNames : ∀ nm ∈ [
      ResidentNumeric.validateNaturalName, ResidentNumeric.naturalLowName,
      ResidentNumeric.naturalHighName, ResidentString.expectedAllocationName,
      ResidentString.validateName, ResidentString.byteLengthName,
      ResidentString.externalName `String.Slice.Pattern.Internal.memcmpStr],
      ∃ h ∈ stringSearchGroup, h.name = nm := by
    intro nm hnm
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hnm
    rcases hnm with rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · exact ⟨ResidentNumeric.validateNaturalFunction, by simp [stringSearchGroup], rfl⟩
    · exact ⟨ResidentNumeric.naturalLowFunction, by simp [stringSearchGroup], rfl⟩
    · exact ⟨ResidentNumeric.naturalHighFunction, by simp [stringSearchGroup], rfl⟩
    · exact ⟨ResidentString.expectedAllocationFunction, by simp [stringSearchGroup], rfl⟩
    · exact ⟨ResidentString.validateFunction, by simp [stringSearchGroup], rfl⟩
    · exact ⟨ResidentString.byteLengthFunction, by simp [stringSearchGroup], rfl⟩
    · exact ⟨ResidentString.memcmpStrFunction, by simp [stringSearchGroup], rfl⟩
  intro f hf
  simp only [stringSearchGroup, List.mem_cons, List.not_mem_nil, or_false] at hf
  rcases hf with rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · refine ⟨settled_of_declCalls (free_of_name _ "fir_numeric_validate_natural" rfl (by decide) (by decide) (by decide))
      (by decide +kernel) (cs := []) rfl (fun _ h => by cases h) (by simp),
      calls_of_declCalls _ (by decide +kernel) (fun _ h => by cases h)⟩
  · refine ⟨settled_of_declCalls (free_of_name _ "fir_numeric_natural_low" rfl (by decide) (by decide) (by decide))
      (by decide +kernel) (cs := []) rfl (fun _ h => by cases h) (by simp),
      calls_of_declCalls _ (by decide +kernel) (fun _ h => by cases h)⟩
  · refine ⟨settled_of_declCalls (free_of_name _ "fir_numeric_natural_high" rfl (by decide) (by decide) (by decide))
      (by decide +kernel) (cs := []) rfl (fun _ h => by cases h) (by simp),
      calls_of_declCalls _ (by decide +kernel) (fun _ h => by cases h)⟩
  · refine ⟨settled_of_declCalls (free_of_name _ "fir_string_expected_allocation" rfl (by decide) (by decide) (by decide))
      (by decide +kernel) (cs := []) rfl (fun _ h => by cases h) (by simp),
      calls_of_declCalls _ (by decide +kernel) (fun _ h => by cases h)⟩
  · refine ⟨settled_of_declCalls (free_of_name _ "fir_string_validate" rfl (by decide) (by decide) (by decide))
      (by decide +kernel) (cs := [ResidentString.expectedAllocationName]) rfl
      (fun n hn => by simp at hn; subst hn; exact isHelper_of_name _ "fir_string_expected_allocation" rfl (by decide) (by decide))
      (by decide),
      calls_of_declCalls _ (by decide +kernel) (fun n hn => by
        have hL : declCalls ResidentString.validateFunction.body = [ResidentString.expectedAllocationName] := rfl
        rw [hL] at hn; simp at hn; subst hn; exact hNames _ (by simp))⟩
  · refine ⟨settled_of_declCalls (free_of_name _ "fir_string_byte_length" rfl (by decide) (by decide) (by decide))
      (by decide +kernel) (cs := []) rfl (fun _ h => by cases h) (by simp),
      calls_of_declCalls _ (by decide +kernel) (fun _ h => by cases h)⟩
  · refine ⟨stringWrite_settled (.inr (.inr (.inr (.inl rfl)))),
      calls_of_declCalls _ (by decide +kernel) (fun n hn => by
        have hL : declCalls ResidentString.memcmpStrFunction.body = [
            ResidentString.validateName, ResidentString.validateName,
            ResidentNumeric.validateNaturalName, ResidentNumeric.validateNaturalName,
            ResidentNumeric.validateNaturalName, ResidentNumeric.naturalLowName,
            ResidentNumeric.naturalHighName, ResidentNumeric.naturalLowName,
            ResidentNumeric.naturalHighName, ResidentNumeric.naturalLowName,
            ResidentNumeric.naturalHighName, ResidentString.byteLengthName,
            ResidentString.byteLengthName] := by decide +kernel
        rw [hL] at hn; simp only [List.mem_cons, List.not_mem_nil, or_false] at hn
        rcases hn with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
          exact hNames _ (by simp))⟩

/-- `stringSearchGroup` stays `Has` across any `applyStepsPlanned` pipeline. -/
theorem stringSearchGroup_planned_stays {n : Nat} {steps : List ResidentLinker.Step}
    {pending : Array ResidentLinker.Step} {m out : Fir.Wasm.Module}
    (hHas : Has m.functions stringSearchGroup)
    (hOk : applyStepsPlanned n steps pending m = .ok out) :
    Has out.functions stringSearchGroup :=
  HelperStays.planned_keeps n stringSearchGroup_group steps pending m out hOk hHas

/-- Linker installation for `StringWriteDecl`s via `ResidentString.internalizeAvailable`
(including `posOf`, `offsetOfPos`, `contains`, `memcmpStr`, `Internal.append`, `append`,
`Internal.pushn`, `push`, `Pos.next`, `extract`). -/
theorem stringWrite_internalizeAvailable_installs {m out : Fir.Wasm.Module} {d : Name}
    (hDecl : StringWriteDecl d)
    (hNoOfList : m.imports.any (·.declaration? == some `String.ofList) = false)
    (ok : ResidentString.internalizeAvailable m false = .ok out) :
    (m.imports.any (·.declaration? == some d) = true →
      Slots d (ResidentString.externalName d) m.functions out.functions ∧
      (∀ f ∈ ResidentString.internalFunctions, f ∈ out.functions) ∧
      stringWriteHelper d ∈ out.functions) ∧
    (m.imports.any (·.declaration? == some d) = false →
      Slots d d m.functions out.functions) := by
  have hInst := string_internalizeAvailable_installs (stringWriteDecl_mem_available hDecl) hNoOfList ok
  refine ⟨fun hImp => ?_, hInst.2⟩
  obtain ⟨hSl, hInt, hExt, _, _, _⟩ := hInst.1 hImp
  exact ⟨hSl, hInt, hExt (stringWriteHelper d) (stringWriteHelper_mem_external hDecl)
    (stringWriteHelper_name hDecl)⟩

/-! ## Section 3: Internal `ResidentString` helper Wasm execution proofs (`TerminatesWith` / `wp`) -/

/-- `ResidentString.capacityFunction` reads `headerAllocationBytesOffset - headerBytes`,
clamped to `ResidentContainerLayout.maxContainerBytes`, without modifying memory. -/
theorem capacity_runs {sm : Fir.Wasm.Module} {n : Wasm.Module} {idx : Nat}
    {gf : Wasm.Function} {b : Wasm.Store Unit} {w : Word32} {s : String} {hdr : Header}
    {tail : List Wasm.Value}
    (hClosed : n.imports = [])
    (hAdapt : FirTalos.function sm ResidentString.capacityFunction = .ok gf)
    (hFound : n.funcs[idx]? = some gf)
    (hStr : StringHeaderAt b.mem w s hdr) :
    Wasm.TerminatesWith {} n idx b (.i32 (UInt32.ofNat w.value) :: tail)
      (fun b' out => b' = b ∧
        out = .i32 (UInt32.ofNat (min (hdr.allocationBytes.toNat - headerBytes)
          ResidentContainerLayout.maxContainerBytes)) :: tail) := by
  have hBody : gf.body = [
      .localGet 0, .load32 (UInt32.ofNat headerAllocationBytesOffset),
      .const (UInt32.ofNat headerBytes), .sub, .localSet 1,
      .const (UInt32.ofNat ResidentContainerLayout.maxContainerBytes),
      .localGet 1, .ltU,
      .iff 0 0 [.const (UInt32.ofNat ResidentContainerLayout.maxContainerBytes), .localSet 1] [],
      .localGet 1, .ret] ++
      FirTalos.functionTerminal sm ResidentString.capacityFunction :=
    adapted_body_of_map [] hAdapt (by simp) rfl
  have hSig := FirTalos.Correctness.function_preserves_signature hAdapt
  have hNP : gf.numParams = 1 := by simp [Wasm.Function.numParams, hSig.1, ResidentString.capacityFunction]
  have hNR : gf.results.length = 1 := by simp [hSig.2.2, ResidentString.capacityFunction]
  have hLoc : gf.locals = [.i32] := by simp [hSig.2.1, ResidentString.capacityFunction]; rfl
  have hAllocGe : headerBytes ≤ hdr.allocationBytes.toNat := by
    have hGe := hStr.allocGe
    have hAl := align8_ge (headerBytes + s.utf8ByteSize)
    omega
  have hAllocLt : hdr.allocationBytes.toNat < UInt32.size := hdr.allocationBytes.toNat_lt
  have hSubNat : (hdr.allocationBytes - UInt32.ofNat headerBytes).toNat =
      hdr.allocationBytes.toNat - headerBytes := by
    have hLe : UInt32.ofNat headerBytes ≤ hdr.allocationBytes := by
      rw [UInt32.le_iff_toNat_le, show (UInt32.ofNat headerBytes).toNat = headerBytes by decide]
      exact hAllocGe
    rw [UInt32.toNat_sub_of_le hdr.allocationBytes (UInt32.ofNat headerBytes) hLe,
      show (UInt32.ofNat headerBytes).toNat = headerBytes by decide]
  have hSubEq : hdr.allocationBytes - UInt32.ofNat headerBytes =
      UInt32.ofNat (hdr.allocationBytes.toNat - headerBytes) := by
    apply UInt32.toNat_inj.mp
    rw [hSubNat, UInt32.toNat_ofNat_of_lt' (by omega)]
  have hMaxLt : ResidentContainerLayout.maxContainerBytes < UInt32.size := by
    unfold ResidentContainerLayout.maxContainerBytes UInt32.size; omega
  refine terminatesWith_of_wp_closed hClosed hFound ?_
  rw [hBody]
  have hInitEq : gf.toLocals ((.i32 (UInt32.ofNat w.value) :: tail).take gf.numParams).reverse =
      { params := [.i32 (UInt32.ofNat w.value)], locals := [.i32 0], values := [] } := by
    simp [Wasm.Function.toLocals, hNP, hLoc, Wasm.ValueType.zero]
  rw [hInitEq]
  simp only [List.cons_append]
  refine wp_field_eq (x := 0) (i := 3) hStr.headerAt rfl rfl ?_
  simp only [Wasm.wp_const_cons, Wasm.wp_sub_cons, Wasm.wp_localSet_cons, Wasm.Locals.set?,
    Wasm.wp_localGet_cons, Wasm.Locals.get, Wasm.wp_ltU_cons,
    List.length_cons, List.length_nil, Nat.reduceAdd, Nat.reduceSub, Nat.reduceLT, ↓reduceIte,
    List.set_cons_zero, List.getElem?_cons_zero, hSubEq]
  apply Wasm.wp_iff_cons rfl
  by_cases hGt : ResidentContainerLayout.maxContainerBytes < hdr.allocationBytes.toNat - headerBytes
  · have hLtU : UInt32.ofNat ResidentContainerLayout.maxContainerBytes <
        UInt32.ofNat (hdr.allocationBytes.toNat - headerBytes) := by
      change (UInt32.ofNat ResidentContainerLayout.maxContainerBytes).toNat <
        (UInt32.ofNat (hdr.allocationBytes.toNat - headerBytes)).toNat
      rw [UInt32.toNat_ofNat_of_lt' hMaxLt, UInt32.toNat_ofNat_of_lt' (by omega)]
      exact hGt
    rw [ite_eq_left hLtU, ite_eq_left (by decide)]
    simp only [Wasm.wp_const_cons, Wasm.wp_localSet_cons, Wasm.wp_nil, Wasm.Locals.set?,
      List.length_cons, List.length_nil, Nat.reduceAdd, Nat.reduceSub, Nat.reduceLT, ↓reduceIte,
      List.set_cons_zero, List.take_zero, List.drop_zero, List.nil_append,
      Wasm.wp_localGet_cons, Wasm.Locals.get, List.getElem?_cons_zero, Wasm.wp_ret_cons,
      FirTalos.Correctness.FunctionBodyPost, hNP, hNR, List.drop_succ_cons, List.drop_zero,
      List.take_succ_cons, List.take_zero, List.cons_append, List.nil_append,
      Nat.min_eq_right (Nat.le_of_lt hGt)]
    exact ⟨trivial, trivial⟩
  · have hNotLtU : ¬ (UInt32.ofNat ResidentContainerLayout.maxContainerBytes <
        UInt32.ofNat (hdr.allocationBytes.toNat - headerBytes)) := by
      change ¬ (UInt32.ofNat ResidentContainerLayout.maxContainerBytes).toNat <
        (UInt32.ofNat (hdr.allocationBytes.toNat - headerBytes)).toNat
      rw [UInt32.toNat_ofNat_of_lt' hMaxLt, UInt32.toNat_ofNat_of_lt' (by omega)]
      exact hGt
    rw [ite_eq_right hNotLtU, ite_eq_right (by decide)]
    simp only [Wasm.wp_nil, List.take_zero, List.drop_zero, List.nil_append,
      Wasm.wp_localGet_cons, Wasm.Locals.get, List.length_cons, List.length_nil,
      Nat.reduceAdd, Nat.reduceSub, Nat.reduceLT, ↓reduceIte, List.getElem?_cons_zero,
      Wasm.wp_ret_cons, FirTalos.Correctness.FunctionBodyPost, hNP, hNR,
      List.drop_succ_cons, List.drop_zero, List.take_succ_cons, List.take_zero,
      List.cons_append, List.nil_append, Nat.min_eq_left (Nat.le_of_not_gt hGt)]
    exact ⟨trivial, trivial⟩

/-- `ResidentString.encodeCodePointFunction` returns the exact 5-tuple
`(width, b0, b1, b2, b3) = wasmEncodeChar c` for every valid Unicode scalar `c : Char`,
without modifying memory. (Wasm stack top is `b3`, deepest is `width`.) -/
theorem encodeCodePoint_runs {sm : Fir.Wasm.Module} {n : Wasm.Module} {idx : Nat}
    {gf : Wasm.Function} {b : Wasm.Store Unit} {c : Char} {tail : List Wasm.Value}
    (hClosed : n.imports = [])
    (hAdapt : FirTalos.function sm ResidentString.encodeCodePointFunction = .ok gf)
    (hFound : n.funcs[idx]? = some gf) :
    let enc := wasmEncodeChar c
    Wasm.TerminatesWith {} n idx b (.i32 c.val :: tail)
      (fun b' out => b' = b ∧
        out = .i32 enc.2.2.2.2.toUInt32 :: .i32 enc.2.2.2.1.toUInt32 ::
              .i32 enc.2.2.1.toUInt32 :: .i32 enc.2.1.toUInt32 ::
              .i32 (UInt32.ofNat enc.1) :: tail) := by
  dsimp only
  have hBody : gf.body = [
      .localGet 0, .const 1114112, .ltU, .const 0, .eq, .iff 0 0 [.unreachable] [],
      .localGet 0, .const 55296, .ltU, .const 0, .eq,
      .localGet 0, .const 57344, .ltU, .and, .iff 0 0 [.unreachable] [],
      .const 0, .localSet 2, .const 0, .localSet 3,
      .const 0, .localSet 4, .const 0, .localSet 5,
      .localGet 0, .const 128, .ltU,
      .iff 0 0
        [.const 1, .localSet 1, .localGet 0, .localSet 2]
        [.localGet 0, .const 2048, .ltU,
         .iff 0 0
           [.const 2, .localSet 1,
            .const 192, .localGet 0, .const 6, .shrU, .const 31, .and, .add, .localSet 2,
            .const 128, .localGet 0, .const 63, .and, .add, .localSet 3]
           [.localGet 0, .const 65536, .ltU,
            .iff 0 0
              [.const 3, .localSet 1,
               .const 224, .localGet 0, .const 12, .shrU, .const 15, .and, .add, .localSet 2,
               .const 128, .localGet 0, .const 6, .shrU, .const 63, .and, .add, .localSet 3,
               .const 128, .localGet 0, .const 63, .and, .add, .localSet 4]
              [.const 4, .localSet 1,
               .const 240, .localGet 0, .const 18, .shrU, .const 7, .and, .add, .localSet 2,
               .const 128, .localGet 0, .const 12, .shrU, .const 63, .and, .add, .localSet 3,
               .const 128, .localGet 0, .const 6, .shrU, .const 63, .and, .add, .localSet 4,
               .const 128, .localGet 0, .const 63, .and, .add, .localSet 5]]],
      .localGet 1, .localGet 2, .localGet 3, .localGet 4, .localGet 5, .ret] ++
      FirTalos.functionTerminal sm ResidentString.encodeCodePointFunction :=
    adapted_body_of_map [] hAdapt (by simp) rfl
  have hSig := FirTalos.Correctness.function_preserves_signature hAdapt
  have hNP : gf.numParams = 1 := by simp [Wasm.Function.numParams, hSig.1, ResidentString.encodeCodePointFunction]
  have hNR : gf.results.length = 5 := by simp [hSig.2.2, ResidentString.encodeCodePointFunction]
  have hLoc : gf.locals = [.i32, .i32, .i32, .i32, .i32] := by rw [hSig.2.1]; rfl
  refine terminatesWith_of_wp_closed hClosed hFound ?_
  rw [hBody]
  have hInitEq : gf.toLocals ((.i32 c.val :: tail).take gf.numParams).reverse =
      { params := [.i32 c.val], locals := [.i32 0, .i32 0, .i32 0, .i32 0, .i32 0], values := [] } := by
    simp [Wasm.Function.toLocals, hNP, hLoc, Wasm.ValueType.zero]
  rw [hInitEq]
  have hValid := c.valid
  unfold UInt32.isValidChar Nat.isValidChar at hValid
  have hLtMax : c.val < 1114112 := by change c.val.toNat < 1114112; omega
  have hNotSurr : ((if c.val < 57344 then (1 : UInt32) else 0) &&&
      if (if c.val < 55296 then (1 : UInt32) else 0) = 0 then 1 else 0) = 0 := by
    by_cases hA : c.val.toNat < 55296
    · have h1 : c.val < 55296 := hA; simp [h1]
    · have h2 : ¬ c.val < 57344 := by change ¬ c.val.toNat < 57344; omega
      simp [h2]
  simp only [List.cons_append, Wasm.wp_localGet_cons, Wasm.wp_const_cons, Wasm.wp_ltU_cons,
    Wasm.wp_eq_cons, Wasm.Locals.get, List.length_cons, List.length_nil,
    show 0 < 1 by decide, ↓reduceIte, List.getElem?_cons_zero, hLtMax,
    show ¬ ((1 : UInt32) = 0) by decide]
  apply Wasm.wp_iff_cons rfl
  rw [ite_eq_right (by decide)]
  simp only [Wasm.wp_nil, List.take_zero, List.drop_zero, List.nil_append,
    Wasm.wp_localGet_cons, Wasm.wp_const_cons, Wasm.wp_ltU_cons, Wasm.wp_eq_cons,
    Wasm.wp_and_cons, Wasm.Locals.get, List.length_cons, List.length_nil,
    show 0 < 1 by decide, ↓reduceIte, List.getElem?_cons_zero]
  apply Wasm.wp_iff_cons rfl
  rw [hNotSurr, ite_eq_right (by decide)]
  simp only [Wasm.wp_nil, List.take_zero, List.drop_zero, List.nil_append,
    Wasm.wp_const_cons, Wasm.wp_localSet_cons, Wasm.wp_localGet_cons, Wasm.wp_ltU_cons,
    Wasm.Locals.get, Wasm.Locals.set?, List.length_cons, List.length_nil,
    Nat.reduceAdd, Nat.reduceSub, Nat.reduceLT, ↓reduceIte,
    List.getElem?_cons_zero, List.set_cons_zero, List.set_cons_succ]
  have hShr : ∀ (x : UInt32) (k : UInt32), k.toNat < 32 →
      (x >>> k).toNat = x.toNat >>> k.toNat := fun x k hk => by
    rw [UInt32.toNat_shiftRight, Nat.mod_eq_of_lt hk]
  have hNat : c.toNat = c.val.toNat := rfl
  have hByteAddDirect : ∀ (p : UInt32) (x : UInt32) (m : UInt32), m.toNat < 64 → p.toNat < 256 →
      p.toNat + (x.toNat &&& m.toNat) < 256 →
      ((m &&& x) + p) = (UInt8.ofNat (p.toNat + (x.toNat &&& m.toNat))).toUInt32 := fun p x m hm hp hlt => by
    apply UInt32.toNat_inj.mp
    have hU32 : UInt32.size = 4294967296 := rfl
    rw [UInt32.toNat_add, UInt32.toNat_and, Nat.and_comm m.toNat x.toNat,
      UInt8.toNat_toUInt32, UInt8.toNat_ofNat_of_lt' hlt,
      Nat.mod_eq_of_lt (by omega)]
    omega
  have hU8 : UInt8.size = 256 := rfl
  have hZeroByte : (0 : UInt8).toUInt32 = 0 := by decide
  apply Wasm.wp_iff_cons rfl
  unfold wasmEncodeChar
  by_cases h1 : c.val.toNat < 128
  · have h1u : c.val < 128 := h1
    rw [ite_eq_left h1u, ite_eq_left (by decide)]
    simp only [hNat, h1, ↓reduceIte,
      Wasm.wp_const_cons, Wasm.wp_localSet_cons, Wasm.wp_localGet_cons, Wasm.wp_nil,
      Wasm.Locals.get, Wasm.Locals.set?, List.length_cons, List.length_nil,
      Nat.reduceAdd, Nat.reduceSub, Nat.reduceLT,
      List.getElem?_cons_zero, List.getElem?_cons_succ, List.set_cons_zero, List.set_cons_succ,
      List.take_zero, List.drop_zero, List.nil_append, Wasm.wp_ret_cons,
      FirTalos.Correctness.FunctionBodyPost, hNP, hNR, List.drop_succ_cons,
      List.take_succ_cons, List.cons_append]
    refine ⟨trivial, ?_⟩
    have hc : c.val = (UInt8.ofNat c.val.toNat).toUInt32 := by
      apply UInt32.toNat_inj.mp
      rw [UInt8.toNat_toUInt32, UInt8.toNat_ofNat_of_lt' (by omega)]
    rw [hZeroByte]
    congr 1; congr 1; congr 1; congr 1; exact congrArg Wasm.Value.i32 hc
  · have h1u : ¬ c.val < 128 := h1
    rw [ite_eq_right h1u, ite_eq_right (by decide)]
    simp only [Wasm.wp_localGet_cons, Wasm.wp_const_cons, Wasm.wp_ltU_cons,
      Wasm.Locals.get, List.length_cons, List.length_nil, show 0 < 1 by decide, ↓reduceIte,
      List.getElem?_cons_zero]
    apply Wasm.wp_iff_cons rfl
    by_cases h2 : c.val.toNat < 2048
    · have h2u : c.val < 2048 := h2
      rw [ite_eq_left h2u, ite_eq_left (by decide)]
      simp only [hNat, h1, h2, ↓reduceIte,
        Wasm.wp_const_cons, Wasm.wp_localSet_cons, Wasm.wp_localGet_cons, Wasm.wp_shrU_cons,
        Wasm.wp_and_cons, Wasm.wp_add_cons, Wasm.wp_nil,
        Wasm.Locals.get, Wasm.Locals.set?, List.length_cons, List.length_nil,
        Nat.reduceAdd, Nat.reduceSub, Nat.reduceLT,
        List.getElem?_cons_zero, List.getElem?_cons_succ, List.set_cons_zero, List.set_cons_succ,
        List.take_zero, List.drop_zero, List.nil_append, Wasm.wp_ret_cons,
        FirTalos.Correctness.FunctionBodyPost, hNP, hNR, List.drop_succ_cons,
        List.take_succ_cons, List.cons_append]
      refine ⟨trivial, ?_⟩
      have hShr6 : (c.val >>> 6).toNat = c.val.toNat >>> 6 := hShr c.val 6 (by decide)
      have hb0 : ((31 : UInt32) &&& (c.val >>> 6)) + (192 : UInt32) =
          (UInt8.ofNat (192 + ((c.val.toNat >>> 6) &&& 31))).toUInt32 := by
        simpa [hShr6] using hByteAddDirect 192 (c.val >>> 6) 31 (by decide) (by decide) (by
          rw [hShr6]; change 192 + ((c.val.toNat >>> 6) &&& 31) < 256
          rw [show (31 : Nat) = 2 ^ 5 - 1 by decide, Nat.and_two_pow_sub_one_eq_mod]; omega)
      have hb1 : ((63 : UInt32) &&& c.val) + (128 : UInt32) =
          (UInt8.ofNat (128 + (c.val.toNat &&& 63))).toUInt32 := by
        simpa using hByteAddDirect 128 c.val 63 (by decide) (by decide) (by
          change 128 + (c.val.toNat &&& 63) < 256
          rw [show (63 : Nat) = 2 ^ 6 - 1 by decide, Nat.and_two_pow_sub_one_eq_mod]; omega)
      have hMod6 : (6 : UInt32) % 32 = 6 := by decide
      rw [hMod6, hb0, hb1, hZeroByte]; rfl
    · have h2u : ¬ c.val < 2048 := h2
      rw [ite_eq_right h2u, ite_eq_right (by decide)]
      simp only [Wasm.wp_localGet_cons, Wasm.wp_const_cons, Wasm.wp_ltU_cons,
        Wasm.Locals.get, List.length_cons, List.length_nil, show 0 < 1 by decide, ↓reduceIte,
        List.getElem?_cons_zero]
      apply Wasm.wp_iff_cons rfl
      by_cases h3 : c.val.toNat < 65536
      · have h3u : c.val < 65536 := h3
        rw [ite_eq_left h3u, ite_eq_left (by decide)]
        simp only [hNat, h1, h2, h3, ↓reduceIte,
          Wasm.wp_const_cons, Wasm.wp_localSet_cons, Wasm.wp_localGet_cons, Wasm.wp_shrU_cons,
          Wasm.wp_and_cons, Wasm.wp_add_cons, Wasm.wp_nil,
          Wasm.Locals.get, Wasm.Locals.set?, List.length_cons, List.length_nil,
          Nat.reduceAdd, Nat.reduceSub, Nat.reduceLT,
          List.getElem?_cons_zero, List.getElem?_cons_succ, List.set_cons_zero, List.set_cons_succ,
          List.take_zero, List.drop_zero, List.nil_append, Wasm.wp_ret_cons,
          FirTalos.Correctness.FunctionBodyPost, hNP, hNR, List.drop_succ_cons,
          List.take_succ_cons, List.cons_append]
        refine ⟨trivial, ?_⟩
        have hShr12 : (c.val >>> 12).toNat = c.val.toNat >>> 12 := hShr c.val 12 (by decide)
        have hShr6 : (c.val >>> 6).toNat = c.val.toNat >>> 6 := hShr c.val 6 (by decide)
        have hb0 : ((15 : UInt32) &&& (c.val >>> 12)) + (224 : UInt32) =
            (UInt8.ofNat (224 + ((c.val.toNat >>> 12) &&& 15))).toUInt32 := by
          simpa [hShr12] using hByteAddDirect 224 (c.val >>> 12) 15 (by decide) (by decide) (by
            rw [hShr12]; change 224 + ((c.val.toNat >>> 12) &&& 15) < 256
            rw [show (15 : Nat) = 2 ^ 4 - 1 by decide, Nat.and_two_pow_sub_one_eq_mod]; omega)
        have hb1 : ((63 : UInt32) &&& (c.val >>> 6)) + (128 : UInt32) =
            (UInt8.ofNat (128 + ((c.val.toNat >>> 6) &&& 63))).toUInt32 := by
          simpa [hShr6] using hByteAddDirect 128 (c.val >>> 6) 63 (by decide) (by decide) (by
            rw [hShr6]; change 128 + ((c.val.toNat >>> 6) &&& 63) < 256
            rw [show (63 : Nat) = 2 ^ 6 - 1 by decide, Nat.and_two_pow_sub_one_eq_mod]; omega)
        have hb2 : ((63 : UInt32) &&& c.val) + (128 : UInt32) =
            (UInt8.ofNat (128 + (c.val.toNat &&& 63))).toUInt32 := by
          simpa using hByteAddDirect 128 c.val 63 (by decide) (by decide) (by
            change 128 + (c.val.toNat &&& 63) < 256
            rw [show (63 : Nat) = 2 ^ 6 - 1 by decide, Nat.and_two_pow_sub_one_eq_mod]; omega)
        have hMod12 : (12 : UInt32) % 32 = 12 := by decide
        have hMod6 : (6 : UInt32) % 32 = 6 := by decide
        rw [hMod12, hMod6, hb0, hb1, hb2, hZeroByte]; rfl
      · have h3u : ¬ c.val < 65536 := h3
        rw [ite_eq_right h3u, ite_eq_right (by decide)]
        simp only [hNat, h1, h2, h3, ↓reduceIte,
          Wasm.wp_const_cons, Wasm.wp_localSet_cons, Wasm.wp_localGet_cons, Wasm.wp_shrU_cons,
          Wasm.wp_and_cons, Wasm.wp_add_cons, Wasm.wp_nil,
          Wasm.Locals.get, Wasm.Locals.set?, List.length_cons, List.length_nil,
          Nat.reduceAdd, Nat.reduceSub, Nat.reduceLT,
          List.getElem?_cons_zero, List.getElem?_cons_succ, List.set_cons_zero, List.set_cons_succ,
          List.take_zero, List.drop_zero, List.nil_append, Wasm.wp_ret_cons,
          FirTalos.Correctness.FunctionBodyPost, hNP, hNR, List.drop_succ_cons,
          List.take_succ_cons, List.cons_append]
        refine ⟨trivial, ?_⟩
        have hShr18 : (c.val >>> 18).toNat = c.val.toNat >>> 18 := hShr c.val 18 (by decide)
        have hShr12 : (c.val >>> 12).toNat = c.val.toNat >>> 12 := hShr c.val 12 (by decide)
        have hShr6 : (c.val >>> 6).toNat = c.val.toNat >>> 6 := hShr c.val 6 (by decide)
        have hb0 : ((7 : UInt32) &&& (c.val >>> 18)) + (240 : UInt32) =
            (UInt8.ofNat (240 + ((c.val.toNat >>> 18) &&& 7))).toUInt32 := by
          simpa [hShr18] using hByteAddDirect 240 (c.val >>> 18) 7 (by decide) (by decide) (by
            rw [hShr18]; change 240 + ((c.val.toNat >>> 18) &&& 7) < 256
            rw [show (7 : Nat) = 2 ^ 3 - 1 by decide, Nat.and_two_pow_sub_one_eq_mod]; omega)
        have hb1 : ((63 : UInt32) &&& (c.val >>> 12)) + (128 : UInt32) =
            (UInt8.ofNat (128 + ((c.val.toNat >>> 12) &&& 63))).toUInt32 := by
          simpa [hShr12] using hByteAddDirect 128 (c.val >>> 12) 63 (by decide) (by decide) (by
            rw [hShr12]; change 128 + ((c.val.toNat >>> 12) &&& 63) < 256
            rw [show (63 : Nat) = 2 ^ 6 - 1 by decide, Nat.and_two_pow_sub_one_eq_mod]; omega)
        have hb2 : ((63 : UInt32) &&& (c.val >>> 6)) + (128 : UInt32) =
            (UInt8.ofNat (128 + ((c.val.toNat >>> 6) &&& 63))).toUInt32 := by
          simpa [hShr6] using hByteAddDirect 128 (c.val >>> 6) 63 (by decide) (by decide) (by
            rw [hShr6]; change 128 + ((c.val.toNat >>> 6) &&& 63) < 256
            rw [show (63 : Nat) = 2 ^ 6 - 1 by decide, Nat.and_two_pow_sub_one_eq_mod]; omega)
        have hb3 : ((63 : UInt32) &&& c.val) + (128 : UInt32) =
            (UInt8.ofNat (128 + (c.val.toNat &&& 63))).toUInt32 := by
          simpa using hByteAddDirect 128 c.val 63 (by decide) (by decide) (by
            change 128 + (c.val.toNat &&& 63) < 256
            rw [show (63 : Nat) = 2 ^ 6 - 1 by decide, Nat.and_two_pow_sub_one_eq_mod]; omega)
        have hMod18 : (18 : UInt32) % 32 = 18 := by decide
        have hMod12 : (12 : UInt32) % 32 = 12 := by decide
        have hMod6 : (6 : UInt32) % 32 = 6 := by decide
        rw [hMod18, hMod12, hMod6, hb0, hb1, hb2, hb3]; rfl

/-- `ResidentString.scaledCountFunction` computes `cnt * w` for `w ∈ {1, 2, 3, 4}` when
`cnt * w < UInt32.size`, without modifying memory. -/
theorem scaledCount_runs {sm : Fir.Wasm.Module} {n : Wasm.Module} {idx oomIdx : Nat}
    {gf : Wasm.Function} {b : Wasm.Store Unit} {cnt w : Nat} {tail : List Wasm.Value}
    (hClosed : n.imports = [])
    (hOomCall : FirTalos.callIndex? sm (.declaration ResidentAllocator.oomTrapName) = some oomIdx)
    (hAdapt : FirTalos.function sm ResidentString.scaledCountFunction = .ok gf)
    (hFound : n.funcs[idx]? = some gf)
    (hW : w = 1 ∨ w = 2 ∨ w = 3 ∨ w = 4)
    (hFit : cnt * w < UInt32.size) :
    Wasm.TerminatesWith {} n idx b
      ([.i32 (UInt32.ofNat w), .i32 (UInt32.ofNat cnt)] ++ tail)
      (fun b' out => b' = b ∧ out = .i32 (UInt32.ofNat (cnt * w)) :: tail) := by
  have hBody : gf.body = [
      .localGet 1, .const 1, .eq, .iff 0 0 [.localGet 0, .ret]
        [.localGet 1, .const 2, .eq, .iff 0 0
          [.localGet 0, .localGet 0, .add, .localSet 2,
           .localGet 2, .localGet 0, .ltU, .iff 0 0 [.call oomIdx] [],
           .localGet 2, .ret]
          [.localGet 1, .const 3, .eq, .iff 0 0
            [.localGet 0, .localGet 0, .add, .localSet 2,
             .localGet 2, .localGet 0, .ltU, .iff 0 0 [.call oomIdx] [],
             .localGet 2, .localGet 0, .add, .localSet 3,
             .localGet 3, .localGet 2, .ltU, .iff 0 0 [.call oomIdx] [],
             .localGet 3, .ret]
            [.localGet 1, .const 4, .eq, .iff 0 0
              [.localGet 0, .localGet 0, .add, .localSet 2,
               .localGet 2, .localGet 0, .ltU, .iff 0 0 [.call oomIdx] [],
               .localGet 2, .localGet 2, .add, .localSet 3,
               .localGet 3, .localGet 2, .ltU, .iff 0 0 [.call oomIdx] [],
               .localGet 3, .ret]
              [.unreachable]]]]] ++
      FirTalos.functionTerminal sm ResidentString.scaledCountFunction :=
    adapted_body_of_map [(ResidentAllocator.oomTrapName, oomIdx)] hAdapt (by simp [hOomCall]) rfl
  have hSig := FirTalos.Correctness.function_preserves_signature hAdapt
  have hNP : gf.numParams = 2 := by simp [Wasm.Function.numParams, hSig.1, ResidentString.scaledCountFunction]
  have hNR : gf.results.length = 1 := by simp [hSig.2.2, ResidentString.scaledCountFunction]
  have hLoc : gf.locals = [.i32, .i32] := by rw [hSig.2.1]; rfl
  refine terminatesWith_of_wp_closed hClosed hFound ?_
  rw [hBody]
  have hInitEq : gf.toLocals ((([Wasm.Value.i32 (UInt32.ofNat w), .i32 (UInt32.ofNat cnt)] ++ tail) : List Wasm.Value).take gf.numParams).reverse =
      { params := [.i32 (UInt32.ofNat cnt), .i32 (UInt32.ofNat w)],
        locals := [.i32 0, .i32 0], values := [] } := by
    simp [Wasm.Function.toLocals, hNP, hLoc, Wasm.ValueType.zero]
  rw [hInitEq]
  have hU32 : UInt32.size = 4294967296 := rfl
  rcases hW with rfl | rfl | rfl | rfl
  · simp only [List.cons_append, Wasm.wp_localGet_cons, Wasm.wp_const_cons, Wasm.wp_eq_cons,
      Wasm.Locals.get, List.length_cons, List.length_nil, show 1 < 2 by decide, ↓reduceIte,
      List.getElem?_cons_zero, List.getElem?_cons_succ]
    apply Wasm.wp_iff_cons rfl; rw [ite_eq_left (by decide)]
    simp only [Wasm.wp_localGet_cons, Wasm.Locals.get, List.length_cons, List.length_nil,
      show 0 < 2 by decide, ↓reduceIte, List.getElem?_cons_zero, Wasm.wp_ret_cons,
      FirTalos.Correctness.FunctionBodyPost, hNP, hNR, List.drop_succ_cons, List.drop_zero,
      List.take_succ_cons, List.take_zero, List.cons_append, List.nil_append, Nat.mul_one]
    exact ⟨trivial, trivial⟩
  · have hAdd : UInt32.ofNat cnt + UInt32.ofNat cnt = UInt32.ofNat (cnt * 2) := by
      apply UInt32.toNat_inj.mp
      rw [UInt32.toNat_add, UInt32.toNat_ofNat_of_lt' (by omega),
        UInt32.toNat_ofNat_of_lt' (by omega), Nat.mod_eq_of_lt (by omega)]; omega
    have hNoOv : ¬ (UInt32.ofNat (cnt * 2) < UInt32.ofNat cnt) := by
      change ¬ (UInt32.ofNat (cnt * 2)).toNat < (UInt32.ofNat cnt).toNat
      rw [UInt32.toNat_ofNat_of_lt' (by omega), UInt32.toNat_ofNat_of_lt' (by omega)]; omega
    simp only [List.cons_append, Wasm.wp_localGet_cons, Wasm.wp_const_cons, Wasm.wp_eq_cons,
      Wasm.Locals.get, List.length_cons, List.length_nil, show 1 < 2 by decide, ↓reduceIte,
      List.getElem?_cons_zero, List.getElem?_cons_succ]
    apply Wasm.wp_iff_cons rfl; rw [ite_eq_right (by decide)]
    simp only [Wasm.wp_localGet_cons, Wasm.wp_const_cons, Wasm.wp_eq_cons, Wasm.Locals.get,
      List.length_cons, List.length_nil, show 1 < 2 by decide, ↓reduceIte,
      List.getElem?_cons_succ, List.getElem?_cons_zero]
    apply Wasm.wp_iff_cons rfl; rw [ite_eq_left (by decide)]
    simp only [Wasm.wp_localGet_cons, Wasm.wp_add_cons, Wasm.wp_localSet_cons, Wasm.wp_ltU_cons,
      Wasm.Locals.get, Wasm.Locals.set?, List.length_cons, List.length_nil,
      Nat.reduceAdd, Nat.reduceSub, Nat.reduceLT, ↓reduceIte,
      List.getElem?_cons_zero, List.set_cons_zero, hAdd, hNoOv]
    apply Wasm.wp_iff_cons rfl; rw [ite_eq_right (by decide)]
    simp only [Wasm.wp_nil, List.take_zero, List.drop_zero, List.nil_append,
      Wasm.wp_localGet_cons, Wasm.Locals.get, List.length_cons, List.length_nil,
      Nat.reduceAdd, Nat.reduceSub, Nat.reduceLT, ↓reduceIte, List.getElem?_cons_zero,
      Wasm.wp_ret_cons, FirTalos.Correctness.FunctionBodyPost, hNP, hNR, List.drop_succ_cons,
      List.take_succ_cons, List.cons_append]
    exact ⟨trivial, trivial⟩
  · have hAdd2 : UInt32.ofNat cnt + UInt32.ofNat cnt = UInt32.ofNat (cnt * 2) := by
      apply UInt32.toNat_inj.mp
      rw [UInt32.toNat_add, UInt32.toNat_ofNat_of_lt' (by omega),
        UInt32.toNat_ofNat_of_lt' (by omega), Nat.mod_eq_of_lt (by omega)]; omega
    have hAdd3 : UInt32.ofNat cnt + UInt32.ofNat (cnt * 2) = UInt32.ofNat (cnt * 3) := by
      apply UInt32.toNat_inj.mp
      rw [UInt32.toNat_add, UInt32.toNat_ofNat_of_lt' (by omega),
        UInt32.toNat_ofNat_of_lt' (by omega), UInt32.toNat_ofNat_of_lt' (by omega),
        Nat.mod_eq_of_lt (by omega)]; omega
    have hNoOv1 : ¬ (UInt32.ofNat (cnt * 2) < UInt32.ofNat cnt) := by
      change ¬ (UInt32.ofNat (cnt * 2)).toNat < (UInt32.ofNat cnt).toNat
      rw [UInt32.toNat_ofNat_of_lt' (by omega), UInt32.toNat_ofNat_of_lt' (by omega)]; omega
    have hNoOv2 : ¬ (UInt32.ofNat (cnt * 3) < UInt32.ofNat (cnt * 2)) := by
      change ¬ (UInt32.ofNat (cnt * 3)).toNat < (UInt32.ofNat (cnt * 2)).toNat
      rw [UInt32.toNat_ofNat_of_lt' (by omega), UInt32.toNat_ofNat_of_lt' (by omega)]; omega
    simp only [List.cons_append, Wasm.wp_localGet_cons, Wasm.wp_const_cons, Wasm.wp_eq_cons,
      Wasm.Locals.get, List.length_cons, List.length_nil, show 1 < 2 by decide, ↓reduceIte,
      List.getElem?_cons_zero, List.getElem?_cons_succ]
    apply Wasm.wp_iff_cons rfl; rw [ite_eq_right (by decide)]
    simp only [Wasm.wp_localGet_cons, Wasm.wp_const_cons, Wasm.wp_eq_cons, Wasm.Locals.get,
      List.length_cons, List.length_nil, show 1 < 2 by decide, ↓reduceIte,
      List.getElem?_cons_succ, List.getElem?_cons_zero]
    apply Wasm.wp_iff_cons rfl; rw [ite_eq_right (by decide)]
    simp only [Wasm.wp_localGet_cons, Wasm.wp_const_cons, Wasm.wp_eq_cons, Wasm.Locals.get,
      List.length_cons, List.length_nil, show 1 < 2 by decide, ↓reduceIte,
      List.getElem?_cons_succ, List.getElem?_cons_zero]
    apply Wasm.wp_iff_cons rfl; rw [ite_eq_left (by decide)]
    simp only [Wasm.wp_localGet_cons, Wasm.wp_add_cons, Wasm.wp_localSet_cons, Wasm.wp_ltU_cons,
      Wasm.Locals.get, Wasm.Locals.set?, List.length_cons, List.length_nil,
      Nat.reduceAdd, Nat.reduceSub, Nat.reduceLT, ↓reduceIte,
      List.getElem?_cons_zero, List.set_cons_zero, hAdd2, hNoOv1]
    apply Wasm.wp_iff_cons rfl; rw [ite_eq_right (by decide)]
    simp only [Wasm.wp_nil, List.take_zero, List.drop_zero, List.nil_append,
      Wasm.wp_localGet_cons, Wasm.wp_add_cons, Wasm.wp_localSet_cons, Wasm.wp_ltU_cons,
      Wasm.Locals.get, Wasm.Locals.set?, List.length_cons, List.length_nil,
      Nat.reduceAdd, Nat.reduceSub, Nat.reduceLT, ↓reduceIte,
      List.getElem?_cons_zero, List.getElem?_cons_succ, List.set_cons_zero, List.set_cons_succ,
      hAdd3, hNoOv2]
    apply Wasm.wp_iff_cons rfl; rw [ite_eq_right (by decide)]
    simp only [Wasm.wp_nil, List.take_zero, List.drop_zero, List.nil_append,
      Wasm.wp_localGet_cons, Wasm.Locals.get, List.length_cons, List.length_nil,
      Nat.reduceAdd, Nat.reduceSub, Nat.reduceLT, ↓reduceIte, List.getElem?_cons_zero, List.getElem?_cons_succ,
      Wasm.wp_ret_cons, FirTalos.Correctness.FunctionBodyPost, hNP, hNR, List.drop_succ_cons,
      List.take_succ_cons, List.cons_append]
    exact ⟨trivial, trivial⟩
  · have hAdd2 : UInt32.ofNat cnt + UInt32.ofNat cnt = UInt32.ofNat (cnt * 2) := by
      apply UInt32.toNat_inj.mp
      rw [UInt32.toNat_add, UInt32.toNat_ofNat_of_lt' (by omega),
        UInt32.toNat_ofNat_of_lt' (by omega), Nat.mod_eq_of_lt (by omega)]; omega
    have hAdd4 : UInt32.ofNat (cnt * 2) + UInt32.ofNat (cnt * 2) = UInt32.ofNat (cnt * 4) := by
      apply UInt32.toNat_inj.mp
      rw [UInt32.toNat_add, UInt32.toNat_ofNat_of_lt' (by omega),
        UInt32.toNat_ofNat_of_lt' (by omega), Nat.mod_eq_of_lt (by omega)]; omega
    have hNoOv1 : ¬ (UInt32.ofNat (cnt * 2) < UInt32.ofNat cnt) := by
      change ¬ (UInt32.ofNat (cnt * 2)).toNat < (UInt32.ofNat cnt).toNat
      rw [UInt32.toNat_ofNat_of_lt' (by omega), UInt32.toNat_ofNat_of_lt' (by omega)]; omega
    have hNoOv2 : ¬ (UInt32.ofNat (cnt * 4) < UInt32.ofNat (cnt * 2)) := by
      change ¬ (UInt32.ofNat (cnt * 4)).toNat < (UInt32.ofNat (cnt * 2)).toNat
      rw [UInt32.toNat_ofNat_of_lt' (by omega), UInt32.toNat_ofNat_of_lt' (by omega)]; omega
    simp only [List.cons_append, Wasm.wp_localGet_cons, Wasm.wp_const_cons, Wasm.wp_eq_cons,
      Wasm.Locals.get, List.length_cons, List.length_nil, show 1 < 2 by decide, ↓reduceIte,
      List.getElem?_cons_zero, List.getElem?_cons_succ]
    apply Wasm.wp_iff_cons rfl; rw [ite_eq_right (by decide)]
    simp only [Wasm.wp_localGet_cons, Wasm.wp_const_cons, Wasm.wp_eq_cons, Wasm.Locals.get,
      List.length_cons, List.length_nil, show 1 < 2 by decide, ↓reduceIte,
      List.getElem?_cons_succ, List.getElem?_cons_zero]
    apply Wasm.wp_iff_cons rfl; rw [ite_eq_right (by decide)]
    simp only [Wasm.wp_localGet_cons, Wasm.wp_const_cons, Wasm.wp_eq_cons, Wasm.Locals.get,
      List.length_cons, List.length_nil, show 1 < 2 by decide, ↓reduceIte,
      List.getElem?_cons_succ, List.getElem?_cons_zero]
    apply Wasm.wp_iff_cons rfl; rw [ite_eq_right (by decide)]
    simp only [Wasm.wp_localGet_cons, Wasm.wp_const_cons, Wasm.wp_eq_cons, Wasm.Locals.get,
      List.length_cons, List.length_nil, show 1 < 2 by decide, ↓reduceIte,
      List.getElem?_cons_succ, List.getElem?_cons_zero]
    apply Wasm.wp_iff_cons rfl; rw [ite_eq_left (by decide)]
    simp only [Wasm.wp_localGet_cons, Wasm.wp_add_cons, Wasm.wp_localSet_cons, Wasm.wp_ltU_cons,
      Wasm.Locals.get, Wasm.Locals.set?, List.length_cons, List.length_nil,
      Nat.reduceAdd, Nat.reduceSub, Nat.reduceLT, ↓reduceIte,
      List.getElem?_cons_zero, List.set_cons_zero, hAdd2, hNoOv1]
    apply Wasm.wp_iff_cons rfl; rw [ite_eq_right (by decide)]
    simp only [Wasm.wp_nil, List.take_zero, List.drop_zero, List.nil_append,
      Wasm.wp_localGet_cons, Wasm.wp_add_cons, Wasm.wp_localSet_cons, Wasm.wp_ltU_cons,
      Wasm.Locals.get, Wasm.Locals.set?, List.length_cons, List.length_nil,
      Nat.reduceAdd, Nat.reduceSub, Nat.reduceLT, ↓reduceIte,
      List.getElem?_cons_zero, List.getElem?_cons_succ, List.set_cons_zero, List.set_cons_succ,
      hAdd4, hNoOv2]
    apply Wasm.wp_iff_cons rfl; rw [ite_eq_right (by decide)]
    simp only [Wasm.wp_nil, List.take_zero, List.drop_zero, List.nil_append,
      Wasm.wp_localGet_cons, Wasm.Locals.get, List.length_cons, List.length_nil,
      Nat.reduceAdd, Nat.reduceSub, Nat.reduceLT, ↓reduceIte, List.getElem?_cons_zero, List.getElem?_cons_succ,
      Wasm.wp_ret_cons, FirTalos.Correctness.FunctionBodyPost, hNP, hNR, List.drop_succ_cons,
      List.take_succ_cons, List.cons_append]
    exact ⟨trivial, trivial⟩

/-- Write `cnt` repetitions of the `w`-byte sequence `(b0, b1, b2, b3)` starting at `dst`. -/
def fillCodePointMem (mem : Wasm.Mem) (dst : UInt32) (w : Nat)
    (b0 b1 b2 b3 : UInt8) : Nat → Wasm.Mem
  | 0 => mem
  | k + 1 =>
      let prev := fillCodePointMem mem dst w b0 b1 b2 b3 k
      let base := dst + UInt32.ofNat (k * w)
      let m0 := prev.write8 base b0
      let m1 := if 1 < w then m0.write8 (base + 1) b1 else m0
      let m2 := if 2 < w then m1.write8 (base + 2) b2 else m1
      if 3 < w then m2.write8 (base + 3) b3 else m2

theorem fillCodePointMem_pages (mem : Wasm.Mem) (dst : UInt32) (w : Nat)
    (b0 b1 b2 b3 : UInt8) (cnt : Nat) :
    (fillCodePointMem mem dst w b0 b1 b2 b3 cnt).pages = mem.pages := by
  induction cnt with
  | zero => rfl
  | succ k ih =>
    unfold fillCodePointMem
    split <;> split <;> split <;> exact ih

theorem fillCodePointMem_outside (mem : Wasm.Mem) {dst : UInt32} {w cnt x : Nat}
    {b0 b1 b2 b3 : UInt8}
    (hW : 1 ≤ w ∧ w ≤ 4)
    (hFit : dst.toNat + cnt * w ≤ UInt32.size)
    (hOut : x < dst.toNat ∨ dst.toNat + cnt * w ≤ x) :
    (fillCodePointMem mem dst w b0 b1 b2 b3 cnt).bytes x = mem.bytes x := by
  have hU32 : UInt32.size = 4294967296 := rfl
  induction cnt with
  | zero => rfl
  | succ k ih =>
    unfold fillCodePointMem
    have hKw : (k + 1) * w = k * w + w := Nat.succ_mul k w
    have hBase : (dst + UInt32.ofNat (k * w)).toNat = dst.toNat + k * w := by
      rw [UInt32.toNat_add, UInt32.toNat_ofNat_of_lt' (by omega), Nat.mod_eq_of_lt (by omega)]
    have hNe : ∀ j, j < w → x ≠ dst.toNat + k * w + j := fun j hj => by
      rcases hOut with h | h <;> omega
    have hW3 : ∀ m : Wasm.Mem, (if 3 < w then m.write8 (dst + UInt32.ofNat (k * w) + 3) b3 else m).bytes x = m.bytes x := fun m => by
      by_cases h3 : 3 < w
      · have hB3 : (dst + UInt32.ofNat (k * w) + 3).toNat = dst.toNat + k * w + 3 := by
          rw [UInt32.toNat_add, hBase, show (3 : UInt32).toNat = 3 by decide, Nat.mod_eq_of_lt (by omega)]
        rw [ite_eq_left h3, mem_write8_bytes_eq, ite_eq_right (by rw [hB3]; exact hNe 3 h3)]
      · rw [ite_eq_right h3]
    have hW2 : ∀ m : Wasm.Mem, (if 2 < w then m.write8 (dst + UInt32.ofNat (k * w) + 2) b2 else m).bytes x = m.bytes x := fun m => by
      by_cases h2 : 2 < w
      · have hB2 : (dst + UInt32.ofNat (k * w) + 2).toNat = dst.toNat + k * w + 2 := by
          rw [UInt32.toNat_add, hBase, show (2 : UInt32).toNat = 2 by decide, Nat.mod_eq_of_lt (by omega)]
        rw [ite_eq_left h2, mem_write8_bytes_eq, ite_eq_right (by rw [hB2]; exact hNe 2 h2)]
      · rw [ite_eq_right h2]
    have hW1 : ∀ m : Wasm.Mem, (if 1 < w then m.write8 (dst + UInt32.ofNat (k * w) + 1) b1 else m).bytes x = m.bytes x := fun m => by
      by_cases h1 : 1 < w
      · have hB1 : (dst + UInt32.ofNat (k * w) + 1).toNat = dst.toNat + k * w + 1 := by
          rw [UInt32.toNat_add, hBase, show (1 : UInt32).toNat = 1 by decide, Nat.mod_eq_of_lt (by omega)]
        rw [ite_eq_left h1, mem_write8_bytes_eq, ite_eq_right (by rw [hB1]; exact hNe 1 h1)]
      · rw [ite_eq_right h1]
    rw [hW3, hW2, hW1, mem_write8_bytes_eq, ite_eq_right (by rw [hBase]; simpa using hNe 0 (by omega))]
    have hOut' : x < dst.toNat ∨ dst.toNat + k * w ≤ x := by
      rcases hOut with h | h
      · exact .inl h
      · rw [hKw] at h; exact .inr (by omega)
    exact ih (by omega) hOut'

/-- A code point fill preserves byte reads outside its destination interval. -/
theorem fillCodePointMem_read8_outside (mem : Wasm.Mem)
    {dst i : UInt32} {w cnt : Nat} {b0 b1 b2 b3 : UInt8}
    (hW : 1 ≤ w ∧ w ≤ 4)
    (fillFits : dst.toNat + cnt * w ≤ UInt32.size)
    (outside : i.toNat < dst.toNat ∨ dst.toNat + cnt * w ≤ i.toNat) :
    (fillCodePointMem mem dst w b0 b1 b2 b3 cnt).read8 i = mem.read8 i := by
  unfold Wasm.Mem.read8
  rw [fillCodePointMem_outside _ hW fillFits outside]

/-- Filling live String payload bytes leaves the already cleared allocation tail zero. -/
theorem fillCodePointMem_preserves_zeroTail (mem : Wasm.Mem)
    {address cursor endOffset dst i : UInt32} {w cnt : Nat}
    {b0 b1 b2 b3 : UInt8}
    (hW : 1 ≤ w ∧ w ≤ 4)
    (fillFits : dst.toNat + cnt * w ≤ UInt32.size)
    (fillEndsBeforeTail : dst.toNat + cnt * w ≤ address.toNat + cursor.toNat)
    (insideTail : address.toNat + cursor.toNat ≤ i.toNat ∧
      i.toNat < address.toNat + endOffset.toNat) :
    (fillCodePointMem (FirTalos.Binary.ContainerTail.zeroTailFill
      mem address cursor endOffset) dst w b0 b1 b2 b3 cnt).read8 i = 0 := by
  rw [fillCodePointMem_read8_outside _ hW fillFits (Or.inr (by omega))]
  exact FirTalos.Binary.ContainerTail.zeroTailFill_byte mem address cursor endOffset i insideTail

theorem fillCodePointMem_inside (mem : Wasm.Mem) {dst : UInt32} {w cnt q r : Nat}
    {b0 b1 b2 b3 : UInt8}
    (hW : 1 ≤ w ∧ w ≤ 4)
    (hFit : dst.toNat + cnt * w < UInt32.size)
    (hq : q < cnt) (hr : r < w) :
    (fillCodePointMem mem dst w b0 b1 b2 b3 cnt).bytes (dst.toNat + q * w + r) =
      match r with | 0 => b0 | 1 => b1 | 2 => b2 | _ => b3 := by
  have hU32 : UInt32.size = 4294967296 := rfl
  induction cnt with
  | zero => omega
  | succ k ih =>
    unfold fillCodePointMem
    have hKw : (k + 1) * w = k * w + w := Nat.succ_mul k w
    have hBase : (dst + UInt32.ofNat (k * w)).toNat = dst.toNat + k * w := by
      rw [UInt32.toNat_add, UInt32.toNat_ofNat_of_lt' (by omega), Nat.mod_eq_of_lt (by omega)]
    have hW3 : ∀ (m : Wasm.Mem) (x : Nat), x ≠ dst.toNat + k * w + 3 →
        (if 3 < w then m.write8 (dst + UInt32.ofNat (k * w) + 3) b3 else m).bytes x = m.bytes x := fun m x hx => by
      by_cases h3 : 3 < w
      · have hB3 : (dst + UInt32.ofNat (k * w) + 3).toNat = dst.toNat + k * w + 3 := by
          rw [UInt32.toNat_add, hBase, show (3 : UInt32).toNat = 3 by decide, Nat.mod_eq_of_lt (by omega)]
        rw [ite_eq_left h3, mem_write8_bytes_eq, ite_eq_right (by rw [hB3]; exact hx)]
      · rw [ite_eq_right h3]
    have hW2 : ∀ (m : Wasm.Mem) (x : Nat), x ≠ dst.toNat + k * w + 2 →
        (if 2 < w then m.write8 (dst + UInt32.ofNat (k * w) + 2) b2 else m).bytes x = m.bytes x := fun m x hx => by
      by_cases h2 : 2 < w
      · have hB2 : (dst + UInt32.ofNat (k * w) + 2).toNat = dst.toNat + k * w + 2 := by
          rw [UInt32.toNat_add, hBase, show (2 : UInt32).toNat = 2 by decide, Nat.mod_eq_of_lt (by omega)]
        rw [ite_eq_left h2, mem_write8_bytes_eq, ite_eq_right (by rw [hB2]; exact hx)]
      · rw [ite_eq_right h2]
    have hW1 : ∀ (m : Wasm.Mem) (x : Nat), x ≠ dst.toNat + k * w + 1 →
        (if 1 < w then m.write8 (dst + UInt32.ofNat (k * w) + 1) b1 else m).bytes x = m.bytes x := fun m x hx => by
      by_cases h1 : 1 < w
      · have hB1 : (dst + UInt32.ofNat (k * w) + 1).toNat = dst.toNat + k * w + 1 := by
          rw [UInt32.toNat_add, hBase, show (1 : UInt32).toNat = 1 by decide, Nat.mod_eq_of_lt (by omega)]
        rw [ite_eq_left h1, mem_write8_bytes_eq, ite_eq_right (by rw [hB1]; exact hx)]
      · rw [ite_eq_right h1]
    by_cases hEq : q = k
    · subst hEq
      rcases (show r = 0 ∨ r = 1 ∨ r = 2 ∨ r = 3 by omega) with rfl | rfl | rfl | rfl
      · rw [hW3 _ _ (by omega), hW2 _ _ (by omega), hW1 _ _ (by omega),
          mem_write8_bytes_eq, ite_eq_left (by rw [hBase]; omega)]; rfl
      · have hB1 : (dst + UInt32.ofNat (q * w) + 1).toNat = dst.toNat + q * w + 1 := by
          rw [UInt32.toNat_add, hBase, show (1 : UInt32).toNat = 1 by decide, Nat.mod_eq_of_lt (by omega)]
        rw [hW3 _ _ (by omega), hW2 _ _ (by omega), ite_eq_left (by omega),
          mem_write8_bytes_eq, ite_eq_left (by rw [hB1])]; rfl
      · have hB2 : (dst + UInt32.ofNat (q * w) + 2).toNat = dst.toNat + q * w + 2 := by
          rw [UInt32.toNat_add, hBase, show (2 : UInt32).toNat = 2 by decide, Nat.mod_eq_of_lt (by omega)]
        rw [hW3 _ _ (by omega), ite_eq_left (by omega),
          mem_write8_bytes_eq, ite_eq_left (by rw [hB2])]; rfl
      · have hB3 : (dst + UInt32.ofNat (q * w) + 3).toNat = dst.toNat + q * w + 3 := by
          rw [UInt32.toNat_add, hBase, show (3 : UInt32).toNat = 3 by decide, Nat.mod_eq_of_lt (by omega)]
        rw [ite_eq_left (by omega), mem_write8_bytes_eq, ite_eq_left (by rw [hB3])]; rfl
    · have hQLt : q < k := by omega
      have hMulLe : (q + 1) * w ≤ k * w := Nat.mul_le_mul_right w (by omega)
      have hQwLt : q * w + r < k * w := by rw [Nat.succ_mul] at hMulLe; omega
      rw [hW3 _ _ (by omega), hW2 _ _ (by omega), hW1 _ _ (by omega),
        mem_write8_bytes_eq, ite_eq_right (by rw [hBase]; omega)]
      exact ih (by omega) hQLt

/-- `ResidentString.fillCodePointFunction` writes `cnt` copies of the `w`-byte UTF-8 encoding
`(b0, b1, b2, b3)` starting at `dst`, returning `tail` with `mem' = fillCodePointMem ...`. -/
theorem fillCodePoint_runs {sm : Fir.Wasm.Module} {n : Wasm.Module} {idx : Nat}
    {gf : Wasm.Function} {b : Wasm.Store Unit} {dst : UInt32} {w cnt : Nat}
    {b0 b1 b2 b3 : UInt8} {tail : List Wasm.Value}
    (hClosed : n.imports = [])
    (hAdapt : FirTalos.function sm ResidentString.fillCodePointFunction = .ok gf)
    (hFound : n.funcs[idx]? = some gf)
    (hW : 1 ≤ w ∧ w ≤ 4)
    (hCntLt : cnt < UInt32.size)
    (hFit : dst.toNat + cnt * w ≤ b.mem.pages * wasmPageBytes)
    (hU32Fit : dst.toNat + cnt * w ≤ UInt32.size) :
    Wasm.TerminatesWith {} n idx b
      ([.i32 (UInt32.ofNat cnt), .i32 b3.toUInt32, .i32 b2.toUInt32,
        .i32 b1.toUInt32, .i32 b0.toUInt32, .i32 (UInt32.ofNat w), .i32 dst] ++ tail)
      (fun b' out =>
        b' = { b with mem := fillCodePointMem b.mem dst w b0 b1 b2 b3 cnt } ∧
        out = tail) := by
  have hBody : gf.body = [
      .loop 0 0 [
        .localGet 6, .const 0, .eq, .iff 0 0 [.ret] [],
        .localGet 0, .localGet 2, .store8 0,
        .const 1, .localGet 1, .ltU, .iff 0 0 [.localGet 0, .localGet 3, .store8 1] [],
        .const 2, .localGet 1, .ltU, .iff 0 0 [.localGet 0, .localGet 4, .store8 2] [],
        .const 3, .localGet 1, .ltU, .iff 0 0 [.localGet 0, .localGet 5, .store8 3] [],
        .localGet 0, .localGet 1, .add, .localSet 0,
        .localGet 6, .const 1, .sub, .localSet 6,
        .br 0]] ++
      FirTalos.functionTerminal sm ResidentString.fillCodePointFunction :=
    adapted_body_of_map [] hAdapt (by simp) rfl
  have hSig := FirTalos.Correctness.function_preserves_signature hAdapt
  have hNP : gf.numParams = 7 := by simp [Wasm.Function.numParams, hSig.1, ResidentString.fillCodePointFunction]
  have hNR : gf.results.length = 0 := by simp [hSig.2.2, ResidentString.fillCodePointFunction]
  have hLoc : gf.locals = [] := by simp [hSig.2.1, ResidentString.fillCodePointFunction]
  refine terminatesWith_of_wp_closed hClosed hFound ?_
  rw [hBody]
  have hInitEq : gf.toLocals
      ((([Wasm.Value.i32 (UInt32.ofNat cnt), .i32 b3.toUInt32, .i32 b2.toUInt32,
        .i32 b1.toUInt32, .i32 b0.toUInt32, .i32 (UInt32.ofNat w), .i32 dst] ++ tail) : List Wasm.Value).take gf.numParams).reverse =
      { params := [.i32 dst, .i32 (UInt32.ofNat w), .i32 b0.toUInt32,
          .i32 b1.toUInt32, .i32 b2.toUInt32, .i32 b3.toUInt32, .i32 (UInt32.ofNat cnt)],
        locals := [], values := [] } := by
    simp [Wasm.Function.toLocals, hNP, hLoc]
  rw [hInitEq]
  have hU32 : UInt32.size = 4294967296 := rfl
  have hByteRt : ∀ x : UInt8, x.toUInt32.toUInt8 = x := fun x => by
    apply UInt8.toNat_inj.mp; simp
  let Inv : Wasm.AssertionF Unit := fun st s =>
    ∃ k, k ≤ cnt ∧
      st = { b with mem := fillCodePointMem b.mem dst w b0 b1 b2 b3 k } ∧
      s = { params := [.i32 (dst + UInt32.ofNat (k * w)), .i32 (UInt32.ofNat w),
              .i32 b0.toUInt32, .i32 b1.toUInt32, .i32 b2.toUInt32, .i32 b3.toUInt32,
              .i32 (UInt32.ofNat (cnt - k))],
            locals := [], values := [] }
  let μ : Wasm.Store Unit → Wasm.Locals → Nat := fun _ s =>
    match s.params with
    | [_, _, _, _, _, _, .i32 rem] => rem.toNat
    | _ => 0
  refine Wasm.wp_loop_cons Inv μ ⟨0, Nat.zero_le _, rfl, by simp⟩ ?_
  rintro st s ⟨k, hkLe, rfl, rfl⟩
  simp only [Wasm.wp_localGet_cons, Wasm.Locals.get, List.length_cons, List.length_nil,
    show 6 < 7 by decide, ↓reduceIte, List.getElem?_cons_succ, List.getElem?_cons_zero,
    Wasm.wp_const_cons, Wasm.wp_eq_cons]
  apply Wasm.wp_iff_cons rfl
  by_cases hDone : k = cnt
  · subst hDone
    rw [Nat.sub_self, ite_eq_left (by decide)]
    simp only [Wasm.wp_ret_cons, FirTalos.Correctness.FunctionBodyPost, hNP, hNR,
      List.cons_append, List.drop_succ_cons, List.drop_zero, List.take_zero, List.nil_append]
    exact ⟨trivial, trivial⟩
  · have hRemPos : 0 < cnt - k := by omega
    have hKwLe : (k + 1) * w ≤ cnt * w := Nat.mul_le_mul_right w (by omega)
    have hKw : (k + 1) * w = k * w + w := Nat.succ_mul k w
    have hRemNe : UInt32.ofNat (cnt - k) ≠ 0 := by
      intro h0
      have := congrArg UInt32.toNat h0
      rw [UInt32.toNat_ofNat_of_lt' (by omega), show (0 : UInt32).toNat = 0 from rfl] at this
      omega
    rw [ite_eq_right (by simp [hRemNe])]
    rw [Wasm.wp_nil]; dsimp only
    set base := dst + UInt32.ofNat (k * w)
    have hBaseNat : base.toNat = dst.toNat + k * w := by
      rw [UInt32.toNat_add, UInt32.toNat_ofNat_of_lt' (by omega), Nat.mod_eq_of_lt (by omega)]
    set prev := fillCodePointMem b.mem dst w b0 b1 b2 b3 k
    have hPrevPg : prev.pages = b.mem.pages := fillCodePointMem_pages b.mem dst w b0 b1 b2 b3 k
    have hIn0 : ¬ (base.toNat + (0 : UInt32).toNat + 1 > prev.pages * 65536) := by
      rw [hPrevPg, hBaseNat]; unfold wasmPageBytes at hFit; simp; omega
    simp only [List.take_zero, List.drop_zero, List.nil_append,
      Wasm.wp_localGet_cons, Wasm.Locals.get, List.length_cons, List.length_nil,
      show 0 < 7 by decide, show 1 < 7 by decide, show 2 < 7 by decide, ↓reduceIte,
      List.getElem?_cons_zero, List.getElem?_cons_succ, Wasm.wp_store8_cons,
      ite_eq_right hIn0, UInt32.add_zero, hByteRt, Wasm.wp_const_cons, Wasm.wp_ltU_cons]
    set m0 := prev.write8 base b0
    set m1 := if 1 < w then m0.write8 (base + 1) b1 else m0
    set m2 := if 2 < w then m1.write8 (base + 2) b2 else m1
    set m3 := if 3 < w then m2.write8 (base + 3) b3 else m2
    have hPg0 : m0.pages = b.mem.pages := hPrevPg
    have hPg1 : m1.pages = b.mem.pages := by dsimp only [m1]; split <;> exact hPg0
    have hPg2 : m2.pages = b.mem.pages := by dsimp only [m2]; split <;> exact hPg1
    have hLtIff : ∀ j, j < 4 → ((UInt32.ofNat j < UInt32.ofNat w) ↔ j < w) := fun j hj => by
      change (UInt32.ofNat j).toNat < (UInt32.ofNat w).toNat ↔ j < w
      rw [UInt32.toNat_ofNat_of_lt' (by omega), UInt32.toNat_ofNat_of_lt' (by omega)]
    -- Step j = 1
    have hKwLe : k * w + w ≤ cnt * w := by
      have h1 : (k + 1) * w ≤ cnt * w := Nat.mul_le_mul_right w (by omega)
      rw [Nat.add_mul, Nat.one_mul] at h1; exact h1
    have hFit' : dst.toNat + k * w + w ≤ b.mem.pages * 65536 := by
      unfold wasmPageBytes at hFit; omega
    let cont1 : Wasm.Program :=
      .const 2 :: .localGet 1 :: .ltU :: .iff 0 0 [.localGet 0, .localGet 4, .store8 2] [] ::
      .const 3 :: .localGet 1 :: .ltU :: .iff 0 0 [.localGet 0, .localGet 5, .store8 3] [] ::
      .localGet 0 :: .localGet 1 :: .add :: .localSet 0 ::
      .localGet 6 :: .const 1 :: .sub :: .localSet 6 :: [.br 0]
    have hStep1 : ∀ Q', Wasm.wp n cont1 Q'
        { b with mem := m1 }
        { params := [.i32 base, .i32 (UInt32.ofNat w), .i32 b0.toUInt32, .i32 b1.toUInt32,
            .i32 b2.toUInt32, .i32 b3.toUInt32, .i32 (UInt32.ofNat (cnt - k))],
          locals := [], values := [] } {} →
        Wasm.wp n (.iff 0 0 [.localGet 0, .localGet 3, .store8 1] [] :: cont1) Q'
          { b with mem := m0 }
          { params := [.i32 base, .i32 (UInt32.ofNat w), .i32 b0.toUInt32, .i32 b1.toUInt32,
              .i32 b2.toUInt32, .i32 b3.toUInt32, .i32 (UInt32.ofNat (cnt - k))],
            locals := [], values := [.i32 (if (1 : UInt32) < UInt32.ofNat w then 1 else 0)] } {} := by
      intro Q' hCont1
      apply Wasm.wp_iff_cons rfl
      have hLt1 : ((1 : UInt32) < UInt32.ofNat w) ↔ 1 < w := hLtIff 1 (by omega)
      by_cases h1 : 1 < w
      · rw [ite_eq_left (hLt1.mpr h1), ite_eq_left (by decide)]
        have hIn1 : ¬ (base.toNat + (1 : UInt32).toNat + 1 > m0.pages * 65536) := by
          rw [hPg0, hBaseNat, show (1 : UInt32).toNat = 1 by decide]
          exact Nat.not_lt.mpr (Nat.le_trans (Nat.add_le_add_left (Nat.succ_le_of_lt h1) _) hFit')
        simp only [Wasm.wp_localGet_cons, Wasm.Locals.get, List.length_cons, List.length_nil,
          show 0 < 7 by decide, show 3 < 7 by decide, ↓reduceIte, List.getElem?_cons_zero,
          List.getElem?_cons_succ, Wasm.wp_store8_cons, ite_eq_right hIn1, hByteRt,
          Wasm.wp_nil, List.take_zero, List.drop_zero, List.nil_append]
        dsimp only [m1] at hCont1; rw [ite_eq_left h1] at hCont1; exact hCont1
      · rw [ite_eq_right (mt hLt1.mp h1), ite_eq_right (by decide)]
        simp only [Wasm.wp_nil, List.take_zero, List.drop_zero, List.nil_append]
        dsimp only [m1] at hCont1; rw [ite_eq_right h1] at hCont1; exact hCont1
    refine hStep1 _ ?_
    dsimp only [cont1]
    simp only [Wasm.wp_const_cons, Wasm.wp_localGet_cons, Wasm.Locals.get, List.length_cons,
      List.length_nil, show 1 < 7 by decide, ↓reduceIte, List.getElem?_cons_succ,
      List.getElem?_cons_zero, Wasm.wp_ltU_cons]
    let cont2 : Wasm.Program :=
      .const 3 :: .localGet 1 :: .ltU :: .iff 0 0 [.localGet 0, .localGet 5, .store8 3] [] ::
      .localGet 0 :: .localGet 1 :: .add :: .localSet 0 ::
      .localGet 6 :: .const 1 :: .sub :: .localSet 6 :: [.br 0]
    have hStep2 : ∀ Q', Wasm.wp n cont2 Q'
        { b with mem := m2 }
        { params := [.i32 base, .i32 (UInt32.ofNat w), .i32 b0.toUInt32, .i32 b1.toUInt32,
            .i32 b2.toUInt32, .i32 b3.toUInt32, .i32 (UInt32.ofNat (cnt - k))],
          locals := [], values := [] } {} →
        Wasm.wp n (.iff 0 0 [.localGet 0, .localGet 4, .store8 2] [] :: cont2) Q'
          { b with mem := m1 }
          { params := [.i32 base, .i32 (UInt32.ofNat w), .i32 b0.toUInt32, .i32 b1.toUInt32,
              .i32 b2.toUInt32, .i32 b3.toUInt32, .i32 (UInt32.ofNat (cnt - k))],
            locals := [], values := [.i32 (if (2 : UInt32) < UInt32.ofNat w then 1 else 0)] } {} := by
      intro Q' hCont2
      apply Wasm.wp_iff_cons rfl
      have hLt2 : ((2 : UInt32) < UInt32.ofNat w) ↔ 2 < w := hLtIff 2 (by omega)
      by_cases h2 : 2 < w
      · rw [ite_eq_left (hLt2.mpr h2), ite_eq_left (by decide)]
        have hIn2 : ¬ (base.toNat + (2 : UInt32).toNat + 1 > m1.pages * 65536) := by
          rw [hPg1, hBaseNat, show (2 : UInt32).toNat = 2 by decide]
          exact Nat.not_lt.mpr (Nat.le_trans (Nat.add_le_add_left (Nat.succ_le_of_lt h2) _) hFit')
        simp only [Wasm.wp_localGet_cons, Wasm.Locals.get, List.length_cons, List.length_nil,
          show 0 < 7 by decide, show 4 < 7 by decide, ↓reduceIte, List.getElem?_cons_zero,
          List.getElem?_cons_succ, Wasm.wp_store8_cons, ite_eq_right hIn2, hByteRt,
          Wasm.wp_nil, List.take_zero, List.drop_zero, List.nil_append]
        dsimp only [m2] at hCont2; rw [ite_eq_left h2] at hCont2; exact hCont2
      · rw [ite_eq_right (mt hLt2.mp h2), ite_eq_right (by decide)]
        simp only [Wasm.wp_nil, List.take_zero, List.drop_zero, List.nil_append]
        dsimp only [m2] at hCont2; rw [ite_eq_right h2] at hCont2; exact hCont2
    refine hStep2 _ ?_
    dsimp only [cont2]
    simp only [Wasm.wp_const_cons, Wasm.wp_localGet_cons, Wasm.Locals.get, List.length_cons,
      List.length_nil, show 1 < 7 by decide, ↓reduceIte, List.getElem?_cons_succ,
      List.getElem?_cons_zero, Wasm.wp_ltU_cons]
    let cont3 : Wasm.Program :=
      .localGet 0 :: .localGet 1 :: .add :: .localSet 0 ::
      .localGet 6 :: .const 1 :: .sub :: .localSet 6 :: [.br 0]
    have hStep3 : ∀ Q', Wasm.wp n cont3 Q'
        { b with mem := m3 }
        { params := [.i32 base, .i32 (UInt32.ofNat w), .i32 b0.toUInt32, .i32 b1.toUInt32,
            .i32 b2.toUInt32, .i32 b3.toUInt32, .i32 (UInt32.ofNat (cnt - k))],
          locals := [], values := [] } {} →
        Wasm.wp n (.iff 0 0 [.localGet 0, .localGet 5, .store8 3] [] :: cont3) Q'
          { b with mem := m2 }
          { params := [.i32 base, .i32 (UInt32.ofNat w), .i32 b0.toUInt32, .i32 b1.toUInt32,
              .i32 b2.toUInt32, .i32 b3.toUInt32, .i32 (UInt32.ofNat (cnt - k))],
            locals := [], values := [.i32 (if (3 : UInt32) < UInt32.ofNat w then 1 else 0)] } {} := by
      intro Q' hCont3
      apply Wasm.wp_iff_cons rfl
      have hLt3 : ((3 : UInt32) < UInt32.ofNat w) ↔ 3 < w := hLtIff 3 (by omega)
      by_cases h3 : 3 < w
      · rw [ite_eq_left (hLt3.mpr h3), ite_eq_left (by decide)]
        have hIn3 : ¬ (base.toNat + (3 : UInt32).toNat + 1 > m2.pages * 65536) := by
          rw [hPg2, hBaseNat, show (3 : UInt32).toNat = 3 by decide]
          exact Nat.not_lt.mpr (Nat.le_trans (Nat.add_le_add_left (Nat.succ_le_of_lt h3) _) hFit')
        simp only [Wasm.wp_localGet_cons, Wasm.Locals.get, List.length_cons, List.length_nil,
          show 0 < 7 by decide, show 5 < 7 by decide, ↓reduceIte, List.getElem?_cons_zero,
          List.getElem?_cons_succ, Wasm.wp_store8_cons, ite_eq_right hIn3, hByteRt,
          Wasm.wp_nil, List.take_zero, List.drop_zero, List.nil_append]
        dsimp only [m3] at hCont3; rw [ite_eq_left h3] at hCont3; exact hCont3
      · rw [ite_eq_right (mt hLt3.mp h3), ite_eq_right (by decide)]
        simp only [Wasm.wp_nil, List.take_zero, List.drop_zero, List.nil_append]
        dsimp only [m3] at hCont3; rw [ite_eq_right h3] at hCont3; exact hCont3
    refine hStep3 _ ?_
    dsimp only [cont3]
    have hNextBase : UInt32.ofNat w + base = dst + UInt32.ofNat ((k + 1) * w) := by
      dsimp only [base]
      calc
        UInt32.ofNat w + (dst + UInt32.ofNat (k * w)) =
            dst + (UInt32.ofNat (k * w) + UInt32.ofNat w) := by ac_rfl
        _ = dst + UInt32.ofNat (k * w + w) := by rw [← UInt32.ofNat_add]
        _ = dst + UInt32.ofNat ((k + 1) * w) := by rw [hKw]
    have hNextRem : UInt32.ofNat (cnt - k) - 1 = UInt32.ofNat (cnt - (k + 1)) := by
      apply UInt32.toNat_inj.mp
      rw [UInt32.toNat_sub, UInt32.toNat_ofNat_of_lt' (by omega),
        UInt32.toNat_ofNat_of_lt' (by omega), show (1 : UInt32).toNat = 1 by decide]; omega
    simp only [Wasm.wp_localGet_cons, Wasm.wp_add_cons, Wasm.wp_localSet_cons,
      Wasm.wp_const_cons, Wasm.wp_sub_cons, Wasm.wp_br_cons, Wasm.Locals.get, Wasm.Locals.set?,
      List.length_cons, List.length_nil, show 0 < 7 by decide, show 1 < 7 by decide,
      show 6 < 7 by decide, ↓reduceIte, List.getElem?_cons_zero, List.getElem?_cons_succ,
      List.set_cons_zero, List.set_cons_succ, hNextBase, hNextRem]
    refine ⟨⟨k + 1, by omega, rfl, rfl⟩, ?_⟩
    dsimp only [μ]
    rw [UInt32.toNat_ofNat_of_lt' (by omega), UInt32.toNat_ofNat_of_lt' (by omega)]; omega

/-- `ResidentString.findCodePointFunction` scans `[idx .. byteCount)` for the `w`-byte sequence
`(b0, b1, b2, b3)` and returns `wasmFindCodePoint (stringUtf8Bytes s) w b0 b1 b2 b3 idx`,
without modifying memory. -/
theorem findCodePoint_runs {sm : Fir.Wasm.Module} {n : Wasm.Module} {idxFn : Nat}
    {gf : Wasm.Function} {b : Wasm.Store Unit} {wStr : Word32} {s : String} {hdr : Header}
    {startIdx w : Nat} {b0 b1 b2 b3 : UInt8} {tail : List Wasm.Value}
    (hClosed : n.imports = [])
    (hAdapt : FirTalos.function sm ResidentString.findCodePointFunction = .ok gf)
    (hFound : n.funcs[idxFn]? = some gf)
    (hStr : StringHeaderAt b.mem wStr s hdr)
    (hW : 1 ≤ w ∧ w ≤ 4)
    (hIdxLe : startIdx ≤ s.utf8ByteSize) :
    Wasm.TerminatesWith {} n idxFn b
      ([.i32 b3.toUInt32, .i32 b2.toUInt32, .i32 b1.toUInt32, .i32 b0.toUInt32,
        .i32 (UInt32.ofNat w), .i32 (UInt32.ofNat startIdx),
        .i32 (UInt32.ofNat s.utf8ByteSize), .i32 (UInt32.ofNat wStr.value)] ++ tail)
      (fun b' out => b' = b ∧
        out = .i32 (UInt32.ofNat
          (wasmFindCodePoint (stringUtf8Bytes s) w b0 b1 b2 b3 startIdx)) :: tail) := by
  have hBody : gf.body = [
      .loop 0 0 [
        .localGet 1, .localGet 2, .sub, .localSet 8,
        .localGet 8, .localGet 3, .ltU, .iff 0 0 [.localGet 1, .ret] [],
        .const 1, .localSet 9,
        .localGet 0, .localGet 2, .add, .load8U (UInt32.ofNat (headerBytes + 0)),
        .localGet 4, .eq, .localGet 9, .and, .localSet 9,
        .const 1, .localGet 3, .ltU, .iff 0 0 [
          .localGet 0, .localGet 2, .add, .load8U (UInt32.ofNat (headerBytes + 1)),
          .localGet 5, .eq, .localGet 9, .and, .localSet 9] [],
        .const 2, .localGet 3, .ltU, .iff 0 0 [
          .localGet 0, .localGet 2, .add, .load8U (UInt32.ofNat (headerBytes + 2)),
          .localGet 6, .eq, .localGet 9, .and, .localSet 9] [],
        .const 3, .localGet 3, .ltU, .iff 0 0 [
          .localGet 0, .localGet 2, .add, .load8U (UInt32.ofNat (headerBytes + 3)),
          .localGet 7, .eq, .localGet 9, .and, .localSet 9] [],
        .localGet 9, .iff 0 0
          [.localGet 2, .ret]
          [.localGet 2, .const 1, .add, .localSet 2, .br 1]]] ++
      FirTalos.functionTerminal sm ResidentString.findCodePointFunction :=
    adapted_body_of_map [] hAdapt (by simp) rfl
  have hSig := FirTalos.Correctness.function_preserves_signature hAdapt
  have hNP : gf.numParams = 8 := by simp [Wasm.Function.numParams, hSig.1, ResidentString.findCodePointFunction]
  have hNR : gf.results.length = 1 := by simp [hSig.2.2, ResidentString.findCodePointFunction]
  have hLoc : gf.locals = [.i32, .i32] := by rw [hSig.2.1]; rfl
  refine terminatesWith_of_wp_closed hClosed hFound ?_
  rw [hBody]
  have hInitEq : gf.toLocals
      ((([Wasm.Value.i32 b3.toUInt32, .i32 b2.toUInt32, .i32 b1.toUInt32, .i32 b0.toUInt32,
        .i32 (UInt32.ofNat w), .i32 (UInt32.ofNat startIdx),
        .i32 (UInt32.ofNat s.utf8ByteSize), .i32 (UInt32.ofNat wStr.value)] ++ tail) : List Wasm.Value).take gf.numParams).reverse =
      { params := [.i32 (UInt32.ofNat wStr.value), .i32 (UInt32.ofNat s.utf8ByteSize),
          .i32 (UInt32.ofNat startIdx), .i32 (UInt32.ofNat w), .i32 b0.toUInt32,
          .i32 b1.toUInt32, .i32 b2.toUInt32, .i32 b3.toUInt32],
        locals := [.i32 0, .i32 0], values := [] } := by
    simp [Wasm.Function.toLocals, hNP, hLoc, Wasm.ValueType.zero]
  rw [hInitEq]
  have hU32 : UInt32.size = 4294967296 := rfl
  have hHdr : headerBytes = 32 := rfl
  have hAlg : target.heapAlignment = 8 := rfl
  have hLenFits := hStr.lenFits
  have hBsLen : (stringUtf8Bytes s).length = s.utf8ByteSize := stringUtf8Bytes_length s
  have hBsGet : ∀ j (hj : j < s.utf8ByteSize),
      (stringUtf8Bytes s)[j]?.getD 0 = s.toByteArray.data[j]'(by rw [← ByteArray.size, String.size_toByteArray]; exact hj) := fun j hj => by
    rw [stringUtf8Bytes_eq_toByteArray]
    have hSz : s.toByteArray.data.toList.length = s.utf8ByteSize := by
      rw [Array.length_toList, ← ByteArray.size, String.size_toByteArray]
    rw [List.getElem?_eq_getElem (by omega)]
    simp [Array.getElem_toList]
  have hAllocGe : headerBytes + s.utf8ByteSize ≤ hdr.allocationBytes.toNat :=
    Nat.le_trans (by simp [align8]; omega) hStr.allocGe
  have hAllocLt : hdr.allocationBytes.toNat < UInt32.size := hdr.allocationBytes.toNat_lt
  let Inv : Wasm.AssertionF Unit := fun st sl =>
    ∃ idx l8 l9, idx ≤ s.utf8ByteSize ∧ b = st ∧
      wasmFindCodePoint (stringUtf8Bytes s) w b0 b1 b2 b3 idx =
        wasmFindCodePoint (stringUtf8Bytes s) w b0 b1 b2 b3 startIdx ∧
      sl = { params := [.i32 (UInt32.ofNat wStr.value), .i32 (UInt32.ofNat s.utf8ByteSize),
               .i32 (UInt32.ofNat idx), .i32 (UInt32.ofNat w), .i32 b0.toUInt32,
               .i32 b1.toUInt32, .i32 b2.toUInt32, .i32 b3.toUInt32],
             locals := [l8, l9], values := [] }
  let μ : Wasm.Store Unit → Wasm.Locals → Nat := fun _ sl =>
    match sl.params with
    | [_, _, .i32 idx, _, _, _, _, _] => s.utf8ByteSize - idx.toNat
    | _ => 0
  refine Wasm.wp_loop_cons Inv μ ⟨startIdx, .i32 0, .i32 0, hIdxLe, rfl, rfl, rfl⟩ ?_
  rintro st sl ⟨idx, l8, l9, hLe, rfl, hEqRes, rfl⟩
  have hSub : UInt32.ofNat s.utf8ByteSize - UInt32.ofNat idx = UInt32.ofNat (s.utf8ByteSize - idx) := by
    apply UInt32.toNat_inj.mp
    rw [UInt32.toNat_sub, UInt32.toNat_ofNat_of_lt' (by omega),
      UInt32.toNat_ofNat_of_lt' (by omega), UInt32.toNat_ofNat_of_lt' (by omega)]; omega
  have hLtIff : (UInt32.ofNat (s.utf8ByteSize - idx) < UInt32.ofNat w) ↔ s.utf8ByteSize - idx < w := by
    change (UInt32.ofNat (s.utf8ByteSize - idx)).toNat < (UInt32.ofNat w).toNat ↔ _
    rw [UInt32.toNat_ofNat_of_lt' (by omega), UInt32.toNat_ofNat_of_lt' (by omega)]
  simp only [Wasm.wp_localGet_cons, Wasm.wp_sub_cons, Wasm.wp_localSet_cons, Wasm.wp_ltU_cons,
    Wasm.Locals.get, Wasm.Locals.set?, List.length_cons, List.length_nil,
    Nat.reduceAdd, Nat.reduceSub, Nat.reduceLT, ↓reduceIte,
    List.getElem?_cons_zero, List.getElem?_cons_succ, List.set_cons_zero, hSub]
  apply Wasm.wp_iff_cons rfl
  by_cases hShort : s.utf8ByteSize - idx < w
  · rw [ite_eq_left (hLtIff.mpr hShort), ite_eq_left (by decide)]
    simp only [Wasm.wp_localGet_cons, Wasm.Locals.get, List.length_cons, List.length_nil,
      show 1 < 8 by decide, ↓reduceIte, List.getElem?_cons_succ, List.getElem?_cons_zero,
      Wasm.wp_ret_cons, FirTalos.Correctness.FunctionBodyPost, hNP, hNR,
      List.drop_succ_cons, List.drop_zero, List.take_succ_cons, List.take_zero,
      List.cons_append, List.nil_append]
    have hFind : wasmFindCodePoint (stringUtf8Bytes s) w b0 b1 b2 b3 idx = s.utf8ByteSize := by
      unfold wasmFindCodePoint; rw [dite_eq_left (by exact .inr (by omega))]; exact hBsLen
    rw [← hEqRes, hFind]; exact ⟨trivial, rfl⟩
  · rw [ite_eq_right (mt hLtIff.mp hShort), ite_eq_right (by decide)]
    rw [Wasm.wp_nil]; dsimp only
    have hWlt : wStr.value < UInt32.size := by simpa [wordModulus, UInt32.size] using wStr.isLt
    have hWnat : (UInt32.ofNat wStr.value).toNat = wStr.value := UInt32.toNat_ofNat_of_lt' hWlt
    have hAS : (UInt32.ofNat wStr.value).toNat + hdr.allocationBytes.toNat ≤ 4294967296 :=
      hStr.inAddrSpace
    have hBaseAdd : (UInt32.ofNat idx + UInt32.ofNat wStr.value).toNat =
        (UInt32.ofNat wStr.value).toNat + idx := by
      rw [UInt32.toNat_add, UInt32.toNat_ofNat_of_lt' (by omega),
        Nat.mod_eq_of_lt (by omega)]; omega
    have hInMem : ∀ j, j < w → ¬ ((UInt32.ofNat idx + UInt32.ofNat wStr.value).toNat +
        (UInt32.ofNat (headerBytes + j)).toNat + 1 > b.mem.pages * 65536) := fun j hj => by
      have hHJ : (UInt32.ofNat (headerBytes + j)).toNat = headerBytes + j :=
        UInt32.toNat_ofNat_of_lt' (by omega)
      rw [hBaseAdd, hHJ]
      have := hStr.inPages; unfold wasmPageBytes at this; omega
    have hReadByte : ∀ j, j < w →
        b.mem.read8 (UInt32.ofNat idx + UInt32.ofNat wStr.value + UInt32.ofNat (headerBytes + j)) =
          ((stringUtf8Bytes s)[idx + j]?).getD 0 := fun j hj => by
      unfold Wasm.Mem.read8
      have hJ : idx + j < s.utf8ByteSize := by omega
      have hHJ : (UInt32.ofNat (headerBytes + j)).toNat = headerBytes + j :=
        UInt32.toNat_ofNat_of_lt' (by omega)
      have hAddr : (UInt32.ofNat idx + UInt32.ofNat wStr.value + UInt32.ofNat (headerBytes + j)).toNat =
          (UInt32.ofNat wStr.value).toNat + headerBytes + (idx + j) := by
        rw [UInt32.toNat_add, hBaseAdd, hHJ, Nat.mod_eq_of_lt (by omega)]; omega
      rw [hAddr, hStr.byteAt (idx + j) hJ, hBsGet (idx + j) hJ]
    have hEqIte : ∀ (x y : UInt8),
        (if x.toUInt32 = y.toUInt32 then (1 : UInt32) else 0) =
          if (x == y) = true then 1 else 0 := fun x y => by
      by_cases hXY : x = y
      · subst hXY; simp
      · have hNe : x.toUInt32 ≠ y.toUInt32 := fun hE =>
          hXY (UInt8.toNat_inj.mp (by simpa [UInt8.toNat_toUInt32] using congrArg UInt32.toNat hE))
        have hF : (x == y) = false := beq_eq_false_iff_ne.mpr hXY
        simp [hNe, hF]
    have hAndBool : ∀ (p q : Bool),
        ((if p = true then (1 : UInt32) else 0) &&& (if q = true then (1 : UInt32) else 0)) =
          if (p && q) = true then 1 else 0 := fun p q => by cases p <;> cases q <;> decide
    have hBoolAnd1 : ∀ (p : Bool),
        ((1 : UInt32) &&& (if p = true then 1 else 0)) = if p = true then 1 else 0 :=
      fun p => by cases p <;> decide
    have hLtW : ∀ j, j < 4 → ((UInt32.ofNat j < UInt32.ofNat w) ↔ j < w) := fun j hj => by
      change (UInt32.ofNat j).toNat < (UInt32.ofNat w).toNat ↔ j < w
      rw [UInt32.toNat_ofNat_of_lt' (by omega), UInt32.toNat_ofNat_of_lt' (by omega)]
    have hM0 : b.mem.read8 (UInt32.ofNat idx + UInt32.ofNat wStr.value + UInt32.ofNat (headerBytes + 0)) =
        ((stringUtf8Bytes s)[idx]?).getD 0 := by
      have h := hReadByte 0 (by omega); rw [Nat.add_zero idx] at h; exact h
    simp only [List.take_zero, List.drop_zero, List.nil_append,
      Wasm.wp_const_cons, Wasm.wp_localSet_cons, Wasm.wp_localGet_cons, Wasm.wp_add_cons,
      Wasm.wp_load8U_cons, ite_eq_right (hInMem 0 (by omega)), hM0,
      Wasm.wp_eq_cons, hEqIte, Wasm.wp_and_cons, hBoolAnd1, Wasm.wp_ltU_cons,
      Wasm.Locals.get, Wasm.Locals.set?, List.length_cons, List.length_nil,
      Nat.reduceAdd, Nat.reduceSub, Nat.reduceLT, ↓reduceIte,
      List.getElem?_cons_zero, List.getElem?_cons_succ, List.set_cons_zero, List.set_cons_succ]
    -- Helper for optional byte checks j = 1, 2, 3
    let a0 : Bool := ((stringUtf8Bytes s)[idx]?).getD 0 == b0
    let a1 : Bool := a0 && if 1 < w then ((stringUtf8Bytes s)[idx + 1]?).getD 0 == b1 else true
    let a2 : Bool := a1 && if 2 < w then ((stringUtf8Bytes s)[idx + 2]?).getD 0 == b2 else true
    let a3 : Bool := a2 && if 3 < w then ((stringUtf8Bytes s)[idx + 3]?).getD 0 == b3 else true
    let p1 : Wasm.Program :=
      [.const 2, .localGet 3, .ltU,
       .iff 0 0 [.localGet 0, .localGet 2, .add, .load8U (UInt32.ofNat (headerBytes + 2)),
         .localGet 6, .eq, .localGet 9, .and, .localSet 9] [],
       .const 3, .localGet 3, .ltU,
       .iff 0 0 [.localGet 0, .localGet 2, .add, .load8U (UInt32.ofNat (headerBytes + 3)),
         .localGet 7, .eq, .localGet 9, .and, .localSet 9] [],
       .localGet 9, .iff 0 0 [.localGet 2, .ret] [.localGet 2, .const 1, .add, .localSet 2, .br 1]]
    have hStep1 : ∀ Q', Wasm.wp n p1 Q' b
        { params := [.i32 (UInt32.ofNat wStr.value), .i32 (UInt32.ofNat s.utf8ByteSize),
            .i32 (UInt32.ofNat idx), .i32 (UInt32.ofNat w), .i32 b0.toUInt32,
            .i32 b1.toUInt32, .i32 b2.toUInt32, .i32 b3.toUInt32],
          locals := [.i32 (UInt32.ofNat (s.utf8ByteSize - idx)), .i32 (if a1 = true then 1 else 0)],
          values := [] } {} →
        Wasm.wp n (.iff 0 0 [.localGet 0, .localGet 2, .add, .load8U (UInt32.ofNat (headerBytes + 1)),
          .localGet 5, .eq, .localGet 9, .and, .localSet 9] [] :: p1) Q' b
          { params := [.i32 (UInt32.ofNat wStr.value), .i32 (UInt32.ofNat s.utf8ByteSize),
              .i32 (UInt32.ofNat idx), .i32 (UInt32.ofNat w), .i32 b0.toUInt32,
              .i32 b1.toUInt32, .i32 b2.toUInt32, .i32 b3.toUInt32],
            locals := [.i32 (UInt32.ofNat (s.utf8ByteSize - idx)), .i32 (if a0 = true then 1 else 0)],
            values := [.i32 (if (1 : UInt32) < UInt32.ofNat w then 1 else 0)] } {} := by
      intro Q' hAfter1
      apply Wasm.wp_iff_cons rfl
      have hLt1 : ((1 : UInt32) < UInt32.ofNat w) ↔ 1 < w := hLtW 1 (by omega)
      by_cases h1 : 1 < w
      · rw [ite_eq_left (hLt1.mpr h1), ite_eq_left (by decide)]
        simp only [Wasm.wp_localGet_cons, Wasm.wp_add_cons, Wasm.wp_load8U_cons,
          ite_eq_right (hInMem 1 h1), hReadByte 1 h1, Wasm.wp_eq_cons, hEqIte, Wasm.wp_and_cons,
          hAndBool, Wasm.wp_localSet_cons, Wasm.wp_nil, Wasm.Locals.get, Wasm.Locals.set?,
          List.length_cons, List.length_nil, Nat.reduceAdd, Nat.reduceSub, Nat.reduceLT,
          ↓reduceIte, List.getElem?_cons_zero, List.getElem?_cons_succ, List.set_cons_zero,
          List.set_cons_succ, List.take_zero, List.drop_zero, List.nil_append]
        have ha1 : a1 = (a0 && ((stringUtf8Bytes s)[idx + 1]?).getD 0 == b1) := by
          dsimp only [a1]; rw [ite_eq_left h1]
        rw [ha1] at hAfter1; exact hAfter1
      · rw [ite_eq_right (mt hLt1.mp h1), ite_eq_right (by decide)]
        simp only [Wasm.wp_nil, List.take_zero, List.drop_zero, List.nil_append]
        have ha1 : a1 = a0 := by dsimp only [a1]; rw [ite_eq_right h1, Bool.and_true]
        rw [ha1] at hAfter1; exact hAfter1
    refine hStep1 _ ?_
    dsimp only [p1]
    simp only [Wasm.wp_const_cons, Wasm.wp_localGet_cons, Wasm.Locals.get, List.length_cons,
      List.length_nil, show 3 < 8 by decide, ↓reduceIte, List.getElem?_cons_succ,
      List.getElem?_cons_zero, Wasm.wp_ltU_cons]
    let p2 : Wasm.Program :=
      [.const 3, .localGet 3, .ltU,
       .iff 0 0 [.localGet 0, .localGet 2, .add, .load8U (UInt32.ofNat (headerBytes + 3)),
         .localGet 7, .eq, .localGet 9, .and, .localSet 9] [],
       .localGet 9, .iff 0 0 [.localGet 2, .ret] [.localGet 2, .const 1, .add, .localSet 2, .br 1]]
    have hStep2 : ∀ Q', Wasm.wp n p2 Q' b
        { params := [.i32 (UInt32.ofNat wStr.value), .i32 (UInt32.ofNat s.utf8ByteSize),
            .i32 (UInt32.ofNat idx), .i32 (UInt32.ofNat w), .i32 b0.toUInt32,
            .i32 b1.toUInt32, .i32 b2.toUInt32, .i32 b3.toUInt32],
          locals := [.i32 (UInt32.ofNat (s.utf8ByteSize - idx)), .i32 (if a2 = true then 1 else 0)],
          values := [] } {} →
        Wasm.wp n (.iff 0 0 [.localGet 0, .localGet 2, .add, .load8U (UInt32.ofNat (headerBytes + 2)),
          .localGet 6, .eq, .localGet 9, .and, .localSet 9] [] :: p2) Q' b
          { params := [.i32 (UInt32.ofNat wStr.value), .i32 (UInt32.ofNat s.utf8ByteSize),
              .i32 (UInt32.ofNat idx), .i32 (UInt32.ofNat w), .i32 b0.toUInt32,
              .i32 b1.toUInt32, .i32 b2.toUInt32, .i32 b3.toUInt32],
            locals := [.i32 (UInt32.ofNat (s.utf8ByteSize - idx)), .i32 (if a1 = true then 1 else 0)],
            values := [.i32 (if (2 : UInt32) < UInt32.ofNat w then 1 else 0)] } {} := by
      intro Q' hAfter2
      apply Wasm.wp_iff_cons rfl
      have hLt2 : ((2 : UInt32) < UInt32.ofNat w) ↔ 2 < w := hLtW 2 (by omega)
      by_cases h2 : 2 < w
      · rw [ite_eq_left (hLt2.mpr h2), ite_eq_left (by decide)]
        simp only [Wasm.wp_localGet_cons, Wasm.wp_add_cons, Wasm.wp_load8U_cons,
          ite_eq_right (hInMem 2 h2), hReadByte 2 h2, Wasm.wp_eq_cons, hEqIte, Wasm.wp_and_cons,
          hAndBool, Wasm.wp_localSet_cons, Wasm.wp_nil, Wasm.Locals.get, Wasm.Locals.set?,
          List.length_cons, List.length_nil, Nat.reduceAdd, Nat.reduceSub, Nat.reduceLT,
          ↓reduceIte, List.getElem?_cons_zero, List.getElem?_cons_succ, List.set_cons_zero,
          List.set_cons_succ, List.take_zero, List.drop_zero, List.nil_append]
        have ha2 : a2 = (a1 && ((stringUtf8Bytes s)[idx + 2]?).getD 0 == b2) := by
          dsimp only [a2]; rw [ite_eq_left h2]
        rw [ha2] at hAfter2; exact hAfter2
      · rw [ite_eq_right (mt hLt2.mp h2), ite_eq_right (by decide)]
        simp only [Wasm.wp_nil, List.take_zero, List.drop_zero, List.nil_append]
        have ha2 : a2 = a1 := by dsimp only [a2]; rw [ite_eq_right h2, Bool.and_true]
        rw [ha2] at hAfter2; exact hAfter2
    refine hStep2 _ ?_
    dsimp only [p2]
    simp only [Wasm.wp_const_cons, Wasm.wp_localGet_cons, Wasm.Locals.get, List.length_cons,
      List.length_nil, show 3 < 8 by decide, ↓reduceIte, List.getElem?_cons_succ,
      List.getElem?_cons_zero, Wasm.wp_ltU_cons]
    let p3 : Wasm.Program :=
      [.localGet 9, .iff 0 0 [.localGet 2, .ret] [.localGet 2, .const 1, .add, .localSet 2, .br 1]]
    have hStep3 : ∀ Q', Wasm.wp n p3 Q' b
        { params := [.i32 (UInt32.ofNat wStr.value), .i32 (UInt32.ofNat s.utf8ByteSize),
            .i32 (UInt32.ofNat idx), .i32 (UInt32.ofNat w), .i32 b0.toUInt32,
            .i32 b1.toUInt32, .i32 b2.toUInt32, .i32 b3.toUInt32],
          locals := [.i32 (UInt32.ofNat (s.utf8ByteSize - idx)), .i32 (if a3 = true then 1 else 0)],
          values := [] } {} →
        Wasm.wp n (.iff 0 0 [.localGet 0, .localGet 2, .add, .load8U (UInt32.ofNat (headerBytes + 3)),
          .localGet 7, .eq, .localGet 9, .and, .localSet 9] [] :: p3) Q' b
          { params := [.i32 (UInt32.ofNat wStr.value), .i32 (UInt32.ofNat s.utf8ByteSize),
              .i32 (UInt32.ofNat idx), .i32 (UInt32.ofNat w), .i32 b0.toUInt32,
              .i32 b1.toUInt32, .i32 b2.toUInt32, .i32 b3.toUInt32],
            locals := [.i32 (UInt32.ofNat (s.utf8ByteSize - idx)), .i32 (if a2 = true then 1 else 0)],
            values := [.i32 (if (3 : UInt32) < UInt32.ofNat w then 1 else 0)] } {} := by
      intro Q' hAfter3
      apply Wasm.wp_iff_cons rfl
      have hLt3 : ((3 : UInt32) < UInt32.ofNat w) ↔ 3 < w := hLtW 3 (by omega)
      by_cases h3 : 3 < w
      · rw [ite_eq_left (hLt3.mpr h3), ite_eq_left (by decide)]
        simp only [Wasm.wp_localGet_cons, Wasm.wp_add_cons, Wasm.wp_load8U_cons,
          ite_eq_right (hInMem 3 h3), hReadByte 3 h3, Wasm.wp_eq_cons, hEqIte, Wasm.wp_and_cons,
          hAndBool, Wasm.wp_localSet_cons, Wasm.wp_nil, Wasm.Locals.get, Wasm.Locals.set?,
          List.length_cons, List.length_nil, Nat.reduceAdd, Nat.reduceSub, Nat.reduceLT,
          ↓reduceIte, List.getElem?_cons_zero, List.getElem?_cons_succ, List.set_cons_zero,
          List.set_cons_succ, List.take_zero, List.drop_zero, List.nil_append]
        have ha3 : a3 = (a2 && ((stringUtf8Bytes s)[idx + 3]?).getD 0 == b3) := by
          dsimp only [a3]; rw [ite_eq_left h3]
        rw [ha3] at hAfter3; exact hAfter3
      · rw [ite_eq_right (mt hLt3.mp h3), ite_eq_right (by decide)]
        simp only [Wasm.wp_nil, List.take_zero, List.drop_zero, List.nil_append]
        have ha3 : a3 = a2 := by dsimp only [a3]; rw [ite_eq_right h3, Bool.and_true]
        rw [ha3] at hAfter3; exact hAfter3
    refine hStep3 _ ?_
    dsimp only [p3]
    simp only [Wasm.wp_localGet_cons, Wasm.Locals.get, List.length_cons, List.length_nil,
      show ¬ (9 < 8) by decide, ↓reduceIte, List.getElem?_cons_succ, List.getElem?_cons_zero]
    apply Wasm.wp_iff_cons rfl
    have hA3Eq : a3 = matchEncodedAt (stringUtf8Bytes s) idx w b0 b1 b2 b3 := rfl
    rw [hA3Eq]
    by_cases hMatch : matchEncodedAt (stringUtf8Bytes s) idx w b0 b1 b2 b3 = true
    · rw [ite_eq_left hMatch, ite_eq_left (by decide)]
      simp only [Wasm.wp_localGet_cons, Wasm.Locals.get, List.length_cons, List.length_nil,
        show 2 < 8 by decide, ↓reduceIte, List.getElem?_cons_zero, List.getElem?_cons_succ,
        Wasm.wp_ret_cons, FirTalos.Correctness.FunctionBodyPost, hNP, hNR,
        List.drop_succ_cons, List.drop_zero, List.take_succ_cons, List.take_zero,
        List.cons_append, List.nil_append]
      have hFind : wasmFindCodePoint (stringUtf8Bytes s) w b0 b1 b2 b3 idx = idx := by
        unfold wasmFindCodePoint; rw [dite_eq_right (by omega), ite_eq_left hMatch]
      rw [← hEqRes, hFind]; exact ⟨trivial, rfl⟩
    · rw [ite_eq_right hMatch, ite_eq_right (by decide)]
      have hAdd1 : (1 : UInt32) + UInt32.ofNat idx = UInt32.ofNat (idx + 1) := by
        apply UInt32.toNat_inj.mp
        rw [UInt32.toNat_add, UInt32.toNat_ofNat_of_lt' (by omega), show (1 : UInt32).toNat = 1 by decide,
          UInt32.toNat_ofNat_of_lt' (by omega), Nat.mod_eq_of_lt (by omega)]; omega
      simp only [Wasm.wp_localGet_cons, Wasm.wp_const_cons, Wasm.wp_add_cons,
        Wasm.wp_localSet_cons, Wasm.wp_br_cons, Wasm.Locals.get, Wasm.Locals.set?,
        List.length_cons, List.length_nil, show 2 < 8 by decide, ↓reduceIte,
        List.getElem?_cons_zero, List.getElem?_cons_succ, List.set_cons_zero, List.set_cons_succ,
        hAdd1]
      have hFindStep : wasmFindCodePoint (stringUtf8Bytes s) w b0 b1 b2 b3 (idx + 1) =
          wasmFindCodePoint (stringUtf8Bytes s) w b0 b1 b2 b3 startIdx := by
        rw [← hEqRes]; symm
        conv => lhs; unfold wasmFindCodePoint
        rw [dite_eq_right (by rw [hBsLen]; omega), ite_eq_right hMatch]
      refine ⟨⟨idx + 1, _, _, by omega, rfl, hFindStep, rfl⟩, ?_⟩
      dsimp only [μ]
      rw [UInt32.toNat_ofNat_of_lt' (by omega), UInt32.toNat_ofNat_of_lt' (by omega)]
      omega

/-- `ResidentString.countLeadingFunction` directly on `Wasm.Mem` for any prefix of length `cnt`
of a live `StringHeaderAt` string, without modifying memory. -/
theorem countLeading_mem_runs {sm : Fir.Wasm.Module} {n : Wasm.Module} {idxFn : Nat}
    {gf : Wasm.Function} {b : Wasm.Store Unit} {wStr : Word32} {s : String} {hdr : Header}
    {cnt : Nat} {tail : List Wasm.Value}
    (hClosed : n.imports = [])
    (hAdapt : FirTalos.function sm ResidentString.countLeadingFunction = .ok gf)
    (hFound : n.funcs[idxFn]? = some gf)
    (hStr : StringHeaderAt b.mem wStr s hdr)
    (hCntLe : cnt ≤ s.utf8ByteSize) :
    Wasm.TerminatesWith {} n idxFn b
      ([.i32 (UInt32.ofNat cnt), .i32 (UInt32.ofNat wStr.value + UInt32.ofNat headerBytes)] ++ tail)
      (fun b' out => b' = b ∧
        out = .i32 (UInt32.ofNat
          (((stringUtf8Bytes s).take cnt).countP (fun x => (x &&& 192) != 128))) :: tail) := by
  have hBody : gf.body = [
      .const 0, .localSet 4,
      .loop 0 0 [
        .localGet 1, .const 0, .eq, .iff 0 0 [.localGet 4, .ret] [],
        .localGet 0, .load8U 0, .localSet 2,
        .localGet 2, .const 192, .and, .const 128, .eq,
        .iff 0 0 [.const 0, .localSet 3] [.const 1, .localSet 3],
        .localGet 4, .localGet 3, .add, .localSet 4,
        .localGet 0, .const 1, .add, .localSet 0,
        .localGet 1, .const 1, .sub, .localSet 1,
        .br 0]] ++
      FirTalos.functionTerminal sm ResidentString.countLeadingFunction :=
    adapted_body_of_map [] hAdapt (by simp) rfl
  have hSig := FirTalos.Correctness.function_preserves_signature hAdapt
  have hNP : gf.numParams = 2 := by simp [Wasm.Function.numParams, hSig.1, ResidentString.countLeadingFunction]
  have hNR : gf.results.length = 1 := by simp [hSig.2.2, ResidentString.countLeadingFunction]
  have hLoc : gf.locals = [.i32, .i32, .i32] := by rw [hSig.2.1]; rfl
  refine terminatesWith_of_wp_closed hClosed hFound ?_
  rw [hBody]
  have hInitEq : gf.toLocals
      ((([Wasm.Value.i32 (UInt32.ofNat cnt), .i32 (UInt32.ofNat wStr.value + UInt32.ofNat headerBytes)] ++ tail) : List Wasm.Value).take gf.numParams).reverse =
      { params := [.i32 (UInt32.ofNat wStr.value + UInt32.ofNat headerBytes), .i32 (UInt32.ofNat cnt)],
        locals := [.i32 0, .i32 0, .i32 0], values := [] } := by
    simp [Wasm.Function.toLocals, hNP, hLoc, Wasm.ValueType.zero]
  rw [hInitEq]
  have hU32 : UInt32.size = 4294967296 := rfl
  have hHdr : headerBytes = 32 := rfl
  have hAlg : target.heapAlignment = 8 := rfl
  have hLenFits := hStr.lenFits
  have hAllocGe : headerBytes + s.utf8ByteSize ≤ hdr.allocationBytes.toNat :=
    Nat.le_trans (by simp [align8]; omega) hStr.allocGe
  have hBsGet : ∀ j (hj : j < s.utf8ByteSize),
      (stringUtf8Bytes s)[j]? = some (s.toByteArray.data[j]'(by rw [← ByteArray.size, String.size_toByteArray]; exact hj)) := fun j hj => by
    rw [stringUtf8Bytes_eq_toByteArray]
    have hSz : s.toByteArray.data.toList.length = s.utf8ByteSize := by
      rw [Array.length_toList, ← ByteArray.size, String.size_toByteArray]
    rw [List.getElem?_eq_getElem (by omega)]
    simp [Array.getElem_toList]
  simp only [List.cons_append, Wasm.wp_const_cons, Wasm.wp_localSet_cons, Wasm.Locals.set?,
    List.length_cons, List.length_nil, Nat.reduceAdd, Nat.reduceSub, Nat.reduceLT,
    ↓reduceIte, List.set_cons_zero, List.set_cons_succ]
  let Inv : Wasm.AssertionF Unit := fun st sl =>
    ∃ pos acc l2 l3, pos ≤ cnt ∧ acc ≤ pos ∧ b = st ∧
      acc + (((stringUtf8Bytes s).take cnt).drop pos).countP (fun x => (x &&& 192) != 128) =
        ((stringUtf8Bytes s).take cnt).countP (fun x => (x &&& 192) != 128) ∧
      sl = { params := [.i32 (UInt32.ofNat wStr.value + UInt32.ofNat headerBytes + UInt32.ofNat pos),
               .i32 (UInt32.ofNat (cnt - pos))],
             locals := [l2, l3, .i32 (UInt32.ofNat acc)], values := [] }
  let μ : Wasm.Store Unit → Wasm.Locals → Nat := fun _ sl =>
    match sl.params with
    | [_, .i32 rem] => rem.toNat
    | _ => 0
  refine Wasm.wp_loop_cons Inv μ ⟨0, 0, .i32 0, .i32 0, Nat.zero_le _, Nat.le_refl _, rfl, by simp, by simp⟩ ?_
  rintro st sl ⟨pos, acc, l2, l3, hPosLe, hAccLe, rfl, hInv, rfl⟩
  simp only [Wasm.wp_localGet_cons, Wasm.wp_const_cons, Wasm.wp_eq_cons, Wasm.Locals.get,
    List.length_cons, List.length_nil, show 1 < 2 by decide, ↓reduceIte,
    List.getElem?_cons_succ, List.getElem?_cons_zero]
  apply Wasm.wp_iff_cons rfl
  by_cases hDone : pos = cnt
  · subst hDone
    rw [Nat.sub_self, ite_eq_left (by decide)]
    have hDrop : ((stringUtf8Bytes s).take pos).drop pos = [] := by
      apply List.drop_eq_nil_of_le; simp [stringUtf8Bytes_length]
    rw [hDrop] at hInv; simp only [List.countP_nil, Nat.add_zero] at hInv
    simp only [Wasm.wp_localGet_cons, Wasm.Locals.get, List.length_cons, List.length_nil,
      show ¬ (4 < 2) by decide, ↓reduceIte, List.getElem?_cons_succ, List.getElem?_cons_zero,
      Wasm.wp_ret_cons, FirTalos.Correctness.FunctionBodyPost, hNP, hNR,
      List.drop_succ_cons, List.drop_zero, List.take_succ_cons, List.take_zero,
      List.cons_append, List.nil_append, hInv]
    exact ⟨trivial, rfl⟩
  · have hPosLt : pos < s.utf8ByteSize := by omega
    have hWlt : wStr.value < UInt32.size := by simpa [wordModulus, UInt32.size] using wStr.isLt
    have hWnat : (UInt32.ofNat wStr.value).toNat = wStr.value := UInt32.toNat_ofNat_of_lt' hWlt
    have hAS : (UInt32.ofNat wStr.value).toNat + hdr.allocationBytes.toNat ≤ 4294967296 :=
      hStr.inAddrSpace
    have hBase0 : (UInt32.ofNat wStr.value + UInt32.ofNat headerBytes).toNat =
        (UInt32.ofNat wStr.value).toNat + headerBytes := by
      rw [UInt32.toNat_add, show (UInt32.ofNat headerBytes).toNat = headerBytes by decide,
        Nat.mod_eq_of_lt (by omega)]
    have hRemNe : UInt32.ofNat (cnt - pos) ≠ 0 := by
      intro h0; have := congrArg UInt32.toNat h0
      rw [UInt32.toNat_ofNat_of_lt' (by omega), show (0 : UInt32).toNat = 0 from rfl] at this; omega
    rw [ite_eq_right (by simp [hRemNe])]
    rw [Wasm.wp_nil]; dsimp only
    have hPosNat : (UInt32.ofNat pos).toNat = pos := UInt32.toNat_ofNat_of_lt' (by omega)
    have hPos1Nat : (UInt32.ofNat (pos + 1)).toNat = pos + 1 := UInt32.toNat_ofNat_of_lt' (by omega)
    have hPtrNat : (UInt32.ofNat wStr.value + UInt32.ofNat headerBytes + UInt32.ofNat pos).toNat =
        (UInt32.ofNat wStr.value).toNat + headerBytes + pos := by
      rw [UInt32.toNat_add, hBase0, hPosNat, Nat.mod_eq_of_lt (by omega)]
    have hInMem : ¬ ((UInt32.ofNat wStr.value + UInt32.ofNat headerBytes + UInt32.ofNat pos).toNat +
        (0 : UInt32).toNat + 1 > b.mem.pages * 65536) := by
      rw [hPtrNat]; have := hStr.inPages; unfold wasmPageBytes at this; simp; omega
    set curByte : UInt8 := s.toByteArray.data[pos]'(by rw [← ByteArray.size, String.size_toByteArray]; exact hPosLt)
    have hRead : b.mem.read8 (UInt32.ofNat wStr.value + UInt32.ofNat headerBytes + UInt32.ofNat pos) = curByte := by
      unfold Wasm.Mem.read8; rw [hPtrNat]; exact hStr.byteAt pos hPosLt
    have hDropCons : ((stringUtf8Bytes s).take cnt).drop pos =
        curByte :: ((stringUtf8Bytes s).take cnt).drop (pos + 1) := by
      have hGetTake : ((stringUtf8Bytes s).take cnt)[pos]? = some curByte := by
        rw [List.getElem?_take_of_lt (by omega)]; exact hBsGet pos hPosLt
      have hLenTake : pos < ((stringUtf8Bytes s).take cnt).length := by
        simp [stringUtf8Bytes_length]; omega
      rw [List.drop_eq_getElem_cons hLenTake]
      have hAt : ((stringUtf8Bytes s).take cnt)[pos] = curByte :=
        Option.some.inj (by rw [← List.getElem?_eq_getElem hLenTake, hGetTake])
      rw [hAt]
    have hAndIte : (if (192 : UInt32) &&& curByte.toUInt32 = 128 then (1 : UInt32) else 0) =
        if ((curByte &&& 192) == 128) = true then 1 else 0 := by
      have h1 : ((192 : UInt32) &&& curByte.toUInt32).toNat = (curByte &&& 192).toNat := by
        rw [UInt32.toNat_and, UInt8.toNat_toUInt32, UInt8.toNat_and, Nat.and_comm]; rfl
      cases hB : ((curByte &&& 192) == 128)
      · have hNe : (192 : UInt32) &&& curByte.toUInt32 ≠ 128 := fun hE => by
          have := beq_eq_false_iff_ne.mp hB
          exact this (UInt8.toNat_inj.mp (by rw [← h1, hE]; rfl))
        simp [hNe]
      · have hEq : (192 : UInt32) &&& curByte.toUInt32 = 128 := by
          apply UInt32.toNat_inj.mp; rw [h1, beq_iff_eq.mp hB]; rfl
        simp [hEq]
    have hNextPtr : (1 : UInt32) + (UInt32.ofNat wStr.value + UInt32.ofNat headerBytes + UInt32.ofNat pos) =
        UInt32.ofNat wStr.value + UInt32.ofNat headerBytes + UInt32.ofNat (pos + 1) := by
      rw [UInt32.ofNat_add, UInt32.add_comm (1 : UInt32), UInt32.add_assoc]; rfl
    have hSubRem : UInt32.ofNat (cnt - pos) - 1 = UInt32.ofNat (cnt - (pos + 1)) := by
      apply UInt32.toNat_inj.mp
      rw [UInt32.toNat_sub, UInt32.toNat_ofNat_of_lt' (by omega),
        UInt32.toNat_ofNat_of_lt' (by omega), show (1 : UInt32).toNat = 1 by decide]; omega
    simp only [List.take_zero, List.drop_zero, List.nil_append,
      Wasm.wp_localGet_cons, Wasm.wp_load8U_cons, ite_eq_right hInMem, UInt32.add_zero, hRead,
      Wasm.wp_localSet_cons, Wasm.wp_const_cons, Wasm.wp_and_cons, Wasm.wp_eq_cons,
      Wasm.Locals.get, Wasm.Locals.set?, List.length_cons, List.length_nil,
      Nat.reduceAdd, Nat.reduceSub, Nat.reduceLT, ↓reduceIte,
      List.getElem?_cons_zero, List.set_cons_zero, hAndIte]
    apply Wasm.wp_iff_cons rfl
    by_cases hCont : ((curByte &&& 192) == 128) = true
    · rw [ite_eq_left hCont, ite_eq_left (by decide)]
      simp only [Wasm.wp_const_cons, Wasm.wp_localSet_cons, Wasm.wp_nil, List.take_zero,
        List.drop_zero, List.nil_append, Wasm.wp_localGet_cons, Wasm.wp_add_cons, Wasm.wp_sub_cons,
        Wasm.wp_br_cons, Wasm.Locals.get, Wasm.Locals.set?, List.length_cons, List.length_nil,
        Nat.reduceAdd, Nat.reduceSub, Nat.reduceLT, ↓reduceIte,
        List.getElem?_cons_zero, List.getElem?_cons_succ, List.set_cons_zero, List.set_cons_succ,
        UInt32.zero_add, hNextPtr, hSubRem]
      have hInv' : acc + (((stringUtf8Bytes s).take cnt).drop (pos + 1)).countP
          (fun x => (x &&& 192) != 128) =
          ((stringUtf8Bytes s).take cnt).countP (fun x => (x &&& 192) != 128) := by
        rw [hDropCons, List.countP_cons, show ((curByte &&& 192) != 128) = false by simp [bne, hCont]] at hInv
        simpa using hInv
      refine ⟨⟨pos + 1, acc, _, _, by omega, by omega, rfl, hInv', rfl⟩, ?_⟩
      dsimp only [μ]
      rw [UInt32.toNat_ofNat_of_lt' (by omega), UInt32.toNat_ofNat_of_lt' (by omega)]; omega
    · have hContF : ((curByte &&& 192) == 128) = false := Bool.eq_false_iff.mpr hCont
      rw [ite_eq_right hCont, ite_eq_right (by decide)]
      have hAccAdd : (1 : UInt32) + UInt32.ofNat acc = UInt32.ofNat (acc + 1) := by
        apply UInt32.toNat_inj.mp
        rw [UInt32.toNat_add, UInt32.toNat_ofNat_of_lt' (by omega), show (1 : UInt32).toNat = 1 by decide,
          UInt32.toNat_ofNat_of_lt' (by omega), Nat.mod_eq_of_lt (by omega)]; omega
      simp only [Wasm.wp_const_cons, Wasm.wp_localSet_cons, Wasm.wp_nil, List.take_zero,
        List.drop_zero, List.nil_append, Wasm.wp_localGet_cons, Wasm.wp_add_cons, Wasm.wp_sub_cons,
        Wasm.wp_br_cons, Wasm.Locals.get, Wasm.Locals.set?, List.length_cons, List.length_nil,
        Nat.reduceAdd, Nat.reduceSub, Nat.reduceLT, ↓reduceIte,
        List.getElem?_cons_zero, List.getElem?_cons_succ, List.set_cons_zero, List.set_cons_succ,
        hAccAdd, hNextPtr, hSubRem]
      have hInv' : (acc + 1) + (((stringUtf8Bytes s).take cnt).drop (pos + 1)).countP
          (fun x => (x &&& 192) != 128) =
          ((stringUtf8Bytes s).take cnt).countP (fun x => (x &&& 192) != 128) := by
        rw [hDropCons, List.countP_cons, show ((curByte &&& 192) != 128) = true by simp [bne, hContF]] at hInv
        simp only [↓reduceIte] at hInv; omega
      refine ⟨⟨pos + 1, acc + 1, _, _, by omega, by omega, rfl, hInv', rfl⟩, ?_⟩
      dsimp only [μ]
      rw [UInt32.toNat_ofNat_of_lt' (by omega), UInt32.toNat_ofNat_of_lt' (by omega)]; omega

/-! ## Section 4: Search & comparison operations (`posOf`, `offsetOfPos`, `contains`, `memcmpStr`) and `scaledCount` OOM -/

/-- `ResidentString.scaledCountFunction` marks OOM (`oomFrontierMark`) and traps when
`cnt * w ≥ UInt32.size` for `w ∈ {2, 3, 4}`. -/
theorem scaledCount_oom_runs {sm : Fir.Wasm.Module} {n : Wasm.Module} {idx oomIdx g : Nat}
    {gf gOom : Wasm.Function} {b : Wasm.Store Unit} {cnt w : Nat} {tail : List Wasm.Value}
    (hClosed : n.imports = [])
    (hOomCall : FirTalos.callIndex? sm (.declaration ResidentAllocator.oomTrapName) = some oomIdx)
    (hAdapt : FirTalos.function sm ResidentString.scaledCountFunction = .ok gf)
    (hFound : n.funcs[idx]? = some gf)
    (hOomAdapt : FirTalos.function sm (ResidentAllocator.oomTrapFunction g) = .ok gOom)
    (hOomFound : n.funcs[oomIdx]? = some gOom)
    (hGlobal : ∃ v, b.globals.globals[g]? = some v)
    (hW : w = 2 ∨ w = 3 ∨ w = 4)
    (hCntLt : cnt < UInt32.size)
    (hOv : UInt32.size ≤ cnt * w) :
    ∃ N, ∀ fuel ≥ N,
      Wasm.run fuel n idx b ([.i32 (UInt32.ofNat w), .i32 (UInt32.ofNat cnt)] ++ tail) {} =
        .Trap (FirTalos.Concrete.ResidentAllocator.setFrontierStore b g
          ResidentAllocator.oomFrontierMark) "unreachable" := by
  have hBody : gf.body = [
      .localGet 1, .const 1, .eq, .iff 0 0 [.localGet 0, .ret] [
        .localGet 1, .const 2, .eq, .iff 0 0 [
          .localGet 0, .localGet 0, .add, .localSet 2,
          .localGet 2, .localGet 0, .ltU, .iff 0 0 [.call oomIdx] [],
          .localGet 2, .ret] [
        .localGet 1, .const 3, .eq, .iff 0 0 [
          .localGet 0, .localGet 0, .add, .localSet 2,
          .localGet 2, .localGet 0, .ltU, .iff 0 0 [.call oomIdx] [],
          .localGet 2, .localGet 0, .add, .localSet 3,
          .localGet 3, .localGet 2, .ltU, .iff 0 0 [.call oomIdx] [],
          .localGet 3, .ret] [
        .localGet 1, .const 4, .eq, .iff 0 0 [
          .localGet 0, .localGet 0, .add, .localSet 2,
          .localGet 2, .localGet 0, .ltU, .iff 0 0 [.call oomIdx] [],
          .localGet 2, .localGet 2, .add, .localSet 3,
          .localGet 3, .localGet 2, .ltU, .iff 0 0 [.call oomIdx] [],
          .localGet 3, .ret] [.unreachable]]]]] ++
      FirTalos.functionTerminal sm ResidentString.scaledCountFunction :=
    adapted_body_of_map [(ResidentAllocator.oomTrapName, oomIdx)] hAdapt (by simp [hOomCall]) rfl
  have hSig := FirTalos.Correctness.function_preserves_signature hAdapt
  have hNP : gf.numParams = 2 := by simp [Wasm.Function.numParams, hSig.1, ResidentString.scaledCountFunction]
  have hLoc : gf.locals = [.i32, .i32] := by rw [hSig.2.1]; rfl
  have hOom := oomTrap_traps hClosed hOomAdapt hOomFound hGlobal (args := [])
  refine run_trap_of_wp_closed hClosed hFound ?_
  rw [hBody]
  have hInitEq : gf.toLocals ((([Wasm.Value.i32 (UInt32.ofNat w), .i32 (UInt32.ofNat cnt)] ++ tail) : List Wasm.Value).take gf.numParams).reverse =
      { params := [.i32 (UInt32.ofNat cnt), .i32 (UInt32.ofNat w)],
        locals := [.i32 0, .i32 0], values := [] } := by
    simp [Wasm.Function.toLocals, hNP, hLoc, Wasm.ValueType.zero]
  rw [hInitEq]
  have hU32 : UInt32.size = 4294967296 := rfl
  rcases hW with rfl | rfl | rfl
  · have hLt : UInt32.ofNat cnt + UInt32.ofNat cnt < UInt32.ofNat cnt := by
      change (UInt32.ofNat cnt + UInt32.ofNat cnt).toNat < (UInt32.ofNat cnt).toNat
      rw [UInt32.toNat_add, UInt32.toNat_ofNat_of_lt' hCntLt]
      have hMod : (cnt + cnt) % 2 ^ 32 = cnt + cnt - 2 ^ 32 := by
        rw [Nat.mod_eq_sub_mod (by omega), Nat.mod_eq_of_lt (by omega)]
      rw [hMod]; omega
    simp only [List.cons_append, Wasm.wp_localGet_cons, Wasm.wp_const_cons, Wasm.wp_eq_cons,
      Wasm.Locals.get, List.length_cons, List.length_nil, show 1 < 2 by decide, ↓reduceIte,
      List.getElem?_cons_zero, List.getElem?_cons_succ]
    apply Wasm.wp_iff_cons rfl; rw [ite_eq_right (by decide)]
    simp only [Wasm.wp_localGet_cons, Wasm.wp_const_cons, Wasm.wp_eq_cons, Wasm.Locals.get,
      List.length_cons, List.length_nil, show 1 < 2 by decide, ↓reduceIte,
      List.getElem?_cons_succ, List.getElem?_cons_zero]
    apply Wasm.wp_iff_cons rfl; rw [ite_eq_left (by decide)]
    simp only [Wasm.wp_localGet_cons, Wasm.wp_add_cons, Wasm.wp_localSet_cons, Wasm.wp_ltU_cons,
      Wasm.Locals.get, Wasm.Locals.set?, List.length_cons, List.length_nil,
      Nat.reduceAdd, Nat.reduceSub, Nat.reduceLT, ↓reduceIte,
      List.getElem?_cons_zero, List.set_cons_zero, hLt]
    apply Wasm.wp_iff_cons rfl; rw [ite_eq_left (by decide)]
    exact wp_call_trap hOom rfl
  · simp only [List.cons_append, Wasm.wp_localGet_cons, Wasm.wp_const_cons, Wasm.wp_eq_cons,
      Wasm.Locals.get, List.length_cons, List.length_nil, show 1 < 2 by decide, ↓reduceIte,
      List.getElem?_cons_zero, List.getElem?_cons_succ]
    apply Wasm.wp_iff_cons rfl; rw [ite_eq_right (by decide)]
    simp only [Wasm.wp_localGet_cons, Wasm.wp_const_cons, Wasm.wp_eq_cons, Wasm.Locals.get,
      List.length_cons, List.length_nil, show 1 < 2 by decide, ↓reduceIte,
      List.getElem?_cons_succ, List.getElem?_cons_zero]
    apply Wasm.wp_iff_cons rfl; rw [ite_eq_right (by decide)]
    simp only [Wasm.wp_localGet_cons, Wasm.wp_const_cons, Wasm.wp_eq_cons, Wasm.Locals.get,
      List.length_cons, List.length_nil, show 1 < 2 by decide, ↓reduceIte,
      List.getElem?_cons_succ, List.getElem?_cons_zero]
    apply Wasm.wp_iff_cons rfl; rw [ite_eq_left (by decide)]
    simp only [Wasm.wp_localGet_cons, Wasm.wp_add_cons, Wasm.wp_localSet_cons, Wasm.wp_ltU_cons,
      Wasm.Locals.get, Wasm.Locals.set?, List.length_cons, List.length_nil,
      Nat.reduceAdd, Nat.reduceSub, Nat.reduceLT, ↓reduceIte,
      List.getElem?_cons_zero, List.set_cons_zero]
    apply Wasm.wp_iff_cons rfl
    by_cases hOv1 : UInt32.size ≤ cnt + cnt
    · have hLt1 : UInt32.ofNat cnt + UInt32.ofNat cnt < UInt32.ofNat cnt := by
        change (UInt32.ofNat cnt + UInt32.ofNat cnt).toNat < (UInt32.ofNat cnt).toNat
        rw [UInt32.toNat_add, UInt32.toNat_ofNat_of_lt' hCntLt]
        have hMod : (cnt + cnt) % 2 ^ 32 = cnt + cnt - 2 ^ 32 := by
          rw [Nat.mod_eq_sub_mod (by omega), Nat.mod_eq_of_lt (by omega)]
        rw [hMod]; omega
      rw [ite_eq_left hLt1, ite_eq_left (by decide)]
      exact wp_call_trap hOom rfl
    · have hAdd2 : UInt32.ofNat cnt + UInt32.ofNat cnt = UInt32.ofNat (cnt * 2) := by
        apply UInt32.toNat_inj.mp
        rw [UInt32.toNat_add, UInt32.toNat_ofNat_of_lt' hCntLt,
          UInt32.toNat_ofNat_of_lt' (by omega), Nat.mod_eq_of_lt (by omega)]; omega
      have hNoOv1 : ¬ (UInt32.ofNat cnt + UInt32.ofNat cnt < UInt32.ofNat cnt) := by
        rw [hAdd2]; change ¬ (UInt32.ofNat (cnt * 2)).toNat < (UInt32.ofNat cnt).toNat
        rw [UInt32.toNat_ofNat_of_lt' (by omega), UInt32.toNat_ofNat_of_lt' hCntLt]; omega
      have hLt2 : UInt32.ofNat cnt + UInt32.ofNat (cnt * 2) < UInt32.ofNat (cnt * 2) := by
        change (UInt32.ofNat cnt + UInt32.ofNat (cnt * 2)).toNat < (UInt32.ofNat (cnt * 2)).toNat
        rw [UInt32.toNat_add, UInt32.toNat_ofNat_of_lt' hCntLt, UInt32.toNat_ofNat_of_lt' (by omega)]
        have hMod : (cnt + cnt * 2) % 2 ^ 32 = cnt + cnt * 2 - 2 ^ 32 := by
          rw [Nat.mod_eq_sub_mod (by omega), Nat.mod_eq_of_lt (by omega)]
        rw [hMod]; omega
      rw [ite_eq_right hNoOv1, ite_eq_right (by decide)]
      simp only [Wasm.wp_nil, List.take_zero, List.drop_zero, List.nil_append,
        Wasm.wp_localGet_cons, Wasm.wp_add_cons, Wasm.wp_localSet_cons, Wasm.wp_ltU_cons,
        Wasm.Locals.get, Wasm.Locals.set?, List.length_cons, List.length_nil,
        Nat.reduceAdd, Nat.reduceSub, Nat.reduceLT, ↓reduceIte,
        List.getElem?_cons_zero, List.getElem?_cons_succ, List.set_cons_zero, List.set_cons_succ,
        hAdd2, hLt2]
      apply Wasm.wp_iff_cons rfl; rw [ite_eq_left (by decide)]
      exact wp_call_trap hOom rfl
  · simp only [List.cons_append, Wasm.wp_localGet_cons, Wasm.wp_const_cons, Wasm.wp_eq_cons,
      Wasm.Locals.get, List.length_cons, List.length_nil, show 1 < 2 by decide, ↓reduceIte,
      List.getElem?_cons_zero, List.getElem?_cons_succ]
    apply Wasm.wp_iff_cons rfl; rw [ite_eq_right (by decide)]
    simp only [Wasm.wp_localGet_cons, Wasm.wp_const_cons, Wasm.wp_eq_cons, Wasm.Locals.get,
      List.length_cons, List.length_nil, show 1 < 2 by decide, ↓reduceIte,
      List.getElem?_cons_succ, List.getElem?_cons_zero]
    apply Wasm.wp_iff_cons rfl; rw [ite_eq_right (by decide)]
    simp only [Wasm.wp_localGet_cons, Wasm.wp_const_cons, Wasm.wp_eq_cons, Wasm.Locals.get,
      List.length_cons, List.length_nil, show 1 < 2 by decide, ↓reduceIte,
      List.getElem?_cons_succ, List.getElem?_cons_zero]
    apply Wasm.wp_iff_cons rfl; rw [ite_eq_right (by decide)]
    simp only [Wasm.wp_localGet_cons, Wasm.wp_const_cons, Wasm.wp_eq_cons, Wasm.Locals.get,
      List.length_cons, List.length_nil, show 1 < 2 by decide, ↓reduceIte,
      List.getElem?_cons_succ, List.getElem?_cons_zero]
    apply Wasm.wp_iff_cons rfl; rw [ite_eq_left (by decide)]
    simp only [Wasm.wp_localGet_cons, Wasm.wp_add_cons, Wasm.wp_localSet_cons, Wasm.wp_ltU_cons,
      Wasm.Locals.get, Wasm.Locals.set?, List.length_cons, List.length_nil,
      Nat.reduceAdd, Nat.reduceSub, Nat.reduceLT, ↓reduceIte,
      List.getElem?_cons_zero, List.set_cons_zero]
    apply Wasm.wp_iff_cons rfl
    by_cases hOv1 : UInt32.size ≤ cnt + cnt
    · have hLt1 : UInt32.ofNat cnt + UInt32.ofNat cnt < UInt32.ofNat cnt := by
        change (UInt32.ofNat cnt + UInt32.ofNat cnt).toNat < (UInt32.ofNat cnt).toNat
        rw [UInt32.toNat_add, UInt32.toNat_ofNat_of_lt' hCntLt]
        have hMod : (cnt + cnt) % 2 ^ 32 = cnt + cnt - 2 ^ 32 := by
          rw [Nat.mod_eq_sub_mod (by omega), Nat.mod_eq_of_lt (by omega)]
        rw [hMod]; omega
      rw [ite_eq_left hLt1, ite_eq_left (by decide)]
      exact wp_call_trap hOom rfl
    · have hAdd2 : UInt32.ofNat cnt + UInt32.ofNat cnt = UInt32.ofNat (cnt * 2) := by
        apply UInt32.toNat_inj.mp
        rw [UInt32.toNat_add, UInt32.toNat_ofNat_of_lt' hCntLt,
          UInt32.toNat_ofNat_of_lt' (by omega), Nat.mod_eq_of_lt (by omega)]; omega
      have hNoOv1 : ¬ (UInt32.ofNat cnt + UInt32.ofNat cnt < UInt32.ofNat cnt) := by
        rw [hAdd2]; change ¬ (UInt32.ofNat (cnt * 2)).toNat < (UInt32.ofNat cnt).toNat
        rw [UInt32.toNat_ofNat_of_lt' (by omega), UInt32.toNat_ofNat_of_lt' hCntLt]; omega
      have hLt2 : UInt32.ofNat (cnt * 2) + UInt32.ofNat (cnt * 2) < UInt32.ofNat (cnt * 2) := by
        change (UInt32.ofNat (cnt * 2) + UInt32.ofNat (cnt * 2)).toNat < (UInt32.ofNat (cnt * 2)).toNat
        rw [UInt32.toNat_add, UInt32.toNat_ofNat_of_lt' (by omega)]
        have hMod : (cnt * 2 + cnt * 2) % 2 ^ 32 = cnt * 2 + cnt * 2 - 2 ^ 32 := by
          rw [Nat.mod_eq_sub_mod (by omega), Nat.mod_eq_of_lt (by omega)]
        rw [hMod]; omega
      rw [ite_eq_right hNoOv1, ite_eq_right (by decide)]
      simp only [Wasm.wp_nil, List.take_zero, List.drop_zero, List.nil_append,
        Wasm.wp_localGet_cons, Wasm.wp_add_cons, Wasm.wp_localSet_cons, Wasm.wp_ltU_cons,
        Wasm.Locals.get, Wasm.Locals.set?, List.length_cons, List.length_nil,
        Nat.reduceAdd, Nat.reduceSub, Nat.reduceLT, ↓reduceIte,
        List.getElem?_cons_zero, List.getElem?_cons_succ, List.set_cons_zero, List.set_cons_succ,
        hAdd2, hLt2]
      apply Wasm.wp_iff_cons rfl; rw [ite_eq_left (by decide)]
      exact wp_call_trap hOom rfl

private theorem wrap_extendUI32_self (v : UInt32) :
    UInt32.ofNat ((UInt64.ofNat v.toNat).toNat % 2 ^ 32) = v := by
  apply UInt32.toNat_inj.mp
  have hLt : v.toNat < 2 ^ 32 := v.toNat_lt
  have hLt64 : v.toNat < UInt64.size := by change v.toNat < 2 ^ 64; omega
  rw [UInt64.toNat_ofNat_of_lt' hLt64, Nat.mod_eq_of_lt hLt, UInt32.toNat_ofNat_of_lt' hLt]

/-- `ResidentString.posOfFunction` (`String.Internal.posOf`) finds the first UTF-8 byte offset of
`c` in `s`, **decrements the owned `source` string via `ResidentRelease.decrementOnceName`**
(verifying `FIR-BUG-wasm-none-string-posof-offsetofpos-leak`), and encodes the resulting byte
offset via `makeNatural32Name`. -/
theorem posOf_runs {sm : Fir.Wasm.Module} {n : Wasm.Module}
    {idx valIdx encIdx lenIdx findIdx decIdx makeNatIdx : Nat}
    {gf gEnc gLen gFind : Wasm.Function}
    {b b1 b2 : Wasm.Store Unit} {wStr : Word32} {s : String} {hdr : Header}
    {c : Char} {resWord : UInt32} {tail : List Wasm.Value}
    (hClosed : n.imports = [])
    (hValCall : FirTalos.callIndex? sm (.declaration ResidentString.validateName) = some valIdx)
    (hEncCall : FirTalos.callIndex? sm (.declaration ResidentString.encodeCodePointName) = some encIdx)
    (hLenCall : FirTalos.callIndex? sm (.declaration ResidentString.byteLengthName) = some lenIdx)
    (hFindCall : FirTalos.callIndex? sm (.declaration ResidentString.findCodePointName) = some findIdx)
    (hDecCall : FirTalos.callIndex? sm (.declaration ResidentRelease.decrementOnceName) = some decIdx)
    (hMakeCall : FirTalos.callIndex? sm (.declaration ResidentString.makeNatural32Name) = some makeNatIdx)
    (hAdapt : FirTalos.function sm ResidentString.posOfFunction = .ok gf)
    (hFound : n.funcs[idx]? = some gf)
    (hValRun : ∀ vs, Wasm.TerminatesWith {} n valIdx b (.i32 (UInt32.ofNat wStr.value) :: vs)
      (fun b' out => b' = b ∧ out = vs))
    (hEncAdapt : FirTalos.function sm ResidentString.encodeCodePointFunction = .ok gEnc)
    (hEncFound : n.funcs[encIdx]? = some gEnc)
    (hLenAdapt : FirTalos.function sm ResidentString.byteLengthFunction = .ok gLen)
    (hLenFound : n.funcs[lenIdx]? = some gLen)
    (hFindAdapt : FirTalos.function sm ResidentString.findCodePointFunction = .ok gFind)
    (hFindFound : n.funcs[findIdx]? = some gFind)
    (hStr : StringHeaderAt b.mem wStr s hdr)
    (hDecRun : Wasm.TerminatesWith {} n decIdx b [.i32 1, .i32 (UInt32.ofNat wStr.value)]
      (fun st' vs => st' = b1 ∧ vs = []))
    (hMakeRun : let enc := wasmEncodeChar c
      Wasm.TerminatesWith {} n makeNatIdx b1
        [.i32 (UInt32.ofNat (wasmFindCodePoint (stringUtf8Bytes s) enc.1 enc.2.1 enc.2.2.1 enc.2.2.2.1 enc.2.2.2.2 0))]
        (fun st' vs => st' = b2 ∧ vs = [.i32 resWord])) :
    Wasm.TerminatesWith {} n idx b ([.i32 c.val, .i32 (UInt32.ofNat wStr.value)] ++ tail)
      (fun b' out => b' = b2 ∧ out = .i32 resWord :: tail) := by
  have hBody : gf.body = [
      .localGet 0, .call valIdx,
      .localGet 1, .call encIdx,
      .localSet 9, .localSet 8, .localSet 7, .localSet 6, .localSet 5,
      .localGet 0, .call lenIdx, .localSet 11,
      .localGet 0, .localGet 11, .const 0, .localGet 5, .localGet 6, .localGet 7, .localGet 8, .localGet 9,
      .call findIdx, .localSet 11,
      .localGet 0, .extendUI32, .wrapI64, .localSet 10] ++
      checkedDecProg 10 decIdx ++ [
      .localGet 11, .call makeNatIdx, .ret] ++
      FirTalos.functionTerminal sm ResidentString.posOfFunction :=
    adapted_ba_body [
      (ResidentString.validateName, valIdx),
      (ResidentString.encodeCodePointName, encIdx),
      (ResidentString.byteLengthName, lenIdx),
      (ResidentString.findCodePointName, findIdx),
      (ResidentRelease.decrementOnceName, decIdx),
      (ResidentString.makeNatural32Name, makeNatIdx)] hAdapt
      (by simp [hValCall, hEncCall, hLenCall, hFindCall, hDecCall, hMakeCall]) rfl
  have hSig := FirTalos.Correctness.function_preserves_signature hAdapt
  have hNP : gf.numParams = 2 := by simp [Wasm.Function.numParams, hSig.1, ResidentString.posOfFunction]
  have hNR : gf.results.length = 1 := by simp [hSig.2.2, ResidentString.posOfFunction]
  have hLoc : gf.locals = List.replicate 10 .i32 := by rw [hSig.2.1]; rfl
  have hEven : (1 : UInt32) &&& UInt32.ofNat wStr.value ≠ 1 := by
    intro h1
    have hAlign := hStr.live.aligned
    have hM : (UInt32.ofNat wStr.value &&& UInt32.ofNat (target.heapAlignment - 1)).toNat = 0 := by
      rw [hAlign]; rfl
    rw [UInt32.toNat_and, show (UInt32.ofNat (target.heapAlignment - 1)).toNat = 7 by decide,
      show (7 : Nat) = 2 ^ 3 - 1 by decide, Nat.and_two_pow_sub_one_eq_mod] at hM
    have hE := congrArg UInt32.toNat h1
    rw [UInt32.toNat_and, show (1 : UInt32).toNat = 1 by decide, Nat.and_comm,
      Nat.and_two_pow_sub_one_eq_mod _ 1] at hE
    omega
  have hNe0 : UInt32.ofNat wStr.value ≠ 0 := by
    intro h0; have := hStr.live.base; rw [h0] at this; unfold heapBase at this; simp at this
  have hWRange : 1 ≤ (wasmEncodeChar c).1 ∧ (wasmEncodeChar c).1 ≤ 4 := by
    unfold wasmEncodeChar; dsimp only; split <;> [omega; split <;> [omega; split <;> omega]]
  refine terminatesWith_of_wp_closed hClosed hFound ?_
  rw [hBody]
  have hInitEq : gf.toLocals ((([Wasm.Value.i32 c.val, .i32 (UInt32.ofNat wStr.value)] ++ tail) : List Wasm.Value).take gf.numParams).reverse =
      { params := [.i32 (UInt32.ofNat wStr.value), .i32 c.val],
        locals := List.replicate 10 (.i32 0), values := [] } := by
    simp [Wasm.Function.toLocals, hNP, hLoc, Wasm.ValueType.zero]
  rw [hInitEq]
  simp only [List.append_assoc, List.cons_append, List.nil_append, List.replicate]
  simp only [Wasm.wp_localGet_cons, Wasm.Locals.get, List.length_cons, List.length_nil,
    show 0 < 2 by decide, ↓reduceIte, List.getElem?_cons_zero]
  refine Wasm.wp_call_tw (hValRun []) ?_; rintro b' _ ⟨rfl, rfl⟩
  simp only [Wasm.wp_localGet_cons, Wasm.Locals.get, List.length_cons, List.length_nil,
    show 1 < 2 by decide, ↓reduceIte, List.getElem?_cons_succ, List.getElem?_cons_zero]
  refine Wasm.wp_call_tw (encodeCodePoint_runs hClosed hEncAdapt hEncFound (c := c) (tail := [])) ?_
  rintro b' _ ⟨rfl, rfl⟩
  simp only [Wasm.wp_localSet_cons, Wasm.wp_localGet_cons, Wasm.Locals.set?, Wasm.Locals.get,
    List.length_cons, List.length_nil, Nat.reduceAdd, Nat.reduceSub, Nat.reduceLT, ↓reduceIte,
    List.set_cons_zero, List.set_cons_succ, List.getElem?_cons_zero]
  refine Wasm.wp_call_tw (byteLength_runs hClosed hLenAdapt hLenFound ⟨hdr, hStr⟩ (tail := [])) ?_
  rintro b' _ ⟨rfl, rfl⟩
  simp only [Wasm.wp_localSet_cons, Wasm.wp_localGet_cons, Wasm.wp_const_cons, Wasm.Locals.set?,
    Wasm.Locals.get, List.length_cons, List.length_nil, Nat.reduceAdd, Nat.reduceSub, Nat.reduceLT,
    ↓reduceIte, List.set_cons_zero, List.set_cons_succ, List.getElem?_cons_zero, List.getElem?_cons_succ]
  refine Wasm.wp_call_tw (findCodePoint_runs hClosed hFindAdapt hFindFound hStr hWRange (Nat.zero_le _) (tail := [])) ?_
  rintro b' _ ⟨rfl, rfl⟩
  simp only [Wasm.wp_localSet_cons, Wasm.wp_localGet_cons, Wasm.wp_extendUI32_cons, Wasm.wp_wrapI64_cons,
    wrap_extendUI32_self, Wasm.Locals.set?, Wasm.Locals.get, List.length_cons, List.length_nil,
    Nat.reduceAdd, Nat.reduceSub, Nat.reduceLT, ↓reduceIte,
    List.set_cons_zero, List.set_cons_succ, List.getElem?_cons_zero]
  refine wp_checkedDec (valIdx := 10) (decIdx := decIdx) (val := UInt32.ofNat wStr.value) (st' := b1)
    rfl (.inr ⟨hEven, hNe0, hDecRun⟩) ?_
  simp only [Wasm.wp_localGet_cons, Wasm.Locals.get, List.length_cons, List.length_nil,
    Nat.reduceAdd, Nat.reduceSub, Nat.reduceLT, ↓reduceIte,
    List.getElem?_cons_zero, List.getElem?_cons_succ]
  refine Wasm.wp_call_tw hMakeRun ?_; rintro b' _ ⟨rfl, rfl⟩
  simp only [Wasm.wp_ret_cons, FirTalos.Correctness.FunctionBodyPost, hNP, hNR,
    List.drop_succ_cons, List.drop_zero, List.take_succ_cons, List.take_zero,
    List.cons_append, List.nil_append]
  exact ⟨trivial, trivial⟩

/-- `ResidentString.offsetOfPosFunction` (`String.Internal.offsetOfPos`) works for **ALL**
canonical `Nat` positions `pos` (immediate, 1-limb `< 2^32`, 1-limb `[2^32, 2^64)`, AND multi-limb
`pos ≥ 2^64`), clamps to `min pos s.utf8ByteSize`, counts UTF-8 code points in that prefix,
**decrements BOTH owned `source` and owned `position`** (verifying
`FIR-BUG-wasm-none-string-posof-offsetofpos-leak`), and encodes the count via `makeNatural32Name`. -/
theorem offsetOfPos_runs {sm : Fir.Wasm.Module} {n : Wasm.Module}
    {idx valStrIdx bigValIdx bigCntIdx lowIdx highIdx lenIdx cntLeadIdx decIdx makeNatIdx : Nat}
    {gf gLen gCntLead : Wasm.Function}
    {b b1 b2 b3 : Wasm.Store Unit} {wStr wPos : Word32} {s : String} {hdr : Header}
    {pos limbCnt : Nat} {resWord : UInt32} {tail : List Wasm.Value}
    (hClosed : n.imports = [])
    (hValStrCall : FirTalos.callIndex? sm (.declaration ResidentString.validateName) = some valStrIdx)
    (hBigValCall : FirTalos.callIndex? sm (.declaration ResidentBigNumeric.validateNaturalName) = some bigValIdx)
    (hBigCntCall : FirTalos.callIndex? sm (.declaration ResidentBigNumeric.naturalCountName) = some bigCntIdx)
    (hLowCall : FirTalos.callIndex? sm (.declaration ResidentNumeric.naturalLowName) = some lowIdx)
    (hHighCall : FirTalos.callIndex? sm (.declaration ResidentNumeric.naturalHighName) = some highIdx)
    (hLenCall : FirTalos.callIndex? sm (.declaration ResidentString.byteLengthName) = some lenIdx)
    (hCntLeadCall : FirTalos.callIndex? sm (.declaration ResidentString.countLeadingName) = some cntLeadIdx)
    (hDecCall : FirTalos.callIndex? sm (.declaration ResidentRelease.decrementOnceName) = some decIdx)
    (hMakeCall : FirTalos.callIndex? sm (.declaration ResidentString.makeNatural32Name) = some makeNatIdx)
    (hAdapt : FirTalos.function sm ResidentString.offsetOfPosFunction = .ok gf)
    (hFound : n.funcs[idx]? = some gf)
    (hValStrRun : ∀ vs, Wasm.TerminatesWith {} n valStrIdx b (.i32 (UInt32.ofNat wStr.value) :: vs)
      (fun b' out => b' = b ∧ out = vs))
    (hBigValRun : ∀ vs, Wasm.TerminatesWith {} n bigValIdx b (.i32 (UInt32.ofNat wPos.value) :: vs)
      (fun b' out => b' = b ∧ out = vs))
    (hBigCntRun : ∀ vs, Wasm.TerminatesWith {} n bigCntIdx b (.i32 (UInt32.ofNat wPos.value) :: vs)
      (fun b' out => b' = b ∧ out = .i32 (UInt32.ofNat limbCnt) :: vs))
    (hLimbs : (limbCnt ≤ 1 ∧ pos < UInt64.size ∧
        (∀ vs, Wasm.TerminatesWith {} n lowIdx b (.i32 (UInt32.ofNat wPos.value) :: vs)
          (fun b' out => b' = b ∧ out = .i32 (UInt32.ofNat (pos % UInt32.size)) :: vs)) ∧
        (∀ vs, Wasm.TerminatesWith {} n highIdx b (.i32 (UInt32.ofNat wPos.value) :: vs)
          (fun b' out => b' = b ∧ out = .i32 (UInt32.ofNat (pos / UInt32.size)) :: vs))) ∨
      (2 ≤ limbCnt ∧ limbCnt < UInt32.size ∧ UInt64.size ≤ pos))
    (hLenAdapt : FirTalos.function sm ResidentString.byteLengthFunction = .ok gLen)
    (hLenFound : n.funcs[lenIdx]? = some gLen)
    (hCntLeadAdapt : FirTalos.function sm ResidentString.countLeadingFunction = .ok gCntLead)
    (hCntLeadFound : n.funcs[cntLeadIdx]? = some gCntLead)
    (hStr : StringHeaderAt b.mem wStr s hdr)
    (hDecStrRun : Wasm.TerminatesWith {} n decIdx b [.i32 1, .i32 (UInt32.ofNat wStr.value)]
      (fun st' vs => st' = b1 ∧ vs = []))
    (hDecPosStep : (((1 : UInt32) &&& UInt32.ofNat wPos.value = 1 ∨ UInt32.ofNat wPos.value = 0) ∧ b2 = b1) ∨
      ((1 : UInt32) &&& UInt32.ofNat wPos.value ≠ 1 ∧ UInt32.ofNat wPos.value ≠ 0 ∧
        Wasm.TerminatesWith {} n decIdx b1 [.i32 1, .i32 (UInt32.ofNat wPos.value)]
          (fun st' vs => st' = b2 ∧ vs = [])))
    (hMakeRun : Wasm.TerminatesWith {} n makeNatIdx b2
      [.i32 (UInt32.ofNat (wasmOffsetOfPos (stringUtf8Bytes s) pos))]
      (fun st' vs => st' = b3 ∧ vs = [.i32 resWord])) :
    Wasm.TerminatesWith {} n idx b ([.i32 (UInt32.ofNat wPos.value), .i32 (UInt32.ofNat wStr.value)] ++ tail)
      (fun b' out => b' = b3 ∧ out = .i32 resWord :: tail) := by
  have hBody : gf.body = [
      .localGet 0, .call valStrIdx,
      .localGet 1, .call bigValIdx,
      .const 1, .localGet 1, .call bigCntIdx, .ltU,
      .iff 0 0
        [.const 0, .localSet 7, .const 1, .localSet 8]
        [.localGet 1, .call lowIdx, .localSet 7, .localGet 1, .call highIdx, .localSet 8],
      .localGet 0, .call lenIdx, .localSet 6,
      .localGet 8, .iff 0 0
        [.localGet 6, .localSet 9]
        [.localGet 6, .localGet 7, .ltU, .iff 0 0 [.localGet 6, .localSet 9] [.localGet 7, .localSet 9]],
      .localGet 0, .const (UInt32.ofNat headerBytes), .add, .localGet 9, .call cntLeadIdx, .localSet 9,
      .localGet 0, .extendUI32, .wrapI64, .localSet 5] ++
      checkedDecProg 5 decIdx ++
      checkedDecProg 1 decIdx ++ [
      .localGet 9, .call makeNatIdx, .ret] ++
      FirTalos.functionTerminal sm ResidentString.offsetOfPosFunction :=
    adapted_ba_body [
      (ResidentString.validateName, valStrIdx),
      (ResidentBigNumeric.validateNaturalName, bigValIdx),
      (ResidentBigNumeric.naturalCountName, bigCntIdx),
      (ResidentNumeric.naturalLowName, lowIdx),
      (ResidentNumeric.naturalHighName, highIdx),
      (ResidentString.byteLengthName, lenIdx),
      (ResidentString.countLeadingName, cntLeadIdx),
      (ResidentRelease.decrementOnceName, decIdx),
      (ResidentString.makeNatural32Name, makeNatIdx)] hAdapt
      (by simp [hValStrCall, hBigValCall, hBigCntCall, hLowCall, hHighCall,
        hLenCall, hCntLeadCall, hDecCall, hMakeCall]) rfl
  have hSig := FirTalos.Correctness.function_preserves_signature hAdapt
  have hNP : gf.numParams = 2 := by simp [Wasm.Function.numParams, hSig.1, ResidentString.offsetOfPosFunction]
  have hNR : gf.results.length = 1 := by simp [hSig.2.2, ResidentString.offsetOfPosFunction]
  have hLoc : gf.locals = List.replicate 8 .i32 := by rw [hSig.2.1]; rfl
  have hU32 : UInt32.size = 4294967296 := rfl
  have hU64 : UInt64.size = 18446744073709551616 := rfl
  have hHdr : headerBytes = 32 := rfl
  have hAlg : target.heapAlignment = 8 := rfl
  have hLenFits := hStr.lenFits
  have hEven : (1 : UInt32) &&& UInt32.ofNat wStr.value ≠ 1 := by
    intro h1
    have hAlign := hStr.live.aligned
    have hM : (UInt32.ofNat wStr.value &&& UInt32.ofNat (target.heapAlignment - 1)).toNat = 0 := by
      rw [hAlign]; rfl
    rw [UInt32.toNat_and, show (UInt32.ofNat (target.heapAlignment - 1)).toNat = 7 by decide,
      show (7 : Nat) = 2 ^ 3 - 1 by decide, Nat.and_two_pow_sub_one_eq_mod] at hM
    have hE := congrArg UInt32.toNat h1
    rw [UInt32.toNat_and, show (1 : UInt32).toNat = 1 by decide, Nat.and_comm,
      Nat.and_two_pow_sub_one_eq_mod _ 1] at hE
    omega
  have hNe0 : UInt32.ofNat wStr.value ≠ 0 := by
    intro h0; have := hStr.live.base; rw [h0] at this; unfold heapBase at this; simp at this
  have hBsLen : (stringUtf8Bytes s).length = s.utf8ByteSize := stringUtf8Bytes_length s
  have hTail : ∀ (loVal hiVal : UInt32) (lim : Nat),
      lim = min pos s.utf8ByteSize →
      Wasm.wp n
        ([.localGet 0, .const (UInt32.ofNat headerBytes), .add, .localGet 9, .call cntLeadIdx, .localSet 9,
          .localGet 0, .extendUI32, .wrapI64, .localSet 5] ++
          checkedDecProg 5 decIdx ++
          checkedDecProg 1 decIdx ++ [
          .localGet 9, .call makeNatIdx, .ret] ++
          FirTalos.functionTerminal sm ResidentString.offsetOfPosFunction)
        (FirTalos.Correctness.FunctionBodyPost gf
          ([.i32 (UInt32.ofNat wPos.value), .i32 (UInt32.ofNat wStr.value)] ++ tail)
          (fun b' out => b' = b3 ∧ out = .i32 resWord :: tail))
        b
        { params := [.i32 (UInt32.ofNat wStr.value), .i32 (UInt32.ofNat wPos.value)],
          locals := [.i32 0, .i32 0, .i32 0, .i32 0, .i32 (UInt32.ofNat s.utf8ByteSize),
            .i32 loVal, .i32 hiVal, .i32 (UInt32.ofNat lim)], values := [] } {} := by
    intro loVal hiVal lim hLim
    have hLimLe : lim ≤ s.utf8ByteSize := by omega
    have hOffEq : ((stringUtf8Bytes s).take lim).countP (fun x => (x &&& 192) != 128) =
        wasmOffsetOfPos (stringUtf8Bytes s) pos := by
      unfold wasmOffsetOfPos; rw [hBsLen, hLim]
    simp only [List.append_assoc, List.cons_append, List.nil_append,
      Wasm.wp_localGet_cons, Wasm.wp_const_cons, Wasm.wp_add_cons, Wasm.Locals.get,
      List.length_cons, List.length_nil, Nat.reduceAdd, Nat.reduceSub, Nat.reduceLT, ↓reduceIte,
      List.getElem?_cons_zero, List.getElem?_cons_succ]
    rw [UInt32.add_comm (UInt32.ofNat headerBytes) (UInt32.ofNat wStr.value)]
    refine Wasm.wp_call_tw (countLeading_mem_runs hClosed hCntLeadAdapt hCntLeadFound hStr hLimLe (tail := [])) ?_
    rintro b' _ ⟨rfl, rfl⟩
    rw [hOffEq]
    simp only [Wasm.wp_localSet_cons, Wasm.wp_localGet_cons, Wasm.wp_extendUI32_cons, Wasm.wp_wrapI64_cons,
      wrap_extendUI32_self, Wasm.Locals.set?, Wasm.Locals.get, List.length_cons, List.length_nil,
      Nat.reduceAdd, Nat.reduceSub, Nat.reduceLT, ↓reduceIte,
      List.set_cons_zero, List.set_cons_succ, List.getElem?_cons_zero]
    refine wp_checkedDec (valIdx := 5) (decIdx := decIdx) (val := UInt32.ofNat wStr.value) (st' := b1)
      rfl (.inr ⟨hEven, hNe0, hDecStrRun⟩) ?_
    refine wp_checkedDec (valIdx := 1) (decIdx := decIdx) (val := UInt32.ofNat wPos.value) (st' := b2)
      rfl hDecPosStep ?_
    simp only [Wasm.wp_localGet_cons, Wasm.Locals.get, List.length_cons, List.length_nil,
      Nat.reduceAdd, Nat.reduceSub, Nat.reduceLT, ↓reduceIte,
      List.getElem?_cons_zero, List.getElem?_cons_succ]
    refine Wasm.wp_call_tw hMakeRun ?_; rintro b' _ ⟨rfl, rfl⟩
    simp only [Wasm.wp_ret_cons, FirTalos.Correctness.FunctionBodyPost, hNP, hNR,
      List.drop_succ_cons, List.drop_zero, List.take_succ_cons, List.take_zero,
      List.cons_append, List.nil_append]
    exact ⟨trivial, trivial⟩
  refine terminatesWith_of_wp_closed hClosed hFound ?_
  rw [hBody]
  have hInitEq : gf.toLocals ((([Wasm.Value.i32 (UInt32.ofNat wPos.value), .i32 (UInt32.ofNat wStr.value)] ++ tail) : List Wasm.Value).take gf.numParams).reverse =
      { params := [.i32 (UInt32.ofNat wStr.value), .i32 (UInt32.ofNat wPos.value)],
        locals := List.replicate 8 (.i32 0), values := [] } := by
    simp [Wasm.Function.toLocals, hNP, hLoc, Wasm.ValueType.zero]
  rw [hInitEq]
  simp only [List.append_assoc, List.cons_append, List.nil_append, List.replicate]
  simp only [Wasm.wp_localGet_cons, Wasm.Locals.get, List.length_cons, List.length_nil,
    show 0 < 2 by decide, ↓reduceIte, List.getElem?_cons_zero]
  refine Wasm.wp_call_tw (hValStrRun []) ?_; rintro b' _ ⟨rfl, rfl⟩
  simp only [Wasm.wp_localGet_cons, Wasm.Locals.get, List.length_cons, List.length_nil,
    show 1 < 2 by decide, ↓reduceIte, List.getElem?_cons_succ, List.getElem?_cons_zero]
  refine Wasm.wp_call_tw (hBigValRun []) ?_; rintro b' _ ⟨rfl, rfl⟩
  simp only [Wasm.wp_const_cons, Wasm.wp_localGet_cons, Wasm.Locals.get, List.length_cons,
    List.length_nil, show 1 < 2 by decide, ↓reduceIte, List.getElem?_cons_succ, List.getElem?_cons_zero]
  refine Wasm.wp_call_tw (hBigCntRun [.i32 1]) ?_; rintro b' _ ⟨rfl, rfl⟩
  simp only [Wasm.wp_ltU_cons]
  apply Wasm.wp_iff_cons rfl
  rcases hLimbs with ⟨hCntLe1, hPos64, hLowRun, hHighRun⟩ | ⟨hCntGe2, hCntLt32, hPosGe64⟩
  · have hNotGt1 : ¬ ((1 : UInt32) < UInt32.ofNat limbCnt) := by
      change ¬ (1 : UInt32).toNat < (UInt32.ofNat limbCnt).toNat
      rw [show (1 : UInt32).toNat = 1 by decide, UInt32.toNat_ofNat_of_lt' (by omega)]; omega
    rw [ite_eq_right hNotGt1, ite_eq_right (by decide)]
    simp only [Wasm.wp_localGet_cons, Wasm.Locals.get, List.length_cons, List.length_nil,
      show 1 < 2 by decide, ↓reduceIte, List.getElem?_cons_succ, List.getElem?_cons_zero]
    refine Wasm.wp_call_tw (hLowRun []) ?_; rintro b' _ ⟨rfl, rfl⟩
    simp only [Wasm.wp_localSet_cons, Wasm.wp_localGet_cons, Wasm.Locals.set?, Wasm.Locals.get,
      List.length_cons, List.length_nil, Nat.reduceAdd, Nat.reduceSub, Nat.reduceLT, ↓reduceIte,
      List.set_cons_zero, List.set_cons_succ, List.getElem?_cons_zero, List.getElem?_cons_succ]
    refine Wasm.wp_call_tw (hHighRun []) ?_; rintro b' _ ⟨rfl, rfl⟩
    simp only [Wasm.wp_localSet_cons, Wasm.wp_nil, Wasm.Locals.set?, List.length_cons, List.length_nil,
      Nat.reduceAdd, Nat.reduceSub, Nat.reduceLT, ↓reduceIte, List.set_cons_succ,
      List.take_zero, List.drop_zero, List.nil_append, List.getElem?_cons_zero]
    refine Wasm.wp_call_tw (byteLength_runs hClosed hLenAdapt hLenFound ⟨hdr, hStr⟩ (tail := [])) ?_
    rintro b' _ ⟨rfl, rfl⟩
    simp only [Wasm.wp_localSet_cons, Wasm.wp_localGet_cons, Wasm.Locals.set?, Wasm.Locals.get,
      List.length_cons, List.length_nil, Nat.reduceAdd, Nat.reduceSub, Nat.reduceLT, ↓reduceIte,
      List.set_cons_succ]
    apply Wasm.wp_iff_cons rfl
    by_cases hHi0 : pos / UInt32.size = 0
    · have hPos32 : pos < UInt32.size := by rw [hU32] at hHi0 ⊢; omega
      have hMod : pos % UInt32.size = pos := Nat.mod_eq_of_lt hPos32
      rw [hHi0, hMod, ite_eq_right (by decide)]
      simp only [Wasm.wp_localGet_cons, Wasm.wp_ltU_cons, Wasm.Locals.get, List.length_cons,
        List.length_nil, Nat.reduceAdd, Nat.reduceSub, Nat.reduceLT, ↓reduceIte,
        List.getElem?_cons_succ]
      apply Wasm.wp_iff_cons rfl
      have hLtIff : (UInt32.ofNat s.utf8ByteSize < UInt32.ofNat pos) ↔ s.utf8ByteSize < pos := by
        change (UInt32.ofNat s.utf8ByteSize).toNat < (UInt32.ofNat pos).toNat ↔ _
        rw [UInt32.toNat_ofNat_of_lt' (by omega), UInt32.toNat_ofNat_of_lt' hPos32]
      by_cases hClamp : s.utf8ByteSize < pos
      · rw [ite_eq_left (hLtIff.mpr hClamp), ite_eq_left (by decide)]
        simp only [Wasm.wp_localGet_cons, Wasm.wp_localSet_cons, Wasm.wp_nil, Wasm.Locals.get,
          Wasm.Locals.set?, List.length_cons, List.length_nil, Nat.reduceAdd, Nat.reduceSub,
          Nat.reduceLT, ↓reduceIte, List.getElem?_cons_zero, List.getElem?_cons_succ,
          List.set_cons_zero, List.set_cons_succ, List.take_zero, List.drop_zero, List.nil_append]
        simpa [List.append_assoc] using hTail (UInt32.ofNat pos) 0 s.utf8ByteSize (by omega)
      · rw [ite_eq_right (mt hLtIff.mp hClamp), ite_eq_right (by decide)]
        simp only [Wasm.wp_localGet_cons, Wasm.wp_localSet_cons, Wasm.wp_nil, Wasm.Locals.get,
          Wasm.Locals.set?, List.length_cons, List.length_nil, Nat.reduceAdd, Nat.reduceSub,
          Nat.reduceLT, ↓reduceIte, List.getElem?_cons_zero, List.getElem?_cons_succ,
          List.set_cons_zero, List.set_cons_succ, List.take_zero, List.drop_zero, List.nil_append]
        simpa [List.append_assoc] using hTail (UInt32.ofNat pos) 0 pos (by omega)
    · have hHiNe0 : UInt32.ofNat (pos / UInt32.size) ≠ 0 := by
        intro h0; have := congrArg UInt32.toNat h0
        rw [UInt32.toNat_ofNat_of_lt' (by rw [hU64] at hPos64; rw [hU32]; omega),
          show (0 : UInt32).toNat = 0 from rfl] at this; omega
      rw [ite_eq_left hHiNe0]
      simp only [Wasm.wp_localGet_cons, Wasm.wp_localSet_cons, Wasm.wp_nil, Wasm.Locals.get,
        Wasm.Locals.set?, List.length_cons, List.length_nil, Nat.reduceAdd, Nat.reduceSub,
        Nat.reduceLT, ↓reduceIte, List.getElem?_cons_zero, List.getElem?_cons_succ,
        List.set_cons_zero, List.set_cons_succ, List.take_zero, List.drop_zero, List.nil_append]
      have hPosGe32 : UInt32.size ≤ pos := by rw [hU32] at hHi0 ⊢; omega
      simpa [List.append_assoc] using
        hTail (UInt32.ofNat (pos % UInt32.size)) (UInt32.ofNat (pos / UInt32.size)) s.utf8ByteSize (by omega)
  · have hGt1 : (1 : UInt32) < UInt32.ofNat limbCnt := by
      change (1 : UInt32).toNat < (UInt32.ofNat limbCnt).toNat
      rw [show (1 : UInt32).toNat = 1 by decide, UInt32.toNat_ofNat_of_lt' hCntLt32]; omega
    rw [ite_eq_left hGt1, ite_eq_left (by decide)]
    simp only [Wasm.wp_const_cons, Wasm.wp_localSet_cons, Wasm.wp_nil, Wasm.Locals.set?,
      List.length_cons, List.length_nil, Nat.reduceAdd, Nat.reduceSub, Nat.reduceLT, ↓reduceIte,
      List.set_cons_zero, List.set_cons_succ, List.take_zero, List.drop_zero, List.nil_append,
      Wasm.wp_localGet_cons, Wasm.Locals.get, List.getElem?_cons_zero]
    refine Wasm.wp_call_tw (byteLength_runs hClosed hLenAdapt hLenFound ⟨hdr, hStr⟩ (tail := [])) ?_
    rintro b' _ ⟨rfl, rfl⟩
    simp only [Wasm.wp_localSet_cons, Wasm.wp_localGet_cons, Wasm.Locals.set?, Wasm.Locals.get,
      List.length_cons, List.length_nil, Nat.reduceAdd, Nat.reduceSub, Nat.reduceLT, ↓reduceIte,
      List.set_cons_zero, List.set_cons_succ, List.getElem?_cons_zero, List.getElem?_cons_succ]
    apply Wasm.wp_iff_cons rfl; rw [ite_eq_left (by decide)]
    simp only [Wasm.wp_localGet_cons, Wasm.wp_localSet_cons, Wasm.wp_nil, Wasm.Locals.get,
      Wasm.Locals.set?, List.length_cons, List.length_nil, Nat.reduceAdd, Nat.reduceSub,
      Nat.reduceLT, ↓reduceIte, List.getElem?_cons_zero, List.getElem?_cons_succ,
      List.set_cons_zero, List.set_cons_succ, List.take_zero, List.drop_zero, List.nil_append]
    simpa [List.append_assoc] using hTail 0 1 s.utf8ByteSize (by omega)

/-- `ResidentString.containsFunction` (`String.Internal.contains`) searches for `c` in `s`,
**decrements owned `source`** via `ResidentRelease.decrementOnceName` (verifying
`FIR-BUG-wasm-none-string-contains-owned-leak`), and returns `1` iff `c` occurs in `s` else `0`. -/
theorem contains_runs {sm : Fir.Wasm.Module} {n : Wasm.Module}
    {idx valIdx encIdx lenIdx findIdx decIdx : Nat} {gf gEnc gLen gFind : Wasm.Function}
    {b b1 : Wasm.Store Unit} {wStr : Word32} {s : String} {hdr : Header}
    {c : Char} {tail : List Wasm.Value}
    (hClosed : n.imports = [])
    (hValCall : FirTalos.callIndex? sm (.declaration ResidentString.validateName) = some valIdx)
    (hEncCall : FirTalos.callIndex? sm (.declaration ResidentString.encodeCodePointName) = some encIdx)
    (hLenCall : FirTalos.callIndex? sm (.declaration ResidentString.byteLengthName) = some lenIdx)
    (hFindCall : FirTalos.callIndex? sm (.declaration ResidentString.findCodePointName) = some findIdx)
    (hDecCall : FirTalos.callIndex? sm (.declaration ResidentRelease.decrementOnceName) = some decIdx)
    (hAdapt : FirTalos.function sm ResidentString.containsFunction = .ok gf)
    (hFound : n.funcs[idx]? = some gf)
    (hValRun : ∀ vs, Wasm.TerminatesWith {} n valIdx b (.i32 (UInt32.ofNat wStr.value) :: vs)
      (fun b' out => b' = b ∧ out = vs))
    (hEncAdapt : FirTalos.function sm ResidentString.encodeCodePointFunction = .ok gEnc)
    (hEncFound : n.funcs[encIdx]? = some gEnc)
    (hLenAdapt : FirTalos.function sm ResidentString.byteLengthFunction = .ok gLen)
    (hLenFound : n.funcs[lenIdx]? = some gLen)
    (hFindAdapt : FirTalos.function sm ResidentString.findCodePointFunction = .ok gFind)
    (hFindFound : n.funcs[findIdx]? = some gFind)
    (hStr : StringHeaderAt b.mem wStr s hdr)
    (hDecRun : Wasm.TerminatesWith {} n decIdx b [.i32 1, .i32 (UInt32.ofNat wStr.value)]
      (fun st' vs => st' = b1 ∧ vs = []))
    (hPages1 : 0 < b1.mem.pages) :
    let enc := wasmEncodeChar c
    Wasm.TerminatesWith {} n idx b ([.i32 c.val, .i32 (UInt32.ofNat wStr.value)] ++ tail)
      (fun b' out => b' = b1 ∧
        out = .i32 (if wasmFindCodePoint (stringUtf8Bytes s) enc.1 enc.2.1 enc.2.2.1 enc.2.2.2.1 enc.2.2.2.2 0 < s.utf8ByteSize
          then 1 else 0) :: tail) := by
  dsimp only
  have hBody : gf.body = [
      .localGet 0, .call valIdx,
      .localGet 1, .call encIdx,
      .localSet 6, .localSet 5, .localSet 4, .localSet 3, .localSet 2,
      .localGet 0, .call lenIdx, .localSet 7,
      .localGet 0, .localGet 7, .const 0, .localGet 2, .localGet 3, .localGet 4, .localGet 5, .localGet 6,
      .call findIdx, .localGet 7, .ltU, .localSet 9,
      .localGet 0, .extendUI32, .wrapI64, .localSet 12] ++
      checkedDecProg 12 decIdx ++ [.localGet 9] ++
      FirTalos.Concrete.ResidentNat.retypeRawObjectResultProgram 9 10 11 ++
      FirTalos.functionTerminal sm ResidentString.containsFunction :=
    adapted_ba_body [
      (ResidentString.validateName, valIdx),
      (ResidentString.encodeCodePointName, encIdx),
      (ResidentString.byteLengthName, lenIdx),
      (ResidentString.findCodePointName, findIdx),
      (ResidentRelease.decrementOnceName, decIdx)] hAdapt
      (by simp [hValCall, hEncCall, hLenCall, hFindCall, hDecCall]) rfl
  have hSig := FirTalos.Correctness.function_preserves_signature hAdapt
  have hNP : gf.numParams = 2 := by simp [Wasm.Function.numParams, hSig.1, ResidentString.containsFunction]
  have hNR : gf.results.length = 1 := by simp [hSig.2.2, ResidentString.containsFunction]
  have hLoc : gf.locals = List.replicate 11 .i32 := by rw [hSig.2.1]; rfl
  have hEven : (1 : UInt32) &&& UInt32.ofNat wStr.value ≠ 1 := by
    intro h1
    have hAlign := hStr.live.aligned
    have hM : (UInt32.ofNat wStr.value &&& UInt32.ofNat (target.heapAlignment - 1)).toNat = 0 := by
      rw [hAlign]; rfl
    rw [UInt32.toNat_and, show (UInt32.ofNat (target.heapAlignment - 1)).toNat = 7 by decide,
      show (7 : Nat) = 2 ^ 3 - 1 by decide, Nat.and_two_pow_sub_one_eq_mod] at hM
    have hE := congrArg UInt32.toNat h1
    rw [UInt32.toNat_and, show (1 : UInt32).toNat = 1 by decide, Nat.and_comm,
      Nat.and_two_pow_sub_one_eq_mod _ 1] at hE
    omega
  have hNe0 : UInt32.ofNat wStr.value ≠ 0 := by
    intro h0; have := hStr.live.base; rw [h0] at this; unfold heapBase at this; simp at this
  have hWRange : 1 ≤ (wasmEncodeChar c).1 ∧ (wasmEncodeChar c).1 ≤ 4 := by
    unfold wasmEncodeChar; dsimp only; split <;> [omega; split <;> [omega; split <;> omega]]
  have hFindLe : wasmFindCodePoint (stringUtf8Bytes s) (wasmEncodeChar c).1
      (wasmEncodeChar c).2.1 (wasmEncodeChar c).2.2.1 (wasmEncodeChar c).2.2.2.1 (wasmEncodeChar c).2.2.2.2 0 ≤
      s.utf8ByteSize := by
    rw [← stringUtf8Bytes_length s]
    exact wasmFindCodePoint_le _ _ _ _ _ _ 0 (by omega) (Nat.zero_le _)
  have hU32 : UInt32.size = 4294967296 := rfl
  have hHdr : headerBytes = 32 := rfl
  have hAlg : target.heapAlignment = 8 := rfl
  have hLenFits := hStr.lenFits
  have hLtEq :
      (UInt32.ofNat (wasmFindCodePoint (stringUtf8Bytes s) (wasmEncodeChar c).1
        (wasmEncodeChar c).2.1 (wasmEncodeChar c).2.2.1 (wasmEncodeChar c).2.2.2.1 (wasmEncodeChar c).2.2.2.2 0) <
        UInt32.ofNat s.utf8ByteSize) ↔
      wasmFindCodePoint (stringUtf8Bytes s) (wasmEncodeChar c).1
        (wasmEncodeChar c).2.1 (wasmEncodeChar c).2.2.1 (wasmEncodeChar c).2.2.2.1 (wasmEncodeChar c).2.2.2.2 0 <
        s.utf8ByteSize := by
    change (UInt32.ofNat _).toNat < (UInt32.ofNat s.utf8ByteSize).toNat ↔ _
    rw [UInt32.toNat_ofNat_of_lt' (by omega), UInt32.toNat_ofNat_of_lt' (by omega)]
  refine terminatesWith_of_wp_closed hClosed hFound ?_
  rw [hBody]
  have hInitEq : gf.toLocals ((([Wasm.Value.i32 c.val, .i32 (UInt32.ofNat wStr.value)] ++ tail) : List Wasm.Value).take gf.numParams).reverse =
      { params := [.i32 (UInt32.ofNat wStr.value), .i32 c.val],
        locals := List.replicate 11 (.i32 0), values := [] } := by
    simp [Wasm.Function.toLocals, hNP, hLoc, Wasm.ValueType.zero]
  rw [hInitEq]
  simp only [List.append_assoc, List.cons_append, List.nil_append, List.replicate]
  simp only [Wasm.wp_localGet_cons, Wasm.Locals.get, List.length_cons, List.length_nil,
    show 0 < 2 by decide, ↓reduceIte, List.getElem?_cons_zero]
  refine Wasm.wp_call_tw (hValRun []) ?_; rintro b' _ ⟨rfl, rfl⟩
  simp only [Wasm.wp_localGet_cons, Wasm.Locals.get, List.length_cons, List.length_nil,
    show 1 < 2 by decide, ↓reduceIte, List.getElem?_cons_succ, List.getElem?_cons_zero]
  refine Wasm.wp_call_tw (encodeCodePoint_runs hClosed hEncAdapt hEncFound (c := c) (tail := [])) ?_
  rintro b' _ ⟨rfl, rfl⟩
  simp only [Wasm.wp_localSet_cons, Wasm.wp_localGet_cons, Wasm.Locals.set?, Wasm.Locals.get,
    List.length_cons, List.length_nil, Nat.reduceAdd, Nat.reduceSub, Nat.reduceLT, ↓reduceIte,
    List.set_cons_zero, List.set_cons_succ, List.getElem?_cons_zero]
  refine Wasm.wp_call_tw (byteLength_runs hClosed hLenAdapt hLenFound ⟨hdr, hStr⟩ (tail := [])) ?_
  rintro b' _ ⟨rfl, rfl⟩
  simp only [Wasm.wp_localSet_cons, Wasm.wp_localGet_cons, Wasm.wp_const_cons, Wasm.Locals.set?,
    Wasm.Locals.get, List.length_cons, List.length_nil, Nat.reduceAdd, Nat.reduceSub, Nat.reduceLT,
    ↓reduceIte, List.set_cons_zero, List.set_cons_succ, List.getElem?_cons_zero, List.getElem?_cons_succ]
  refine Wasm.wp_call_tw (findCodePoint_runs hClosed hFindAdapt hFindFound hStr hWRange (Nat.zero_le _) (tail := [])) ?_
  rintro b' _ ⟨rfl, rfl⟩
  simp only [Wasm.wp_localGet_cons, Wasm.wp_ltU_cons, Wasm.wp_localSet_cons, Wasm.wp_extendUI32_cons,
    Wasm.wp_wrapI64_cons, wrap_extendUI32_self, Wasm.Locals.get, Wasm.Locals.set?,
    List.length_cons, List.length_nil, Nat.reduceAdd, Nat.reduceSub, Nat.reduceLT, ↓reduceIte,
    List.getElem?_cons_zero, List.getElem?_cons_succ, List.set_cons_zero, List.set_cons_succ]
  refine wp_checkedDec (valIdx := 12) (decIdx := decIdx) (val := UInt32.ofNat wStr.value) (st' := b1)
    rfl (.inr ⟨hEven, hNe0, hDecRun⟩) ?_
  simp only [Wasm.wp_localGet_cons, Wasm.Locals.get, List.length_cons, List.length_nil,
    Nat.reduceAdd, Nat.reduceSub, Nat.reduceLT, ↓reduceIte,
    List.getElem?_cons_zero, List.getElem?_cons_succ]
  refine wp_retypeRaw_append hPages1 rfl rfl rfl rfl rfl rfl ?_
  simp only [FirTalos.Correctness.FunctionBodyPost, hNP, hNR, List.drop_succ_cons, List.drop_zero,
    List.take_succ_cons, List.take_zero, List.cons_append, List.nil_append, hLtEq]
  exact ⟨trivial, trivial⟩

set_option maxRecDepth 2048 in
/-- `ResidentString.memcmpStrFunction` (`String.Slice.Pattern.Internal.memcmpStr`) compares
`len` UTF-8 bytes of `s1` starting at `p1` against `s2` starting at `p2`, returning `1` iff
`wasmMemcmp (stringUtf8Bytes s1) (stringUtf8Bytes s2) p1 p2 len = true` else `0`, with store unchanged. -/
theorem memcmpStr_runs {sm : Fir.Wasm.Module} {n : Wasm.Module}
    {idx valStrIdx valNatIdx lowIdx highIdx lenIdx : Nat}
    {gf gValNat gLow gHigh gLen : Wasm.Function}
    {b : Wasm.Store Unit} {ws1 ws2 wp1 wp2 wLen : Word32}
    {s1 s2 : String} {hdr1 hdr2 : Header} {p1 p2 len : Nat} {pr1 pr2 : UInt32}
    {tail : List Wasm.Value}
    (hClosed : n.imports = [])
    (hValStrCall : FirTalos.callIndex? sm (.declaration ResidentString.validateName) = some valStrIdx)
    (hValNatCall : FirTalos.callIndex? sm (.declaration ResidentNumeric.validateNaturalName) = some valNatIdx)
    (hLowCall : FirTalos.callIndex? sm (.declaration ResidentNumeric.naturalLowName) = some lowIdx)
    (hHighCall : FirTalos.callIndex? sm (.declaration ResidentNumeric.naturalHighName) = some highIdx)
    (hLenCall : FirTalos.callIndex? sm (.declaration ResidentString.byteLengthName) = some lenIdx)
    (hAdapt : FirTalos.function sm ResidentString.memcmpStrFunction = .ok gf)
    (hFound : n.funcs[idx]? = some gf)
    (hVal1Run : ∀ vs, Wasm.TerminatesWith {} n valStrIdx b (.i32 (UInt32.ofNat ws1.value) :: vs)
      (fun b' out => b' = b ∧ out = vs))
    (hVal2Run : ∀ vs, Wasm.TerminatesWith {} n valStrIdx b (.i32 (UInt32.ofNat ws2.value) :: vs)
      (fun b' out => b' = b ∧ out = vs))
    (hValNatAdapt : FirTalos.function sm ResidentNumeric.validateNaturalFunction = .ok gValNat)
    (hValNatFound : n.funcs[valNatIdx]? = some gValNat)
    (hLowAdapt : FirTalos.function sm ResidentNumeric.naturalLowFunction = .ok gLow)
    (hLowFound : n.funcs[lowIdx]? = some gLow)
    (hHighAdapt : FirTalos.function sm ResidentNumeric.naturalHighFunction = .ok gHigh)
    (hHighFound : n.funcs[highIdx]? = some gHigh)
    (hLenAdapt : FirTalos.function sm ResidentString.byteLengthFunction = .ok gLen)
    (hLenFound : n.funcs[lenIdx]? = some gLen)
    (hStr1 : StringHeaderAt b.mem ws1 s1 hdr1)
    (hStr2 : StringHeaderAt b.mem ws2 s2 hdr2)
    (hNat1 : Nat64At b.mem wp1 p1)
    (hNat2 : Nat64At b.mem wp2 p2)
    (hNatLen : Nat64At b.mem wLen len)
    (hBnd1 : p1 + len ≤ s1.utf8ByteSize)
    (hBnd2 : p2 + len ≤ s2.utf8ByteSize) :
    Wasm.TerminatesWith {} n idx b
      ([.i32 pr2, .i32 pr1, .i32 (UInt32.ofNat wLen.value), .i32 (UInt32.ofNat wp2.value),
        .i32 (UInt32.ofNat wp1.value), .i32 (UInt32.ofNat ws2.value),
        .i32 (UInt32.ofNat ws1.value)] ++ tail)
      (fun b' out => b' = b ∧
        out = .i32 (if wasmMemcmp (stringUtf8Bytes s1) (stringUtf8Bytes s2) p1 p2 len
          then 1 else 0) :: tail) := by
  have hBody : gf.body = [
      .localGet 0, .call valStrIdx,
      .localGet 1, .call valStrIdx,
      .localGet 2, .call valNatIdx,
      .localGet 3, .call valNatIdx,
      .localGet 4, .call valNatIdx,
      .localGet 2, .call lowIdx, .localSet 12,
      .localGet 2, .call highIdx, .localSet 13,
      .localGet 13, .eqz, .const 0, .eq, .iff 0 0 [.unreachable] [],
      .localGet 12, .localSet 9,
      .localGet 3, .call lowIdx, .localSet 12,
      .localGet 3, .call highIdx, .localSet 13,
      .localGet 13, .eqz, .const 0, .eq, .iff 0 0 [.unreachable] [],
      .localGet 12, .localSet 10,
      .localGet 4, .call lowIdx, .localSet 12,
      .localGet 4, .call highIdx, .localSet 13,
      .localGet 13, .eqz, .const 0, .eq, .iff 0 0 [.unreachable] [],
      .localGet 12, .localSet 11,
      .localGet 0, .call lenIdx, .localSet 7,
      .localGet 1, .call lenIdx, .localSet 8,
      .localGet 9, .localGet 7, .gtU, .iff 0 0 [.unreachable] [],
      .localGet 11, .localGet 7, .localGet 9, .sub, .gtU, .iff 0 0 [.unreachable] [],
      .localGet 10, .localGet 8, .gtU, .iff 0 0 [.unreachable] [],
      .localGet 11, .localGet 8, .localGet 10, .sub, .gtU, .iff 0 0 [.unreachable] [],
      .const 0, .localSet 14,
      .loop 0 0 [
        .localGet 14, .localGet 11, .eq,
        .iff 0 0 ([.const 1] ++ FirTalos.Concrete.ResidentNat.retypeRawObjectResultProgram 15 16 17) [],
        .localGet 0, .localGet 9, .add, .localGet 14, .add, .load8U (UInt32.ofNat headerBytes),
        .localGet 1, .localGet 10, .add, .localGet 14, .add, .load8U (UInt32.ofNat headerBytes),
        .eq, .eqz,
        .iff 0 0 ([.const 0] ++ FirTalos.Concrete.ResidentNat.retypeRawObjectResultProgram 15 16 17) [],
        .localGet 14, .const 1, .add, .localSet 14,
        .br 0]] ++
      FirTalos.functionTerminal sm ResidentString.memcmpStrFunction :=
    adapted_body_of_map [
      (ResidentString.validateName, valStrIdx),
      (ResidentNumeric.validateNaturalName, valNatIdx),
      (ResidentNumeric.naturalLowName, lowIdx),
      (ResidentNumeric.naturalHighName, highIdx),
      (ResidentString.byteLengthName, lenIdx)] hAdapt
      (by simp [hValStrCall, hValNatCall, hLowCall, hHighCall, hLenCall]) rfl
  have hSig := FirTalos.Correctness.function_preserves_signature hAdapt
  have hNP : gf.numParams = 7 := by simp [Wasm.Function.numParams, hSig.1, ResidentString.memcmpStrFunction]
  have hNR : gf.results.length = 1 := by simp [hSig.2.2, ResidentString.memcmpStrFunction]
  have hLoc : gf.locals = List.replicate 11 .i32 := by rw [hSig.2.1]; rfl
  have hU32 : UInt32.size = 4294967296 := rfl
  have hHdr : headerBytes = 32 := rfl
  have hAlg : target.heapAlignment = 8 := rfl
  have hLenFits1 := hStr1.lenFits
  have hLenFits2 := hStr2.lenFits
  have hAllocGe1 : headerBytes + s1.utf8ByteSize ≤ hdr1.allocationBytes.toNat :=
    Nat.le_trans (by simp [align8]; omega) hStr1.allocGe
  have hAllocGe2 : headerBytes + s2.utf8ByteSize ≤ hdr2.allocationBytes.toNat :=
    Nat.le_trans (by simp [align8]; omega) hStr2.allocGe
  have hPages : 0 < b.mem.pages := by
    have hP := hStr1.inPages; have hB := hStr1.live.base; unfold heapBase wasmPageBytes at *; omega
  have hP1Mod : p1 % UInt32.size = p1 := Nat.mod_eq_of_lt (by omega)
  have hP1Div : p1 / UInt32.size = 0 := Nat.div_eq_of_lt (by omega)
  have hP2Mod : p2 % UInt32.size = p2 := Nat.mod_eq_of_lt (by omega)
  have hP2Div : p2 / UInt32.size = 0 := Nat.div_eq_of_lt (by omega)
  have hLenMod : len % UInt32.size = len := Nat.mod_eq_of_lt (by omega)
  have hLenDiv : len / UInt32.size = 0 := Nat.div_eq_of_lt (by omega)
  have hNotGt1 : ¬ (UInt32.ofNat p1 > UInt32.ofNat s1.utf8ByteSize) := by
    change ¬ (UInt32.ofNat s1.utf8ByteSize).toNat < (UInt32.ofNat p1).toNat
    rw [UInt32.toNat_ofNat_of_lt' (by omega), UInt32.toNat_ofNat_of_lt' (by omega)]; omega
  have hSub1 : UInt32.ofNat s1.utf8ByteSize - UInt32.ofNat p1 = UInt32.ofNat (s1.utf8ByteSize - p1) := by
    apply UInt32.toNat_inj.mp
    rw [UInt32.toNat_sub, UInt32.toNat_ofNat_of_lt' (by omega),
      UInt32.toNat_ofNat_of_lt' (by omega), UInt32.toNat_ofNat_of_lt' (by omega)]; omega
  have hNotGtLen1 : ¬ (UInt32.ofNat len > UInt32.ofNat (s1.utf8ByteSize - p1)) := by
    change ¬ (UInt32.ofNat (s1.utf8ByteSize - p1)).toNat < (UInt32.ofNat len).toNat
    rw [UInt32.toNat_ofNat_of_lt' (by omega), UInt32.toNat_ofNat_of_lt' (by omega)]; omega
  have hNotGt2 : ¬ (UInt32.ofNat p2 > UInt32.ofNat s2.utf8ByteSize) := by
    change ¬ (UInt32.ofNat s2.utf8ByteSize).toNat < (UInt32.ofNat p2).toNat
    rw [UInt32.toNat_ofNat_of_lt' (by omega), UInt32.toNat_ofNat_of_lt' (by omega)]; omega
  have hSub2 : UInt32.ofNat s2.utf8ByteSize - UInt32.ofNat p2 = UInt32.ofNat (s2.utf8ByteSize - p2) := by
    apply UInt32.toNat_inj.mp
    rw [UInt32.toNat_sub, UInt32.toNat_ofNat_of_lt' (by omega),
      UInt32.toNat_ofNat_of_lt' (by omega), UInt32.toNat_ofNat_of_lt' (by omega)]; omega
  have hNotGtLen2 : ¬ (UInt32.ofNat len > UInt32.ofNat (s2.utf8ByteSize - p2)) := by
    change ¬ (UInt32.ofNat (s2.utf8ByteSize - p2)).toNat < (UInt32.ofNat len).toNat
    rw [UInt32.toNat_ofNat_of_lt' (by omega), UInt32.toNat_ofNat_of_lt' (by omega)]; omega
  have hBs1 : ∀ j (hj : j < s1.utf8ByteSize),
      (stringUtf8Bytes s1)[j]?.getD 0 = s1.toByteArray.data[j]'(by rw [← ByteArray.size, String.size_toByteArray]; exact hj) := fun j hj => by
    rw [stringUtf8Bytes_eq_toByteArray]
    have hSz : s1.toByteArray.data.toList.length = s1.utf8ByteSize := by
      rw [Array.length_toList, ← ByteArray.size, String.size_toByteArray]
    rw [List.getElem?_eq_getElem (by omega)]; simp [Array.getElem_toList]
  have hBs2 : ∀ j (hj : j < s2.utf8ByteSize),
      (stringUtf8Bytes s2)[j]?.getD 0 = s2.toByteArray.data[j]'(by rw [← ByteArray.size, String.size_toByteArray]; exact hj) := fun j hj => by
    rw [stringUtf8Bytes_eq_toByteArray]
    have hSz : s2.toByteArray.data.toList.length = s2.utf8ByteSize := by
      rw [Array.length_toList, ← ByteArray.size, String.size_toByteArray]
    rw [List.getElem?_eq_getElem (by omega)]; simp [Array.getElem_toList]
  refine terminatesWith_of_wp_closed hClosed hFound ?_
  rw [hBody]
  have hInitEq : gf.toLocals
      ((([Wasm.Value.i32 pr2, .i32 pr1, .i32 (UInt32.ofNat wLen.value), .i32 (UInt32.ofNat wp2.value),
          .i32 (UInt32.ofNat wp1.value), .i32 (UInt32.ofNat ws2.value),
          .i32 (UInt32.ofNat ws1.value)] ++ tail) : List Wasm.Value).take gf.numParams).reverse =
      { params := [.i32 (UInt32.ofNat ws1.value), .i32 (UInt32.ofNat ws2.value),
          .i32 (UInt32.ofNat wp1.value), .i32 (UInt32.ofNat wp2.value),
          .i32 (UInt32.ofNat wLen.value), .i32 pr1, .i32 pr2],
        locals := List.replicate 11 (.i32 0), values := [] } := by
    simp [Wasm.Function.toLocals, hNP, hLoc, Wasm.ValueType.zero]
  rw [hInitEq]
  simp only [List.cons_append, List.replicate]
  simp only [Wasm.wp_localGet_cons, Wasm.Locals.get, List.length_cons, List.length_nil,
    List.getElem?_cons_zero]
  refine Wasm.wp_call_tw (hVal1Run []) ?_; rintro st' _ ⟨hEq, rfl⟩; subst st'
  simp only [Wasm.wp_localGet_cons, Wasm.Locals.get, List.length_cons, List.length_nil,
    List.getElem?_cons_succ, List.getElem?_cons_zero]
  refine Wasm.wp_call_tw (hVal2Run []) ?_; rintro st' _ ⟨hEq, rfl⟩; subst st'
  simp only [Wasm.wp_localGet_cons, Wasm.Locals.get, List.length_cons, List.length_nil,
    List.getElem?_cons_succ, List.getElem?_cons_zero]
  refine Wasm.wp_call_tw (validateNatural_runs hClosed hValNatAdapt hValNatFound hNat1 (tail := [])) ?_
  rintro st' _ ⟨hEq, rfl⟩; subst st'
  simp only [Wasm.wp_localGet_cons, Wasm.Locals.get, List.length_cons, List.length_nil,
    List.getElem?_cons_succ, List.getElem?_cons_zero]
  refine Wasm.wp_call_tw (validateNatural_runs hClosed hValNatAdapt hValNatFound hNat2 (tail := [])) ?_
  rintro st' _ ⟨hEq, rfl⟩; subst st'
  simp only [Wasm.wp_localGet_cons, Wasm.Locals.get, List.length_cons, List.length_nil,
    List.getElem?_cons_succ, List.getElem?_cons_zero]
  refine Wasm.wp_call_tw (validateNatural_runs hClosed hValNatAdapt hValNatFound hNatLen (tail := [])) ?_
  rintro st' _ ⟨hEq, rfl⟩; subst st'
  -- Load p1
  simp only [Wasm.wp_localGet_cons, Wasm.Locals.get, List.length_cons, List.length_nil,
    List.getElem?_cons_succ, List.getElem?_cons_zero]
  refine Wasm.wp_call_tw (naturalLow_runs hClosed hLowAdapt hLowFound hNat1 (tail := [])) ?_
  rintro st' _ ⟨hEq, rfl⟩; subst st'; rw [hP1Mod]
  simp only [Wasm.wp_localSet_cons, Wasm.wp_localGet_cons, Wasm.Locals.set?, Wasm.Locals.get,
    List.length_cons, List.length_nil, Nat.reduceAdd, Nat.reduceSub, Nat.reduceLT, ↓reduceIte,
    List.set_cons_zero, List.set_cons_succ, List.getElem?_cons_zero, List.getElem?_cons_succ]
  refine Wasm.wp_call_tw (naturalHigh_runs hClosed hHighAdapt hHighFound hNat1 (tail := [])) ?_
  rintro st' _ ⟨hEq, rfl⟩; subst st'; rw [hP1Div]
  simp only [Wasm.wp_localSet_cons, Wasm.wp_localGet_cons, Wasm.wp_eqz_cons, Wasm.wp_const_cons,
    Wasm.wp_eq_cons, Wasm.Locals.set?, Wasm.Locals.get, List.length_cons, List.length_nil,
    Nat.reduceAdd, Nat.reduceSub, Nat.reduceLT, ↓reduceIte, List.set_cons_zero, List.set_cons_succ,
    List.getElem?_cons_zero, List.getElem?_cons_succ]
  apply Wasm.wp_iff_cons rfl; rw [ite_eq_right (by decide)]
  simp only [Wasm.wp_nil, List.take_zero, List.drop_zero, List.nil_append,
    Wasm.wp_localGet_cons, Wasm.wp_localSet_cons, Wasm.Locals.get, Wasm.Locals.set?,
    List.length_cons, List.length_nil, Nat.reduceAdd, Nat.reduceSub, Nat.reduceLT, ↓reduceIte,
    List.getElem?_cons_zero, List.getElem?_cons_succ, List.set_cons_zero, List.set_cons_succ]
  -- Load p2
  refine Wasm.wp_call_tw (naturalLow_runs hClosed hLowAdapt hLowFound hNat2 (tail := [])) ?_
  rintro st' _ ⟨hEq, rfl⟩; subst st'; rw [hP2Mod]
  simp only [Wasm.wp_localSet_cons, Wasm.wp_localGet_cons, Wasm.Locals.set?, Wasm.Locals.get,
    List.length_cons, List.length_nil, Nat.reduceAdd, Nat.reduceSub, Nat.reduceLT, ↓reduceIte,
    List.set_cons_zero, List.set_cons_succ, List.getElem?_cons_zero, List.getElem?_cons_succ]
  refine Wasm.wp_call_tw (naturalHigh_runs hClosed hHighAdapt hHighFound hNat2 (tail := [])) ?_
  rintro st' _ ⟨hEq, rfl⟩; subst st'; rw [hP2Div]
  simp only [Wasm.wp_localSet_cons, Wasm.wp_localGet_cons, Wasm.wp_eqz_cons, Wasm.wp_const_cons,
    Wasm.wp_eq_cons, Wasm.Locals.set?, Wasm.Locals.get, List.length_cons, List.length_nil,
    Nat.reduceAdd, Nat.reduceSub, Nat.reduceLT, ↓reduceIte, List.set_cons_zero, List.set_cons_succ,
    List.getElem?_cons_zero, List.getElem?_cons_succ]
  apply Wasm.wp_iff_cons rfl; rw [ite_eq_right (by decide)]
  simp only [Wasm.wp_nil, List.take_zero, List.drop_zero, List.nil_append,
    Wasm.wp_localGet_cons, Wasm.wp_localSet_cons, Wasm.Locals.get, Wasm.Locals.set?,
    List.length_cons, List.length_nil, Nat.reduceAdd, Nat.reduceSub, Nat.reduceLT, ↓reduceIte,
    List.getElem?_cons_zero, List.getElem?_cons_succ, List.set_cons_zero, List.set_cons_succ]
  -- Load len
  refine Wasm.wp_call_tw (naturalLow_runs hClosed hLowAdapt hLowFound hNatLen (tail := [])) ?_
  rintro st' _ ⟨hEq, rfl⟩; subst st'; rw [hLenMod]
  simp only [Wasm.wp_localSet_cons, Wasm.wp_localGet_cons, Wasm.Locals.set?, Wasm.Locals.get,
    List.length_cons, List.length_nil, Nat.reduceAdd, Nat.reduceSub, Nat.reduceLT, ↓reduceIte,
    List.set_cons_zero, List.set_cons_succ, List.getElem?_cons_zero, List.getElem?_cons_succ]
  refine Wasm.wp_call_tw (naturalHigh_runs hClosed hHighAdapt hHighFound hNatLen (tail := [])) ?_
  rintro st' _ ⟨hEq, rfl⟩; subst st'; rw [hLenDiv]
  simp only [Wasm.wp_localSet_cons, Wasm.wp_localGet_cons, Wasm.wp_eqz_cons, Wasm.wp_const_cons,
    Wasm.wp_eq_cons, Wasm.Locals.set?, Wasm.Locals.get, List.length_cons, List.length_nil,
    Nat.reduceAdd, Nat.reduceSub, Nat.reduceLT, ↓reduceIte, List.set_cons_zero, List.set_cons_succ,
    List.getElem?_cons_zero, List.getElem?_cons_succ]
  apply Wasm.wp_iff_cons rfl; rw [ite_eq_right (by decide)]
  simp only [Wasm.wp_nil, List.take_zero, List.drop_zero, List.nil_append,
    Wasm.wp_localGet_cons, Wasm.wp_localSet_cons, Wasm.Locals.get, Wasm.Locals.set?,
    List.length_cons, List.length_nil, Nat.reduceAdd, Nat.reduceSub, Nat.reduceLT, ↓reduceIte,
    List.getElem?_cons_zero, List.getElem?_cons_succ, List.set_cons_zero, List.set_cons_succ]
  -- Load string lengths & pass bounds guards
  refine Wasm.wp_call_tw (byteLength_runs hClosed hLenAdapt hLenFound ⟨hdr1, hStr1⟩ (tail := [])) ?_
  rintro st' _ ⟨hEq, rfl⟩; subst st'
  simp only [Wasm.wp_localSet_cons, Wasm.wp_localGet_cons, Wasm.Locals.set?, Wasm.Locals.get,
    List.length_cons, List.length_nil, Nat.reduceAdd, Nat.reduceSub, Nat.reduceLT, ↓reduceIte,
    List.set_cons_zero, List.getElem?_cons_zero, List.getElem?_cons_succ]
  refine Wasm.wp_call_tw (byteLength_runs hClosed hLenAdapt hLenFound ⟨hdr2, hStr2⟩ (tail := [])) ?_
  rintro st' _ ⟨hEq, rfl⟩; subst st'
  simp only [Wasm.wp_localSet_cons, Wasm.wp_localGet_cons, Wasm.wp_gtU_cons, Wasm.Locals.set?,
    Wasm.Locals.get, List.length_cons, List.length_nil, Nat.reduceAdd, Nat.reduceSub, Nat.reduceLT,
    ↓reduceIte, List.set_cons_zero, List.set_cons_succ, List.getElem?_cons_zero,
    List.getElem?_cons_succ, ite_eq_right hNotGt1]
  apply Wasm.wp_iff_cons rfl; rw [ite_eq_right (by decide)]
  simp only [Wasm.wp_nil, List.take_zero, List.drop_zero, List.nil_append,
    Wasm.wp_localGet_cons, Wasm.wp_sub_cons, Wasm.wp_gtU_cons, Wasm.Locals.get, List.length_cons,
    List.length_nil, Nat.reduceAdd, Nat.reduceSub, Nat.reduceLT, ↓reduceIte,
    List.getElem?_cons_zero, List.getElem?_cons_succ, hSub1, ite_eq_right hNotGtLen1]
  apply Wasm.wp_iff_cons rfl; rw [ite_eq_right (by decide)]
  simp only [Wasm.wp_nil, List.take_zero, List.drop_zero, List.nil_append,
    Wasm.wp_localGet_cons, Wasm.wp_gtU_cons, Wasm.Locals.get, List.length_cons, List.length_nil,
    Nat.reduceAdd, Nat.reduceSub, Nat.reduceLT, ↓reduceIte,
    List.getElem?_cons_zero, List.getElem?_cons_succ, ite_eq_right hNotGt2]
  apply Wasm.wp_iff_cons rfl; rw [ite_eq_right (by decide)]
  simp only [Wasm.wp_nil, List.take_zero, List.drop_zero, List.nil_append,
    Wasm.wp_localGet_cons, Wasm.wp_sub_cons, Wasm.wp_gtU_cons, Wasm.Locals.get, List.length_cons,
    List.length_nil, Nat.reduceAdd, Nat.reduceSub, Nat.reduceLT, ↓reduceIte,
    List.getElem?_cons_zero, List.getElem?_cons_succ, hSub2, ite_eq_right hNotGtLen2]
  apply Wasm.wp_iff_cons rfl; rw [ite_eq_right (by decide)]
  simp only [Wasm.wp_nil, List.take_zero, List.drop_zero, List.nil_append,
    Wasm.wp_const_cons, Wasm.wp_localSet_cons, Wasm.Locals.set?, List.length_cons, List.length_nil,
    Nat.reduceAdd, Nat.reduceSub, Nat.reduceLT, ↓reduceIte, List.set_cons_zero, List.set_cons_succ]
  -- Loop invariant: prefix `[0, k)` matched
  let Inv : Wasm.AssertionF Unit := fun st sl =>
    ∃ k, k ≤ len ∧ b = st ∧
      (∀ i < k, (stringUtf8Bytes s1)[p1 + i]?.getD 0 = (stringUtf8Bytes s2)[p2 + i]?.getD 0) ∧
      sl = { params := [.i32 (UInt32.ofNat ws1.value), .i32 (UInt32.ofNat ws2.value),
               .i32 (UInt32.ofNat wp1.value), .i32 (UInt32.ofNat wp2.value),
               .i32 (UInt32.ofNat wLen.value), .i32 pr1, .i32 pr2],
             locals := [.i32 (UInt32.ofNat s1.utf8ByteSize), .i32 (UInt32.ofNat s2.utf8ByteSize),
               .i32 (UInt32.ofNat p1), .i32 (UInt32.ofNat p2), .i32 (UInt32.ofNat len),
               .i32 (UInt32.ofNat len), .i32 0, .i32 (UInt32.ofNat k),
               .i32 0, .i32 0, .i32 0],
             values := [] }
  let μ : Wasm.Store Unit → Wasm.Locals → Nat := fun _ sl =>
    match sl.locals[7]? with
    | some (Wasm.Value.i32 k) => len - k.toNat
    | _ => 0
  refine Wasm.wp_loop_cons Inv μ ⟨0, Nat.zero_le _, rfl, fun _ hi => absurd hi (by omega), rfl⟩ ?_
  rintro st sl ⟨k, hkLe, rfl, hPref, rfl⟩
  simp only [Wasm.wp_localGet_cons, Wasm.wp_eq_cons, Wasm.Locals.get, List.length_cons,
    List.length_nil, Nat.reduceAdd, Nat.reduceSub, Nat.reduceLT, ↓reduceIte,
    List.getElem?_cons_zero, List.getElem?_cons_succ]
  apply Wasm.wp_iff_cons rfl
  by_cases hDone : k = len
  · subst hDone
    rw [ite_eq_left rfl, ite_eq_left (by decide)]
    have hCmpTrue : wasmMemcmp (stringUtf8Bytes s1) (stringUtf8Bytes s2) p1 p2 k = true :=
      (wasmMemcmp_iff _ _ _ _ _).mpr hPref
    rw [hCmpTrue]
    simp only [Wasm.wp_const_cons]
    refine wp_retypeRaw_append hPages rfl rfl rfl rfl rfl rfl ?_
    simp only [FirTalos.Correctness.FunctionBodyPost, hNP, hNR, List.drop_succ_cons, List.drop_zero,
      List.take_succ_cons, List.take_zero, List.cons_append, List.nil_append, ↓reduceIte]
    exact ⟨trivial, trivial⟩
  · have hkLt : k < len := by omega
    have hNe : UInt32.ofNat k ≠ UInt32.ofNat len := by
      intro hEq; have := congrArg UInt32.toNat hEq
      rw [UInt32.toNat_ofNat_of_lt' (by omega), UInt32.toNat_ofNat_of_lt' (by omega)] at this; omega
    rw [ite_eq_right hNe, ite_eq_right (by decide)]
    rw [Wasm.wp_nil]; dsimp only
    have hU2 : 2 ^ 32 = UInt32.size := rfl
    have hA1 : (UInt32.ofNat k + (UInt32.ofNat p1 + UInt32.ofNat ws1.value)).toNat =
        (UInt32.ofNat ws1.value).toNat + p1 + k := by
      have h1 : (UInt32.ofNat p1 + UInt32.ofNat ws1.value).toNat = (UInt32.ofNat ws1.value).toNat + p1 := by
        rw [UInt32.toNat_add, UInt32.toNat_ofNat_of_lt' (by omega),
          Nat.mod_eq_of_lt (by have := hStr1.inAddrSpace; rw [hU2]; omega)]; omega
      rw [UInt32.toNat_add, h1, UInt32.toNat_ofNat_of_lt' (by omega),
        Nat.mod_eq_of_lt (by have := hStr1.inAddrSpace; rw [hU2]; omega)]; omega
    have hA2 : (UInt32.ofNat k + (UInt32.ofNat p2 + UInt32.ofNat ws2.value)).toNat =
        (UInt32.ofNat ws2.value).toNat + p2 + k := by
      have h2 : (UInt32.ofNat p2 + UInt32.ofNat ws2.value).toNat = (UInt32.ofNat ws2.value).toNat + p2 := by
        rw [UInt32.toNat_add, UInt32.toNat_ofNat_of_lt' (by omega),
          Nat.mod_eq_of_lt (by have := hStr2.inAddrSpace; rw [hU2]; omega)]; omega
      rw [UInt32.toNat_add, h2, UInt32.toNat_ofNat_of_lt' (by omega),
        Nat.mod_eq_of_lt (by have := hStr2.inAddrSpace; rw [hU2]; omega)]; omega
    have hIn1 : ¬ ((UInt32.ofNat k + (UInt32.ofNat p1 + UInt32.ofNat ws1.value)).toNat +
        (UInt32.ofNat headerBytes).toNat + 1 > b.mem.pages * 65536) := by
      rw [hA1, show (UInt32.ofNat headerBytes).toNat = headerBytes by decide]
      have := hStr1.inPages; unfold wasmPageBytes at this; omega
    have hIn2 : ¬ ((UInt32.ofNat k + (UInt32.ofNat p2 + UInt32.ofNat ws2.value)).toNat +
        (UInt32.ofNat headerBytes).toNat + 1 > b.mem.pages * 65536) := by
      rw [hA2, show (UInt32.ofNat headerBytes).toNat = headerBytes by decide]
      have := hStr2.inPages; unfold wasmPageBytes at this; omega
    have hR1 : b.mem.read8 (UInt32.ofNat k + (UInt32.ofNat p1 + UInt32.ofNat ws1.value) +
        UInt32.ofNat headerBytes) = (stringUtf8Bytes s1)[p1 + k]?.getD 0 := by
      unfold Wasm.Mem.read8
      have hAd : (UInt32.ofNat k + (UInt32.ofNat p1 + UInt32.ofNat ws1.value) +
          UInt32.ofNat headerBytes).toNat = (UInt32.ofNat ws1.value).toNat + headerBytes + (p1 + k) := by
        rw [UInt32.toNat_add, hA1, show (UInt32.ofNat headerBytes).toNat = headerBytes by decide,
          Nat.mod_eq_of_lt (by have := hStr1.inAddrSpace; rw [hU2]; omega)]; omega
      rw [hAd, hStr1.byteAt (p1 + k) (by omega), hBs1 (p1 + k) (by omega)]
    have hR2 : b.mem.read8 (UInt32.ofNat k + (UInt32.ofNat p2 + UInt32.ofNat ws2.value) +
        UInt32.ofNat headerBytes) = (stringUtf8Bytes s2)[p2 + k]?.getD 0 := by
      unfold Wasm.Mem.read8
      have hAd : (UInt32.ofNat k + (UInt32.ofNat p2 + UInt32.ofNat ws2.value) +
          UInt32.ofNat headerBytes).toNat = (UInt32.ofNat ws2.value).toNat + headerBytes + (p2 + k) := by
        rw [UInt32.toNat_add, hA2, show (UInt32.ofNat headerBytes).toNat = headerBytes by decide,
          Nat.mod_eq_of_lt (by have := hStr2.inAddrSpace; rw [hU2]; omega)]; omega
      rw [hAd, hStr2.byteAt (p2 + k) (by omega), hBs2 (p2 + k) (by omega)]
    simp only [List.take_zero, List.drop_zero, List.nil_append,
      Wasm.wp_localGet_cons, Wasm.wp_add_cons, Wasm.wp_load8U_cons,
      ite_eq_right hIn1, ite_eq_right hIn2, hR1, hR2, Wasm.wp_eq_cons, Wasm.wp_eqz_cons,
      Wasm.Locals.get, List.length_cons, List.length_nil, Nat.reduceAdd, Nat.reduceSub,
      Nat.reduceLT, ↓reduceIte, List.getElem?_cons_zero, List.getElem?_cons_succ]
    apply Wasm.wp_iff_cons rfl
    by_cases hByteEq : (stringUtf8Bytes s1)[p1 + k]?.getD 0 = (stringUtf8Bytes s2)[p2 + k]?.getD 0
    · rw [hByteEq, ite_eq_left rfl, show (if (1 : UInt32) = 0 then (1 : UInt32) else 0) = 0 by decide,
        ite_eq_right (show ¬ ((0 : UInt32) ≠ 0) by decide)]
      have hAdd1 : (1 : UInt32) + UInt32.ofNat k = UInt32.ofNat (k + 1) := by
        apply UInt32.toNat_inj.mp
        rw [UInt32.toNat_add, UInt32.toNat_ofNat_of_lt' (by omega), show (1 : UInt32).toNat = 1 by decide,
          UInt32.toNat_ofNat_of_lt' (by omega), Nat.mod_eq_of_lt (by omega)]; omega
      simp only [Wasm.wp_nil, List.take_zero, List.drop_zero, List.nil_append,
        Wasm.wp_localGet_cons, Wasm.wp_const_cons, Wasm.wp_add_cons, Wasm.wp_localSet_cons,
        Wasm.wp_br_cons, Wasm.Locals.get, Wasm.Locals.set?, List.length_cons, List.length_nil,
        Nat.reduceAdd, Nat.reduceSub, Nat.reduceLT, ↓reduceIte, List.getElem?_cons_zero,
        List.getElem?_cons_succ, List.set_cons_zero, List.set_cons_succ, hAdd1]
      refine ⟨⟨k + 1, by omega, rfl, fun i hi => by
        by_cases hik : i = k
        · subst hik; exact hByteEq
        · exact hPref i (by omega), rfl⟩, ?_⟩
      dsimp only [μ]
      simp only [List.getElem?_cons_succ, List.getElem?_cons_zero]
      rw [UInt32.toNat_ofNat_of_lt' (by omega), UInt32.toNat_ofNat_of_lt' (by omega)]; omega
    · have hU32Ne : ((stringUtf8Bytes s1)[p1 + k]?.getD 0).toUInt32 ≠
          ((stringUtf8Bytes s2)[p2 + k]?.getD 0).toUInt32 := fun hE =>
        hByteEq (UInt8.toNat_inj.mp (by
          simpa [UInt8.toNat_toUInt32] using congrArg UInt32.toNat hE))
      rw [ite_eq_right hU32Ne, show (if (0 : UInt32) = 0 then (1 : UInt32) else 0) = 1 by decide,
        ite_eq_left (show (1 : UInt32) ≠ 0 by decide)]
      have hCmpFalse : wasmMemcmp (stringUtf8Bytes s1) (stringUtf8Bytes s2) p1 p2 len = false := by
        cases hC : wasmMemcmp (stringUtf8Bytes s1) (stringUtf8Bytes s2) p1 p2 len
        · rfl
        · exfalso; exact hByteEq (((wasmMemcmp_iff _ _ _ _ _).mp hC) k hkLt)
      rw [hCmpFalse]
      simp only [Wasm.wp_const_cons]
      refine wp_retypeRaw_append hPages rfl rfl rfl rfl rfl rfl ?_
      simp only [FirTalos.Correctness.FunctionBodyPost, hNP, hNR, List.drop_succ_cons, List.drop_zero,
        List.take_succ_cons, List.take_zero, List.cons_append, List.nil_append,
        Bool.false_eq_true, ↓reduceIte]
      exact ⟨trivial, trivial⟩

/-! ## Section 5: Mutating, allocating, constructor, and public wrapper operations
(`append`, `pushn`, `push`, `ofList`, `Pos.next`, `extract`) -/

/-- Adapted Wasm program for `ResidentString.captureOwnedObject`. -/
def captureOwnedObjectProg (objIdx savedIdx addrIdx tobjIdx : Nat) : Wasm.Program := [
  .const 0, .load32 0, .localSet savedIdx,
  .const 0, .localGet objIdx, .store32 0,
  .const 0, .load32 0, .localSet addrIdx,
  .const 0, .load32 0, .localSet tobjIdx,
  .const 0, .localGet savedIdx, .store32 0]

private theorem wp_captureOwnedObject {n : Wasm.Module} {rest : Wasm.Program}
    {Q : Wasm.Assertion Unit} {st : Wasm.Store Unit} {loc l1 l2 l3 : Wasm.Locals}
    {objIdx savedIdx addrIdx tobjIdx : Nat} {val : UInt32}
    (hPages : 0 < st.mem.pages)
    (hEmpty : loc.values = [])
    (h1 : ({ loc with values := [.i32 (st.mem.read32 0)] }).set? savedIdx (.i32 (st.mem.read32 0)) = some l1)
    (hGetObj : ({ l1 with values := [.i32 0] }).get objIdx = some (.i32 val))
    (h2 : ({ l1 with values := [.i32 val] }).set? addrIdx (.i32 val) = some l2)
    (h3 : ({ l2 with values := [.i32 val] }).set? tobjIdx (.i32 val) = some l3)
    (hGetSaved : ({ l3 with values := [.i32 0] }).get savedIdx = some (.i32 (st.mem.read32 0)))
    (hNext : Wasm.wp n rest Q st { l3 with values := [] } {}) :
    Wasm.wp n (captureOwnedObjectProg objIdx savedIdx addrIdx tobjIdx ++ rest) Q st loc {} := by
  cases loc with
  | mk ps ls vs =>
  cases hEmpty
  have hBound0 : ¬ ((0 : UInt32).toNat + (0 : UInt32).toNat + 4 > st.mem.pages * 65536) := by
    simp; omega
  have hBoundW : ¬ ((0 : UInt32).toNat + (0 : UInt32).toNat + 4 > (st.mem.write32 0 val).pages * 65536) := by
    simpa [Wasm.Mem.write32] using hBound0
  have hReadSelf : (st.mem.write32 0 val).read32 0 = val :=
    ResidentMemoryRel.read32_write32_self st.mem 0 val
  have hRestore : ((st.mem.write32 0 val).write32 0 (st.mem.read32 0)) = st.mem :=
    ResidentMemoryRel.write32_restore st.mem 0 val
  simp only [captureOwnedObjectProg, List.cons_append, Wasm.wp_const_cons, Wasm.wp_load32_cons,
    ite_eq_right hBound0, UInt32.add_zero, Wasm.wp_localSet_cons, h1,
    Wasm.wp_localGet_cons, hGetObj, Wasm.wp_store32_cons, ite_eq_right hBoundW, hReadSelf,
    h2, h3, hGetSaved, hRestore]
  exact hNext

/-- Adapted Wasm program for `ResidentString.selectExclusive` followed by `selectReusable`. -/
def selectExclusiveAndReusableProg (objIdx capIdx totIdx exclIdx reuseIdx : Nat) : Wasm.Program := [
  .const 0, .localSet exclIdx,
  .localGet objIdx, .load32 (UInt32.ofNat headerFlagsOffset), .const liveFlag, .eq,
  .iff 0 0
    [.localGet objIdx, .load32 (UInt32.ofNat headerRefCountOffset), .const 1, .eq,
     .iff 0 0 [.const 1, .localSet exclIdx] []]
    [],
  .const 0, .localSet reuseIdx,
  .localGet exclIdx,
  .iff 0 0
    [.localGet capIdx, .localGet totIdx, .ltU, .iff 0 0 [] [.const 1, .localSet reuseIdx]]
    []]

private theorem uint32_ofNat_add_eq {a b : Nat}
    (ha : a < UInt32.size) (hb : b < UInt32.size) (hab : a + b < UInt32.size) :
    UInt32.ofNat a + UInt32.ofNat b = UInt32.ofNat (a + b) := by
  apply UInt32.toNat_inj.mp
  rw [UInt32.toNat_add, UInt32.toNat_ofNat_of_lt' ha, UInt32.toNat_ofNat_of_lt' hb,
    UInt32.toNat_ofNat_of_lt' hab, Nat.mod_eq_of_lt hab]

set_option maxRecDepth 4096 in
private theorem append_adapted_body {sm : Fir.Wasm.Module}
    {valIdx lenIdx capIdx oomIdx copyIdx allocCapIdx decIdx : Nat} {gf : Wasm.Function}
    (hValCall : FirTalos.callIndex? sm (.declaration ResidentString.validateName) = some valIdx)
    (hLenCall : FirTalos.callIndex? sm (.declaration ResidentString.byteLengthName) = some lenIdx)
    (hCapCall : FirTalos.callIndex? sm (.declaration ResidentString.capacityName) = some capIdx)
    (hOomCall : FirTalos.callIndex? sm (.declaration ResidentAllocator.oomTrapName) = some oomIdx)
    (hCopyCall : FirTalos.callIndex? sm (.declaration ResidentString.copyBytesName) = some copyIdx)
    (hAllocCapCall : FirTalos.callIndex? sm (.declaration ResidentString.allocateCapacityName) = some allocCapIdx)
    (hDecCall : FirTalos.callIndex? sm (.declaration ResidentRelease.decrementOnceName) = some decIdx)
    (hAdapt : FirTalos.function sm ResidentString.appendFunction = .ok gf) :
    gf.body = [
      .localGet 0, .call valIdx,
      .localGet 1, .call valIdx] ++
      captureOwnedObjectProg 0 3 5 6 ++ [
      .localGet 0, .call lenIdx, .localSet 7,
      .localGet 1, .call lenIdx, .localSet 8,
      .localGet 7, .localGet 8, .add, .localSet 9,
      .localGet 9, .localGet 7, .ltU, .iff 0 0 [.call oomIdx] [],
      .localGet 0, .call capIdx, .localSet 10] ++
      selectExclusiveAndReusableProg 0 10 9 12 13 ++ [
      .localGet 0, .localGet 1, .eq, .iff 0 0 [.const 0, .localSet 13, .const 0, .localSet 12] [],
      .localGet 13, .iff 0 0 [
        .localGet 5, .const (UInt32.ofNat headerBytes), .localGet 7, .add, .add,
        .localGet 1, .const (UInt32.ofNat headerBytes), .add, .localGet 8, .call copyIdx,
        .localGet 5, .localGet 9, .store32 (UInt32.ofNat headerAux1Offset),
        .localGet 0, .ret] []] ++
      FirTalos.Binary.StringTailGrowth.selectGrowthCapacityProg 12 10 9 11 oomIdx ++ [
      .localGet 9, .localGet 11, .call allocCapIdx, .localSet 14,
      .localGet 14, .const (UInt32.ofNat headerBytes), .add,
      .localGet 0, .const (UInt32.ofNat headerBytes), .add, .localGet 7, .call copyIdx,
      .localGet 14, .const (UInt32.ofNat headerBytes), .localGet 7, .add, .add,
      .localGet 1, .const (UInt32.ofNat headerBytes), .add, .localGet 8, .call copyIdx] ++
      checkedDecProg 6 decIdx ++ [
      .localGet 14] ++
      FirTalos.Concrete.ResidentNat.retypeRawObjectResultProgram 2 3 4 ++
      FirTalos.functionTerminal sm ResidentString.appendFunction :=
  adapted_body_of_map [
    (ResidentString.validateName, valIdx),
    (ResidentString.byteLengthName, lenIdx),
    (ResidentString.capacityName, capIdx),
    (ResidentAllocator.oomTrapName, oomIdx),
    (ResidentString.copyBytesName, copyIdx),
    (ResidentString.allocateCapacityName, allocCapIdx),
    (ResidentRelease.decrementOnceName, decIdx)] hAdapt
    (by simp [hValCall, hLenCall, hCapCall, hOomCall, hCopyCall, hAllocCapCall, hDecCall]) rfl

/-- `ResidentString.appendFunction` (`String.Internal.append`) exclusive in-place reuse path:
when `left` is exclusively owned (`flags = liveFlag ∧ rc = 1`), non-aliased (`ws1 ≠ ws2`), and
has enough capacity (`s1.utf8ByteSize + s2.utf8ByteSize ≤ cap1`), appends `s2`'s bytes in place at
`ws1 + 32 + s1.utf8ByteSize`, updates `headerAux1Offset` to `s1.utf8ByteSize + s2.utf8ByteSize`,
and returns `ws1` with zero allocations and zero `decrementOnce` calls. Complete object extents
derive inclusive source and destination endpoint bounds; the empty-copy case permits a wrapped
one-past-end pointer without performing a memory access. -/
theorem internalAppend_reuse_runs {sm : Fir.Wasm.Module} {n : Wasm.Module}
    {idx valIdx lenIdx capIdx oomIdx copyIdx allocCapIdx decIdx : Nat}
    {gf gLen gCap gCopy : Wasm.Function}
    {b : Wasm.Store Unit} {ws1 ws2 : Word32} {s1 s2 : String} {hdr1 hdr2 : Header}
    {tail : List Wasm.Value}
    (hClosed : n.imports = [])
    (hValCall : FirTalos.callIndex? sm (.declaration ResidentString.validateName) = some valIdx)
    (hLenCall : FirTalos.callIndex? sm (.declaration ResidentString.byteLengthName) = some lenIdx)
    (hCapCall : FirTalos.callIndex? sm (.declaration ResidentString.capacityName) = some capIdx)
    (hOomCall : FirTalos.callIndex? sm (.declaration ResidentAllocator.oomTrapName) = some oomIdx)
    (hCopyCall : FirTalos.callIndex? sm (.declaration ResidentString.copyBytesName) = some copyIdx)
    (hAllocCapCall : FirTalos.callIndex? sm (.declaration ResidentString.allocateCapacityName) = some allocCapIdx)
    (hDecCall : FirTalos.callIndex? sm (.declaration ResidentRelease.decrementOnceName) = some decIdx)
    (hAdapt : FirTalos.function sm ResidentString.appendFunction = .ok gf)
    (hFound : n.funcs[idx]? = some gf)
    (hVal1Run : ∀ vs, Wasm.TerminatesWith {} n valIdx b (.i32 (UInt32.ofNat ws1.value) :: vs)
      (fun b' out => b' = b ∧ out = vs))
    (hVal2Run : ∀ vs, Wasm.TerminatesWith {} n valIdx b (.i32 (UInt32.ofNat ws2.value) :: vs)
      (fun b' out => b' = b ∧ out = vs))
    (hLenAdapt : FirTalos.function sm ResidentString.byteLengthFunction = .ok gLen)
    (hLenFound : n.funcs[lenIdx]? = some gLen)
    (hCapAdapt : FirTalos.function sm ResidentString.capacityFunction = .ok gCap)
    (hCapFound : n.funcs[capIdx]? = some gCap)
    (hCopyAdapt : FirTalos.function sm ResidentString.copyBytesFunction = .ok gCopy)
    (hCopyFound : n.funcs[copyIdx]? = some gCopy)
    (hStr1 : StringHeaderAt b.mem ws1 s1 hdr1)
    (hStr2 : StringHeaderAt b.mem ws2 s2 hdr2)
    (hExclFlags : hdr1.flags = liveFlag)
    (hExclRc : hdr1.refCount = 1)
    (hNeAlias : ws1.value ≠ ws2.value)
    (hCapEnough : s1.utf8ByteSize + s2.utf8ByteSize ≤
      min (hdr1.allocationBytes.toNat - headerBytes) ResidentContainerLayout.maxContainerBytes)
    (hDisj : (UInt32.ofNat ws1.value).toNat + headerBytes + s1.utf8ByteSize + s2.utf8ByteSize ≤
        (UInt32.ofNat ws2.value).toNat + headerBytes ∨
      (UInt32.ofNat ws2.value).toNat + headerBytes + s2.utf8ByteSize ≤
        (UInt32.ofNat ws1.value).toNat + headerBytes + s1.utf8ByteSize) :
    let dst := UInt32.ofNat ws1.value + UInt32.ofNat headerBytes + UInt32.ofNat s1.utf8ByteSize
    let src := UInt32.ofNat ws2.value + UInt32.ofNat headerBytes
    let m1 := copyMemBytes b.mem dst (fun i => b.mem.bytes (src.toNat + i)) s2.utf8ByteSize
    let m2 := m1.write32 (UInt32.ofNat ws1.value + UInt32.ofNat headerAux1Offset)
      (UInt32.ofNat (s1.utf8ByteSize + s2.utf8ByteSize))
    Wasm.TerminatesWith {} n idx b
      ([.i32 (UInt32.ofNat ws2.value), .i32 (UInt32.ofNat ws1.value)] ++ tail)
      (fun b' out => b' = { b with mem := m2 } ∧ out = .i32 (UInt32.ofNat ws1.value) :: tail) := by
  dsimp only
  have hBody := append_adapted_body hValCall hLenCall hCapCall hOomCall hCopyCall hAllocCapCall hDecCall hAdapt
  have hSig := FirTalos.Correctness.function_preserves_signature hAdapt
  have hNP : gf.numParams = 2 := by simp [Wasm.Function.numParams, hSig.1, ResidentString.appendFunction]
  have hNR : gf.results.length = 1 := by simp [hSig.2.2, ResidentString.appendFunction]
  have hLoc : gf.locals = List.replicate 13 .i32 := by rw [hSig.2.1]; rfl
  have hU32 : UInt32.size = 4294967296 := rfl
  have hHdr : headerBytes = 32 := rfl
  have hAlg : target.heapAlignment = 8 := rfl
  have hLenFits1 := hStr1.lenFits
  have hLenFits2 := hStr2.lenFits
  have hAllocGe1 : headerBytes + s1.utf8ByteSize ≤ hdr1.allocationBytes.toNat :=
    Nat.le_trans (by simp [align8]; omega) hStr1.allocGe
  have hAllocGe2 : headerBytes + s2.utf8ByteSize ≤ hdr2.allocationBytes.toNat :=
    Nat.le_trans (by simp [align8]; omega) hStr2.allocGe
  have hAS1 : (UInt32.ofNat ws1.value).toNat + hdr1.allocationBytes.toNat ≤ 4294967296 := hStr1.inAddrSpace
  have hAS2 : (UInt32.ofNat ws2.value).toNat + hdr2.allocationBytes.toNat ≤ 4294967296 := hStr2.inAddrSpace
  have hDstEnd : (UInt32.ofNat ws1.value).toNat + headerBytes +
      s1.utf8ByteSize + s2.utf8ByteSize ≤ UInt32.size := by
    have hAS := hAS1
    have hRoom := hCapEnough
    omega
  have hSrcEnd : (UInt32.ofNat ws2.value).toNat + headerBytes +
      s2.utf8ByteSize ≤ UInt32.size := by
    have hAS := hAS2
    have hRoom := hAllocGe2
    omega
  have hPages : 0 < b.mem.pages := by
    have hP := hStr1.inPages; have hB := hStr1.live.base; unfold heapBase wasmPageBytes at *; omega
  have hAllocLt : hdr1.allocationBytes.toNat < UInt32.size := hdr1.allocationBytes.toNat_lt
  have hTotLt : s1.utf8ByteSize + s2.utf8ByteSize < UInt32.size := by omega
  have hAddLen : UInt32.ofNat s2.utf8ByteSize + UInt32.ofNat s1.utf8ByteSize =
      UInt32.ofNat (s1.utf8ByteSize + s2.utf8ByteSize) := by
    apply UInt32.toNat_inj.mp
    rw [UInt32.toNat_add, UInt32.toNat_ofNat_of_lt' (by omega), UInt32.toNat_ofNat_of_lt' (by omega),
      UInt32.toNat_ofNat_of_lt' hTotLt, Nat.mod_eq_of_lt (by omega)]; omega
  have hNoOv : ¬ (UInt32.ofNat (s1.utf8ByteSize + s2.utf8ByteSize) < UInt32.ofNat s1.utf8ByteSize) := by
    change ¬ (UInt32.ofNat (s1.utf8ByteSize + s2.utf8ByteSize)).toNat < (UInt32.ofNat s1.utf8ByteSize).toNat
    rw [UInt32.toNat_ofNat_of_lt' hTotLt, UInt32.toNat_ofNat_of_lt' (by omega)]; omega
  have hCapGe : ¬ (UInt32.ofNat (min (hdr1.allocationBytes.toNat - headerBytes)
        ResidentContainerLayout.maxContainerBytes) <
      UInt32.ofNat (s1.utf8ByteSize + s2.utf8ByteSize)) := by
    change ¬ (UInt32.ofNat (min (hdr1.allocationBytes.toNat - headerBytes)
        ResidentContainerLayout.maxContainerBytes)).toNat <
      (UInt32.ofNat (s1.utf8ByteSize + s2.utf8ByteSize)).toNat
    rw [UInt32.toNat_ofNat_of_lt' (by omega), UInt32.toNat_ofNat_of_lt' hTotLt]; omega
  have hNeU32 : UInt32.ofNat ws1.value ≠ UInt32.ofNat ws2.value := by
    intro hEq; apply hNeAlias
    have h1 := congrArg UInt32.toNat hEq
    rw [UInt32.toNat_ofNat_of_lt' (by simpa [wordModulus] using ws1.isLt),
      UInt32.toNat_ofNat_of_lt' (by simpa [wordModulus] using ws2.isLt)] at h1
    exact h1
  have hW1lt : ws1.value < UInt32.size := by simpa [wordModulus, UInt32.size] using ws1.isLt
  have hW1nat : (UInt32.ofNat ws1.value).toNat = ws1.value := UInt32.toNat_ofNat_of_lt' hW1lt
  have hInFl : ¬ ((UInt32.ofNat ws1.value).toNat + (UInt32.ofNat headerFlagsOffset).toNat + 4 > b.mem.pages * 65536) := by
    have := hStr1.inPages; unfold wasmPageBytes at this
    rw [hW1nat, show (UInt32.ofNat headerFlagsOffset).toNat = 4 by decide]; omega
  have hInRc : ¬ ((UInt32.ofNat ws1.value).toNat + (UInt32.ofNat headerRefCountOffset).toNat + 4 > b.mem.pages * 65536) := by
    have := hStr1.inPages; unfold wasmPageBytes at this
    rw [hW1nat, show (UInt32.ofNat headerRefCountOffset).toNat = 8 by decide]; omega
  have hRdFl : b.mem.read32 (UInt32.ofNat ws1.value + UInt32.ofNat headerFlagsOffset) = liveFlag := by
    rw [← hExclFlags]; exact hStr1.headerAt.word 1 hdr1.flags rfl
  have hRdRc : b.mem.read32 (UInt32.ofNat ws1.value + UInt32.ofNat headerRefCountOffset) = 1 := by
    rw [← hExclRc]; exact hStr1.headerAt.word 2 hdr1.refCount rfl
  refine terminatesWith_of_wp_closed hClosed hFound ?_
  rw [hBody]
  have hInitEq : gf.toLocals
      ((([Wasm.Value.i32 (UInt32.ofNat ws2.value), .i32 (UInt32.ofNat ws1.value)] ++ tail) : List Wasm.Value).take gf.numParams).reverse =
      { params := [.i32 (UInt32.ofNat ws1.value), .i32 (UInt32.ofNat ws2.value)],
        locals := List.replicate 13 (.i32 0), values := [] } := by
    simp [Wasm.Function.toLocals, hNP, hLoc, Wasm.ValueType.zero]
  rw [hInitEq]
  simp only [List.append_assoc, List.replicate]
  simp only [List.cons_append, Wasm.wp_localGet_cons, Wasm.Locals.get, List.length_cons,
    List.length_nil, List.getElem?_cons_zero]
  refine Wasm.wp_call_tw (hVal1Run []) ?_; rintro st' _ ⟨hEq, rfl⟩; subst st'
  simp only [Wasm.wp_localGet_cons, Wasm.Locals.get, List.length_cons, List.length_nil,
    List.getElem?_cons_succ, List.getElem?_cons_zero]
  refine Wasm.wp_call_tw (hVal2Run []) ?_; rintro st' _ ⟨hEq, rfl⟩; subst st'
  refine wp_captureOwnedObject (objIdx := 0) (savedIdx := 3) (addrIdx := 5) (tobjIdx := 6)
    (val := UInt32.ofNat ws1.value) hPages rfl rfl rfl rfl rfl rfl ?_
  simp only [Wasm.wp_localGet_cons, Wasm.Locals.get, List.length_cons,
    List.length_nil, List.getElem?_cons_zero]
  refine Wasm.wp_call_tw (byteLength_runs hClosed hLenAdapt hLenFound ⟨hdr1, hStr1⟩ (tail := [])) ?_
  rintro st' _ ⟨hEq, rfl⟩; subst st'
  simp only [Wasm.wp_localSet_cons, Wasm.wp_localGet_cons, Wasm.Locals.set?, Wasm.Locals.get,
    List.length_cons, List.length_nil, Nat.reduceAdd, Nat.reduceSub, Nat.reduceLT, ↓reduceIte,
    List.set_cons_zero, List.set_cons_succ, List.getElem?_cons_succ, List.getElem?_cons_zero]
  refine Wasm.wp_call_tw (byteLength_runs hClosed hLenAdapt hLenFound ⟨hdr2, hStr2⟩ (tail := [])) ?_
  rintro st' _ ⟨hEq, rfl⟩; subst st'
  simp only [Wasm.wp_localSet_cons, Wasm.wp_localGet_cons, Wasm.wp_add_cons, Wasm.wp_ltU_cons,
    Wasm.Locals.set?, Wasm.Locals.get, List.length_cons, List.length_nil,
    Nat.reduceAdd, Nat.reduceSub, Nat.reduceLT, ↓reduceIte,
    List.set_cons_zero, List.set_cons_succ, List.getElem?_cons_zero, List.getElem?_cons_succ,
    hAddLen, ite_eq_right hNoOv]
  apply Wasm.wp_iff_cons rfl; rw [ite_eq_right (by decide)]
  simp only [Wasm.wp_nil, List.take_zero, List.drop_zero, List.nil_append,
    Wasm.wp_localGet_cons, Wasm.Locals.get, List.length_cons, List.length_nil,
    List.getElem?_cons_zero]
  refine Wasm.wp_call_tw (capacity_runs hClosed hCapAdapt hCapFound hStr1 (tail := [])) ?_
  rintro st' _ ⟨hEq, rfl⟩; subst st'
  simp only [Wasm.wp_localSet_cons, Wasm.Locals.set?, List.length_cons, List.length_nil,
    Nat.reduceAdd, Nat.reduceSub, Nat.reduceLT, ↓reduceIte, List.set_cons_zero, List.set_cons_succ,
    selectExclusiveAndReusableProg, List.cons_append, Wasm.wp_const_cons, Wasm.wp_localGet_cons,
    Wasm.wp_load32_cons, ite_eq_right hInFl, hRdFl, Wasm.wp_eq_cons, Wasm.Locals.get,
    List.getElem?_cons_zero]
  apply Wasm.wp_iff_cons rfl; rw [ite_eq_left (by decide)]
  simp only [Wasm.wp_localGet_cons, Wasm.wp_load32_cons, ite_eq_right hInRc, hRdRc,
    Wasm.wp_const_cons, Wasm.wp_eq_cons, Wasm.Locals.get, List.length_cons, List.length_nil,
    Nat.reduceAdd, Nat.reduceLT, ↓reduceIte, List.getElem?_cons_zero]
  apply Wasm.wp_iff_cons rfl; rw [ite_eq_left (by decide)]
  simp only [Wasm.wp_const_cons, Wasm.wp_localSet_cons, Wasm.wp_nil, Wasm.Locals.set?,
    List.length_cons, List.length_nil, Nat.reduceAdd, Nat.reduceSub, Nat.reduceLT, ↓reduceIte,
    List.set_cons_zero, List.set_cons_succ, List.take_zero, List.drop_zero, List.nil_append,
    Wasm.wp_localGet_cons, Wasm.Locals.get, List.getElem?_cons_zero, List.getElem?_cons_succ]
  apply Wasm.wp_iff_cons rfl; rw [ite_eq_left (by decide)]
  simp only [Wasm.wp_localGet_cons, Wasm.wp_ltU_cons, Wasm.Locals.get, List.length_cons,
    List.length_nil, Nat.reduceAdd, Nat.reduceSub, Nat.reduceLT, ↓reduceIte,
    List.getElem?_cons_zero, List.getElem?_cons_succ, ite_eq_right hCapGe]
  apply Wasm.wp_iff_cons rfl; rw [ite_eq_right (by decide)]
  simp only [Wasm.wp_const_cons, Wasm.wp_localSet_cons, Wasm.wp_nil, Wasm.Locals.set?,
    List.length_cons, List.length_nil, Nat.reduceAdd, Nat.reduceSub, Nat.reduceLT, ↓reduceIte,
    List.set_cons_zero, List.set_cons_succ, List.take_zero, List.drop_zero, List.nil_append,
    Wasm.wp_eq_cons, List.getElem?_cons_zero,
    List.getElem?_cons_succ, ite_eq_right hNeU32]
  apply Wasm.wp_iff_cons rfl; rw [ite_eq_right (by decide)]
  simp only [Wasm.wp_nil, List.take_zero, List.drop_zero, List.nil_append,
    Wasm.wp_localGet_cons, Wasm.Locals.get, List.length_cons, List.length_nil,
    Nat.reduceAdd, Nat.reduceSub, Nat.reduceLT, ↓reduceIte,
    List.getElem?_cons_zero, List.getElem?_cons_succ]
  apply Wasm.wp_iff_cons rfl; rw [ite_eq_left (by decide)]
  -- Execute copyBytes and setInputLength
  have hDstEq : UInt32.ofNat s1.utf8ByteSize + UInt32.ofNat headerBytes + UInt32.ofNat ws1.value =
      UInt32.ofNat ws1.value + UInt32.ofNat headerBytes + UInt32.ofNat s1.utf8ByteSize := by
    rw [UInt32.add_comm (UInt32.ofNat s1.utf8ByteSize), UInt32.add_assoc,
      UInt32.add_comm (UInt32.ofNat s1.utf8ByteSize), ← UInt32.add_assoc,
      UInt32.add_comm (UInt32.ofNat headerBytes)]
  have hSrcEq : UInt32.ofNat headerBytes + UInt32.ofNat ws2.value =
      UInt32.ofNat ws2.value + UInt32.ofNat headerBytes := UInt32.add_comm _ _
  have hDstNat : 0 < s2.utf8ByteSize →
      (UInt32.ofNat ws1.value + UInt32.ofNat headerBytes + UInt32.ofNat s1.utf8ByteSize).toNat =
        (UInt32.ofNat ws1.value).toNat + headerBytes + s1.utf8ByteSize := by
    intro hS2Pos
    have hStartLt : (UInt32.ofNat ws1.value).toNat + headerBytes + s1.utf8ByteSize < UInt32.size := by
      calc
        (UInt32.ofNat ws1.value).toNat + headerBytes + s1.utf8ByteSize <
            (UInt32.ofNat ws1.value).toNat + headerBytes + s1.utf8ByteSize + s2.utf8ByteSize := by omega
        _ ≤ UInt32.size := hDstEnd
    have hBaseLt : (UInt32.ofNat ws1.value).toNat + headerBytes < UInt32.size := by
      calc
        (UInt32.ofNat ws1.value).toNat + headerBytes <
            (UInt32.ofNat ws1.value).toNat + headerBytes + s2.utf8ByteSize := by omega
        _ ≤ (UInt32.ofNat ws1.value).toNat + headerBytes + s1.utf8ByteSize + s2.utf8ByteSize := by omega
        _ ≤ UInt32.size := hDstEnd
    have hBase : (UInt32.ofNat ws1.value + UInt32.ofNat headerBytes).toNat =
        (UInt32.ofNat ws1.value).toNat + headerBytes := by
      rw [UInt32.toNat_add, show (UInt32.ofNat headerBytes).toNat = headerBytes by decide,
        Nat.mod_eq_of_lt hBaseLt]
    have hS1Len : (UInt32.ofNat s1.utf8ByteSize).toNat = s1.utf8ByteSize :=
      UInt32.toNat_ofNat_of_lt' (by omega)
    rw [UInt32.toNat_add, hBase, hS1Len, Nat.mod_eq_of_lt hStartLt]
  have hSrcNat : 0 < s2.utf8ByteSize →
      (UInt32.ofNat ws2.value + UInt32.ofNat headerBytes).toNat =
        (UInt32.ofNat ws2.value).toNat + headerBytes := by
    intro hS2Pos
    have hStartLt : (UInt32.ofNat ws2.value).toNat + headerBytes < UInt32.size := by
      calc
        (UInt32.ofNat ws2.value).toNat + headerBytes <
            (UInt32.ofNat ws2.value).toNat + headerBytes + s2.utf8ByteSize := by omega
        _ ≤ UInt32.size := hSrcEnd
    rw [UInt32.toNat_add, show (UInt32.ofNat headerBytes).toNat = headerBytes by decide,
      Nat.mod_eq_of_lt hStartLt]
  have hDstBaseLe : (UInt32.ofNat ws1.value + UInt32.ofNat headerBytes).toNat ≤
      (UInt32.ofNat ws1.value).toNat + headerBytes := by
    rw [UInt32.toNat_add, show (UInt32.ofNat headerBytes).toNat = headerBytes by decide]
    exact Nat.mod_le _ _
  have hDstLe :
      (UInt32.ofNat ws1.value + UInt32.ofNat headerBytes + UInt32.ofNat s1.utf8ByteSize).toNat ≤
        (UInt32.ofNat ws1.value).toNat + headerBytes + s1.utf8ByteSize := by
    rw [UInt32.toNat_add, UInt32.toNat_ofNat_of_lt' (by omega)]
    exact le_trans (Nat.mod_le _ _) (by omega)
  have hSrcLe : (UInt32.ofNat ws2.value + UInt32.ofNat headerBytes).toNat ≤
      (UInt32.ofNat ws2.value).toNat + headerBytes := by
    rw [UInt32.toNat_add, show (UInt32.ofNat headerBytes).toNat = headerBytes by decide]
    exact Nat.mod_le _ _
  have hCopy : Wasm.TerminatesWith {} n copyIdx b
      [.i32 (UInt32.ofNat s2.utf8ByteSize),
       .i32 (UInt32.ofNat ws2.value + UInt32.ofNat headerBytes),
       .i32 (UInt32.ofNat ws1.value + UInt32.ofNat headerBytes + UInt32.ofNat s1.utf8ByteSize)]
      (fun b' out =>
        b' = { b with mem := (copyMemBytes b.mem
          (UInt32.ofNat ws1.value + UInt32.ofNat headerBytes + UInt32.ofNat s1.utf8ByteSize)
          (fun i => b.mem.bytes ((UInt32.ofNat ws2.value + UInt32.ofNat headerBytes).toNat + i))
          s2.utf8ByteSize) } ∧ out = []) :=
    copyBytes_runs hClosed hCopyAdapt hCopyFound (by omega)
      (by
        have hPages := hStr1.inPages
        unfold wasmPageBytes at hPages ⊢
        omega)
      (by
        have hPages := hStr2.inPages
        unfold wasmPageBytes at hPages ⊢
        omega)
      (by
        omega)
      (by
        omega)
      (by
        by_cases hZero : s2.utf8ByteSize = 0
        · rcases Nat.le_total
            (UInt32.ofNat ws1.value + UInt32.ofNat headerBytes + UInt32.ofNat s1.utf8ByteSize).toNat
            (UInt32.ofNat ws2.value + UInt32.ofNat headerBytes).toNat with h | h
          · exact Or.inl (by simpa [hZero] using h)
          · exact Or.inr (by simpa [hZero] using h)
        · rw [hDstNat (by omega), hSrcNat (by omega)]
          exact hDisj)
  simp only [Wasm.wp_localGet_cons, Wasm.wp_const_cons, Wasm.wp_add_cons, Wasm.Locals.get,
    List.length_cons, List.length_nil, Nat.reduceAdd, Nat.reduceSub, Nat.reduceLT, ↓reduceIte,
    List.getElem?_cons_zero, List.getElem?_cons_succ, hDstEq, hSrcEq]
  refine Wasm.wp_call_tw hCopy ?_; rintro st' _ ⟨hEq, rfl⟩; subst st'
  have hInAux1 : ∀ d f m, ¬ ((UInt32.ofNat ws1.value).toNat + (UInt32.ofNat headerAux1Offset).toNat + 4 >
      (copyMemBytes b.mem d f m).pages * 65536) := fun d f m => by
    rw [copyMemBytes_pages]; have := hStr1.inPages; unfold wasmPageBytes at this
    rw [hW1nat, show (UInt32.ofNat headerAux1Offset).toNat = 20 by decide]; omega
  simp only [Wasm.wp_localGet_cons, Wasm.wp_store32_cons, ite_eq_right (hInAux1 _ _ _), Wasm.wp_ret_cons,
    Wasm.Locals.get, List.length_cons, List.length_nil, Nat.reduceAdd, Nat.reduceSub, Nat.reduceLT,
    ↓reduceIte, List.getElem?_cons_zero, List.getElem?_cons_succ,
    FirTalos.Correctness.FunctionBodyPost, hNP, hNR, List.drop_succ_cons, List.drop_zero,
    List.take_succ_cons, List.take_zero, List.cons_append, List.nil_append]
  exact ⟨trivial, trivial⟩

/-- `ResidentString.appendFunction` (`String.Internal.append`) allocating path (shared OR aliased
OR insufficient capacity) for `tot ≤ maxContainerBytes`: computes the exclusive/geometric capacity,
clamps it to `maxContainerBytes`, copies `s1` and `s2` into the fresh block, **decrements owned
`leftParam` (`b2 → b3`), and returns the newly allocated string address. The result also records
that the exact two-copy memory supplied to decrement retains zero bytes through the rounded tail.
The standalone premises keep the exact disjointness facts consumed by its two copy helpers because
it has no linked `Blocks` evidence from which to derive them, and keep source page-fit facts at the
allocator result because its run premise supplies no frame for the old source objects. Its endpoint
bounds allow equality at `UInt32.size`; zero-length copies account for pointers that wrap at that
boundary. This fixed-emitter proof node is tagged `program-instance` / `retire-after-linking`. -/
private def appendCopiesPreserveTail (mem : Wasm.Mem) (addr : UInt32)
    (ws1 ws2 : Word32) (s1 s2 : String) (cap : Nat) : Prop :=
  ∀ i : UInt32,
    addr.toNat + headerBytes + s1.utf8ByteSize + s2.utf8ByteSize ≤ i.toNat →
    i.toNat < addr.toNat + align8 (headerBytes + cap) →
    (copyMemBytes
      (copyMemBytes mem (addr + UInt32.ofNat headerBytes)
        (fun j => mem.bytes
          ((UInt32.ofNat ws1.value + UInt32.ofNat headerBytes).toNat + j))
        s1.utf8ByteSize)
      (addr + UInt32.ofNat headerBytes + UInt32.ofNat s1.utf8ByteSize)
      (fun j => (copyMemBytes mem (addr + UInt32.ofNat headerBytes)
        (fun k => mem.bytes
          ((UInt32.ofNat ws1.value + UInt32.ofNat headerBytes).toNat + k))
        s1.utf8ByteSize).bytes
        ((UInt32.ofNat ws2.value + UInt32.ofNat headerBytes).toNat + j))
      s2.utf8ByteSize).read8 i = 0

set_option maxRecDepth 8192 in
theorem internalAppend_alloc_runs {sm : Fir.Wasm.Module} {n : Wasm.Module}
    {idx valIdx lenIdx capIdx oomIdx copyIdx allocCapIdx decIdx : Nat}
    {gf gLen gCap gCopy : Wasm.Function}
    {b bAlloc b1 b2 : Wasm.Store Unit} {ws1 ws2 : Word32} {s1 s2 : String} {hdr1 hdr2 : Header}
    {addr : UInt32} {tail : List Wasm.Value}
    (hClosed : n.imports = [])
    (hValCall : FirTalos.callIndex? sm (.declaration ResidentString.validateName) = some valIdx)
    (hLenCall : FirTalos.callIndex? sm (.declaration ResidentString.byteLengthName) = some lenIdx)
    (hCapCall : FirTalos.callIndex? sm (.declaration ResidentString.capacityName) = some capIdx)
    (hOomCall : FirTalos.callIndex? sm (.declaration ResidentAllocator.oomTrapName) = some oomIdx)
    (hCopyCall : FirTalos.callIndex? sm (.declaration ResidentString.copyBytesName) = some copyIdx)
    (hAllocCapCall : FirTalos.callIndex? sm (.declaration ResidentString.allocateCapacityName) = some allocCapIdx)
    (hDecCall : FirTalos.callIndex? sm (.declaration ResidentRelease.decrementOnceName) = some decIdx)
    (hAdapt : FirTalos.function sm ResidentString.appendFunction = .ok gf)
    (hFound : n.funcs[idx]? = some gf)
    (hVal1Run : ∀ vs, Wasm.TerminatesWith {} n valIdx b (.i32 (UInt32.ofNat ws1.value) :: vs)
      (fun b' out => b' = b ∧ out = vs))
    (hVal2Run : ∀ vs, Wasm.TerminatesWith {} n valIdx b (.i32 (UInt32.ofNat ws2.value) :: vs)
      (fun b' out => b' = b ∧ out = vs))
    (hLenAdapt : FirTalos.function sm ResidentString.byteLengthFunction = .ok gLen)
    (hLenFound : n.funcs[lenIdx]? = some gLen)
    (hCapAdapt : FirTalos.function sm ResidentString.capacityFunction = .ok gCap)
    (hCapFound : n.funcs[capIdx]? = some gCap)
    (hCopyAdapt : FirTalos.function sm ResidentString.copyBytesFunction = .ok gCopy)
    (hCopyFound : n.funcs[copyIdx]? = some gCopy)
    (hStr1 : StringHeaderAt b.mem ws1 s1 hdr1)
    (hStr2 : StringHeaderAt b.mem ws2 s2 hdr2)
    (hNotReuse : ¬ (hdr1.flags = liveFlag ∧ hdr1.refCount = 1 ∧ ws1.value ≠ ws2.value ∧
        s1.utf8ByteSize + s2.utf8ByteSize ≤
          min (hdr1.allocationBytes.toNat - headerBytes) ResidentContainerLayout.maxContainerBytes))
    (hTotLe : s1.utf8ByteSize + s2.utf8ByteSize ≤ ResidentContainerLayout.maxContainerBytes)
    (hAllocRun : let tot := s1.utf8ByteSize + s2.utf8ByteSize
      let cap1 := min (hdr1.allocationBytes.toNat - headerBytes) ResidentContainerLayout.maxContainerBytes
      let rawCap := if hdr1.flags = liveFlag ∧ hdr1.refCount = 1 ∧ ws1.value ≠ ws2.value
        then cap1 + tot else 2 * tot
      let newCap := min ResidentContainerLayout.maxContainerBytes rawCap
      Wasm.TerminatesWith {} n allocCapIdx b
        [.i32 (UInt32.ofNat newCap), .i32 (UInt32.ofNat tot)]
        (fun st' vs => st' = b1 ∧ vs = [.i32 addr] ∧
          b1 = containerAllocationStore bAlloc addr ObjectKind.string.code stringUtf8Marker
            (UInt32.ofNat tot) 0 (UInt32.ofNat (align8 (headerBytes + newCap)))
            (UInt32.ofNat (headerBytes + tot)) ∧
          addr.toNat % target.heapAlignment = 0 ∧
          addr.toNat + align8 (headerBytes + newCap) ≤ UInt32.size ∧
          addr.toNat + align8 (headerBytes + newCap) ≤ bAlloc.mem.pages * wasmPageBytes))
    (hB1Str1Fit : (UInt32.ofNat ws1.value).toNat + headerBytes + s1.utf8ByteSize ≤ b1.mem.pages * wasmPageBytes)
    (hB1Str2Fit : (UInt32.ofNat ws2.value).toNat + headerBytes + s2.utf8ByteSize ≤ b1.mem.pages * wasmPageBytes)
    (hDisj1 : addr.toNat + headerBytes + s1.utf8ByteSize ≤ (UInt32.ofNat ws1.value).toNat + headerBytes ∨
      (UInt32.ofNat ws1.value).toNat + headerBytes + s1.utf8ByteSize ≤ addr.toNat + headerBytes)
    (hDisj2 : addr.toNat + headerBytes + s1.utf8ByteSize + s2.utf8ByteSize ≤ (UInt32.ofNat ws2.value).toNat + headerBytes ∨
      (UInt32.ofNat ws2.value).toNat + headerBytes + s2.utf8ByteSize ≤ addr.toNat + headerBytes + s1.utf8ByteSize)
    (hDecRun : Wasm.TerminatesWith {} n decIdx
      { b1 with mem := (copyMemBytes
          (copyMemBytes b1.mem (addr + UInt32.ofNat headerBytes)
            (fun i => b1.mem.bytes ((UInt32.ofNat ws1.value + UInt32.ofNat headerBytes).toNat + i)) s1.utf8ByteSize)
          (addr + UInt32.ofNat headerBytes + UInt32.ofNat s1.utf8ByteSize)
          (fun i => (copyMemBytes b1.mem (addr + UInt32.ofNat headerBytes)
            (fun i => b1.mem.bytes ((UInt32.ofNat ws1.value + UInt32.ofNat headerBytes).toNat + i)) s1.utf8ByteSize).bytes
            ((UInt32.ofNat ws2.value + UInt32.ofNat headerBytes).toNat + i)) s2.utf8ByteSize) }
      [.i32 1, .i32 (UInt32.ofNat ws1.value)]
      (fun st' vs => st' = b2 ∧ vs = []))
    (hB2Pages : 0 < b2.mem.pages) :
    Wasm.TerminatesWith {} n idx b
      ([.i32 (UInt32.ofNat ws2.value), .i32 (UInt32.ofNat ws1.value)] ++ tail)
      (fun b' out => b' = b2 ∧ out = .i32 addr :: tail ∧
        appendCopiesPreserveTail b1.mem addr ws1 ws2 s1 s2
          (min ResidentContainerLayout.maxContainerBytes
            (if hdr1.flags = liveFlag ∧ hdr1.refCount = 1 ∧ ws1.value ≠ ws2.value
              then min (hdr1.allocationBytes.toNat - headerBytes)
                  ResidentContainerLayout.maxContainerBytes +
                (s1.utf8ByteSize + s2.utf8ByteSize)
              else 2 * (s1.utf8ByteSize + s2.utf8ByteSize)))) := by
  have hBody := append_adapted_body hValCall hLenCall hCapCall hOomCall hCopyCall hAllocCapCall hDecCall hAdapt
  have hSig := FirTalos.Correctness.function_preserves_signature hAdapt
  have hNP : gf.numParams = 2 := by simp [Wasm.Function.numParams, hSig.1, ResidentString.appendFunction]
  have hNR : gf.results.length = 1 := by simp [hSig.2.2, ResidentString.appendFunction]
  have hLoc : gf.locals = List.replicate 13 .i32 := by rw [hSig.2.1]; rfl
  have hU32 : UInt32.size = 4294967296 := rfl
  have hHdr : headerBytes = 32 := rfl
  have hAlg : target.heapAlignment = 8 := rfl
  have hLenFits1 := hStr1.lenFits
  have hLenFits2 := hStr2.lenFits
  have hAllocGe1 : headerBytes + s1.utf8ByteSize ≤ hdr1.allocationBytes.toNat :=
    Nat.le_trans (by simp [align8]; omega) hStr1.allocGe
  have hAllocGe2 : headerBytes + s2.utf8ByteSize ≤ hdr2.allocationBytes.toNat :=
    Nat.le_trans (by simp [align8]; omega) hStr2.allocGe
  have hAS1 : (UInt32.ofNat ws1.value).toNat + hdr1.allocationBytes.toNat ≤ 4294967296 := hStr1.inAddrSpace
  have hAS2 : (UInt32.ofNat ws2.value).toNat + hdr2.allocationBytes.toNat ≤ 4294967296 := hStr2.inAddrSpace
  have hSrc1EndU32 : (UInt32.ofNat ws1.value).toNat + headerBytes + s1.utf8ByteSize ≤ UInt32.size := by
    have hAS := hAS1
    have hPayload := hAllocGe1
    omega
  have hSrc2EndU32 : (UInt32.ofNat ws2.value).toNat + headerBytes + s2.utf8ByteSize ≤ UInt32.size := by
    have hAS := hAS2
    have hPayload := hAllocGe2
    omega
  have hPages : 0 < b.mem.pages := by
    have hP := hStr1.inPages; have hB := hStr1.live.base; unfold heapBase wasmPageBytes at *; omega
  have hAllocLt : hdr1.allocationBytes.toNat < UInt32.size := hdr1.allocationBytes.toNat_lt
  have hEven1 : (1 : UInt32) &&& UInt32.ofNat ws1.value ≠ 1 := by
    intro h1
    have hAlign := hStr1.live.aligned
    have hM : (UInt32.ofNat ws1.value &&& UInt32.ofNat (target.heapAlignment - 1)).toNat = 0 := by
      rw [hAlign]; rfl
    rw [UInt32.toNat_and, show (UInt32.ofNat (target.heapAlignment - 1)).toNat = 7 by decide,
      show (7 : Nat) = 2 ^ 3 - 1 by decide, Nat.and_two_pow_sub_one_eq_mod] at hM
    have hE := congrArg UInt32.toNat h1
    rw [UInt32.toNat_and, show (1 : UInt32).toNat = 1 by decide, Nat.and_comm,
      Nat.and_two_pow_sub_one_eq_mod _ 1] at hE
    omega
  have hNe0_1 : UInt32.ofNat ws1.value ≠ 0 := by
    intro h0; have := hStr1.live.base; rw [h0] at this; unfold heapBase at this; simp at this
  set tot := s1.utf8ByteSize + s2.utf8ByteSize
  have hTotLt : tot < UInt32.size := by
    simpa [tot] using
      FirTalos.Binary.StringTailGrowth.shortStringPair_total_lt_u32 hStr1.short hStr2.short
  have hTotLtSum : s1.utf8ByteSize + s2.utf8ByteSize < UInt32.size := by
    simpa [tot] using hTotLt
  have hAddLen : UInt32.ofNat s2.utf8ByteSize + UInt32.ofNat s1.utf8ByteSize =
      UInt32.ofNat (s1.utf8ByteSize + s2.utf8ByteSize) := by
    apply UInt32.toNat_inj.mp
    rw [UInt32.toNat_add, UInt32.toNat_ofNat_of_lt' (by omega), UInt32.toNat_ofNat_of_lt' (by omega),
      UInt32.toNat_ofNat_of_lt' hTotLtSum, Nat.mod_eq_of_lt (by omega)]; omega
  have hAddLenComm : UInt32.ofNat s1.utf8ByteSize + UInt32.ofNat s2.utf8ByteSize =
      UInt32.ofNat (s1.utf8ByteSize + s2.utf8ByteSize) := by
    rw [UInt32.add_comm, hAddLen]
  have hNoOv : ¬ (UInt32.ofNat (s1.utf8ByteSize + s2.utf8ByteSize) < UInt32.ofNat s1.utf8ByteSize) := by
    change ¬ (UInt32.ofNat (s1.utf8ByteSize + s2.utf8ByteSize)).toNat < (UInt32.ofNat s1.utf8ByteSize).toNat
    rw [UInt32.toNat_ofNat_of_lt' hTotLtSum, UInt32.toNat_ofNat_of_lt' (by omega)]; omega
  have hW1lt : ws1.value < UInt32.size := by simpa [wordModulus, UInt32.size] using ws1.isLt
  have hW1nat : (UInt32.ofNat ws1.value).toNat = ws1.value := UInt32.toNat_ofNat_of_lt' hW1lt
  have hInFl : ¬ ((UInt32.ofNat ws1.value).toNat + (UInt32.ofNat headerFlagsOffset).toNat + 4 > b.mem.pages * 65536) := by
    have := hStr1.inPages; unfold wasmPageBytes at this
    rw [hW1nat, show (UInt32.ofNat headerFlagsOffset).toNat = 4 by decide]; omega
  have hInRc : ¬ ((UInt32.ofNat ws1.value).toNat + (UInt32.ofNat headerRefCountOffset).toNat + 4 > b.mem.pages * 65536) := by
    have := hStr1.inPages; unfold wasmPageBytes at this
    rw [hW1nat, show (UInt32.ofNat headerRefCountOffset).toNat = 8 by decide]; omega
  have hRdFl : b.mem.read32 (UInt32.ofNat ws1.value + UInt32.ofNat headerFlagsOffset) = hdr1.flags :=
    hStr1.headerAt.word 1 hdr1.flags rfl
  have hRdRc : b.mem.read32 (UInt32.ofNat ws1.value + UInt32.ofNat headerRefCountOffset) = hdr1.refCount :=
    hStr1.headerAt.word 2 hdr1.refCount rfl
  set cap1 := min (hdr1.allocationBytes.toNat - headerBytes) ResidentContainerLayout.maxContainerBytes
  set effExcl : Bool := decide (hdr1.flags = liveFlag ∧ hdr1.refCount = 1 ∧ ws1.value ≠ ws2.value)
  set rawCap := if hdr1.flags = liveFlag ∧ hdr1.refCount = 1 ∧ ws1.value ≠ ws2.value
      then cap1 + tot else 2 * tot
  set newCap := min ResidentContainerLayout.maxContainerBytes rawCap
  -- Shared tail starting at `selectGrowthCapacity` with `reuse = 0`, `excl = if effExcl then 1 else 0`
  have hAllocTail :
      Wasm.wp n
        (FirTalos.Binary.StringTailGrowth.selectGrowthCapacityProg 12 10 9 11 oomIdx ++ [
          .localGet 9, .localGet 11, .call allocCapIdx, .localSet 14,
          .localGet 14, .const (UInt32.ofNat headerBytes), .add,
          .localGet 0, .const (UInt32.ofNat headerBytes), .add, .localGet 7, .call copyIdx,
          .localGet 14, .const (UInt32.ofNat headerBytes), .localGet 7, .add, .add,
          .localGet 1, .const (UInt32.ofNat headerBytes), .add, .localGet 8, .call copyIdx] ++
          checkedDecProg 6 decIdx ++ [
          .localGet 14] ++
          FirTalos.Concrete.ResidentNat.retypeRawObjectResultProgram 2 3 4 ++
          FirTalos.functionTerminal sm ResidentString.appendFunction)
        (FirTalos.Correctness.FunctionBodyPost gf
          ([.i32 (UInt32.ofNat ws2.value), .i32 (UInt32.ofNat ws1.value)] ++ tail)
          (fun b' out => b' = b2 ∧ out = .i32 addr :: tail ∧
            appendCopiesPreserveTail b1.mem addr ws1 ws2 s1 s2 newCap))
        b
        { params := [.i32 (UInt32.ofNat ws1.value), .i32 (UInt32.ofNat ws2.value)],
          locals := [.i32 0, .i32 (b.mem.read32 0), .i32 0,
            .i32 (UInt32.ofNat ws1.value), .i32 (UInt32.ofNat ws1.value),
            .i32 (UInt32.ofNat s1.utf8ByteSize), .i32 (UInt32.ofNat s2.utf8ByteSize),
            .i32 (UInt32.ofNat tot), .i32 (UInt32.ofNat cap1), .i32 0,
            .i32 (if effExcl = true then 1 else 0), .i32 0, .i32 0],
          values := [] } {} := by
    unfold FirTalos.Binary.StringTailGrowth.selectGrowthCapacityProg
    have hTotLe' : tot ≤ ResidentContainerLayout.maxContainerBytes := by
      simpa [tot] using hTotLe
    have hRawGeTot : tot ≤ rawCap := by
      dsimp only [rawCap]; split <;> omega
    have hCapLtTot : hdr1.flags = liveFlag ∧ hdr1.refCount = 1 ∧ ws1.value ≠ ws2.value →
        cap1 < tot := by
      intro he
      by_contra hNotLt
      exact hNotReuse ⟨he.1, he.2.1, he.2.2, Nat.le_of_not_gt hNotLt⟩
    have hTwiceMaxLt : 2 * ResidentContainerLayout.maxContainerBytes < UInt32.size :=
      FirTalos.Binary.StringTailGrowth.maxContainerBytes_twice_lt_u32
    have hRawLtSize : rawCap < UInt32.size := by
      by_cases he : hdr1.flags = liveFlag ∧ hdr1.refCount = 1 ∧ ws1.value ≠ ws2.value
      · simp only [rawCap, if_pos he]
        have hCap := hCapLtTot he
        omega
      · simp only [rawCap, if_neg he]
        omega
    have hNewCapGeTot : tot ≤ newCap := by
      dsimp only [newCap]
      exact le_min hTotLe' hRawGeTot
    have hNewCapLt : newCap < UInt32.size := by
      dsimp only [newCap]
      exact lt_of_le_of_lt (Nat.min_le_left _ _)
        (by unfold ResidentContainerLayout.maxContainerBytes; omega)
    have hAllocFacts :
        b1 = containerAllocationStore bAlloc addr ObjectKind.string.code stringUtf8Marker
          (UInt32.ofNat tot) 0 (UInt32.ofNat (align8 (headerBytes + newCap)))
          (UInt32.ofNat (headerBytes + tot)) ∧
        addr.toNat % target.heapAlignment = 0 ∧
        addr.toNat + align8 (headerBytes + newCap) ≤ UInt32.size ∧
        addr.toNat + align8 (headerBytes + newCap) ≤ bAlloc.mem.pages * wasmPageBytes := by
      obtain ⟨N, hN⟩ := hAllocRun
      obtain ⟨vs, st', _, hPost⟩ := hN N (by omega)
      rcases hPost with ⟨_, _, hMem, hAligned, hFit, hIn⟩
      exact ⟨hMem, hAligned, hFit, hIn⟩
    rcases hAllocFacts with ⟨hB1Clear, _, hAllocEndU32, hAllocEndPages⟩
    have hPayloadEndRound : headerBytes + tot ≤ align8 (headerBytes + newCap) := by
      have hSize : headerBytes + tot ≤ headerBytes + newCap := by omega
      exact Nat.le_trans hSize (align8_ge (headerBytes + newCap))
    have hPayloadEndU32 : addr.toNat + headerBytes + tot ≤ UInt32.size := by
      have hEnd := hAllocEndU32
      omega
    have hB1Pages : b1.mem.pages = bAlloc.mem.pages := by
      rw [hB1Clear]
      simp [containerAllocationStore, FirTalos.Binary.ContainerTail.zeroTailFill_pages]
    have hPayloadEndPages : addr.toNat + headerBytes + tot ≤ b1.mem.pages * wasmPageBytes := by
      have hEnd := hAllocEndPages
      rw [hB1Pages]
      unfold wasmPageBytes at hEnd ⊢
      omega
    have hNoOvCap : ¬ (UInt32.ofNat rawCap < UInt32.ofNat tot) := by
      change ¬ (UInt32.ofNat rawCap).toNat < (UInt32.ofNat tot).toNat
      rw [UInt32.toNat_ofNat_of_lt' hRawLtSize, UInt32.toNat_ofNat_of_lt' hTotLt]; omega
    have hNoOversize : ¬ (UInt32.ofNat ResidentContainerLayout.maxContainerBytes < UInt32.ofNat tot) := by
      change ¬ (UInt32.ofNat ResidentContainerLayout.maxContainerBytes).toNat <
        (UInt32.ofNat tot).toNat
      rw [UInt32.toNat_ofNat_of_lt' (by
        unfold ResidentContainerLayout.maxContainerBytes UInt32.size; omega),
        UInt32.toNat_ofNat_of_lt' hTotLt]
      omega
    suffices hAfterCap : Wasm.wp n
        ([.localGet 11, .localGet 9, .ltU,
          .iff 0 0 [.const (UInt32.ofNat ResidentContainerLayout.maxContainerBytes), .localSet 11] [],
          .const (UInt32.ofNat ResidentContainerLayout.maxContainerBytes),
          .localGet 11, .ltU, .iff 0 0
            [.const (UInt32.ofNat ResidentContainerLayout.maxContainerBytes), .localSet 11] [],
          .localGet 9, .localGet 11, .call allocCapIdx, .localSet 14,
          .localGet 14, .const (UInt32.ofNat headerBytes), .add,
          .localGet 0, .const (UInt32.ofNat headerBytes), .add, .localGet 7, .call copyIdx,
          .localGet 14, .const (UInt32.ofNat headerBytes), .localGet 7, .add, .add,
          .localGet 1, .const (UInt32.ofNat headerBytes), .add, .localGet 8, .call copyIdx] ++
          checkedDecProg 6 decIdx ++ [
          .localGet 14] ++
          FirTalos.Concrete.ResidentNat.retypeRawObjectResultProgram 2 3 4 ++
          FirTalos.functionTerminal sm ResidentString.appendFunction)
        (FirTalos.Correctness.FunctionBodyPost gf
          ([.i32 (UInt32.ofNat ws2.value), .i32 (UInt32.ofNat ws1.value)] ++ tail)
          (fun b' out => b' = b2 ∧ out = .i32 addr :: tail ∧
            appendCopiesPreserveTail b1.mem addr ws1 ws2 s1 s2 newCap))
        b
        { params := [.i32 (UInt32.ofNat ws1.value), .i32 (UInt32.ofNat ws2.value)],
          locals := [.i32 0, .i32 (b.mem.read32 0), .i32 0,
            .i32 (UInt32.ofNat ws1.value), .i32 (UInt32.ofNat ws1.value),
            .i32 (UInt32.ofNat s1.utf8ByteSize), .i32 (UInt32.ofNat s2.utf8ByteSize),
            .i32 (UInt32.ofNat tot), .i32 (UInt32.ofNat cap1), .i32 (UInt32.ofNat rawCap),
            .i32 (if effExcl = true then 1 else 0), .i32 0, .i32 0],
          values := [] } {} by
      simp only [List.append_assoc, List.cons_append, Wasm.wp_const_cons, Wasm.wp_localGet_cons,
        Wasm.wp_ltU_cons, Wasm.Locals.get, List.length_cons, List.length_nil,
        Nat.reduceAdd, Nat.reduceSub, Nat.reduceLT, ↓reduceIte,
        List.getElem?_cons_zero, List.getElem?_cons_succ]
      apply Wasm.wp_iff_cons rfl
      rw [ite_eq_right hNoOversize]
      simp only [Wasm.wp_nil, List.take_zero, List.drop_zero, List.nil_append,
        show ¬ ((0 : UInt32) ≠ 0) by decide, ↓reduceIte]
      simp only [List.append_assoc, List.cons_append, Wasm.wp_localGet_cons, Wasm.Locals.get,
        List.length_cons, List.length_nil, Nat.reduceAdd, Nat.reduceSub, Nat.reduceLT, ↓reduceIte,
        List.getElem?_cons_zero, List.getElem?_cons_succ]
      apply Wasm.wp_iff_cons rfl
      by_cases hEx : hdr1.flags = liveFlag ∧ hdr1.refCount = 1 ∧ ws1.value ≠ ws2.value
      · have hE1 : effExcl = true := decide_eq_true hEx
        have hAddC : UInt32.ofNat tot + UInt32.ofNat cap1 = UInt32.ofNat rawCap := by
          have hRawEq : rawCap = cap1 + tot := by simp [rawCap, hEx]
          have hSum := uint32_ofNat_add_eq (a := cap1) (b := tot) (by omega) hTotLt (by omega)
          calc
            UInt32.ofNat tot + UInt32.ofNat cap1 = UInt32.ofNat cap1 + UInt32.ofNat tot :=
              UInt32.add_comm _ _
            _ = UInt32.ofNat (cap1 + tot) := hSum
            _ = UInt32.ofNat rawCap := by rw [hRawEq]
        rw [hE1, ite_eq_left rfl, ite_eq_left (by decide)]
        simp only [Wasm.wp_localGet_cons, Wasm.wp_add_cons, Wasm.wp_localSet_cons, Wasm.wp_nil,
          Wasm.Locals.get, Wasm.Locals.set?, List.length_cons, List.length_nil,
          Nat.reduceAdd, Nat.reduceSub, Nat.reduceLT, ↓reduceIte,
          List.getElem?_cons_zero, List.getElem?_cons_succ, List.set_cons_zero, List.set_cons_succ,
          List.take_zero, List.drop_zero, List.nil_append, hAddC]
        simpa [List.append_assoc, hE1] using hAfterCap
      · have hE0 : effExcl = false := decide_eq_false hEx
        have hAddC : UInt32.ofNat tot + UInt32.ofNat tot = UInt32.ofNat rawCap := by
          have hRawEq : rawCap = 2 * tot := by simp [rawCap, hEx]
          rw [hRawEq]
          simpa [two_mul] using uint32_ofNat_add_eq hTotLt hTotLt (by omega)
        rw [hE0, ite_eq_right (by decide), ite_eq_right (by decide)]
        simp only [Wasm.wp_localGet_cons, Wasm.wp_add_cons, Wasm.wp_localSet_cons, Wasm.wp_nil,
          Wasm.Locals.get, Wasm.Locals.set?, List.length_cons, List.length_nil,
          Nat.reduceAdd, Nat.reduceSub, Nat.reduceLT, ↓reduceIte,
          List.getElem?_cons_zero, List.getElem?_cons_succ, List.set_cons_zero, List.set_cons_succ,
          List.take_zero, List.drop_zero, List.nil_append, hAddC]
        simpa [List.append_assoc, hE0] using hAfterCap
    have hAfterAlloc : Wasm.wp n
        ([.localGet 9, .localGet 11, .call allocCapIdx, .localSet 14,
          .localGet 14, .const (UInt32.ofNat headerBytes), .add,
          .localGet 0, .const (UInt32.ofNat headerBytes), .add, .localGet 7, .call copyIdx,
          .localGet 14, .const (UInt32.ofNat headerBytes), .localGet 7, .add, .add,
          .localGet 1, .const (UInt32.ofNat headerBytes), .add, .localGet 8, .call copyIdx] ++
          checkedDecProg 6 decIdx ++ [
          .localGet 14] ++
          FirTalos.Concrete.ResidentNat.retypeRawObjectResultProgram 2 3 4 ++
          FirTalos.functionTerminal sm ResidentString.appendFunction)
        (FirTalos.Correctness.FunctionBodyPost gf
          ([.i32 (UInt32.ofNat ws2.value), .i32 (UInt32.ofNat ws1.value)] ++ tail)
          (fun b' out => b' = b2 ∧ out = .i32 addr :: tail ∧
            appendCopiesPreserveTail b1.mem addr ws1 ws2 s1 s2 newCap))
        b
        { params := [.i32 (UInt32.ofNat ws1.value), .i32 (UInt32.ofNat ws2.value)],
          locals := [.i32 0, .i32 (b.mem.read32 0), .i32 0,
            .i32 (UInt32.ofNat ws1.value), .i32 (UInt32.ofNat ws1.value),
            .i32 (UInt32.ofNat s1.utf8ByteSize), .i32 (UInt32.ofNat s2.utf8ByteSize),
            .i32 (UInt32.ofNat tot), .i32 (UInt32.ofNat cap1), .i32 (UInt32.ofNat newCap),
            .i32 (if effExcl = true then 1 else 0), .i32 0, .i32 0],
          values := [] } {} := by
      simp only [List.append_assoc, List.cons_append, Wasm.wp_localGet_cons, Wasm.Locals.get,
        List.length_cons, List.length_nil, Nat.reduceAdd, Nat.reduceSub, Nat.reduceLT, ↓reduceIte,
        List.getElem?_cons_zero, List.getElem?_cons_succ]
      let sAlloc : Wasm.Locals := {
        params := [.i32 (UInt32.ofNat ws1.value), .i32 (UInt32.ofNat ws2.value)],
        locals := [.i32 0, .i32 (b.mem.read32 0), .i32 0,
          .i32 (UInt32.ofNat ws1.value), .i32 (UInt32.ofNat ws1.value),
          .i32 (UInt32.ofNat s1.utf8ByteSize), .i32 (UInt32.ofNat s2.utf8ByteSize),
          .i32 (UInt32.ofNat tot), .i32 (UInt32.ofNat cap1), .i32 (UInt32.ofNat newCap),
          .i32 (if effExcl = true then 1 else 0), .i32 0, .i32 0],
        values := [.i32 (UInt32.ofNat newCap), .i32 (UInt32.ofNat tot)] }
      refine Wasm.wp_call_tw (id := allocCapIdx) (st := b) (s := sAlloc) hAllocRun ?_
      rintro st' _ ⟨hEq, rfl, _, _, _, _⟩; subst st'
      have hD1Eq : UInt32.ofNat headerBytes + addr = addr + UInt32.ofNat headerBytes := UInt32.add_comm _ _
      have hS1Eq : UInt32.ofNat headerBytes + UInt32.ofNat ws1.value =
          UInt32.ofNat ws1.value + UInt32.ofNat headerBytes := UInt32.add_comm _ _
      have hD2Eq : UInt32.ofNat s1.utf8ByteSize + UInt32.ofNat headerBytes + addr =
          addr + UInt32.ofNat headerBytes + UInt32.ofNat s1.utf8ByteSize := by
        rw [UInt32.add_comm (UInt32.ofNat s1.utf8ByteSize), UInt32.add_assoc,
          UInt32.add_comm (UInt32.ofNat s1.utf8ByteSize), ← UInt32.add_assoc,
          UInt32.add_comm (UInt32.ofNat headerBytes)]
      have hS2Eq : UInt32.ofNat headerBytes + UInt32.ofNat ws2.value =
          UInt32.ofNat ws2.value + UInt32.ofNat headerBytes := UInt32.add_comm _ _
      have hD1Le : (addr + UInt32.ofNat headerBytes).toNat ≤ addr.toNat + headerBytes := by
        rw [UInt32.toNat_add, show (UInt32.ofNat headerBytes).toNat = headerBytes by decide]
        exact Nat.mod_le _ _
      have hD2Le : (addr + UInt32.ofNat headerBytes + UInt32.ofNat s1.utf8ByteSize).toNat ≤
          addr.toNat + headerBytes + s1.utf8ByteSize := by
        rw [UInt32.toNat_add, UInt32.toNat_ofNat_of_lt' (by omega)]
        exact le_trans (Nat.mod_le _ _) (by omega)
      have hD1NatPos : 0 < tot →
          (addr + UInt32.ofNat headerBytes).toNat = addr.toNat + headerBytes := by
        intro hTotPos
        have hD1StartLt : addr.toNat + headerBytes < UInt32.size := by
          dsimp only [tot] at hTotPos
          omega
        rw [UInt32.toNat_add, show (UInt32.ofNat headerBytes).toNat = headerBytes by decide,
          Nat.mod_eq_of_lt hD1StartLt]
      have hD2NatPos : 0 < s2.utf8ByteSize →
          (addr + UInt32.ofNat headerBytes + UInt32.ofNat s1.utf8ByteSize).toNat =
            addr.toNat + headerBytes + s1.utf8ByteSize := by
        intro hS2Pos
        have hD2StartLt : addr.toNat + headerBytes + s1.utf8ByteSize < UInt32.size := by
          omega
        rw [UInt32.toNat_add, hD1NatPos (by dsimp only [tot]; omega),
          UInt32.toNat_ofNat_of_lt' (by omega), Nat.mod_eq_of_lt hD2StartLt]
      have hS1NatPos : 0 < s1.utf8ByteSize →
          (UInt32.ofNat ws1.value + UInt32.ofNat headerBytes).toNat =
            (UInt32.ofNat ws1.value).toNat + headerBytes := by
        intro hS1Pos
        have hS1StartLt : (UInt32.ofNat ws1.value).toNat + headerBytes < UInt32.size := by
          omega
        rw [UInt32.toNat_add, show (UInt32.ofNat headerBytes).toNat = headerBytes by decide,
          Nat.mod_eq_of_lt hS1StartLt]
      have hS2NatPos : 0 < s2.utf8ByteSize →
          (UInt32.ofNat ws2.value + UInt32.ofNat headerBytes).toNat =
            (UInt32.ofNat ws2.value).toNat + headerBytes := by
        intro hS2Pos
        have hS2StartLt : (UInt32.ofNat ws2.value).toNat + headerBytes < UInt32.size := by
          omega
        rw [UInt32.toNat_add, show (UInt32.ofNat headerBytes).toNat = headerBytes by decide,
          Nat.mod_eq_of_lt hS2StartLt]
      have hS1Le : (UInt32.ofNat ws1.value + UInt32.ofNat headerBytes).toNat ≤
          (UInt32.ofNat ws1.value).toNat + headerBytes := by
        rw [UInt32.toNat_add, show (UInt32.ofNat headerBytes).toNat = headerBytes by decide]
        exact Nat.mod_le _ _
      have hS2Le : (UInt32.ofNat ws2.value + UInt32.ofNat headerBytes).toNat ≤
          (UInt32.ofNat ws2.value).toNat + headerBytes := by
        rw [UInt32.toNat_add, show (UInt32.ofNat headerBytes).toNat = headerBytes by decide]
        exact Nat.mod_le _ _
      have hCursorLt : headerBytes + tot < UInt32.size := by
        have hCapLt : ResidentContainerLayout.maxContainerBytes < UInt32.size := by
          unfold ResidentContainerLayout.maxContainerBytes UInt32.size
          omega
        omega
      have hNewCapLeMax : newCap ≤ ResidentContainerLayout.maxContainerBytes :=
        Nat.min_le_left _ _
      have hEndLt : align8 (headerBytes + newCap) < UInt32.size := by
        unfold align8 ResidentContainerLayout.maxContainerBytes UInt32.size headerBytes at *
        omega
      have hCopy1Fits : (addr + UInt32.ofNat headerBytes).toNat + s1.utf8ByteSize ≤ UInt32.size := by
        have hPayloadEnd : addr.toNat + headerBytes + tot ≤ UInt32.size := hPayloadEndU32
        omega
      have hCopy1Pages : (addr + UInt32.ofNat headerBytes).toNat + s1.utf8ByteSize ≤
          b1.mem.pages * wasmPageBytes := by
        have hPayloadEnd := hPayloadEndPages
        omega
      have hCopy1Before :
          (addr + UInt32.ofNat headerBytes).toNat + s1.utf8ByteSize ≤
            addr.toNat + (UInt32.ofNat (headerBytes + tot)).toNat := by
        rw [UInt32.toNat_ofNat_of_lt' hCursorLt]
        omega
      have hCopy2Fits :
          (addr + UInt32.ofNat headerBytes + UInt32.ofNat s1.utf8ByteSize).toNat +
            s2.utf8ByteSize ≤ UInt32.size := by
        have hPayloadEnd : addr.toNat + headerBytes + tot ≤ UInt32.size := hPayloadEndU32
        omega
      have hCopy2Pages :
          (addr + UInt32.ofNat headerBytes + UInt32.ofNat s1.utf8ByteSize).toNat +
            s2.utf8ByteSize ≤ b1.mem.pages * wasmPageBytes := by
        have hPayloadEnd := hPayloadEndPages
        omega
      have hCopy2Before :
          (addr + UInt32.ofNat headerBytes + UInt32.ofNat s1.utf8ByteSize).toNat +
            s2.utf8ByteSize ≤ addr.toNat + (UInt32.ofNat (headerBytes + tot)).toNat := by
        rw [UInt32.toNat_ofNat_of_lt' hCursorLt]
        omega
      have hCopy1SrcFit : (UInt32.ofNat ws1.value + UInt32.ofNat headerBytes).toNat +
          s1.utf8ByteSize ≤ b1.mem.pages * wasmPageBytes := by
        have hB := hB1Str1Fit
        omega
      have hCopy1SrcU32 : (UInt32.ofNat ws1.value + UInt32.ofNat headerBytes).toNat +
          s1.utf8ByteSize ≤ UInt32.size := by
        have hU := hSrc1EndU32
        omega
      have hCopy1Disj :
          (addr + UInt32.ofNat headerBytes).toNat + s1.utf8ByteSize ≤
              (UInt32.ofNat ws1.value + UInt32.ofNat headerBytes).toNat ∨
          (UInt32.ofNat ws1.value + UInt32.ofNat headerBytes).toNat + s1.utf8ByteSize ≤
              (addr + UInt32.ofNat headerBytes).toNat := by
        by_cases hS1Zero : s1.utf8ByteSize = 0
        · rcases Nat.le_total (addr + UInt32.ofNat headerBytes).toNat
            (UInt32.ofNat ws1.value + UInt32.ofNat headerBytes).toNat with h | h
          · exact Or.inl (by simpa [hS1Zero] using h)
          · exact Or.inr (by simpa [hS1Zero] using h)
        · rw [hD1NatPos (by dsimp only [tot]; omega), hS1NatPos (by omega)]
          exact hDisj1
      have hCopy2SrcFit : (UInt32.ofNat ws2.value + UInt32.ofNat headerBytes).toNat +
          s2.utf8ByteSize ≤ b1.mem.pages * wasmPageBytes := by
        have hB := hB1Str2Fit
        omega
      have hCopy2SrcU32 : (UInt32.ofNat ws2.value + UInt32.ofNat headerBytes).toNat +
          s2.utf8ByteSize ≤ UInt32.size := by
        have hU := hSrc2EndU32
        omega
      have hCopy2Disj :
          (addr + UInt32.ofNat headerBytes + UInt32.ofNat s1.utf8ByteSize).toNat +
              s2.utf8ByteSize ≤ (UInt32.ofNat ws2.value + UInt32.ofNat headerBytes).toNat ∨
          (UInt32.ofNat ws2.value + UInt32.ofNat headerBytes).toNat + s2.utf8ByteSize ≤
              (addr + UInt32.ofNat headerBytes + UInt32.ofNat s1.utf8ByteSize).toNat := by
        by_cases hS2Zero : s2.utf8ByteSize = 0
        · rcases Nat.le_total
            (addr + UInt32.ofNat headerBytes + UInt32.ofNat s1.utf8ByteSize).toNat
            (UInt32.ofNat ws2.value + UInt32.ofNat headerBytes).toNat with h | h
          · exact Or.inl (by simpa [hS2Zero] using h)
          · exact Or.inr (by simpa [hS2Zero] using h)
        · rw [hD2NatPos (by omega), hS2NatPos (by omega)]
          exact hDisj2
      have hCopy2PagesCall :
          (UInt32.ofNat s1.utf8ByteSize + UInt32.ofNat headerBytes + addr).toNat +
              s2.utf8ByteSize ≤ b1.mem.pages * wasmPageBytes := by
        rw [hD2Eq]
        exact hCopy2Pages
      have hCopy2SrcFitCall :
          (UInt32.ofNat headerBytes + UInt32.ofNat ws2.value).toNat +
              s2.utf8ByteSize ≤ b1.mem.pages * wasmPageBytes := by
        rw [hS2Eq]
        exact hCopy2SrcFit
      have hCopy2FitsCall :
          (UInt32.ofNat s1.utf8ByteSize + UInt32.ofNat headerBytes + addr).toNat +
              s2.utf8ByteSize ≤ UInt32.size := by
        rw [hD2Eq]
        exact hCopy2Fits
      have hCopy2SrcU32Call :
          (UInt32.ofNat headerBytes + UInt32.ofNat ws2.value).toNat +
              s2.utf8ByteSize ≤ UInt32.size := by
        rw [hS2Eq]
        exact hCopy2SrcU32
      have hCopy2DisjCall :
          (UInt32.ofNat s1.utf8ByteSize + UInt32.ofNat headerBytes + addr).toNat +
              s2.utf8ByteSize ≤ (UInt32.ofNat headerBytes + UInt32.ofNat ws2.value).toNat ∨
          (UInt32.ofNat headerBytes + UInt32.ofNat ws2.value).toNat +
              s2.utf8ByteSize ≤ (UInt32.ofNat s1.utf8ByteSize + UInt32.ofNat headerBytes + addr).toNat := by
        rw [hD2Eq, hS2Eq]
        exact hCopy2Disj
      have hCopyPad : appendCopiesPreserveTail b1.mem addr ws1 ws2 s1 s2 newCap := by
        intro i hiStart hiEnd
        rw [hB1Clear]
        have hInside :
            addr.toNat + (UInt32.ofNat (headerBytes + tot)).toNat ≤ i.toNat ∧
            i.toNat < addr.toNat + (UInt32.ofNat (align8 (headerBytes + newCap))).toNat := by
          rw [UInt32.toNat_ofNat_of_lt' hCursorLt, UInt32.toNat_ofNat_of_lt' hEndLt]
          exact ⟨by simpa [tot, Nat.add_assoc] using hiStart, hiEnd⟩
        exact FirTalos.Binary.StringTailFrame.twoCopyMemBytes_preserves_zeroTail
          (mem := writeHeader32Aux2 bAlloc.mem addr ObjectKind.string.code stringUtf8Marker
            (UInt32.ofNat tot) 0 (UInt32.ofNat (align8 (headerBytes + newCap))))
          (address := addr) (cursor := UInt32.ofNat (headerBytes + tot))
          (endOffset := UInt32.ofNat (align8 (headerBytes + newCap)))
          (dst1 := addr + UInt32.ofNat headerBytes)
          (dst2 := addr + UInt32.ofNat headerBytes + UInt32.ofNat s1.utf8ByteSize)
          hCopy1Fits hCopy1Before hCopy2Fits hCopy2Before hInside
      simp only [Wasm.wp_localSet_cons, Wasm.wp_localGet_cons, Wasm.wp_const_cons, Wasm.wp_add_cons,
        Wasm.Locals.set?, Wasm.Locals.get, List.length_cons, List.length_nil,
        Nat.reduceAdd, Nat.reduceSub, Nat.reduceLT, ↓reduceIte,
        List.set_cons_zero, List.set_cons_succ, List.getElem?_cons_zero, List.getElem?_cons_succ,
        hD1Eq, hS1Eq]
      let bAfterCopy1 : Wasm.Store Unit := { b1 with mem :=
        (copyMemBytes b1.mem (addr + UInt32.ofNat headerBytes)
          (fun i => b1.mem.bytes
            ((UInt32.ofNat ws1.value + UInt32.ofNat headerBytes).toNat + i)) s1.utf8ByteSize) }
      have hCopy2PagesAfter :
          (UInt32.ofNat s1.utf8ByteSize + UInt32.ofNat headerBytes + addr).toNat +
              s2.utf8ByteSize ≤ bAfterCopy1.mem.pages * wasmPageBytes := by
        simpa [bAfterCopy1] using hCopy2PagesCall
      have hCopy2SrcFitAfter :
          (UInt32.ofNat headerBytes + UInt32.ofNat ws2.value).toNat +
              s2.utf8ByteSize ≤ bAfterCopy1.mem.pages * wasmPageBytes := by
        simpa [bAfterCopy1] using hCopy2SrcFitCall
      have hCopy2Run : Wasm.TerminatesWith {} n copyIdx bAfterCopy1
          [.i32 (UInt32.ofNat s2.utf8ByteSize),
            .i32 (UInt32.ofNat headerBytes + UInt32.ofNat ws2.value),
            .i32 (UInt32.ofNat s1.utf8ByteSize + UInt32.ofNat headerBytes + addr)]
          (fun st' vs => st' = { bAfterCopy1 with mem :=
            (copyMemBytes bAfterCopy1.mem
              (UInt32.ofNat s1.utf8ByteSize + UInt32.ofNat headerBytes + addr)
              (fun i => bAfterCopy1.mem.bytes
                ((UInt32.ofNat headerBytes + UInt32.ofNat ws2.value).toNat + i)) s2.utf8ByteSize) } ∧
            vs = []) := by
        exact copyBytes_runs (b := bAfterCopy1)
          (dst := UInt32.ofNat s1.utf8ByteSize + UInt32.ofNat headerBytes + addr)
          (src := UInt32.ofNat headerBytes + UInt32.ofNat ws2.value)
          (cnt := s2.utf8ByteSize) hClosed hCopyAdapt hCopyFound (by omega)
          hCopy2PagesAfter hCopy2SrcFitAfter hCopy2FitsCall hCopy2SrcU32Call hCopy2DisjCall
      have hCopy1RunRaw : Wasm.TerminatesWith {} n copyIdx b1
          [.i32 (UInt32.ofNat s1.utf8ByteSize),
            .i32 (UInt32.ofNat headerBytes + UInt32.ofNat ws1.value),
            .i32 (UInt32.ofNat headerBytes + addr)]
          (fun st' vs => st' = { b1 with mem := (
            copyMemBytes b1.mem (UInt32.ofNat headerBytes + addr)
              (fun i => b1.mem.bytes
                ((UInt32.ofNat headerBytes + UInt32.ofNat ws1.value).toNat + i))
              s1.utf8ByteSize) } ∧ vs = []) := by
        exact copyBytes_runs (b := b1) (dst := UInt32.ofNat headerBytes + addr)
          (src := UInt32.ofNat headerBytes + UInt32.ofNat ws1.value)
          (cnt := s1.utf8ByteSize) hClosed hCopyAdapt hCopyFound (by omega)
          (by simpa [hD1Eq] using hCopy1Pages)
          (by simpa [hS1Eq] using hCopy1SrcFit)
          (by simpa [hD1Eq] using hCopy1Fits)
          (by simpa [hS1Eq] using hCopy1SrcU32)
          (by simpa [hD1Eq, hS1Eq] using hCopy1Disj)
      have hCopy1Run : Wasm.TerminatesWith {} n copyIdx b1
          [.i32 (UInt32.ofNat s1.utf8ByteSize),
            .i32 (UInt32.ofNat headerBytes + UInt32.ofNat ws1.value),
            .i32 (UInt32.ofNat headerBytes + addr)]
          (fun st' vs => st' = bAfterCopy1 ∧ vs = []) := by
        simpa [bAfterCopy1, hD1Eq, hS1Eq] using hCopy1RunRaw
      refine Wasm.wp_call_tw hCopy1Run ?_
      rintro st' _ ⟨hEq, rfl⟩; subst st'
      simp only [Wasm.wp_localGet_cons, Wasm.wp_const_cons, Wasm.wp_add_cons, Wasm.Locals.get,
        List.length_cons, List.length_nil, Nat.reduceAdd, Nat.reduceSub, Nat.reduceLT, ↓reduceIte,
        List.getElem?_cons_zero, List.getElem?_cons_succ, hD2Eq, hS2Eq]
      refine Wasm.wp_call_tw (by simpa [bAfterCopy1] using hCopy2Run) ?_
      rintro st' _ ⟨hEq, rfl⟩; subst st'
      refine wp_checkedDec (valIdx := 6) (decIdx := decIdx) (val := UInt32.ofNat ws1.value) (st' := b2)
        rfl (.inr ⟨hEven1, hNe0_1,
          by simpa [bAfterCopy1, hD1Eq, hS1Eq, hD2Eq, ← hS2Eq] using hDecRun⟩) ?_
      simp only [Wasm.wp_localGet_cons, Wasm.Locals.get, List.length_cons,
        List.length_nil, Nat.reduceAdd, Nat.reduceSub, Nat.reduceLT, ↓reduceIte,
        List.getElem?_cons_zero, List.getElem?_cons_succ]
      refine wp_retypeRaw_append hB2Pages rfl rfl rfl rfl rfl rfl ?_
      simp only [FirTalos.Correctness.FunctionBodyPost, hNP, hNR, List.drop_succ_cons, List.drop_zero,
        List.take_succ_cons, List.take_zero, List.cons_append, List.nil_append]
      exact ⟨trivial, trivial, hCopyPad⟩
    simp only [List.append_assoc, List.cons_append, Wasm.wp_localGet_cons, Wasm.wp_ltU_cons,
    Wasm.Locals.get, List.length_cons, List.length_nil, Nat.reduceAdd, Nat.reduceSub,
    Nat.reduceLT, ↓reduceIte, List.getElem?_cons_zero, List.getElem?_cons_succ]
    rw [ite_eq_right hNoOvCap]
    apply Wasm.wp_iff_cons rfl
    simp only [Wasm.wp_nil, List.take_zero, List.drop_zero, List.nil_append,
      show ¬ ((0 : UInt32) ≠ 0) by decide, ↓reduceIte]
    simp only [Wasm.wp_const_cons, Wasm.wp_localGet_cons, Wasm.wp_ltU_cons, Wasm.Locals.get,
    List.length_cons, List.length_nil, Nat.reduceAdd, Nat.reduceSub, Nat.reduceLT, ↓reduceIte,
    List.getElem?_cons_zero, List.getElem?_cons_succ]
    by_cases hRawOver : ResidentContainerLayout.maxContainerBytes < rawCap
    · have hRawOverU : UInt32.ofNat ResidentContainerLayout.maxContainerBytes < UInt32.ofNat rawCap := by
        change (UInt32.ofNat ResidentContainerLayout.maxContainerBytes).toNat <
          (UInt32.ofNat rawCap).toNat
        rw [UInt32.toNat_ofNat_of_lt' (by unfold ResidentContainerLayout.maxContainerBytes UInt32.size; omega),
          UInt32.toNat_ofNat_of_lt' hRawLtSize]
        exact hRawOver
      rw [ite_eq_left hRawOverU]
      apply Wasm.wp_iff_cons rfl
      simp only [Wasm.wp_const_cons, Wasm.wp_localSet_cons, Wasm.Locals.set?, Wasm.wp_nil,
      List.length_cons, List.length_nil, Nat.reduceAdd, Nat.reduceSub, Nat.reduceLT, ↓reduceIte,
      List.set_cons_zero, List.set_cons_succ, List.take_zero, List.drop_zero, List.nil_append]
      simpa [List.append_assoc, newCap, Nat.min_eq_left (Nat.le_of_lt hRawOver)] using hAfterAlloc
    · have hRawNotOver : ¬ (UInt32.ofNat ResidentContainerLayout.maxContainerBytes < UInt32.ofNat rawCap) := by
        change ¬ (UInt32.ofNat ResidentContainerLayout.maxContainerBytes).toNat <
          (UInt32.ofNat rawCap).toNat
        rw [UInt32.toNat_ofNat_of_lt' (by unfold ResidentContainerLayout.maxContainerBytes UInt32.size; omega),
          UInt32.toNat_ofNat_of_lt' hRawLtSize]
        exact hRawOver
      rw [ite_eq_right hRawNotOver]
      apply Wasm.wp_iff_cons rfl
      simp only [Wasm.wp_nil, List.take_zero, List.drop_zero, List.nil_append, ↓reduceIte]
      simpa [List.append_assoc, newCap,
      Nat.min_eq_right (Nat.le_of_not_gt hRawOver)] using hAfterAlloc
  refine terminatesWith_of_wp_closed hClosed hFound ?_
  rw [hBody]
  have hInitEq : gf.toLocals
      ((([Wasm.Value.i32 (UInt32.ofNat ws2.value), .i32 (UInt32.ofNat ws1.value)] ++ tail) : List Wasm.Value).take gf.numParams).reverse =
      { params := [.i32 (UInt32.ofNat ws1.value), .i32 (UInt32.ofNat ws2.value)],
        locals := List.replicate 13 (.i32 0), values := [] } := by
    simp [Wasm.Function.toLocals, hNP, hLoc, Wasm.ValueType.zero]
  rw [hInitEq]
  simp only [List.append_assoc, List.replicate]
  simp only [List.cons_append, Wasm.wp_localGet_cons, Wasm.Locals.get, List.length_cons,
    List.length_nil, List.getElem?_cons_zero]
  refine Wasm.wp_call_tw (hVal1Run []) ?_; rintro st' _ ⟨hEq, rfl⟩; subst st'
  simp only [Wasm.wp_localGet_cons, Wasm.Locals.get, List.length_cons, List.length_nil,
    List.getElem?_cons_succ, List.getElem?_cons_zero]
  refine Wasm.wp_call_tw (hVal2Run []) ?_; rintro st' _ ⟨hEq, rfl⟩; subst st'
  refine wp_captureOwnedObject (objIdx := 0) (savedIdx := 3) (addrIdx := 5) (tobjIdx := 6)
    (val := UInt32.ofNat ws1.value) hPages rfl rfl rfl rfl rfl rfl ?_
  simp only [Wasm.wp_localGet_cons, Wasm.Locals.get, List.length_cons,
    List.length_nil, List.getElem?_cons_zero]
  refine Wasm.wp_call_tw (byteLength_runs hClosed hLenAdapt hLenFound ⟨hdr1, hStr1⟩ (tail := [])) ?_
  rintro st' _ ⟨hEq, rfl⟩; subst st'
  simp only [Wasm.wp_localSet_cons, Wasm.wp_localGet_cons, Wasm.Locals.set?, Wasm.Locals.get,
    List.length_cons, List.length_nil, Nat.reduceAdd, Nat.reduceSub, Nat.reduceLT, ↓reduceIte,
    List.set_cons_zero, List.set_cons_succ, List.getElem?_cons_succ, List.getElem?_cons_zero]
  refine Wasm.wp_call_tw (byteLength_runs hClosed hLenAdapt hLenFound ⟨hdr2, hStr2⟩ (tail := [])) ?_
  rintro st' _ ⟨hEq, rfl⟩; subst st'
  simp only [Wasm.wp_localSet_cons, Wasm.wp_localGet_cons, Wasm.wp_add_cons, Wasm.wp_ltU_cons,
    Wasm.Locals.set?, Wasm.Locals.get, List.length_cons, List.length_nil,
    Nat.reduceAdd, Nat.reduceSub, Nat.reduceLT, ↓reduceIte,
    List.set_cons_zero, List.set_cons_succ, List.getElem?_cons_zero, List.getElem?_cons_succ,
    hAddLen, ite_eq_right hNoOv]
  apply Wasm.wp_iff_cons rfl; rw [ite_eq_right (by decide)]
  simp only [Wasm.wp_nil, List.take_zero, List.drop_zero, List.nil_append,
    Wasm.wp_localGet_cons, Wasm.Locals.get, List.length_cons, List.length_nil,
    List.getElem?_cons_zero]
  refine Wasm.wp_call_tw (capacity_runs hClosed hCapAdapt hCapFound hStr1 (tail := [])) ?_
  rintro st' _ ⟨hEq, rfl⟩; subst st'
  simp only [Wasm.wp_localSet_cons, Wasm.Locals.set?, List.length_cons, List.length_nil,
    Nat.reduceAdd, Nat.reduceSub, Nat.reduceLT, ↓reduceIte, List.set_cons_zero, List.set_cons_succ,
    selectExclusiveAndReusableProg, List.cons_append, Wasm.wp_const_cons, Wasm.wp_localGet_cons,
    Wasm.wp_load32_cons, ite_eq_right hInFl, hRdFl, Wasm.wp_eq_cons, Wasm.Locals.get,
    List.getElem?_cons_zero]
  -- Evaluate `selectExclusive`, `selectReusable`, and aliasing guard
  apply Wasm.wp_iff_cons rfl
  by_cases hFl : hdr1.flags = liveFlag
  · rw [ite_eq_left hFl, ite_eq_left (by decide)]
    simp only [Wasm.wp_localGet_cons, Wasm.wp_load32_cons, ite_eq_right hInRc, hRdRc,
      Wasm.wp_const_cons, Wasm.wp_eq_cons, Wasm.Locals.get, List.length_cons, List.length_nil,
      Nat.reduceAdd, Nat.reduceLT, ↓reduceIte, List.getElem?_cons_zero]
    apply Wasm.wp_iff_cons rfl
    by_cases hRc : hdr1.refCount = 1
    · rw [ite_eq_left hRc, ite_eq_left (by decide)]
      simp only [Wasm.wp_const_cons, Wasm.wp_localSet_cons, Wasm.wp_nil, Wasm.Locals.set?,
        List.length_cons, List.length_nil, Nat.reduceAdd, Nat.reduceSub, Nat.reduceLT, ↓reduceIte,
        List.set_cons_zero, List.set_cons_succ, List.take_zero, List.drop_zero, List.nil_append,
        Wasm.wp_localGet_cons, Wasm.Locals.get, List.getElem?_cons_zero, List.getElem?_cons_succ]
      apply Wasm.wp_iff_cons rfl; rw [ite_eq_left (by decide)]
      simp only [Wasm.wp_localGet_cons, Wasm.wp_ltU_cons, Wasm.Locals.get, List.length_cons,
        List.length_nil, Nat.reduceAdd, Nat.reduceSub, Nat.reduceLT, ↓reduceIte,
        List.getElem?_cons_zero, List.getElem?_cons_succ]
      apply Wasm.wp_iff_cons rfl
      by_cases hAlias : ws1.value = ws2.value
      · have hEqU : UInt32.ofNat ws1.value = UInt32.ofNat ws2.value := by rw [hAlias]
        have hE0 : effExcl = false := decide_eq_false (fun h => h.2.2 hAlias)
        by_cases hCapLt : cap1 < tot
        · have hLtU : UInt32.ofNat cap1 < UInt32.ofNat tot := by
            change (UInt32.ofNat cap1).toNat < (UInt32.ofNat tot).toNat
            rw [UInt32.toNat_ofNat_of_lt' (by omega), UInt32.toNat_ofNat_of_lt' hTotLt]; exact hCapLt
          rw [ite_eq_left hLtU, ite_eq_left (by decide)]
          simp only [Wasm.wp_nil, List.take_zero, List.drop_zero, List.nil_append,
            Wasm.wp_eq_cons, List.length_cons,
            List.length_nil, Nat.reduceAdd, Nat.reduceLT, ↓reduceIte,
            List.getElem?_cons_zero, List.getElem?_cons_succ, ite_eq_left hEqU]
          apply Wasm.wp_iff_cons rfl; rw [ite_eq_left (by decide)]
          simp only [Wasm.wp_const_cons, Wasm.wp_localSet_cons, Wasm.wp_nil, Wasm.Locals.set?,
            List.length_cons, List.length_nil, Nat.reduceAdd, Nat.reduceSub, Nat.reduceLT, ↓reduceIte,
            List.set_cons_zero, List.set_cons_succ, List.take_zero, List.drop_zero, List.nil_append,
            Wasm.wp_localGet_cons, Wasm.Locals.get, List.getElem?_cons_zero, List.getElem?_cons_succ]
          apply Wasm.wp_iff_cons rfl; rw [ite_eq_right (by decide)]
          simp only [Wasm.wp_nil, List.take_zero, List.drop_zero, List.nil_append]
          try rw [hAddLenComm]
          simpa [List.append_assoc, tot, hE0] using hAllocTail
        · have hNotLtU : ¬ (UInt32.ofNat cap1 < UInt32.ofNat tot) := by
            change ¬ (UInt32.ofNat cap1).toNat < (UInt32.ofNat tot).toNat
            rw [UInt32.toNat_ofNat_of_lt' (by omega), UInt32.toNat_ofNat_of_lt' hTotLt]; exact hCapLt
          rw [ite_eq_right hNotLtU, ite_eq_right (by decide)]
          simp only [Wasm.wp_const_cons, Wasm.wp_localSet_cons, Wasm.wp_nil, Wasm.Locals.set?,
            List.length_cons, List.length_nil, Nat.reduceAdd, Nat.reduceSub, Nat.reduceLT, ↓reduceIte,
            List.set_cons_zero, List.set_cons_succ, List.take_zero, List.drop_zero, List.nil_append,
            Wasm.wp_eq_cons, List.getElem?_cons_zero,
            List.getElem?_cons_succ, ite_eq_left hEqU]
          apply Wasm.wp_iff_cons rfl; rw [ite_eq_left (by decide)]
          simp only [Wasm.wp_const_cons, Wasm.wp_localSet_cons, Wasm.wp_nil, Wasm.Locals.set?,
            List.length_cons, List.length_nil, Nat.reduceAdd, Nat.reduceSub, Nat.reduceLT, ↓reduceIte,
            List.set_cons_zero, List.set_cons_succ, List.take_zero, List.drop_zero, List.nil_append,
            Wasm.wp_localGet_cons, Wasm.Locals.get, List.getElem?_cons_zero, List.getElem?_cons_succ]
          apply Wasm.wp_iff_cons rfl; rw [ite_eq_right (by decide)]
          simp only [Wasm.wp_nil, List.take_zero, List.drop_zero, List.nil_append]
          try rw [hAddLenComm]
          simpa [List.append_assoc, tot, hE0] using hAllocTail
      · have hCapLt : cap1 < tot :=
          Nat.lt_of_not_ge (fun h => hNotReuse ⟨hFl, hRc, hAlias, h⟩)
        have hLtU : UInt32.ofNat cap1 < UInt32.ofNat tot := by
          change (UInt32.ofNat cap1).toNat < (UInt32.ofNat tot).toNat
          rw [UInt32.toNat_ofNat_of_lt' (by omega), UInt32.toNat_ofNat_of_lt' hTotLt]; exact hCapLt
        have hNeU : UInt32.ofNat ws1.value ≠ UInt32.ofNat ws2.value := by
          intro hEq; apply hAlias
          have h1 := congrArg UInt32.toNat hEq
          rw [UInt32.toNat_ofNat_of_lt' (by simpa [wordModulus] using ws1.isLt),
            UInt32.toNat_ofNat_of_lt' (by simpa [wordModulus] using ws2.isLt)] at h1
          exact h1
        have hE1 : effExcl = true := decide_eq_true ⟨hFl, hRc, hAlias⟩
        rw [ite_eq_left hLtU, ite_eq_left (by decide)]
        simp only [Wasm.wp_nil, List.take_zero, List.drop_zero, List.nil_append,
          Wasm.wp_eq_cons, List.length_cons,
          List.length_nil, Nat.reduceAdd, Nat.reduceLT, ↓reduceIte,
          List.getElem?_cons_zero, List.getElem?_cons_succ, ite_eq_right hNeU]
        apply Wasm.wp_iff_cons rfl; rw [ite_eq_right (by decide)]
        simp only [Wasm.wp_nil, List.take_zero, List.drop_zero, List.nil_append,
          Wasm.wp_localGet_cons, Wasm.Locals.get, List.length_cons, List.length_nil,
          Nat.reduceAdd, Nat.reduceSub, Nat.reduceLT, ↓reduceIte,
          List.getElem?_cons_zero, List.getElem?_cons_succ]
        apply Wasm.wp_iff_cons rfl; rw [ite_eq_right (by decide)]
        simp only [Wasm.wp_nil, List.take_zero, List.drop_zero, List.nil_append]
        try rw [hAddLenComm]
        simpa [List.append_assoc, tot, hE1] using hAllocTail
    · have hE0 : effExcl = false := decide_eq_false (fun h => hRc h.2.1)
      rw [ite_eq_right hRc, ite_eq_right (by decide)]
      simp only [Wasm.wp_nil, List.take_zero, List.drop_zero, List.nil_append,
        Wasm.wp_localSet_cons, Wasm.Locals.set?, List.length_cons,
        List.length_nil, Nat.reduceAdd, Nat.reduceSub, Nat.reduceLT, ↓reduceIte,
        List.set_cons_zero, List.set_cons_succ, Wasm.wp_localGet_cons, Wasm.Locals.get,
        List.getElem?_cons_succ]
      apply Wasm.wp_iff_cons rfl; rw [ite_eq_right (by decide)]
      simp only [Wasm.wp_nil, List.take_zero, List.drop_zero, List.nil_append,
        Wasm.wp_localGet_cons, Wasm.wp_eq_cons, Wasm.Locals.get, List.length_cons,
        List.length_nil, List.getElem?_cons_zero, List.getElem?_cons_succ]
      apply Wasm.wp_iff_cons rfl
      by_cases hEqU : UInt32.ofNat ws1.value = UInt32.ofNat ws2.value
      · rw [ite_eq_left hEqU, ite_eq_left (by decide)]
        simp only [Wasm.wp_const_cons, Wasm.wp_localSet_cons, Wasm.wp_nil, Wasm.Locals.set?,
          List.length_cons, List.length_nil, Nat.reduceAdd, Nat.reduceSub, Nat.reduceLT, ↓reduceIte,
          List.set_cons_zero, List.set_cons_succ, List.take_zero, List.drop_zero, List.nil_append,
          Wasm.wp_localGet_cons, Wasm.Locals.get, List.getElem?_cons_zero, List.getElem?_cons_succ]
        apply Wasm.wp_iff_cons rfl; rw [ite_eq_right (by decide)]
        simp only [Wasm.wp_nil, List.take_zero, List.drop_zero, List.nil_append]
        try rw [hAddLenComm]
        simpa [List.append_assoc, tot, hE0] using hAllocTail
      · rw [ite_eq_right hEqU, ite_eq_right (by decide)]
        simp only [Wasm.wp_nil, List.take_zero, List.drop_zero, List.nil_append,
          Wasm.wp_localGet_cons, Wasm.Locals.get, List.length_cons, List.length_nil,
          Nat.reduceAdd, Nat.reduceSub, Nat.reduceLT, ↓reduceIte,
          List.getElem?_cons_zero, List.getElem?_cons_succ]
        apply Wasm.wp_iff_cons rfl; rw [ite_eq_right (by decide)]
        simp only [Wasm.wp_nil, List.take_zero, List.drop_zero, List.nil_append]
        try rw [hAddLenComm]
        simpa [List.append_assoc, tot, hE0] using hAllocTail
  · have hE0 : effExcl = false := decide_eq_false (fun h => hFl h.1)
    rw [ite_eq_right hFl, ite_eq_right (by decide)]
    simp only [Wasm.wp_nil, List.take_zero, List.drop_zero, List.nil_append,
      Wasm.wp_const_cons, Wasm.wp_localSet_cons, Wasm.Locals.set?, List.length_cons,
      List.length_nil, Nat.reduceAdd, Nat.reduceSub, Nat.reduceLT, ↓reduceIte,
      List.set_cons_zero, List.set_cons_succ, Wasm.wp_localGet_cons, Wasm.Locals.get,
      List.getElem?_cons_zero, List.getElem?_cons_succ]
    apply Wasm.wp_iff_cons rfl; rw [ite_eq_right (by decide)]
    simp only [Wasm.wp_nil, List.take_zero, List.drop_zero, List.nil_append,
      Wasm.wp_localGet_cons, Wasm.wp_eq_cons, Wasm.Locals.get, List.length_cons,
      List.length_nil, List.getElem?_cons_zero, List.getElem?_cons_succ]
    apply Wasm.wp_iff_cons rfl
    by_cases hEqU : UInt32.ofNat ws1.value = UInt32.ofNat ws2.value
    · rw [ite_eq_left hEqU, ite_eq_left (by decide)]
      simp only [Wasm.wp_const_cons, Wasm.wp_localSet_cons, Wasm.wp_nil, Wasm.Locals.set?,
        List.length_cons, List.length_nil, Nat.reduceAdd, Nat.reduceSub, Nat.reduceLT, ↓reduceIte,
        List.set_cons_zero, List.set_cons_succ, List.take_zero, List.drop_zero, List.nil_append,
        Wasm.wp_localGet_cons, Wasm.Locals.get, List.getElem?_cons_zero, List.getElem?_cons_succ]
      apply Wasm.wp_iff_cons rfl; rw [ite_eq_right (by decide)]
      simp only [Wasm.wp_nil, List.take_zero, List.drop_zero, List.nil_append]
      try rw [hAddLenComm]
      simpa [List.append_assoc, tot, hE0] using hAllocTail
    · rw [ite_eq_right hEqU, ite_eq_right (by decide)]
      simp only [Wasm.wp_nil, List.take_zero, List.drop_zero, List.nil_append,
        Wasm.wp_localGet_cons, Wasm.Locals.get, List.length_cons, List.length_nil,
        Nat.reduceAdd, Nat.reduceSub, Nat.reduceLT, ↓reduceIte,
        List.getElem?_cons_zero, List.getElem?_cons_succ]
      apply Wasm.wp_iff_cons rfl; rw [ite_eq_right (by decide)]
      simp only [Wasm.wp_nil, List.take_zero, List.drop_zero, List.nil_append]
      try rw [hAddLenComm]
      simpa [List.append_assoc, tot, hE0] using hAllocTail

/-- On the non-reuse branch, an append whose combined short inputs exceed the
container cap reaches the shared growth guard, marks OOM, and traps. This fixed-emitter
proof node is tagged `program-instance` / `retire-after-linking`. -/
theorem internalAppend_oom_overcap_runs {sm : Fir.Wasm.Module} {n : Wasm.Module}
    {idx valIdx lenIdx capIdx oomIdx copyIdx allocCapIdx decIdx g : Nat}
    {gf gLen gCap gOom : Wasm.Function}
    {b : Wasm.Store Unit} {ws1 ws2 : Word32} {s1 s2 : String} {hdr1 hdr2 : Header}
    {tail : List Wasm.Value}
    (hClosed : n.imports = [])
    (hValCall : FirTalos.callIndex? sm (.declaration ResidentString.validateName) = some valIdx)
    (hLenCall : FirTalos.callIndex? sm (.declaration ResidentString.byteLengthName) = some lenIdx)
    (hCapCall : FirTalos.callIndex? sm (.declaration ResidentString.capacityName) = some capIdx)
    (hOomCall : FirTalos.callIndex? sm (.declaration ResidentAllocator.oomTrapName) = some oomIdx)
    (hCopyCall : FirTalos.callIndex? sm (.declaration ResidentString.copyBytesName) = some copyIdx)
    (hAllocCapCall : FirTalos.callIndex? sm (.declaration ResidentString.allocateCapacityName) = some allocCapIdx)
    (hDecCall : FirTalos.callIndex? sm (.declaration ResidentRelease.decrementOnceName) = some decIdx)
    (hAdapt : FirTalos.function sm ResidentString.appendFunction = .ok gf)
    (hFound : n.funcs[idx]? = some gf)
    (hOomAdapt : FirTalos.function sm (ResidentAllocator.oomTrapFunction g) = .ok gOom)
    (hOomFound : n.funcs[oomIdx]? = some gOom)
    (hGlobal : ∃ v, b.globals.globals[g]? = some v)
    (hVal1Run : ∀ vs, Wasm.TerminatesWith {} n valIdx b (.i32 (UInt32.ofNat ws1.value) :: vs)
      (fun b' out => b' = b ∧ out = vs))
    (hVal2Run : ∀ vs, Wasm.TerminatesWith {} n valIdx b (.i32 (UInt32.ofNat ws2.value) :: vs)
      (fun b' out => b' = b ∧ out = vs))
    (hLenAdapt : FirTalos.function sm ResidentString.byteLengthFunction = .ok gLen)
    (hLenFound : n.funcs[lenIdx]? = some gLen)
    (hCapAdapt : FirTalos.function sm ResidentString.capacityFunction = .ok gCap)
    (hCapFound : n.funcs[capIdx]? = some gCap)
    (hStr1 : StringHeaderAt b.mem ws1 s1 hdr1)
    (hStr2 : StringHeaderAt b.mem ws2 s2 hdr2)
    (hOverCap : ResidentContainerLayout.maxContainerBytes <
        s1.utf8ByteSize + s2.utf8ByteSize) :
    ∃ N, ∀ fuel ≥ N,
      Wasm.run fuel n idx b
        ([.i32 (UInt32.ofNat ws2.value), .i32 (UInt32.ofNat ws1.value)] ++ tail) {} =
        .Trap (FirTalos.Concrete.ResidentAllocator.setFrontierStore b g
          ResidentAllocator.oomFrontierMark) "unreachable" := by
  have hBody := append_adapted_body hValCall hLenCall hCapCall hOomCall hCopyCall hAllocCapCall hDecCall hAdapt
  have hSig := FirTalos.Correctness.function_preserves_signature hAdapt
  have hNP : gf.numParams = 2 := by simp [Wasm.Function.numParams, hSig.1, ResidentString.appendFunction]
  have hLoc : gf.locals = List.replicate 13 .i32 := by rw [hSig.2.1]; rfl
  have hU32 : UInt32.size = 4294967296 := rfl
  have hHdr : headerBytes = 32 := rfl
  have hAlg : target.heapAlignment = 8 := rfl
  have hPages : 0 < b.mem.pages := by
    have hP := hStr1.inPages; have hB := hStr1.live.base; unfold heapBase wasmPageBytes at *; omega
  set tot := s1.utf8ByteSize + s2.utf8ByteSize
  have hTotLt : tot < UInt32.size := by
    simpa [tot] using
      FirTalos.Binary.StringTailGrowth.shortStringPair_total_lt_u32 hStr1.short hStr2.short
  have hTotLtSum : s1.utf8ByteSize + s2.utf8ByteSize < UInt32.size := by
    simpa [tot] using hTotLt
  have hAddLen : UInt32.ofNat s2.utf8ByteSize + UInt32.ofNat s1.utf8ByteSize =
      UInt32.ofNat (s1.utf8ByteSize + s2.utf8ByteSize) := by
    apply UInt32.toNat_inj.mp
    rw [UInt32.toNat_add, UInt32.toNat_ofNat_of_lt' (by omega), UInt32.toNat_ofNat_of_lt' (by omega),
      UInt32.toNat_ofNat_of_lt' hTotLtSum, Nat.mod_eq_of_lt (by omega)]; omega
  have hAddLenComm : UInt32.ofNat s1.utf8ByteSize + UInt32.ofNat s2.utf8ByteSize =
      UInt32.ofNat (s1.utf8ByteSize + s2.utf8ByteSize) := by
    rw [UInt32.add_comm, hAddLen]
  have hNoOv : ¬ (UInt32.ofNat (s1.utf8ByteSize + s2.utf8ByteSize) <
      UInt32.ofNat s1.utf8ByteSize) := by
    change ¬ (UInt32.ofNat (s1.utf8ByteSize + s2.utf8ByteSize)).toNat <
      (UInt32.ofNat s1.utf8ByteSize).toNat
    rw [UInt32.toNat_ofNat_of_lt' hTotLtSum, UInt32.toNat_ofNat_of_lt' (by omega)]; omega
  have hW1lt : ws1.value < UInt32.size := by simpa [wordModulus, UInt32.size] using ws1.isLt
  have hW1nat : (UInt32.ofNat ws1.value).toNat = ws1.value := UInt32.toNat_ofNat_of_lt' hW1lt
  have hAllocGe1 : headerBytes + s1.utf8ByteSize ≤ hdr1.allocationBytes.toNat :=
    Nat.le_trans (by simp [align8]; omega) hStr1.allocGe
  have hFlagsEndLe : headerFlagsOffset + 4 ≤ hdr1.allocationBytes.toNat := by
    have hHeader : headerFlagsOffset + 4 ≤ headerBytes := by decide
    omega
  have hRefEndLe : headerRefCountOffset + 4 ≤ hdr1.allocationBytes.toNat := by
    have hHeader : headerRefCountOffset + 4 ≤ headerBytes := by decide
    omega
  have hInFl : ¬ ((UInt32.ofNat ws1.value).toNat + (UInt32.ofNat headerFlagsOffset).toNat + 4 >
      b.mem.pages * 65536) := by
    have hPages := hStr1.inPages; unfold wasmPageBytes at hPages
    rw [hW1nat, show (UInt32.ofNat headerFlagsOffset).toNat = 4 by decide]; omega
  have hInRc : ¬ ((UInt32.ofNat ws1.value).toNat + (UInt32.ofNat headerRefCountOffset).toNat + 4 >
      b.mem.pages * 65536) := by
    have hPages := hStr1.inPages; unfold wasmPageBytes at hPages
    rw [hW1nat, show (UInt32.ofNat headerRefCountOffset).toNat = 8 by decide]; omega
  have hRdFl : b.mem.read32 (UInt32.ofNat ws1.value + UInt32.ofNat headerFlagsOffset) = hdr1.flags :=
    hStr1.headerAt.word 1 hdr1.flags rfl
  have hRdRc : b.mem.read32 (UInt32.ofNat ws1.value + UInt32.ofNat headerRefCountOffset) = hdr1.refCount :=
    hStr1.headerAt.word 2 hdr1.refCount rfl
  have hTotalOver : ResidentContainerLayout.maxContainerBytes < tot := by
    simpa [tot] using hOverCap
  have hMaxLt : ResidentContainerLayout.maxContainerBytes < UInt32.size := by
    unfold ResidentContainerLayout.maxContainerBytes UInt32.size; omega
  have hOomTotal : UInt32.ofNat ResidentContainerLayout.maxContainerBytes < UInt32.ofNat tot :=
    FirTalos.Binary.StringTailGrowth.uint32_ofNat_lt_of_lt hMaxLt hTotLt hTotalOver
  set cap1 := min (hdr1.allocationBytes.toNat - headerBytes) ResidentContainerLayout.maxContainerBytes
  set effExcl : Bool := decide (hdr1.flags = liveFlag ∧ hdr1.refCount = 1 ∧ ws1.value ≠ ws2.value)
  set bOom := FirTalos.Concrete.ResidentAllocator.setFrontierStore b g ResidentAllocator.oomFrontierMark
  have hOomTrap := oomTrap_traps hClosed hOomAdapt hOomFound hGlobal (args := [])
  have hOomTail : Wasm.wp n
      (FirTalos.Binary.StringTailGrowth.selectGrowthCapacityProg 12 10 9 11 oomIdx ++ [
        .localGet 9, .localGet 11, .call allocCapIdx, .localSet 14,
        .localGet 14, .const (UInt32.ofNat headerBytes), .add,
        .localGet 0, .const (UInt32.ofNat headerBytes), .add, .localGet 7, .call copyIdx,
        .localGet 14, .const (UInt32.ofNat headerBytes), .localGet 7, .add, .add,
        .localGet 1, .const (UInt32.ofNat headerBytes), .add, .localGet 8, .call copyIdx] ++
        checkedDecProg 6 decIdx ++ [
        .localGet 14] ++
        FirTalos.Concrete.ResidentNat.retypeRawObjectResultProgram 2 3 4 ++
        FirTalos.functionTerminal sm ResidentString.appendFunction)
      (fun result => result = .Trap bOom "unreachable")
      b
      { params := [.i32 (UInt32.ofNat ws1.value), .i32 (UInt32.ofNat ws2.value)],
        locals := [.i32 0, .i32 (b.mem.read32 0), .i32 0,
          .i32 (UInt32.ofNat ws1.value), .i32 (UInt32.ofNat ws1.value),
          .i32 (UInt32.ofNat s1.utf8ByteSize), .i32 (UInt32.ofNat s2.utf8ByteSize),
          .i32 (UInt32.ofNat tot), .i32 (UInt32.ofNat cap1), .i32 0,
          .i32 (if effExcl = true then 1 else 0), .i32 0, .i32 0],
        values := [] } {} := by
    apply FirTalos.Binary.StringTailGrowth.wp_selectGrowthCapacity_oversize
    · exact hOomTotal
    · simp [Wasm.Locals.get]
    · exact hOomTrap
    · rfl
  refine run_trap_of_wp_closed hClosed hFound ?_
  rw [hBody]
  have hInitEq : gf.toLocals
      ((([Wasm.Value.i32 (UInt32.ofNat ws2.value), .i32 (UInt32.ofNat ws1.value)] ++ tail) : List Wasm.Value).take gf.numParams).reverse =
      { params := [.i32 (UInt32.ofNat ws1.value), .i32 (UInt32.ofNat ws2.value)],
        locals := List.replicate 13 (.i32 0), values := [] } := by
    simp [Wasm.Function.toLocals, hNP, hLoc, Wasm.ValueType.zero]
  rw [hInitEq]
  simp only [List.append_assoc, List.replicate]
  simp only [List.cons_append, Wasm.wp_localGet_cons, Wasm.Locals.get, List.length_cons,
    List.length_nil, List.getElem?_cons_zero]
  refine Wasm.wp_call_tw (hVal1Run []) ?_; rintro st' _ ⟨hEq, rfl⟩; subst st'
  simp only [Wasm.wp_localGet_cons, Wasm.Locals.get, List.length_cons, List.length_nil,
    List.getElem?_cons_succ, List.getElem?_cons_zero]
  refine Wasm.wp_call_tw (hVal2Run []) ?_; rintro st' _ ⟨hEq, rfl⟩; subst st'
  refine wp_captureOwnedObject (objIdx := 0) (savedIdx := 3) (addrIdx := 5) (tobjIdx := 6)
    (val := UInt32.ofNat ws1.value) hPages rfl rfl rfl rfl rfl rfl ?_
  simp only [Wasm.wp_localGet_cons, Wasm.Locals.get, List.length_cons,
    List.length_nil, List.getElem?_cons_zero]
  refine Wasm.wp_call_tw (byteLength_runs hClosed hLenAdapt hLenFound ⟨hdr1, hStr1⟩ (tail := [])) ?_
  rintro st' _ ⟨hEq, rfl⟩; subst st'
  simp only [Wasm.wp_localSet_cons, Wasm.wp_localGet_cons, Wasm.Locals.set?, Wasm.Locals.get,
    List.length_cons, List.length_nil, Nat.reduceAdd, Nat.reduceSub, Nat.reduceLT, ↓reduceIte,
    List.set_cons_zero, List.set_cons_succ, List.getElem?_cons_succ, List.getElem?_cons_zero]
  refine Wasm.wp_call_tw (byteLength_runs hClosed hLenAdapt hLenFound ⟨hdr2, hStr2⟩ (tail := [])) ?_
  rintro st' _ ⟨hEq, rfl⟩; subst st'
  simp only [Wasm.wp_localSet_cons, Wasm.wp_localGet_cons, Wasm.wp_add_cons, Wasm.wp_ltU_cons,
    Wasm.Locals.set?, Wasm.Locals.get, List.length_cons, List.length_nil,
    Nat.reduceAdd, Nat.reduceSub, Nat.reduceLT, ↓reduceIte,
    List.set_cons_zero, List.set_cons_succ, List.getElem?_cons_zero, List.getElem?_cons_succ,
    hAddLen, ite_eq_right hNoOv]
  apply Wasm.wp_iff_cons rfl; rw [ite_eq_right (by decide)]
  simp only [Wasm.wp_nil, List.take_zero, List.drop_zero, List.nil_append,
    Wasm.wp_localGet_cons, Wasm.Locals.get, List.length_cons, List.length_nil,
    List.getElem?_cons_zero]
  refine Wasm.wp_call_tw (capacity_runs hClosed hCapAdapt hCapFound hStr1 (tail := [])) ?_
  rintro st' _ ⟨hEq, rfl⟩; subst st'
  simp only [Wasm.wp_localSet_cons, Wasm.Locals.set?, List.length_cons, List.length_nil,
    Nat.reduceAdd, Nat.reduceSub, Nat.reduceLT, ↓reduceIte, List.set_cons_zero, List.set_cons_succ,
    selectExclusiveAndReusableProg, List.cons_append, Wasm.wp_const_cons, Wasm.wp_localGet_cons,
    Wasm.wp_load32_cons, ite_eq_right hInFl, hRdFl, Wasm.wp_eq_cons, Wasm.Locals.get,
    List.getElem?_cons_zero]
  -- Evaluate `selectExclusive`, `selectReusable`, and aliasing guard
  apply Wasm.wp_iff_cons rfl
  by_cases hFl : hdr1.flags = liveFlag
  · rw [ite_eq_left hFl, ite_eq_left (by decide)]
    simp only [Wasm.wp_localGet_cons, Wasm.wp_load32_cons, ite_eq_right hInRc, hRdRc,
      Wasm.wp_const_cons, Wasm.wp_eq_cons, Wasm.Locals.get, List.length_cons, List.length_nil,
      Nat.reduceAdd, Nat.reduceLT, ↓reduceIte, List.getElem?_cons_zero]
    apply Wasm.wp_iff_cons rfl
    by_cases hRc : hdr1.refCount = 1
    · rw [ite_eq_left hRc, ite_eq_left (by decide)]
      simp only [Wasm.wp_const_cons, Wasm.wp_localSet_cons, Wasm.wp_nil, Wasm.Locals.set?,
        List.length_cons, List.length_nil, Nat.reduceAdd, Nat.reduceSub, Nat.reduceLT, ↓reduceIte,
        List.set_cons_zero, List.set_cons_succ, List.take_zero, List.drop_zero, List.nil_append,
        Wasm.wp_localGet_cons, Wasm.Locals.get, List.getElem?_cons_zero, List.getElem?_cons_succ]
      apply Wasm.wp_iff_cons rfl; rw [ite_eq_left (by decide)]
      simp only [Wasm.wp_localGet_cons, Wasm.wp_ltU_cons, Wasm.Locals.get, List.length_cons,
        List.length_nil, Nat.reduceAdd, Nat.reduceSub, Nat.reduceLT, ↓reduceIte,
        List.getElem?_cons_zero, List.getElem?_cons_succ]
      apply Wasm.wp_iff_cons rfl
      by_cases hAlias : ws1.value = ws2.value
      · have hEqU : UInt32.ofNat ws1.value = UInt32.ofNat ws2.value := by rw [hAlias]
        have hE0 : effExcl = false := decide_eq_false (fun h => h.2.2 hAlias)
        by_cases hCapLt : cap1 < tot
        · have hLtU : UInt32.ofNat cap1 < UInt32.ofNat tot := by
            change (UInt32.ofNat cap1).toNat < (UInt32.ofNat tot).toNat
            rw [UInt32.toNat_ofNat_of_lt' (by omega), UInt32.toNat_ofNat_of_lt' hTotLt]; exact hCapLt
          rw [ite_eq_left hLtU, ite_eq_left (by decide)]
          simp only [Wasm.wp_nil, List.take_zero, List.drop_zero, List.nil_append,
            Wasm.wp_eq_cons, List.length_cons,
            List.length_nil, Nat.reduceAdd, Nat.reduceLT, ↓reduceIte,
            List.getElem?_cons_zero, List.getElem?_cons_succ, ite_eq_left hEqU]
          apply Wasm.wp_iff_cons rfl; rw [ite_eq_left (by decide)]
          simp only [Wasm.wp_const_cons, Wasm.wp_localSet_cons, Wasm.wp_nil, Wasm.Locals.set?,
            List.length_cons, List.length_nil, Nat.reduceAdd, Nat.reduceSub, Nat.reduceLT, ↓reduceIte,
            List.set_cons_zero, List.set_cons_succ, List.take_zero, List.drop_zero, List.nil_append,
            Wasm.wp_localGet_cons, Wasm.Locals.get, List.getElem?_cons_zero, List.getElem?_cons_succ]
          apply Wasm.wp_iff_cons rfl; rw [ite_eq_right (by decide)]
          simp only [Wasm.wp_nil, List.take_zero, List.drop_zero, List.nil_append]
          try rw [hAddLenComm]
          simpa [List.append_assoc, tot, hE0] using hOomTail
        · have hNotLtU : ¬ (UInt32.ofNat cap1 < UInt32.ofNat tot) := by
            change ¬ (UInt32.ofNat cap1).toNat < (UInt32.ofNat tot).toNat
            rw [UInt32.toNat_ofNat_of_lt' (by omega), UInt32.toNat_ofNat_of_lt' hTotLt]; exact hCapLt
          rw [ite_eq_right hNotLtU, ite_eq_right (by decide)]
          simp only [Wasm.wp_const_cons, Wasm.wp_localSet_cons, Wasm.wp_nil, Wasm.Locals.set?,
            List.length_cons, List.length_nil, Nat.reduceAdd, Nat.reduceSub, Nat.reduceLT, ↓reduceIte,
            List.set_cons_zero, List.set_cons_succ, List.take_zero, List.drop_zero, List.nil_append,
            Wasm.wp_eq_cons, List.getElem?_cons_zero,
            List.getElem?_cons_succ, ite_eq_left hEqU]
          apply Wasm.wp_iff_cons rfl; rw [ite_eq_left (by decide)]
          simp only [Wasm.wp_const_cons, Wasm.wp_localSet_cons, Wasm.wp_nil, Wasm.Locals.set?,
            List.length_cons, List.length_nil, Nat.reduceAdd, Nat.reduceSub, Nat.reduceLT, ↓reduceIte,
            List.set_cons_zero, List.set_cons_succ, List.take_zero, List.drop_zero, List.nil_append,
            Wasm.wp_localGet_cons, Wasm.Locals.get, List.getElem?_cons_zero, List.getElem?_cons_succ]
          apply Wasm.wp_iff_cons rfl; rw [ite_eq_right (by decide)]
          simp only [Wasm.wp_nil, List.take_zero, List.drop_zero, List.nil_append]
          try rw [hAddLenComm]
          simpa [List.append_assoc, tot, hE0] using hOomTail
      · have hCapLt : cap1 < tot := by omega
        have hLtU : UInt32.ofNat cap1 < UInt32.ofNat tot := by
          change (UInt32.ofNat cap1).toNat < (UInt32.ofNat tot).toNat
          rw [UInt32.toNat_ofNat_of_lt' (by omega), UInt32.toNat_ofNat_of_lt' hTotLt]; exact hCapLt
        have hNeU : UInt32.ofNat ws1.value ≠ UInt32.ofNat ws2.value := by
          intro hEq; apply hAlias
          have h1 := congrArg UInt32.toNat hEq
          rw [UInt32.toNat_ofNat_of_lt' (by simpa [wordModulus] using ws1.isLt),
            UInt32.toNat_ofNat_of_lt' (by simpa [wordModulus] using ws2.isLt)] at h1
          exact h1
        have hE1 : effExcl = true := decide_eq_true ⟨hFl, hRc, hAlias⟩
        rw [ite_eq_left hLtU, ite_eq_left (by decide)]
        simp only [Wasm.wp_nil, List.take_zero, List.drop_zero, List.nil_append,
          Wasm.wp_eq_cons, List.length_cons,
          List.length_nil, Nat.reduceAdd, Nat.reduceLT, ↓reduceIte,
          List.getElem?_cons_zero, List.getElem?_cons_succ, ite_eq_right hNeU]
        apply Wasm.wp_iff_cons rfl; rw [ite_eq_right (by decide)]
        simp only [Wasm.wp_nil, List.take_zero, List.drop_zero, List.nil_append,
          Wasm.wp_localGet_cons, Wasm.Locals.get, List.length_cons, List.length_nil,
          Nat.reduceAdd, Nat.reduceSub, Nat.reduceLT, ↓reduceIte,
          List.getElem?_cons_zero, List.getElem?_cons_succ]
        apply Wasm.wp_iff_cons rfl; rw [ite_eq_right (by decide)]
        simp only [Wasm.wp_nil, List.take_zero, List.drop_zero, List.nil_append]
        try rw [hAddLenComm]
        simpa [List.append_assoc, tot, hE1] using hOomTail
    · have hE0 : effExcl = false := decide_eq_false (fun h => hRc h.2.1)
      rw [ite_eq_right hRc, ite_eq_right (by decide)]
      simp only [Wasm.wp_nil, List.take_zero, List.drop_zero, List.nil_append,
        Wasm.wp_localSet_cons, Wasm.Locals.set?, List.length_cons,
        List.length_nil, Nat.reduceAdd, Nat.reduceSub, Nat.reduceLT, ↓reduceIte,
        List.set_cons_zero, List.set_cons_succ, Wasm.wp_localGet_cons, Wasm.Locals.get,
        List.getElem?_cons_succ]
      apply Wasm.wp_iff_cons rfl; rw [ite_eq_right (by decide)]
      simp only [Wasm.wp_nil, List.take_zero, List.drop_zero, List.nil_append,
        Wasm.wp_localGet_cons, Wasm.wp_eq_cons, Wasm.Locals.get, List.length_cons,
        List.length_nil, List.getElem?_cons_zero, List.getElem?_cons_succ]
      apply Wasm.wp_iff_cons rfl
      by_cases hEqU : UInt32.ofNat ws1.value = UInt32.ofNat ws2.value
      · rw [ite_eq_left hEqU, ite_eq_left (by decide)]
        simp only [Wasm.wp_const_cons, Wasm.wp_localSet_cons, Wasm.wp_nil, Wasm.Locals.set?,
          List.length_cons, List.length_nil, Nat.reduceAdd, Nat.reduceSub, Nat.reduceLT, ↓reduceIte,
          List.set_cons_zero, List.set_cons_succ, List.take_zero, List.drop_zero, List.nil_append,
          Wasm.wp_localGet_cons, Wasm.Locals.get, List.getElem?_cons_zero, List.getElem?_cons_succ]
        apply Wasm.wp_iff_cons rfl; rw [ite_eq_right (by decide)]
        simp only [Wasm.wp_nil, List.take_zero, List.drop_zero, List.nil_append]
        try rw [hAddLenComm]
        simpa [List.append_assoc, tot, hE0] using hOomTail
      · rw [ite_eq_right hEqU, ite_eq_right (by decide)]
        simp only [Wasm.wp_nil, List.take_zero, List.drop_zero, List.nil_append,
          Wasm.wp_localGet_cons, Wasm.Locals.get, List.length_cons, List.length_nil,
          Nat.reduceAdd, Nat.reduceSub, Nat.reduceLT, ↓reduceIte,
          List.getElem?_cons_zero, List.getElem?_cons_succ]
        apply Wasm.wp_iff_cons rfl; rw [ite_eq_right (by decide)]
        simp only [Wasm.wp_nil, List.take_zero, List.drop_zero, List.nil_append]
        try rw [hAddLenComm]
        simpa [List.append_assoc, tot, hE0] using hOomTail
  · have hE0 : effExcl = false := decide_eq_false (fun h => hFl h.1)
    rw [ite_eq_right hFl, ite_eq_right (by decide)]
    simp only [Wasm.wp_nil, List.take_zero, List.drop_zero, List.nil_append,
      Wasm.wp_const_cons, Wasm.wp_localSet_cons, Wasm.Locals.set?, List.length_cons,
      List.length_nil, Nat.reduceAdd, Nat.reduceSub, Nat.reduceLT, ↓reduceIte,
      List.set_cons_zero, List.set_cons_succ, Wasm.wp_localGet_cons, Wasm.Locals.get,
      List.getElem?_cons_zero, List.getElem?_cons_succ]
    apply Wasm.wp_iff_cons rfl; rw [ite_eq_right (by decide)]
    simp only [Wasm.wp_nil, List.take_zero, List.drop_zero, List.nil_append,
      Wasm.wp_localGet_cons, Wasm.wp_eq_cons, Wasm.Locals.get, List.length_cons,
      List.length_nil, List.getElem?_cons_zero, List.getElem?_cons_succ]
    apply Wasm.wp_iff_cons rfl
    by_cases hEqU : UInt32.ofNat ws1.value = UInt32.ofNat ws2.value
    · rw [ite_eq_left hEqU, ite_eq_left (by decide)]
      simp only [Wasm.wp_const_cons, Wasm.wp_localSet_cons, Wasm.wp_nil, Wasm.Locals.set?,
        List.length_cons, List.length_nil, Nat.reduceAdd, Nat.reduceSub, Nat.reduceLT, ↓reduceIte,
        List.set_cons_zero, List.set_cons_succ, List.take_zero, List.drop_zero, List.nil_append,
        Wasm.wp_localGet_cons, Wasm.Locals.get, List.getElem?_cons_zero, List.getElem?_cons_succ]
      apply Wasm.wp_iff_cons rfl; rw [ite_eq_right (by decide)]
      simp only [Wasm.wp_nil, List.take_zero, List.drop_zero, List.nil_append]
      try rw [hAddLenComm]
      simpa [List.append_assoc, tot, hE0] using hOomTail
    · rw [ite_eq_right hEqU, ite_eq_right (by decide)]
      simp only [Wasm.wp_nil, List.take_zero, List.drop_zero, List.nil_append,
        Wasm.wp_localGet_cons, Wasm.Locals.get, List.length_cons, List.length_nil,
        Nat.reduceAdd, Nat.reduceSub, Nat.reduceLT, ↓reduceIte,
        List.getElem?_cons_zero, List.getElem?_cons_succ]
      apply Wasm.wp_iff_cons rfl; rw [ite_eq_right (by decide)]
      simp only [Wasm.wp_nil, List.take_zero, List.drop_zero, List.nil_append]
      try rw [hAddLenComm]
      simpa [List.append_assoc, tot, hE0] using hOomTail

/-- `ResidentString.publicAppendFunction` (`String.append`) delegates directly to
`String.Internal.append`. -/
theorem publicAppend_runs {sm : Fir.Wasm.Module} {n : Wasm.Module} {idx appIdx : Nat}
    {gf : Wasm.Function} {b b' : Wasm.Store Unit} {l r res : UInt32} {tail : List Wasm.Value}
    (hClosed : n.imports = [])
    (hAppCall : FirTalos.callIndex? sm (.declaration (ResidentString.externalName `String.Internal.append)) = some appIdx)
    (hAdapt : FirTalos.function sm ResidentString.publicAppendFunction = .ok gf)
    (hFound : n.funcs[idx]? = some gf)
    (hAppRun : Wasm.TerminatesWith {} n appIdx b [.i32 r, .i32 l]
      (fun st' vs => st' = b' ∧ vs = [.i32 res])) :
    Wasm.TerminatesWith {} n idx b ([.i32 r, .i32 l] ++ tail)
      (fun st' out => st' = b' ∧ out = .i32 res :: tail) := by
  have hBody : gf.body = [.localGet 0, .localGet 1, .call appIdx, .ret] ++
      FirTalos.functionTerminal sm ResidentString.publicAppendFunction :=
    adapted_body_of_map [(ResidentString.externalName `String.Internal.append, appIdx)] hAdapt
      (by simp [hAppCall])
      (by simp [adaptInstrs, AdaptInstr.instrs, AdaptInstr.instr,
          ResidentString.publicAppendFunction, FirTalos.findFVar?]; rfl)
  have hSig := FirTalos.Correctness.function_preserves_signature hAdapt
  have hNP : gf.numParams = 2 := by simp [Wasm.Function.numParams, hSig.1, ResidentString.publicAppendFunction]
  have hNR : gf.results.length = 1 := by simp [hSig.2.2, ResidentString.publicAppendFunction]
  have hLoc : gf.locals = [] := by rw [hSig.2.1]; rfl
  refine terminatesWith_of_wp_closed hClosed hFound ?_
  rw [hBody]
  have hInitEq : gf.toLocals ((([Wasm.Value.i32 r, .i32 l] ++ tail) : List Wasm.Value).take gf.numParams).reverse =
      { params := [.i32 l, .i32 r], locals := [], values := [] } := by
    simp [Wasm.Function.toLocals, hNP, hLoc]
  rw [hInitEq]
  simp only [List.cons_append, Wasm.wp_localGet_cons, Wasm.Locals.get, List.length_cons,
    List.length_nil, List.getElem?_cons_zero, List.getElem?_cons_succ]
  refine Wasm.wp_call_tw hAppRun ?_; rintro st' _ ⟨rfl, rfl⟩
  simp only [Wasm.wp_ret_cons, FirTalos.Correctness.FunctionBodyPost, hNP, hNR,
    List.drop_succ_cons, List.drop_zero, List.take_succ_cons, List.take_zero,
    List.cons_append, List.nil_append]
  exact ⟨trivial, trivial⟩

/-- `ResidentString.publicPushFunction` (`String.push`) delegates to `String.Internal.pushn`
with immediate tagged count `1` (encoded as `3`). -/
theorem publicPush_runs {sm : Fir.Wasm.Module} {n : Wasm.Module} {idx pushnIdx : Nat}
    {gf : Wasm.Function} {b b' : Wasm.Store Unit} {s cp res : UInt32} {tail : List Wasm.Value}
    (hClosed : n.imports = [])
    (hPushnCall : FirTalos.callIndex? sm (.declaration (ResidentString.externalName `String.Internal.pushn)) = some pushnIdx)
    (hAdapt : FirTalos.function sm ResidentString.publicPushFunction = .ok gf)
    (hFound : n.funcs[idx]? = some gf)
    (hPushnRun : Wasm.TerminatesWith {} n pushnIdx b [.i32 3, .i32 cp, .i32 s]
      (fun st' vs => st' = b' ∧ vs = [.i32 res])) :
    Wasm.TerminatesWith {} n idx b ([.i32 cp, .i32 s] ++ tail)
      (fun st' out => st' = b' ∧ out = .i32 res :: tail) := by
  have hBody : gf.body = [.localGet 0, .localGet 1, .const 3, .call pushnIdx, .ret] ++
      FirTalos.functionTerminal sm ResidentString.publicPushFunction :=
    adapted_body_of_map [(ResidentString.externalName `String.Internal.pushn, pushnIdx)] hAdapt
      (by simp [hPushnCall])
      (by simp [adaptInstrs, AdaptInstr.instrs, AdaptInstr.instr,
          ResidentString.publicPushFunction, FirTalos.findFVar?]; rfl)
  have hSig := FirTalos.Correctness.function_preserves_signature hAdapt
  have hNP : gf.numParams = 2 := by simp [Wasm.Function.numParams, hSig.1, ResidentString.publicPushFunction]
  have hNR : gf.results.length = 1 := by simp [hSig.2.2, ResidentString.publicPushFunction]
  have hLoc : gf.locals = [] := by rw [hSig.2.1]; rfl
  refine terminatesWith_of_wp_closed hClosed hFound ?_
  rw [hBody]
  have hInitEq : gf.toLocals ((([Wasm.Value.i32 cp, .i32 s] ++ tail) : List Wasm.Value).take gf.numParams).reverse =
      { params := [.i32 s, .i32 cp], locals := [], values := [] } := by
    simp [Wasm.Function.toLocals, hNP, hLoc]
  rw [hInitEq]
  simp only [List.cons_append, Wasm.wp_localGet_cons, Wasm.wp_const_cons, Wasm.Locals.get,
    List.length_cons, List.length_nil, List.getElem?_cons_zero,
    List.getElem?_cons_succ]
  refine Wasm.wp_call_tw hPushnRun ?_; rintro st' _ ⟨rfl, rfl⟩
  simp only [Wasm.wp_ret_cons, FirTalos.Correctness.FunctionBodyPost, hNP, hNR,
    List.drop_succ_cons, List.drop_zero, List.take_succ_cons, List.take_zero,
    List.cons_append, List.nil_append]
  exact ⟨trivial, trivial⟩

/-- `ResidentString.positionNextFunction` (`String.Pos.next`) delegates to `String.Internal.next`
and retypes the `tobject` result as `tagged` via scratch slot 0 (bit-for-bit memory preserving). -/
theorem positionNext_runs {sm : Fir.Wasm.Module} {n : Wasm.Module} {idx nextIdx : Nat}
    {gf : Wasm.Function} {b b' : Wasm.Store Unit} {s p pr res : UInt32} {tail : List Wasm.Value}
    (hClosed : n.imports = [])
    (hNextCall : FirTalos.callIndex? sm (.declaration (ResidentString.externalName `String.Internal.next)) = some nextIdx)
    (hAdapt : FirTalos.function sm ResidentString.positionNextFunction = .ok gf)
    (hFound : n.funcs[idx]? = some gf)
    (hNextRun : Wasm.TerminatesWith {} n nextIdx b [.i32 p, .i32 s]
      (fun st' vs => st' = b' ∧ vs = [.i32 res]))
    (hPages : 0 < b'.mem.pages) :
    Wasm.TerminatesWith {} n idx b ([.i32 pr, .i32 p, .i32 s] ++ tail)
      (fun st' out => st' = b' ∧ out = .i32 res :: tail) := by
  have hBody : gf.body = [.localGet 0, .localGet 1, .call nextIdx] ++
      FirTalos.Concrete.ResidentNat.retypeRawObjectResultProgram 3 4 5 ++
      FirTalos.functionTerminal sm ResidentString.positionNextFunction :=
    adapted_body_of_map [(ResidentString.externalName `String.Internal.next, nextIdx)] hAdapt
      (by simp [hNextCall])
      (by simp [adaptInstrs, AdaptInstr.instrs, AdaptInstr.instr, ResidentString.positionNextFunction,
            FirTalos.Concrete.ResidentNat.retypeRawObjectResultProgram, FirTalos.findFVar?]; rfl)
  have hSig := FirTalos.Correctness.function_preserves_signature hAdapt
  have hNP : gf.numParams = 3 := by simp [Wasm.Function.numParams, hSig.1, ResidentString.positionNextFunction]
  have hNR : gf.results.length = 1 := by simp [hSig.2.2, ResidentString.positionNextFunction]
  have hLoc : gf.locals = [.i32, .i32, .i32] := by rw [hSig.2.1]; rfl
  refine terminatesWith_of_wp_closed hClosed hFound ?_
  rw [hBody, List.append_assoc]
  have hInitEq : gf.toLocals ((([Wasm.Value.i32 pr, .i32 p, .i32 s] ++ tail) : List Wasm.Value).take gf.numParams).reverse =
      { params := [.i32 s, .i32 p, .i32 pr], locals := [.i32 0, .i32 0, .i32 0], values := [] } := by
    simp [Wasm.Function.toLocals, hNP, hLoc, Wasm.ValueType.zero]
  rw [hInitEq]
  simp only [List.cons_append, Wasm.wp_localGet_cons, Wasm.Locals.get, List.length_cons,
    List.length_nil, List.getElem?_cons_zero, List.getElem?_cons_succ]
  refine Wasm.wp_call_tw hNextRun ?_; rintro st' _ ⟨rfl, rfl⟩
  refine wp_retypeRaw_append hPages rfl rfl rfl rfl rfl rfl ?_
  simp only [FirTalos.Correctness.FunctionBodyPost, hNP, hNR, List.drop_succ_cons, List.drop_zero,
    List.take_succ_cons, List.take_zero, List.cons_append, List.nil_append]
  exact ⟨trivial, trivial⟩

/-- `ResidentString.publicExtractFunction` (`String.extract`) delegates directly to
`String.Internal.extract`. -/
theorem publicExtract_runs {sm : Fir.Wasm.Module} {n : Wasm.Module} {idx extIdx : Nat}
    {gf : Wasm.Function} {b b' : Wasm.Store Unit} {s bp ep res : UInt32} {tail : List Wasm.Value}
    (hClosed : n.imports = [])
    (hExtCall : FirTalos.callIndex? sm (.declaration (ResidentString.externalName `String.Internal.extract)) = some extIdx)
    (hAdapt : FirTalos.function sm ResidentString.publicExtractFunction = .ok gf)
    (hFound : n.funcs[idx]? = some gf)
    (hExtRun : Wasm.TerminatesWith {} n extIdx b [.i32 ep, .i32 bp, .i32 s]
      (fun st' vs => st' = b' ∧ vs = [.i32 res])) :
    Wasm.TerminatesWith {} n idx b ([.i32 ep, .i32 bp, .i32 s] ++ tail)
      (fun st' out => st' = b' ∧ out = .i32 res :: tail) := by
  have hBody : gf.body = [.localGet 0, .localGet 1, .localGet 2, .call extIdx, .ret] ++
      FirTalos.functionTerminal sm ResidentString.publicExtractFunction :=
    adapted_body_of_map [(ResidentString.externalName `String.Internal.extract, extIdx)] hAdapt
      (by simp [hExtCall])
      (by
        change AdaptInstr.instrs .string [(⟨`source⟩, .object), (⟨`begin⟩, .tobject), (⟨`end⟩, .tobject)]
          [(ResidentString.externalName `String.Internal.extract, extIdx)] []
          [.localGet ⟨`source⟩, .localGet ⟨`begin⟩, .localGet ⟨`end⟩,
           .call (.declaration (ResidentString.externalName `String.Internal.extract)), .ret] = _
        simp [AdaptInstr.instrs, AdaptInstr.instr, FirTalos.findFVar?]; rfl)
  have hSig := FirTalos.Correctness.function_preserves_signature hAdapt
  have hNP : gf.numParams = 3 := by simp [Wasm.Function.numParams, hSig.1, ResidentString.publicExtractFunction]; rfl
  have hNR : gf.results.length = 1 := by simp [hSig.2.2, ResidentString.publicExtractFunction]; rfl
  have hLoc : gf.locals = [] := by rw [hSig.2.1]; rfl
  refine terminatesWith_of_wp_closed hClosed hFound ?_
  rw [hBody]
  have hInitEq : gf.toLocals ((([Wasm.Value.i32 ep, .i32 bp, .i32 s] ++ tail) : List Wasm.Value).take gf.numParams).reverse =
      { params := [.i32 s, .i32 bp, .i32 ep], locals := [], values := [] } := by
    simp [Wasm.Function.toLocals, hNP, hLoc]
  rw [hInitEq]
  simp only [List.cons_append, Wasm.wp_localGet_cons, Wasm.Locals.get, List.length_cons,
    List.length_nil, List.getElem?_cons_zero, List.getElem?_cons_succ]
  refine Wasm.wp_call_tw hExtRun ?_; rintro st' _ ⟨rfl, rfl⟩
  simp only [Wasm.wp_ret_cons, FirTalos.Correctness.FunctionBodyPost, hNP, hNR,
    List.drop_succ_cons, List.drop_zero, List.take_succ_cons, List.take_zero,
    List.cons_append, List.nil_append]
  exact ⟨trivial, trivial⟩

set_option maxRecDepth 4096 in
private theorem pushn_adapted_body {sm : Fir.Wasm.Module}
    {valStrIdx bigValIdx bigCntIdx lowIdx highIdx decIdx oomIdx encIdx lenIdx
      scaledIdx capIdx fillIdx allocCapIdx copyIdx : Nat}
    {gf : Wasm.Function}
    (hValStrCall : FirTalos.callIndex? sm (.declaration ResidentString.validateName) = some valStrIdx)
    (hBigValCall : FirTalos.callIndex? sm (.declaration ResidentBigNumeric.validateNaturalName) = some bigValIdx)
    (hBigCntCall : FirTalos.callIndex? sm (.declaration ResidentBigNumeric.naturalCountName) = some bigCntIdx)
    (hLowCall : FirTalos.callIndex? sm (.declaration ResidentNumeric.naturalLowName) = some lowIdx)
    (hHighCall : FirTalos.callIndex? sm (.declaration ResidentNumeric.naturalHighName) = some highIdx)
    (hDecCall : FirTalos.callIndex? sm (.declaration ResidentRelease.decrementOnceName) = some decIdx)
    (hOomCall : FirTalos.callIndex? sm (.declaration ResidentAllocator.oomTrapName) = some oomIdx)
    (hEncCall : FirTalos.callIndex? sm (.declaration ResidentString.encodeCodePointName) = some encIdx)
    (hLenCall : FirTalos.callIndex? sm (.declaration ResidentString.byteLengthName) = some lenIdx)
    (hScaledCall : FirTalos.callIndex? sm (.declaration ResidentString.scaledCountName) = some scaledIdx)
    (hCapCall : FirTalos.callIndex? sm (.declaration ResidentString.capacityName) = some capIdx)
    (hFillCall : FirTalos.callIndex? sm (.declaration ResidentString.fillCodePointName) = some fillIdx)
    (hAllocCapCall : FirTalos.callIndex? sm (.declaration ResidentString.allocateCapacityName) = some allocCapIdx)
    (hCopyCall : FirTalos.callIndex? sm (.declaration ResidentString.copyBytesName) = some copyIdx)
    (hAdapt : FirTalos.function sm ResidentString.pushnFunction = .ok gf) :
    gf.body = [
      .localGet 0, .call valStrIdx] ++
      captureOwnedObjectProg 0 4 11 12 ++ [
      .localGet 2, .call bigValIdx,
      .const 1, .localGet 2, .call bigCntIdx, .ltU, .iff 0 0 [.call oomIdx] [],
      .localGet 2, .call lowIdx, .localSet 21,
      .localGet 2, .call highIdx, .localSet 22] ++
      checkedDecProg 2 decIdx ++ [
      .localGet 22, .iff 0 0 [.call oomIdx] [],
      .localGet 21, .const 0, .eq, .iff 0 0 [.localGet 0, .ret] [],
      .localGet 1, .call encIdx,
      .localSet 10, .localSet 9, .localSet 8, .localSet 7, .localSet 6,
      .localGet 0, .call lenIdx, .localSet 13,
      .localGet 21, .localGet 6, .call scaledIdx, .localSet 14,
      .localGet 13, .localGet 14, .add, .localSet 15,
      .localGet 15, .localGet 13, .ltU, .iff 0 0 [.call oomIdx] [],
      .localGet 0, .call capIdx, .localSet 16] ++
      selectExclusiveAndReusableProg 0 16 15 18 19 ++ [
      .localGet 19, .iff 0 0 [
        .localGet 11, .const (UInt32.ofNat headerBytes), .add, .localGet 13, .add,
        .localGet 6, .localGet 7, .localGet 8, .localGet 9, .localGet 10, .localGet 21, .call fillIdx,
        .localGet 11, .localGet 15, .store32 (UInt32.ofNat headerAux1Offset),
        .localGet 0, .ret] []] ++
      FirTalos.Binary.StringTailGrowth.selectGrowthCapacityProg 18 16 15 17 oomIdx ++ [
      .localGet 15, .localGet 17, .call allocCapIdx, .localSet 20,
      .localGet 20, .const (UInt32.ofNat headerBytes), .add,
      .localGet 0, .const (UInt32.ofNat headerBytes), .add, .localGet 13, .call copyIdx,
      .localGet 20, .const (UInt32.ofNat headerBytes), .add, .localGet 13, .add,
      .localGet 6, .localGet 7, .localGet 8, .localGet 9, .localGet 10, .localGet 21, .call fillIdx] ++
      checkedDecProg 12 decIdx ++ [
      .localGet 20] ++
      FirTalos.Concrete.ResidentNat.retypeRawObjectResultProgram 3 4 5 ++
      FirTalos.functionTerminal sm ResidentString.pushnFunction :=
  adapted_body_of_map [
    (ResidentString.validateName, valStrIdx),
    (ResidentBigNumeric.validateNaturalName, bigValIdx),
    (ResidentBigNumeric.naturalCountName, bigCntIdx),
    (ResidentNumeric.naturalLowName, lowIdx),
    (ResidentNumeric.naturalHighName, highIdx),
    (ResidentRelease.decrementOnceName, decIdx),
    (ResidentAllocator.oomTrapName, oomIdx),
    (ResidentString.encodeCodePointName, encIdx),
    (ResidentString.byteLengthName, lenIdx),
    (ResidentString.scaledCountName, scaledIdx),
    (ResidentString.capacityName, capIdx),
    (ResidentString.fillCodePointName, fillIdx),
    (ResidentString.allocateCapacityName, allocCapIdx),
    (ResidentString.copyBytesName, copyIdx)] hAdapt
    (by simp [hValStrCall, hBigValCall, hBigCntCall, hLowCall, hHighCall, hDecCall, hOomCall,
      hEncCall, hLenCall, hScaledCall, hCapCall, hFillCall, hAllocCapCall, hCopyCall]) rfl

/-- `ResidentString.pushnFunction` (`String.Internal.pushn`) zero-count fast path: validates
`source` and `count = 0`, releases owned `count` (no-op for immediate `1` or decrement), and
returns `source` untouched. -/
theorem pushn_zero_runs {sm : Fir.Wasm.Module} {n : Wasm.Module}
    {idx valStrIdx bigValIdx bigCntIdx lowIdx highIdx decIdx oomIdx encIdx lenIdx
      scaledIdx capIdx fillIdx allocCapIdx copyIdx : Nat}
    {gf : Wasm.Function} {b b1 : Wasm.Store Unit} {wStr wCnt : Word32}
    {s : String} {hdr : Header} {c : Char} {limbCnt : Nat} {tail : List Wasm.Value}
    (hClosed : n.imports = [])
    (hValStrCall : FirTalos.callIndex? sm (.declaration ResidentString.validateName) = some valStrIdx)
    (hBigValCall : FirTalos.callIndex? sm (.declaration ResidentBigNumeric.validateNaturalName) = some bigValIdx)
    (hBigCntCall : FirTalos.callIndex? sm (.declaration ResidentBigNumeric.naturalCountName) = some bigCntIdx)
    (hLowCall : FirTalos.callIndex? sm (.declaration ResidentNumeric.naturalLowName) = some lowIdx)
    (hHighCall : FirTalos.callIndex? sm (.declaration ResidentNumeric.naturalHighName) = some highIdx)
    (hDecCall : FirTalos.callIndex? sm (.declaration ResidentRelease.decrementOnceName) = some decIdx)
    (hOomCall : FirTalos.callIndex? sm (.declaration ResidentAllocator.oomTrapName) = some oomIdx)
    (hEncCall : FirTalos.callIndex? sm (.declaration ResidentString.encodeCodePointName) = some encIdx)
    (hLenCall : FirTalos.callIndex? sm (.declaration ResidentString.byteLengthName) = some lenIdx)
    (hScaledCall : FirTalos.callIndex? sm (.declaration ResidentString.scaledCountName) = some scaledIdx)
    (hCapCall : FirTalos.callIndex? sm (.declaration ResidentString.capacityName) = some capIdx)
    (hFillCall : FirTalos.callIndex? sm (.declaration ResidentString.fillCodePointName) = some fillIdx)
    (hAllocCapCall : FirTalos.callIndex? sm (.declaration ResidentString.allocateCapacityName) = some allocCapIdx)
    (hCopyCall : FirTalos.callIndex? sm (.declaration ResidentString.copyBytesName) = some copyIdx)
    (hAdapt : FirTalos.function sm ResidentString.pushnFunction = .ok gf)
    (hFound : n.funcs[idx]? = some gf)
    (hValStrRun : ∀ vs, Wasm.TerminatesWith {} n valStrIdx b (.i32 (UInt32.ofNat wStr.value) :: vs)
      (fun b' out => b' = b ∧ out = vs))
    (hBigValRun : ∀ vs, Wasm.TerminatesWith {} n bigValIdx b (.i32 (UInt32.ofNat wCnt.value) :: vs)
      (fun b' out => b' = b ∧ out = vs))
    (hBigCntRun : ∀ vs, Wasm.TerminatesWith {} n bigCntIdx b (.i32 (UInt32.ofNat wCnt.value) :: vs)
      (fun b' out => b' = b ∧ out = .i32 (UInt32.ofNat limbCnt) :: vs))
    (hCntLe1 : limbCnt ≤ 1)
    (hLowRun : ∀ vs, Wasm.TerminatesWith {} n lowIdx b (.i32 (UInt32.ofNat wCnt.value) :: vs)
      (fun b' out => b' = b ∧ out = .i32 0 :: vs))
    (hHighRun : ∀ vs, Wasm.TerminatesWith {} n highIdx b (.i32 (UInt32.ofNat wCnt.value) :: vs)
      (fun b' out => b' = b ∧ out = .i32 0 :: vs))
    (hStr : StringHeaderAt b.mem wStr s hdr)
    (hDecCntStep : (((1 : UInt32) &&& UInt32.ofNat wCnt.value = 1 ∨ UInt32.ofNat wCnt.value = 0) ∧ b1 = b) ∨
      ((1 : UInt32) &&& UInt32.ofNat wCnt.value ≠ 1 ∧ UInt32.ofNat wCnt.value ≠ 0 ∧
        Wasm.TerminatesWith {} n decIdx b [.i32 1, .i32 (UInt32.ofNat wCnt.value)]
          (fun st' vs => st' = b1 ∧ vs = []))) :
    Wasm.TerminatesWith {} n idx b
      ([.i32 (UInt32.ofNat wCnt.value), .i32 c.val, .i32 (UInt32.ofNat wStr.value)] ++ tail)
      (fun b' out => b' = b1 ∧ out = .i32 (UInt32.ofNat wStr.value) :: tail) := by
  have hBody := pushn_adapted_body hValStrCall hBigValCall hBigCntCall hLowCall hHighCall
    hDecCall hOomCall hEncCall hLenCall hScaledCall hCapCall hFillCall hAllocCapCall hCopyCall hAdapt
  have hSig := FirTalos.Correctness.function_preserves_signature hAdapt
  have hNP : gf.numParams = 3 := by simp [Wasm.Function.numParams, hSig.1, ResidentString.pushnFunction]
  have hNR : gf.results.length = 1 := by simp [hSig.2.2, ResidentString.pushnFunction]
  have hLoc : gf.locals = List.replicate 20 .i32 := by rw [hSig.2.1]; rfl
  have hPages : 0 < b.mem.pages := by
    have hP := hStr.inPages; have hB := hStr.live.base; unfold heapBase wasmPageBytes at *; omega
  have hNotGt1 : ¬ ((1 : UInt32) < UInt32.ofNat limbCnt) := by
    change ¬ (1 : UInt32).toNat < (UInt32.ofNat limbCnt).toNat
    rw [show (1 : UInt32).toNat = 1 by decide,
      UInt32.toNat_ofNat_of_lt' (by unfold UInt32.size; omega)]; omega
  refine terminatesWith_of_wp_closed hClosed hFound ?_
  rw [hBody]
  have hInitEq : gf.toLocals
      ((([Wasm.Value.i32 (UInt32.ofNat wCnt.value), .i32 c.val, .i32 (UInt32.ofNat wStr.value)] ++ tail) : List Wasm.Value).take gf.numParams).reverse =
      { params := [.i32 (UInt32.ofNat wStr.value), .i32 c.val, .i32 (UInt32.ofNat wCnt.value)],
        locals := List.replicate 20 (.i32 0), values := [] } := by
    simp [Wasm.Function.toLocals, hNP, hLoc, Wasm.ValueType.zero]
  rw [hInitEq]
  simp only [List.append_assoc, List.replicate]
  simp only [List.cons_append, Wasm.wp_localGet_cons, Wasm.Locals.get, List.length_cons,
    List.length_nil, List.getElem?_cons_zero]
  refine Wasm.wp_call_tw (hValStrRun []) ?_; rintro b' _ ⟨rfl, rfl⟩
  refine wp_captureOwnedObject (objIdx := 0) (savedIdx := 4) (addrIdx := 11) (tobjIdx := 12)
    (val := UInt32.ofNat wStr.value) hPages rfl rfl rfl rfl rfl rfl ?_
  simp only [Wasm.wp_localGet_cons, Wasm.Locals.get, List.length_cons,
    List.length_nil, List.getElem?_cons_succ, List.getElem?_cons_zero]
  refine Wasm.wp_call_tw (hBigValRun []) ?_; rintro b' _ ⟨rfl, rfl⟩
  simp only [Wasm.wp_const_cons, Wasm.wp_localGet_cons, Wasm.Locals.get, List.length_cons,
    List.length_nil, List.getElem?_cons_succ, List.getElem?_cons_zero]
  refine Wasm.wp_call_tw (hBigCntRun [.i32 1]) ?_; rintro b' _ ⟨rfl, rfl⟩
  simp only [Wasm.wp_ltU_cons, ite_eq_right hNotGt1]
  apply Wasm.wp_iff_cons rfl; rw [ite_eq_right (by decide)]
  simp only [Wasm.wp_nil, List.take_zero, List.drop_zero, List.nil_append,
    Wasm.wp_localGet_cons, Wasm.Locals.get, List.length_cons, List.length_nil,
    List.getElem?_cons_succ, List.getElem?_cons_zero]
  refine Wasm.wp_call_tw (hLowRun []) ?_; rintro b' _ ⟨rfl, rfl⟩
  simp only [Wasm.wp_localSet_cons, Wasm.wp_localGet_cons, Wasm.Locals.set?, Wasm.Locals.get,
    List.length_cons, List.length_nil, Nat.reduceAdd, Nat.reduceSub, Nat.reduceLT, ↓reduceIte,
    List.set_cons_zero, List.set_cons_succ, List.getElem?_cons_succ, List.getElem?_cons_zero]
  refine Wasm.wp_call_tw (hHighRun []) ?_; rintro b' _ ⟨rfl, rfl⟩
  simp only [Wasm.wp_localSet_cons, Wasm.Locals.set?, List.length_cons, List.length_nil,
    Nat.reduceAdd, Nat.reduceSub, Nat.reduceLT, ↓reduceIte, List.set_cons_zero, List.set_cons_succ]
  refine wp_checkedDec (valIdx := 2) (decIdx := decIdx) (val := UInt32.ofNat wCnt.value) (st' := b1)
    rfl hDecCntStep ?_
  simp only [Wasm.wp_localGet_cons, Wasm.Locals.get, List.length_cons,
    List.length_nil, Nat.reduceAdd, Nat.reduceSub, Nat.reduceLT, ↓reduceIte,
    List.getElem?_cons_zero, List.getElem?_cons_succ]
  apply Wasm.wp_iff_cons rfl; rw [ite_eq_right (by decide)]
  simp only [Wasm.wp_nil, List.take_zero, List.drop_zero, List.nil_append,
    Wasm.wp_localGet_cons, Wasm.wp_const_cons, Wasm.wp_eq_cons, Wasm.Locals.get,
    List.length_cons, List.length_nil, Nat.reduceAdd, Nat.reduceSub, Nat.reduceLT, ↓reduceIte,
    List.getElem?_cons_zero, List.getElem?_cons_succ]
  apply Wasm.wp_iff_cons rfl; rw [ite_eq_left (by decide)]
  simp only [Wasm.wp_localGet_cons, Wasm.wp_ret_cons, Wasm.Locals.get, List.length_cons,
    List.length_nil, List.getElem?_cons_zero,
    FirTalos.Correctness.FunctionBodyPost, hNP, hNR, List.drop_succ_cons, List.drop_zero,
    List.take_succ_cons, List.take_zero, List.cons_append, List.nil_append]
  exact ⟨trivial, rfl⟩

/-- `ResidentString.pushnFunction` (`String.Internal.pushn`) marks OOM (`oomFrontierMark`) and
traps cleanly on any valid multi-limb `Nat` repeat count (`limbCnt ≥ 2`). -/
theorem pushn_oom_multilimb_runs {sm : Fir.Wasm.Module} {n : Wasm.Module}
    {idx valStrIdx bigValIdx bigCntIdx lowIdx highIdx decIdx oomIdx encIdx lenIdx
      scaledIdx capIdx fillIdx allocCapIdx copyIdx g : Nat}
    {gf gOom : Wasm.Function} {b : Wasm.Store Unit} {wStr wCnt : Word32}
    {s : String} {hdr : Header} {c : Char} {limbCnt : Nat} {tail : List Wasm.Value}
    (hClosed : n.imports = [])
    (hValStrCall : FirTalos.callIndex? sm (.declaration ResidentString.validateName) = some valStrIdx)
    (hBigValCall : FirTalos.callIndex? sm (.declaration ResidentBigNumeric.validateNaturalName) = some bigValIdx)
    (hBigCntCall : FirTalos.callIndex? sm (.declaration ResidentBigNumeric.naturalCountName) = some bigCntIdx)
    (hLowCall : FirTalos.callIndex? sm (.declaration ResidentNumeric.naturalLowName) = some lowIdx)
    (hHighCall : FirTalos.callIndex? sm (.declaration ResidentNumeric.naturalHighName) = some highIdx)
    (hDecCall : FirTalos.callIndex? sm (.declaration ResidentRelease.decrementOnceName) = some decIdx)
    (hOomCall : FirTalos.callIndex? sm (.declaration ResidentAllocator.oomTrapName) = some oomIdx)
    (hEncCall : FirTalos.callIndex? sm (.declaration ResidentString.encodeCodePointName) = some encIdx)
    (hLenCall : FirTalos.callIndex? sm (.declaration ResidentString.byteLengthName) = some lenIdx)
    (hScaledCall : FirTalos.callIndex? sm (.declaration ResidentString.scaledCountName) = some scaledIdx)
    (hCapCall : FirTalos.callIndex? sm (.declaration ResidentString.capacityName) = some capIdx)
    (hFillCall : FirTalos.callIndex? sm (.declaration ResidentString.fillCodePointName) = some fillIdx)
    (hAllocCapCall : FirTalos.callIndex? sm (.declaration ResidentString.allocateCapacityName) = some allocCapIdx)
    (hCopyCall : FirTalos.callIndex? sm (.declaration ResidentString.copyBytesName) = some copyIdx)
    (hAdapt : FirTalos.function sm ResidentString.pushnFunction = .ok gf)
    (hFound : n.funcs[idx]? = some gf)
    (hOomAdapt : FirTalos.function sm (ResidentAllocator.oomTrapFunction g) = .ok gOom)
    (hOomFound : n.funcs[oomIdx]? = some gOom)
    (hGlobal : ∃ v, b.globals.globals[g]? = some v)
    (hValStrRun : ∀ vs, Wasm.TerminatesWith {} n valStrIdx b (.i32 (UInt32.ofNat wStr.value) :: vs)
      (fun b' out => b' = b ∧ out = vs))
    (hBigValRun : ∀ vs, Wasm.TerminatesWith {} n bigValIdx b (.i32 (UInt32.ofNat wCnt.value) :: vs)
      (fun b' out => b' = b ∧ out = vs))
    (hBigCntRun : ∀ vs, Wasm.TerminatesWith {} n bigCntIdx b (.i32 (UInt32.ofNat wCnt.value) :: vs)
      (fun b' out => b' = b ∧ out = .i32 (UInt32.ofNat limbCnt) :: vs))
    (hCntGe2 : 2 ≤ limbCnt) (hCntLt : limbCnt < UInt32.size)
    (hStr : StringHeaderAt b.mem wStr s hdr) :
    ∃ N, ∀ fuel ≥ N,
      Wasm.run fuel n idx b
        ([.i32 (UInt32.ofNat wCnt.value), .i32 c.val, .i32 (UInt32.ofNat wStr.value)] ++ tail) {} =
        .Trap (FirTalos.Concrete.ResidentAllocator.setFrontierStore b g
          ResidentAllocator.oomFrontierMark) "unreachable" := by
  have hBody := pushn_adapted_body hValStrCall hBigValCall hBigCntCall hLowCall hHighCall
    hDecCall hOomCall hEncCall hLenCall hScaledCall hCapCall hFillCall hAllocCapCall hCopyCall hAdapt
  have hSig := FirTalos.Correctness.function_preserves_signature hAdapt
  have hNP : gf.numParams = 3 := by simp [Wasm.Function.numParams, hSig.1, ResidentString.pushnFunction]
  have hLoc : gf.locals = List.replicate 20 .i32 := by rw [hSig.2.1]; rfl
  have hPages : 0 < b.mem.pages := by
    have hP := hStr.inPages; have hB := hStr.live.base; unfold heapBase wasmPageBytes at *; omega
  have hGt1 : (1 : UInt32) < UInt32.ofNat limbCnt := by
    change (1 : UInt32).toNat < (UInt32.ofNat limbCnt).toNat
    rw [show (1 : UInt32).toNat = 1 by decide, UInt32.toNat_ofNat_of_lt' hCntLt]; omega
  refine run_trap_of_wp_closed hClosed hFound ?_
  rw [hBody]
  have hInitEq : gf.toLocals
      ((([Wasm.Value.i32 (UInt32.ofNat wCnt.value), .i32 c.val, .i32 (UInt32.ofNat wStr.value)] ++ tail) : List Wasm.Value).take gf.numParams).reverse =
      { params := [.i32 (UInt32.ofNat wStr.value), .i32 c.val, .i32 (UInt32.ofNat wCnt.value)],
        locals := List.replicate 20 (.i32 0), values := [] } := by
    simp [Wasm.Function.toLocals, hNP, hLoc, Wasm.ValueType.zero]
  rw [hInitEq]
  simp only [List.append_assoc, List.replicate]
  simp only [List.cons_append, Wasm.wp_localGet_cons, Wasm.Locals.get, List.length_cons,
    List.length_nil, List.getElem?_cons_zero]
  refine Wasm.wp_call_tw (hValStrRun []) ?_; rintro b' _ ⟨rfl, rfl⟩
  refine wp_captureOwnedObject (objIdx := 0) (savedIdx := 4) (addrIdx := 11) (tobjIdx := 12)
    (val := UInt32.ofNat wStr.value) hPages rfl rfl rfl rfl rfl rfl ?_
  simp only [Wasm.wp_localGet_cons, Wasm.Locals.get, List.length_cons,
    List.length_nil, List.getElem?_cons_succ, List.getElem?_cons_zero]
  refine Wasm.wp_call_tw (hBigValRun []) ?_; rintro b' _ ⟨rfl, rfl⟩
  simp only [Wasm.wp_const_cons, Wasm.wp_localGet_cons, Wasm.Locals.get, List.length_cons,
    List.length_nil, List.getElem?_cons_succ, List.getElem?_cons_zero]
  refine Wasm.wp_call_tw (hBigCntRun [.i32 1]) ?_; rintro b' _ ⟨rfl, rfl⟩
  simp only [Wasm.wp_ltU_cons, ite_eq_left hGt1]
  apply Wasm.wp_iff_cons rfl; rw [ite_eq_left (by decide)]
  exact wp_call_trap (oomTrap_traps hClosed hOomAdapt hOomFound hGlobal (args := [])) rfl

/-- `ResidentString.pushnFunction` (`String.Internal.pushn`) releases `count` (`b → b1`) and
marks OOM (`oomFrontierMark`) when the single-limb repeat count satisfies `2^32 ≤ count < 2^64`
(`high ≠ 0`). -/
theorem pushn_oom_high_runs {sm : Fir.Wasm.Module} {n : Wasm.Module}
    {idx valStrIdx bigValIdx bigCntIdx lowIdx highIdx decIdx oomIdx encIdx lenIdx
      scaledIdx capIdx fillIdx allocCapIdx copyIdx g : Nat}
    {gf gOom : Wasm.Function} {b b1 : Wasm.Store Unit} {wStr wCnt : Word32}
    {s : String} {hdr : Header} {c : Char} {limbCnt : Nat} {lo hi : UInt32} {tail : List Wasm.Value}
    (hClosed : n.imports = [])
    (hValStrCall : FirTalos.callIndex? sm (.declaration ResidentString.validateName) = some valStrIdx)
    (hBigValCall : FirTalos.callIndex? sm (.declaration ResidentBigNumeric.validateNaturalName) = some bigValIdx)
    (hBigCntCall : FirTalos.callIndex? sm (.declaration ResidentBigNumeric.naturalCountName) = some bigCntIdx)
    (hLowCall : FirTalos.callIndex? sm (.declaration ResidentNumeric.naturalLowName) = some lowIdx)
    (hHighCall : FirTalos.callIndex? sm (.declaration ResidentNumeric.naturalHighName) = some highIdx)
    (hDecCall : FirTalos.callIndex? sm (.declaration ResidentRelease.decrementOnceName) = some decIdx)
    (hOomCall : FirTalos.callIndex? sm (.declaration ResidentAllocator.oomTrapName) = some oomIdx)
    (hEncCall : FirTalos.callIndex? sm (.declaration ResidentString.encodeCodePointName) = some encIdx)
    (hLenCall : FirTalos.callIndex? sm (.declaration ResidentString.byteLengthName) = some lenIdx)
    (hScaledCall : FirTalos.callIndex? sm (.declaration ResidentString.scaledCountName) = some scaledIdx)
    (hCapCall : FirTalos.callIndex? sm (.declaration ResidentString.capacityName) = some capIdx)
    (hFillCall : FirTalos.callIndex? sm (.declaration ResidentString.fillCodePointName) = some fillIdx)
    (hAllocCapCall : FirTalos.callIndex? sm (.declaration ResidentString.allocateCapacityName) = some allocCapIdx)
    (hCopyCall : FirTalos.callIndex? sm (.declaration ResidentString.copyBytesName) = some copyIdx)
    (hAdapt : FirTalos.function sm ResidentString.pushnFunction = .ok gf)
    (hFound : n.funcs[idx]? = some gf)
    (hOomAdapt : FirTalos.function sm (ResidentAllocator.oomTrapFunction g) = .ok gOom)
    (hOomFound : n.funcs[oomIdx]? = some gOom)
    (hGlobal : ∃ v, b1.globals.globals[g]? = some v)
    (hValStrRun : ∀ vs, Wasm.TerminatesWith {} n valStrIdx b (.i32 (UInt32.ofNat wStr.value) :: vs)
      (fun b' out => b' = b ∧ out = vs))
    (hBigValRun : ∀ vs, Wasm.TerminatesWith {} n bigValIdx b (.i32 (UInt32.ofNat wCnt.value) :: vs)
      (fun b' out => b' = b ∧ out = vs))
    (hBigCntRun : ∀ vs, Wasm.TerminatesWith {} n bigCntIdx b (.i32 (UInt32.ofNat wCnt.value) :: vs)
      (fun b' out => b' = b ∧ out = .i32 (UInt32.ofNat limbCnt) :: vs))
    (hCntLe1 : limbCnt ≤ 1)
    (hLowRun : ∀ vs, Wasm.TerminatesWith {} n lowIdx b (.i32 (UInt32.ofNat wCnt.value) :: vs)
      (fun b' out => b' = b ∧ out = .i32 lo :: vs))
    (hHighRun : ∀ vs, Wasm.TerminatesWith {} n highIdx b (.i32 (UInt32.ofNat wCnt.value) :: vs)
      (fun b' out => b' = b ∧ out = .i32 hi :: vs))
    (hHiNe : hi ≠ 0)
    (hStr : StringHeaderAt b.mem wStr s hdr)
    (hDecCntStep : (((1 : UInt32) &&& UInt32.ofNat wCnt.value = 1 ∨ UInt32.ofNat wCnt.value = 0) ∧ b1 = b) ∨
      ((1 : UInt32) &&& UInt32.ofNat wCnt.value ≠ 1 ∧ UInt32.ofNat wCnt.value ≠ 0 ∧
        Wasm.TerminatesWith {} n decIdx b [.i32 1, .i32 (UInt32.ofNat wCnt.value)]
          (fun st' vs => st' = b1 ∧ vs = []))) :
    ∃ N, ∀ fuel ≥ N,
      Wasm.run fuel n idx b
        ([.i32 (UInt32.ofNat wCnt.value), .i32 c.val, .i32 (UInt32.ofNat wStr.value)] ++ tail) {} =
        .Trap (FirTalos.Concrete.ResidentAllocator.setFrontierStore b1 g
          ResidentAllocator.oomFrontierMark) "unreachable" := by
  have hBody := pushn_adapted_body hValStrCall hBigValCall hBigCntCall hLowCall hHighCall
    hDecCall hOomCall hEncCall hLenCall hScaledCall hCapCall hFillCall hAllocCapCall hCopyCall hAdapt
  have hSig := FirTalos.Correctness.function_preserves_signature hAdapt
  have hNP : gf.numParams = 3 := by simp [Wasm.Function.numParams, hSig.1, ResidentString.pushnFunction]
  have hLoc : gf.locals = List.replicate 20 .i32 := by rw [hSig.2.1]; rfl
  have hPages : 0 < b.mem.pages := by
    have hP := hStr.inPages; have hB := hStr.live.base; unfold heapBase wasmPageBytes at *; omega
  have hNotGt1 : ¬ ((1 : UInt32) < UInt32.ofNat limbCnt) := by
    change ¬ (1 : UInt32).toNat < (UInt32.ofNat limbCnt).toNat
    rw [show (1 : UInt32).toNat = 1 by decide,
      UInt32.toNat_ofNat_of_lt' (by unfold UInt32.size; omega)]; omega
  refine run_trap_of_wp_closed hClosed hFound ?_
  rw [hBody]
  have hInitEq : gf.toLocals
      ((([Wasm.Value.i32 (UInt32.ofNat wCnt.value), .i32 c.val, .i32 (UInt32.ofNat wStr.value)] ++ tail) : List Wasm.Value).take gf.numParams).reverse =
      { params := [.i32 (UInt32.ofNat wStr.value), .i32 c.val, .i32 (UInt32.ofNat wCnt.value)],
        locals := List.replicate 20 (.i32 0), values := [] } := by
    simp [Wasm.Function.toLocals, hNP, hLoc, Wasm.ValueType.zero]
  rw [hInitEq]
  simp only [List.append_assoc, List.replicate]
  simp only [List.cons_append, Wasm.wp_localGet_cons, Wasm.Locals.get, List.length_cons,
    List.length_nil, List.getElem?_cons_zero]
  refine Wasm.wp_call_tw (hValStrRun []) ?_; rintro st' _ ⟨hEq, rfl⟩; subst st'
  refine wp_captureOwnedObject (objIdx := 0) (savedIdx := 4) (addrIdx := 11) (tobjIdx := 12)
    (val := UInt32.ofNat wStr.value) hPages rfl rfl rfl rfl rfl rfl ?_
  simp only [Wasm.wp_localGet_cons, Wasm.Locals.get, List.length_cons,
    List.length_nil, List.getElem?_cons_succ, List.getElem?_cons_zero]
  refine Wasm.wp_call_tw (hBigValRun []) ?_; rintro st' _ ⟨hEq, rfl⟩; subst st'
  simp only [Wasm.wp_const_cons, Wasm.wp_localGet_cons, Wasm.Locals.get, List.length_cons,
    List.length_nil, List.getElem?_cons_succ, List.getElem?_cons_zero]
  refine Wasm.wp_call_tw (hBigCntRun [.i32 1]) ?_; rintro st' _ ⟨hEq, rfl⟩; subst st'
  simp only [Wasm.wp_ltU_cons, ite_eq_right hNotGt1]
  apply Wasm.wp_iff_cons rfl; rw [ite_eq_right (by decide)]
  simp only [Wasm.wp_nil, List.take_zero, List.drop_zero, List.nil_append,
    Wasm.wp_localGet_cons, Wasm.Locals.get, List.length_cons, List.length_nil,
    List.getElem?_cons_succ, List.getElem?_cons_zero]
  refine Wasm.wp_call_tw (hLowRun []) ?_; rintro st' _ ⟨hEq, rfl⟩; subst st'
  simp only [Wasm.wp_localSet_cons, Wasm.wp_localGet_cons, Wasm.Locals.set?, Wasm.Locals.get,
    List.length_cons, List.length_nil, Nat.reduceAdd, Nat.reduceSub, Nat.reduceLT, ↓reduceIte,
    List.set_cons_zero, List.set_cons_succ, List.getElem?_cons_succ, List.getElem?_cons_zero]
  refine Wasm.wp_call_tw (hHighRun []) ?_; rintro st' _ ⟨hEq, rfl⟩; subst st'
  simp only [Wasm.wp_localSet_cons, Wasm.Locals.set?, List.length_cons, List.length_nil,
    Nat.reduceAdd, Nat.reduceSub, Nat.reduceLT, ↓reduceIte, List.set_cons_zero, List.set_cons_succ]
  refine wp_checkedDec (valIdx := 2) (decIdx := decIdx) (val := UInt32.ofNat wCnt.value) (st' := b1)
    rfl hDecCntStep ?_
  simp only [Wasm.wp_localGet_cons, Wasm.Locals.get, List.length_cons,
    List.length_nil, Nat.reduceAdd, Nat.reduceSub, Nat.reduceLT, ↓reduceIte,
    List.getElem?_cons_zero, List.getElem?_cons_succ]
  apply Wasm.wp_iff_cons rfl; rw [ite_eq_left hHiNe]
  exact wp_call_trap (oomTrap_traps hClosed hOomAdapt hOomFound hGlobal (args := [])) rfl

/-- `ResidentString.pushnFunction` reaches the capped growth guard and traps for a
single-limb repeat count whose combined UTF-8 length is above `maxContainerBytes`.
The non-reuse premise rules out the in-place branch; the total bound rules out the
earlier Wasm32 addition and `scaledCount` overflow guards. This fixed-emitter proof
node is tagged `program-instance` / `retire-after-linking`. -/
theorem pushn_oom_overcap_runs {sm : Fir.Wasm.Module} {n : Wasm.Module}
    {idx valStrIdx bigValIdx bigCntIdx lowIdx highIdx decIdx oomIdx encIdx lenIdx
      scaledIdx capIdx fillIdx allocCapIdx copyIdx g : Nat}
    {gf gOom gEnc gLen gScaled gCap : Wasm.Function}
    {b bCount : Wasm.Store Unit} {wStr wCnt : Word32}
    {s : String} {hdr : Header} {c : Char} {cnt limbCnt : Nat} {tail : List Wasm.Value}
    (hClosed : n.imports = [])
    (hValStrCall : FirTalos.callIndex? sm (.declaration ResidentString.validateName) = some valStrIdx)
    (hBigValCall : FirTalos.callIndex? sm (.declaration ResidentBigNumeric.validateNaturalName) = some bigValIdx)
    (hBigCntCall : FirTalos.callIndex? sm (.declaration ResidentBigNumeric.naturalCountName) = some bigCntIdx)
    (hLowCall : FirTalos.callIndex? sm (.declaration ResidentNumeric.naturalLowName) = some lowIdx)
    (hHighCall : FirTalos.callIndex? sm (.declaration ResidentNumeric.naturalHighName) = some highIdx)
    (hDecCall : FirTalos.callIndex? sm (.declaration ResidentRelease.decrementOnceName) = some decIdx)
    (hOomCall : FirTalos.callIndex? sm (.declaration ResidentAllocator.oomTrapName) = some oomIdx)
    (hEncCall : FirTalos.callIndex? sm (.declaration ResidentString.encodeCodePointName) = some encIdx)
    (hLenCall : FirTalos.callIndex? sm (.declaration ResidentString.byteLengthName) = some lenIdx)
    (hScaledCall : FirTalos.callIndex? sm (.declaration ResidentString.scaledCountName) = some scaledIdx)
    (hCapCall : FirTalos.callIndex? sm (.declaration ResidentString.capacityName) = some capIdx)
    (hFillCall : FirTalos.callIndex? sm (.declaration ResidentString.fillCodePointName) = some fillIdx)
    (hAllocCapCall : FirTalos.callIndex? sm (.declaration ResidentString.allocateCapacityName) = some allocCapIdx)
    (hCopyCall : FirTalos.callIndex? sm (.declaration ResidentString.copyBytesName) = some copyIdx)
    (hAdapt : FirTalos.function sm ResidentString.pushnFunction = .ok gf)
    (hFound : n.funcs[idx]? = some gf)
    (hOomAdapt : FirTalos.function sm (ResidentAllocator.oomTrapFunction g) = .ok gOom)
    (hOomFound : n.funcs[oomIdx]? = some gOom)
    (hGlobal : ∃ v, bCount.globals.globals[g]? = some v)
    (hValStrRun : ∀ vs, Wasm.TerminatesWith {} n valStrIdx b (.i32 (UInt32.ofNat wStr.value) :: vs)
      (fun b' out => b' = b ∧ out = vs))
    (hBigValRun : ∀ vs, Wasm.TerminatesWith {} n bigValIdx b (.i32 (UInt32.ofNat wCnt.value) :: vs)
      (fun b' out => b' = b ∧ out = vs))
    (hBigCntRun : ∀ vs, Wasm.TerminatesWith {} n bigCntIdx b (.i32 (UInt32.ofNat wCnt.value) :: vs)
      (fun b' out => b' = b ∧ out = .i32 (UInt32.ofNat limbCnt) :: vs))
    (hCntLe1 : limbCnt ≤ 1)
    (hLowRun : ∀ vs, Wasm.TerminatesWith {} n lowIdx b (.i32 (UInt32.ofNat wCnt.value) :: vs)
      (fun b' out => b' = b ∧ out = .i32 (UInt32.ofNat cnt) :: vs))
    (hHighRun : ∀ vs, Wasm.TerminatesWith {} n highIdx b (.i32 (UInt32.ofNat wCnt.value) :: vs)
      (fun b' out => b' = b ∧ out = .i32 0 :: vs))
    (hDecCntStep : (((1 : UInt32) &&& UInt32.ofNat wCnt.value = 1 ∨ UInt32.ofNat wCnt.value = 0) ∧
        bCount = b) ∨
      ((1 : UInt32) &&& UInt32.ofNat wCnt.value ≠ 1 ∧ UInt32.ofNat wCnt.value ≠ 0 ∧
        Wasm.TerminatesWith {} n decIdx b [.i32 1, .i32 (UInt32.ofNat wCnt.value)]
          (fun st' vs => st' = bCount ∧ vs = [])))
    (hEncAdapt : FirTalos.function sm ResidentString.encodeCodePointFunction = .ok gEnc)
    (hEncFound : n.funcs[encIdx]? = some gEnc)
    (hLenAdapt : FirTalos.function sm ResidentString.byteLengthFunction = .ok gLen)
    (hLenFound : n.funcs[lenIdx]? = some gLen)
    (hScaledAdapt : FirTalos.function sm ResidentString.scaledCountFunction = .ok gScaled)
    (hScaledFound : n.funcs[scaledIdx]? = some gScaled)
    (hCapAdapt : FirTalos.function sm ResidentString.capacityFunction = .ok gCap)
    (hCapFound : n.funcs[capIdx]? = some gCap)
    (hStrB : StringHeaderAt b.mem wStr s hdr)
    (hStr : StringHeaderAt bCount.mem wStr s hdr)
    (hTotalLt : s.utf8ByteSize + cnt * (wasmEncodeChar c).1 < UInt32.size)
    (hOverCap : ResidentContainerLayout.maxContainerBytes <
      s.utf8ByteSize + cnt * (wasmEncodeChar c).1) :
    ∃ N, ∀ fuel ≥ N,
      Wasm.run fuel n idx b
        ([.i32 (UInt32.ofNat wCnt.value), .i32 c.val, .i32 (UInt32.ofNat wStr.value)] ++ tail) {} =
        .Trap (FirTalos.Concrete.ResidentAllocator.setFrontierStore bCount g
          ResidentAllocator.oomFrontierMark) "unreachable" := by
  have hBody := pushn_adapted_body hValStrCall hBigValCall hBigCntCall hLowCall hHighCall
    hDecCall hOomCall hEncCall hLenCall hScaledCall hCapCall hFillCall hAllocCapCall hCopyCall hAdapt
  have hSig := FirTalos.Correctness.function_preserves_signature hAdapt
  have hNP : gf.numParams = 3 := by simp [Wasm.Function.numParams, hSig.1, ResidentString.pushnFunction]
  have hLoc : gf.locals = List.replicate 20 .i32 := by rw [hSig.2.1]; rfl
  have hPagesB : 0 < b.mem.pages := by
    have hP := hStrB.inPages
    have hB := hStrB.live.base
    unfold heapBase wasmPageBytes at *
    omega
  have hWRange : (wasmEncodeChar c).1 = 1 ∨ (wasmEncodeChar c).1 = 2 ∨
      (wasmEncodeChar c).1 = 3 ∨ (wasmEncodeChar c).1 = 4 := by
    unfold wasmEncodeChar; dsimp only; split <;> [exact .inl rfl; split <;> [exact .inr (.inl rfl);
      split <;> [exact .inr (.inr (.inl rfl)); exact .inr (.inr (.inr rfl))]]]
  have hWBounds : 1 ≤ (wasmEncodeChar c).1 ∧ (wasmEncodeChar c).1 ≤ 4 := by
    rcases hWRange with h | h | h | h <;> omega
  have hCntLt : cnt < UInt32.size := by
    have hTotal := hTotalLt
    rcases hWRange with h | h | h | h <;> rw [h] at hTotal <;> omega
  have hCntPos : 0 < cnt := by
    by_contra hNotPos
    have hCntZero : cnt = 0 := by omega
    have hShort : s.utf8ByteSize ≤ ResidentContainerLayout.maxContainerBytes := by
      simpa [FirTalos.Binary.StringTailGrowth.maxImmediatePayload_eq_maxContainerBytes] using hStrB.short
    rw [hCntZero] at hOverCap
    omega
  have hNotGt1 : ¬ ((1 : UInt32) < UInt32.ofNat limbCnt) := by
    change ¬ (1 : UInt32).toNat < (UInt32.ofNat limbCnt).toNat
    rw [show (1 : UInt32).toNat = 1 by decide,
      UInt32.toNat_ofNat_of_lt' (by unfold UInt32.size; omega)]
    omega
  have hCntNe0 : UInt32.ofNat cnt ≠ 0 := by
    intro h0
    have h := congrArg UInt32.toNat h0
    rw [UInt32.toNat_ofNat_of_lt' hCntLt, show (0 : UInt32).toNat = 0 from rfl] at h
    omega
  set tot := s.utf8ByteSize + cnt * (wasmEncodeChar c).1
  have hTotLt : tot < UInt32.size := by simpa [tot] using hTotalLt
  have hScaledFit : cnt * (wasmEncodeChar c).1 < UInt32.size := by
    change s.utf8ByteSize + cnt * (wasmEncodeChar c).1 < UInt32.size at hTotalLt
    omega
  have hTotalOver : ResidentContainerLayout.maxContainerBytes < tot := by
    simpa [tot] using hOverCap
  have hMaxLt : ResidentContainerLayout.maxContainerBytes < UInt32.size := by
    unfold ResidentContainerLayout.maxContainerBytes UInt32.size
    omega
  have hOomTotal : UInt32.ofNat ResidentContainerLayout.maxContainerBytes < UInt32.ofNat tot :=
    FirTalos.Binary.StringTailGrowth.uint32_ofNat_lt_of_lt hMaxLt hTotLt hTotalOver
  have hAddTot : UInt32.ofNat (cnt * (wasmEncodeChar c).1) + UInt32.ofNat s.utf8ByteSize =
      UInt32.ofNat tot := by
    apply UInt32.toNat_inj.mp
    have hLenLt : s.utf8ByteSize < UInt32.size := by
      change s.utf8ByteSize + cnt * (wasmEncodeChar c).1 < UInt32.size at hTotLt
      omega
    have hMulLt : cnt * (wasmEncodeChar c).1 < UInt32.size := by
      change s.utf8ByteSize + cnt * (wasmEncodeChar c).1 < UInt32.size at hTotLt
      omega
    rw [UInt32.toNat_add, UInt32.toNat_ofNat_of_lt' hMulLt,
      UInt32.toNat_ofNat_of_lt' hLenLt, UInt32.toNat_ofNat_of_lt' hTotLt]
    have hSum : cnt * (wasmEncodeChar c).1 + s.utf8ByteSize = tot := by
      simp [tot, Nat.add_comm]
    rw [hSum, Nat.mod_eq_of_lt hTotLt]
  have hNoOv : ¬ (UInt32.ofNat tot < UInt32.ofNat s.utf8ByteSize) := by
    change ¬ (UInt32.ofNat tot).toNat < (UInt32.ofNat s.utf8ByteSize).toNat
    have hLenLt : s.utf8ByteSize < UInt32.size := by
      change s.utf8ByteSize + cnt * (wasmEncodeChar c).1 < UInt32.size at hTotLt
      omega
    rw [UInt32.toNat_ofNat_of_lt' hTotLt, UInt32.toNat_ofNat_of_lt' hLenLt]
    intro h
    change s.utf8ByteSize + cnt * (wasmEncodeChar c).1 < s.utf8ByteSize at h
    have hExtra := Nat.mul_pos hCntPos hWBounds.1
    omega
  have hWlt : wStr.value < UInt32.size := by simpa [wordModulus, UInt32.size] using wStr.isLt
  have hWnat : (UInt32.ofNat wStr.value).toNat = wStr.value := UInt32.toNat_ofNat_of_lt' hWlt
  set cap1 := min (hdr.allocationBytes.toNat - headerBytes) ResidentContainerLayout.maxContainerBytes
  have hCapLt : cap1 < tot := lt_of_le_of_lt (Nat.min_le_right _ _) hTotalOver
  have hCapLtU : UInt32.ofNat cap1 < UInt32.ofNat tot := by
    have hCapLtU32 : cap1 < UInt32.size := lt_of_le_of_lt (Nat.min_le_right _ _) hMaxLt
    exact FirTalos.Binary.StringTailGrowth.uint32_ofNat_lt_of_lt hCapLtU32 hTotLt hCapLt
  have hAllocGe : headerBytes + s.utf8ByteSize ≤ hdr.allocationBytes.toNat :=
    Nat.le_trans (by simp [align8]; omega) hStr.allocGe
  have hAllocLt : hdr.allocationBytes.toNat < UInt32.size := hdr.allocationBytes.toNat_lt
  have hAllocAtLeastHeader : headerBytes ≤ hdr.allocationBytes.toNat := by
    exact Nat.le_trans (Nat.le_add_right _ _) hAllocGe
  have hFlagsEndHeader : headerFlagsOffset + 4 ≤ headerBytes := by decide
  have hRefEndHeader : headerRefCountOffset + 4 ≤ headerBytes := by decide
  have hFlagsEndLe : headerFlagsOffset + 4 ≤ hdr.allocationBytes.toNat :=
    Nat.le_trans hFlagsEndHeader hAllocAtLeastHeader
  have hRefEndLe : headerRefCountOffset + 4 ≤ hdr.allocationBytes.toNat :=
    Nat.le_trans hRefEndHeader hAllocAtLeastHeader
  have hStrPages := hStr.inPages
  unfold wasmPageBytes at hStrPages
  have hInFl : ¬ ((UInt32.ofNat wStr.value).toNat +
      (UInt32.ofNat headerFlagsOffset).toNat + 4 > bCount.mem.pages * 65536) := by
    have hEnd := hFlagsEndLe
    rw [hWnat, show (UInt32.ofNat headerFlagsOffset).toNat = 4 by decide]
    have hBase := hStrPages
    rw [hWnat] at hBase
    unfold headerFlagsOffset at hEnd
    omega
  have hInRc : ¬ ((UInt32.ofNat wStr.value).toNat +
      (UInt32.ofNat headerRefCountOffset).toNat + 4 > bCount.mem.pages * 65536) := by
    have hEnd := hRefEndLe
    rw [hWnat, show (UInt32.ofNat headerRefCountOffset).toNat = 8 by decide]
    have hBase := hStrPages
    rw [hWnat] at hBase
    unfold headerRefCountOffset at hEnd
    omega
  have hRdFl : bCount.mem.read32 (UInt32.ofNat wStr.value + UInt32.ofNat headerFlagsOffset) = hdr.flags :=
    hStr.headerAt.word 1 hdr.flags rfl
  have hRdRc : bCount.mem.read32 (UInt32.ofNat wStr.value + UInt32.ofNat headerRefCountOffset) = hdr.refCount :=
    hStr.headerAt.word 2 hdr.refCount rfl
  set effExcl : Bool := decide (hdr.flags = liveFlag ∧ hdr.refCount = 1)
  set bOom := FirTalos.Concrete.ResidentAllocator.setFrontierStore bCount g
    ResidentAllocator.oomFrontierMark
  have hOomTrap := oomTrap_traps hClosed hOomAdapt hOomFound hGlobal (args := [])
  have hGrowthTail : Wasm.wp n
      (FirTalos.Binary.StringTailGrowth.selectGrowthCapacityProg 18 16 15 17 oomIdx ++
        [.localGet 15, .localGet 17, .call allocCapIdx, .localSet 20,
         .localGet 20, .const (UInt32.ofNat headerBytes), .add,
         .localGet 0, .const (UInt32.ofNat headerBytes), .add, .localGet 13, .call copyIdx,
         .localGet 20, .const (UInt32.ofNat headerBytes), .add,
         .localGet 13, .add,
         .localGet 6, .localGet 7, .localGet 8, .localGet 9, .localGet 10, .localGet 21,
         .call fillIdx] ++ checkedDecProg 12 decIdx ++ [.localGet 20] ++
         FirTalos.Concrete.ResidentNat.retypeRawObjectResultProgram 3 4 5 ++
         FirTalos.functionTerminal sm ResidentString.pushnFunction)
      (fun result => result = .Trap bOom "unreachable")
      bCount
      { params := [.i32 (UInt32.ofNat wStr.value), .i32 c.val, .i32 (UInt32.ofNat wCnt.value)],
        locals := [.i32 0, .i32 (b.mem.read32 0), .i32 0,
          .i32 (UInt32.ofNat (wasmEncodeChar c).1), .i32 (wasmEncodeChar c).2.1.toUInt32,
          .i32 (wasmEncodeChar c).2.2.1.toUInt32,
          .i32 (wasmEncodeChar c).2.2.2.1.toUInt32,
          .i32 (wasmEncodeChar c).2.2.2.2.toUInt32,
          .i32 (UInt32.ofNat wStr.value), .i32 (UInt32.ofNat wStr.value),
          .i32 (UInt32.ofNat s.utf8ByteSize), .i32 (UInt32.ofNat (cnt * (wasmEncodeChar c).1)),
          .i32 (UInt32.ofNat tot), .i32 (UInt32.ofNat cap1),
          .i32 0, .i32 (if effExcl = true then 1 else 0), .i32 0, .i32 0,
          .i32 (UInt32.ofNat cnt), .i32 0], values := [] } {} := by
    have hGetTotal :
        ({ params := [.i32 (UInt32.ofNat wStr.value), .i32 c.val, .i32 (UInt32.ofNat wCnt.value)],
           locals := [.i32 0, .i32 (b.mem.read32 0), .i32 0,
             .i32 (UInt32.ofNat (wasmEncodeChar c).1), .i32 (wasmEncodeChar c).2.1.toUInt32,
             .i32 (wasmEncodeChar c).2.2.1.toUInt32,
             .i32 (wasmEncodeChar c).2.2.2.1.toUInt32,
             .i32 (wasmEncodeChar c).2.2.2.2.toUInt32,
             .i32 (UInt32.ofNat wStr.value), .i32 (UInt32.ofNat wStr.value),
             .i32 (UInt32.ofNat s.utf8ByteSize), .i32 (UInt32.ofNat (cnt * (wasmEncodeChar c).1)),
             .i32 (UInt32.ofNat tot), .i32 (UInt32.ofNat cap1),
             .i32 0, .i32 (if effExcl = true then 1 else 0), .i32 0, .i32 0,
             .i32 (UInt32.ofNat cnt), .i32 0], values := [] } : Wasm.Locals).get 15 =
          some (.i32 (UInt32.ofNat tot)) := by rfl
    exact FirTalos.Binary.StringTailGrowth.wp_selectGrowthCapacity_oversize
      hOomTotal hGetTotal hOomTrap rfl
  refine run_trap_of_wp_closed hClosed hFound ?_
  rw [hBody]
  have hInitEq : gf.toLocals
      ((([Wasm.Value.i32 (UInt32.ofNat wCnt.value), .i32 c.val,
        .i32 (UInt32.ofNat wStr.value)] ++ tail) : List Wasm.Value).take gf.numParams).reverse =
      { params := [.i32 (UInt32.ofNat wStr.value), .i32 c.val, .i32 (UInt32.ofNat wCnt.value)],
        locals := List.replicate 20 (.i32 0), values := [] } := by
    simp [Wasm.Function.toLocals, hNP, hLoc, Wasm.ValueType.zero]
  rw [hInitEq]
  simp only [List.append_assoc, List.replicate]
  simp only [List.cons_append, Wasm.wp_localGet_cons, Wasm.Locals.get, List.length_cons,
    List.length_nil, List.getElem?_cons_zero]
  refine Wasm.wp_call_tw (hValStrRun []) ?_; rintro st' _ ⟨rfl, rfl⟩
  refine wp_captureOwnedObject (objIdx := 0) (savedIdx := 4) (addrIdx := 11) (tobjIdx := 12)
    (val := UInt32.ofNat wStr.value) hPagesB rfl rfl rfl rfl rfl rfl ?_
  simp only [Wasm.wp_localGet_cons, Wasm.Locals.get, List.length_cons, List.length_nil,
    List.getElem?_cons_succ, List.getElem?_cons_zero]
  refine Wasm.wp_call_tw (hBigValRun []) ?_; rintro st' _ ⟨rfl, rfl⟩
  simp only [Wasm.wp_const_cons, Wasm.wp_localGet_cons, Wasm.Locals.get, List.length_cons,
    List.length_nil, List.getElem?_cons_succ, List.getElem?_cons_zero]
  refine Wasm.wp_call_tw (hBigCntRun [.i32 1]) ?_; rintro st' _ ⟨rfl, rfl⟩
  simp only [Wasm.wp_ltU_cons, ite_eq_right hNotGt1]
  apply Wasm.wp_iff_cons rfl; rw [ite_eq_right (by decide)]
  simp only [Wasm.wp_nil, List.take_zero, List.drop_zero, List.nil_append,
    Wasm.wp_localGet_cons, Wasm.Locals.get, List.length_cons, List.length_nil,
    List.getElem?_cons_succ, List.getElem?_cons_zero]
  refine Wasm.wp_call_tw (hLowRun []) ?_; rintro st' _ ⟨rfl, rfl⟩
  simp only [Wasm.wp_localSet_cons, Wasm.wp_localGet_cons, Wasm.Locals.set?, Wasm.Locals.get,
    List.length_cons, List.length_nil, Nat.reduceAdd, Nat.reduceSub, Nat.reduceLT, ↓reduceIte,
    List.set_cons_zero, List.set_cons_succ, List.getElem?_cons_succ, List.getElem?_cons_zero]
  refine Wasm.wp_call_tw (hHighRun []) ?_; rintro st' _ ⟨rfl, rfl⟩
  simp only [Wasm.wp_localSet_cons, Wasm.Locals.set?, List.length_cons, List.length_nil,
    Nat.reduceAdd, Nat.reduceSub, Nat.reduceLT, ↓reduceIte, List.set_cons_zero, List.set_cons_succ]
  refine wp_checkedDec (valIdx := 2) (decIdx := decIdx) (val := UInt32.ofNat wCnt.value)
      (st' := bCount) rfl hDecCntStep ?_
  simp only [Wasm.wp_localGet_cons, Wasm.Locals.get, List.length_cons, List.length_nil,
    Nat.reduceAdd, Nat.reduceSub, Nat.reduceLT, ↓reduceIte,
    List.getElem?_cons_zero, List.getElem?_cons_succ]
  apply Wasm.wp_iff_cons rfl; rw [ite_eq_right (by decide)]
  simp only [Wasm.wp_nil, List.take_zero, List.drop_zero, List.nil_append,
    Wasm.wp_localGet_cons, Wasm.wp_const_cons, Wasm.wp_eq_cons, Wasm.Locals.get,
    List.length_cons, List.length_nil, Nat.reduceAdd, Nat.reduceSub, Nat.reduceLT, ↓reduceIte,
    List.getElem?_cons_zero, List.getElem?_cons_succ, ite_eq_right hCntNe0]
  apply Wasm.wp_iff_cons rfl; rw [ite_eq_right (by decide)]
  simp only [Wasm.wp_nil, List.take_zero, List.drop_zero, List.nil_append,
    Wasm.wp_localGet_cons, Wasm.Locals.get, List.length_cons, List.length_nil,
    List.getElem?_cons_succ, List.getElem?_cons_zero]
  refine Wasm.wp_call_tw (encodeCodePoint_runs hClosed hEncAdapt hEncFound (c := c) (tail := [])) ?_
  rintro st' _ ⟨hEq, rfl⟩; subst st'
  simp only [Wasm.wp_localSet_cons, Wasm.wp_localGet_cons, Wasm.Locals.set?, Wasm.Locals.get,
    List.length_cons, List.length_nil, Nat.reduceAdd, Nat.reduceSub, Nat.reduceLT, ↓reduceIte,
    List.set_cons_zero, List.set_cons_succ, List.getElem?_cons_zero]
  refine Wasm.wp_call_tw (byteLength_runs hClosed hLenAdapt hLenFound ⟨hdr, hStr⟩ (tail := [])) ?_
  rintro st' _ ⟨hEq, rfl⟩; subst st'
  simp only [Wasm.wp_localSet_cons, Wasm.wp_localGet_cons, Wasm.Locals.set?, Wasm.Locals.get,
    List.length_cons, List.length_nil, Nat.reduceAdd, Nat.reduceSub, Nat.reduceLT, ↓reduceIte,
    List.set_cons_zero, List.set_cons_succ, List.getElem?_cons_zero, List.getElem?_cons_succ]
  refine Wasm.wp_call_tw (scaledCount_runs hClosed hOomCall hScaledAdapt hScaledFound hWRange
    hScaledFit (tail := [])) ?_
  rintro st' _ ⟨hEq, rfl⟩; subst st'
  simp only [Wasm.wp_localSet_cons, Wasm.wp_localGet_cons, Wasm.wp_add_cons, Wasm.wp_ltU_cons,
    Wasm.Locals.set?, Wasm.Locals.get, List.length_cons, List.length_nil,
    Nat.reduceAdd, Nat.reduceSub, Nat.reduceLT, ↓reduceIte,
    List.set_cons_zero, List.set_cons_succ, List.getElem?_cons_zero, List.getElem?_cons_succ,
    hAddTot, ite_eq_right hNoOv]
  apply Wasm.wp_iff_cons rfl; rw [ite_eq_right (by decide)]
  simp only [Wasm.wp_nil, List.take_zero, List.drop_zero, List.nil_append,
    Wasm.wp_localGet_cons, Wasm.Locals.get, List.length_cons, List.length_nil,
    List.getElem?_cons_zero]
  refine Wasm.wp_call_tw (capacity_runs hClosed hCapAdapt hCapFound hStr (tail := [])) ?_
  rintro st' _ ⟨hEq, rfl⟩; subst st'
  simp only [Wasm.wp_localSet_cons, Wasm.Locals.set?, List.length_cons, List.length_nil,
    Nat.reduceAdd, Nat.reduceSub, Nat.reduceLT, ↓reduceIte,
    List.set_cons_zero, List.set_cons_succ, selectExclusiveAndReusableProg, List.cons_append,
    Wasm.wp_const_cons, Wasm.wp_localGet_cons, Wasm.wp_load32_cons,
    ite_eq_right hInFl, hRdFl, Wasm.wp_eq_cons, Wasm.Locals.get,
    List.getElem?_cons_zero, List.getElem?_cons_succ]
  apply Wasm.wp_iff_cons rfl
  by_cases hFl : hdr.flags = liveFlag
  · rw [ite_eq_left hFl, ite_eq_left (by decide)]
    simp only [Wasm.wp_localGet_cons, Wasm.wp_load32_cons, ite_eq_right hInRc, hRdRc,
      Wasm.wp_const_cons, Wasm.wp_eq_cons, Wasm.Locals.get, List.length_cons, List.length_nil,
      Nat.reduceAdd, Nat.reduceLT, ↓reduceIte, List.getElem?_cons_zero,
      List.getElem?_cons_succ]
    apply Wasm.wp_iff_cons rfl
    by_cases hRc : hdr.refCount = 1
    · rw [ite_eq_left hRc, ite_eq_left (by decide)]
      simp only [Wasm.wp_const_cons, Wasm.wp_localSet_cons, Wasm.wp_nil, Wasm.Locals.set?,
        List.length_cons, List.length_nil, Nat.reduceAdd, Nat.reduceSub, Nat.reduceLT, ↓reduceIte,
        List.set_cons_zero, List.set_cons_succ, List.take_zero, List.drop_zero, List.nil_append,
        Wasm.wp_const_cons, Wasm.wp_localSet_cons, Wasm.wp_localGet_cons, Wasm.Locals.get,
        Wasm.Locals.set?, List.getElem?_cons_zero, List.getElem?_cons_succ]
      have hE1 : effExcl = true := decide_eq_true ⟨hFl, hRc⟩
      apply Wasm.wp_iff_cons rfl
      rw [ite_eq_left (by decide)]
      simp only [Wasm.wp_localGet_cons, Wasm.wp_ltU_cons, Wasm.Locals.get,
        List.length_cons, List.length_nil, Nat.reduceAdd, Nat.reduceSub, Nat.reduceLT, ↓reduceIte,
        List.getElem?_cons_zero, List.getElem?_cons_succ]
      apply Wasm.wp_iff_cons rfl
      rw [ite_eq_left hCapLtU]
      simp only [Wasm.wp_nil, List.take_zero, List.drop_zero, List.nil_append,
        Wasm.wp_localGet_cons, Wasm.Locals.get, List.length_cons, List.length_nil,
        List.getElem?_cons_zero, List.getElem?_cons_succ]
      rw [ite_eq_left (by decide)]
      simp only [Wasm.wp_nil, List.take_zero, List.drop_zero, List.nil_append,
        Wasm.wp_localGet_cons, Wasm.Locals.get, List.length_cons, List.length_nil,
        List.getElem?_cons_zero, List.getElem?_cons_succ]
      apply Wasm.wp_iff_cons rfl
      rw [ite_eq_right (by decide)]
      simp only [Wasm.wp_nil, List.take_zero, List.drop_zero, List.nil_append]
      simpa [List.append_assoc, hE1] using hGrowthTail
    · have hE0 : effExcl = false := by simp [effExcl, hFl, hRc]
      rw [ite_eq_right hRc, ite_eq_right (by decide)]
      simp only [Wasm.wp_nil, List.take_zero, List.drop_zero, List.nil_append,
        Wasm.wp_const_cons, Wasm.wp_localSet_cons, Wasm.Locals.set?, List.length_cons,
        List.length_nil, Nat.reduceAdd, Nat.reduceSub, Nat.reduceLT, ↓reduceIte,
        List.set_cons_zero, List.set_cons_succ, Wasm.wp_localGet_cons, Wasm.Locals.get,
        List.getElem?_cons_zero, List.getElem?_cons_succ]
      apply Wasm.wp_iff_cons rfl
      rw [ite_eq_right (by decide)]
      simp only [Wasm.wp_nil, List.take_zero, List.drop_zero, List.nil_append,
        Wasm.wp_localGet_cons, Wasm.Locals.get, List.length_cons, List.length_nil,
        List.getElem?_cons_zero, List.getElem?_cons_succ]
      apply Wasm.wp_iff_cons rfl
      rw [ite_eq_right (by decide)]
      simp only [Wasm.wp_nil, List.take_zero, List.drop_zero, List.nil_append]
      simpa [List.append_assoc, hE0] using hGrowthTail
  · have hE0 : effExcl = false := by simp [effExcl, hFl]
    rw [ite_eq_right hFl, ite_eq_right (by decide)]
    simp only [Wasm.wp_nil, List.take_zero, List.drop_zero, List.nil_append,
      Wasm.wp_const_cons, Wasm.wp_localSet_cons, Wasm.Locals.set?, List.length_cons,
      List.length_nil, Nat.reduceAdd, Nat.reduceSub, Nat.reduceLT, ↓reduceIte,
      List.set_cons_zero, List.set_cons_succ, Wasm.wp_localGet_cons, Wasm.Locals.get,
      List.getElem?_cons_zero, List.getElem?_cons_succ]
    apply Wasm.wp_iff_cons rfl
    rw [ite_eq_right (by decide)]
    simp only [Wasm.wp_nil, List.take_zero, List.drop_zero, List.nil_append,
      Wasm.wp_localGet_cons, Wasm.Locals.get, List.length_cons, List.length_nil,
      List.getElem?_cons_zero, List.getElem?_cons_succ]
    apply Wasm.wp_iff_cons rfl
    rw [ite_eq_right (by decide)]
    simp only [Wasm.wp_nil, List.take_zero, List.drop_zero, List.nil_append]
    simpa [List.append_assoc, hE0] using hGrowthTail

/-- `ResidentString.pushnFunction` (`String.Internal.pushn`) exclusive in-place reuse path:
when `source` is exclusively owned (`flags = liveFlag ∧ rc = 1`) and `len + cnt * w ≤ cap`,
releases `count` (`b → b1`), fills `cnt` copies of `wasmEncodeChar c` via `fillCodePointMem`
at `wStr + 32 + len`, updates `headerAux1Offset := len + cnt * w`, and returns `wStr`. -/
theorem pushn_reuse_runs {sm : Fir.Wasm.Module} {n : Wasm.Module}
    {idx valStrIdx bigValIdx bigCntIdx lowIdx highIdx decIdx oomIdx encIdx lenIdx
      scaledIdx capIdx fillIdx allocCapIdx copyIdx : Nat}
    {gf gEnc gLen gScaled gCap gFill : Wasm.Function}
    {b b1 : Wasm.Store Unit} {wStr wCnt : Word32}
    {s : String} {hdr : Header} {c : Char} {cnt limbCnt : Nat} {tail : List Wasm.Value}
    (hClosed : n.imports = [])
    (hValStrCall : FirTalos.callIndex? sm (.declaration ResidentString.validateName) = some valStrIdx)
    (hBigValCall : FirTalos.callIndex? sm (.declaration ResidentBigNumeric.validateNaturalName) = some bigValIdx)
    (hBigCntCall : FirTalos.callIndex? sm (.declaration ResidentBigNumeric.naturalCountName) = some bigCntIdx)
    (hLowCall : FirTalos.callIndex? sm (.declaration ResidentNumeric.naturalLowName) = some lowIdx)
    (hHighCall : FirTalos.callIndex? sm (.declaration ResidentNumeric.naturalHighName) = some highIdx)
    (hDecCall : FirTalos.callIndex? sm (.declaration ResidentRelease.decrementOnceName) = some decIdx)
    (hOomCall : FirTalos.callIndex? sm (.declaration ResidentAllocator.oomTrapName) = some oomIdx)
    (hEncCall : FirTalos.callIndex? sm (.declaration ResidentString.encodeCodePointName) = some encIdx)
    (hLenCall : FirTalos.callIndex? sm (.declaration ResidentString.byteLengthName) = some lenIdx)
    (hScaledCall : FirTalos.callIndex? sm (.declaration ResidentString.scaledCountName) = some scaledIdx)
    (hCapCall : FirTalos.callIndex? sm (.declaration ResidentString.capacityName) = some capIdx)
    (hFillCall : FirTalos.callIndex? sm (.declaration ResidentString.fillCodePointName) = some fillIdx)
    (hAllocCapCall : FirTalos.callIndex? sm (.declaration ResidentString.allocateCapacityName) = some allocCapIdx)
    (hCopyCall : FirTalos.callIndex? sm (.declaration ResidentString.copyBytesName) = some copyIdx)
    (hAdapt : FirTalos.function sm ResidentString.pushnFunction = .ok gf)
    (hFound : n.funcs[idx]? = some gf)
    (hValStrRun : ∀ vs, Wasm.TerminatesWith {} n valStrIdx b (.i32 (UInt32.ofNat wStr.value) :: vs)
      (fun b' out => b' = b ∧ out = vs))
    (hBigValRun : ∀ vs, Wasm.TerminatesWith {} n bigValIdx b (.i32 (UInt32.ofNat wCnt.value) :: vs)
      (fun b' out => b' = b ∧ out = vs))
    (hBigCntRun : ∀ vs, Wasm.TerminatesWith {} n bigCntIdx b (.i32 (UInt32.ofNat wCnt.value) :: vs)
      (fun b' out => b' = b ∧ out = .i32 (UInt32.ofNat limbCnt) :: vs))
    (hCntLe1 : limbCnt ≤ 1)
    (hCntPos : 0 < cnt) (hCntLt : cnt < UInt32.size)
    (hLowRun : ∀ vs, Wasm.TerminatesWith {} n lowIdx b (.i32 (UInt32.ofNat wCnt.value) :: vs)
      (fun b' out => b' = b ∧ out = .i32 (UInt32.ofNat cnt) :: vs))
    (hHighRun : ∀ vs, Wasm.TerminatesWith {} n highIdx b (.i32 (UInt32.ofNat wCnt.value) :: vs)
      (fun b' out => b' = b ∧ out = .i32 0 :: vs))
    (hDecCntStep : (((1 : UInt32) &&& UInt32.ofNat wCnt.value = 1 ∨ UInt32.ofNat wCnt.value = 0) ∧ b1 = b) ∨
      ((1 : UInt32) &&& UInt32.ofNat wCnt.value ≠ 1 ∧ UInt32.ofNat wCnt.value ≠ 0 ∧
        Wasm.TerminatesWith {} n decIdx b [.i32 1, .i32 (UInt32.ofNat wCnt.value)]
          (fun st' vs => st' = b1 ∧ vs = [])))
    (hEncAdapt : FirTalos.function sm ResidentString.encodeCodePointFunction = .ok gEnc)
    (hEncFound : n.funcs[encIdx]? = some gEnc)
    (hLenAdapt : FirTalos.function sm ResidentString.byteLengthFunction = .ok gLen)
    (hLenFound : n.funcs[lenIdx]? = some gLen)
    (hScaledAdapt : FirTalos.function sm ResidentString.scaledCountFunction = .ok gScaled)
    (hScaledFound : n.funcs[scaledIdx]? = some gScaled)
    (hCapAdapt : FirTalos.function sm ResidentString.capacityFunction = .ok gCap)
    (hCapFound : n.funcs[capIdx]? = some gCap)
    (hFillAdapt : FirTalos.function sm ResidentString.fillCodePointFunction = .ok gFill)
    (hFillFound : n.funcs[fillIdx]? = some gFill)
    (hStrB : StringHeaderAt b.mem wStr s hdr)
    (hStr : StringHeaderAt b1.mem wStr s hdr)
    (hExclFlags : hdr.flags = liveFlag)
    (hExclRc : hdr.refCount = 1)
    (hCapEnough : s.utf8ByteSize + cnt * (wasmEncodeChar c).1 ≤
      min (hdr.allocationBytes.toNat - headerBytes) ResidentContainerLayout.maxContainerBytes) :
    let enc := wasmEncodeChar c
    let dst := UInt32.ofNat wStr.value + UInt32.ofNat headerBytes + UInt32.ofNat s.utf8ByteSize
    let m1 := fillCodePointMem b1.mem dst enc.1 enc.2.1 enc.2.2.1 enc.2.2.2.1 enc.2.2.2.2 cnt
    let m2 := m1.write32 (UInt32.ofNat wStr.value + UInt32.ofNat headerAux1Offset)
      (UInt32.ofNat (s.utf8ByteSize + cnt * enc.1))
    Wasm.TerminatesWith {} n idx b
      ([.i32 (UInt32.ofNat wCnt.value), .i32 c.val, .i32 (UInt32.ofNat wStr.value)] ++ tail)
      (fun b' out => b' = { b1 with mem := m2 } ∧ out = .i32 (UInt32.ofNat wStr.value) :: tail) := by
  dsimp only
  have hBody := pushn_adapted_body hValStrCall hBigValCall hBigCntCall hLowCall hHighCall
    hDecCall hOomCall hEncCall hLenCall hScaledCall hCapCall hFillCall hAllocCapCall hCopyCall hAdapt
  have hSig := FirTalos.Correctness.function_preserves_signature hAdapt
  have hNP : gf.numParams = 3 := by simp [Wasm.Function.numParams, hSig.1, ResidentString.pushnFunction]
  have hNR : gf.results.length = 1 := by simp [hSig.2.2, ResidentString.pushnFunction]
  have hLoc : gf.locals = List.replicate 20 .i32 := by rw [hSig.2.1]; rfl
  have hU32 : UInt32.size = 4294967296 := rfl
  have hHdr : headerBytes = 32 := rfl
  have hAlg : target.heapAlignment = 8 := rfl
  have hAllocLt : hdr.allocationBytes.toNat < UInt32.size := hdr.allocationBytes.toNat_lt
  have hAS : (UInt32.ofNat wStr.value).toNat + hdr.allocationBytes.toNat ≤ 4294967296 := hStr.inAddrSpace
  have hPagesB : 0 < b.mem.pages := by
    have hP := hStrB.inPages; have hB := hStrB.live.base; unfold heapBase wasmPageBytes at *; omega
  have hWRange : (wasmEncodeChar c).1 = 1 ∨ (wasmEncodeChar c).1 = 2 ∨
      (wasmEncodeChar c).1 = 3 ∨ (wasmEncodeChar c).1 = 4 := by
    unfold wasmEncodeChar; dsimp only; split <;> [exact .inl rfl; split <;> [exact .inr (.inl rfl);
      split <;> [exact .inr (.inr (.inl rfl)); exact .inr (.inr (.inr rfl))]]]
  have hWBounds : 1 ≤ (wasmEncodeChar c).1 ∧ (wasmEncodeChar c).1 ≤ 4 := by
    rcases hWRange with h | h | h | h <;> omega
  have hNotGt1 : ¬ ((1 : UInt32) < UInt32.ofNat limbCnt) := by
    change ¬ (1 : UInt32).toNat < (UInt32.ofNat limbCnt).toNat
    rw [show (1 : UInt32).toNat = 1 by decide, UInt32.toNat_ofNat_of_lt' (by omega)]; omega
  have hCntNe0 : UInt32.ofNat cnt ≠ 0 := by
    intro h0; have := congrArg UInt32.toNat h0
    rw [UInt32.toNat_ofNat_of_lt' hCntLt, show (0 : UInt32).toNat = 0 from rfl] at this; omega
  have hTotLt : s.utf8ByteSize + cnt * (wasmEncodeChar c).1 < UInt32.size := by omega
  have hAddTot : UInt32.ofNat (cnt * (wasmEncodeChar c).1) + UInt32.ofNat s.utf8ByteSize =
      UInt32.ofNat (s.utf8ByteSize + cnt * (wasmEncodeChar c).1) := by
    apply UInt32.toNat_inj.mp
    rw [UInt32.toNat_add, UInt32.toNat_ofNat_of_lt' (by omega), UInt32.toNat_ofNat_of_lt' (by omega),
      UInt32.toNat_ofNat_of_lt' hTotLt, Nat.mod_eq_of_lt (by omega)]; omega
  have hNoOv : ¬ (UInt32.ofNat (s.utf8ByteSize + cnt * (wasmEncodeChar c).1) < UInt32.ofNat s.utf8ByteSize) := by
    change ¬ (UInt32.ofNat _).toNat < (UInt32.ofNat _).toNat
    rw [UInt32.toNat_ofNat_of_lt' hTotLt, UInt32.toNat_ofNat_of_lt' (by omega)]; omega
  have hCapGe : ¬ (UInt32.ofNat (min (hdr.allocationBytes.toNat - headerBytes)
        ResidentContainerLayout.maxContainerBytes) <
      UInt32.ofNat (s.utf8ByteSize + cnt * (wasmEncodeChar c).1)) := by
    change ¬ (UInt32.ofNat _).toNat < (UInt32.ofNat _).toNat
    rw [UInt32.toNat_ofNat_of_lt' (by omega), UInt32.toNat_ofNat_of_lt' hTotLt]; omega
  have hWlt : wStr.value < UInt32.size := by simpa [wordModulus, UInt32.size] using wStr.isLt
  have hWnat : (UInt32.ofNat wStr.value).toNat = wStr.value := UInt32.toNat_ofNat_of_lt' hWlt
  have hAllocGe : headerBytes + s.utf8ByteSize ≤ hdr.allocationBytes.toNat :=
    Nat.le_trans (by simp [align8]; omega) hStr.allocGe
  have hAllocLt : hdr.allocationBytes.toNat < UInt32.size := hdr.allocationBytes.toNat_lt
  have hDstEnd : (UInt32.ofNat wStr.value).toNat + headerBytes +
      s.utf8ByteSize + cnt * (wasmEncodeChar c).1 ≤ UInt32.size := by
    have hAS' := hAS
    have hRoom := hCapEnough
    omega
  have hInFl : ¬ ((UInt32.ofNat wStr.value).toNat + (UInt32.ofNat headerFlagsOffset).toNat + 4 > b1.mem.pages * 65536) := by
    have := hStr.inPages; unfold wasmPageBytes at this
    rw [hWnat, show (UInt32.ofNat headerFlagsOffset).toNat = 4 by decide]; omega
  have hInRc : ¬ ((UInt32.ofNat wStr.value).toNat + (UInt32.ofNat headerRefCountOffset).toNat + 4 > b1.mem.pages * 65536) := by
    have := hStr.inPages; unfold wasmPageBytes at this
    rw [hWnat, show (UInt32.ofNat headerRefCountOffset).toNat = 8 by decide]; omega
  have hRdFl : b1.mem.read32 (UInt32.ofNat wStr.value + UInt32.ofNat headerFlagsOffset) = liveFlag := by
    rw [← hExclFlags]; exact hStr.headerAt.word 1 hdr.flags rfl
  have hRdRc : b1.mem.read32 (UInt32.ofNat wStr.value + UInt32.ofNat headerRefCountOffset) = 1 := by
    rw [← hExclRc]; exact hStr.headerAt.word 2 hdr.refCount rfl
  refine terminatesWith_of_wp_closed hClosed hFound ?_
  rw [hBody]
  have hInitEq : gf.toLocals
      ((([Wasm.Value.i32 (UInt32.ofNat wCnt.value), .i32 c.val, .i32 (UInt32.ofNat wStr.value)] ++ tail) : List Wasm.Value).take gf.numParams).reverse =
      { params := [.i32 (UInt32.ofNat wStr.value), .i32 c.val, .i32 (UInt32.ofNat wCnt.value)],
        locals := List.replicate 20 (.i32 0), values := [] } := by
    simp [Wasm.Function.toLocals, hNP, hLoc, Wasm.ValueType.zero]
  rw [hInitEq]
  simp only [List.append_assoc, List.replicate]
  simp only [List.cons_append, Wasm.wp_localGet_cons, Wasm.Locals.get, List.length_cons,
    List.length_nil, List.getElem?_cons_zero]
  refine Wasm.wp_call_tw (hValStrRun []) ?_; rintro st' _ ⟨hEq, rfl⟩; subst st'
  refine wp_captureOwnedObject (objIdx := 0) (savedIdx := 4) (addrIdx := 11) (tobjIdx := 12)
    (val := UInt32.ofNat wStr.value) hPagesB rfl rfl rfl rfl rfl rfl ?_
  simp only [Wasm.wp_localGet_cons, Wasm.Locals.get, List.length_cons,
    List.length_nil, List.getElem?_cons_succ, List.getElem?_cons_zero]
  refine Wasm.wp_call_tw (hBigValRun []) ?_; rintro st' _ ⟨hEq, rfl⟩; subst st'
  simp only [Wasm.wp_const_cons, Wasm.wp_localGet_cons, Wasm.Locals.get, List.length_cons,
    List.length_nil, List.getElem?_cons_succ, List.getElem?_cons_zero]
  refine Wasm.wp_call_tw (hBigCntRun [.i32 1]) ?_; rintro st' _ ⟨hEq, rfl⟩; subst st'
  simp only [Wasm.wp_ltU_cons, ite_eq_right hNotGt1]
  apply Wasm.wp_iff_cons rfl; rw [ite_eq_right (by decide)]
  simp only [Wasm.wp_nil, List.take_zero, List.drop_zero, List.nil_append,
    Wasm.wp_localGet_cons, Wasm.Locals.get, List.length_cons, List.length_nil,
    List.getElem?_cons_succ, List.getElem?_cons_zero]
  refine Wasm.wp_call_tw (hLowRun []) ?_; rintro st' _ ⟨hEq, rfl⟩; subst st'
  simp only [Wasm.wp_localSet_cons, Wasm.wp_localGet_cons, Wasm.Locals.set?, Wasm.Locals.get,
    List.length_cons, List.length_nil, Nat.reduceAdd, Nat.reduceSub, Nat.reduceLT, ↓reduceIte,
    List.set_cons_zero, List.set_cons_succ, List.getElem?_cons_succ, List.getElem?_cons_zero]
  refine Wasm.wp_call_tw (hHighRun []) ?_; rintro st' _ ⟨hEq, rfl⟩; subst st'
  simp only [Wasm.wp_localSet_cons, Wasm.Locals.set?, List.length_cons, List.length_nil,
    Nat.reduceAdd, Nat.reduceSub, Nat.reduceLT, ↓reduceIte, List.set_cons_zero, List.set_cons_succ]
  refine wp_checkedDec (valIdx := 2) (decIdx := decIdx) (val := UInt32.ofNat wCnt.value) (st' := b1)
    rfl hDecCntStep ?_
  simp only [Wasm.wp_localGet_cons, Wasm.Locals.get, List.length_cons,
    List.length_nil, Nat.reduceAdd, Nat.reduceSub, Nat.reduceLT, ↓reduceIte,
    List.getElem?_cons_zero, List.getElem?_cons_succ]
  apply Wasm.wp_iff_cons rfl; rw [ite_eq_right (by decide)]
  simp only [Wasm.wp_nil, List.take_zero, List.drop_zero, List.nil_append,
    Wasm.wp_localGet_cons, Wasm.wp_const_cons, Wasm.wp_eq_cons, Wasm.Locals.get,
    List.length_cons, List.length_nil, Nat.reduceAdd, Nat.reduceSub, Nat.reduceLT, ↓reduceIte,
    List.getElem?_cons_zero, List.getElem?_cons_succ, ite_eq_right hCntNe0]
  apply Wasm.wp_iff_cons rfl; rw [ite_eq_right (by decide)]
  simp only [Wasm.wp_nil, List.take_zero, List.drop_zero, List.nil_append,
    Wasm.wp_localGet_cons, Wasm.Locals.get, List.length_cons, List.length_nil,
    List.getElem?_cons_succ, List.getElem?_cons_zero]
  refine Wasm.wp_call_tw (encodeCodePoint_runs hClosed hEncAdapt hEncFound (c := c) (tail := [])) ?_
  rintro st' _ ⟨hEq, rfl⟩; subst st'
  simp only [Wasm.wp_localSet_cons, Wasm.wp_localGet_cons, Wasm.Locals.set?, Wasm.Locals.get,
    List.length_cons, List.length_nil, Nat.reduceAdd, Nat.reduceSub, Nat.reduceLT, ↓reduceIte,
    List.set_cons_zero, List.set_cons_succ, List.getElem?_cons_zero]
  refine Wasm.wp_call_tw (byteLength_runs hClosed hLenAdapt hLenFound ⟨hdr, hStr⟩ (tail := [])) ?_
  rintro st' _ ⟨hEq, rfl⟩; subst st'
  simp only [Wasm.wp_localSet_cons, Wasm.wp_localGet_cons, Wasm.Locals.set?, Wasm.Locals.get,
    List.length_cons, List.length_nil, Nat.reduceAdd, Nat.reduceSub, Nat.reduceLT, ↓reduceIte,
    List.set_cons_zero, List.set_cons_succ, List.getElem?_cons_zero, List.getElem?_cons_succ]
  refine Wasm.wp_call_tw (scaledCount_runs hClosed hOomCall hScaledAdapt hScaledFound hWRange (by omega) (tail := [])) ?_
  rintro st' _ ⟨hEq, rfl⟩; subst st'
  simp only [Wasm.wp_localSet_cons, Wasm.wp_localGet_cons, Wasm.wp_add_cons, Wasm.wp_ltU_cons,
    Wasm.Locals.set?, Wasm.Locals.get, List.length_cons, List.length_nil,
    Nat.reduceAdd, Nat.reduceSub, Nat.reduceLT, ↓reduceIte,
    List.set_cons_zero, List.set_cons_succ, List.getElem?_cons_zero, List.getElem?_cons_succ,
    hAddTot, ite_eq_right hNoOv]
  apply Wasm.wp_iff_cons rfl; rw [ite_eq_right (by decide)]
  simp only [Wasm.wp_nil, List.take_zero, List.drop_zero, List.nil_append,
    Wasm.wp_localGet_cons, Wasm.Locals.get, List.length_cons, List.length_nil,
    List.getElem?_cons_zero]
  refine Wasm.wp_call_tw (capacity_runs hClosed hCapAdapt hCapFound hStr (tail := [])) ?_
  rintro st' _ ⟨hEq, rfl⟩; subst st'
  simp only [Wasm.wp_localSet_cons, Wasm.Locals.set?, List.length_cons, List.length_nil,
    Nat.reduceAdd, Nat.reduceSub, Nat.reduceLT, ↓reduceIte, List.set_cons_zero, List.set_cons_succ,
    selectExclusiveAndReusableProg, List.cons_append, Wasm.wp_const_cons, Wasm.wp_localGet_cons,
    Wasm.wp_load32_cons, ite_eq_right hInFl, hRdFl, Wasm.wp_eq_cons, Wasm.Locals.get,
    List.getElem?_cons_zero]
  apply Wasm.wp_iff_cons rfl; rw [ite_eq_left (by decide)]
  simp only [Wasm.wp_localGet_cons, Wasm.wp_load32_cons, ite_eq_right hInRc, hRdRc,
    Wasm.wp_const_cons, Wasm.wp_eq_cons, Wasm.Locals.get, List.length_cons, List.length_nil,
    Nat.reduceAdd, Nat.reduceLT, ↓reduceIte, List.getElem?_cons_zero]
  apply Wasm.wp_iff_cons rfl; rw [ite_eq_left (by decide)]
  simp only [Wasm.wp_const_cons, Wasm.wp_localSet_cons, Wasm.wp_nil, Wasm.Locals.set?,
    List.length_cons, List.length_nil, Nat.reduceAdd, Nat.reduceSub, Nat.reduceLT, ↓reduceIte,
    List.set_cons_zero, List.set_cons_succ, List.take_zero, List.drop_zero, List.nil_append,
    Wasm.wp_localGet_cons, Wasm.Locals.get, List.getElem?_cons_zero, List.getElem?_cons_succ]
  apply Wasm.wp_iff_cons rfl; rw [ite_eq_left (by decide)]
  simp only [Wasm.wp_localGet_cons, Wasm.wp_ltU_cons, Wasm.Locals.get, List.length_cons,
    List.length_nil, Nat.reduceAdd, Nat.reduceSub, Nat.reduceLT, ↓reduceIte,
    List.getElem?_cons_zero, List.getElem?_cons_succ, ite_eq_right hCapGe]
  apply Wasm.wp_iff_cons rfl; rw [ite_eq_right (by decide)]
  simp only [Wasm.wp_const_cons, Wasm.wp_localSet_cons, Wasm.wp_nil, Wasm.Locals.set?,
    List.length_cons, List.length_nil, Nat.reduceAdd, Nat.reduceSub, Nat.reduceLT, ↓reduceIte,
    List.set_cons_zero, List.set_cons_succ, List.take_zero, List.drop_zero, List.nil_append,
    List.getElem?_cons_succ]
  apply Wasm.wp_iff_cons rfl; rw [ite_eq_left (by decide)]
  have hDstEq : UInt32.ofNat s.utf8ByteSize + (UInt32.ofNat headerBytes + UInt32.ofNat wStr.value) =
      UInt32.ofNat wStr.value + UInt32.ofNat headerBytes + UInt32.ofNat s.utf8ByteSize := by
    rw [UInt32.add_comm (UInt32.ofNat headerBytes), UInt32.add_comm (UInt32.ofNat s.utf8ByteSize)]
  have hDstNat : (UInt32.ofNat wStr.value + UInt32.ofNat headerBytes + UInt32.ofNat s.utf8ByteSize).toNat =
      (UInt32.ofNat wStr.value).toNat + headerBytes + s.utf8ByteSize := by
    have hGrowthPos : 0 < cnt * (wasmEncodeChar c).1 := Nat.mul_pos hCntPos hWBounds.1
    have hStartLt : (UInt32.ofNat wStr.value).toNat + headerBytes + s.utf8ByteSize < UInt32.size := by
      omega
    have hBaseLt : (UInt32.ofNat wStr.value).toNat + headerBytes < UInt32.size := by omega
    have hBase : (UInt32.ofNat wStr.value + UInt32.ofNat headerBytes).toNat =
        (UInt32.ofNat wStr.value).toNat + headerBytes := by
      rw [UInt32.toNat_add, show (UInt32.ofNat headerBytes).toNat = headerBytes by decide,
        Nat.mod_eq_of_lt hBaseLt]
    have hSLen : (UInt32.ofNat s.utf8ByteSize).toNat = s.utf8ByteSize :=
      UInt32.toNat_ofNat_of_lt' (by omega)
    rw [UInt32.toNat_add, hBase, hSLen, Nat.mod_eq_of_lt hStartLt]
  simp only [Wasm.wp_localGet_cons, Wasm.wp_const_cons, Wasm.wp_add_cons, Wasm.Locals.get,
    List.length_cons, List.length_nil, Nat.reduceAdd, Nat.reduceSub, Nat.reduceLT, ↓reduceIte,
    List.getElem?_cons_zero, List.getElem?_cons_succ, hDstEq]
  refine Wasm.wp_call_tw (fillCodePoint_runs hClosed hFillAdapt hFillFound hWBounds hCntLt
    (by rw [hDstNat]; have := hStr.inPages; unfold wasmPageBytes at this ⊢; omega)
    (by rw [hDstNat]; exact hDstEnd) (tail := [])) ?_
  rintro st' _ ⟨hEq, rfl⟩; subst st'
  have hInAux1 : ∀ d w0 b0 b1b b2b b3b m, ¬ ((UInt32.ofNat wStr.value).toNat + (UInt32.ofNat headerAux1Offset).toNat + 4 >
      (fillCodePointMem b1.mem d w0 b0 b1b b2b b3b m).pages * 65536) := fun d w0 b0 b1b b2b b3b m => by
    rw [fillCodePointMem_pages]; have := hStr.inPages; unfold wasmPageBytes at this
    rw [hWnat, show (UInt32.ofNat headerAux1Offset).toNat = 20 by decide]; omega
  simp only [Wasm.wp_localGet_cons, Wasm.wp_store32_cons, ite_eq_right (hInAux1 _ _ _ _ _ _ _), Wasm.wp_ret_cons,
    Wasm.Locals.get, List.length_cons, List.length_nil, Nat.reduceAdd, Nat.reduceSub, Nat.reduceLT,
    ↓reduceIte, List.getElem?_cons_zero, List.getElem?_cons_succ,
    FirTalos.Correctness.FunctionBodyPost, hNP, hNR, List.drop_succ_cons, List.drop_zero,
    List.take_succ_cons, List.take_zero, List.cons_append, List.nil_append]
  exact ⟨trivial, trivial⟩

set_option maxRecDepth 4096 in
/-- `ResidentString.pushnFunction` (`String.Internal.pushn`) allocating path. The path
uses the capped shared growth selector, allocates a fresh cleared String block, copies the
old UTF-8 prefix, fills the new code point repetitions, then decrements the owned source.
The postcondition records zero padding at the exact store passed to that decrement. The
standalone helper keeps the exact source/destination disjointness consumed by `copyBytes_runs`
and permits a source interval's exclusive end to equal `UInt32.size`; its allocator premise does not
carry linked live-block evidence needed to derive disjointness. -/
theorem pushn_alloc_runs {sm : Fir.Wasm.Module} {n : Wasm.Module}
    {idx valStrIdx bigValIdx bigCntIdx lowIdx highIdx decIdx oomIdx encIdx lenIdx
      scaledIdx capIdx fillIdx allocCapIdx copyIdx : Nat}
    {gf gEnc gLen gScaled gCap gFill gCopy : Wasm.Function}
    {b bCount bAlloc b1 b2 : Wasm.Store Unit} {wStr wCnt : Word32} {addr : UInt32}
    {s : String} {hdr : Header} {c : Char} {cnt limbCnt : Nat} {tail : List Wasm.Value}
    (hClosed : n.imports = [])
    (hValStrCall : FirTalos.callIndex? sm (.declaration ResidentString.validateName) = some valStrIdx)
    (hBigValCall : FirTalos.callIndex? sm (.declaration ResidentBigNumeric.validateNaturalName) = some bigValIdx)
    (hBigCntCall : FirTalos.callIndex? sm (.declaration ResidentBigNumeric.naturalCountName) = some bigCntIdx)
    (hLowCall : FirTalos.callIndex? sm (.declaration ResidentNumeric.naturalLowName) = some lowIdx)
    (hHighCall : FirTalos.callIndex? sm (.declaration ResidentNumeric.naturalHighName) = some highIdx)
    (hDecCall : FirTalos.callIndex? sm (.declaration ResidentRelease.decrementOnceName) = some decIdx)
    (hOomCall : FirTalos.callIndex? sm (.declaration ResidentAllocator.oomTrapName) = some oomIdx)
    (hEncCall : FirTalos.callIndex? sm (.declaration ResidentString.encodeCodePointName) = some encIdx)
    (hLenCall : FirTalos.callIndex? sm (.declaration ResidentString.byteLengthName) = some lenIdx)
    (hScaledCall : FirTalos.callIndex? sm (.declaration ResidentString.scaledCountName) = some scaledIdx)
    (hCapCall : FirTalos.callIndex? sm (.declaration ResidentString.capacityName) = some capIdx)
    (hFillCall : FirTalos.callIndex? sm (.declaration ResidentString.fillCodePointName) = some fillIdx)
    (hAllocCapCall : FirTalos.callIndex? sm (.declaration ResidentString.allocateCapacityName) = some allocCapIdx)
    (hCopyCall : FirTalos.callIndex? sm (.declaration ResidentString.copyBytesName) = some copyIdx)
    (hAdapt : FirTalos.function sm ResidentString.pushnFunction = .ok gf)
    (hFound : n.funcs[idx]? = some gf)
    (hValStrRun : ∀ vs, Wasm.TerminatesWith {} n valStrIdx b (.i32 (UInt32.ofNat wStr.value) :: vs)
      (fun b' out => b' = b ∧ out = vs))
    (hBigValRun : ∀ vs, Wasm.TerminatesWith {} n bigValIdx b (.i32 (UInt32.ofNat wCnt.value) :: vs)
      (fun b' out => b' = b ∧ out = vs))
    (hBigCntRun : ∀ vs, Wasm.TerminatesWith {} n bigCntIdx b (.i32 (UInt32.ofNat wCnt.value) :: vs)
      (fun b' out => b' = b ∧ out = .i32 (UInt32.ofNat limbCnt) :: vs))
    (hCntLe1 : limbCnt ≤ 1) (hCntPos : 0 < cnt) (hCntLt : cnt < UInt32.size)
    (hLowRun : ∀ vs, Wasm.TerminatesWith {} n lowIdx b (.i32 (UInt32.ofNat wCnt.value) :: vs)
      (fun b' out => b' = b ∧ out = .i32 (UInt32.ofNat cnt) :: vs))
    (hHighRun : ∀ vs, Wasm.TerminatesWith {} n highIdx b (.i32 (UInt32.ofNat wCnt.value) :: vs)
      (fun b' out => b' = b ∧ out = .i32 0 :: vs))
    (hDecCntStep : (((1 : UInt32) &&& UInt32.ofNat wCnt.value = 1 ∨ UInt32.ofNat wCnt.value = 0) ∧ bCount = b) ∨
      ((1 : UInt32) &&& UInt32.ofNat wCnt.value ≠ 1 ∧ UInt32.ofNat wCnt.value ≠ 0 ∧
        Wasm.TerminatesWith {} n decIdx b [.i32 1, .i32 (UInt32.ofNat wCnt.value)]
          (fun st' vs => st' = bCount ∧ vs = [])))
    (hEncAdapt : FirTalos.function sm ResidentString.encodeCodePointFunction = .ok gEnc)
    (hEncFound : n.funcs[encIdx]? = some gEnc)
    (hLenAdapt : FirTalos.function sm ResidentString.byteLengthFunction = .ok gLen)
    (hLenFound : n.funcs[lenIdx]? = some gLen)
    (hScaledAdapt : FirTalos.function sm ResidentString.scaledCountFunction = .ok gScaled)
    (hScaledFound : n.funcs[scaledIdx]? = some gScaled)
    (hCapAdapt : FirTalos.function sm ResidentString.capacityFunction = .ok gCap)
    (hCapFound : n.funcs[capIdx]? = some gCap)
    (hFillAdapt : FirTalos.function sm ResidentString.fillCodePointFunction = .ok gFill)
    (hFillFound : n.funcs[fillIdx]? = some gFill)
    (hCopyAdapt : FirTalos.function sm ResidentString.copyBytesFunction = .ok gCopy)
    (hCopyFound : n.funcs[copyIdx]? = some gCopy)
    (hStrB : StringHeaderAt b.mem wStr s hdr)
    (hStr : StringHeaderAt bCount.mem wStr s hdr)
    (hNotReuse : ¬ (hdr.flags = liveFlag ∧ hdr.refCount = 1 ∧
      s.utf8ByteSize + cnt * (wasmEncodeChar c).1 ≤
        min (hdr.allocationBytes.toNat - headerBytes) ResidentContainerLayout.maxContainerBytes))
    (hDisj : addr.toNat + headerBytes + s.utf8ByteSize ≤
        (UInt32.ofNat wStr.value).toNat + headerBytes ∨
      (UInt32.ofNat wStr.value).toNat + headerBytes + s.utf8ByteSize ≤
        addr.toNat + headerBytes)
    (hTotLe : s.utf8ByteSize + cnt * (wasmEncodeChar c).1 ≤
      ResidentContainerLayout.maxContainerBytes)
    (hAllocRun :
      let tot := s.utf8ByteSize + cnt * (wasmEncodeChar c).1
      let cap1 := min (hdr.allocationBytes.toNat - headerBytes) ResidentContainerLayout.maxContainerBytes
      let rawCap := if hdr.flags = liveFlag ∧ hdr.refCount = 1 then cap1 + tot else 2 * tot
      let newCap := min ResidentContainerLayout.maxContainerBytes rawCap
      Wasm.TerminatesWith {} n allocCapIdx bCount
        [.i32 (UInt32.ofNat newCap), .i32 (UInt32.ofNat tot)]
        (fun st' vs => st' = b1 ∧ vs = [.i32 addr] ∧
          b1 = containerAllocationStore bAlloc addr ObjectKind.string.code stringUtf8Marker
            (UInt32.ofNat tot) 0 (UInt32.ofNat (align8 (headerBytes + newCap)))
            (UInt32.ofNat (headerBytes + tot)) ∧
          addr.toNat % target.heapAlignment = 0 ∧
          addr.toNat + align8 (headerBytes + newCap) ≤ UInt32.size ∧
          addr.toNat + align8 (headerBytes + newCap) ≤ bAlloc.mem.pages * wasmPageBytes ∧
          bCount.mem.pages ≤ bAlloc.mem.pages))
    (hDecRun :
      let enc := wasmEncodeChar c
      let tot := s.utf8ByteSize + cnt * enc.1
      let cap1 := min (hdr.allocationBytes.toNat - headerBytes) ResidentContainerLayout.maxContainerBytes
      let rawCap := if hdr.flags = liveFlag ∧ hdr.refCount = 1 then cap1 + tot else 2 * tot
      let newCap := min ResidentContainerLayout.maxContainerBytes rawCap
      let dstCopy := UInt32.ofNat headerBytes + addr
      let srcCopy := UInt32.ofNat headerBytes + UInt32.ofNat wStr.value
      let copied := memmoveMem b1.mem dstCopy srcCopy s.utf8ByteSize
      let dstFill := dstCopy + UInt32.ofNat s.utf8ByteSize
      let filled := fillCodePointMem copied dstFill enc.1 enc.2.1 enc.2.2.1 enc.2.2.2.1 enc.2.2.2.2 cnt
      Wasm.TerminatesWith {} n decIdx { b1 with mem := filled }
        [.i32 1, .i32 (UInt32.ofNat wStr.value)]
        (fun st' vs => st' = b2 ∧ vs = []))
    (hB2Pages : 0 < b2.mem.pages) :
    let enc := wasmEncodeChar c
    let tot := s.utf8ByteSize + cnt * enc.1
    let cap1 := min (hdr.allocationBytes.toNat - headerBytes) ResidentContainerLayout.maxContainerBytes
    let rawCap := if hdr.flags = liveFlag ∧ hdr.refCount = 1 then cap1 + tot else 2 * tot
    let newCap := min ResidentContainerLayout.maxContainerBytes rawCap
    let dstCopy := UInt32.ofNat headerBytes + addr
    let srcCopy := UInt32.ofNat headerBytes + UInt32.ofNat wStr.value
    let copied := memmoveMem b1.mem dstCopy srcCopy s.utf8ByteSize
    let dstFill := dstCopy + UInt32.ofNat s.utf8ByteSize
    let filled := fillCodePointMem copied dstFill enc.1 enc.2.1 enc.2.2.1 enc.2.2.2.1 enc.2.2.2.2 cnt
    Wasm.TerminatesWith {} n idx b
      ([.i32 (UInt32.ofNat wCnt.value), .i32 c.val, .i32 (UInt32.ofNat wStr.value)] ++ tail)
      (fun b' out => b' = b2 ∧ out = .i32 addr :: tail ∧
        ∀ i, addr.toNat + (UInt32.ofNat (headerBytes + tot)).toNat ≤ i.toNat ∧
          i.toNat < addr.toNat + (UInt32.ofNat (align8 (headerBytes + newCap))).toNat →
          filled.read8 i = 0) := by
  dsimp only
  have hBody := pushn_adapted_body hValStrCall hBigValCall hBigCntCall hLowCall hHighCall
    hDecCall hOomCall hEncCall hLenCall hScaledCall hCapCall hFillCall hAllocCapCall hCopyCall hAdapt
  have hSig := FirTalos.Correctness.function_preserves_signature hAdapt
  have hNP : gf.numParams = 3 := by simp [Wasm.Function.numParams, hSig.1, ResidentString.pushnFunction]
  have hNR : gf.results.length = 1 := by simp [hSig.2.2, ResidentString.pushnFunction]
  have hLoc : gf.locals = List.replicate 20 .i32 := by rw [hSig.2.1]; rfl
  have hU32 : UInt32.size = 4294967296 := rfl
  have hHdr : headerBytes = 32 := rfl
  have hAlg : target.heapAlignment = 8 := rfl
  have hPagesB : 0 < b.mem.pages := by
    have hP := hStrB.inPages
    have hB := hStrB.live.base
    unfold heapBase wasmPageBytes at *
    omega
  have hWRange : (wasmEncodeChar c).1 = 1 ∨ (wasmEncodeChar c).1 = 2 ∨
      (wasmEncodeChar c).1 = 3 ∨ (wasmEncodeChar c).1 = 4 := by
    unfold wasmEncodeChar; dsimp only; split <;> [exact .inl rfl; split <;> [exact .inr (.inl rfl);
      split <;> [exact .inr (.inr (.inl rfl)); exact .inr (.inr (.inr rfl))]]]
  have hWBounds : 1 ≤ (wasmEncodeChar c).1 ∧ (wasmEncodeChar c).1 ≤ 4 := by
    rcases hWRange with h | h | h | h <;> omega
  have hExtraPos : 0 < cnt * (wasmEncodeChar c).1 := Nat.mul_pos hCntPos (by omega)
  have hNotGt1 : ¬ ((1 : UInt32) < UInt32.ofNat limbCnt) := by
    change ¬ (1 : UInt32).toNat < (UInt32.ofNat limbCnt).toNat
    rw [show (1 : UInt32).toNat = 1 by decide, UInt32.toNat_ofNat_of_lt' (by omega)]
    omega
  have hCntNe0 : UInt32.ofNat cnt ≠ 0 := by
    intro h0
    have h := congrArg UInt32.toNat h0
    rw [UInt32.toNat_ofNat_of_lt' hCntLt, show (0 : UInt32).toNat = 0 from rfl] at h
    omega
  set tot := s.utf8ByteSize + cnt * (wasmEncodeChar c).1
  set cap1 := min (hdr.allocationBytes.toNat - headerBytes) ResidentContainerLayout.maxContainerBytes
  have hMaxLt : ResidentContainerLayout.maxContainerBytes < UInt32.size := by
    unfold ResidentContainerLayout.maxContainerBytes UInt32.size
    omega
  have hTotLe' : tot ≤ ResidentContainerLayout.maxContainerBytes := by
    simpa [tot] using hTotLe
  have hTotLt : tot < UInt32.size := lt_of_le_of_lt hTotLe' hMaxLt
  have hAddTot : UInt32.ofNat (cnt * (wasmEncodeChar c).1) + UInt32.ofNat s.utf8ByteSize =
      UInt32.ofNat tot := by
    apply UInt32.toNat_inj.mp
    have hLenLt : s.utf8ByteSize < UInt32.size := by
      change s.utf8ByteSize + cnt * (wasmEncodeChar c).1 < UInt32.size at hTotLt
      omega
    have hMulLt : cnt * (wasmEncodeChar c).1 < UInt32.size := by
      change s.utf8ByteSize + cnt * (wasmEncodeChar c).1 < UInt32.size at hTotLt
      omega
    rw [UInt32.toNat_add, UInt32.toNat_ofNat_of_lt' hMulLt,
      UInt32.toNat_ofNat_of_lt' hLenLt, UInt32.toNat_ofNat_of_lt' hTotLt]
    have hSum : cnt * (wasmEncodeChar c).1 + s.utf8ByteSize = tot := by
      simp [tot, Nat.add_comm]
    rw [hSum, Nat.mod_eq_of_lt hTotLt]
  have hNoOv : ¬ (UInt32.ofNat tot < UInt32.ofNat s.utf8ByteSize) := by
    change ¬ (UInt32.ofNat tot).toNat < (UInt32.ofNat s.utf8ByteSize).toNat
    have hLenLt : s.utf8ByteSize < UInt32.size := by
      change s.utf8ByteSize + cnt * (wasmEncodeChar c).1 < UInt32.size at hTotLt
      omega
    rw [UInt32.toNat_ofNat_of_lt' hTotLt, UInt32.toNat_ofNat_of_lt' hLenLt]
    intro h
    change s.utf8ByteSize + cnt * (wasmEncodeChar c).1 < s.utf8ByteSize at h
    have hExtra := Nat.mul_pos hCntPos hWBounds.1
    omega
  have hCapLtTot : hdr.flags = liveFlag ∧ hdr.refCount = 1 → cap1 < tot := by
    intro he
    by_contra hNotLt
    apply hNotReuse
    refine ⟨he.1, he.2, ?_⟩
    simpa [tot, cap1] using Nat.le_of_not_gt hNotLt
  have hWlt : wStr.value < UInt32.size := by simpa [wordModulus, UInt32.size] using wStr.isLt
  have hWnat : (UInt32.ofNat wStr.value).toNat = wStr.value := UInt32.toNat_ofNat_of_lt' hWlt
  have hAllocGe : headerBytes + s.utf8ByteSize ≤ hdr.allocationBytes.toNat :=
    Nat.le_trans (by simp [align8]; omega) hStr.allocGe
  have hAllocLt : hdr.allocationBytes.toNat < UInt32.size := hdr.allocationBytes.toNat_lt
  have hSrcEndU32 : (UInt32.ofNat wStr.value).toNat + headerBytes + s.utf8ByteSize ≤
      UInt32.size := by
    have hAS := hStr.inAddrSpace
    omega
  have hAllocAtLeastHeader : headerBytes ≤ hdr.allocationBytes.toNat := by
    have hAlloc := hStr.allocGe
    omega
  have hFlagsEndLe : headerFlagsOffset + 4 ≤ hdr.allocationBytes.toNat := by
    have hHeader : headerFlagsOffset + 4 ≤ headerBytes := by decide
    omega
  have hRefEndLe : headerRefCountOffset + 4 ≤ hdr.allocationBytes.toNat := by
    have hHeader : headerRefCountOffset + 4 ≤ headerBytes := by decide
    omega
  have hInFl : ¬ ((UInt32.ofNat wStr.value).toNat +
      (UInt32.ofNat headerFlagsOffset).toNat + 4 > bCount.mem.pages * 65536) := by
    have hPages := hStr.inPages
    unfold wasmPageBytes at hPages
    rw [hWnat, show (UInt32.ofNat headerFlagsOffset).toNat = 4 by decide]
    exact not_lt_of_ge (by omega)
  have hInRc : ¬ ((UInt32.ofNat wStr.value).toNat +
      (UInt32.ofNat headerRefCountOffset).toNat + 4 > bCount.mem.pages * 65536) := by
    have hPages := hStr.inPages
    unfold wasmPageBytes at hPages
    rw [hWnat, show (UInt32.ofNat headerRefCountOffset).toNat = 8 by decide]
    exact not_lt_of_ge (by omega)
  have hRdFl : bCount.mem.read32 (UInt32.ofNat wStr.value + UInt32.ofNat headerFlagsOffset) = hdr.flags :=
    hStr.headerAt.word 1 hdr.flags rfl
  have hRdRc : bCount.mem.read32 (UInt32.ofNat wStr.value + UInt32.ofNat headerRefCountOffset) = hdr.refCount :=
    hStr.headerAt.word 2 hdr.refCount rfl
  set effExcl : Bool := decide (hdr.flags = liveFlag ∧ hdr.refCount = 1)
  set rawCap := if hdr.flags = liveFlag ∧ hdr.refCount = 1 then cap1 + tot else 2 * tot
  set newCap := min ResidentContainerLayout.maxContainerBytes rawCap
  have hLenLtTot : s.utf8ByteSize < tot := by dsimp [tot]; omega
  have hRawPos : 0 < rawCap := by dsimp only [rawCap]; split <;> omega
  have hRoundedGt : headerBytes < align8 (headerBytes + newCap) := by
    have hMaxPos : 0 < ResidentContainerLayout.maxContainerBytes := by
      unfold ResidentContainerLayout.maxContainerBytes
      norm_num
    have hCapPos : 0 < newCap := by dsimp only [newCap]; omega
    have hRounded := align8_ge (headerBytes + newCap)
    omega
  have hRawGeTot : tot ≤ rawCap := by dsimp only [rawCap]; split <;> omega
  have hRawLtSize : rawCap < UInt32.size := by
    have hTwiceMaxLt := FirTalos.Binary.StringTailGrowth.maxContainerBytes_twice_lt_u32
    by_cases hEx : hdr.flags = liveFlag ∧ hdr.refCount = 1
    · simp only [rawCap, if_pos hEx]
      have hCap := hCapLtTot hEx
      omega
    · simp only [rawCap, if_neg hEx]
      omega
  have hNewCapGeTot : tot ≤ newCap := by
    dsimp only [newCap]
    exact le_min hTotLe' hRawGeTot
  have hNewCapLt : newCap < UInt32.size := by
    dsimp only [newCap]
    exact lt_of_le_of_lt (Nat.min_le_left _ _)
      (by unfold ResidentContainerLayout.maxContainerBytes UInt32.size; omega)
  have hAllocFacts :
      b1 = containerAllocationStore bAlloc addr ObjectKind.string.code stringUtf8Marker
        (UInt32.ofNat tot) 0 (UInt32.ofNat (align8 (headerBytes + newCap)))
        (UInt32.ofNat (headerBytes + tot)) ∧
      addr.toNat % target.heapAlignment = 0 ∧
      addr.toNat + align8 (headerBytes + newCap) ≤ UInt32.size ∧
      addr.toNat + align8 (headerBytes + newCap) ≤ bAlloc.mem.pages * wasmPageBytes ∧
      bCount.mem.pages ≤ bAlloc.mem.pages := by
    obtain ⟨N, hN⟩ := hAllocRun
    obtain ⟨vs, st', _, hPost⟩ := hN N (by omega)
    rcases hPost with ⟨_, _, hMem, hAligned, hFit, hIn, hPagesMono⟩
    exact ⟨hMem, hAligned, hFit, hIn, hPagesMono⟩
  rcases hAllocFacts with ⟨hB1Clear, hAddrAligned, hAllocEndU32, hAllocEndPages, hPagesMono⟩
  have hNoOversize : ¬ (UInt32.ofNat ResidentContainerLayout.maxContainerBytes < UInt32.ofNat tot) := by
    change ¬ (UInt32.ofNat ResidentContainerLayout.maxContainerBytes).toNat < (UInt32.ofNat tot).toNat
    rw [UInt32.toNat_ofNat_of_lt' (by unfold ResidentContainerLayout.maxContainerBytes UInt32.size; omega),
      UInt32.toNat_ofNat_of_lt' hTotLt]
    omega
  have hCursorLt : headerBytes + tot < UInt32.size :=
    FirTalos.Binary.ContainerAlloc.containerPayloadEnd_lt_u32 hTotLe' (Nat.le_refl _)
  have hNewCapLeMax : newCap ≤ ResidentContainerLayout.maxContainerBytes := Nat.min_le_left _ _
  have hEndLt : align8 (headerBytes + newCap) < UInt32.size :=
    FirTalos.Binary.ContainerAlloc.containerAllocation_lt_u32 hNewCapLeMax
  have hB1Pages : b1.mem.pages = bAlloc.mem.pages := by
    rw [hB1Clear]
    simp [containerAllocationStore, FirTalos.Binary.ContainerTail.zeroTailFill_pages]
  have hPayloadEnd : headerBytes + tot ≤ align8 (headerBytes + newCap) := by
    have hRounded := align8_ge (headerBytes + newCap)
    omega
  have hPayloadEndU32 : addr.toNat + headerBytes + tot ≤ UInt32.size := by
    have hAlloc := hAllocEndU32
    omega
  have hPayloadEndPages : addr.toNat + headerBytes + tot ≤ bAlloc.mem.pages * wasmPageBytes := by
    have hAlloc := hAllocEndPages
    omega
  have hTotal : s.utf8ByteSize + cnt * (wasmEncodeChar c).1 = tot := by rfl
  set dstCopy := UInt32.ofNat headerBytes + addr
  set srcCopy := UInt32.ofNat headerBytes + UInt32.ofNat wStr.value
  set dstFill := dstCopy + UInt32.ofNat s.utf8ByteSize
  set copied := memmoveMem b1.mem dstCopy srcCopy s.utf8ByteSize
  set filled := fillCodePointMem copied dstFill (wasmEncodeChar c).1
    (wasmEncodeChar c).2.1 (wasmEncodeChar c).2.2.1 (wasmEncodeChar c).2.2.2.1
    (wasmEncodeChar c).2.2.2.2 cnt
  have hDstCopyNat : dstCopy.toNat = addr.toNat + headerBytes := by
    unfold dstCopy
    rw [UInt32.toNat_add, show (UInt32.ofNat headerBytes).toNat = headerBytes by decide]
    have hStartLt : headerBytes + addr.toNat < UInt32.size := by
      have hAlloc := hAllocEndU32
      have hRounded := hRoundedGt
      omega
    rw [Nat.mod_eq_of_lt hStartLt]
    omega
  have hSrcCase :
      (s.utf8ByteSize = 0 ∧ srcCopy.toNat = 0) ∨
      ((UInt32.ofNat wStr.value).toNat + headerBytes < UInt32.size ∧
        srcCopy.toNat = (UInt32.ofNat wStr.value).toNat + headerBytes) := by
    by_cases hStart : (UInt32.ofNat wStr.value).toNat + headerBytes < UInt32.size
    · right
      constructor
      · exact hStart
      · unfold srcCopy
        rw [UInt32.toNat_add, show (UInt32.ofNat headerBytes).toNat = headerBytes by decide]
        have hStart' : headerBytes + (UInt32.ofNat wStr.value).toNat < UInt32.size := by omega
        rw [Nat.mod_eq_of_lt hStart']
        exact Nat.add_comm _ _
    · left
      have hStartEq : (UInt32.ofNat wStr.value).toNat + headerBytes = UInt32.size := by omega
      have hLenZero : s.utf8ByteSize = 0 := by omega
      constructor
      · exact hLenZero
      · unfold srcCopy
        rw [UInt32.toNat_add, show (UInt32.ofNat headerBytes).toNat = headerBytes by decide]
        have hStartEq' : headerBytes + (UInt32.ofNat wStr.value).toNat = UInt32.size := by omega
        rw [hStartEq', Nat.mod_self]
  have hDstCopyNatComm : (UInt32.ofNat headerBytes + addr).toNat = addr.toNat + headerBytes := by
    exact hDstCopyNat
  have hDstFillNat : dstFill.toNat = addr.toNat + headerBytes + s.utf8ByteSize := by
    have hLenLt : s.utf8ByteSize < UInt32.size := by omega
    have hFillEnd : addr.toNat + headerBytes + s.utf8ByteSize < UInt32.size := by
      have hPayload := hPayloadEndU32
      omega
    unfold dstFill
    rw [UInt32.toNat_add, hDstCopyNat, UInt32.toNat_ofNat_of_lt' hLenLt,
      Nat.mod_eq_of_lt hFillEnd]
  have hDstFillEq : UInt32.ofNat s.utf8ByteSize +
      (UInt32.ofNat headerBytes + addr) = dstFill := by
    dsimp [dstFill, dstCopy]
    exact UInt32.add_comm _ _
  have hSrcFit : srcCopy.toNat + s.utf8ByteSize ≤ b1.mem.pages * wasmPageBytes := by
    rcases hSrcCase with ⟨hLenZero, hSrcZero⟩ | ⟨_, hSrcNat⟩
    · rw [hLenZero, hSrcZero]
      omega
    · rw [hSrcNat, hB1Pages]
      have hSourceBound :
          (UInt32.ofNat wStr.value).toNat + headerBytes + s.utf8ByteSize ≤
            (UInt32.ofNat wStr.value).toNat + hdr.allocationBytes.toNat := by
        simpa [Nat.add_assoc] using
          Nat.add_le_add_left hAllocGe ((UInt32.ofNat wStr.value).toNat)
      have hSourcePages :
          (UInt32.ofNat wStr.value).toNat + headerBytes + s.utf8ByteSize ≤
            bCount.mem.pages * wasmPageBytes := by
        exact Nat.le_trans hSourceBound hStr.inPages
      have hPagesGrow : bCount.mem.pages * wasmPageBytes ≤
          bAlloc.mem.pages * wasmPageBytes := Nat.mul_le_mul_right _ hPagesMono
      exact Nat.le_trans hSourcePages hPagesGrow
  have hSrcU32 : srcCopy.toNat + s.utf8ByteSize ≤ UInt32.size := by
    rcases hSrcCase with ⟨hLenZero, hSrcZero⟩ | ⟨_, hSrcNat⟩
    · rw [hLenZero, hSrcZero]
      simp [UInt32.size]
    · rw [hSrcNat]
      exact hSrcEndU32
  have hDstCopyFit : dstCopy.toNat + s.utf8ByteSize ≤ b1.mem.pages * wasmPageBytes := by
    rw [hDstCopyNat, hB1Pages]
    apply Nat.le_trans _ hAllocEndPages
    omega
  have hDstCopyU32 : dstCopy.toNat + s.utf8ByteSize < UInt32.size := by
    rw [hDstCopyNat]
    have hPayload := hPayloadEndU32
    omega
  have hCopyMemEq :
      copyMemBytes b1.mem dstCopy
        (fun i => b1.mem.bytes (srcCopy.toNat + i))
        s.utf8ByteSize = memmoveMem b1.mem dstCopy srcCopy s.utf8ByteSize := by
    exact FirTalos.Binary.StringTailFrame.copyMemBytes_eq_memmoveMem b1.mem (by omega)
  have hFillFit : dstFill.toNat + cnt * (wasmEncodeChar c).1 ≤ b1.mem.pages * wasmPageBytes := by
    rw [hDstFillNat, hB1Pages]
    have hPayload := hPayloadEndPages
    omega
  have hFillU32 : dstFill.toNat + cnt * (wasmEncodeChar c).1 ≤ UInt32.size := by
    rw [hDstFillNat]
    have hPayload := hPayloadEndU32
    omega
  have hCopyBeforeTail : dstCopy.toNat + s.utf8ByteSize ≤
      addr.toNat + (UInt32.ofNat (headerBytes + tot)).toNat := by
    rw [hDstCopyNat, UInt32.toNat_ofNat_of_lt' hCursorLt]
    omega
  have hFillBeforeTail : dstFill.toNat + cnt * (wasmEncodeChar c).1 ≤
      addr.toNat + (UInt32.ofNat (headerBytes + tot)).toNat := by
    rw [hDstFillNat, UInt32.toNat_ofNat_of_lt' hCursorLt]
    omega
  let fillPad : Prop := ∀ i : UInt32,
      addr.toNat + (UInt32.ofNat (headerBytes + tot)).toNat ≤ i.toNat ∧
        i.toNat < addr.toNat + (UInt32.ofNat (align8 (headerBytes + newCap))).toNat →
      filled.read8 i = 0
  have hFillPad : fillPad := by
    intro i hi
    have hInside : addr.toNat + (UInt32.ofNat (headerBytes + tot)).toNat ≤ i.toNat ∧
        i.toNat < addr.toNat + (UInt32.ofNat (align8 (headerBytes + newCap))).toNat := hi
    have hCopyZero : (memmoveMem
        (FirTalos.Binary.ContainerTail.zeroTailFill
          (writeHeader32Aux2 bAlloc.mem addr ObjectKind.string.code stringUtf8Marker
            (UInt32.ofNat tot) 0 (UInt32.ofNat (align8 (headerBytes + newCap))))
          addr (UInt32.ofNat (headerBytes + tot))
            (UInt32.ofNat (align8 (headerBytes + newCap))))
        dstCopy srcCopy s.utf8ByteSize).read8 i = 0 := by
      apply FirTalos.Binary.StringTailFrame.memmoveMem_preserves_zeroTail
      · exact hCopyBeforeTail
      · simpa [UInt32.toNat_ofNat_of_lt' hCursorLt,
          UInt32.toNat_ofNat_of_lt' hEndLt] using hInside
    have hFillOut : filled.read8 i = copied.read8 i := by
      dsimp only [filled, copied]
      apply fillCodePointMem_read8_outside (memmoveMem b1.mem dstCopy srcCopy s.utf8ByteSize)
      · exact hWBounds
      · exact hFillU32
      · exact Or.inr (by
          calc
            dstFill.toNat + cnt * (wasmEncodeChar c).1 =
                addr.toNat + (UInt32.ofNat (headerBytes + tot)).toNat := by
              rw [hDstFillNat, UInt32.toNat_ofNat_of_lt' hCursorLt]
              omega
            _ ≤ i.toNat := hInside.1)
    rw [hFillOut]
    simpa [copied, hB1Clear, containerAllocationStore] using hCopyZero
  have hAfterAlloc : Wasm.wp n
      ([.localGet 15, .localGet 17, .call allocCapIdx, .localSet 20,
        .localGet 20, .const (UInt32.ofNat headerBytes), .add,
        .localGet 0, .const (UInt32.ofNat headerBytes), .add, .localGet 13, .call copyIdx,
        .localGet 20, .const (UInt32.ofNat headerBytes), .add,
        .localGet 13, .add,
        .localGet 6, .localGet 7, .localGet 8, .localGet 9, .localGet 10, .localGet 21,
        .call fillIdx] ++ checkedDecProg 12 decIdx ++ [.localGet 20] ++
        FirTalos.Concrete.ResidentNat.retypeRawObjectResultProgram 3 4 5 ++
        FirTalos.functionTerminal sm ResidentString.pushnFunction)
      (FirTalos.Correctness.FunctionBodyPost gf
        ([.i32 (UInt32.ofNat wCnt.value), .i32 c.val, .i32 (UInt32.ofNat wStr.value)] ++ tail)
        (fun b' out => b' = b2 ∧ out = .i32 addr :: tail ∧ fillPad))
      bCount
      { params := [.i32 (UInt32.ofNat wStr.value), .i32 c.val, .i32 (UInt32.ofNat wCnt.value)],
        locals := [.i32 0, .i32 (b.mem.read32 0), .i32 0,
          .i32 (UInt32.ofNat (wasmEncodeChar c).1), .i32 (wasmEncodeChar c).2.1.toUInt32,
          .i32 (wasmEncodeChar c).2.2.1.toUInt32,
          .i32 (wasmEncodeChar c).2.2.2.1.toUInt32,
          .i32 (wasmEncodeChar c).2.2.2.2.toUInt32,
          .i32 (UInt32.ofNat wStr.value), .i32 (UInt32.ofNat wStr.value),
          .i32 (UInt32.ofNat s.utf8ByteSize), .i32 (UInt32.ofNat (cnt * (wasmEncodeChar c).1)),
          .i32 (UInt32.ofNat tot), .i32 (UInt32.ofNat cap1), .i32 (UInt32.ofNat newCap),
      .i32 (if effExcl = true then 1 else 0), .i32 0, .i32 0,
          .i32 (UInt32.ofNat cnt), .i32 0], values := [] } {} := by
    simp only [List.append_assoc, List.cons_append, Wasm.wp_localGet_cons, Wasm.Locals.get,
      List.length_cons, List.length_nil, Nat.reduceAdd, Nat.reduceSub, Nat.reduceLT, ↓reduceIte,
      List.getElem?_cons_zero, List.getElem?_cons_succ]
    refine Wasm.wp_call_tw hAllocRun ?_
    rintro st' _ ⟨hEq, rfl, _, _, _, _, _⟩
    subst st'
    simp only [Wasm.wp_localSet_cons, Wasm.wp_localGet_cons, Wasm.wp_const_cons, Wasm.wp_add_cons,
      Wasm.Locals.set?, Wasm.Locals.get, List.length_cons, List.length_nil,
      Nat.reduceAdd, Nat.reduceSub, Nat.reduceLT, ↓reduceIte, List.set_cons_zero,
      List.set_cons_succ, List.getElem?_cons_zero, List.getElem?_cons_succ]
    have hDstCopyFitCall :
        (UInt32.ofNat headerBytes + addr).toNat + s.utf8ByteSize ≤
          b1.mem.pages * wasmPageBytes := by
      rw [hDstCopyNatComm]
      rw [hDstCopyNat] at hDstCopyFit
      simpa [Nat.add_assoc] using hDstCopyFit
    have hDstCopyU32Call :
        (UInt32.ofNat headerBytes + addr).toNat + s.utf8ByteSize ≤ UInt32.size := by
      rw [hDstCopyNatComm]
      have := hTotal
      omega
    have hSrcCopyNatComm :
        (UInt32.ofNat headerBytes + UInt32.ofNat wStr.value).toNat = srcCopy.toNat := by
      rfl
    have hSrcCopyFitCall :
        (UInt32.ofNat headerBytes + UInt32.ofNat wStr.value).toNat + s.utf8ByteSize ≤
          b1.mem.pages * wasmPageBytes := by
      rw [hSrcCopyNatComm]
      exact hSrcFit
    have hSrcCopyU32Call :
        (UInt32.ofNat headerBytes + UInt32.ofNat wStr.value).toNat + s.utf8ByteSize ≤ UInt32.size := by
      rw [hSrcCopyNatComm]
      exact hSrcU32
    have hDisjCopyCall :
        (UInt32.ofNat headerBytes + addr).toNat + s.utf8ByteSize ≤
            (UInt32.ofNat headerBytes + UInt32.ofNat wStr.value).toNat ∨
          (UInt32.ofNat headerBytes + UInt32.ofNat wStr.value).toNat + s.utf8ByteSize ≤
            (UInt32.ofNat headerBytes + addr).toNat := by
      rcases hSrcCase with ⟨hLenZero, hSrcZero⟩ | ⟨_, hSrcNat⟩
      · right
        rw [hSrcCopyNatComm, hSrcZero, hLenZero, hDstCopyNatComm]
        exact Nat.zero_le _
      · rw [hDstCopyNatComm, hSrcCopyNatComm, hSrcNat]
        exact hDisj
    refine Wasm.wp_call_tw (copyBytes_runs hClosed hCopyAdapt hCopyFound
      (by omega) hDstCopyFitCall hSrcCopyFitCall hDstCopyU32Call hSrcCopyU32Call hDisjCopyCall) ?_
    rintro st' _ ⟨hEq, rfl⟩
    subst st'
    simp only [Wasm.wp_localGet_cons, Wasm.wp_const_cons, Wasm.wp_add_cons, Wasm.Locals.get,
      List.length_cons, List.length_nil, Nat.reduceAdd, Nat.reduceSub, Nat.reduceLT, ↓reduceIte,
      List.getElem?_cons_zero, List.getElem?_cons_succ]
    refine Wasm.wp_call_tw (fillCodePoint_runs hClosed hFillAdapt hFillFound hWBounds hCntLt
      (by
        rw [hDstFillEq, hDstFillNat]
        simp only [copyMemBytes_pages]
        rw [hB1Pages]
        have := hTotal
        omega)
      (by
        rw [hDstFillEq, hDstFillNat]
        have := hTotal
        omega) (tail := [])) ?_
    rintro st' _ ⟨hEq, rfl⟩
    subst st'
    have hEven : (1 : UInt32) &&& UInt32.ofNat wStr.value ≠ 1 := by
      intro hOne
      have hAlign := hStr.live.aligned
      have hMask : (UInt32.ofNat wStr.value &&& UInt32.ofNat (target.heapAlignment - 1)).toNat = 0 := by
        rw [hAlign]
        rfl
      have hTarget : target.heapAlignment = 8 := rfl
      rw [hTarget, UInt32.toNat_and, show (UInt32.ofNat 7).toNat = 7 by decide,
        show (7 : Nat) = 2 ^ 3 - 1 by decide, Nat.and_two_pow_sub_one_eq_mod] at hMask
      have hOne' := congrArg UInt32.toNat hOne
      rw [UInt32.toNat_and, show (1 : UInt32).toNat = 1 by decide, Nat.and_comm,
        Nat.and_two_pow_sub_one_eq_mod _ 1] at hOne'
      omega
    have hPtrNe : UInt32.ofNat wStr.value ≠ 0 := by
      intro hz
      have hb := hStr.live.base
      rw [hz] at hb
      unfold heapBase at hb
      simp at hb
    refine wp_checkedDec (valIdx := 12) (decIdx := decIdx)
      (val := UInt32.ofNat wStr.value) (st' := b2) rfl
      (.inr ⟨hEven, hPtrNe,
        by
          have copy := hCopyMemEq
          unfold dstCopy srcCopy at copy
          rw [copy, hDstFillEq]
          exact hDecRun⟩) ?_
    simp only [Wasm.wp_localGet_cons, Wasm.Locals.get, List.length_cons, List.length_nil,
      List.getElem?_cons_zero, List.getElem?_cons_succ]
    refine wp_retypeRaw_append hB2Pages rfl rfl rfl rfl rfl rfl ?_
    simp only [FirTalos.Correctness.FunctionBodyPost, hNP, hNR,
      List.drop_succ_cons, List.drop_zero, List.take_succ_cons, List.take_zero,
      List.cons_append, List.nil_append]
    exact ⟨trivial, trivial, hFillPad⟩
  have hNoOvCap : ¬ (UInt32.ofNat rawCap < UInt32.ofNat tot) := by
    change ¬ (UInt32.ofNat rawCap).toNat < (UInt32.ofNat tot).toNat
    rw [UInt32.toNat_ofNat_of_lt' hRawLtSize, UInt32.toNat_ofNat_of_lt' hTotLt]
    omega
  have hAfterClamp : Wasm.wp n
      ([.localGet 17, .localGet 15, .ltU,
        .iff 0 0 [.const (UInt32.ofNat ResidentContainerLayout.maxContainerBytes), .localSet 17] [],
        .const (UInt32.ofNat ResidentContainerLayout.maxContainerBytes), .localGet 17, .ltU,
        .iff 0 0 [.const (UInt32.ofNat ResidentContainerLayout.maxContainerBytes), .localSet 17] []] ++
        [.localGet 15, .localGet 17, .call allocCapIdx, .localSet 20,
         .localGet 20, .const (UInt32.ofNat headerBytes), .add,
         .localGet 0, .const (UInt32.ofNat headerBytes), .add, .localGet 13, .call copyIdx,
         .localGet 20, .const (UInt32.ofNat headerBytes), .add,
         .localGet 13, .add,
         .localGet 6, .localGet 7, .localGet 8, .localGet 9, .localGet 10, .localGet 21,
         .call fillIdx] ++ checkedDecProg 12 decIdx ++ [.localGet 20] ++
         FirTalos.Concrete.ResidentNat.retypeRawObjectResultProgram 3 4 5 ++
         FirTalos.functionTerminal sm ResidentString.pushnFunction)
      (FirTalos.Correctness.FunctionBodyPost gf
        ([.i32 (UInt32.ofNat wCnt.value), .i32 c.val, .i32 (UInt32.ofNat wStr.value)] ++ tail)
        (fun b' out => b' = b2 ∧ out = .i32 addr :: tail ∧ fillPad))
      bCount
      { params := [.i32 (UInt32.ofNat wStr.value), .i32 c.val, .i32 (UInt32.ofNat wCnt.value)],
        locals := [.i32 0, .i32 (b.mem.read32 0), .i32 0,
          .i32 (UInt32.ofNat (wasmEncodeChar c).1), .i32 (wasmEncodeChar c).2.1.toUInt32,
          .i32 (wasmEncodeChar c).2.2.1.toUInt32,
          .i32 (wasmEncodeChar c).2.2.2.1.toUInt32,
          .i32 (wasmEncodeChar c).2.2.2.2.toUInt32,
          .i32 (UInt32.ofNat wStr.value), .i32 (UInt32.ofNat wStr.value),
          .i32 (UInt32.ofNat s.utf8ByteSize), .i32 (UInt32.ofNat (cnt * (wasmEncodeChar c).1)),
          .i32 (UInt32.ofNat tot), .i32 (UInt32.ofNat cap1), .i32 (UInt32.ofNat rawCap),
          .i32 (if effExcl = true then 1 else 0), .i32 0, .i32 0,
          .i32 (UInt32.ofNat cnt), .i32 0], values := [] } {} := by
    simp only [List.append_assoc, List.cons_append, Wasm.wp_localGet_cons, Wasm.wp_ltU_cons,
      Wasm.Locals.get, List.length_cons, List.length_nil, Nat.reduceAdd, Nat.reduceSub,
      Nat.reduceLT, ↓reduceIte, List.getElem?_cons_zero, List.getElem?_cons_succ]
    apply Wasm.wp_iff_cons rfl
    rw [ite_eq_right hNoOvCap]
    simp only [Wasm.wp_nil, List.take_zero, List.drop_zero, List.nil_append,
      Wasm.wp_const_cons, Wasm.wp_localGet_cons, Wasm.wp_ltU_cons, Wasm.Locals.get,
      List.length_cons, List.length_nil, Nat.reduceAdd, Nat.reduceSub, Nat.reduceLT, ↓reduceIte,
      List.getElem?_cons_zero, List.getElem?_cons_succ,
      show ¬ ((0 : UInt32) ≠ 0) by decide]
    apply Wasm.wp_iff_cons rfl
    by_cases hClamp : ResidentContainerLayout.maxContainerBytes < rawCap
    · have hClampU : UInt32.ofNat ResidentContainerLayout.maxContainerBytes < UInt32.ofNat rawCap :=
        FirTalos.Binary.StringTailGrowth.uint32_ofNat_lt_of_lt
          (by unfold ResidentContainerLayout.maxContainerBytes UInt32.size; omega) hRawLtSize hClamp
      rw [ite_eq_left hClampU]
      try simp only [Wasm.wp_const_cons, Wasm.wp_localSet_cons, Wasm.Locals.set?, List.length_cons,
        List.length_nil, Nat.reduceAdd, Nat.reduceSub, Nat.reduceLT, ↓reduceIte,
        List.set_cons_zero, List.set_cons_succ, List.getElem?_cons_zero, List.getElem?_cons_succ,
        Wasm.wp_nil, List.take_zero, List.drop_zero, List.nil_append]
      have hNewEq : newCap = ResidentContainerLayout.maxContainerBytes := by
        dsimp only [newCap]
        exact Nat.min_eq_left (Nat.le_of_lt hClamp)
      simpa [List.append_assoc, hNewEq] using hAfterAlloc
    · have hRawLe : rawCap ≤ ResidentContainerLayout.maxContainerBytes := Nat.le_of_not_gt hClamp
      have hClampU : ¬ (UInt32.ofNat ResidentContainerLayout.maxContainerBytes < UInt32.ofNat rawCap) := by
        change ¬ (UInt32.ofNat ResidentContainerLayout.maxContainerBytes).toNat <
          (UInt32.ofNat rawCap).toNat
        rw [UInt32.toNat_ofNat_of_lt' (by unfold ResidentContainerLayout.maxContainerBytes UInt32.size; omega),
          UInt32.toNat_ofNat_of_lt' hRawLtSize]
        omega
      rw [ite_eq_right hClampU]
      try simp only [Wasm.wp_nil, List.take_zero, List.drop_zero, List.nil_append]
      have hNewEq : newCap = rawCap := by
        dsimp only [newCap]
        exact Nat.min_eq_right hRawLe
      simpa [List.append_assoc, hNewEq] using hAfterAlloc
  have hGrowthTail : Wasm.wp n
      (FirTalos.Binary.StringTailGrowth.selectGrowthCapacityProg 18 16 15 17 oomIdx ++
        [.localGet 15, .localGet 17, .call allocCapIdx, .localSet 20,
         .localGet 20, .const (UInt32.ofNat headerBytes), .add,
         .localGet 0, .const (UInt32.ofNat headerBytes), .add, .localGet 13, .call copyIdx,
         .localGet 20, .const (UInt32.ofNat headerBytes), .add,
         .localGet 13, .add,
         .localGet 6, .localGet 7, .localGet 8, .localGet 9, .localGet 10, .localGet 21,
         .call fillIdx] ++ checkedDecProg 12 decIdx ++ [.localGet 20] ++
         FirTalos.Concrete.ResidentNat.retypeRawObjectResultProgram 3 4 5 ++
         FirTalos.functionTerminal sm ResidentString.pushnFunction)
      (FirTalos.Correctness.FunctionBodyPost gf
        ([.i32 (UInt32.ofNat wCnt.value), .i32 c.val, .i32 (UInt32.ofNat wStr.value)] ++ tail)
        (fun b' out => b' = b2 ∧ out = .i32 addr :: tail ∧ fillPad))
      bCount
      { params := [.i32 (UInt32.ofNat wStr.value), .i32 c.val, .i32 (UInt32.ofNat wCnt.value)],
        locals := [.i32 0, .i32 (b.mem.read32 0), .i32 0,
          .i32 (UInt32.ofNat (wasmEncodeChar c).1), .i32 (wasmEncodeChar c).2.1.toUInt32,
          .i32 (wasmEncodeChar c).2.2.1.toUInt32,
          .i32 (wasmEncodeChar c).2.2.2.1.toUInt32,
          .i32 (wasmEncodeChar c).2.2.2.2.toUInt32,
          .i32 (UInt32.ofNat wStr.value), .i32 (UInt32.ofNat wStr.value),
          .i32 (UInt32.ofNat s.utf8ByteSize), .i32 (UInt32.ofNat (cnt * (wasmEncodeChar c).1)),
          .i32 (UInt32.ofNat tot), .i32 (UInt32.ofNat cap1), .i32 0,
          .i32 (if effExcl = true then 1 else 0), .i32 0, .i32 0,
          .i32 (UInt32.ofNat cnt), .i32 0], values := [] } {} := by
    unfold FirTalos.Binary.StringTailGrowth.selectGrowthCapacityProg
    simp only [List.append_assoc, List.cons_append, Wasm.wp_const_cons,
      Wasm.wp_localGet_cons, Wasm.wp_ltU_cons, Wasm.Locals.get, List.length_cons,
      List.length_nil, Nat.reduceAdd, Nat.reduceSub, Nat.reduceLT, ↓reduceIte,
      List.getElem?_cons_zero, List.getElem?_cons_succ]
    apply Wasm.wp_iff_cons rfl
    rw [ite_eq_right hNoOversize]
    simp only [Wasm.wp_nil, List.take_zero, List.drop_zero, List.nil_append,
      Wasm.wp_localGet_cons, Wasm.Locals.get, List.length_cons, List.length_nil,
      Nat.reduceAdd, Nat.reduceSub, Nat.reduceLT, ↓reduceIte,
      List.getElem?_cons_zero, List.getElem?_cons_succ,
      show ¬ ((0 : UInt32) ≠ 0) by decide]
    apply Wasm.wp_iff_cons rfl
    by_cases hEx : hdr.flags = liveFlag ∧ hdr.refCount = 1
    · have hE1 : effExcl = true := decide_eq_true hEx
      have hAddRaw : UInt32.ofNat cap1 + UInt32.ofNat tot = UInt32.ofNat rawCap := by
        have hRawEq : rawCap = cap1 + tot := by simp [rawCap, hEx]
        have hRawSumLt : cap1 + tot < UInt32.size := by
          rw [← hRawEq]
          exact hRawLtSize
        rw [hRawEq]
        exact uint32_ofNat_add_eq (by omega) hTotLt hRawSumLt
      have hAddRawComm : UInt32.ofNat tot + UInt32.ofNat cap1 = UInt32.ofNat rawCap := by
        rw [UInt32.add_comm]
        exact hAddRaw
      rw [hE1, ite_eq_left rfl]
      simp only [Wasm.wp_localGet_cons, Wasm.wp_add_cons, Wasm.wp_localSet_cons,
        Wasm.Locals.get, Wasm.Locals.set?, List.length_cons, List.length_nil,
        Nat.reduceAdd, Nat.reduceSub, Nat.reduceLT, ↓reduceIte,
        List.getElem?_cons_zero, List.getElem?_cons_succ,
        List.set_cons_zero, List.set_cons_succ, hAddRawComm, Wasm.wp_nil,
        List.take_zero, List.drop_zero, List.nil_append]
      simpa [List.append_assoc, hE1, hNoOvCap, hAddRawComm] using hAfterClamp
    · have hE0 : effExcl = false := decide_eq_false hEx
      have hDouble : UInt32.ofNat tot + UInt32.ofNat tot = UInt32.ofNat rawCap := by
        have hRawEq : rawCap = 2 * tot := by simp [rawCap, hEx]
        rw [hRawEq]
        simpa [two_mul] using uint32_ofNat_add_eq hTotLt hTotLt (by omega)
      rw [hE0, ite_eq_right (by decide)]
      simp only [Wasm.wp_localGet_cons, Wasm.wp_add_cons, Wasm.wp_localSet_cons,
        Wasm.Locals.get, Wasm.Locals.set?, List.length_cons, List.length_nil,
        Nat.reduceAdd, Nat.reduceSub, Nat.reduceLT, ↓reduceIte,
        List.getElem?_cons_zero, List.getElem?_cons_succ,
        List.set_cons_zero, List.set_cons_succ, hDouble, Wasm.wp_nil,
        List.take_zero, List.drop_zero, List.nil_append]
      simpa [List.append_assoc, hE0, hNoOvCap, hDouble] using hAfterClamp
  have hCapLtU : hdr.flags = liveFlag ∧ hdr.refCount = 1 →
      UInt32.ofNat cap1 < UInt32.ofNat tot := by
    intro hEx
    apply FirTalos.Binary.StringTailGrowth.uint32_ofNat_lt_of_lt
    · have hAllocLt : hdr.allocationBytes.toNat < UInt32.size := hdr.allocationBytes.toNat_lt
      dsimp only [cap1]
      omega
    · exact hTotLt
    · exact hCapLtTot hEx
  refine terminatesWith_of_wp_closed hClosed hFound ?_
  rw [hBody]
  have hInitEq : gf.toLocals
      ((([Wasm.Value.i32 (UInt32.ofNat wCnt.value), .i32 c.val,
        .i32 (UInt32.ofNat wStr.value)] ++ tail) : List Wasm.Value).take gf.numParams).reverse =
      { params := [.i32 (UInt32.ofNat wStr.value), .i32 c.val, .i32 (UInt32.ofNat wCnt.value)],
        locals := List.replicate 20 (.i32 0), values := [] } := by
    simp [Wasm.Function.toLocals, hNP, hLoc, Wasm.ValueType.zero]
  rw [hInitEq]
  simp only [List.append_assoc, List.replicate]
  simp only [List.cons_append, Wasm.wp_localGet_cons, Wasm.Locals.get, List.length_cons,
    List.length_nil, List.getElem?_cons_zero]
  refine Wasm.wp_call_tw (hValStrRun []) ?_
  rintro st' _ ⟨hEq, rfl⟩
  subst st'
  refine wp_captureOwnedObject (objIdx := 0) (savedIdx := 4) (addrIdx := 11) (tobjIdx := 12)
    (val := UInt32.ofNat wStr.value) hPagesB rfl rfl rfl rfl rfl rfl ?_
  simp only [Wasm.wp_localGet_cons, Wasm.Locals.get, List.length_cons,
    List.length_nil, List.getElem?_cons_succ, List.getElem?_cons_zero]
  refine Wasm.wp_call_tw (hBigValRun []) ?_
  rintro st' _ ⟨hEq, rfl⟩
  subst st'
  simp only [Wasm.wp_const_cons, Wasm.wp_localGet_cons, Wasm.Locals.get, List.length_cons,
    List.length_nil, List.getElem?_cons_succ, List.getElem?_cons_zero]
  refine Wasm.wp_call_tw (hBigCntRun [.i32 1]) ?_
  rintro st' _ ⟨hEq, rfl⟩
  subst st'
  simp only [Wasm.wp_ltU_cons, ite_eq_right hNotGt1]
  apply Wasm.wp_iff_cons rfl
  rw [ite_eq_right (by decide)]
  simp only [Wasm.wp_nil, List.take_zero, List.drop_zero, List.nil_append,
    Wasm.wp_localGet_cons, Wasm.Locals.get, List.length_cons, List.length_nil,
    List.getElem?_cons_succ, List.getElem?_cons_zero]
  refine Wasm.wp_call_tw (hLowRun []) ?_
  rintro st' _ ⟨hEq, rfl⟩
  subst st'
  simp only [Wasm.wp_localSet_cons, Wasm.wp_localGet_cons, Wasm.Locals.set?, Wasm.Locals.get,
    List.length_cons, List.length_nil, Nat.reduceAdd, Nat.reduceSub, Nat.reduceLT, ↓reduceIte,
    List.set_cons_zero, List.set_cons_succ, List.getElem?_cons_succ, List.getElem?_cons_zero]
  refine Wasm.wp_call_tw (hHighRun []) ?_
  rintro st' _ ⟨hEq, rfl⟩
  subst st'
  simp only [Wasm.wp_localSet_cons, Wasm.Locals.set?, List.length_cons, List.length_nil,
    Nat.reduceAdd, Nat.reduceSub, Nat.reduceLT, ↓reduceIte, List.set_cons_zero, List.set_cons_succ]
  refine wp_checkedDec (valIdx := 2) (decIdx := decIdx) (val := UInt32.ofNat wCnt.value)
      (st' := bCount) rfl hDecCntStep ?_
  simp only [Wasm.wp_localGet_cons, Wasm.Locals.get, List.length_cons, List.length_nil,
    Nat.reduceAdd, Nat.reduceSub, Nat.reduceLT, ↓reduceIte,
    List.getElem?_cons_zero, List.getElem?_cons_succ]
  apply Wasm.wp_iff_cons rfl
  rw [ite_eq_right (by decide)]
  simp only [Wasm.wp_nil, List.take_zero, List.drop_zero, List.nil_append,
    Wasm.wp_localGet_cons, Wasm.wp_const_cons, Wasm.wp_eq_cons, Wasm.Locals.get,
    List.length_cons, List.length_nil, Nat.reduceAdd, Nat.reduceSub, Nat.reduceLT, ↓reduceIte,
    List.getElem?_cons_zero, List.getElem?_cons_succ, ite_eq_right hCntNe0]
  apply Wasm.wp_iff_cons rfl
  rw [ite_eq_right (by decide)]
  simp only [Wasm.wp_nil, List.take_zero, List.drop_zero, List.nil_append,
    Wasm.wp_localGet_cons, Wasm.Locals.get, List.length_cons, List.length_nil,
    List.getElem?_cons_succ, List.getElem?_cons_zero]
  refine Wasm.wp_call_tw (encodeCodePoint_runs hClosed hEncAdapt hEncFound (c := c) (tail := [])) ?_
  rintro st' _ ⟨hEq, rfl⟩
  subst st'
  simp only [Wasm.wp_localSet_cons, Wasm.wp_localGet_cons, Wasm.Locals.set?, Wasm.Locals.get,
    List.length_cons, List.length_nil, Nat.reduceAdd, Nat.reduceSub, Nat.reduceLT, ↓reduceIte,
    List.set_cons_zero, List.set_cons_succ, List.getElem?_cons_zero]
  refine Wasm.wp_call_tw (byteLength_runs hClosed hLenAdapt hLenFound ⟨hdr, hStr⟩ (tail := [])) ?_
  rintro st' _ ⟨hEq, rfl⟩
  subst st'
  simp only [Wasm.wp_localSet_cons, Wasm.wp_localGet_cons, Wasm.Locals.set?, Wasm.Locals.get,
    List.length_cons, List.length_nil, Nat.reduceAdd, Nat.reduceSub, Nat.reduceLT, ↓reduceIte,
    List.set_cons_zero, List.set_cons_succ, List.getElem?_cons_zero, List.getElem?_cons_succ]
  refine Wasm.wp_call_tw (scaledCount_runs hClosed hOomCall hScaledAdapt hScaledFound hWRange
    (by omega) (tail := [])) ?_
  rintro st' _ ⟨hEq, rfl⟩
  subst st'
  simp only [Wasm.wp_localSet_cons, Wasm.wp_localGet_cons, Wasm.wp_add_cons, Wasm.wp_ltU_cons,
    Wasm.Locals.set?, Wasm.Locals.get, List.length_cons, List.length_nil,
    Nat.reduceAdd, Nat.reduceSub, Nat.reduceLT, ↓reduceIte,
    List.set_cons_zero, List.set_cons_succ, List.getElem?_cons_zero, List.getElem?_cons_succ,
    hAddTot, ite_eq_right hNoOv]
  apply Wasm.wp_iff_cons rfl
  rw [ite_eq_right (by decide)]
  simp only [Wasm.wp_nil, List.take_zero, List.drop_zero, List.nil_append,
    Wasm.wp_localGet_cons, Wasm.Locals.get, List.length_cons, List.length_nil,
    List.getElem?_cons_zero]
  refine Wasm.wp_call_tw (capacity_runs hClosed hCapAdapt hCapFound hStr (tail := [])) ?_
  rintro st' _ ⟨hEq, rfl⟩
  subst st'
  simp only [Wasm.wp_localSet_cons, Wasm.Locals.set?, List.length_cons, List.length_nil,
    Nat.reduceAdd, Nat.reduceSub, Nat.reduceLT, ↓reduceIte,
    List.set_cons_zero, List.set_cons_succ, selectExclusiveAndReusableProg, List.cons_append,
    Wasm.wp_const_cons, Wasm.wp_localGet_cons, Wasm.wp_load32_cons,
    ite_eq_right hInFl, hRdFl, Wasm.wp_eq_cons, Wasm.Locals.get,
    List.getElem?_cons_zero, List.getElem?_cons_succ]
  apply Wasm.wp_iff_cons rfl
  by_cases hFl : hdr.flags = liveFlag
  · rw [ite_eq_left hFl, ite_eq_left (by decide)]
    simp only [Wasm.wp_localGet_cons, Wasm.wp_load32_cons, ite_eq_right hInRc, hRdRc,
      Wasm.wp_const_cons, Wasm.wp_eq_cons, Wasm.Locals.get, List.length_cons, List.length_nil,
      Nat.reduceAdd, Nat.reduceLT, ↓reduceIte, List.getElem?_cons_zero,
      List.getElem?_cons_succ]
    apply Wasm.wp_iff_cons rfl
    by_cases hRc : hdr.refCount = 1
    · rw [ite_eq_left hRc, ite_eq_left (by decide)]
      simp only [Wasm.wp_const_cons, Wasm.wp_localSet_cons, Wasm.wp_nil, Wasm.Locals.set?,
        List.length_cons, List.length_nil, Nat.reduceAdd, Nat.reduceSub, Nat.reduceLT, ↓reduceIte,
        List.set_cons_zero, List.set_cons_succ, List.take_zero, List.drop_zero, List.nil_append,
        Wasm.wp_const_cons, Wasm.wp_localSet_cons, Wasm.wp_localGet_cons, Wasm.Locals.get,
        Wasm.Locals.set?, List.getElem?_cons_zero, List.getElem?_cons_succ]
      have hE1 : effExcl = true := decide_eq_true ⟨hFl, hRc⟩
      have hCapLtU' := hCapLtU ⟨hFl, hRc⟩
      apply Wasm.wp_iff_cons rfl
      rw [ite_eq_left (by decide)]
      simp only [Wasm.wp_localGet_cons, Wasm.wp_ltU_cons, Wasm.Locals.get,
        List.length_cons, List.length_nil, Nat.reduceAdd, Nat.reduceSub, Nat.reduceLT, ↓reduceIte,
        List.getElem?_cons_zero, List.getElem?_cons_succ]
      apply Wasm.wp_iff_cons rfl
      rw [ite_eq_left hCapLtU']
      simp only [Wasm.wp_nil, List.take_zero, List.drop_zero, List.nil_append,
        Wasm.wp_localGet_cons, Wasm.Locals.get, List.length_cons, List.length_nil,
        List.getElem?_cons_zero, List.getElem?_cons_succ]
      rw [ite_eq_left (by decide)]
      simp only [Wasm.wp_nil, List.take_zero, List.drop_zero, List.nil_append,
        Wasm.wp_localGet_cons, Wasm.Locals.get, List.length_cons, List.length_nil,
        List.getElem?_cons_zero, List.getElem?_cons_succ]
      apply Wasm.wp_iff_cons rfl
      rw [ite_eq_right (by decide)]
      simp only [Wasm.wp_nil, List.take_zero, List.drop_zero, List.nil_append]
      simpa [List.append_assoc, hE1, fillPad] using hGrowthTail
    · have hE0 : effExcl = false := by simp [effExcl, hFl, hRc]
      rw [ite_eq_right hRc, ite_eq_right (by decide)]
      simp only [Wasm.wp_nil, List.take_zero, List.drop_zero, List.nil_append,
        Wasm.wp_const_cons, Wasm.wp_localSet_cons, Wasm.Locals.set?, List.length_cons,
        List.length_nil, Nat.reduceAdd, Nat.reduceSub, Nat.reduceLT, ↓reduceIte,
        List.set_cons_zero, List.set_cons_succ, Wasm.wp_localGet_cons, Wasm.Locals.get,
        List.getElem?_cons_zero, List.getElem?_cons_succ]
      apply Wasm.wp_iff_cons rfl
      rw [ite_eq_right (by decide)]
      simp only [Wasm.wp_nil, List.take_zero, List.drop_zero, List.nil_append,
        Wasm.wp_localGet_cons, Wasm.Locals.get, List.length_cons, List.length_nil,
        List.getElem?_cons_zero, List.getElem?_cons_succ]
      apply Wasm.wp_iff_cons rfl
      rw [ite_eq_right (by decide)]
      simp only [Wasm.wp_nil, List.take_zero, List.drop_zero, List.nil_append]
      simpa [List.append_assoc, hE0, fillPad] using hGrowthTail
  · have hE0 : effExcl = false := by simp [effExcl, hFl]
    rw [ite_eq_right hFl, ite_eq_right (by decide)]
    simp only [Wasm.wp_nil, List.take_zero, List.drop_zero, List.nil_append,
      Wasm.wp_const_cons, Wasm.wp_localSet_cons, Wasm.Locals.set?, List.length_cons,
      List.length_nil, Nat.reduceAdd, Nat.reduceSub, Nat.reduceLT, ↓reduceIte,
      List.set_cons_zero, List.set_cons_succ, Wasm.wp_localGet_cons, Wasm.Locals.get,
      List.getElem?_cons_zero, List.getElem?_cons_succ]
    apply Wasm.wp_iff_cons rfl
    rw [ite_eq_right (by decide)]
    simp only [Wasm.wp_nil, List.take_zero, List.drop_zero, List.nil_append,
      Wasm.wp_localGet_cons, Wasm.Locals.get, List.length_cons, List.length_nil,
      List.getElem?_cons_zero, List.getElem?_cons_succ]
    apply Wasm.wp_iff_cons rfl
    rw [ite_eq_right (by decide)]
    simp only [Wasm.wp_nil, List.take_zero, List.drop_zero, List.nil_append]
    simpa [List.append_assoc, hE0, fillPad] using hGrowthTail

/-- Concrete memory representation of a resident `List Char` cons-chain in `Wasm.Mem`,
matching `ResidentString.ofListFunction`'s `requireListCons` / `receiveListCodePoint` layout. -/
inductive ListCharAt (mem : Wasm.Mem) : UInt32 → List Char → Prop where
  | nil : ListCharAt mem 1 []
  | cons {w chWord tlWord : UInt32} {c : Char} {cs : List Char} {hdr : Header}
      (hEven : (1 : UInt32) &&& w = 0)
      (hHeader : FirTalos.ResidentArrayReads.HeaderAt mem w hdr)
      (hLive : FirTalos.ResidentArrayReads.LiveHeader w hdr)
      (hKind : hdr.kind = .constructor)
      (hAlloc : headerBytes + 2 * objectSlotBytes ≤ hdr.allocationBytes.toNat)
      (hTag : hdr.aux0 = 1)
      (hArity : hdr.aux1 = 2)
      (hAux2 : hdr.aux2 = 0)
      (hAux3 : hdr.aux3 = 0)
      (hInPages : w.toNat + headerBytes + 2 * objectSlotBytes ≤ mem.pages * wasmPageBytes)
      (hHead : mem.read32 (w + UInt32.ofNat headerBytes) = chWord)
      (hTail : mem.read32 (w + UInt32.ofNat (headerBytes + objectSlotBytes)) = tlWord)
      (hRest : ListCharAt mem tlWord cs) :
      ListCharAt mem w (c :: cs)

/-- Adapted Wasm program for `ResidentString.requireListCons`. -/
def requireListConsProg (listIdx : Nat) : Wasm.Program := [
  .localGet listIdx, .const (UInt32.ofNat heapBase), .ltU, .iff 0 0 [.unreachable] [],
  .localGet listIdx, .const (UInt32.ofNat (target.heapAlignment - 1)), .and, .iff 0 0 [.unreachable] [],
  .localGet listIdx, .load32 (UInt32.ofNat headerFlagsOffset), .const liveFlag, .eq,
  .iff 0 0
    [.localGet listIdx, .load32 (UInt32.ofNat headerRefCountOffset), .const 0, .eq,
     .iff 0 0 [.unreachable] []]
    [.localGet listIdx, .load32 (UInt32.ofNat headerFlagsOffset),
     .const (persistentFlag + liveFlag), .eq, .const 0, .eq, .iff 0 0 [.unreachable] [],
     .localGet listIdx, .load32 (UInt32.ofNat headerRefCountOffset), .iff 0 0 [.unreachable] []],
  .localGet listIdx, .load32 (UInt32.ofNat headerKindOffset), .const ObjectKind.constructor.code, .eq,
  .const 0, .eq, .iff 0 0 [.unreachable] [],
  .localGet listIdx, .load32 (UInt32.ofNat headerAllocationBytesOffset),
  .const (UInt32.ofNat (headerBytes + 2 * objectSlotBytes)), .ltU,
  .iff 0 0 [.unreachable] [],
  .localGet listIdx, .load32 (UInt32.ofNat headerAux0Offset), .const 1, .eq,
  .const 0, .eq, .iff 0 0 [.unreachable] [],
  .localGet listIdx, .load32 (UInt32.ofNat headerAux1Offset), .const 2, .eq,
  .const 0, .eq, .iff 0 0 [.unreachable] [],
  .localGet listIdx, .load32 (UInt32.ofNat headerAux2Offset), .iff 0 0 [.unreachable] [],
  .localGet listIdx, .load32 (UInt32.ofNat headerAux3Offset), .iff 0 0 [.unreachable] []]

private theorem wp_requireListCons {n : Wasm.Module} {rest : Wasm.Program}
    {Q : Wasm.Assertion Unit} {st : Wasm.Store Unit} {ps ls : List Wasm.Value}
    {listIdx : Nat} {w : UInt32} {hdr : Header}
    (hGet : ∀ vs', ({ params := ps, locals := ls, values := vs' } : Wasm.Locals).get listIdx = some (.i32 w))
    (hHeader : FirTalos.ResidentArrayReads.HeaderAt st.mem w hdr)
    (hLive : FirTalos.ResidentArrayReads.LiveHeader w hdr)
    (hKind : hdr.kind = .constructor)
    (hAlloc : headerBytes + 2 * objectSlotBytes ≤ hdr.allocationBytes.toNat)
    (hTag : hdr.aux0 = 1) (hArity : hdr.aux1 = 2) (hAux2 : hdr.aux2 = 0) (hAux3 : hdr.aux3 = 0)
    (hInPages : w.toNat + headerBytes + 2 * objectSlotBytes ≤ st.mem.pages * wasmPageBytes)
    (hNext : Wasm.wp n rest Q st { params := ps, locals := ls, values := [] } {}) :
    Wasm.wp n (requireListConsProg listIdx ++ rest) Q st { params := ps, locals := ls, values := [] } {} := by
  have hNotLtBase : ¬ (w < UInt32.ofNat heapBase) := by
    change ¬ w.toNat < (UInt32.ofNat heapBase).toNat
    have hB : (UInt32.ofNat heapBase).toNat = heapBase := by decide
    have := hLive.base; omega
  have hAligned : UInt32.ofNat (target.heapAlignment - 1) &&& w = 0 := by
    rw [UInt32.and_comm]; exact hLive.aligned
  have hIn : ∀ off : Nat, off ≤ 28 → ¬ (w.toNat + (UInt32.ofNat off).toNat + 4 > st.mem.pages * 65536) :=
    fun off ho => by
      rw [UInt32.toNat_ofNat_of_lt' (by unfold UInt32.size; omega)]
      unfold wasmPageBytes headerBytes objectSlotBytes at hInPages; omega
  have hRd : ∀ (i : Nat) (x : UInt32), hdr.words[i]? = some x →
      st.mem.read32 (w + UInt32.ofNat (4 * i)) = x := fun i x hx => hHeader.word i x hx
  simp only [requireListConsProg, List.cons_append, Wasm.wp_localGet_cons, hGet [],
    Wasm.wp_const_cons, Wasm.wp_ltU_cons, ite_eq_right hNotLtBase]
  apply Wasm.wp_iff_cons rfl; rw [ite_eq_right (by decide)]
  simp only [Wasm.wp_nil, List.take_zero, List.drop_zero, List.nil_append,
    Wasm.wp_localGet_cons, hGet [], Wasm.wp_const_cons, Wasm.wp_and_cons, hAligned]
  apply Wasm.wp_iff_cons rfl; rw [ite_eq_right (by decide)]
  simp only [Wasm.wp_nil, List.take_zero, List.drop_zero, List.nil_append,
    Wasm.wp_localGet_cons, hGet [], Wasm.wp_load32_cons, ite_eq_right (hIn headerFlagsOffset (by decide)),
    show st.mem.read32 (w + UInt32.ofNat headerFlagsOffset) = hdr.flags from hRd 1 hdr.flags rfl,
    Wasm.wp_const_cons, Wasm.wp_eq_cons]
  let afterLive : Wasm.Program :=
    [.localGet listIdx, .load32 (UInt32.ofNat headerKindOffset), .const ObjectKind.constructor.code, .eq,
     .const 0, .eq, .iff 0 0 [.unreachable] [],
     .localGet listIdx, .load32 (UInt32.ofNat headerAllocationBytesOffset),
     .const (UInt32.ofNat (headerBytes + 2 * objectSlotBytes)), .ltU,
     .iff 0 0 [.unreachable] [],
     .localGet listIdx, .load32 (UInt32.ofNat headerAux0Offset), .const 1, .eq,
     .const 0, .eq, .iff 0 0 [.unreachable] [],
     .localGet listIdx, .load32 (UInt32.ofNat headerAux1Offset), .const 2, .eq,
     .const 0, .eq, .iff 0 0 [.unreachable] [],
     .localGet listIdx, .load32 (UInt32.ofNat headerAux2Offset), .iff 0 0 [.unreachable] [],
     .localGet listIdx, .load32 (UInt32.ofNat headerAux3Offset), .iff 0 0 [.unreachable] []] ++ rest
  suffices hAfterLive : Wasm.wp n afterLive Q st { params := ps, locals := ls, values := [] } {} by
    change Wasm.wp n (.iff 0 0
      [.localGet listIdx, .load32 (UInt32.ofNat headerRefCountOffset), .const 0, .eq, .iff 0 0 [.unreachable] []]
      [.localGet listIdx, .load32 (UInt32.ofNat headerFlagsOffset), .const (persistentFlag + liveFlag), .eq,
       .const 0, .eq, .iff 0 0 [.unreachable] [],
       .localGet listIdx, .load32 (UInt32.ofNat headerRefCountOffset), .iff 0 0 [.unreachable] []] :: afterLive)
      Q st { params := ps, locals := ls, values := [.i32 (if hdr.flags = liveFlag then 1 else 0)] } {}
    apply Wasm.wp_iff_cons rfl
    cases hp : hdr.persistent with
    | false =>
      have hFl : hdr.flags = liveFlag := by unfold Header.flags; rw [hLive.live, hp]; decide
      have hRcNe : hdr.refCount ≠ 0 := fun z => by simp [hLive.count.mpr z] at hp
      rw [hFl, ite_eq_left rfl, ite_eq_left (by decide)]
      simp only [Wasm.wp_localGet_cons, hGet [], Wasm.wp_load32_cons,
        ite_eq_right (hIn headerRefCountOffset (by decide)),
        show st.mem.read32 (w + UInt32.ofNat headerRefCountOffset) = hdr.refCount from hRd 2 hdr.refCount rfl,
        Wasm.wp_const_cons, Wasm.wp_eq_cons, ite_eq_right hRcNe]
      apply Wasm.wp_iff_cons rfl; rw [ite_eq_right (by decide)]
      simp only [Wasm.wp_nil, List.take_zero, List.drop_zero, List.nil_append]
      exact hAfterLive
    | true =>
      have hFl : hdr.flags = persistentFlag + liveFlag := by
        unfold Header.flags; rw [hLive.live, hp]; decide
      have hRc0 : hdr.refCount = 0 := hLive.count.mp hp
      rw [hFl, ite_eq_right (by decide), ite_eq_right (by decide)]
      simp only [Wasm.wp_localGet_cons, hGet [], Wasm.wp_load32_cons,
        ite_eq_right (hIn headerFlagsOffset (by decide)),
        show st.mem.read32 (w + UInt32.ofNat headerFlagsOffset) = persistentFlag + liveFlag by
          rw [← hFl]; exact hRd 1 hdr.flags rfl,
        Wasm.wp_const_cons, Wasm.wp_eq_cons]
      apply Wasm.wp_iff_cons rfl; rw [ite_eq_right (by decide)]
      simp only [Wasm.wp_nil, List.take_zero, List.drop_zero, List.nil_append,
        Wasm.wp_localGet_cons, hGet [], Wasm.wp_load32_cons,
        ite_eq_right (hIn headerRefCountOffset (by decide)),
        show st.mem.read32 (w + UInt32.ofNat headerRefCountOffset) = 0 by
          rw [← hRc0]; exact hRd 2 hdr.refCount rfl]
      apply Wasm.wp_iff_cons rfl; rw [ite_eq_right (by decide)]
      simp only [Wasm.wp_nil, List.take_zero, List.drop_zero, List.nil_append]
      exact hAfterLive
  dsimp only [afterLive]
  simp only [List.cons_append, Wasm.wp_localGet_cons, hGet [], Wasm.wp_load32_cons,
    ite_eq_right (hIn headerKindOffset (by decide)),
    show st.mem.read32 (w + UInt32.ofNat headerKindOffset) = ObjectKind.constructor.code by
      rw [← hKind]; exact hRd 0 hdr.kind.code rfl,
    Wasm.wp_const_cons, Wasm.wp_eq_cons]
  apply Wasm.wp_iff_cons rfl; rw [ite_eq_right (by decide)]
  have hNotLtAlloc : ¬ (hdr.allocationBytes < UInt32.ofNat (headerBytes + 2 * objectSlotBytes)) := by
    change ¬ hdr.allocationBytes.toNat < (UInt32.ofNat (headerBytes + 2 * objectSlotBytes)).toNat
    have h40 : (UInt32.ofNat (headerBytes + 2 * objectSlotBytes)).toNat =
        headerBytes + 2 * objectSlotBytes := by decide
    omega
  simp only [Wasm.wp_nil, List.take_zero, List.drop_zero, List.nil_append,
    Wasm.wp_localGet_cons, hGet [], Wasm.wp_load32_cons,
    ite_eq_right (hIn headerAllocationBytesOffset (by decide)),
    show st.mem.read32 (w + UInt32.ofNat headerAllocationBytesOffset) = hdr.allocationBytes from
      hRd 3 hdr.allocationBytes rfl,
    Wasm.wp_const_cons, Wasm.wp_ltU_cons, ite_eq_right hNotLtAlloc]
  apply Wasm.wp_iff_cons rfl; rw [ite_eq_right (by decide)]
  simp only [Wasm.wp_nil, List.take_zero, List.drop_zero, List.nil_append,
    Wasm.wp_localGet_cons, hGet [], Wasm.wp_load32_cons,
    ite_eq_right (hIn headerAux0Offset (by decide)),
    show st.mem.read32 (w + UInt32.ofNat headerAux0Offset) = 1 by
      rw [← hTag]; exact hRd 4 hdr.aux0 rfl,
    Wasm.wp_const_cons, Wasm.wp_eq_cons]
  apply Wasm.wp_iff_cons rfl; rw [ite_eq_right (by decide)]
  simp only [Wasm.wp_nil, List.take_zero, List.drop_zero, List.nil_append,
    Wasm.wp_localGet_cons, hGet [], Wasm.wp_load32_cons,
    ite_eq_right (hIn headerAux1Offset (by decide)),
    show st.mem.read32 (w + UInt32.ofNat headerAux1Offset) = 2 by
      rw [← hArity]; exact hRd 5 hdr.aux1 rfl,
    Wasm.wp_const_cons, Wasm.wp_eq_cons]
  apply Wasm.wp_iff_cons rfl; rw [ite_eq_right (by decide)]
  simp only [Wasm.wp_nil, List.take_zero, List.drop_zero, List.nil_append,
    Wasm.wp_localGet_cons, hGet [], Wasm.wp_load32_cons,
    ite_eq_right (hIn headerAux2Offset (by decide)),
    show st.mem.read32 (w + UInt32.ofNat headerAux2Offset) = 0 by
      rw [← hAux2]; exact hRd 6 hdr.aux2 rfl]
  apply Wasm.wp_iff_cons rfl; rw [ite_eq_right (by decide)]
  simp only [Wasm.wp_nil, List.take_zero, List.drop_zero, List.nil_append,
    Wasm.wp_localGet_cons, hGet [], Wasm.wp_load32_cons,
    ite_eq_right (hIn headerAux3Offset (by decide)),
    show st.mem.read32 (w + UInt32.ofNat headerAux3Offset) = 0 by
      rw [← hAux3]; exact hRd 7 hdr.aux3 rfl]
  apply Wasm.wp_iff_cons rfl; rw [ite_eq_right (by decide)]
  simp only [Wasm.wp_nil, List.take_zero, List.drop_zero, List.nil_append]
  exact hNext

set_option maxRecDepth 4096 in
private theorem ofList_adapted_body {sm : Fir.Wasm.Module}
    {unboxIdx encIdx oomIdx allocIdx decIdx retypeIdx : Nat} {gf : Wasm.Function}
    (hUnboxCall : FirTalos.callIndex? sm (.declaration ResidentScalarBox.unboxUInt32Name) = some unboxIdx)
    (hEncCall : FirTalos.callIndex? sm (.declaration ResidentString.encodeCodePointName) = some encIdx)
    (hOomCall : FirTalos.callIndex? sm (.declaration ResidentAllocator.oomTrapName) = some oomIdx)
    (hAllocCall : FirTalos.callIndex? sm (.declaration ResidentString.allocateName) = some allocIdx)
    (hDecCall : FirTalos.callIndex? sm (.declaration ResidentRelease.decrementOnceName) = some decIdx)
    (hRetypeCall : FirTalos.callIndex? sm (.declaration ResidentString.retypeObjectName) = some retypeIdx)
    (hAdapt : FirTalos.function sm ResidentString.ofListFunction = .ok gf) :
    gf.body = [
      .localGet 0, .localSet 1, .const 0, .localSet 10,
      .loop 0 0 [
        .localGet 1, .const 1, .and,
        .iff 0 0
          [.localGet 1, .const 1, .eq, .const 0, .eq, .iff 0 0 [.unreachable] []]
          (requireListConsProg 1 ++ [
            .localGet 1, .load32 (UInt32.ofNat headerBytes), .localSet 3,
            .localGet 3, .call unboxIdx, .localSet 4,
            .localGet 4, .call encIdx,
            .localSet 9, .localSet 8, .localSet 7, .localSet 6, .localSet 5,
            .localGet 10, .localGet 5, .add, .localSet 11,
            .localGet 11, .localGet 10, .ltU, .iff 0 0 [.call oomIdx] [],
            .localGet 11, .localSet 10,
            .localGet 1, .load32 (UInt32.ofNat (headerBytes + objectSlotBytes)), .localSet 1,
            .br 1])],
      .localGet 10, .call allocIdx, .localSet 12,
      .localGet 0, .localSet 1,
      .localGet 12, .const (UInt32.ofNat headerBytes), .add, .localSet 13,
      .const 1, .localSet 14,
      .loop 0 0 [
        .localGet 1, .const 1, .and,
        .iff 0 0
          [.localGet 1, .const 1, .eq, .const 0, .eq, .iff 0 0 [.unreachable] []]
          (requireListConsProg 1 ++ [
            .localGet 1, .load32 (UInt32.ofNat headerBytes), .localSet 3,
            .localGet 3, .call unboxIdx, .localSet 4,
            .localGet 4, .call encIdx,
            .localSet 9, .localSet 8, .localSet 7, .localSet 6, .localSet 5,
            .localGet 1, .load32 (UInt32.ofNat (headerBytes + objectSlotBytes)), .localSet 2,
            .localGet 14, .iff 0 0
              ([.const 0, .localSet 14,
                .localGet 1, .load32 (UInt32.ofNat headerFlagsOffset), .const liveFlag, .eq,
                .iff 0 0 [
                  .localGet 1, .load32 (UInt32.ofNat headerRefCountOffset), .const 1, .eq,
                  .iff 0 0 [.const 1, .localSet 14] []] [],
                .localGet 14, .iff 0 0 [
                  .localGet 1, .const 0, .add, .const 1,
                  .store32 (UInt32.ofNat (headerBytes + objectSlotBytes))] []] ++
                checkedDecProg 1 decIdx) [],
            .localGet 2, .localSet 1,
            .localGet 13, .localGet 6, .store8 0,
            .const 1, .localGet 5, .ltU, .iff 0 0 [.localGet 13, .localGet 7, .store8 1] [],
            .const 2, .localGet 5, .ltU, .iff 0 0 [.localGet 13, .localGet 8, .store8 2] [],
            .const 3, .localGet 5, .ltU, .iff 0 0 [.localGet 13, .localGet 9, .store8 3] [],
            .localGet 13, .localGet 5, .add, .localSet 13,
            .br 1])],
      .localGet 12, .call retypeIdx, .ret] ++
      FirTalos.functionTerminal sm ResidentString.ofListFunction :=
  adapted_body_of_map [
    (ResidentScalarBox.unboxUInt32Name, unboxIdx),
    (ResidentString.encodeCodePointName, encIdx),
    (ResidentAllocator.oomTrapName, oomIdx),
    (ResidentString.allocateName, allocIdx),
    (ResidentRelease.decrementOnceName, decIdx),
    (ResidentString.retypeObjectName, retypeIdx)] hAdapt
    (by simp [hUnboxCall, hEncCall, hOomCall, hAllocCall, hDecCall, hRetypeCall]) rfl

/-- `ResidentString.ofListFunction` (`String.ofList`) two-pass execution for any resident
`List Char` (empty or non-empty): pass 1 computes the exact UTF-8 byte length
`(cs.flatMap String.utf8EncodeChar).length`, allocates one exact-size string via `allocateName`,
pass 2 unboxes each `Char`, moves the tails of exclusive cons cells, releases consumed cells via
`decrementOnceName`, writes the exact UTF-8 bytes of `String.ofList cs`, and retypes & returns the
fresh string address. -/
theorem ofList_nil_runs {sm : Fir.Wasm.Module} {n : Wasm.Module}
    {idx unboxIdx encIdx oomIdx allocIdx decIdx retypeIdx : Nat}
    {gf gRetype : Wasm.Function} {b b1 : Wasm.Store Unit} {addr : UInt32} {tail : List Wasm.Value}
    (hClosed : n.imports = [])
    (hUnboxCall : FirTalos.callIndex? sm (.declaration ResidentScalarBox.unboxUInt32Name) = some unboxIdx)
    (hEncCall : FirTalos.callIndex? sm (.declaration ResidentString.encodeCodePointName) = some encIdx)
    (hOomCall : FirTalos.callIndex? sm (.declaration ResidentAllocator.oomTrapName) = some oomIdx)
    (hAllocCall : FirTalos.callIndex? sm (.declaration ResidentString.allocateName) = some allocIdx)
    (hDecCall : FirTalos.callIndex? sm (.declaration ResidentRelease.decrementOnceName) = some decIdx)
    (hRetypeCall : FirTalos.callIndex? sm (.declaration ResidentString.retypeObjectName) = some retypeIdx)
    (hAdapt : FirTalos.function sm ResidentString.ofListFunction = .ok gf)
    (hFound : n.funcs[idx]? = some gf)
    (hAllocRun : Wasm.TerminatesWith {} n allocIdx b [.i32 0]
      (fun st' vs => st' = b1 ∧ vs = [.i32 addr]))
    (hRetypeAdapt : FirTalos.function sm ResidentString.retypeObjectFunction = .ok gRetype)
    (hRetypeFound : n.funcs[retypeIdx]? = some gRetype)
    (hB1Pages : 0 < b1.mem.pages) :
    Wasm.TerminatesWith {} n idx b (.i32 1 :: tail)
      (fun b' out => b' = b1 ∧ out = .i32 addr :: tail) := by
  have hBody := ofList_adapted_body hUnboxCall hEncCall hOomCall hAllocCall hDecCall hRetypeCall hAdapt
  have hSig := FirTalos.Correctness.function_preserves_signature hAdapt
  have hNP : gf.numParams = 1 := by simp [Wasm.Function.numParams, hSig.1, ResidentString.ofListFunction]
  have hNR : gf.results.length = 1 := by simp [hSig.2.2, ResidentString.ofListFunction]
  have hLoc : gf.locals = List.replicate 14 .i32 := by rw [hSig.2.1]; rfl
  refine terminatesWith_of_wp_closed hClosed hFound ?_
  rw [hBody]
  have hInitEq : gf.toLocals ((.i32 1 :: tail).take gf.numParams).reverse =
      { params := [.i32 1], locals := List.replicate 14 (.i32 0), values := [] } := by
    simp [Wasm.Function.toLocals, hNP, hLoc, Wasm.ValueType.zero]
  rw [hInitEq]
  simp only [List.cons_append, List.replicate, Wasm.wp_localGet_cons, Wasm.wp_localSet_cons,
    Wasm.wp_const_cons, Wasm.Locals.get, Wasm.Locals.set?, List.length_cons, List.length_nil,
    Nat.reduceAdd, Nat.reduceSub, Nat.reduceLT, ↓reduceIte,
    List.getElem?_cons_zero, List.set_cons_zero, List.set_cons_succ]
  -- Loop 1 terminates immediately on `[]` (tagged 1)
  refine Wasm.wp_loop_cons (fun st sl => b = st ∧ sl =
      { params := [.i32 1],
        locals := [.i32 1, .i32 0, .i32 0, .i32 0, .i32 0, .i32 0, .i32 0, .i32 0, .i32 0,
          .i32 0, .i32 0, .i32 0, .i32 0, .i32 0], values := [] })
    (fun _ _ => 0) ⟨rfl, rfl⟩ ?_
  rintro st sl ⟨rfl, rfl⟩
  simp only [Wasm.wp_localGet_cons, Wasm.wp_const_cons, Wasm.wp_and_cons, Wasm.Locals.get,
    List.length_cons, List.length_nil, Nat.reduceAdd, Nat.reduceSub, Nat.reduceLT, ↓reduceIte,
    List.getElem?_cons_zero]
  apply Wasm.wp_iff_cons rfl; rw [ite_eq_left (by decide)]
  simp only [Wasm.wp_localGet_cons, Wasm.wp_const_cons, Wasm.wp_eq_cons, Wasm.Locals.get,
    List.length_cons, List.length_nil, Nat.reduceAdd, Nat.reduceSub, Nat.reduceLT, ↓reduceIte,
    List.getElem?_cons_zero]
  apply Wasm.wp_iff_cons rfl; rw [ite_eq_right (by decide)]
  simp only [Wasm.wp_nil, List.take_zero, List.drop_zero, List.nil_append,
    List.length_cons, List.length_nil,
    Nat.reduceAdd, Nat.reduceSub, Nat.reduceLT, ↓reduceIte, List.getElem?_cons_succ]
  refine Wasm.wp_call_tw hAllocRun ?_; rintro st' _ ⟨hEq, rfl⟩; subst st'
  simp only [Wasm.wp_localSet_cons, Wasm.wp_localGet_cons, Wasm.wp_const_cons, Wasm.wp_add_cons,
    Wasm.Locals.set?, Wasm.Locals.get, List.length_cons, List.length_nil,
    Nat.reduceAdd, Nat.reduceSub, Nat.reduceLT, ↓reduceIte,
    List.set_cons_zero, List.set_cons_succ, List.getElem?_cons_zero, List.getElem?_cons_succ]
  -- Loop 2 terminates immediately on `[]` (tagged 1)
  refine Wasm.wp_loop_cons (fun st sl => b1 = st ∧ sl =
      { params := [.i32 1],
        locals := [.i32 1, .i32 0, .i32 0, .i32 0, .i32 0, .i32 0, .i32 0, .i32 0, .i32 0,
          .i32 0, .i32 0, .i32 addr, .i32 (UInt32.ofNat headerBytes + addr), .i32 1], values := [] })
    (fun _ _ => 0) ⟨rfl, rfl⟩ ?_
  rintro st sl ⟨rfl, rfl⟩
  simp only [Wasm.wp_localGet_cons, Wasm.wp_const_cons, Wasm.wp_and_cons, Wasm.Locals.get,
    List.length_cons, List.length_nil, Nat.reduceAdd, Nat.reduceSub, Nat.reduceLT, ↓reduceIte,
    List.getElem?_cons_zero]
  apply Wasm.wp_iff_cons rfl; rw [ite_eq_left (by decide)]
  simp only [Wasm.wp_localGet_cons, Wasm.wp_const_cons, Wasm.wp_eq_cons, Wasm.Locals.get,
    List.length_cons, List.length_nil, Nat.reduceAdd, Nat.reduceSub, Nat.reduceLT, ↓reduceIte,
    List.getElem?_cons_zero]
  apply Wasm.wp_iff_cons rfl; rw [ite_eq_right (by decide)]
  simp only [Wasm.wp_nil, List.take_zero, List.drop_zero, List.nil_append,
    List.length_cons, List.length_nil,
    Nat.reduceAdd, Nat.reduceSub, Nat.reduceLT, ↓reduceIte, List.getElem?_cons_zero,
    List.getElem?_cons_succ]
  refine Wasm.wp_call_tw (stringRetypeObject_runs hClosed hRetypeAdapt hRetypeFound hB1Pages (tail := [])) ?_
  rintro b1' _ ⟨rfl, rfl⟩
  simp only [Wasm.wp_ret_cons, FirTalos.Correctness.FunctionBodyPost, hNP, hNR,
    List.drop_succ_cons, List.drop_zero, List.take_succ_cons, List.take_zero,
    List.cons_append, List.nil_append]
  exact ⟨trivial, trivial⟩

/-- Pass-1 measurement loop of `ResidentString.ofListFunction` computes the exact UTF-8 byte
length `(cs.flatMap String.utf8EncodeChar).length` for ANY resident `ListCharAt` list `cs`,
leaving the entire store unchanged! -/
theorem ofList_measure_loop_wp {n : Wasm.Module} {rest : Wasm.Program}
    {Q : Wasm.Assertion Unit} {b : Wasm.Store Unit}
    {unboxIdx encIdx oomIdx : Nat} {gEnc : Wasm.Function} {sm : Fir.Wasm.Module}
    {w0 w : UInt32} {cs : List Char} {acc : Nat}
    {l2 l3 l4 l5 l6 l7 l8 l9 l11 l12 l13 l14 : Wasm.Value}
    (hClosed : n.imports = [])
    (hEncAdapt : FirTalos.function sm ResidentString.encodeCodePointFunction = .ok gEnc)
    (hEncFound : n.funcs[encIdx]? = some gEnc)
    (hList : ListCharAt b.mem w cs)
    (hUnbox : ∀ (node chWord : UInt32) (c : Char),
      (∃ cs', ListCharAt b.mem node (c :: cs') ∧ b.mem.read32 (node + UInt32.ofNat headerBytes) = chWord) →
      Wasm.TerminatesWith {} n unboxIdx b [.i32 chWord]
        (fun st' vs => st' = b ∧ vs = [.i32 c.val]))
    (hFit : acc + (cs.flatMap String.utf8EncodeChar).length < UInt32.size)
    (hNext : ∀ l3' l4' l5' l6' l7' l8' l9' l11',
      Wasm.wp n rest Q b
        { params := [.i32 w0],
          locals := [.i32 1, l2, l3', l4', l5', l6', l7', l8', l9',
            .i32 (UInt32.ofNat (acc + (cs.flatMap String.utf8EncodeChar).length)), l11', l12, l13, l14],
          values := [] } {}) :
    Wasm.wp n
      (.loop 0 0 [
        .localGet 1, .const 1, .and,
        .iff 0 0
          [.localGet 1, .const 1, .eq, .const 0, .eq, .iff 0 0 [.unreachable] []]
          (requireListConsProg 1 ++ [
            .localGet 1, .load32 (UInt32.ofNat headerBytes), .localSet 3,
            .localGet 3, .call unboxIdx, .localSet 4,
            .localGet 4, .call encIdx,
            .localSet 9, .localSet 8, .localSet 7, .localSet 6, .localSet 5,
            .localGet 10, .localGet 5, .add, .localSet 11,
            .localGet 11, .localGet 10, .ltU, .iff 0 0 [.call oomIdx] [],
            .localGet 11, .localSet 10,
            .localGet 1, .load32 (UInt32.ofNat (headerBytes + objectSlotBytes)), .localSet 1,
            .br 1])] :: rest)
      Q b
      { params := [.i32 w0],
        locals := [.i32 w, l2, l3, l4, l5, l6, l7, l8, l9, .i32 (UInt32.ofNat acc), l11, l12, l13, l14],
        values := [] } {} := by
  let tot := acc + (cs.flatMap String.utf8EncodeChar).length
  let Inv : Wasm.AssertionF Unit := fun st sl =>
    ∃ (w' : UInt32) (cs' : List Char) (acc' : Nat) (l3' l4' l5' l6' l7' l8' l9' l11' : Wasm.Value),
      b = st ∧ ListCharAt b.mem w' cs' ∧
      acc' + (cs'.flatMap String.utf8EncodeChar).length = tot ∧
      sl = { params := [.i32 w0],
             locals := [.i32 w', l2, l3', l4', l5', l6', l7', l8', l9',
               .i32 (UInt32.ofNat acc'), l11', l12, l13, l14],
             values := [] }
  let μ : Wasm.Store Unit → Wasm.Locals → Nat := fun _ sl =>
    match sl.locals[9]? with
    | some (Wasm.Value.i32 a) => tot - a.toNat
    | _ => 0
  refine Wasm.wp_loop_cons Inv μ ⟨w, cs, acc, l3, l4, l5, l6, l7, l8, l9, l11, rfl, hList, rfl, rfl⟩ ?_
  rintro st sl ⟨w', cs', acc', l3', l4', l5', l6', l7', l8', l9', l11', rfl, hL', hSum, rfl⟩
  cases hL' with
  | nil =>
    simp only [List.flatMap_nil, List.length_nil, Nat.add_zero] at hSum
    simp only [Wasm.wp_localGet_cons, Wasm.wp_const_cons, Wasm.wp_and_cons, Wasm.Locals.get,
      List.length_cons, List.length_nil, Nat.reduceAdd, Nat.reduceSub, Nat.reduceLT, ↓reduceIte,
      List.getElem?_cons_zero]
    apply Wasm.wp_iff_cons rfl; rw [ite_eq_left (by decide)]
    simp only [Wasm.wp_localGet_cons, Wasm.wp_const_cons, Wasm.wp_eq_cons, Wasm.Locals.get,
      List.length_cons, List.length_nil, Nat.reduceAdd, Nat.reduceSub, Nat.reduceLT, ↓reduceIte,
      List.getElem?_cons_zero]
    apply Wasm.wp_iff_cons rfl; rw [ite_eq_right (by decide)]
    simp only [Wasm.wp_nil, List.take_zero, List.drop_zero, List.nil_append, hSum]
    exact hNext l3' l4' l5' l6' l7' l8' l9' l11'
  | @cons _ chWord tlWord c csRest hdr hEven hHeader hLive hKind hAlloc hTag hArity hAux2 hAux3 hInPages hHead hTail hRest =>
    have hWPos : 1 ≤ (wasmEncodeChar c).1 := by
      unfold wasmEncodeChar; dsimp only; split <;> [omega; split <;> [omega; split <;> omega]]
    have hWEq : (wasmEncodeChar c).1 = (String.utf8EncodeChar c).length := wasmEncodeChar_width_eq c
    have hSumCons : acc' + (wasmEncodeChar c).1 + (csRest.flatMap String.utf8EncodeChar).length = tot := by
      rw [List.flatMap_cons, List.length_append] at hSum; omega
    have hU32 : UInt32.size = 4294967296 := rfl
    have hObjSlot : objectSlotBytes = 4 := rfl
    have hInHead : ¬ (w'.toNat + (UInt32.ofNat headerBytes).toNat + 4 > b.mem.pages * 65536) := by
      have h32 : (UInt32.ofNat headerBytes).toNat = 32 := by decide
      unfold wasmPageBytes headerBytes at hInPages; rw [hObjSlot] at hInPages; rw [h32]; omega
    have hInTail : ¬ (w'.toNat + (UInt32.ofNat (headerBytes + objectSlotBytes)).toNat + 4 > b.mem.pages * 65536) := by
      have h36 : (UInt32.ofNat (headerBytes + objectSlotBytes)).toNat = 36 := by decide
      unfold wasmPageBytes headerBytes at hInPages; rw [hObjSlot] at hInPages; rw [h36]; omega
    have hAddAcc : UInt32.ofNat (wasmEncodeChar c).1 + UInt32.ofNat acc' =
        UInt32.ofNat (acc' + (wasmEncodeChar c).1) := by
      apply UInt32.toNat_inj.mp
      rw [UInt32.toNat_add, UInt32.toNat_ofNat_of_lt' (by omega), UInt32.toNat_ofNat_of_lt' (by omega),
        UInt32.toNat_ofNat_of_lt' (by omega), Nat.mod_eq_of_lt (by change _ < UInt32.size; omega)]; omega
    have hNoOv : ¬ (UInt32.ofNat (acc' + (wasmEncodeChar c).1) < UInt32.ofNat acc') := by
      change ¬ (UInt32.ofNat _).toNat < (UInt32.ofNat _).toNat
      rw [UInt32.toNat_ofNat_of_lt' (by omega), UInt32.toNat_ofNat_of_lt' (by omega)]; omega
    simp only [Wasm.wp_localGet_cons, Wasm.wp_const_cons, Wasm.wp_and_cons, hEven, Wasm.Locals.get,
      List.length_cons, List.length_nil, Nat.reduceAdd, Nat.reduceSub, Nat.reduceLT, ↓reduceIte,
      List.getElem?_cons_zero]
    apply Wasm.wp_iff_cons rfl; rw [ite_eq_right (by decide)]
    refine wp_requireListCons (listIdx := 1) (w := w') (hdr := hdr)
      (fun _ => rfl) hHeader hLive hKind hAlloc hTag hArity hAux2 hAux3 hInPages ?_
    simp only [Wasm.wp_localGet_cons, Wasm.wp_load32_cons, ite_eq_right hInHead, hHead,
      Wasm.wp_localSet_cons, Wasm.Locals.get, Wasm.Locals.set?, List.length_cons, List.length_nil,
      Nat.reduceAdd, Nat.reduceSub, Nat.reduceLT, ↓reduceIte,
      List.getElem?_cons_zero, List.getElem?_cons_succ, List.set_cons_zero, List.set_cons_succ]
    refine Wasm.wp_call_tw (hUnbox w' chWord c ⟨csRest,
      .cons hEven hHeader hLive hKind hAlloc hTag hArity hAux2 hAux3 hInPages hHead hTail hRest, hHead⟩) ?_
    rintro b' _ ⟨rfl, rfl⟩
    simp only [Wasm.wp_localSet_cons, Wasm.wp_localGet_cons, Wasm.Locals.set?, Wasm.Locals.get,
      List.length_cons, List.length_nil, Nat.reduceAdd, Nat.reduceSub, Nat.reduceLT, ↓reduceIte,
      List.set_cons_zero, List.set_cons_succ, List.getElem?_cons_zero, List.getElem?_cons_succ]
    refine Wasm.wp_call_tw (encodeCodePoint_runs hClosed hEncAdapt hEncFound (c := c) (tail := [])) ?_
    rintro b' _ ⟨rfl, rfl⟩
    simp only [Wasm.wp_localSet_cons, Wasm.wp_localGet_cons, Wasm.wp_add_cons, Wasm.wp_ltU_cons,
      Wasm.Locals.set?, Wasm.Locals.get, List.length_cons, List.length_nil,
      Nat.reduceAdd, Nat.reduceSub, Nat.reduceLT, ↓reduceIte,
      List.set_cons_zero, List.set_cons_succ, List.getElem?_cons_zero, List.getElem?_cons_succ,
      hAddAcc, ite_eq_right hNoOv]
    apply Wasm.wp_iff_cons rfl; rw [ite_eq_right (by decide)]
    simp only [Wasm.wp_nil, List.take_zero, List.drop_zero, List.nil_append,
      Wasm.wp_localGet_cons, Wasm.wp_localSet_cons, Wasm.wp_load32_cons, ite_eq_right hInTail,
      hTail, Wasm.wp_br_cons, Wasm.Locals.get, Wasm.Locals.set?, List.length_cons, List.length_nil,
      Nat.reduceAdd, Nat.reduceSub, Nat.reduceLT, ↓reduceIte,
      List.getElem?_cons_zero, List.getElem?_cons_succ, List.set_cons_zero, List.set_cons_succ]
    refine ⟨⟨tlWord, csRest, acc' + (wasmEncodeChar c).1, _, _, _, _, _, _, _, _,
      rfl, hRest, hSumCons, rfl⟩, ?_⟩
    dsimp only [μ]
    change tot - (UInt32.ofNat (acc' + (wasmEncodeChar c).1)).toNat < tot - (UInt32.ofNat acc').toNat
    rw [UInt32.toNat_ofNat_of_lt' (by omega), UInt32.toNat_ofNat_of_lt' (by omega)]; omega

end FirTalos.Binary.LinkerStringWrite
