import Fir.LeanIR.CoreBodiesStrings
import Batteries.Tactic.OpenPrivate
import Fir.Wasm.Emit.ResidentPlatform
import Fir.Wasm.Emit.ResidentHash
import Fir.Wasm.Emit.ResidentName
import Fir.Wasm.Emit.ResidentScalarBox
import Fir.Wasm.Emit.ResidentLinker
import Fir.Compiler.PrimitiveTable
import FirTalos.Binary.CoreHelperStays
import FirTalos.Binary.ExternalSlots
import FirTalos.Binary.HelperExports
import FirTalos.Binary.HelperStays
import FirTalos.Binary.HostedStoreRel
import FirTalos.Binary.LinkerBox
import FirTalos.Binary.LinkerNatDecision
import FirTalos.Binary.LinkerStringPosRaw
import FirTalos.Binary.LinkerStringRead
import FirTalos.Binary.LinkerUnbox

/-!
# Linked `ResidentPlatform`, `ResidentHash`, `ResidentName`, and `ResidentScalarBox`

Completes binary-linker coverage and semantic/RC auditing for the final 4 small
`Resident*.lean` helper modules in FIR:

1. **`Fir.Wasm.Emit.ResidentPlatform` (`System.Platform.getNumBits`)**:
   - Returns immediate tagged `65 = 2 * 32 + 1` (encoding `32` for FIR's current
     `wasm32-lean32` contract), pure on memory and globals (`b' = b`).
   - Audit note: the code (`65`) and `manifest` (`"wasm32-lean32"`) are consistent
     with FIR's 32-bit target (`WordSize.bits32`); only the top module docstring in
     `ResidentPlatform.lean` still carries stale `wasm32-lean64` text from before
     commit `32fec29bb`.
2. **`Fir.Wasm.Emit.ResidentHash` (`mixHash`, `String.hash`)**:
   - `mixHash` computes `wasmMixHash h k` (exact bit-for-bit match with Lean 4's
     `lean_uint64_mix_hash`, including the `k ^^^ m` step), pure (`b' = b`).
   - `String.hash` validates the `StringAt` header, reads `byteLength`, executes
     MurmurHash64A (seed `11`, multiplier `0xc6a4a7935bd1e995`, shift `47`) over
     all 8-byte little-endian blocks and the trailing `0..7` bytes, and applies the
     final avalanche (`wasmStringHash s`), pure (`b' = b`), matching Lean 4's
     `lean_string_hash` bit-for-bit.
3. **`Fir.Wasm.Emit.ResidentName` (`Lean.Name.beq`)**:
   - Full iterative `NameAt` tree traversal with pointer-equality fast path
     (justified unconditionally by `NameAt.unique`), immediate `Name.anonymous = 1`,
     `Name.str` delegating to `ResidentString.stringDecEqFunction`, and `Name.num`
     delegating to `ResidentBigNumeric.natDecEqFunction` (over arbitrary-limb
     canonical `NatWordRel`), pure (`b' = b`), returning `if n₁ == n₂ then 1 else 0`.
4. **`Fir.Wasm.Emit.ResidentScalarBox` (`UInt32.decEq` + 12 runtime `.box`/`.unbox` ops)**:
   - Proves `UInt32.decEq` (`ResidentScalarBox.uint32DecEqFunction`): pure whenever
     `0 < b.mem.pages` (exact scratch word `[0..4)` save/restore), returning
     `if x = y then 1 else 0`, agreeing with `Fir.Compiler.Primitives.word32Table`.
   - Complements `LinkerBox`, `LinkerUnbox`, and `AllocOpsPlaced` (which already
     prove all 12 runtime `.box`/`.unbox` helpers) with the exact 40-byte
     zero-alignment-padding audit (`headerBytes + boxedPayloadBytes = 40 = align8 40`).

## Audit Summary (Ownership, Overflow, Reuse Padding)
- **Ownership / RC**: all 5 external declarations (`System.Platform.getNumBits`,
  `mixHash`, `String.hash`, `Lean.Name.beq`, `UInt32.decEq`) take only scalar,
  immediate, or borrowed (`@&`) arguments and perform zero heap allocations or
  mutations; no RC release is needed or missing.
- **Reuse padding**: none of the 5 external declarations allocate. All 4 allocating
  heap box helpers in `ResidentScalarBox` (`boxUInt32`, `boxUInt64`,
  `boxUInt64Object`, `boxUSize`) allocate `40 = align8 (32 + 8)` bytes with zero
  alignment padding and explicitly overwrite every byte `[0..40)` (`LinkerBox.writeBoxBytes`).
- **Discrepancies**: ZERO semantic bugs discovered in the emitted Wasm of any of
  these 4 modules.
-/

set_option autoImplicit false

namespace FirTalos.Binary.LinkerMiscResident

open Lean Wasm Fir.LeanIR Fir.Compiler Fir.Compiler.Contract Fir.Compiler.Primitives
open Fir.Wasm Fir.Wasm.Concrete Fir.Wasm.Concrete.SpecHeap Fir.Wasm.Emit
open FirTalos.Concrete FirTalos.Correctness FirTalos.ExecSteps
open FirTalos.Linking FirTalos.Linking.NatDecision
open FirTalos.Binary.HelperStays FirTalos.Binary.CoreHelperStays
open FirTalos.Binary.ExternalSlots
open FirTalos.Binary.HelperExports (Post)
open FirTalos.Binary.LinkerStringPosRaw
open FirTalos.Binary.LinkerStringRead
open FirTalos.Linker (Free)

open Fir.Wasm.Emit.ResidentLinker (applyStep isTailCallStep transform)
open Fir.Wasm.Emit.TailCall (containsDirectSelfTailCall instructionContainsDirectSelfTailCall)
open private free_of_name isHelper_of_name noSelfTail_of_callsNe
  extName_from_bytes
  from FirTalos.Binary.LinkerStringPosRaw
open Fir.LeanIR.CoreBodies (toString_of_parts_2 toString_of_parts_3 toString_of_part)
open FirTalos.Binary.LinkerStringRead (ordCode)

/-! ## Section 1: Pure Semantic Models, `NameAt`, Uniqueness, and Audit Theorems -/

/-- Immediate tagged `Nat` encoding of `32` returned by `ResidentPlatform.function`. -/
def platformNumBitsImmediate : UInt32 := 65

theorem platformNumBits_eq_32 :
    platformNumBitsImmediate =
      UInt32.ofNat (Word32.encodeImmediate 32 (by decide)).value := by
  decide

/-- MurmurHash64A multiplier used by `ResidentHash`. -/
def murmurMultiplier : UInt64 := 0xc6a4a7935bd1e995

/-- Pure specification of `ResidentHash.mixHashFunction` (matches Lean 4's
`lean_uint64_mix_hash` bit-for-bit). -/
def wasmMixHash (h k : UInt64) : UInt64 :=
  let k1 := k * murmurMultiplier
  let k2 := k1 ^^^ (k1 >>> 47)
  let k3 := k2 ^^^ murmurMultiplier
  (h ^^^ k3) * murmurMultiplier

/-- Pure specification of `ResidentHash.finishHash` (MurmurHash64A finalizer). -/
def wasmFinishHash (h : UInt64) : UInt64 :=
  let h1 := (h ^^^ (h >>> 47)) * murmurMultiplier
  h1 ^^^ (h1 >>> 47)

/-- 8-byte little-endian `UInt64` decoded from `bs` at byte index `idx`. -/
def le64OfBytes (bs : ByteArray) (idx : Nat) : UInt64 :=
  (bs.data.getD idx 0).toUInt64 |||
  ((bs.data.getD (idx + 1) 0).toUInt64 <<< 8) |||
  ((bs.data.getD (idx + 2) 0).toUInt64 <<< 16) |||
  ((bs.data.getD (idx + 3) 0).toUInt64 <<< 24) |||
  ((bs.data.getD (idx + 4) 0).toUInt64 <<< 32) |||
  ((bs.data.getD (idx + 5) 0).toUInt64 <<< 40) |||
  ((bs.data.getD (idx + 6) 0).toUInt64 <<< 48) |||
  ((bs.data.getD (idx + 7) 0).toUInt64 <<< 56)

/-- Tail-byte XOR fold of `ResidentHash.hashTail`. -/
def wasmStringHashTail (bs : ByteArray) (idx : Nat) (shift : UInt64) (h : UInt64) : UInt64 :=
  if hlt : idx < bs.size then
    let b : UInt64 := (bs.data[idx]'hlt).toUInt64
    wasmStringHashTail bs (idx + 1) (shift + 8) (h ^^^ (b <<< shift))
  else
    h
termination_by bs.size - idx

/-- 8-byte block loop + tail + finalizer of `ResidentHash.stringHashFunction`. -/
def wasmStringHashBlocks (bs : ByteArray) (idx : Nat) (h : UInt64) : UInt64 :=
  if h8 : 8 ≤ bs.size - idx then
    let k0 := le64OfBytes bs idx
    let k1 := k0 * murmurMultiplier
    let k2 := k1 ^^^ (k1 >>> 47)
    let k3 := k2 * murmurMultiplier
    let h' := (h ^^^ k3) * murmurMultiplier
    wasmStringHashBlocks bs (idx + 8) h'
  else if idx = bs.size then
    wasmFinishHash h
  else
    wasmFinishHash (wasmStringHashTail bs idx 0 h * murmurMultiplier)
termination_by bs.size - idx

/-- Pure specification of `ResidentHash.stringHashFunction` (MurmurHash64A with seed `11`,
matching Lean 4's `lean_string_hash` bit-for-bit). -/
def wasmStringHash (s : String) : UInt64 :=
  let h0 : UInt64 := 11 ^^^ (UInt64.ofNat s.utf8ByteSize * murmurMultiplier)
  wasmStringHashBlocks s.toByteArray 0 h0

/-- Exact agreement of `ResidentScalarBox.uint32DecEqFunction`'s result with
`Fir.Compiler.Primitives.word32Table ``UInt32.decEq`. -/
theorem uint32DecEq_matches_word32Table (x y : UInt32) :
    (word32Table ``UInt32.decEq).bind
        (· [Content.scalar (.uint32 x), Content.scalar (.uint32 y)]) =
      some (Content.scalar (.uint8 (if x = y then 1 else 0))) := by
  change fn2 (fun a b : UInt32 => decide (a = b)) [Leaf.give x, Leaf.give y] = _
  rw [fn2_give]
  by_cases h : x = y <;> simp [Leaf.give, h]

/-- Audit theorem: all 4 heap-allocating scalar boxes in `ResidentScalarBox`
(`boxUInt32`, `boxUInt64`, `boxUInt64Object`, `boxUSize`) allocate exactly
`40 = align8 (headerBytes + boxedPayloadBytes)` bytes with zero trailing alignment
padding, and `LinkerBox.writeBoxBytes` explicitly initializes every byte `[0..40)`. -/
theorem boxedScalar_no_reuse_padding :
    headerBytes + boxedPayloadBytes = 40 ∧
    align8 (headerBytes + boxedPayloadBytes) = headerBytes + boxedPayloadBytes := by
  decide

/-- Live 2-object-field constructor header for a `Lean.Name.str` or `Lean.Name.num` node
at heap address `addr` in Talos linear memory `mem`. -/
structure NameNodeAt (mem : Wasm.Mem) (addr : Word32) (tag : UInt32)
    (preW compW : UInt32) : Prop where
  base : heapBase ≤ addr.value
  aligned : addr.value % target.heapAlignment = 0
  inAddrSpace : addr.value + headerBytes + 2 * objectSlotBytes ≤ UInt32.size
  inPages : addr.value + headerBytes + 2 * objectSlotBytes ≤ mem.pages * wasmPageBytes
  kind : mem.read32 (UInt32.ofNat addr.value + UInt32.ofNat headerKindOffset) =
    ObjectKind.constructor.code
  live : (mem.read32 (UInt32.ofNat addr.value + UInt32.ofNat headerFlagsOffset) &&& liveFlag) ≠ 0
  aux0 : mem.read32 (UInt32.ofNat addr.value + UInt32.ofNat headerAux0Offset) = tag
  aux1 : mem.read32 (UInt32.ofNat addr.value + UInt32.ofNat headerAux1Offset) = 2
  slot0 : mem.read32 (UInt32.ofNat addr.value + UInt32.ofNat headerBytes) = preW
  slot1 : mem.read32 (UInt32.ofNat addr.value + UInt32.ofNat (headerBytes + objectSlotBytes)) = compW

/-- Inductive physical representation of a `Lean.Name` tree in `(s, mem)` matching
`ResidentName.beqFunction`. -/
inductive NameAt (s : MemoryState) (mem : Wasm.Mem) : UInt32 → Name → Prop where
  | anonymous : NameAt s mem 1 .anonymous
  | str {addr strW : Word32} {preW : UInt32} {pre : Name} {str : String}
      (node : NameNodeAt mem addr 1 preW (UInt32.ofNat strW.value))
      (hPre : NameAt s mem preW pre)
      (hStr : StringAt mem strW str) :
      NameAt s mem (UInt32.ofNat addr.value) (.str pre str)
  | num {addr : Word32} {preW numW : UInt32} {pre : Name} {k : Nat}
      (node : NameNodeAt mem addr 2 preW numW)
      (hPre : NameAt s mem preW pre)
      (hNum : NatWordRel s numW k) :
      NameAt s mem (UInt32.ofNat addr.value) (.num pre k)

theorem StringAt.unique {mem : Wasm.Mem} {w : Word32} {s₁ s₂ : String}
    (h1 : StringAt mem w s₁) (h2 : StringAt mem w s₂) : s₁ = s₂ := by
  obtain ⟨hdr1, h1⟩ := h1
  obtain ⟨hdr2, h2⟩ := h2
  have hLenU : UInt32.ofNat s₁.utf8ByteSize = UInt32.ofNat s₂.utf8ByteSize := by
    have w1 := h1.headerAt.word 5 hdr1.aux1 rfl
    have w2 := h2.headerAt.word 5 hdr2.aux1 rfl
    rw [h1.len] at w1; rw [h2.len] at w2
    exact w1.symm.trans w2
  have hLen : s₁.utf8ByteSize = s₂.utf8ByteSize := by
    have hU : UInt32.size = 4294967296 := rfl
    have h1lt : s₁.utf8ByteSize < UInt32.size := by
      have := h1.lenFits; unfold headerBytes target at this; simp at this; omega
    have h2lt : s₂.utf8ByteSize < UInt32.size := by
      have := h2.lenFits; unfold headerBytes target at this; simp at this; omega
    have := congrArg UInt32.toNat hLenU
    rwa [UInt32.toNat_ofNat_of_lt' h1lt, UInt32.toNat_ofNat_of_lt' h2lt] at this
  have hBA : s₁.toByteArray = s₂.toByteArray := by
    apply ByteArray.ext
    apply Array.ext
    · have h1s : s₁.toByteArray.size = s₁.utf8ByteSize := String.size_toByteArray
      have h2s : s₂.toByteArray.size = s₂.utf8ByteSize := String.size_toByteArray
      change s₁.toByteArray.size = s₂.toByteArray.size
      omega
    · intro i hi1 hi2
      have hi : i < s₁.utf8ByteSize := by
        have h1s : s₁.toByteArray.size = s₁.utf8ByteSize := String.size_toByteArray
        change i < s₁.toByteArray.size at hi1; omega
      have hi' : i < s₂.utf8ByteSize := by omega
      have b1 := h1.byteAt i hi
      have b2 := h2.byteAt i hi'
      exact b1.symm.trans b2
  exact String.toByteArray_inj.mp hBA

private theorem naturalLimbs_inj {n₁ n₂ : Nat} (h : naturalLimbs n₁ = naturalLimbs n₂) :
    n₁ = n₂ := by
  rw [← naturalLimbs_value n₁, ← naturalLimbs_value n₂, h]

private theorem word32_eq_of_value {a b : Word32} (h : a.value = b.value) : a = b := by
  cases a; cases b; simp only at h; subst h; rfl

private theorem addr_even_of_readLiveHeader {s : MemoryState} {addr : Word32} {hdr : Header}
    (hr : s.readLiveHeader addr = .ok hdr) : addr.value % 2 = 0 := by
  have hCls : addr.classify = .heap := by
    unfold MemoryState.readLiveHeader at hr
    cases hC : addr.classify <;> simp [hC, Bind.bind, Except.bind] at hr
    rfl
  unfold Word32.classify at hCls
  split at hCls; · cases hCls
  split at hCls; · cases hCls
  split at hCls; · omega
  cases hCls

theorem NatWordRel.unique {s : MemoryState} {w : UInt32} {n₁ n₂ : Nat}
    (h1 : NatWordRel s w n₁) (h2 : NatWordRel s w n₂) : n₁ = n₂ := by
  have hU : UInt32.size = 4294967296 := rfl
  have hMax : Fir.LeanIR.Impure.maxTaggedPayload = 2147483647 := rfl
  generalize hW : w = w' at h2
  cases h1 with
  | immediate n₁ hn₁ =>
    cases h2 with
    | immediate n₂ hn₂ =>
      have h1lt : n₁ * 2 + 1 < UInt32.size := by omega
      have h2lt : n₂ * 2 + 1 < UInt32.size := by omega
      have hNat := congrArg UInt32.toNat hW
      unfold Word32.encodeImmediate at hNat
      simp only at hNat
      rw [UInt32.toNat_ofNat_of_lt' h1lt, UInt32.toNat_ofNat_of_lt' h2lt] at hNat
      omega
    | heap addr₂ n₂ hdr₂ adm₂ =>
      exfalso
      have hEv := addr_even_of_readLiveHeader adm₂.headerRead
      have h1lt : n₁ * 2 + 1 < UInt32.size := by omega
      have h2lt : addr₂.value < UInt32.size := by simpa [wordModulus, UInt32.size] using addr₂.isLt
      have hNat := congrArg UInt32.toNat hW
      unfold Word32.encodeImmediate at hNat
      simp only at hNat
      rw [UInt32.toNat_ofNat_of_lt' h1lt, UInt32.toNat_ofNat_of_lt' h2lt] at hNat
      omega
  | heap addr₁ n₁ hdr₁ adm₁ =>
    cases h2 with
    | immediate n₂ hn₂ =>
      exfalso
      have hEv := addr_even_of_readLiveHeader adm₁.headerRead
      have h1lt : addr₁.value < UInt32.size := by simpa [wordModulus, UInt32.size] using addr₁.isLt
      have h2lt : n₂ * 2 + 1 < UInt32.size := by omega
      have hNat := congrArg UInt32.toNat hW
      unfold Word32.encodeImmediate at hNat
      simp only at hNat
      rw [UInt32.toNat_ofNat_of_lt' h1lt, UInt32.toNat_ofNat_of_lt' h2lt] at hNat
      omega
    | heap addr₂ n₂ hdr₂ adm₂ =>
      have hAddr : addr₁ = addr₂ := by
        apply word32_eq_of_value
        have h1lt : addr₁.value < UInt32.size := by simpa [wordModulus, UInt32.size] using addr₁.isLt
        have h2lt : addr₂.value < UInt32.size := by simpa [wordModulus, UInt32.size] using addr₂.isLt
        have hNat := congrArg UInt32.toNat hW
        rwa [UInt32.toNat_ofNat_of_lt' h1lt, UInt32.toNat_ofNat_of_lt' h2lt] at hNat
      subst hAddr
      have hHdr : hdr₁ = hdr₂ := by
        have := adm₁.headerRead.symm.trans adm₂.headerRead
        exact Except.ok.inj this
      subst hHdr
      have hLen : (naturalLimbs n₁).length = (naturalLimbs n₂).length :=
        adm₁.limbCount.symm.trans adm₂.limbCount
      apply naturalLimbs_inj
      apply List.ext_getElem hLen
      intro i hi1 hi2
      have hL1 := adm₁.limbAt i (naturalLimbs n₁)[i] (List.getElem?_eq_getElem hi1)
      have hL2 := adm₂.limbAt i (naturalLimbs n₂)[i] (List.getElem?_eq_getElem hi2)
      exact Except.ok.inj (hL1.symm.trans hL2)

private theorem nameNode_addr_even {mem : Wasm.Mem} {addr : Word32} {tag preW compW : UInt32}
    (node : NameNodeAt mem addr tag preW compW) :
    (UInt32.ofNat addr.value &&& 1) = 0 := by
  have hLt : addr.value < UInt32.size := by simpa [wordModulus, UInt32.size] using addr.isLt
  have hNat : (UInt32.ofNat addr.value).toNat = addr.value := UInt32.toNat_ofNat_of_lt' hLt
  have hMod : addr.value % 8 = 0 := node.aligned
  apply UInt32.toNat_inj.mp
  rw [UInt32.toNat_and, hNat]
  change (addr.value &&& 1) = 0
  rw [Nat.and_one_is_mod]
  omega

/-- Physical pointer uniqueness of `NameAt`: if the same Wasm `i32` word represents
both `n₁` and `n₂`, then `n₁ = n₂`. This unconditionally justifies the `left == right`
pointer-equality fast path in `ResidentName.beqFunction`. -/
theorem NameAt.unique {s : MemoryState} {mem : Wasm.Mem} {w : UInt32} {n₁ n₂ : Name}
    (h1 : NameAt s mem w n₁) (h2 : NameAt s mem w n₂) : n₁ = n₂ := by
  induction h1 generalizing n₂ with
  | anonymous =>
    generalize hW : (1 : UInt32) = w' at h2
    cases h2 with
    | anonymous => rfl
    | str node _ _ =>
      have hEv := nameNode_addr_even node
      rw [← hW] at hEv; exact absurd hEv (by decide)
    | num node _ _ =>
      have hEv := nameNode_addr_even node
      rw [← hW] at hEv; exact absurd hEv (by decide)
  | str node1 hPre1 hStr1 ih =>
    rename_i addr1 strW1 preW1 pre1 s1
    generalize hW : UInt32.ofNat addr1.value = w' at h2
    cases h2 with
    | anonymous =>
      have hEv := nameNode_addr_even node1
      rw [hW] at hEv; exact absurd hEv (by decide)
    | str node2 hPre2 hStr2 =>
      rename_i addr2 strW2 preW2 pre2 s2
      have hPreW : preW1 = preW2 := by
        rw [← node1.slot0, ← node2.slot0, hW]
      have hCompW : UInt32.ofNat strW1.value = UInt32.ofNat strW2.value := by
        rw [← node1.slot1, ← node2.slot1, hW]
      have hStrW : strW1 = strW2 := by
        apply word32_eq_of_value
        have h1lt : strW1.value < UInt32.size := by simpa [wordModulus, UInt32.size] using strW1.isLt
        have h2lt : strW2.value < UInt32.size := by simpa [wordModulus, UInt32.size] using strW2.isLt
        have hNat := congrArg UInt32.toNat hCompW
        rwa [UInt32.toNat_ofNat_of_lt' h1lt, UInt32.toNat_ofNat_of_lt' h2lt] at hNat
      subst hPreW; subst hStrW
      rw [ih hPre2, StringAt.unique hStr1 hStr2]
    | num node2 _ _ =>
      have hTag : (1 : UInt32) = 2 := by
        rw [← node1.aux0, ← node2.aux0, hW]
      exact absurd hTag (by decide)
  | num node1 hPre1 hNum1 ih =>
    rename_i addr1 preW1 numW1 pre1 k1
    generalize hW : UInt32.ofNat addr1.value = w' at h2
    cases h2 with
    | anonymous =>
      have hEv := nameNode_addr_even node1
      rw [hW] at hEv; exact absurd hEv (by decide)
    | str node2 _ _ =>
      have hTag : (2 : UInt32) = 1 := by
        rw [← node1.aux0, ← node2.aux0, hW]
      exact absurd hTag (by decide)
    | num node2 hPre2 hNum2 =>
      rename_i addr2 preW2 numW2 pre2 k2
      have hPreW : preW1 = preW2 := by
        rw [← node1.slot0, ← node2.slot0, hW]
      have hCompW : numW1 = numW2 := by
        rw [← node1.slot1, ← node2.slot1, hW]
      subst hPreW; subst hCompW
      rw [ih hPre2, NatWordRel.unique hNum1 hNum2]

/-! ## Section 2: Helper Hygiene, Linker Installation, and Full-Pipeline Survival -/

private def isSilentInst : Nat → Fir.Wasm.Instruction → Bool
  | 0, _ => false
  | _ + 1, .call _ => false
  | k + 1, .block _ b => b.all (isSilentInst k)
  | k + 1, .loop _ b => b.all (isSilentInst k)
  | k + 1, .ifElse a b => a.all (isSilentInst k) && b.all (isSilentInst k)
  | _ + 1, _ => true

private theorem calls_false_of_isSilentInst : ∀ (k : Nat) (i : Fir.Wasm.Instruction),
    isSilentInst k i = true → CallsOne (fun _ => False) i
  | 0, _, h => by cases h
  | k + 1, i, h => by
    have listAux : ∀ p : List Fir.Wasm.Instruction,
        p.all (isSilentInst k) = true → Calls (fun _ => False) p := by
      intro p hp
      induction p with
      | nil => rw [Calls]; trivial
      | cons x xs ih =>
        rw [List.all_cons, Bool.and_eq_true] at hp
        rw [Calls]
        exact ⟨calls_false_of_isSilentInst k x hp.1, ih hp.2⟩
    cases i with
    | call _ => rw [isSilentInst] at h; cases h
    | block _ b => rw [isSilentInst] at h; rw [CallsOne]; exact listAux b h
    | loop _ b => rw [isSilentInst] at h; rw [CallsOne]; exact listAux b h
    | ifElse a b =>
      rw [isSilentInst, Bool.and_eq_true] at h
      rw [CallsOne]; exact ⟨listAux a h.1, listAux b h.2⟩
    | _ => simp [CallsOne]

private theorem calls_false_of_silent (k : Nat) (p : List Fir.Wasm.Instruction)
    (h : p.all (isSilentInst k) = true) : Calls (fun _ => False) p := by
  induction p with
  | nil => rw [Calls]; trivial
  | cons x xs ih =>
    rw [List.all_cons, Bool.and_eq_true] at h
    rw [Calls]
    exact ⟨calls_false_of_isSilentInst k x h.1, ih h.2⟩

private def isHelperCallInst : Nat → Fir.Wasm.Instruction → Bool
  | 0, _ => false
  | _ + 1, .call (.declaration d) => isHelper d
  | _ + 1, .call (.runtime _) => false
  | k + 1, .block _ b => b.all (isHelperCallInst k)
  | k + 1, .loop _ b => b.all (isHelperCallInst k)
  | k + 1, .ifElse a b => a.all (isHelperCallInst k) && b.all (isHelperCallInst k)
  | _ + 1, _ => true

private theorem calls_isHelper_of_check : ∀ (k : Nat) (i : Fir.Wasm.Instruction),
    isHelperCallInst k i = true → CallsOne (fun n => isHelper n = true) i
  | 0, _, h => by cases h
  | k + 1, i, h => by
    have listAux : ∀ p : List Fir.Wasm.Instruction,
        p.all (isHelperCallInst k) = true → Calls (fun n => isHelper n = true) p := by
      intro p hp
      induction p with
      | nil => rw [Calls]; trivial
      | cons x xs ih =>
        rw [List.all_cons, Bool.and_eq_true] at hp
        rw [Calls]
        exact ⟨calls_isHelper_of_check k x hp.1, ih hp.2⟩
    cases i with
    | call t =>
      cases t with
      | declaration d => rw [isHelperCallInst] at h; rw [CallsOne]; exact h
      | runtime _ => rw [isHelperCallInst] at h; cases h
    | block _ b => rw [isHelperCallInst] at h; rw [CallsOne]; exact listAux b h
    | loop _ b => rw [isHelperCallInst] at h; rw [CallsOne]; exact listAux b h
    | ifElse a b =>
      rw [isHelperCallInst, Bool.and_eq_true] at h
      rw [CallsOne]; exact ⟨listAux a h.1, listAux b h.2⟩
    | _ => simp [CallsOne]

private theorem calls_isHelper_of_list (k : Nat) (p : List Fir.Wasm.Instruction)
    (h : p.all (isHelperCallInst k) = true) : Calls (fun n => isHelper n = true) p := by
  induction p with
  | nil => rw [Calls]; trivial
  | cons x xs ih =>
    rw [List.all_cons, Bool.and_eq_true] at h
    rw [Calls]
    exact ⟨calls_isHelper_of_check k x h.1, ih h.2⟩

private def isStillInst : Nat → Fir.Wasm.Instruction → Bool
  | 0, _ => false
  | _ + 1, .globalGet _ _ => false
  | _ + 1, .globalSet _ _ => false
  | k + 1, .block _ b => b.all (isStillInst k)
  | k + 1, .loop _ b => b.all (isStillInst k)
  | k + 1, .ifElse a b => a.all (isStillInst k) && b.all (isStillInst k)
  | _ + 1, _ => true

private theorem still_of_check : ∀ (k : Nat) (i : Fir.Wasm.Instruction),
    isStillInst k i = true → ∀ ρ, FirTalos.Linker.reglOne ρ i = i
  | 0, _, h, _ => by cases h
  | k + 1, i, h, ρ => by
    have listAux : ∀ p : List Fir.Wasm.Instruction, p.all (isStillInst k) = true →
        FirTalos.Linker.regl ρ p = p := by
      intro p hp
      induction p with
      | nil => rw [FirTalos.Linker.regl]
      | cons x xs ih =>
        rw [List.all_cons, Bool.and_eq_true] at hp
        rw [FirTalos.Linker.regl, still_of_check k x hp.1 ρ, ih hp.2]
    cases i with
    | globalGet _ _ => rw [isStillInst] at h; cases h
    | globalSet _ _ => rw [isStillInst] at h; cases h
    | block _ b => rw [isStillInst] at h; rw [FirTalos.Linker.reglOne, listAux b h]
    | loop _ b => rw [isStillInst] at h; rw [FirTalos.Linker.reglOne, listAux b h]
    | ifElse a b =>
      rw [isStillInst, Bool.and_eq_true] at h
      rw [FirTalos.Linker.reglOne, listAux a h.1, listAux b h.2]
    | _ => simp [FirTalos.Linker.reglOne]

private theorem still_of_list (k : Nat) (p : List Fir.Wasm.Instruction)
    (h : p.all (isStillInst k) = true) : Still p := by
  intro ρ
  induction p with
  | nil => rw [FirTalos.Linker.regl]
  | cons x xs ih =>
    rw [List.all_cons, Bool.and_eq_true] at h
    rw [FirTalos.Linker.regl, still_of_check k x h.1 ρ, ih h.2]

private def isHelperCallNeInst (self : Name) : Nat → Fir.Wasm.Instruction → Bool
  | 0, _ => false
  | _ + 1, .call (.declaration d) => isHelper d && d != self
  | _ + 1, .call (.runtime _) => false
  | k + 1, .block _ b => b.all (isHelperCallNeInst self k)
  | k + 1, .loop _ b => b.all (isHelperCallNeInst self k)
  | k + 1, .ifElse a b => a.all (isHelperCallNeInst self k) && b.all (isHelperCallNeInst self k)
  | _ + 1, _ => true

private theorem calls_isHelperNe_of_check (self : Name) : ∀ (k : Nat) (i : Fir.Wasm.Instruction),
    isHelperCallNeInst self k i = true → CallsOne (fun n => isHelper n = true ∧ n ≠ self) i
  | 0, _, h => by cases h
  | k + 1, i, h => by
    have listAux : ∀ p : List Fir.Wasm.Instruction,
        p.all (isHelperCallNeInst self k) = true →
        Calls (fun n => isHelper n = true ∧ n ≠ self) p := by
      intro p hp
      induction p with
      | nil => rw [Calls]; trivial
      | cons x xs ih =>
        rw [List.all_cons, Bool.and_eq_true] at hp
        rw [Calls]
        exact ⟨calls_isHelperNe_of_check self k x hp.1, ih hp.2⟩
    cases i with
    | call t =>
      cases t with
      | declaration d =>
        rw [isHelperCallNeInst, Bool.and_eq_true, bne_iff_ne] at h
        rw [CallsOne]; exact h
      | runtime _ => rw [isHelperCallNeInst] at h; cases h
    | block _ b => rw [isHelperCallNeInst] at h; rw [CallsOne]; exact listAux b h
    | loop _ b => rw [isHelperCallNeInst] at h; rw [CallsOne]; exact listAux b h
    | ifElse a b =>
      rw [isHelperCallNeInst, Bool.and_eq_true] at h
      rw [CallsOne]; exact ⟨listAux a h.1, listAux b h.2⟩
    | _ => simp [CallsOne]

private theorem calls_isHelperNe_of_list (self : Name) (k : Nat) (p : List Fir.Wasm.Instruction)
    (h : p.all (isHelperCallNeInst self k) = true) :
    Calls (fun n => isHelper n = true ∧ n ≠ self) p := by
  induction p with
  | nil => rw [Calls]; trivial
  | cons x xs ih =>
    rw [List.all_cons, Bool.and_eq_true] at h
    rw [Calls]
    exact ⟨calls_isHelperNe_of_check self k x h.1, ih h.2⟩

private theorem settled_of_silent {f : Fir.Wasm.Function}
    (hFree : Free f.name) (hSilent : Calls (fun _ => False) f.body) : Settled f where
  name := hFree.1
  calls := Calls.imp (fun _ h => h.elim) _ hSilent
  tail := noSelfTail_of_callsNe f.body (Calls.imp (fun _ h => h.elim) _ hSilent)

private theorem settled_of_helperNe {f : Fir.Wasm.Function}
    (hFree : Free f.name)
    (hC : Calls (fun n => isHelper n = true ∧ n ≠ f.name) f.body) : Settled f where
  name := hFree.1
  calls := Calls.imp (fun _ h => h.1) _ hC
  tail := noSelfTail_of_callsNe f.body (Calls.imp (fun _ h => h.2) _ hC)

private theorem extName_mixHash : ResidentHash.externalName `mixHash = `fir_ext_mixHash := by
  have hStr : (`mixHash : Name).toString = "mixHash" :=
    toString_of_part "mixHash" (by decide) (by decide) (by decide)
  exact extName_from_bytes `mixHash "mixHash" "fir_ext_mixHash" hStr (by decide) (by decide)

private theorem extName_stringHash : ResidentHash.externalName `String.hash = `fir_ext_String_hash :=
  extName_from_bytes _ _ _ (toString_of_parts_2 "String" "hash"
    (by decide) (by decide) (by decide) (by decide) (by decide) (by decide))
    (by decide) (by decide)

private theorem extName_nameBeq : ResidentName.helperName = `fir_ext_Lean_Name_beq :=
  extName_from_bytes _ _ _ (toString_of_parts_3 "Lean" "Name" "beq"
    (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide))
    (by decide) (by decide)

private theorem extName_stringDecEq : ResidentString.externalName `String.decEq = `fir_ext_String_decEq :=
  extName_from_bytes _ _ _ (toString_of_parts_2 "String" "decEq"
    (by decide) (by decide) (by decide) (by decide) (by decide) (by decide))
    (by decide) (by decide)

private theorem extName_stringCompare :
    ResidentString.externalName `String.compare = `fir_ext_String_compare :=
  extName_from_bytes _ _ _ (toString_of_parts_2 "String" "compare"
    (by decide) (by decide) (by decide) (by decide) (by decide) (by decide))
    (by decide) (by decide)

private theorem extName_natDecEq :
    ResidentBigNumeric.externalName `Nat.decEq = `fir_big_ext_Nat_decEq := by
  have hStr : (`Nat.decEq : Name).toString = "Nat.decEq" :=
    toString_of_parts_2 "Nat" "decEq"
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
  have hA : ∀ c ∈ ("Nat.decEq" : String).toList, c.toNat < 128 := by
    intro c hc
    exact of_decide_eq_true (List.all_eq_true.mp (by decide : ("Nat.decEq" : String).toList.all (fun x => x.toNat < 128) = true) c hc)
  unfold ResidentBigNumeric.externalName
  rw [hStr, replace_dot_ascii "Nat.decEq" hA]
  decide

/-- Hygiene bundle for `ResidentPlatform.function`: `isHelper`, `Calls (fun _ => False)`,
`Free`, `Still`, `Settled`. -/
theorem platform_hygiene :
    isHelper ResidentPlatform.function.name = true ∧
    Calls (fun _ => False) ResidentPlatform.function.body ∧
    Free ResidentPlatform.function.name ∧
    Still ResidentPlatform.function.body ∧
    Settled ResidentPlatform.function := by
  have hCalls : Calls (fun _ => False) ResidentPlatform.function.body :=
    calls_false_of_silent 4 _ (by decide)
  have hFree : Free ResidentPlatform.function.name :=
    free_of_name _ "fir_ext_System_Platform_getNumBits" rfl (by decide) (by decide_names) (by decide)
  exact ⟨isHelper_of_name _ "fir_ext_System_Platform_getNumBits" rfl (by decide) (by decide_names),
    hCalls, hFree, still_of_list 4 _ (by decide), settled_of_silent hFree hCalls⟩

/-- Hygiene bundle for `ResidentHash.mixHashFunction`: `isHelper`, `Calls (fun _ => False)`,
`Free`, `Still`, `Settled`. -/
theorem mixHash_hygiene :
    isHelper ResidentHash.mixHashFunction.name = true ∧
    Calls (fun _ => False) ResidentHash.mixHashFunction.body ∧
    Free ResidentHash.mixHashFunction.name ∧
    Still ResidentHash.mixHashFunction.body ∧
    Settled ResidentHash.mixHashFunction := by
  have hCalls : Calls (fun _ => False) ResidentHash.mixHashFunction.body :=
    calls_false_of_silent 4 _ (by decide)
  have hFree : Free ResidentHash.mixHashFunction.name :=
    free_of_name _ "fir_ext_mixHash" extName_mixHash (by decide) (by decide) (by decide)
  exact ⟨isHelper_of_name _ "fir_ext_mixHash" extName_mixHash (by decide) (by decide),
    hCalls, hFree, still_of_list 4 _ (by decide), settled_of_silent hFree hCalls⟩

/-- Hygiene bundle for `ResidentScalarBox.uint32DecEqFunction`: `isHelper`,
`Calls (fun _ => False)`, `Free`, `Still`, `Settled`. -/
theorem uint32DecEq_hygiene :
    isHelper ResidentScalarBox.uint32DecEqFunction.name = true ∧
    Calls (fun _ => False) ResidentScalarBox.uint32DecEqFunction.body ∧
    Free ResidentScalarBox.uint32DecEqFunction.name ∧
    Still ResidentScalarBox.uint32DecEqFunction.body ∧
    Settled ResidentScalarBox.uint32DecEqFunction := by
  have hCalls : Calls (fun _ => False) ResidentScalarBox.uint32DecEqFunction.body :=
    calls_false_of_silent 4 _ (by decide)
  have hFree : Free ResidentScalarBox.uint32DecEqFunction.name :=
    free_of_name _ "fir_ext_UInt32_decEq" rfl (by decide) (by decide_names) (by decide)
  exact ⟨isHelper_of_name _ "fir_ext_UInt32_decEq" rfl (by decide) (by decide_names),
    hCalls, hFree, still_of_list 4 _ (by decide), settled_of_silent hFree hCalls⟩

/-- Hygiene bundle for `ResidentHash.stringHashFunction`: `isHelper`, calls only helpers
(`validateName`, `byteLengthName`), `Free`, `Still`, `Settled`. -/
theorem stringHash_hygiene :
    isHelper ResidentHash.stringHashFunction.name = true ∧
    Calls (fun n => isHelper n = true) ResidentHash.stringHashFunction.body ∧
    Free ResidentHash.stringHashFunction.name ∧
    Still ResidentHash.stringHashFunction.body ∧
    Settled ResidentHash.stringHashFunction := by
  have hNe : Calls (fun n => isHelper n = true ∧ n ≠ ResidentHash.stringHashFunction.name)
      ResidentHash.stringHashFunction.body := by
    have hNm : ResidentHash.stringHashFunction.name = `fir_ext_String_hash := extName_stringHash
    rw [hNm]
    exact calls_isHelperNe_of_list _ 8 _ (by decide +kernel)
  have hFree : Free ResidentHash.stringHashFunction.name :=
    free_of_name _ "fir_ext_String_hash" extName_stringHash (by decide) (by decide) (by decide)
  exact ⟨isHelper_of_name _ "fir_ext_String_hash" extName_stringHash (by decide) (by decide),
    Calls.imp (fun _ h => h.1) _ hNe, hFree,
    still_of_list 8 _ (by decide), settled_of_helperNe hFree hNe⟩

open private compareCurrentComponent validateNode returnDecision trapUnlessTrue trapWhenTrue equalsConst
  from Fir.Wasm.Emit.ResidentName in
/-- Hygiene bundle for `ResidentName.beqFunction`: `isHelper`, calls only helpers
(`String.decEq`, `Nat.decEq`), `Free`, `Still`, `Settled`. -/
theorem nameBeq_hygiene :
    isHelper ResidentName.beqFunction.name = true ∧
    Calls (fun n => isHelper n = true) ResidentName.beqFunction.body ∧
    Free ResidentName.beqFunction.name ∧
    Still ResidentName.beqFunction.body ∧
    Settled ResidentName.beqFunction := by
  have hNe : Calls (fun n => isHelper n = true ∧ n ≠ ResidentName.beqFunction.name)
      ResidentName.beqFunction.body := by
    have hNm : ResidentName.beqFunction.name = `fir_ext_Lean_Name_beq := extName_nameBeq
    have hBody : ResidentName.beqFunction.body.all (isHelperCallNeInst `fir_ext_Lean_Name_beq 8) = true := by
      unfold ResidentName.beqFunction compareCurrentComponent validateNode returnDecision
        trapUnlessTrue trapWhenTrue equalsConst
      have hH1 : isHelper `fir_ext_String_decEq = true :=
        isHelper_of_name _ "fir_ext_String_decEq" rfl (by decide) (by decide_names)
      have hH2 : isHelper `fir_big_ext_Nat_decEq = true :=
        isHelper_of_name _ "fir_big_ext_Nat_decEq" rfl (by decide) (by decide_names)
      simp only [extName_stringDecEq, extName_natDecEq, List.all_cons, List.all_append,
        isHelperCallNeInst, hH1, hH2, Bool.and_true, Bool.true_and, List.all_nil]
      decide
    rw [hNm]
    exact calls_isHelperNe_of_list _ 8 _ hBody
  have hFree : Free ResidentName.beqFunction.name :=
    free_of_name _ "fir_ext_Lean_Name_beq" extName_nameBeq (by decide) (by decide) (by decide)
  exact ⟨isHelper_of_name _ "fir_ext_Lean_Name_beq" extName_nameBeq (by decide) (by decide),
    Calls.imp (fun _ h => h.1) _ hNe, hFree,
    still_of_list 8 _ (by decide), settled_of_helperNe hFree hNe⟩

/-- Closed helper group for `String.hash` (its own body plus the 3 `ResidentString`
internal helpers installed by `ResidentString.ensureHelpers`). -/
def stringHashGroup : List Fir.Wasm.Function := [
  ResidentHash.stringHashFunction,
  ResidentString.validateFunction,
  ResidentString.byteLengthFunction,
  ResidentString.expectedAllocationFunction]

theorem stringHashGroup_isGroup :
    ∀ f ∈ stringHashGroup,
      isHelper f.name = true ∧
      Calls (fun n => isHelper n = true) f.body ∧
      Free f.name ∧ Still f.body ∧ Settled f := by
  intro f hf
  simp only [stringHashGroup, List.mem_cons, List.not_mem_nil, or_false] at hf
  rcases hf with rfl | rfl | rfl | rfl
  · exact stringHash_hygiene
  · have hNe : Calls (fun n => isHelper n = true ∧ n ≠ ResidentString.validateFunction.name)
        ResidentString.validateFunction.body := calls_isHelperNe_of_list _ 8 _ (by decide +kernel)
    have hFree := free_of_name _ "fir_string_validate" rfl (by decide) (by decide_names) (by decide)
    exact ⟨isHelper_of_name _ "fir_string_validate" rfl (by decide) (by decide_names),
      Calls.imp (fun _ h => h.1) _ hNe, hFree, still_of_list 8 _ (by decide), settled_of_helperNe hFree hNe⟩
  · have hNe : Calls (fun n => isHelper n = true ∧ n ≠ ResidentString.byteLengthFunction.name)
        ResidentString.byteLengthFunction.body := calls_isHelperNe_of_list _ 8 _ (by decide +kernel)
    have hFree := free_of_name _ "fir_string_byte_length" rfl (by decide) (by decide_names) (by decide)
    exact ⟨isHelper_of_name _ "fir_string_byte_length" rfl (by decide) (by decide_names),
      Calls.imp (fun _ h => h.1) _ hNe, hFree, still_of_list 8 _ (by decide), settled_of_helperNe hFree hNe⟩
  · have hNe : Calls (fun n => isHelper n = true ∧ n ≠ ResidentString.expectedAllocationFunction.name)
        ResidentString.expectedAllocationFunction.body := calls_isHelperNe_of_list _ 8 _ (by decide +kernel)
    have hFree := free_of_name _ "fir_string_expected_allocation" rfl (by decide) (by decide_names) (by decide)
    exact ⟨isHelper_of_name _ "fir_string_expected_allocation" rfl (by decide) (by decide_names),
      Calls.imp (fun _ h => h.1) _ hNe, hFree, still_of_list 8 _ (by decide), settled_of_helperNe hFree hNe⟩

/-- Closed helper group for `Lean.Name.beq` (excluding `Nat.decEq`, which is already
proved as a `Group` in `LinkerNatDecision`). -/
def nameBeqStringGroup : List Fir.Wasm.Function := [
  ResidentName.beqFunction,
  ResidentString.stringDecEqFunction,
  ResidentString.stringCompareFunction,
  ResidentString.validateFunction,
  ResidentString.byteLengthFunction,
  ResidentString.expectedAllocationFunction]

theorem nameBeqStringGroup_isGroup :
    ∀ f ∈ nameBeqStringGroup,
      isHelper f.name = true ∧
      Calls (fun n => isHelper n = true) f.body ∧
      Free f.name ∧ Still f.body ∧ Settled f := by
  intro f hf
  simp only [nameBeqStringGroup, List.mem_cons, List.not_mem_nil, or_false] at hf
  rcases hf with rfl | rfl | rfl | rfl | rfl | rfl
  · exact nameBeq_hygiene
  · have hNe : Calls (fun n => isHelper n = true ∧ n ≠ ResidentString.stringDecEqFunction.name)
        ResidentString.stringDecEqFunction.body := by
      have hNm : ResidentString.stringDecEqFunction.name = `fir_ext_String_decEq := extName_stringDecEq
      have hBody : ResidentString.stringDecEqFunction.body.all
          (isHelperCallNeInst `fir_ext_String_decEq 8) = true := by
        have hBodyRaw : ResidentString.stringDecEqFunction.body =
            [.localGet ResidentString.stringDecEqFunction.params[0]!.1,
             .localGet ResidentString.stringDecEqFunction.params[1]!.1,
             .call (.declaration (ResidentString.externalName ``String.compare)),
             .localSet ResidentString.stringDecEqFunction.locals[0]!.1,
             .localGet ResidentString.stringDecEqFunction.locals[0]!.1,
             .i32Const .uint8 1, .i32Eq,
             .localSet ResidentString.stringDecEqFunction.locals[3]!.1,
             .i32Const .uint32 0, .i32Load .uint32 0,
             .localSet ResidentString.stringDecEqFunction.locals[2]!.1,
             .i32Const .uint32 0, .localGet ResidentString.stringDecEqFunction.locals[3]!.1,
             .i32Store .uint32 0,
             .i32Const .uint32 0, .i32Load .uint8 0,
             .localSet ResidentString.stringDecEqFunction.locals[1]!.1,
             .i32Const .uint32 0, .localGet ResidentString.stringDecEqFunction.locals[2]!.1,
             .i32Store .uint32 0,
             .localGet ResidentString.stringDecEqFunction.locals[1]!.1, .ret] := rfl
        rw [hBodyRaw]
        have hHC : isHelper `fir_ext_String_compare = true :=
          isHelper_of_name _ "fir_ext_String_compare" rfl (by decide) (by decide_names)
        simp only [List.all_cons, List.all_nil, isHelperCallNeInst, extName_stringCompare,
          hHC, Bool.and_true, Bool.true_and]
        decide
      rw [hNm]
      exact calls_isHelperNe_of_list _ 8 _ hBody
    have hFree := free_of_name ResidentString.stringDecEqFunction.name "fir_ext_String_decEq"
      extName_stringDecEq (by decide) (by decide) (by decide)
    exact ⟨isHelper_of_name ResidentString.stringDecEqFunction.name "fir_ext_String_decEq"
        extName_stringDecEq (by decide) (by decide),
      Calls.imp (fun _ h => h.1) _ hNe, hFree, still_of_list 8 _ (by decide), settled_of_helperNe hFree hNe⟩
  · have hNe : Calls (fun n => isHelper n = true ∧ n ≠ ResidentString.stringCompareFunction.name)
        ResidentString.stringCompareFunction.body := by
      have hNm : ResidentString.stringCompareFunction.name = `fir_ext_String_compare := extName_stringCompare
      rw [hNm]
      exact calls_isHelperNe_of_list _ 8 _ (by decide +kernel)
    have hFree := free_of_name ResidentString.stringCompareFunction.name "fir_ext_String_compare"
      extName_stringCompare (by decide) (by decide) (by decide)
    exact ⟨isHelper_of_name ResidentString.stringCompareFunction.name "fir_ext_String_compare"
        extName_stringCompare (by decide) (by decide),
      Calls.imp (fun _ h => h.1) _ hNe, hFree, still_of_list 8 _ (by decide), settled_of_helperNe hFree hNe⟩
  · exact stringHashGroup_isGroup _ (by simp [stringHashGroup])
  · exact stringHashGroup_isGroup _ (by simp [stringHashGroup])
  · exact stringHashGroup_isGroup _ (by simp [stringHashGroup])

/-! ### Single-step linker installation theorems -/

private theorem slot_of_rewriter_target {φ : Fir.Wasm.Instruction → Fir.Wasm.Instruction}
    {n t : Name} (w : Rewriter φ)
    (hit : φ (.call (.declaration n)) = .call (.declaration t)) (f : Fir.Wasm.Function) :
    Slot n t f { f with body := f.body.map φ } := by
  intro cells
  refine ⟨⟨cells.name, fun ins hi => ?_⟩, fun j l hj => ?_⟩
  · obtain ⟨x, hx, rfl⟩ := List.mem_map.mp hi
    obtain ⟨lbl, b, rfl⟩ := cells.blocks x hx
    exact ⟨lbl, b.map φ, w.block lbl b⟩
  · rw [List.getElem?_map, hj]
    simp [w.block, hit]

private theorem slots_map_rewriter {φ : Fir.Wasm.Instruction → Fir.Wasm.Instruction}
    {n t : Name} (w : Rewriter φ)
    (hit : φ (.call (.declaration n)) = .call (.declaration t)) (fs : Array Fir.Wasm.Function) :
    Slots n t fs (fs.map fun f => { f with body := f.body.map φ }) := by
  intro i f hf
  refine ⟨{ f with body := f.body.map φ }, ?_, slot_of_rewriter_target w hit f⟩
  rw [Array.getElem?_map, hf]; rfl

private theorem slots_push_right {n t : Name} {a b : Array Fir.Wasm.Function}
    (h : Slots n t a b) (g : Fir.Wasm.Function) : Slots n t a (b.push g) := by
  intro i f hf
  obtain ⟨f', hf', hS⟩ := h i f hf
  have hLt : i < b.size := (Array.getElem?_eq_some_iff.mp hf').1
  exact ⟨f', by rw [Array.getElem?_push_lt hLt]; simpa [Array.getElem?_eq_getElem hLt] using hf', hS⟩

private theorem slots_append_right {n t : Name} {a b : Array Fir.Wasm.Function}
    (h : Slots n t a b) (c : Array Fir.Wasm.Function) : Slots n t a (b ++ c) := by
  intro i f hf
  obtain ⟨f', hf', hS⟩ := h i f hf
  have hLt : i < b.size := (Array.getElem?_eq_some_iff.mp hf').1
  exact ⟨f', by rw [Array.getElem?_append_left hLt]; exact hf', hS⟩

open private checkPrerequisites checkUnreserved from Fir.Wasm.Emit.ResidentString in
open Fir.Wasm.Emit.ResidentString (implementationHelperNames) in
private theorem ensureHelpers_mem {m out : Fir.Wasm.Module} {ds : Array Name}
    (ok : ResidentString.ensureHelpers m ds = .ok out) :
    (∀ fn ∈ m.functions, fn ∈ out.functions) ∧
    (∀ fn ∈ ResidentString.internalFunctions,
      m.functions.any (·.name == ResidentString.validateName) = false → fn ∈ out.functions) ∧
    (∃ g ∈ out.functions, g.name = ResidentString.validateName) ∧
    (∀ fn ∈ ResidentString.externalFunctions,
      (implementationHelperNames ds).contains fn.name = true →
      ∃ g ∈ out.functions, g.name = fn.name ∧
        (m.functions.any (·.name == fn.name) = false → g = fn)) := by
  have hValIn : ResidentString.validateFunction ∈ ResidentString.internalFunctions := by
    simp [ResidentString.internalFunctions]
  have hIntNE : ResidentString.internalFunctions ≠ #[] := fun h => by
    rw [h] at hValIn; simp at hValIn
  unfold ResidentString.ensureHelpers at ok
  simp only [Bind.bind, Except.bind, pure, Except.pure, throw, throwThe, MonadExceptOf.throw] at ok
  by_cases hOf : ds.contains `String.ofList = true
  · rw [ite_eq_left hOf] at ok; cases ok
  · rw [ite_eq_right hOf] at ok
    set internal := if m.functions.any (·.name == ResidentString.validateName) then #[]
      else ResidentString.internalFunctions
    set external := ResidentString.externalFunctions.filter fun fn =>
      (implementationHelperNames ds).contains fn.name && !m.functions.any (·.name == fn.name)
    by_cases hEmp : (internal ++ external).isEmpty = true
    · rw [ite_eq_left hEmp] at ok; cases ok
      have hSz0 : (internal ++ external).size = 0 := by simpa [Array.isEmpty] using hEmp
      have hSzParts : internal.size = 0 ∧ external.size = 0 := by
        rw [Array.size_append] at hSz0; omega
      have hIntEmpty : internal = #[] := Array.eq_empty_of_size_eq_zero hSzParts.1
      have hExtEmpty : external = #[] := Array.eq_empty_of_size_eq_zero hSzParts.2
      have hHasVal : m.functions.any (·.name == ResidentString.validateName) = true := by
        by_contra hF
        have hF' : m.functions.any (·.name == ResidentString.validateName) = false :=
          Bool.eq_false_iff.mpr hF
        have : internal = ResidentString.internalFunctions := by
          dsimp only [internal]; rw [hF']; rfl
        rw [this] at hIntEmpty; exact hIntNE hIntEmpty
      obtain ⟨gv, hgvM, _, _, hgvN⟩ := Array.any_iff_exists.mp hHasVal
      refine ⟨fun _ h => h, fun _ _ hF => (by rw [hHasVal] at hF; cases hF),
        ⟨m.functions[gv]'hgvM, Array.getElem_mem hgvM, beq_iff_eq.mp hgvN⟩, fun fn hfn hReq => ?_⟩
      have hHasFn : m.functions.any (·.name == fn.name) = true := by
        by_contra hF
        have hF' : m.functions.any (·.name == fn.name) = false := Bool.eq_false_iff.mpr hF
        have hIn : fn ∈ external := Array.mem_filter.mpr ⟨hfn, by simp [Array.contains_iff_mem.mp hReq, hF']⟩
        rw [hExtEmpty] at hIn; simp at hIn
      obtain ⟨gf, hgfM, _, _, hgfN⟩ := Array.any_iff_exists.mp hHasFn
      exact ⟨m.functions[gf]'hgfM, Array.getElem_mem hgfM, beq_iff_eq.mp hgfN,
        fun hF => by rw [hHasFn] at hF; cases hF⟩
    · rw [ite_eq_right hEmp] at ok
      cases hPre : checkPrerequisites m with
      | error e => rw [hPre] at ok; cases ok
      | ok _ =>
        rw [hPre] at ok
        cases hUn : checkUnreserved m ((internal ++ external).map (·.name)) with
        | error e => rw [hUn] at ok; cases ok
        | ok _ =>
          rw [hUn] at ok; cases ok
          refine ⟨fun fn hfn => Array.mem_append_left _ hfn, fun fn hfn hNoVal => ?_, ?_, fun fn hfn hReq => ?_⟩
          · apply Array.mem_append_right; apply Array.mem_append_left
            dsimp only [internal]; rw [hNoVal]; exact hfn
          · by_cases hHasVal : m.functions.any (·.name == ResidentString.validateName) = true
            · obtain ⟨gv, hgvM, _, _, hgvN⟩ := Array.any_iff_exists.mp hHasVal
              exact ⟨m.functions[gv]'hgvM, Array.mem_append_left _ (Array.getElem_mem hgvM), beq_iff_eq.mp hgvN⟩
            · have hNoVal : m.functions.any (·.name == ResidentString.validateName) = false :=
                Bool.eq_false_iff.mpr hHasVal
              refine ⟨ResidentString.validateFunction, ?_, rfl⟩
              apply Array.mem_append_right; apply Array.mem_append_left
              dsimp only [internal]; rw [hNoVal]; exact hValIn
          · by_cases hHasFn : m.functions.any (·.name == fn.name) = true
            · obtain ⟨gf, hgfM, _, _, hgfN⟩ := Array.any_iff_exists.mp hHasFn
              exact ⟨m.functions[gf]'hgfM, Array.mem_append_left _ (Array.getElem_mem hgfM), beq_iff_eq.mp hgfN,
                fun hF => by rw [hHasFn] at hF; cases hF⟩
            · have hNoFn : m.functions.any (·.name == fn.name) = false := Bool.eq_false_iff.mpr hHasFn
              refine ⟨fn, ?_, rfl, fun _ => rfl⟩
              apply Array.mem_append_right; apply Array.mem_append_right
              exact Array.mem_filter.mpr ⟨hfn, by simp [Array.contains_iff_mem.mp hReq, hNoFn]⟩

open private rewriteInstruction from Fir.Wasm.Emit.ResidentPlatform in
/-- **`ResidentPlatform` single-step `Installs`:** `.platformAvailable` either leaves
`System.Platform.getNumBits` slots unchanged or installs `ResidentPlatform.function`
(with `Calls (fun _ => False)`) and rewrites all calls to `fir_ext_System_Platform_getNumBits`. -/
theorem platform_step_installs :
    Installs (fun n f => n = ResidentPlatform.declaration ∧ f = ResidentPlatform.function)
      ResidentPlatform.declaration .platformAvailable := by
  have hW : Rewriter rewriteInstruction := Rewriter.mapCalls _ _
  have hHit : rewriteInstruction (.call (.declaration ResidentPlatform.declaration)) =
      .call (.declaration ResidentPlatform.helperName) := by
    simp [rewriteInstruction, Instruction.mapCalls]
  intro m out ok
  unfold applyStep at ok; dsimp only at ok
  have ok' : ResidentPlatform.internalizeAvailable m false = .ok out :=
    CompiledAbi.mapError_ok ok
  have hPost : Post (fun r =>
      Slots ResidentPlatform.declaration ResidentPlatform.declaration m.functions r.functions ∨
      (Slots ResidentPlatform.declaration ResidentPlatform.helperName m.functions r.functions ∧
        ResidentPlatform.function ∈ r.functions))
      (ResidentPlatform.internalizeAvailable m false) := by
    unfold ResidentPlatform.internalizeAvailable ResidentPlatform.internalize
    simp only [Bool.false_eq_true, ite_false]
    post
    · right
      exact ⟨slots_push_right (slots_map_rewriter hW hHit m.functions) _, Array.mem_push_self⟩
    · left; exact Slots.refl _ _
  rcases hPost out ok' with hL | ⟨hSlots, hMem⟩
  · exact .inl hL
  · right
    refine ⟨ResidentPlatform.function, ⟨rfl, rfl⟩, ?_, platform_hygiene.2.1, hSlots⟩
    exact ⟨⟨_, hMem, .refl _⟩, platform_hygiene.2.2.2.2,
      platform_hygiene.2.1.imp (fun _ h => h.elim) _, platform_hygiene.1, by decide⟩

open private rewriteInstruction from Fir.Wasm.Emit.ResidentHash in
open private ensure_slots_id from FirTalos.Binary.LinkerStringRead in
/-- **`ResidentHash.mixHash` single-step `Installs`:** `.hashAvailable` either leaves
`mixHash` slots unchanged or installs `ResidentHash.mixHashFunction` (with
`Calls (fun _ => False)`) and rewrites all calls to `fir_ext_mixHash`. -/
theorem mixHash_step_installs :
    Installs (fun n f => n = `mixHash ∧ f = ResidentHash.mixHashFunction)
      `mixHash .hashAvailable := by
  have hRwW : ∀ ds', Rewriter (rewriteInstruction ds') := fun _ => Rewriter.mapCalls _ _
  intro m out ok
  unfold applyStep at ok; dsimp only at ok
  have ok' : ResidentHash.internalizeAvailable m false = .ok out :=
    CompiledAbi.mapError_ok ok
  have hMixIn : ResidentHash.mixHashFunction ∈ ResidentHash.functions := by
    simp [ResidentHash.functions]
  have hFinish : ∀ (ds : Array Name) (mid : Fir.Wasm.Module) (hFns : Array Fir.Wasm.Function),
      ResidentHash.mixHashFunction ∈ hFns →
      Slots `mixHash `mixHash m.functions mid.functions →
      let linkedFunctions :=
        (mid.functions.map fun f => { f with body := f.body.map (rewriteInstruction ds) }) ++
        hFns.filter fun f => (ds.map ResidentHash.externalName).contains f.name
      Slots `mixHash `mixHash m.functions linkedFunctions ∨
      (Slots `mixHash (ResidentHash.externalName `mixHash) m.functions linkedFunctions ∧
        ResidentHash.mixHashFunction ∈ linkedFunctions) := by
    intro ds mid hFns hMemFns hMid
    dsimp only
    by_cases hIn : ds.contains `mixHash = true
    · right
      have hInM : `mixHash ∈ ds := Array.contains_iff_mem.mp hIn
      have hHit : rewriteInstruction ds (.call (.declaration `mixHash)) =
          .call (.declaration (ResidentHash.externalName `mixHash)) := by
        simp [rewriteInstruction, Instruction.mapCalls, hInM]
      have hMem : ResidentHash.mixHashFunction ∈
          hFns.filter fun fn => (ds.map ResidentHash.externalName).contains fn.name := by
        rw [Array.mem_filter]
        refine ⟨hMemFns, ?_⟩
        rw [Array.contains_iff_mem]
        exact Array.mem_map.mpr ⟨`mixHash, hInM, rfl⟩
      exact ⟨Slots.trans hMid (slots_append_right (slots_map_rewriter (hRwW ds) hHit mid.functions) _),
        Array.mem_append_right _ hMem⟩
    · left
      have hNotM : `mixHash ∉ ds := fun hc => hIn (Array.contains_iff_mem.mpr hc)
      have hHit : rewriteInstruction ds (.call (.declaration `mixHash)) =
          .call (.declaration `mixHash) := by
        simp [rewriteInstruction, Instruction.mapCalls, hNotM]
      exact Slots.trans hMid (slots_append_right (slots_map_rewriter (hRwW ds) hHit mid.functions) _)
  have hPost : Post (fun r =>
      Slots `mixHash `mixHash m.functions r.functions ∨
      (Slots `mixHash (ResidentHash.externalName `mixHash) m.functions r.functions ∧
        ResidentHash.mixHashFunction ∈ r.functions))
      (ResidentHash.internalizeAvailable m false) := by
    unfold ResidentHash.internalizeAvailable
    simp only [Bool.false_eq_true, ite_false]
    generalize hF : ResidentHash.functions = hFns
    rw [hF] at hMixIn
    post
    · left; exact Slots.refl _ _
    · exact hFinish _ _ hFns hMixIn (Post.mapError (ensure_slots_id m #[]) _ (by assumption))
    · exact hFinish _ _ hFns hMixIn (Slots.refl _ _)
  rcases hPost out ok' with hL | ⟨hSlots, hMem⟩
  · exact .inl hL
  · right
    refine ⟨ResidentHash.mixHashFunction, ⟨rfl, rfl⟩, ?_, mixHash_hygiene.2.1, hSlots⟩
    exact ⟨⟨_, hMem, .refl _⟩, mixHash_hygiene.2.2.2.2,
      mixHash_hygiene.2.1.imp (fun _ h => h.elim) _, mixHash_hygiene.1, by decide⟩

open private rewriteInstruction from Fir.Wasm.Emit.ResidentHash in
open private ensure_slots_id from FirTalos.Binary.LinkerStringRead in
/-- **`ResidentHash.String.hash` installation theorem:** when `String.hash` is imported,
`ResidentHash.internalizeAvailable` installs `ResidentHash.stringHashFunction`, ensures
`ResidentString.validateName` (and installs all of `ResidentString.internalFunctions`
when not already present), and rewrites `String.hash` slots to `fir_ext_String_hash`. -/
theorem stringHash_internalizeAvailable_installs {m out : Fir.Wasm.Module}
    (hImp : m.imports.any (·.declaration? == some `String.hash) = true)
    (ok : ResidentHash.internalizeAvailable m false = .ok out) :
    Slots `String.hash (ResidentHash.externalName `String.hash) m.functions out.functions ∧
    ResidentHash.stringHashFunction ∈ out.functions ∧
    (∃ g ∈ out.functions, g.name = ResidentString.validateName) ∧
    (m.functions.any (·.name == ResidentString.validateName) = false →
      ResidentString.validateFunction ∈ out.functions ∧
      ResidentString.byteLengthFunction ∈ out.functions ∧
      ResidentString.expectedAllocationFunction ∈ out.functions) := by
  have hRwW : ∀ ds', Rewriter (rewriteInstruction ds') := fun _ => Rewriter.mapCalls _ _
  set ds := ResidentHash.externalDeclarations.filter fun d =>
    m.imports.any (·.declaration? == some d)
  have hIn : ds.contains `String.hash = true := by
    rw [Array.contains_iff_mem, Array.mem_filter]
    exact ⟨by simp [ResidentHash.externalDeclarations], hImp⟩
  have hNE : ds.isEmpty = false := by
    rw [Bool.eq_false_iff]; intro hE
    have hSz0 : ds.size = 0 := by simpa [Array.isEmpty] using hE
    have hEqE : ds = #[] := Array.eq_empty_of_size_eq_zero hSz0
    have := Array.contains_iff_mem.mp hIn; rw [hEqE] at this; simp at this
  have hInM : `String.hash ∈ ds := Array.contains_iff_mem.mp hIn
  have hHit : rewriteInstruction ds (.call (.declaration `String.hash)) =
      .call (.declaration (ResidentHash.externalName `String.hash)) := by
    simp [rewriteInstruction, Instruction.mapCalls, hInM]
  have hStrHashIn : ResidentHash.stringHashFunction ∈ ResidentHash.functions := by
    simp [ResidentHash.functions]
  have hMapFixed : ∀ (fn : Fir.Wasm.Function),
      Calls (fun n => isHelper n = true) fn.body →
      { fn with body := fn.body.map (rewriteInstruction ds) } = fn := by
    intro fn hC
    have hBody : fn.body.map (rewriteInstruction ds) = fn.body := by
      refine (hRwW ds).fixed ?_ (fun _ h => h.elim) fn.body hC
      intro n hn
      have hNotM : n ∉ ds := by
        intro hMem
        obtain ⟨i, hi, rfl⟩ := Array.mem_iff_getElem.mp hMem
        have hAll := Array.all_eq_true.mp
          (absent_filter Hash_none (fun d => m.imports.any (·.declaration? == some d))) i hi
        change (!isHelper ds[i]) = true at hAll
        rw [hn] at hAll; cases hAll
      simp [rewriteInstruction, Instruction.mapCalls, hNotM]
    cases fn; simp [hBody]
  have hPost : Post (fun r =>
      Slots `String.hash (ResidentHash.externalName `String.hash) m.functions r.functions ∧
      ResidentHash.stringHashFunction ∈ r.functions ∧
      (∃ g ∈ r.functions, g.name = ResidentString.validateName) ∧
      (m.functions.any (·.name == ResidentString.validateName) = false →
        ResidentString.validateFunction ∈ r.functions ∧
        ResidentString.byteLengthFunction ∈ r.functions ∧
        ResidentString.expectedAllocationFunction ∈ r.functions))
      (ResidentHash.internalizeAvailable m false) := by
    unfold ResidentHash.internalizeAvailable
    simp only [Bool.false_eq_true, ite_false]
    generalize hF : ResidentHash.functions = hFns
    rw [hF] at hStrHashIn
    post
    · rename_i _ hEmpty
      change ds.isEmpty = true at hEmpty
      rw [hNE] at hEmpty; cases hEmpty
    · rename_i mid hEns _ _
      have hEnsOk : ResidentString.ensureHelpers m = .ok mid := CompiledAbi.mapError_ok hEns
      have hEM := ensureHelpers_mem hEnsOk
      obtain ⟨gv, hgvM, hgvN⟩ := hEM.2.2.1
      have hHashMem : ResidentHash.stringHashFunction ∈
          hFns.filter fun fn => (ds.map ResidentHash.externalName).contains fn.name := by
        rw [Array.mem_filter]
        refine ⟨hStrHashIn, ?_⟩
        rw [Array.contains_iff_mem]
        exact Array.mem_map.mpr ⟨`String.hash, hInM, rfl⟩
      refine ⟨Slots.trans (ensure_slots_id m #[] mid hEnsOk)
          (slots_append_right (slots_map_rewriter (hRwW ds) hHit mid.functions) _),
        Array.mem_append_right _ hHashMem,
        ⟨{ gv with body := gv.body.map (rewriteInstruction ds) },
          Array.mem_append_left _ (Array.mem_map.mpr ⟨gv, hgvM, rfl⟩), hgvN⟩,
        fun hNoVal => ?_⟩
      have keepFn : ∀ fn ∈ ResidentString.internalFunctions,
          Calls (fun n => isHelper n = true) fn.body →
          fn ∈ (mid.functions.map fun f => { f with body := f.body.map (rewriteInstruction ds) }) ++
            (hFns.filter fun f => (ds.map ResidentHash.externalName).contains f.name) := by
        intro fn hfn hC
        have hMid : fn ∈ mid.functions := hEM.2.1 fn hfn hNoVal
        have hMapped : { fn with body := fn.body.map (rewriteInstruction ds) } ∈
            mid.functions.map fun f => { f with body := f.body.map (rewriteInstruction ds) } :=
          Array.mem_map.mpr ⟨fn, hMid, rfl⟩
        rw [hMapFixed fn hC] at hMapped
        exact Array.mem_append_left _ hMapped
      exact ⟨keepFn ResidentString.validateFunction (by simp [ResidentString.internalFunctions])
          (stringHashGroup_isGroup _ (by simp [stringHashGroup])).2.1,
        keepFn ResidentString.byteLengthFunction (by simp [ResidentString.internalFunctions])
          (stringHashGroup_isGroup _ (by simp [stringHashGroup])).2.1,
        keepFn ResidentString.expectedAllocationFunction (by simp [ResidentString.internalFunctions])
          (stringHashGroup_isGroup _ (by simp [stringHashGroup])).2.1⟩
    · exact absurd hIn (by assumption)
  exact hPost out ok

open private rewriteInstruction from Fir.Wasm.Emit.ResidentName in
open private ensure_slots_id from FirTalos.Binary.LinkerStringRead in
open Fir.Wasm.Emit.ResidentString (implementationHelperNames) in
/-- **`ResidentName.Lean.Name.beq` installation theorem:** when `Lean.Name.beq` is imported,
`ResidentName.internalizeAvailable` installs `ResidentName.beqFunction`, ensures
`String.decEq`, `String.compare`, `validateName`, and `fir_big_ext_Nat_decEq` are present,
and rewrites `Lean.Name.beq` slots to `fir_ext_Lean_Name_beq`. -/
theorem nameBeq_internalizeAvailable_installs {m out : Fir.Wasm.Module}
    (hImp : m.imports.any (·.declaration? == some ResidentName.declaration) = true)
    (ok : ResidentName.internalizeAvailable m false = .ok out) :
    Slots ResidentName.declaration ResidentName.helperName m.functions out.functions ∧
    ResidentName.beqFunction ∈ out.functions ∧
    (∃ g ∈ out.functions, g.name = ResidentString.externalName `String.decEq) ∧
    (∃ g ∈ out.functions, g.name = ResidentString.externalName `String.compare) ∧
    (∃ g ∈ out.functions, g.name = ResidentString.validateName) ∧
    (∃ g ∈ out.functions, g.name = ResidentBigNumeric.externalName `Nat.decEq) := by
  have hRwW : Rewriter rewriteInstruction := Rewriter.mapCalls _ _
  have hHit : rewriteInstruction (.call (.declaration ResidentName.declaration)) =
      .call (.declaration ResidentName.helperName) := by
    simp [rewriteInstruction, Instruction.mapCalls]
  have hFiltNE : (m.imports.filter (·.declaration? == some ResidentName.declaration)).isEmpty = false := by
    rw [Bool.eq_false_iff]; intro hE
    have hSz0 : (m.imports.filter (·.declaration? == some ResidentName.declaration)).size = 0 := by
      simpa [Array.isEmpty] using hE
    have hEqE := Array.eq_empty_of_size_eq_zero hSz0
    obtain ⟨i, hi, _, _, hDec⟩ := Array.any_iff_exists.mp hImp
    have hIn : m.imports[i]'hi ∈ m.imports.filter (·.declaration? == some ResidentName.declaration) :=
      Array.mem_filter.mpr ⟨Array.getElem_mem hi, hDec⟩
    rw [hEqE] at hIn; simp at hIn
  have hImplNames : implementationHelperNames #[`String.decEq] =
      #[`fir_ext_String_decEq, `fir_ext_String_compare] := by
    unfold implementationHelperNames Fir.Wasm.addUnique
    have hMap : (#[`String.decEq] : Array Name).map ResidentString.externalName =
        #[`fir_ext_String_decEq] := by
      apply Array.toList_inj.mp; simp [extName_stringDecEq]
    have h1 : (#[`String.decEq] : Array Name).contains `String.append = false := by simp
    have h2 : (#[`String.decEq] : Array Name).contains `String.push = false := by simp
    have h3 : (#[`String.decEq] : Array Name).contains `String.length = false := by simp
    have h4 : ((#[`String.decEq] : Array Name).contains `String.decEq ||
        (#[`String.decEq] : Array Name).contains `String.decidableLT) = true := by simp
    have h5 : ((#[`String.decEq] : Array Name).contains `String.Pos.next ||
        (#[`String.decEq] : Array Name).contains `String.Pos.Raw.next) = false := by simp
    have h6 : ((#[`String.decEq] : Array Name).contains `String.Pos.Raw.extract ||
        (#[`String.decEq] : Array Name).contains `String.extract) = false := by simp
    have h7 : (#[`String.decEq] : Array Name).contains `String.Pos.Raw.get = false := by simp
    simp only [hMap, h1, h2, h3, h4, h5, h6, h7, Bool.false_eq_true, ↓reduceIte, extName_stringCompare]
    simp
  have hReqDecEq : (implementationHelperNames #[`String.decEq]).contains
      ResidentString.stringDecEqFunction.name = true := by
    change (implementationHelperNames #[`String.decEq]).contains
      (ResidentString.externalName `String.decEq) = true
    rw [hImplNames, extName_stringDecEq]; simp
  have hReqCmp : (implementationHelperNames #[`String.decEq]).contains
      ResidentString.stringCompareFunction.name = true := by
    change (implementationHelperNames #[`String.decEq]).contains
      (ResidentString.externalName `String.compare) = true
    rw [hImplNames, extName_stringCompare]; simp
  have hPost : Post (fun r =>
      Slots ResidentName.declaration ResidentName.helperName m.functions r.functions ∧
      ResidentName.beqFunction ∈ r.functions ∧
      (∃ g ∈ r.functions, g.name = ResidentString.externalName `String.decEq) ∧
      (∃ g ∈ r.functions, g.name = ResidentString.externalName `String.compare) ∧
      (∃ g ∈ r.functions, g.name = ResidentString.validateName) ∧
      (∃ g ∈ r.functions, g.name = ResidentBigNumeric.externalName `Nat.decEq))
      (ResidentName.internalizeAvailable m false) := by
    unfold ResidentName.internalizeAvailable
    simp only [Bool.false_eq_true, ite_false]
    post
    · rename_i hMemOk hEmp
      rw [hFiltNE] at hEmp; cases hEmp
    · rename_i hMemOk _ hSigOk mid hEns hHasNat _
      have hEnsOk : ResidentString.ensureHelpers m #[`String.decEq] = .ok mid :=
        CompiledAbi.mapError_ok hEns
      have hEM := ensureHelpers_mem hEnsOk
      have hDecEqEx := hEM.2.2.2 ResidentString.stringDecEqFunction
        (by simp [ResidentString.externalFunctions]) hReqDecEq
      have hCmpEx := hEM.2.2.2 ResidentString.stringCompareFunction
        (by simp [ResidentString.externalFunctions]) hReqCmp
      obtain ⟨gDec, hgDecM, hgDecN, _⟩ := hDecEqEx
      obtain ⟨gCmp, hgCmpM, hgCmpN, _⟩ := hCmpEx
      obtain ⟨gVal, hgValM, hgValN⟩ := hEM.2.2.1
      have hHasNatT : (mid.functions.any fun x => x.name == ResidentBigNumeric.externalName `Nat.decEq) = true := by
        simpa using hHasNat
      obtain ⟨iNat, hiNat, _, _, hgNatN⟩ := Array.any_iff_exists.mp hHasNatT
      have liftFn : ∀ g ∈ mid.functions, ∀ nm, g.name = nm →
          ∃ g' ∈ (mid.functions.map fun f => { f with body := f.body.map rewriteInstruction }).push
              ResidentName.beqFunction, g'.name = nm := fun g hg nm hnm =>
        ⟨{ g with body := g.body.map rewriteInstruction },
          Array.mem_push_of_mem _ (Array.mem_map.mpr ⟨g, hg, rfl⟩), hnm⟩
      exact ⟨Slots.trans (ensure_slots_id m #[`String.decEq] mid hEnsOk)
          (slots_push_right (slots_map_rewriter hRwW hHit mid.functions) _),
        Array.mem_push_self,
        liftFn gDec hgDecM _ hgDecN,
        liftFn gCmp hgCmpM _ hgCmpN,
        liftFn gVal hgValM _ hgValN,
        liftFn (mid.functions[iNat]'hiNat) (Array.getElem_mem hiNat) _ (beq_iff_eq.mp hgNatN)⟩
  exact hPost out ok

/-! ### Clean `uint32DecEq` installation & All-42-Step `Slots`/`Installs` -/

open private rewriteInstruction from Fir.Wasm.Emit.ResidentScalarBox in
open Fir.Wasm.Emit.ResidentScalarBox (installBinding) in
private theorem scalarBox_installBinding_slots {t : Name} {fs : Array Fir.Wasm.Function} {b : _} :
    Post (Slots t t fs) (installBinding fs b) := by
  unfold installBinding
  post
  · exact slots_push_right (Slots.refl t fs) _
  · exact Slots.refl t fs

open private rewriteInstruction from Fir.Wasm.Emit.ResidentScalarBox in
open Fir.Wasm.Emit.ResidentScalarBox (installBinding) in
private theorem scalarBox_foldlM_slots {t : Name} (bs : Array _) (fs : Array Fir.Wasm.Function) :
    Post (Slots t t fs) (bs.foldlM (init := fs) installBinding) := by
  intro out h
  rcases bs with ⟨l⟩
  rw [← Array.foldlM_toList] at h
  induction l generalizing fs with
  | nil => cases h; exact Slots.refl t _
  | cons b bs ih =>
    simp only [List.foldlM_cons, Bind.bind, Except.bind] at h
    cases h1 : installBinding fs b with
    | error e => rw [h1] at h; cases h
    | ok mid =>
      rw [h1] at h
      exact Slots.trans (scalarBox_installBinding_slots (t := t) mid h1) (ih mid h)

open private rewriteInstruction from Fir.Wasm.Emit.ResidentScalarBox in
open Fir.Wasm.Emit.ResidentScalarBox (installBinding) in
/-- **`ResidentScalarBox.UInt32.decEq` installation theorem:** when `UInt32.decEq` is imported,
`ResidentScalarBox.internalizeAvailable` installs `ResidentScalarBox.uint32DecEqFunction`
(`Rooted`, `Calls (fun _ => False)`) and rewrites every `UInt32.decEq` slot to
`fir_ext_UInt32_decEq`. -/
theorem scalarBox_uint32DecEq_installs {m out : Fir.Wasm.Module}
    (hImp : m.imports.any (·.declaration? == some `UInt32.decEq) = true)
    (ok : ResidentScalarBox.internalizeAvailable m false = .ok out) :
    Slots `UInt32.decEq ResidentScalarBox.uint32DecEqName m.functions out.functions ∧
    Rooted out.functions ResidentScalarBox.uint32DecEqFunction ∧
    Calls (fun _ => False) ResidentScalarBox.uint32DecEqFunction.body := by
  have hW : ∀ bs, Rewriter (rewriteInstruction bs) := fun _ => Rewriter.mapCalls _ _
  have hHit : ∀ bs, rewriteInstruction bs (.call (.declaration `UInt32.decEq)) =
      .call (.declaration ResidentScalarBox.uint32DecEqName) := fun bs => by
    simp [rewriteInstruction, Instruction.mapCalls, ResidentScalarBox.externalDeclarations]
  have hPost : Post (fun r =>
      Slots `UInt32.decEq ResidentScalarBox.uint32DecEqName m.functions r.functions ∧
      ResidentScalarBox.uint32DecEqFunction ∈ r.functions)
      (ResidentScalarBox.internalizeAvailable m false) := by
    unfold ResidentScalarBox.internalizeAvailable ResidentScalarBox.internalizeOperations
    simp only [Bool.false_eq_true, hImp, ↓reduceIte]
    post
    refine ⟨slots_push_right
      (Slots.trans (slots_map_rewriter (hW _) (hHit _) m.functions)
        (scalarBox_foldlM_slots (t := ResidentScalarBox.uint32DecEqName) _ _ _ (by assumption))) _,
      Array.mem_push_self⟩
  obtain ⟨hSlots, hMem⟩ := hPost out ok
  refine ⟨hSlots, ?_, uint32DecEq_hygiene.2.1⟩
  exact ⟨⟨_, hMem, .refl _⟩, uint32DecEq_hygiene.2.2.2.2,
    uint32DecEq_hygiene.2.1.imp (fun _ h => h.elim) _, uint32DecEq_hygiene.1, by decide⟩

/-! ### Full-pipeline `Slots` preservation across all other 40+ `ResidentLinker.Step`s -/

open private
  getTag_slots_id isShared_slots_id getObjTagNat_slots_id readProj_slots_id
  closureProj_slots_id closureMatch_slots_id allocator_slots_id constructors_slots_id
  literals_slots_id partialApps_slots_id setters_slots_id tagSetters_slots_id
  inc_slots_id releases_slots_id scalarBox_slots_id numericStrict_slots_id
  numericAvailable_slots_id bigNumeric_slots_id natArith_slots_id fixedWidth_slots_id
  hash_slots_id name_slots_id fallbacks_slots_id fallbacksAvailable_slots_id
  floatStrict_slots_id floatAvailable_slots_id arraysStrict_slots_id
  arraysTrustedStrict_slots_id arraysAvailable_slots_id arraysTrustedAvailable_slots_id
  natModStrict_slots_id natModAvailable_slots_id natShift_slots_id platform_slots_id
  usize_slots_id byteArray_selected_slots string_selected_slots callSite_slots_id
  from FirTalos.Binary.LinkerStringRead

open private rewriteInstruction from Fir.Wasm.Emit.ResidentBigNumeric in
open Fir.Wasm.Emit.ResidentBigNumeric (internalCallSiteRewrites rewriteFunction replacementNames) in
private theorem bigNumeric_slots_id_mixHash (m : Fir.Wasm.Module) :
    Post (fun out => Slots `mixHash `mixHash m.functions out.functions)
      (ResidentBigNumeric.internalize m false) := by
  have hExtNeMix : ∀ d, ResidentNumeric.externalName d ≠ `mixHash := by
    intro d hName
    unfold ResidentNumeric.externalName at hName
    have hStr : "fir_ext_" ++ d.toString.replace "." "_" = "mixHash" :=
      congrArg (fun | Name.str _ s => s | _ => "") hName
    have hPre : "fir_ext_".toList.isPrefixOf ("fir_ext_" ++ d.toString.replace "." "_").toList = true := by
      simp [List.isPrefixOf]
    rw [hStr] at hPre; exact absurd hPre (by decide)
  have hAway : ∀ x ∈ internalCallSiteRewrites, x.target ≠ .declaration `mixHash := by
    intro x hx hEq
    have hFlat : ∃ d, x.target = .declaration (ResidentNumeric.externalName d) := by
      simp only [internalCallSiteRewrites, Array.mem_def, List.mem_cons, List.not_mem_nil, or_false] at hx
      rcases hx with rfl | rfl | rfl | rfl | rfl <;> exact ⟨_, rfl⟩
    obtain ⟨d, hD⟩ := hFlat
    exact hExtNeMix d (CallTarget.declaration.inj (hD.symm.trans hEq))
  have hRepl : replacementNames.get? `mixHash = none := by
    unfold replacementNames
    rw [← Array.foldl_toList]
    have key : ∀ (xs : List Name) (a : Std.HashMap Name Name), a.get? `mixHash = none →
        (∀ x ∈ xs, ResidentNumeric.externalName x ≠ `mixHash) →
        (xs.foldl (fun names d => names.insert (ResidentNumeric.externalName d)
          (ResidentBigNumeric.externalName d)) a).get? `mixHash = none := by
      intro xs
      induction xs with
      | nil => intro a h _; exact h
      | cons x xs ih =>
        intro a h hNe
        refine ih _ ?_ (fun y hy => hNe y (List.mem_cons_of_mem _ hy))
        rw [Std.HashMap.get?_eq_getElem?, Std.HashMap.getElem?_insert]
        have hx : ResidentNumeric.externalName x ≠ `mixHash := hNe x (List.mem_cons_self ..)
        simpa [hx] using h
    exact key _ _ (by simp) (fun x _ => hExtNeMix x)
  have hRew : ∀ f, Slot `mixHash `mixHash f (rewriteFunction f) := fun f =>
    slot_of_rewriter_target (φ := rewriteInstruction replacementNames)
      (Rewriter.mapCalls _ _)
      (by rw [Std.HashMap.get?_eq_getElem?] at hRepl; simp [rewriteInstruction, Instruction.mapCalls, hRepl]) f
  unfold ResidentBigNumeric.internalize
  simp only [Bool.false_eq_true, ite_false]
  post
  refine Slots.append _ (Slots.append _ ?_)
  exact (Post.mapError (P := fun b => Slots `mixHash `mixHash m.functions b)
    (fun _ => callSite_slots_id hAway) _ (by assumption)).trans (Slots.map hRew)

open Fir.Wasm.Emit.ResidentByteArray (internalizeSelected) in
private theorem ba_step_slots_id {n : Name}
    (hNotBA : n ∉ ResidentByteArray.externalDeclarations.toList)
    (hNotBox : n ∉ ResidentScalarBox.externalDeclarations.toList)
    {s : ResidentLinker.Step}
    (hBA : s = .byteArraysAvailable ∨ s = .byteArraysTrustedAvailable)
    (m : Fir.Wasm.Module) :
    Post (fun out => Slots n n m.functions out.functions) (applyStep false s m) := by
  have hNotFilt : ∀ ds : Array Name, (∀ x ∈ ds.toList, x ∈ ResidentByteArray.externalDeclarations.toList) →
      ds.contains n = false := by
    intro ds hSub
    rw [Bool.eq_false_iff]; intro hC
    exact hNotBA (hSub n (Array.mem_toList_iff.mpr (Array.contains_iff_mem.mp hC)))
  rcases hBA with rfl | rfl
  · unfold applyStep; dsimp only
    apply HelperExports.transform_post
    unfold ResidentByteArray.internalizeAvailable
    post
    · exact Slots.refl n m.functions
    · intro out ok
      have hS := byteArray_selected_slots (n := n) m _ _ out ok
      rwa [hNotFilt _ (fun x hx => Array.mem_toList_iff.mpr (Array.mem_filter.mp (Array.mem_toList_iff.mp hx)).1)] at hS
    · intro out ok
      have hS1 := Post.mapError (scalarBox_slots_id hNotBox m _) _ (by assumption)
      have hS2 := byteArray_selected_slots (n := n) _ _ _ out ok
      rw [hNotFilt _ (fun x hx => Array.mem_toList_iff.mpr (Array.mem_filter.mp (Array.mem_toList_iff.mp hx)).1)] at hS2
      exact hS1.trans hS2
  · unfold applyStep; dsimp only
    apply HelperExports.transform_post
    unfold ResidentByteArray.internalizeAvailableTrusted
    post
    · exact Slots.refl n m.functions
    · intro out ok
      have hS := byteArray_selected_slots (n := n) m _ _ out ok
      rwa [hNotFilt _ (fun x hx => Array.mem_toList_iff.mpr (Array.mem_filter.mp (Array.mem_toList_iff.mp hx)).1)] at hS
    · intro out ok
      have hS1 := Post.mapError (scalarBox_slots_id hNotBox m _) _ (by assumption)
      have hS2 := byteArray_selected_slots (n := n) _ _ _ out ok
      rw [hNotFilt _ (fun x hx => Array.mem_toList_iff.mpr (Array.mem_filter.mp (Array.mem_toList_iff.mp hx)).1)] at hS2
      exact hS1.trans hS2

open Fir.Wasm.Emit.ResidentString (internalizeSelected) in
private theorem str_step_slots_id {n : Name}
    (hNotStr : n ∉ ResidentString.externalDeclarations.toList)
    (hNotStrAv : n ∉ ResidentString.availableExternalDeclarations.toList)
    (hNotBox : n ∉ ResidentScalarBox.externalDeclarations.toList)
    {s : ResidentLinker.Step}
    (hStr : s = .stringOperations ∨ s = .stringOperationsAvailable)
    (m : Fir.Wasm.Module) :
    Post (fun out => Slots n n m.functions out.functions) (applyStep false s m) := by
  have hNotCont : ∀ {a : Array Name}, n ∉ a.toList → a.contains n = false := by
    intro a hN; rw [Bool.eq_false_iff]; intro hC
    exact hN (Array.mem_toList_iff.mpr (Array.contains_iff_mem.mp hC))
  rcases hStr with rfl | rfl
  · unfold applyStep; dsimp only
    apply HelperExports.transform_post
    unfold ResidentString.internalize
    intro out ok
    have hS := string_selected_slots hNotBox m ResidentString.externalDeclarations out ok
    rwa [hNotCont hNotStr] at hS
  · unfold applyStep; dsimp only
    apply HelperExports.transform_post
    unfold ResidentString.internalizeAvailable
    post
    · exact Slots.refl n m.functions
    · intro out ok
      have hS := string_selected_slots hNotBox m _ out ok
      have hNF : (ResidentString.availableExternalDeclarations.filter fun d =>
          m.imports.any (·.declaration? == some d)).contains n = false := by
        rw [Bool.eq_false_iff]; intro hC
        exact hNotStrAv (Array.mem_toList_iff.mpr (Array.mem_filter.mp (Array.contains_iff_mem.mp hC)).1)
      rwa [hNF] at hS

/-- Unified helper proving that ANY `ResidentLinker.Step` (except `cacheSets`, tail-call steps,
and optionally the declaration's own family step) preserves `Slots n n`. -/
private theorem misc_other_step_slots_id {n : Name}
    (hBig : ∀ m, Post (fun out => Slots n n m.functions out.functions) (ResidentBigNumeric.internalize m false))
    (hMod : n ≠ ResidentNatMod.declaration)
    (hShiftR : n ≠ ResidentNatShift.declaration)
    (hLog2 : n ≠ ResidentNatShift.log2Declaration)
    (hNum : n ∉ ResidentNumeric.externalDeclarations.toList)
    (hArith : n ∉ ResidentNatArithmetic.externalDeclarations.toList)
    (hFW : n ∉ ResidentFixedWidth.externalDeclarations.toList)
    (hFall : n ∉ ResidentFallback.externalDeclarations.toList)
    (hFloat : n ∉ ResidentFloat.externalDeclarations.toList)
    (hArr : n ∉ ResidentArray.externalDeclarations.toList)
    (hArrAv : n ∉ ResidentArray.availableExternalDeclarations.toList)
    (hUSize : n ∉ ResidentUSize.externalDeclarations.toList)
    (hBA : n ∉ ResidentByteArray.externalDeclarations.toList)
    (hStr : n ∉ ResidentString.externalDeclarations.toList)
    (hStrAv : n ∉ ResidentString.availableExternalDeclarations.toList)
    (hRtCS : ∀ x ∈ ResidentRuntime.callSiteRewrites.toList, x.target ≠ .declaration n)
    (hArithCS : ∀ x ∈ ResidentNatArithmetic.callSiteRewrites.toList, x.target ≠ .declaration n)
    (hArrCS : ∀ x ∈ ResidentArray.trustedCallSiteRewrites.toList, x.target ≠ .declaration n)
    (hShiftCS : ∀ x ∈ ResidentNatShift.callSiteRewrites.toList, x.target ≠ .declaration n)
    (hUSizeCS : ∀ x ∈ ResidentUSize.callSiteRewrites.toList, x.target ≠ .declaration n)
    {s : ResidentLinker.Step}
    (hNoCache : s ≠ .cacheSets)
    (hNoTail : isTailCallStep s = false)
    (hPlat : s = .platformAvailable → n ≠ ResidentPlatform.declaration)
    (hHash : s = .hashAvailable → n ∉ ResidentHash.externalDeclarations.toList)
    (hName : s = .nameAvailable → n ≠ ResidentName.declaration)
    (hBox : (s = .scalarBoxesAvailable ∨ s = .stringOperations ∨ s = .stringOperationsAvailable ∨
      s = .byteArraysAvailable ∨ s = .byteArraysTrustedAvailable) →
      n ∉ ResidentScalarBox.externalDeclarations.toList)
    {m out : Fir.Wasm.Module} (ok : applyStep false s m = .ok out) :
    Slots n n m.functions out.functions := by
  have hPost : Post (fun y => Slots n n m.functions y.functions) (applyStep false s m) := by
    cases s
    case cacheSets => exact absurd rfl hNoCache
    case directSelfTailCallsRequired => simp [isTailCallStep] at hNoTail
    case directSelfTailCallsAvailable => simp [isTailCallStep] at hNoTail
    case getTag => unfold applyStep; dsimp only; exact HelperExports.transform_post (getTag_slots_id hRtCS m)
    case isShared => unfold applyStep; dsimp only; exact HelperExports.transform_post (isShared_slots_id m)
    case getObjTagNatAvailable => unfold applyStep; dsimp only; exact HelperExports.transform_post (getObjTagNat_slots_id m)
    case readProjections => unfold applyStep; dsimp only; exact HelperExports.transform_post (readProj_slots_id m)
    case closureProjections => unfold applyStep; dsimp only; exact HelperExports.transform_post (closureProj_slots_id m)
    case closureMatches => unfold applyStep; dsimp only; exact HelperExports.transform_post (closureMatch_slots_id m)
    case allocator => unfold applyStep; dsimp only; exact HelperExports.transform_post (allocator_slots_id m)
    case constructors => unfold applyStep; dsimp only; exact HelperExports.transform_post (constructors_slots_id m)
    case immediateNaturals => unfold applyStep; dsimp only; exact HelperExports.transform_post (literals_slots_id _ m)
    case stringLiterals => unfold applyStep; dsimp only; exact HelperExports.transform_post (literals_slots_id _ m)
    case partialApplications => unfold applyStep; dsimp only; exact HelperExports.transform_post (partialApps_slots_id m)
    case setters => unfold applyStep; dsimp only; exact HelperExports.transform_post (setters_slots_id m)
    case tagSetters => unfold applyStep; dsimp only; exact HelperExports.transform_post (tagSetters_slots_id m)
    case increments => unfold applyStep; dsimp only; exact HelperExports.transform_post (inc_slots_id m)
    case releases => unfold applyStep; dsimp only; exact HelperExports.transform_post (releases_slots_id m)
    case scalarBoxesAvailable =>
      unfold applyStep; dsimp only; exact HelperExports.transform_post (scalarBox_slots_id (hBox (.inl rfl)) m _)
    case numericStrict => unfold applyStep; dsimp only; exact HelperExports.transform_post (numericStrict_slots_id hNum m)
    case numericAvailable => unfold applyStep; dsimp only; exact HelperExports.transform_post (numericAvailable_slots_id hNum m)
    case bigNumeric => unfold applyStep; dsimp only; exact HelperExports.transform_post (hBig m)
    case natArithmeticAvailable => unfold applyStep; dsimp only; exact HelperExports.transform_post (natArith_slots_id hArith hArithCS m)
    case fixedWidthAvailable => unfold applyStep; dsimp only; exact HelperExports.transform_post (fixedWidth_slots_id hFW m)
    case hashAvailable => unfold applyStep; dsimp only; exact HelperExports.transform_post (hash_slots_id (hHash rfl) m)
    case nameAvailable => unfold applyStep; dsimp only; exact HelperExports.transform_post (name_slots_id (hName rfl) m)
    case fallbacks => unfold applyStep; dsimp only; exact HelperExports.transform_post (fallbacks_slots_id hFall m)
    case fallbacksAvailable => unfold applyStep; dsimp only; exact HelperExports.transform_post (fallbacksAvailable_slots_id hFall m)
    case floatStrict => unfold applyStep; dsimp only; exact HelperExports.transform_post (floatStrict_slots_id hFloat m)
    case floatAvailable => unfold applyStep; dsimp only; exact HelperExports.transform_post (floatAvailable_slots_id hFloat m)
    case arraysStrict => unfold applyStep; dsimp only; exact HelperExports.transform_post (arraysStrict_slots_id hArr hArrCS m)
    case arraysTrustedStrict => unfold applyStep; dsimp only; exact HelperExports.transform_post (arraysTrustedStrict_slots_id hArr hArrCS m)
    case arraysAvailable => unfold applyStep; dsimp only; exact HelperExports.transform_post (arraysAvailable_slots_id hArrAv hArrCS m)
    case arraysTrustedAvailable => unfold applyStep; dsimp only; exact HelperExports.transform_post (arraysTrustedAvailable_slots_id hArrAv hArrCS m)
    case natModStrict => unfold applyStep; dsimp only; exact HelperExports.transform_post (natModStrict_slots_id hMod m)
    case natModAvailable => unfold applyStep; dsimp only; exact HelperExports.transform_post (natModAvailable_slots_id hMod m)
    case natShiftAvailable => unfold applyStep; dsimp only; exact HelperExports.transform_post (natShift_slots_id hShiftR hLog2 hShiftCS m)
    case platformAvailable => unfold applyStep; dsimp only; exact HelperExports.transform_post (platform_slots_id (hPlat rfl) m)
    case usizeAvailable => unfold applyStep; dsimp only; exact HelperExports.transform_post (usize_slots_id hUSize hUSizeCS m)
    case stringOperations => exact str_step_slots_id hStr hStrAv (hBox (.inr (.inl rfl))) (.inl rfl) m
    case stringOperationsAvailable => exact str_step_slots_id hStr hStrAv (hBox (.inr (.inr (.inl rfl)))) (.inr rfl) m
    case byteArraysAvailable => exact ba_step_slots_id hBA (hBox (.inr (.inr (.inr (.inl rfl))))) (.inl rfl) m
    case byteArraysTrustedAvailable => exact ba_step_slots_id hBA (hBox (.inr (.inr (.inr (.inr rfl))))) (.inr rfl) m
  exact hPost out ok

private theorem not_mem_of_not_contains {n : Name} {a : Array Name} (h : a.contains n = false) :
    n ∉ a.toList := by
  intro hm
  have hY := Array.contains_iff_exists_mem_beq.mpr ⟨n, Array.mem_toList_iff.mp hm, beq_self_eq_true n⟩
  rw [h] at hY; cases hY

private theorem forall_target_ne_of_all {n : Name} {a : Array ResidentCallSite.Rewrite}
    (h : (a.all fun x => x.target != .declaration n) = true) :
    ∀ x ∈ a.toList, x.target ≠ .declaration n := fun x hx =>
  bne_iff_ne.mp (Array.all_eq_true_iff_forall_mem.mp h x (Array.mem_toList_iff.mp hx))

/-- **All-step `ExternalSlots.Installs` for `System.Platform.getNumBits`:**
holds for EVERY `ResidentLinker.Step` with `s ≠ .cacheSets` and `isTailCallStep s = false`. -/
theorem platform_allSteps_installs {s : ResidentLinker.Step}
    (hNoCache : s ≠ .cacheSets) (hNoTail : isTailCallStep s = false) :
    Installs (fun n f => n = ResidentPlatform.declaration ∧ f = ResidentPlatform.function)
      ResidentPlatform.declaration s := by
  by_cases hP : s = .platformAvailable
  · subst hP; exact platform_step_installs
  · intro m out ok
    left
    exact misc_other_step_slots_id
      (bigNumeric_slots_id (fun _ h => by cases h))
      (by decide) (by decide) (by decide)
      (not_mem_of_not_contains (by decide +kernel)) (not_mem_of_not_contains (by decide +kernel))
      (not_mem_of_not_contains (by decide +kernel)) (not_mem_of_not_contains (by decide +kernel))
      (not_mem_of_not_contains (by decide +kernel)) (not_mem_of_not_contains (by decide +kernel))
      (not_mem_of_not_contains (by decide +kernel)) (not_mem_of_not_contains (by decide +kernel))
      (not_mem_of_not_contains (by decide +kernel)) (not_mem_of_not_contains (by decide +kernel))
      (not_mem_of_not_contains (by decide +kernel))
      (forall_target_ne_of_all (by decide +kernel)) (forall_target_ne_of_all (by decide +kernel))
      (forall_target_ne_of_all (by decide +kernel)) (forall_target_ne_of_all (by decide +kernel))
      (forall_target_ne_of_all (by decide +kernel))
      hNoCache hNoTail (fun h => absurd h hP)
      (fun _ => not_mem_of_not_contains (by decide +kernel)) (fun _ => by decide)
      (fun _ => not_mem_of_not_contains (by decide +kernel)) ok

/-- **All-step `ExternalSlots.Installs` for `mixHash`:**
holds for EVERY `ResidentLinker.Step` with `s ≠ .cacheSets` and `isTailCallStep s = false`. -/
theorem mixHash_allSteps_installs {s : ResidentLinker.Step}
    (hNoCache : s ≠ .cacheSets) (hNoTail : isTailCallStep s = false) :
    Installs (fun n f => n = `mixHash ∧ f = ResidentHash.mixHashFunction) `mixHash s := by
  by_cases hH : s = .hashAvailable
  · subst hH; exact mixHash_step_installs
  · intro m out ok
    left
    exact misc_other_step_slots_id
      bigNumeric_slots_id_mixHash
      (by decide) (by decide) (by decide)
      (not_mem_of_not_contains (by decide +kernel)) (not_mem_of_not_contains (by decide +kernel))
      (not_mem_of_not_contains (by decide +kernel)) (not_mem_of_not_contains (by decide +kernel))
      (not_mem_of_not_contains (by decide +kernel)) (not_mem_of_not_contains (by decide +kernel))
      (not_mem_of_not_contains (by decide +kernel)) (not_mem_of_not_contains (by decide +kernel))
      (not_mem_of_not_contains (by decide +kernel)) (not_mem_of_not_contains (by decide +kernel))
      (not_mem_of_not_contains (by decide +kernel))
      (forall_target_ne_of_all (by decide +kernel)) (forall_target_ne_of_all (by decide +kernel))
      (forall_target_ne_of_all (by decide +kernel)) (forall_target_ne_of_all (by decide +kernel))
      (forall_target_ne_of_all (by decide +kernel))
      hNoCache hNoTail (fun _ => by decide) (fun h => absurd h hH) (fun _ => by decide)
      (fun _ => not_mem_of_not_contains (by decide +kernel)) ok

/-- **All other steps preserve `String.hash` slots** (`s ≠ .cacheSets`, `s ≠ .hashAvailable`,
`isTailCallStep s = false`). -/
theorem stringHash_other_step_slots_id {s : ResidentLinker.Step}
    (hNoCache : s ≠ .cacheSets) (hNoHash : s ≠ .hashAvailable) (hNoTail : isTailCallStep s = false)
    {m out : Fir.Wasm.Module} (ok : applyStep false s m = .ok out) :
    Slots `String.hash `String.hash m.functions out.functions :=
  misc_other_step_slots_id
    (bigNumeric_slots_id (fun _ h => by cases h))
    (by decide) (by decide) (by decide)
    (not_mem_of_not_contains (by decide +kernel)) (not_mem_of_not_contains (by decide +kernel))
    (not_mem_of_not_contains (by decide +kernel)) (not_mem_of_not_contains (by decide +kernel))
    (not_mem_of_not_contains (by decide +kernel)) (not_mem_of_not_contains (by decide +kernel))
    (not_mem_of_not_contains (by decide +kernel)) (not_mem_of_not_contains (by decide +kernel))
    (not_mem_of_not_contains (by decide +kernel)) (not_mem_of_not_contains (by decide +kernel))
    (not_mem_of_not_contains (by decide +kernel))
    (forall_target_ne_of_all (by decide +kernel)) (forall_target_ne_of_all (by decide +kernel))
    (forall_target_ne_of_all (by decide +kernel)) (forall_target_ne_of_all (by decide +kernel))
    (forall_target_ne_of_all (by decide +kernel))
    hNoCache hNoTail (fun _ => by decide) (fun h => absurd h hNoHash) (fun _ => by decide)
    (fun _ => not_mem_of_not_contains (by decide +kernel)) ok

/-- **All other steps preserve `Lean.Name.beq` slots** (`s ≠ .cacheSets`, `s ≠ .nameAvailable`,
`isTailCallStep s = false`). -/
theorem nameBeq_other_step_slots_id {s : ResidentLinker.Step}
    (hNoCache : s ≠ .cacheSets) (hNoName : s ≠ .nameAvailable) (hNoTail : isTailCallStep s = false)
    {m out : Fir.Wasm.Module} (ok : applyStep false s m = .ok out) :
    Slots ResidentName.declaration ResidentName.declaration m.functions out.functions :=
  misc_other_step_slots_id
    (bigNumeric_slots_id (fun _ h => by cases h))
    (by decide) (by decide) (by decide)
    (not_mem_of_not_contains (by decide +kernel)) (not_mem_of_not_contains (by decide +kernel))
    (not_mem_of_not_contains (by decide +kernel)) (not_mem_of_not_contains (by decide +kernel))
    (not_mem_of_not_contains (by decide +kernel)) (not_mem_of_not_contains (by decide +kernel))
    (not_mem_of_not_contains (by decide +kernel)) (not_mem_of_not_contains (by decide +kernel))
    (not_mem_of_not_contains (by decide +kernel)) (not_mem_of_not_contains (by decide +kernel))
    (not_mem_of_not_contains (by decide +kernel))
    (forall_target_ne_of_all (by decide +kernel)) (forall_target_ne_of_all (by decide +kernel))
    (forall_target_ne_of_all (by decide +kernel)) (forall_target_ne_of_all (by decide +kernel))
    (forall_target_ne_of_all (by decide +kernel))
    hNoCache hNoTail (fun _ => by decide)
    (fun _ => not_mem_of_not_contains (by decide +kernel)) (fun h => absurd h hNoName)
    (fun _ => not_mem_of_not_contains (by decide +kernel)) ok

/-- **All non-scalarBox, non-String/ByteArray-scalar-install steps preserve `UInt32.decEq` slots**
(`s ≠ .cacheSets`, `s ≠ .scalarBoxesAvailable`, `s ≠ .stringOperations`,
`s ≠ .stringOperationsAvailable`, `s ≠ .byteArraysAvailable`,
`s ≠ .byteArraysTrustedAvailable`, `isTailCallStep s = false`).
Note: `closedApplicationPolicy` runs `.scalarBoxesAvailable` in `commonSteps` BEFORE
`.stringOperationsAvailable` and `.byteArraysTrustedAvailable`, so `UInt32.decEq` is
already rewritten to `fir_ext_UInt32_decEq` (an `isHelper` name, untouched by all later steps!)
before any string or byte-array step runs. -/
theorem uint32DecEq_other_step_slots_id {s : ResidentLinker.Step}
    (hNoCache : s ≠ .cacheSets)
    (hNoBox : s ≠ .scalarBoxesAvailable)
    (hNoStr1 : s ≠ .stringOperations)
    (hNoStr2 : s ≠ .stringOperationsAvailable)
    (hNoBA1 : s ≠ .byteArraysAvailable)
    (hNoBA2 : s ≠ .byteArraysTrustedAvailable)
    (hNoTail : isTailCallStep s = false)
    {m out : Fir.Wasm.Module} (ok : applyStep false s m = .ok out) :
    Slots `UInt32.decEq `UInt32.decEq m.functions out.functions :=
  misc_other_step_slots_id
    (bigNumeric_slots_id (fun _ h => by cases h))
    (by decide) (by decide) (by decide)
    (not_mem_of_not_contains (by decide +kernel)) (not_mem_of_not_contains (by decide +kernel))
    (not_mem_of_not_contains (by decide +kernel)) (not_mem_of_not_contains (by decide +kernel))
    (not_mem_of_not_contains (by decide +kernel)) (not_mem_of_not_contains (by decide +kernel))
    (not_mem_of_not_contains (by decide +kernel)) (not_mem_of_not_contains (by decide +kernel))
    (not_mem_of_not_contains (by decide +kernel)) (not_mem_of_not_contains (by decide +kernel))
    (not_mem_of_not_contains (by decide +kernel))
    (forall_target_ne_of_all (by decide +kernel)) (forall_target_ne_of_all (by decide +kernel))
    (forall_target_ne_of_all (by decide +kernel)) (forall_target_ne_of_all (by decide +kernel))
    (forall_target_ne_of_all (by decide +kernel))
    hNoCache hNoTail (fun _ => by decide)
    (fun _ => not_mem_of_not_contains (by decide +kernel)) (fun _ => by decide)
    (fun h => by rcases h with rfl | rfl | rfl | rfl | rfl <;> contradiction) ok

/-! ## Section 3: Wasm Execution Refinement (`Wasm.TerminatesWith` / `Wasm.wp`) & Frame Lemmas -/

private theorem terminatesWith_of_wp_closed {n : Wasm.Module} {idx : Nat} {gf : Wasm.Function}
    {b : Wasm.Store Unit} {args : List Wasm.Value}
    {P : Wasm.Store Unit → List Wasm.Value → Prop}
    (hClosed : n.imports = [])
    (hFound : n.funcs[idx]? = some gf)
    (hBody : Wasm.wp n gf.body (FunctionBodyPost gf args P) b
      (gf.toLocals (args.take gf.numParams).reverse) {}) :
    Wasm.TerminatesWith {} n idx b args P :=
  FirTalos.Correctness.terminatesWith_of_wp_body_at
    (by rw [hClosed]; rfl) (by rw [hClosed]; exact hFound) hBody

private theorem wp_retypeWord0_misc {host : Type} {m : Wasm.Module} {env : Wasm.HostEnv host}
    {Q : Wasm.Assertion host} {st : Wasm.Store host}
    {ps ls ls1 ls2 : List Wasm.Value}
    {srcIdx savedIdx dstIdx : Nat} {val : UInt32} {rest : Wasm.Program}
    (hPages : 0 < st.mem.pages)
    (hSetSaved : (⟨ps, ls, [.i32 (st.mem.read32 0)]⟩ : Wasm.Locals).set? savedIdx
      (.i32 (st.mem.read32 0)) = some ⟨ps, ls1, [.i32 (st.mem.read32 0)]⟩)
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
  have hBound1 : ¬ ((0 : UInt32).toNat + (0 : UInt32).toNat + 4 >
      (st.mem.write32 0 val).pages * 65536) := by
    rw [hZ, ResidentMemoryRel.write32_pages]; omega
  have hRead0 : (st.mem.write32 0 val).read32 0 = val := ResidentMemoryRel.read32_write32_self ..
  have hRestore : (st.mem.write32 0 val).write32 0 (st.mem.read32 0) = st.mem :=
    ResidentMemoryRel.write32_restore st.mem 0 val
  simp only [Wasm.wp_const_cons, Wasm.wp_load32_cons, hBound0, ite_false, hAdd0,
    Wasm.wp_localSet_cons, hSetSaved, Wasm.wp_localGet_cons, hSrc1, Wasm.wp_store32_cons,
    hBound1, hRead0, hSetDst, hSaved2, hRestore, hDst2, Wasm.wp_ret_cons]
  exact done

/-! ### 3.1 `ResidentPlatform.function` (`System.Platform.getNumBits`) -/

/-- `ResidentPlatform.function` returns immediate tagged `65` (`32 * 2 + 1`) in any store
without reading or writing linear memory or globals. -/
theorem platformGetNumBits_runs {sm : Fir.Wasm.Module} {n : Wasm.Module} {idx : Nat}
    {gf : Wasm.Function} {b : Wasm.Store Unit} {unitVal : UInt32} {tail : List Wasm.Value}
    (hClosed : n.imports = [])
    (hAdapt : FirTalos.function sm ResidentPlatform.function = .ok gf)
    (hFound : n.funcs[idx]? = some gf) :
    Wasm.TerminatesWith {} n idx b (.i32 unitVal :: tail)
      (fun b' out => b' = b ∧ out = .i32 platformNumBitsImmediate :: tail) := by
  have hBody : gf.body = [.const 65, .ret] ++ FirTalos.functionTerminal sm ResidentPlatform.function :=
    adapted_body_of_map [] hAdapt (by simp) rfl
  have hSig := FirTalos.Correctness.function_preserves_signature hAdapt
  have hNP : gf.numParams = 1 := by simp [Wasm.Function.numParams, hSig.1, ResidentPlatform.function]
  have hNR : gf.results.length = 1 := by simp [hSig.2.2, ResidentPlatform.function]
  have hLoc : gf.locals = [] := by simp [hSig.2.1, ResidentPlatform.function]
  refine terminatesWith_of_wp_closed hClosed hFound ?_
  rw [hBody]
  have hInit : gf.toLocals ((.i32 unitVal :: tail).take gf.numParams).reverse =
      { params := [.i32 unitVal], locals := [], values := [] } := by
    simp [Wasm.Function.toLocals, hNP, hLoc]
  rw [hInit]
  simp only [List.cons_append, Wasm.wp_const_cons, Wasm.wp_ret_cons, FunctionBodyPost,
    hNP, hNR, List.drop_succ_cons, List.drop_zero, List.take_succ_cons, List.take_zero,
    List.cons_append, List.nil_append, platformNumBitsImmediate]
  exact ⟨trivial, trivial⟩

/-! ### 3.2 `ResidentScalarBox.uint32DecEqFunction` (`UInt32.decEq`) -/

/-- `ResidentScalarBox.uint32DecEqFunction` compares two `UInt32` values, restores scratch
word `[0..4)` identically whenever `0 < b.mem.pages`, and returns `if x = y then 1 else 0`. -/
theorem uint32DecEq_runs {sm : Fir.Wasm.Module} {n : Wasm.Module} {idx : Nat}
    {gf : Wasm.Function} {b : Wasm.Store Unit} {x y : UInt32} {tail : List Wasm.Value}
    (hClosed : n.imports = [])
    (hAdapt : FirTalos.function sm ResidentScalarBox.uint32DecEqFunction = .ok gf)
    (hFound : n.funcs[idx]? = some gf)
    (hPages : 0 < b.mem.pages) :
    Wasm.TerminatesWith {} n idx b (.i32 y :: .i32 x :: tail)
      (fun b' out => b' = b ∧ out = .i32 (if x = y then 1 else 0) :: tail) := by
  have hBody : gf.body = [
      .localGet 0, .localGet 1, .eq, .localSet 2,
      .const 0, .load32 0, .localSet 3,
      .const 0, .localGet 2, .store32 0,
      .const 0, .load32 0, .localSet 4,
      .const 0, .localGet 3, .store32 0,
      .localGet 4, .ret] ++ FirTalos.functionTerminal sm ResidentScalarBox.uint32DecEqFunction :=
    adapted_body_of_map [] hAdapt (by simp) rfl
  have hSig := FirTalos.Correctness.function_preserves_signature hAdapt
  have hNP : gf.numParams = 2 := by
    simp [Wasm.Function.numParams, hSig.1, ResidentScalarBox.uint32DecEqFunction]
  have hNR : gf.results.length = 1 := by
    simp [hSig.2.2, ResidentScalarBox.uint32DecEqFunction]
  have hLoc : gf.locals = [.i32, .i32, .i32] := by
    simp [hSig.2.1, ResidentScalarBox.uint32DecEqFunction,
      FirTalos.abiKind, FirTalos.valueType, AbiKind.valueType]
  refine terminatesWith_of_wp_closed hClosed hFound ?_
  rw [hBody]
  have hInit : gf.toLocals ((.i32 y :: .i32 x :: tail).take gf.numParams).reverse =
      { params := [.i32 x, .i32 y], locals := [.i32 0, .i32 0, .i32 0], values := [] } := by
    simp [Wasm.Function.toLocals, hNP, hLoc, Wasm.ValueType.zero]
  rw [hInit]
  set r : UInt32 := if x = y then 1 else 0
  simp only [List.cons_append, Wasm.wp_localGet_cons, Wasm.Locals.get,
    List.length_cons, List.length_nil, Nat.reduceAdd, Nat.reduceLT, ite_true, ite_false,
    List.getElem?_cons_zero, List.getElem?_cons_succ, Wasm.wp_eq_cons, Wasm.wp_localSet_cons,
    Wasm.Locals.set?, Nat.reduceSub, List.set_cons_zero]
  refine wp_retypeWord0_misc (srcIdx := 2) (savedIdx := 3) (dstIdx := 4) (val := r)
    (ps := [.i32 x, .i32 y])
    (ls := [.i32 r, .i32 0, .i32 0])
    (ls1 := [.i32 r, .i32 (b.mem.read32 0), .i32 0])
    (ls2 := [.i32 r, .i32 (b.mem.read32 0), .i32 r])
    hPages rfl rfl rfl rfl rfl ?_
  simp only [FunctionBodyPost, hNP, hNR, List.drop_succ_cons, List.drop_zero,
    List.take_succ_cons, List.take_zero, List.cons_append, List.nil_append]
  exact ⟨trivial, trivial⟩

/-! ### 3.3 `ResidentHash.mixHashFunction` (`mixHash`) -/

/-- `ResidentHash.mixHashFunction` computes `wasmMixHash h k` identically for all `h k : UInt64`
without touching memory or globals (`b' = b`). -/
theorem mixHash_runs {sm : Fir.Wasm.Module} {n : Wasm.Module} {idx : Nat}
    {gf : Wasm.Function} {b : Wasm.Store Unit} {h k : UInt64} {tail : List Wasm.Value}
    (hClosed : n.imports = [])
    (hAdapt : FirTalos.function sm ResidentHash.mixHashFunction = .ok gf)
    (hFound : n.funcs[idx]? = some gf) :
    Wasm.TerminatesWith {} n idx b (.i64 k :: .i64 h :: tail)
      (fun b' out => b' = b ∧ out = .i64 (wasmMixHash h k) :: tail) := by
  have hBody : gf.body = [
      .localGet 0, .localSet 2,
      .localGet 1, .localSet 3,
      .localGet 3, .constI64 murmurMultiplier, .mulI64, .localSet 3,
      .localGet 3, .localGet 3, .constI64 47, .shrUI64, .xorI64, .localSet 3,
      .localGet 3, .constI64 murmurMultiplier, .xorI64, .localSet 3,
      .localGet 2, .localGet 3, .xorI64, .constI64 murmurMultiplier, .mulI64, .ret] ++
      FirTalos.functionTerminal sm ResidentHash.mixHashFunction := by
    refine ResidentPrimitives.adaptedFunction_body_of_exact hAdapt ?_
    have hP0 : FirTalos.findFVar? (ResidentHash.mixHashFunction.params.toList ++
        ResidentHash.mixHashFunction.locals.toList) ⟨`hash⟩ = some 0 := by decide
    have hP1 : FirTalos.findFVar? (ResidentHash.mixHashFunction.params.toList ++
        ResidentHash.mixHashFunction.locals.toList) ⟨`key⟩ = some 1 := by decide
    have hL0 : FirTalos.findFVar? (ResidentHash.mixHashFunction.params.toList ++
        ResidentHash.mixHashFunction.locals.toList) ⟨`hashValue⟩ = some 2 := by decide
    have hL1 : FirTalos.findFVar? (ResidentHash.mixHashFunction.params.toList ++
        ResidentHash.mixHashFunction.locals.toList) ⟨`keyValue⟩ = some 3 := by decide
    have hBodyRaw : ResidentHash.mixHashFunction.body = [
        .localGet ⟨`hash⟩, .localSet ⟨`hashValue⟩,
        .localGet ⟨`key⟩, .localSet ⟨`keyValue⟩,
        .localGet ⟨`keyValue⟩, .i64Const .uint64 murmurMultiplier, .i64Mul, .localSet ⟨`keyValue⟩,
        .localGet ⟨`keyValue⟩, .localGet ⟨`keyValue⟩, .i64Const .uint64 47, .i64ShrU, .i64Xor, .localSet ⟨`keyValue⟩,
        .localGet ⟨`keyValue⟩, .i64Const .uint64 murmurMultiplier, .i64Xor, .localSet ⟨`keyValue⟩,
        .localGet ⟨`hashValue⟩, .localGet ⟨`keyValue⟩, .i64Xor, .i64Const .uint64 murmurMultiplier, .i64Mul, .ret] := rfl
    rw [hBodyRaw]
    simp only [FirTalos.instructions, FirTalos.instruction, hP0, hP1, hL0, hL1,
      Bind.bind, Except.bind, pure, Except.pure]
  have hSig := FirTalos.Correctness.function_preserves_signature hAdapt
  have hNP : gf.numParams = 2 := by rw [Wasm.Function.numParams, hSig.1]; rfl
  have hNR : gf.results.length = 1 := by rw [hSig.2.2]; rfl
  have hLoc : gf.locals = [.i64, .i64] := by rw [hSig.2.1]; rfl
  refine terminatesWith_of_wp_closed hClosed hFound ?_
  rw [hBody]
  have hInit : gf.toLocals ((.i64 k :: .i64 h :: tail).take gf.numParams).reverse =
      { params := [.i64 h, .i64 k], locals := [.i64 0, .i64 0], values := [] } := by
    simp [Wasm.Function.toLocals, hNP, hLoc, Wasm.ValueType.zero]
  rw [hInit]
  have hMod47 : (47 : UInt64) % 64 = 47 := by decide
  simp only [List.cons_append, Wasm.wp_localGet_cons, Wasm.wp_localSet_cons,
    Wasm.wp_constI64_cons, Wasm.wp_mulI64_cons, Wasm.wp_shrUI64_cons, Wasm.wp_xorI64_cons,
    Wasm.wp_ret_cons, Wasm.Locals.get, Wasm.Locals.set?, List.length_cons, List.length_nil,
    Nat.reduceAdd, Nat.reduceLT, Nat.reduceSub, ite_true, ite_false,
    List.getElem?_cons_zero, List.getElem?_cons_succ, List.set_cons_zero, List.set_cons_succ,
    hMod47, FunctionBodyPost, hNP, hNR, List.drop_succ_cons, List.drop_zero,
    List.take_succ_cons, List.take_zero, List.nil_append, wasmMixHash]
  exact ⟨trivial, trivial⟩

/-! ### 3.4 `ResidentHash.stringHashFunction` (`String.hash`) -/

private theorem read64_eq_le64OfBytes {mem : Wasm.Mem} {w : Word32} {s : String} {hdr : Header}
    (hStr : StringHeaderAt mem w s hdr) {idx : Nat} (h8 : idx + 8 ≤ s.utf8ByteSize) :
    mem.read64 (UInt32.ofNat w.value + UInt32.ofNat idx + UInt32.ofNat headerBytes) =
      le64OfBytes s.toByteArray idx := by
  have hU : UInt32.size = 4294967296 := rfl
  have hWlt : w.value < UInt32.size := by simpa [wordModulus, UInt32.size] using w.isLt
  have hWnat : (UInt32.ofNat w.value).toNat = w.value := UInt32.toNat_ofNat_of_lt' hWlt
  have hLenFits := hStr.lenFits
  have hAllocGe := hStr.allocGe
  have hInAddr := hStr.inAddrSpace
  have hAlign : headerBytes + s.utf8ByteSize ≤ align8 (headerBytes + s.utf8ByteSize) := by
    unfold align8; omega
  have hIdxLt : idx < UInt32.size := by unfold headerBytes target at hLenFits; simp at hLenFits; omega
  have hIdxNat : (UInt32.ofNat idx).toNat = idx := UInt32.toNat_ofNat_of_lt' hIdxLt
  have hBaseNat : (UInt32.ofNat w.value + UInt32.ofNat idx + UInt32.ofNat headerBytes).toNat =
      w.value + headerBytes + idx := by
    rw [UInt32.toNat_add, UInt32.toNat_add, hWnat, hIdxNat,
      UInt32.toNat_ofNat_of_lt' (by decide : headerBytes < UInt32.size)]
    rw [Nat.mod_eq_of_lt (by omega), Nat.mod_eq_of_lt (by omega)]
    omega
  have hByte : ∀ k (hk : k < 8),
      mem.bytes ((UInt32.ofNat w.value + UInt32.ofNat idx + UInt32.ofNat headerBytes).toNat + k) =
      s.toByteArray.data.getD (idx + k) 0 := by
    intro k hk
    rw [hBaseNat, Nat.add_assoc]
    have hlt : idx + k < s.utf8ByteSize := by omega
    have hEq := hStr.byteAt (idx + k) hlt
    rw [hWnat] at hEq
    rw [hEq]
    have hSz : s.toByteArray.data.size = s.utf8ByteSize := String.size_toByteArray
    simp [Array.getD, hSz, hlt]
  have hB0 : mem.bytes (UInt32.ofNat w.value + UInt32.ofNat idx + UInt32.ofNat headerBytes).toNat =
      s.toByteArray.data.getD idx 0 := by
    simpa [Nat.add_zero] using hByte 0 (by decide)
  unfold Wasm.Mem.read64 le64OfBytes
  rw [hB0, hByte 1 (by decide), hByte 2 (by decide), hByte 3 (by decide),
    hByte 4 (by decide), hByte 5 (by decide), hByte 6 (by decide), hByte 7 (by decide)]

private def finishHashProg : Wasm.Program := [
  .localGet 5, .localGet 5, .constI64 47, .shrUI64, .xorI64,
  .constI64 murmurMultiplier, .mulI64, .localSet 5,
  .localGet 5, .localGet 5, .constI64 47, .shrUI64, .xorI64, .ret]

private def hashTailBodyProg : Wasm.Program := [
  .localGet 2, .localGet 1, .eq,
  .iff 0 0
    ([.localGet 5, .constI64 murmurMultiplier, .mulI64, .localSet 5] ++ finishHashProg) [],
  .localGet 0, .localGet 2, .add, .load8UI64 (UInt32.ofNat headerBytes),
  .localGet 4, .shlI64, .localSet 7,
  .localGet 5, .localGet 7, .xorI64, .localSet 5,
  .localGet 2, .const 1, .add, .localSet 2,
  .localGet 4, .constI64 8, .addI64, .localSet 4,
  .br 0]

private def hashTailProg : Wasm.Program :=
  [.constI64 0, .localSet 4, .loop 0 0 hashTailBodyProg]

private def blockLoopBodyProg : Wasm.Program := [
  .localGet 1, .localGet 2, .sub, .localSet 3,
  .localGet 3, .const 8, .ltU,
  .iff 0 0 [.localGet 3, .eqz, .iff 0 0 finishHashProg hashTailProg] [],
  .localGet 0, .localGet 2, .add, .load64 (UInt32.ofNat headerBytes), .localSet 6,
  .localGet 6, .constI64 murmurMultiplier, .mulI64, .localSet 6,
  .localGet 6, .localGet 6, .constI64 47, .shrUI64, .xorI64, .localSet 6,
  .localGet 6, .constI64 murmurMultiplier, .mulI64, .localSet 6,
  .localGet 5, .localGet 6, .xorI64, .constI64 murmurMultiplier, .mulI64, .localSet 5,
  .localGet 2, .const 8, .add, .localSet 2,
  .br 0]

private theorem wp_finishHashProg {n : Wasm.Module} {b : Wasm.Store Unit}
    {Q : Wasm.Assertion Unit} {a l1 l2 l3 : UInt32} {l4 h l6 l7 : UInt64} {rest : Wasm.Program}
    (done : Q (.Return b [.i64 (wasmFinishHash h)])) :
    Wasm.wp n (finishHashProg ++ rest) Q b
      ⟨[.i32 a], [.i32 l1, .i32 l2, .i32 l3, .i64 l4, .i64 h, .i64 l6, .i64 l7], []⟩ {} := by
  have hMod47 : (47 : UInt64) % 64 = 47 := by decide
  simp only [finishHashProg, List.cons_append, Wasm.wp_localGet_cons, Wasm.wp_localSet_cons,
    Wasm.wp_constI64_cons, Wasm.wp_shrUI64_cons, Wasm.wp_xorI64_cons, Wasm.wp_mulI64_cons,
    Wasm.wp_ret_cons, Wasm.Locals.get, Wasm.Locals.set?, List.length_cons, List.length_nil,
    Nat.reduceAdd, Nat.reduceLT, Nat.reduceSub, ite_true, ite_false,
    List.getElem?_cons_zero, List.getElem?_cons_succ, List.set_cons_zero, List.set_cons_succ,
    hMod47]
  exact done

private theorem wp_hashTailLoop {n : Wasm.Module} {b : Wasm.Store Unit}
    {w : Word32} {s : String} {hdr : Header}
    (hStr : StringHeaderAt b.mem w s hdr)
    {Q : Wasm.Assertion Unit} {rest : Wasm.Program}
    {idx0 : Nat} {l30 : UInt32} {shift0 : Nat} {h0 l60 l70 : UInt64}
    (hLe0 : idx0 ≤ s.utf8ByteSize)
    (hShift0 : shift0 + 8 * (s.utf8ByteSize - idx0) ≤ 64)
    (done : Q (.Return b [.i64 (wasmFinishHash
      (wasmStringHashTail s.toByteArray idx0 (UInt64.ofNat shift0) h0 * murmurMultiplier))])) :
    Wasm.wp n (.loop 0 0 hashTailBodyProg :: rest) Q b
      ⟨[.i32 (UInt32.ofNat w.value)],
       [.i32 (UInt32.ofNat s.utf8ByteSize), .i32 (UInt32.ofNat idx0), .i32 l30,
        .i64 (UInt64.ofNat shift0), .i64 h0, .i64 l60, .i64 l70], []⟩ {} := by
  let finalTail := wasmStringHashTail s.toByteArray idx0 (UInt64.ofNat shift0) h0
  let Inv : Wasm.AssertionF Unit := fun st sl =>
    st = b ∧ ∃ idx l3 shiftN h l6 l7,
      idx ≤ s.utf8ByteSize ∧
      shiftN + 8 * (s.utf8ByteSize - idx) ≤ 64 ∧
      wasmStringHashTail s.toByteArray idx (UInt64.ofNat shiftN) h = finalTail ∧
      sl = ⟨[.i32 (UInt32.ofNat w.value)],
        [.i32 (UInt32.ofNat s.utf8ByteSize), .i32 (UInt32.ofNat idx), .i32 l3,
         .i64 (UInt64.ofNat shiftN), .i64 h, .i64 l6, .i64 l7], []⟩
  let μ : Wasm.Store Unit → Wasm.Locals → Nat := fun _ sl =>
    match sl.locals[1]? with
    | some (Wasm.Value.i32 i) => s.utf8ByteSize - i.toNat
    | _ => 0
  refine Wasm.wp_loop_cons Inv μ ⟨rfl, idx0, l30, shift0, h0, l60, l70, hLe0, hShift0, rfl, rfl⟩ ?_
  rintro st sl ⟨hSt, idx, l3, shiftN, h, l6, l7, hLe, hShift, hTailEq, rfl⟩
  subst st
  have hSz : s.toByteArray.size = s.utf8ByteSize := String.size_toByteArray
  have hU : UInt32.size = 4294967296 := rfl
  have hWlt : w.value < UInt32.size := by simpa [wordModulus, UInt32.size] using w.isLt
  have hWnat : (UInt32.ofNat w.value).toNat = w.value := UInt32.toNat_ofNat_of_lt' hWlt
  have hLenFits := hStr.lenFits
  have hAllocGe := hStr.allocGe
  have hInAddr := hStr.inAddrSpace
  have hInPages := hStr.inPages
  have hAlign : headerBytes + s.utf8ByteSize ≤ align8 (headerBytes + s.utf8ByteSize) := by
    unfold align8; omega
  have hLenLt : s.utf8ByteSize < UInt32.size := by
    unfold headerBytes target at hLenFits; simp at hLenFits; omega
  have hIdxLt : idx < UInt32.size := by omega
  by_cases hEqIdx : idx = s.utf8ByteSize
  · subst hEqIdx
    have hTailBase : wasmStringHashTail s.toByteArray s.utf8ByteSize (UInt64.ofNat shiftN) h = h := by
      rw [wasmStringHashTail, dite_eq_right (by omega)]
    have hEqF : h = finalTail := hTailBase.symm.trans hTailEq
    simp only [hashTailBodyProg, Wasm.wp_localGet_cons, Wasm.Locals.get,
      List.length_cons, List.length_nil, Nat.reduceAdd, Nat.reduceLT, Nat.reduceSub,
      ite_true, ite_false, List.getElem?_cons_zero, List.getElem?_cons_succ, Wasm.wp_eq_cons]
    apply Wasm.wp_iff_cons rfl
    rw [ite_eq_left (by decide)]
    simp only [List.cons_append, Wasm.wp_localGet_cons, Wasm.wp_constI64_cons,
      Wasm.wp_mulI64_cons, Wasm.wp_localSet_cons, Wasm.Locals.get, Wasm.Locals.set?,
      List.length_cons, List.length_nil, Nat.reduceAdd, Nat.reduceLT, Nat.reduceSub,
      ite_true, ite_false, List.getElem?_cons_zero, List.getElem?_cons_succ,
      List.set_cons_zero, List.set_cons_succ]
    refine wp_finishHashProg (rest := []) ?_
    simpa only [hEqF] using done
  · have hLt : idx < s.utf8ByteSize := by omega
    have hIdx1Lt : idx + 1 < UInt32.size := by omega
    have hNeU : UInt32.ofNat idx ≠ UInt32.ofNat s.utf8ByteSize := by
      intro hE
      have := congrArg UInt32.toNat hE
      rw [UInt32.toNat_ofNat_of_lt' hIdxLt, UInt32.toNat_ofNat_of_lt' hLenLt] at this
      omega
    have hIdxAdd : (1 : UInt32) + UInt32.ofNat idx = UInt32.ofNat (idx + 1) := by
      rw [UInt32.add_comm]; exact (UInt32.ofNat_add idx 1).symm
    have hShiftAdd : UInt64.ofNat shiftN + 8 = UInt64.ofNat (shiftN + 8) :=
      (UInt64.ofNat_add shiftN 8).symm
    have hAddrComm : UInt32.ofNat idx + UInt32.ofNat w.value = UInt32.ofNat w.value + UInt32.ofNat idx :=
      UInt32.add_comm _ _
    have hShiftMod : UInt64.ofNat shiftN % 64 = UInt64.ofNat shiftN := by
      apply UInt64.toNat_inj.mp
      have hS64 : shiftN < 64 := by omega
      have hU64 : UInt64.size = 18446744073709551616 := rfl
      rw [UInt64.toNat_mod, UInt64.toNat_ofNat_of_lt' (by omega),
        show (64 : UInt64).toNat = 64 from rfl, Nat.mod_eq_of_lt hS64]
    have hAddrNat : (UInt32.ofNat w.value + UInt32.ofNat idx).toNat = w.value + idx := by
      rw [UInt32.toNat_add, hWnat, UInt32.toNat_ofNat_of_lt' hIdxLt]
      exact Nat.mod_eq_of_lt (by rw [hWnat] at hInAddr; omega)
    have hLoadBound : ¬ ((UInt32.ofNat w.value + UInt32.ofNat idx).toNat +
        (UInt32.ofNat headerBytes).toNat + 1 > b.mem.pages * 65536) := by
      rw [hAddrNat, UInt32.toNat_ofNat_of_lt' (by decide : headerBytes < UInt32.size)]
      unfold wasmPageBytes at hInPages; rw [hWnat] at hInPages; omega
    have hFullAddr : (UInt32.ofNat w.value + UInt32.ofNat idx + UInt32.ofNat headerBytes).toNat =
        (UInt32.ofNat w.value).toNat + headerBytes + idx := by
      rw [UInt32.toNat_add, hAddrNat, hWnat,
        UInt32.toNat_ofNat_of_lt' (by decide : headerBytes < UInt32.size)]
      rw [Nat.mod_eq_of_lt (by rw [hWnat] at hInAddr; omega)]
      omega
    have hDataLt : idx < s.toByteArray.data.size := by change idx < s.toByteArray.size; omega
    have hReadByte : b.mem.read8 (UInt32.ofNat w.value + UInt32.ofNat idx + UInt32.ofNat headerBytes) =
        s.toByteArray.data[idx]'hDataLt := by
      unfold Wasm.Mem.read8
      rw [hFullAddr]
      exact hStr.byteAt idx hLt
    have hTailStep : wasmStringHashTail s.toByteArray (idx + 1) (UInt64.ofNat (shiftN + 8))
        (h ^^^ ((s.toByteArray.data[idx]'hDataLt).toUInt64 <<< UInt64.ofNat shiftN)) = finalTail := by
      conv_rhs => rw [← hTailEq, wasmStringHashTail]
      rw [dite_eq_left (by omega), hShiftAdd]
    simp only [hashTailBodyProg, Wasm.wp_localGet_cons, Wasm.Locals.get,
      List.length_cons, List.length_nil, Nat.reduceAdd, Nat.reduceLT, Nat.reduceSub,
      ite_true, ite_false, List.getElem?_cons_zero, List.getElem?_cons_succ, Wasm.wp_eq_cons,
      ite_eq_right hNeU]
    apply Wasm.wp_iff_cons rfl
    rw [ite_eq_right (by decide)]
    refine Wasm.wp_nil.mpr ?_
    simp only [Wasm.wp_localGet_cons, Wasm.wp_add_cons, hAddrComm, Wasm.wp_load8UI64_cons,
      ite_eq_right hLoadBound, hReadByte, Wasm.wp_shlI64_cons, hShiftMod,
      Wasm.wp_localSet_cons, Wasm.wp_xorI64_cons, Wasm.wp_const_cons,
      Wasm.wp_constI64_cons, Wasm.wp_addI64_cons, Wasm.Locals.get, Wasm.Locals.set?,
      List.length_cons, List.length_nil, Nat.reduceAdd, Nat.reduceLT, Nat.reduceSub,
      ite_true, ite_false, List.getElem?_cons_zero, List.getElem?_cons_succ,
      List.set_cons_zero, List.set_cons_succ, hIdxAdd, hShiftAdd,
      Wasm.wp_br_cons, List.take_zero, List.drop_zero, List.nil_append]
    refine ⟨⟨rfl, idx + 1, l3, shiftN + 8,
      h ^^^ ((s.toByteArray.data[idx]'hDataLt).toUInt64 <<< UInt64.ofNat shiftN), l6,
      (s.toByteArray.data[idx]'hDataLt).toUInt64 <<< UInt64.ofNat shiftN,
      by omega, by omega, hTailStep, rfl⟩, ?_⟩
    change s.utf8ByteSize - (UInt32.ofNat (idx + 1)).toNat <
      s.utf8ByteSize - (UInt32.ofNat idx).toNat
    rw [UInt32.toNat_ofNat_of_lt' hIdx1Lt, UInt32.toNat_ofNat_of_lt' hIdxLt]
    omega

private theorem wp_blockLoop {n : Wasm.Module} {b : Wasm.Store Unit}
    {w : Word32} {s : String} {hdr : Header}
    (hStr : StringHeaderAt b.mem w s hdr)
    {Q : Wasm.Assertion Unit} {rest : Wasm.Program}
    {idx0 : Nat} {l30 : UInt32} {l40 h0 l60 l70 : UInt64}
    (hLe0 : idx0 ≤ s.utf8ByteSize)
    (done : Q (.Return b [.i64 (wasmStringHashBlocks s.toByteArray idx0 h0)])) :
    Wasm.wp n (.loop 0 0 blockLoopBodyProg :: rest) Q b
      ⟨[.i32 (UInt32.ofNat w.value)],
       [.i32 (UInt32.ofNat s.utf8ByteSize), .i32 (UInt32.ofNat idx0), .i32 l30,
        .i64 l40, .i64 h0, .i64 l60, .i64 l70], []⟩ {} := by
  let targetHash := wasmStringHashBlocks s.toByteArray idx0 h0
  let Inv : Wasm.AssertionF Unit := fun st sl =>
    st = b ∧ ∃ idx l3 l4 h l6 l7,
      idx ≤ s.utf8ByteSize ∧
      wasmStringHashBlocks s.toByteArray idx h = targetHash ∧
      sl = ⟨[.i32 (UInt32.ofNat w.value)],
        [.i32 (UInt32.ofNat s.utf8ByteSize), .i32 (UInt32.ofNat idx), .i32 l3,
         .i64 l4, .i64 h, .i64 l6, .i64 l7], []⟩
  let μ : Wasm.Store Unit → Wasm.Locals → Nat := fun _ sl =>
    match sl.locals[1]? with
    | some (Wasm.Value.i32 i) => s.utf8ByteSize - i.toNat
    | _ => 0
  refine Wasm.wp_loop_cons Inv μ ⟨rfl, idx0, l30, l40, h0, l60, l70, hLe0, rfl, rfl⟩ ?_
  rintro st sl ⟨hSt, idx, l3, l4, h, l6, l7, hLe, hBlkEq, rfl⟩
  subst st
  have hSz : s.toByteArray.size = s.utf8ByteSize := String.size_toByteArray
  have hU : UInt32.size = 4294967296 := rfl
  have hWlt : w.value < UInt32.size := by simpa [wordModulus, UInt32.size] using w.isLt
  have hWnat : (UInt32.ofNat w.value).toNat = w.value := UInt32.toNat_ofNat_of_lt' hWlt
  have hLenFits := hStr.lenFits
  have hAllocGe := hStr.allocGe
  have hInAddr := hStr.inAddrSpace
  have hInPages := hStr.inPages
  have hAlign : headerBytes + s.utf8ByteSize ≤ align8 (headerBytes + s.utf8ByteSize) := by
    unfold align8; omega
  have hLenLt : s.utf8ByteSize < UInt32.size := by
    unfold headerBytes target at hLenFits; simp at hLenFits; omega
  have hIdxLt : idx < UInt32.size := by omega
  have hSubU : UInt32.ofNat s.utf8ByteSize - UInt32.ofNat idx = UInt32.ofNat (s.utf8ByteSize - idx) := by
    apply UInt32.toNat_inj.mp
    have hLeU : UInt32.ofNat idx ≤ UInt32.ofNat s.utf8ByteSize := by
      rw [UInt32.le_iff_toNat_le, UInt32.toNat_ofNat_of_lt' hIdxLt, UInt32.toNat_ofNat_of_lt' hLenLt]
      exact hLe
    rw [UInt32.toNat_sub_of_le _ _ hLeU,
      UInt32.toNat_ofNat_of_lt' hLenLt, UInt32.toNat_ofNat_of_lt' hIdxLt,
      UInt32.toNat_ofNat_of_lt' (by omega)]
  by_cases h8 : 8 ≤ s.utf8ByteSize - idx
  · have hNotLt8 : ¬ (UInt32.ofNat (s.utf8ByteSize - idx) < 8) := by
      rw [UInt32.lt_iff_toNat_lt, UInt32.toNat_ofNat_of_lt' (by omega)]
      change ¬ (s.utf8ByteSize - idx < 8); omega
    have hAddrComm : UInt32.ofNat idx + UInt32.ofNat w.value = UInt32.ofNat w.value + UInt32.ofNat idx :=
      UInt32.add_comm _ _
    have hAddrNat : (UInt32.ofNat w.value + UInt32.ofNat idx).toNat = w.value + idx := by
      rw [UInt32.toNat_add, hWnat, UInt32.toNat_ofNat_of_lt' hIdxLt]
      exact Nat.mod_eq_of_lt (by rw [hWnat] at hInAddr; omega)
    have hLoadBound : ¬ ((UInt32.ofNat w.value + UInt32.ofNat idx).toNat +
        (UInt32.ofNat headerBytes).toNat + 8 > b.mem.pages * 65536) := by
      rw [hAddrNat, UInt32.toNat_ofNat_of_lt' (by decide : headerBytes < UInt32.size)]
      unfold wasmPageBytes at hInPages; rw [hWnat] at hInPages; omega
    have hRead64 := read64_eq_le64OfBytes hStr (idx := idx) (by omega)
    have hMod47 : (47 : UInt64) % 64 = 47 := by decide
    have hIdxAdd8 : (8 : UInt32) + UInt32.ofNat idx = UInt32.ofNat (idx + 8) := by
      rw [UInt32.add_comm]; exact (UInt32.ofNat_add idx 8).symm
    have hIdx8Lt : idx + 8 < UInt32.size := by omega
    set k0 := le64OfBytes s.toByteArray idx
    set k1 := k0 * murmurMultiplier
    set k2 := k1 ^^^ (k1 >>> 47)
    set k3 := k2 * murmurMultiplier
    set h' := (h ^^^ k3) * murmurMultiplier
    have hNextBlk : wasmStringHashBlocks s.toByteArray (idx + 8) h' = targetHash := by
      conv_rhs => rw [← hBlkEq, wasmStringHashBlocks]
      rw [dite_eq_left (by omega)]
    simp only [blockLoopBodyProg, Wasm.wp_localGet_cons, Wasm.wp_sub_cons,
      hSubU, Wasm.wp_localSet_cons, Wasm.wp_const_cons, Wasm.wp_ltU_cons, ite_eq_right hNotLt8,
      Wasm.Locals.get, Wasm.Locals.set?, List.length_cons, List.length_nil,
      Nat.reduceAdd, Nat.reduceLT, Nat.reduceSub, ite_true, ite_false,
      List.getElem?_cons_zero, List.getElem?_cons_succ, List.set_cons_zero, List.set_cons_succ]
    apply Wasm.wp_iff_cons rfl
    rw [ite_eq_right (by decide)]
    refine Wasm.wp_nil.mpr ?_
    simp only [Wasm.wp_localGet_cons, Wasm.wp_add_cons, hAddrComm, Wasm.wp_load64_cons,
      ite_eq_right hLoadBound, hRead64, Wasm.wp_localSet_cons, Wasm.wp_constI64_cons,
      Wasm.wp_mulI64_cons, Wasm.wp_shrUI64_cons, hMod47, Wasm.wp_xorI64_cons,
      Wasm.wp_const_cons, hIdxAdd8, Wasm.Locals.get, Wasm.Locals.set?,
      List.length_cons, List.length_nil, Nat.reduceAdd, Nat.reduceLT, Nat.reduceSub,
      ite_true, ite_false, List.getElem?_cons_zero, List.getElem?_cons_succ,
      List.set_cons_zero, List.set_cons_succ, Wasm.wp_br_cons,
      List.take_zero, List.drop_zero, List.nil_append]
    refine ⟨⟨rfl, idx + 8, UInt32.ofNat (s.utf8ByteSize - idx), l4, h', k3, l7,
      by omega, hNextBlk, rfl⟩, ?_⟩
    change s.utf8ByteSize - (UInt32.ofNat (idx + 8)).toNat <
      s.utf8ByteSize - (UInt32.ofNat idx).toNat
    rw [UInt32.toNat_ofNat_of_lt' hIdx8Lt, UInt32.toNat_ofNat_of_lt' hIdxLt]
    omega
  · have hLt8 : UInt32.ofNat (s.utf8ByteSize - idx) < 8 := by
      rw [UInt32.lt_iff_toNat_lt, UInt32.toNat_ofNat_of_lt' (by omega)]
      change s.utf8ByteSize - idx < 8; omega
    simp only [blockLoopBodyProg, Wasm.wp_localGet_cons, Wasm.wp_sub_cons,
      hSubU, Wasm.wp_localSet_cons, Wasm.wp_const_cons, Wasm.wp_ltU_cons, ite_eq_left hLt8,
      Wasm.Locals.get, Wasm.Locals.set?, List.length_cons, List.length_nil,
      Nat.reduceAdd, Nat.reduceLT, Nat.reduceSub, ite_true, ite_false,
      List.getElem?_cons_zero, List.getElem?_cons_succ, List.set_cons_zero, List.set_cons_succ]
    apply Wasm.wp_iff_cons rfl
    rw [ite_eq_left (by decide)]
    by_cases hZero : idx = s.utf8ByteSize
    · subst hZero
      have hSub0 : s.utf8ByteSize - s.utf8ByteSize = 0 := Nat.sub_self _
      have hBlk : wasmFinishHash h = targetHash := by
        rw [← hBlkEq, wasmStringHashBlocks, dite_eq_right (by omega), ite_eq_left hSz.symm]
      simp only [hSub0, show UInt32.ofNat 0 = (0 : UInt32) from rfl,
        Wasm.wp_localGet_cons, Wasm.wp_eqz_cons, Wasm.Locals.get,
        List.length_cons, List.length_nil, Nat.reduceAdd, Nat.reduceLT, Nat.reduceSub,
        ite_true, ite_false, List.getElem?_cons_zero, List.getElem?_cons_succ]
      apply Wasm.wp_iff_cons rfl
      rw [ite_eq_left (by decide)]
      refine wp_finishHashProg (rest := []) ?_
      simpa only [hBlk] using done
    · have hNe0 : UInt32.ofNat (s.utf8ByteSize - idx) ≠ 0 := by
        intro hE
        have := congrArg UInt32.toNat hE
        rw [UInt32.toNat_ofNat_of_lt' (by omega)] at this
        change s.utf8ByteSize - idx = 0 at this; omega
      have hBlk : wasmFinishHash (wasmStringHashTail s.toByteArray idx 0 h * murmurMultiplier) =
          targetHash := by
        rw [← hBlkEq, wasmStringHashBlocks, dite_eq_right (by omega), ite_eq_right (by omega)]
      simp only [Wasm.wp_localGet_cons, Wasm.wp_eqz_cons, ite_eq_right hNe0,
        Wasm.Locals.get, List.length_cons, List.length_nil,
        Nat.reduceAdd, Nat.reduceLT, Nat.reduceSub, ite_true, ite_false,
        List.getElem?_cons_zero, List.getElem?_cons_succ]
      apply Wasm.wp_iff_cons rfl
      rw [ite_eq_right (by decide)]
      simp only [hashTailProg, Wasm.wp_constI64_cons, Wasm.wp_localSet_cons,
        Wasm.Locals.set?, List.length_cons, List.length_nil,
        Nat.reduceAdd, Nat.reduceLT, Nat.reduceSub, ite_true, ite_false,
        List.set_cons_zero, List.set_cons_succ]
      refine wp_hashTailLoop hStr (idx0 := idx) (shift0 := 0) hLe (by omega) ?_
      simpa only [show UInt64.ofNat 0 = (0 : UInt64) from rfl, hBlk] using done

/-- **`ResidentHash.stringHashFunction` (`String.hash`) full Wasm execution proof:**
On any live `StringAt b.mem w s`, terminates with unchanged store (`b' = b`) and
returns `.i64 (wasmStringHash s)`. -/
theorem stringHash_runs {sm : Fir.Wasm.Module} {n : Wasm.Module}
    {idx valIdx lenIdx expIdx : Nat} {gf gVal gLen gExp : Wasm.Function}
    {b : Wasm.Store Unit} {w : Word32} {s : String} {tail : List Wasm.Value}
    (hClosed : n.imports = [])
    (hValCall : FirTalos.callIndex? sm (.declaration ResidentString.validateName) = some valIdx)
    (hLenCall : FirTalos.callIndex? sm (.declaration ResidentString.byteLengthName) = some lenIdx)
    (hExpCall : FirTalos.callIndex? sm (.declaration ResidentString.expectedAllocationName) = some expIdx)
    (hAdapt : FirTalos.function sm ResidentHash.stringHashFunction = .ok gf)
    (hFound : n.funcs[idx]? = some gf)
    (hValAdapt : FirTalos.function sm ResidentString.validateFunction = .ok gVal)
    (hValFound : n.funcs[valIdx]? = some gVal)
    (hLenAdapt : FirTalos.function sm ResidentString.byteLengthFunction = .ok gLen)
    (hLenFound : n.funcs[lenIdx]? = some gLen)
    (hExpAdapt : FirTalos.function sm ResidentString.expectedAllocationFunction = .ok gExp)
    (hExpFound : n.funcs[expIdx]? = some gExp)
    (hStr : StringAt b.mem w s) :
    Wasm.TerminatesWith {} n idx b (.i32 (UInt32.ofNat w.value) :: tail)
      (fun b' out => b' = b ∧ out = .i64 (wasmStringHash s) :: tail) := by
  obtain ⟨hdr, hStrH⟩ := hStr
  have hBody : gf.body = [
      .localGet 0, .call valIdx,
      .localGet 0, .call lenIdx, .localSet 1,
      .constI64 11, .localGet 1, .extendUI32, .constI64 murmurMultiplier, .mulI64, .xorI64, .localSet 5,
      .const 0, .localSet 2,
      .loop 0 0 blockLoopBodyProg] ++
      FirTalos.functionTerminal sm ResidentHash.stringHashFunction := by
    refine ResidentPrimitives.adaptedFunction_body_of_exact hAdapt ?_
    have hP0 : FirTalos.findFVar? (ResidentHash.stringHashFunction.params.toList ++
        ResidentHash.stringHashFunction.locals.toList) ⟨`source⟩ = some 0 := by decide
    have hL0 : FirTalos.findFVar? (ResidentHash.stringHashFunction.params.toList ++
        ResidentHash.stringHashFunction.locals.toList) ⟨`length⟩ = some 1 := by decide
    have hL1 : FirTalos.findFVar? (ResidentHash.stringHashFunction.params.toList ++
        ResidentHash.stringHashFunction.locals.toList) ⟨`index⟩ = some 2 := by decide
    have hL2 : FirTalos.findFVar? (ResidentHash.stringHashFunction.params.toList ++
        ResidentHash.stringHashFunction.locals.toList) ⟨`remaining⟩ = some 3 := by decide
    have hL3 : FirTalos.findFVar? (ResidentHash.stringHashFunction.params.toList ++
        ResidentHash.stringHashFunction.locals.toList) ⟨`shift⟩ = some 4 := by decide
    have hL4 : FirTalos.findFVar? (ResidentHash.stringHashFunction.params.toList ++
        ResidentHash.stringHashFunction.locals.toList) ⟨`hashValue⟩ = some 5 := by decide
    have hL5 : FirTalos.findFVar? (ResidentHash.stringHashFunction.params.toList ++
        ResidentHash.stringHashFunction.locals.toList) ⟨`keyValue⟩ = some 6 := by decide
    have hL6 : FirTalos.findFVar? (ResidentHash.stringHashFunction.params.toList ++
        ResidentHash.stringHashFunction.locals.toList) ⟨`byteValue⟩ = some 7 := by decide
    have hLblBlk : FirTalos.findLabel? [some ⟨`stringHashBlockLoop⟩] ⟨`stringHashBlockLoop⟩ = some 0 := by decide
    have hLblTail : FirTalos.findLabel?
        [some ⟨`stringHashTailLoop⟩, none, none, some ⟨`stringHashBlockLoop⟩]
        ⟨`stringHashTailLoop⟩ = some 0 := by decide
    have hFinishA : ∀ lbls,
        FirTalos.instructions sm ResidentHash.stringHashFunction lbls
          [.localGet ⟨`hashValue⟩, .localGet ⟨`hashValue⟩, .i64Const .uint64 47, .i64ShrU, .i64Xor,
           .i64Const .uint64 murmurMultiplier, .i64Mul, .localSet ⟨`hashValue⟩,
           .localGet ⟨`hashValue⟩, .localGet ⟨`hashValue⟩, .i64Const .uint64 47, .i64ShrU, .i64Xor, .ret] =
        .ok finishHashProg := fun lbls => by
      simp only [FirTalos.instructions, FirTalos.instruction, hL4,
        Bind.bind, Except.bind, pure, Except.pure, finishHashProg]
    have hTailExitA :
        FirTalos.instructions sm ResidentHash.stringHashFunction
          [none, some ⟨`stringHashTailLoop⟩, none, none, some ⟨`stringHashBlockLoop⟩]
          ([.localGet ⟨`hashValue⟩, .i64Const .uint64 murmurMultiplier, .i64Mul, .localSet ⟨`hashValue⟩] ++
           [.localGet ⟨`hashValue⟩, .localGet ⟨`hashValue⟩, .i64Const .uint64 47, .i64ShrU, .i64Xor,
            .i64Const .uint64 murmurMultiplier, .i64Mul, .localSet ⟨`hashValue⟩,
            .localGet ⟨`hashValue⟩, .localGet ⟨`hashValue⟩, .i64Const .uint64 47, .i64ShrU, .i64Xor, .ret]) =
        .ok ([.localGet 5, .constI64 murmurMultiplier, .mulI64, .localSet 5] ++ finishHashProg) := by
      simp only [List.cons_append, List.nil_append, FirTalos.instructions, FirTalos.instruction,
        hL4, Bind.bind, Except.bind, pure, Except.pure, finishHashProg]
    have hTailBodyA :
        FirTalos.instructions sm ResidentHash.stringHashFunction
          [some ⟨`stringHashTailLoop⟩, none, none, some ⟨`stringHashBlockLoop⟩]
          [.localGet ⟨`index⟩, .localGet ⟨`length⟩, .i32Eq,
           .ifElse
             ([.localGet ⟨`hashValue⟩, .i64Const .uint64 murmurMultiplier, .i64Mul, .localSet ⟨`hashValue⟩] ++
              [.localGet ⟨`hashValue⟩, .localGet ⟨`hashValue⟩, .i64Const .uint64 47, .i64ShrU, .i64Xor,
               .i64Const .uint64 murmurMultiplier, .i64Mul, .localSet ⟨`hashValue⟩,
               .localGet ⟨`hashValue⟩, .localGet ⟨`hashValue⟩, .i64Const .uint64 47, .i64ShrU, .i64Xor, .ret])
             [],
           .localGet ⟨`source⟩, .localGet ⟨`index⟩, .i32Add, .i64Load8U .uint64 (UInt32.ofNat headerBytes),
           .localGet ⟨`shift⟩, .i64Shl, .localSet ⟨`byteValue⟩,
           .localGet ⟨`hashValue⟩, .localGet ⟨`byteValue⟩, .i64Xor, .localSet ⟨`hashValue⟩,
           .localGet ⟨`index⟩, .i32Const .uint32 1, .i32Add, .localSet ⟨`index⟩,
           .localGet ⟨`shift⟩, .i64Const .uint64 8, .i64Add, .localSet ⟨`shift⟩,
           .br ⟨`stringHashTailLoop⟩] = .ok hashTailBodyProg := by
      simp only [FirTalos.instructions, FirTalos.instruction,
        hP0, hL0, hL1, hL3, hL4, hL6, hLblTail, hTailExitA,
        Bind.bind, Except.bind, pure, Except.pure, hashTailBodyProg]
    have hTailA :
        FirTalos.instructions sm ResidentHash.stringHashFunction
          [none, none, some ⟨`stringHashBlockLoop⟩]
          [.i64Const .uint64 0, .localSet ⟨`shift⟩,
           .loop ⟨`stringHashTailLoop⟩
             [.localGet ⟨`index⟩, .localGet ⟨`length⟩, .i32Eq,
              .ifElse
                ([.localGet ⟨`hashValue⟩, .i64Const .uint64 murmurMultiplier, .i64Mul, .localSet ⟨`hashValue⟩] ++
                 [.localGet ⟨`hashValue⟩, .localGet ⟨`hashValue⟩, .i64Const .uint64 47, .i64ShrU, .i64Xor,
                  .i64Const .uint64 murmurMultiplier, .i64Mul, .localSet ⟨`hashValue⟩,
                  .localGet ⟨`hashValue⟩, .localGet ⟨`hashValue⟩, .i64Const .uint64 47, .i64ShrU, .i64Xor, .ret])
                [],
              .localGet ⟨`source⟩, .localGet ⟨`index⟩, .i32Add, .i64Load8U .uint64 (UInt32.ofNat headerBytes),
              .localGet ⟨`shift⟩, .i64Shl, .localSet ⟨`byteValue⟩,
              .localGet ⟨`hashValue⟩, .localGet ⟨`byteValue⟩, .i64Xor, .localSet ⟨`hashValue⟩,
              .localGet ⟨`index⟩, .i32Const .uint32 1, .i32Add, .localSet ⟨`index⟩,
              .localGet ⟨`shift⟩, .i64Const .uint64 8, .i64Add, .localSet ⟨`shift⟩,
              .br ⟨`stringHashTailLoop⟩]] = .ok hashTailProg := by
      simp only [FirTalos.instructions, FirTalos.instruction, hL3, hTailBodyA,
        Bind.bind, Except.bind, pure, Except.pure, hashTailProg]
    have hBlkBodyA :
        FirTalos.instructions sm ResidentHash.stringHashFunction [some ⟨`stringHashBlockLoop⟩]
          [.localGet ⟨`length⟩, .localGet ⟨`index⟩, .i32Sub, .localSet ⟨`remaining⟩,
           .localGet ⟨`remaining⟩, .i32Const .uint32 8, .i32LtU,
           .ifElse
             [.localGet ⟨`remaining⟩, .i32Eqz,
              .ifElse
                [.localGet ⟨`hashValue⟩, .localGet ⟨`hashValue⟩, .i64Const .uint64 47, .i64ShrU, .i64Xor,
                 .i64Const .uint64 murmurMultiplier, .i64Mul, .localSet ⟨`hashValue⟩,
                 .localGet ⟨`hashValue⟩, .localGet ⟨`hashValue⟩, .i64Const .uint64 47, .i64ShrU, .i64Xor, .ret]
                [.i64Const .uint64 0, .localSet ⟨`shift⟩,
                 .loop ⟨`stringHashTailLoop⟩
                   [.localGet ⟨`index⟩, .localGet ⟨`length⟩, .i32Eq,
                    .ifElse
                      ([.localGet ⟨`hashValue⟩, .i64Const .uint64 murmurMultiplier, .i64Mul, .localSet ⟨`hashValue⟩] ++
                       [.localGet ⟨`hashValue⟩, .localGet ⟨`hashValue⟩, .i64Const .uint64 47, .i64ShrU, .i64Xor,
                        .i64Const .uint64 murmurMultiplier, .i64Mul, .localSet ⟨`hashValue⟩,
                        .localGet ⟨`hashValue⟩, .localGet ⟨`hashValue⟩, .i64Const .uint64 47, .i64ShrU, .i64Xor, .ret])
                      [],
                    .localGet ⟨`source⟩, .localGet ⟨`index⟩, .i32Add, .i64Load8U .uint64 (UInt32.ofNat headerBytes),
                    .localGet ⟨`shift⟩, .i64Shl, .localSet ⟨`byteValue⟩,
                    .localGet ⟨`hashValue⟩, .localGet ⟨`byteValue⟩, .i64Xor, .localSet ⟨`hashValue⟩,
                    .localGet ⟨`index⟩, .i32Const .uint32 1, .i32Add, .localSet ⟨`index⟩,
                    .localGet ⟨`shift⟩, .i64Const .uint64 8, .i64Add, .localSet ⟨`shift⟩,
                    .br ⟨`stringHashTailLoop⟩]]]
             [],
           .localGet ⟨`source⟩, .localGet ⟨`index⟩, .i32Add, .i64Load .uint64 (UInt32.ofNat headerBytes),
           .localSet ⟨`keyValue⟩,
           .localGet ⟨`keyValue⟩, .i64Const .uint64 murmurMultiplier, .i64Mul, .localSet ⟨`keyValue⟩,
           .localGet ⟨`keyValue⟩, .localGet ⟨`keyValue⟩, .i64Const .uint64 47, .i64ShrU, .i64Xor, .localSet ⟨`keyValue⟩,
           .localGet ⟨`keyValue⟩, .i64Const .uint64 murmurMultiplier, .i64Mul, .localSet ⟨`keyValue⟩,
           .localGet ⟨`hashValue⟩, .localGet ⟨`keyValue⟩, .i64Xor,
           .i64Const .uint64 murmurMultiplier, .i64Mul, .localSet ⟨`hashValue⟩,
           .localGet ⟨`index⟩, .i32Const .uint32 8, .i32Add, .localSet ⟨`index⟩,
           .br ⟨`stringHashBlockLoop⟩] = .ok blockLoopBodyProg := by
      simp only [FirTalos.instructions, FirTalos.instruction,
        hP0, hL0, hL1, hL2, hL4, hL5, hLblBlk, hFinishA, hTailA,
        Bind.bind, Except.bind, pure, Except.pure, blockLoopBodyProg]
    have hBodyRaw : ResidentHash.stringHashFunction.body = [
        .localGet ⟨`source⟩,
        .call (.declaration ResidentString.validateName),
        .localGet ⟨`source⟩,
        .call (.declaration ResidentString.byteLengthName),
        .localSet ⟨`length⟩,
        .i64Const .uint64 11,
        .localGet ⟨`length⟩,
        .i64ExtendI32U .uint64,
        .i64Const .uint64 murmurMultiplier,
        .i64Mul,
        .i64Xor,
        .localSet ⟨`hashValue⟩,
        .i32Const .uint32 0,
        .localSet ⟨`index⟩,
        .loop ⟨`stringHashBlockLoop⟩
          [.localGet ⟨`length⟩, .localGet ⟨`index⟩, .i32Sub, .localSet ⟨`remaining⟩,
           .localGet ⟨`remaining⟩, .i32Const .uint32 8, .i32LtU,
           .ifElse
             [.localGet ⟨`remaining⟩, .i32Eqz,
              .ifElse
                [.localGet ⟨`hashValue⟩, .localGet ⟨`hashValue⟩, .i64Const .uint64 47, .i64ShrU, .i64Xor,
                 .i64Const .uint64 murmurMultiplier, .i64Mul, .localSet ⟨`hashValue⟩,
                 .localGet ⟨`hashValue⟩, .localGet ⟨`hashValue⟩, .i64Const .uint64 47, .i64ShrU, .i64Xor, .ret]
                [.i64Const .uint64 0, .localSet ⟨`shift⟩,
                 .loop ⟨`stringHashTailLoop⟩
                   [.localGet ⟨`index⟩, .localGet ⟨`length⟩, .i32Eq,
                    .ifElse
                      ([.localGet ⟨`hashValue⟩, .i64Const .uint64 murmurMultiplier, .i64Mul, .localSet ⟨`hashValue⟩] ++
                       [.localGet ⟨`hashValue⟩, .localGet ⟨`hashValue⟩, .i64Const .uint64 47, .i64ShrU, .i64Xor,
                        .i64Const .uint64 murmurMultiplier, .i64Mul, .localSet ⟨`hashValue⟩,
                        .localGet ⟨`hashValue⟩, .localGet ⟨`hashValue⟩, .i64Const .uint64 47, .i64ShrU, .i64Xor, .ret])
                      [],
                    .localGet ⟨`source⟩, .localGet ⟨`index⟩, .i32Add, .i64Load8U .uint64 (UInt32.ofNat headerBytes),
                    .localGet ⟨`shift⟩, .i64Shl, .localSet ⟨`byteValue⟩,
                    .localGet ⟨`hashValue⟩, .localGet ⟨`byteValue⟩, .i64Xor, .localSet ⟨`hashValue⟩,
                    .localGet ⟨`index⟩, .i32Const .uint32 1, .i32Add, .localSet ⟨`index⟩,
                    .localGet ⟨`shift⟩, .i64Const .uint64 8, .i64Add, .localSet ⟨`shift⟩,
                    .br ⟨`stringHashTailLoop⟩]]]
             [],
           .localGet ⟨`source⟩, .localGet ⟨`index⟩, .i32Add, .i64Load .uint64 (UInt32.ofNat headerBytes),
           .localSet ⟨`keyValue⟩,
           .localGet ⟨`keyValue⟩, .i64Const .uint64 murmurMultiplier, .i64Mul, .localSet ⟨`keyValue⟩,
           .localGet ⟨`keyValue⟩, .localGet ⟨`keyValue⟩, .i64Const .uint64 47, .i64ShrU, .i64Xor, .localSet ⟨`keyValue⟩,
           .localGet ⟨`keyValue⟩, .i64Const .uint64 murmurMultiplier, .i64Mul, .localSet ⟨`keyValue⟩,
           .localGet ⟨`hashValue⟩, .localGet ⟨`keyValue⟩, .i64Xor,
           .i64Const .uint64 murmurMultiplier, .i64Mul, .localSet ⟨`hashValue⟩,
           .localGet ⟨`index⟩, .i32Const .uint32 8, .i32Add, .localSet ⟨`index⟩,
           .br ⟨`stringHashBlockLoop⟩]] := rfl
    rw [hBodyRaw]
    simp only [FirTalos.instructions, FirTalos.instruction,
      hP0, hL0, hL1, hL4, hValCall, hLenCall, hBlkBodyA,
      Bind.bind, Except.bind, pure, Except.pure]
  have hSig := FirTalos.Correctness.function_preserves_signature hAdapt
  have hNP : gf.numParams = 1 := by rw [Wasm.Function.numParams, hSig.1]; rfl
  have hNR : gf.results.length = 1 := by rw [hSig.2.2]; rfl
  have hLoc : gf.locals = [.i32, .i32, .i32, .i64, .i64, .i64, .i64] := by rw [hSig.2.1]; rfl
  refine terminatesWith_of_wp_closed hClosed hFound ?_
  rw [hBody]
  have hInit : gf.toLocals ((.i32 (UInt32.ofNat w.value) :: tail).take gf.numParams).reverse =
      { params := [.i32 (UInt32.ofNat w.value)],
        locals := [.i32 0, .i32 0, .i32 0, .i64 0, .i64 0, .i64 0, .i64 0], values := [] } := by
    simp [Wasm.Function.toLocals, hNP, hLoc, Wasm.ValueType.zero]
  rw [hInit]
  simp only [List.cons_append, Wasm.wp_localGet_cons, Wasm.Locals.get,
    List.length_cons, List.length_nil, Nat.reduceAdd, Nat.reduceLT, ite_true,
    List.getElem?_cons_zero]
  refine Wasm.wp_call_tw (stringValidate_runs hClosed hExpCall hValAdapt hValFound hExpAdapt hExpFound ⟨hdr, hStrH⟩) ?_
  rintro b' _ ⟨hEq, rfl⟩; subst b'
  simp only [Wasm.wp_localGet_cons, Wasm.Locals.get, List.length_cons, List.length_nil,
    Nat.reduceAdd, Nat.reduceLT, ite_true, List.getElem?_cons_zero]
  refine Wasm.wp_call_tw (byteLength_runs hClosed hLenAdapt hLenFound ⟨hdr, hStrH⟩) ?_
  rintro b' _ ⟨hEq, rfl⟩; subst b'
  have hU : UInt32.size = 4294967296 := rfl
  have hLenLt : s.utf8ByteSize < UInt32.size := by
    have := hStrH.lenFits; unfold headerBytes target at this; simp at this; omega
  have hExt : UInt64.ofNat (UInt32.ofNat s.utf8ByteSize).toNat = UInt64.ofNat s.utf8ByteSize := by
    rw [UInt32.toNat_ofNat_of_lt' hLenLt]
  simp only [Wasm.wp_localSet_cons, Wasm.wp_constI64_cons, Wasm.wp_localGet_cons,
    Wasm.wp_extendUI32_cons, hExt, Wasm.wp_mulI64_cons, Wasm.wp_xorI64_cons,
    Wasm.wp_const_cons, Wasm.Locals.get, Wasm.Locals.set?, List.length_cons, List.length_nil,
    Nat.reduceAdd, Nat.reduceLT, Nat.reduceSub, ite_true, ite_false,
    List.getElem?_cons_zero, List.getElem?_cons_succ, List.set_cons_zero, List.set_cons_succ]
  refine wp_blockLoop hStrH (idx0 := 0) (Nat.zero_le _) ?_
  simp only [FunctionBodyPost, hNP, hNR, List.drop_succ_cons, List.drop_zero,
    List.take_succ_cons, List.take_zero, List.cons_append, List.nil_append, wasmStringHash]
  exact ⟨trivial, trivial⟩

/-! ### 3.5 Standalone `String.decEq` wrapper + `ResidentName.beqFunction` (`Lean.Name.beq`) -/

private theorem bytesRel_of_stringHeaderAt {s : MemoryState} {mem : Wasm.Mem}
    {w : Word32} {str : String} {hdr : Header}
    (memRel : ResidentMemoryRel s mem)
    (hStr : StringHeaderAt mem w str hdr) :
    BytesRel s (w.value + headerBytes) (stringUtf8Bytes str) := by
  have hWlt : w.value < UInt32.size := by simpa [wordModulus, UInt32.size] using w.isLt
  have hWnat : (UInt32.ofNat w.value).toNat = w.value := UInt32.toNat_ofNat_of_lt' hWlt
  have hLenEq : (stringUtf8Bytes str).length = str.utf8ByteSize := by
    simp [stringUtf8Bytes]
  have hInPages := hStr.inPages
  have hAllocGe := hStr.allocGe
  have hAlign : headerBytes + str.utf8ByteSize ≤ align8 (headerBytes + str.utf8ByteSize) := by
    unfold align8; omega
  have hCap : w.value + headerBytes + (stringUtf8Bytes str).length ≤ s.memory.size := by
    rw [memRel.size_eq, hLenEq]; rw [hWnat] at hInPages; unfold wasmPageBytes at hInPages ⊢; omega
  intro i b hAt
  have hi : i < (stringUtf8Bytes str).length := by
    by_contra hGe
    rw [List.getElem?_eq_none (by omega)] at hAt; cases hAt
  have hi' : i < str.utf8ByteSize := by omega
  have hB := hStr.byteAt i hi'
  rw [hWnat] at hB
  have hSync := memRel.byte_eq (w.value + headerBytes + i) (by omega)
  have hAt' : (stringUtf8Bytes str)[i]'hi = b := Option.some.inj ((List.getElem?_eq_getElem hi).symm.trans hAt)
  have hGet : (stringUtf8Bytes str)[i]'hi = str.toByteArray.data[i]'(by
      have hSz : str.toByteArray.data.size = str.utf8ByteSize := String.size_toByteArray; omega) := by
    simp [stringUtf8Bytes]
  have hMemEq : s.memory[w.value + headerBytes + i]'(by omega) = b := by
    rw [← hSync, hB, ← hGet, hAt']
  unfold LinearMemory.readByte
  rw [Array.getElem?_eq_getElem (by omega), hMemEq]

private theorem string_ordCode_eq_one_iff (s₁ s₂ : String) :
    (ordCode (String.compare s₁ s₂) = 1) ↔ s₁ = s₂ := by
  have h1 : ordCode (String.compare s₁ s₂) = 1 ↔ String.compare s₁ s₂ = .eq := by
    cases String.compare s₁ s₂ <;> simp [ordCode]
  rw [h1]
  exact Std.LawfulEqOrd.compare_eq_iff_eq (a := s₁) (b := s₂)

/-- Standalone `Wasm.TerminatesWith` theorem for `ResidentString.stringDecEqFunction`
over `StringAt`, reusing `LinkerStringRead.stringCompare_runs` and restoring scratch
word `[0..4)` identically (`b' = b`). -/
theorem stringDecEq_runs {sm : Fir.Wasm.Module} {n : Wasm.Module}
    {idx cmpIdx valIdx lenIdx expIdx : Nat} {gf gCmp gVal gLen gExp : Wasm.Function}
    {s : MemoryState} {b : Wasm.Store Unit} {w1 w2 : Word32} {s1 s2 : String}
    {tail : List Wasm.Value}
    (hClosed : n.imports = [])
    (memRel : ResidentMemoryRel s b.mem)
    (hPages : 0 < b.mem.pages)
    (hCmpCall : FirTalos.callIndex? sm (.declaration (ResidentString.externalName ``String.compare)) = some cmpIdx)
    (hValCall : FirTalos.callIndex? sm (.declaration ResidentString.validateName) = some valIdx)
    (hLenCall : FirTalos.callIndex? sm (.declaration ResidentString.byteLengthName) = some lenIdx)
    (hExpCall : FirTalos.callIndex? sm (.declaration ResidentString.expectedAllocationName) = some expIdx)
    (hAdapt : FirTalos.function sm ResidentString.stringDecEqFunction = .ok gf)
    (hFound : n.funcs[idx]? = some gf)
    (hCmpAdapt : FirTalos.function sm ResidentString.stringCompareFunction = .ok gCmp)
    (hCmpFound : n.funcs[cmpIdx]? = some gCmp)
    (hValAdapt : FirTalos.function sm ResidentString.validateFunction = .ok gVal)
    (hValFound : n.funcs[valIdx]? = some gVal)
    (hLenAdapt : FirTalos.function sm ResidentString.byteLengthFunction = .ok gLen)
    (hLenFound : n.funcs[lenIdx]? = some gLen)
    (hExpAdapt : FirTalos.function sm ResidentString.expectedAllocationFunction = .ok gExp)
    (hExpFound : n.funcs[expIdx]? = some gExp)
    (hStr1 : StringAt b.mem w1 s1) (hStr2 : StringAt b.mem w2 s2) :
    Wasm.TerminatesWith {} n idx b
      (.i32 (UInt32.ofNat w2.value) :: .i32 (UInt32.ofNat w1.value) :: tail)
      (fun b' out => b' = b ∧ out = .i32 (if s1 = s2 then 1 else 0) :: tail) := by
  obtain ⟨hdr1, hStr1H⟩ := hStr1
  obtain ⟨hdr2, hStr2H⟩ := hStr2
  have hBody : gf.body = [
      .localGet 0, .localGet 1, .call cmpIdx, .localSet 2,
      .localGet 2, .const 1, .eq, .localSet 5,
      .const 0, .load32 0, .localSet 4,
      .const 0, .localGet 5, .store32 0,
      .const 0, .load32 0, .localSet 3,
      .const 0, .localGet 4, .store32 0,
      .localGet 3, .ret] ++ FirTalos.functionTerminal sm ResidentString.stringDecEqFunction := by
    refine ResidentPrimitives.adaptedFunction_body_of_exact hAdapt ?_
    have hP0 : FirTalos.findFVar? (ResidentString.stringDecEqFunction.params.toList ++
        ResidentString.stringDecEqFunction.locals.toList)
        ResidentString.stringDecEqFunction.params[0]!.1 = some 0 := by decide
    have hP1 : FirTalos.findFVar? (ResidentString.stringDecEqFunction.params.toList ++
        ResidentString.stringDecEqFunction.locals.toList)
        ResidentString.stringDecEqFunction.params[1]!.1 = some 1 := by decide
    have hL0 : FirTalos.findFVar? (ResidentString.stringDecEqFunction.params.toList ++
        ResidentString.stringDecEqFunction.locals.toList)
        ResidentString.stringDecEqFunction.locals[0]!.1 = some 2 := by decide
    have hL1 : FirTalos.findFVar? (ResidentString.stringDecEqFunction.params.toList ++
        ResidentString.stringDecEqFunction.locals.toList)
        ResidentString.stringDecEqFunction.locals[1]!.1 = some 3 := by decide
    have hL2 : FirTalos.findFVar? (ResidentString.stringDecEqFunction.params.toList ++
        ResidentString.stringDecEqFunction.locals.toList)
        ResidentString.stringDecEqFunction.locals[2]!.1 = some 4 := by decide
    have hL3 : FirTalos.findFVar? (ResidentString.stringDecEqFunction.params.toList ++
        ResidentString.stringDecEqFunction.locals.toList)
        ResidentString.stringDecEqFunction.locals[3]!.1 = some 5 := by decide
    have hBodyRaw : ResidentString.stringDecEqFunction.body =
        [.localGet ResidentString.stringDecEqFunction.params[0]!.1,
         .localGet ResidentString.stringDecEqFunction.params[1]!.1,
         .call (.declaration (ResidentString.externalName ``String.compare)),
         .localSet ResidentString.stringDecEqFunction.locals[0]!.1,
         .localGet ResidentString.stringDecEqFunction.locals[0]!.1,
         .i32Const .uint8 1, .i32Eq,
         .localSet ResidentString.stringDecEqFunction.locals[3]!.1,
         .i32Const .uint32 0, .i32Load .uint32 0,
         .localSet ResidentString.stringDecEqFunction.locals[2]!.1,
         .i32Const .uint32 0, .localGet ResidentString.stringDecEqFunction.locals[3]!.1,
         .i32Store .uint32 0,
         .i32Const .uint32 0, .i32Load .uint8 0,
         .localSet ResidentString.stringDecEqFunction.locals[1]!.1,
         .i32Const .uint32 0, .localGet ResidentString.stringDecEqFunction.locals[2]!.1,
         .i32Store .uint32 0,
         .localGet ResidentString.stringDecEqFunction.locals[1]!.1, .ret] := rfl
    rw [hBodyRaw]
    simp only [FirTalos.instructions, FirTalos.instruction, hP0, hP1, hL0, hL1, hL2, hL3, hCmpCall,
      Bind.bind, Except.bind, pure, Except.pure]
  have hSig := FirTalos.Correctness.function_preserves_signature hAdapt
  have hNP : gf.numParams = 2 := by rw [Wasm.Function.numParams, hSig.1]; rfl
  have hNR : gf.results.length = 1 := by rw [hSig.2.2]; rfl
  have hLoc : gf.locals = [.i32, .i32, .i32, .i32] := by rw [hSig.2.1]; rfl
  have hU : UInt32.size = 4294967296 := rfl
  have hAux1 : hdr1.aux1.toNat = (stringUtf8Bytes s1).length := by
    have hLt : s1.utf8ByteSize < UInt32.size := by
      have := hStr1H.lenFits; unfold headerBytes target at this; simp at this; omega
    rw [hStr1H.len, UInt32.toNat_ofNat_of_lt' hLt]
    simp [stringUtf8Bytes]
  have hAux2 : hdr2.aux1.toNat = (stringUtf8Bytes s2).length := by
    have hLt : s2.utf8ByteSize < UInt32.size := by
      have := hStr2H.lenFits; unfold headerBytes target at this; simp at this; omega
    rw [hStr2H.len, UInt32.toNat_ofNat_of_lt' hLt]
    simp [stringUtf8Bytes]
  have hNW1 : w1.value + headerBytes + (stringUtf8Bytes s1).length ≤ UInt32.size := by
    have hWlt : w1.value < UInt32.size := by simpa [wordModulus, UInt32.size] using w1.isLt
    have hWnat : (UInt32.ofNat w1.value).toNat = w1.value := UInt32.toNat_ofNat_of_lt' hWlt
    have hAlign : headerBytes + s1.utf8ByteSize ≤ align8 (headerBytes + s1.utf8ByteSize) := by
      unfold align8; omega
    have h1 := hStr1H.inAddrSpace; have h2 := hStr1H.allocGe; rw [hWnat] at h1
    have hSz : (stringUtf8Bytes s1).length = s1.utf8ByteSize := by simp [stringUtf8Bytes]
    omega
  have hNW2 : w2.value + headerBytes + (stringUtf8Bytes s2).length ≤ UInt32.size := by
    have hWlt : w2.value < UInt32.size := by simpa [wordModulus, UInt32.size] using w2.isLt
    have hWnat : (UInt32.ofNat w2.value).toNat = w2.value := UInt32.toNat_ofNat_of_lt' hWlt
    have hAlign : headerBytes + s2.utf8ByteSize ≤ align8 (headerBytes + s2.utf8ByteSize) := by
      unfold align8; omega
    have h1 := hStr2H.inAddrSpace; have h2 := hStr2H.allocGe; rw [hWnat] at h1
    have hSz : (stringUtf8Bytes s2).length = s2.utf8ByteSize := by simp [stringUtf8Bytes]
    omega
  have hCmpRuns := stringCompare_runs (sm := sm) (nMod := n) (fnIdx := cmpIdx)
    (valIdx := valIdx) (lenIdx := lenIdx) (s := s) (b := b)
    (lAddr := w1) (rAddr := w2) (lHdr := hdr1) (rHdr := hdr2) (s₁ := s1) (s₂ := s2) (tail := [])
    memRel (.refl _) hCmpAdapt hValCall hLenCall
    (fun st => stringValidate_runs hClosed hExpCall hValAdapt hValFound hExpAdapt hExpFound ⟨hdr1, hStr1H⟩)
    (fun st => stringValidate_runs hClosed hExpCall hValAdapt hValFound hExpAdapt hExpFound ⟨hdr2, hStr2H⟩)
    (fun st => by
      have h := byteLength_runs (tail := st) hClosed hLenAdapt hLenFound ⟨hdr1, hStr1H⟩
      rwa [← hStr1H.len] at h)
    (fun st => by
      have h := byteLength_runs (tail := st) hClosed hLenAdapt hLenFound ⟨hdr2, hStr2H⟩
      rwa [← hStr2H.len] at h)
    hAux1 hAux2 hNW1 hNW2
    (bytesRel_of_stringHeaderAt memRel hStr1H) (bytesRel_of_stringHeaderAt memRel hStr2H)
    (by rw [hClosed]; rfl) (by rw [hClosed]; exact hCmpFound)
  refine terminatesWith_of_wp_closed hClosed hFound ?_
  rw [hBody]
  have hInit : gf.toLocals ((.i32 (UInt32.ofNat w2.value) :: .i32 (UInt32.ofNat w1.value) :: tail).take gf.numParams).reverse =
      { params := [.i32 (UInt32.ofNat w1.value), .i32 (UInt32.ofNat w2.value)],
        locals := [.i32 0, .i32 0, .i32 0, .i32 0], values := [] } := by
    simp [Wasm.Function.toLocals, hNP, hLoc, Wasm.ValueType.zero]
  rw [hInit]
  simp only [List.cons_append, Wasm.wp_localGet_cons, Wasm.Locals.get,
    List.length_cons, List.length_nil, Nat.reduceAdd, Nat.reduceLT, ite_true,
    List.getElem?_cons_zero, List.getElem?_cons_succ]
  refine Wasm.wp_call_tw hCmpRuns ?_
  rintro b' _ ⟨hEq, rfl⟩; subst b'
  set r : UInt32 := if ordCode (String.compare s1 s2) = 1 then 1 else 0
  have hReq : r = if s1 = s2 then 1 else 0 := by
    dsimp only [r]; by_cases h : s1 = s2
    · rw [ite_eq_left ((string_ordCode_eq_one_iff s1 s2).mpr h), ite_eq_left h]
    · rw [ite_eq_right (fun hc => h ((string_ordCode_eq_one_iff s1 s2).mp hc)), ite_eq_right h]
  rw [Wasm.wp_localSet_cons]
  simp only [Wasm.Locals.set?, List.length_cons, List.length_nil,
    Nat.reduceAdd, Nat.reduceLT, Nat.reduceSub, ite_true, ite_false,
    List.set_cons_zero, List.set_cons_succ]
  rw [Wasm.wp_localGet_cons]
  simp only [Wasm.Locals.get, List.length_cons, List.length_nil,
    Nat.reduceAdd, Nat.reduceLT, Nat.reduceSub, ite_true, ite_false,
    List.getElem?_cons_zero, List.getElem?_cons_succ]
  rw [Wasm.wp_const_cons, Wasm.wp_eq_cons]
  dsimp only
  rw [Wasm.wp_localSet_cons]
  simp only [Wasm.Locals.set?, List.length_cons, List.length_nil,
    Nat.reduceAdd, Nat.reduceLT, Nat.reduceSub, ite_true, ite_false,
    List.set_cons_zero, List.set_cons_succ]
  refine wp_retypeWord0_misc (srcIdx := 5) (savedIdx := 4) (dstIdx := 3) (val := r)
    (ps := [.i32 (UInt32.ofNat w1.value), .i32 (UInt32.ofNat w2.value)])
    (ls := [.i32 (ordCode (String.compare s1 s2)), .i32 0, .i32 0, .i32 r])
    (ls1 := [.i32 (ordCode (String.compare s1 s2)), .i32 0, .i32 (b.mem.read32 0), .i32 r])
    (ls2 := [.i32 (ordCode (String.compare s1 s2)), .i32 r, .i32 (b.mem.read32 0), .i32 r])
    hPages rfl rfl rfl rfl rfl ?_
  simp only [FunctionBodyPost, hNP, hNR, List.drop_succ_cons, List.drop_zero,
    List.take_succ_cons, List.take_zero, List.cons_append, List.nil_append, hReq]
  exact ⟨trivial, trivial⟩

private def returnDecisionProg (v : UInt32) : Wasm.Program :=
  [.const v, .extendUI32, .wrapI64, .ret]

private def validateNodeProg (paramIdx : Nat) : Wasm.Program := [
  .localGet paramIdx, .const (UInt32.ofNat heapBase), .ltU, .iff 0 0 [.unreachable] [],
  .localGet paramIdx, .const (UInt32.ofNat (target.heapAlignment - 1)), .and, .iff 0 0 [.unreachable] [],
  .localGet paramIdx, .load32 (UInt32.ofNat headerFlagsOffset), .const liveFlag, .and,
    .const 0, .eq, .iff 0 0 [.unreachable] [],
  .localGet paramIdx, .load32 (UInt32.ofNat headerKindOffset), .const ObjectKind.constructor.code, .eq,
    .const 0, .eq, .iff 0 0 [.unreachable] [],
  .localGet paramIdx, .load32 (UInt32.ofNat headerAux1Offset), .const 2, .eq,
    .const 0, .eq, .iff 0 0 [.unreachable] []]

private def nameLoopBodyProg (strEqIdx natEqIdx : Nat) : Wasm.Program :=
  [.localGet 0, .localGet 1, .eq, .iff 0 0 (returnDecisionProg 1) [],
   .localGet 0, .const 1, .and, .localGet 1, .const 1, .and, .or,
     .iff 0 0 (returnDecisionProg 0) []] ++
  validateNodeProg 0 ++ validateNodeProg 1 ++ [
   .localGet 0, .load32 (UInt32.ofNat headerAux0Offset), .localSet 2,
   .localGet 1, .load32 (UInt32.ofNat headerAux0Offset), .localSet 3,
   .localGet 2, .localGet 3, .eq, .eqz, .iff 0 0 (returnDecisionProg 0) [],
   .localGet 2, .const 1, .ltU, .eqz,
   .localGet 2, .const 3, .ltU, .and,
   .const 0, .eq, .iff 0 0 [.unreachable] [],
   .localGet 2, .const 1, .eq,
   .iff 0 0
     [.localGet 0, .load32 (UInt32.ofNat (headerBytes + objectSlotBytes)),
      .localGet 1, .load32 (UInt32.ofNat (headerBytes + objectSlotBytes)),
      .call strEqIdx, .localSet 4]
     [.localGet 0, .load32 (UInt32.ofNat (headerBytes + objectSlotBytes)),
      .localGet 1, .load32 (UInt32.ofNat (headerBytes + objectSlotBytes)),
      .call natEqIdx, .localSet 4],
   .localGet 4, .eqz, .iff 0 0 (returnDecisionProg 0) [],
   .localGet 0, .load32 (UInt32.ofNat headerBytes), .localSet 0,
   .localGet 1, .load32 (UInt32.ofNat headerBytes), .localSet 1,
   .br 0]

private theorem wp_returnDecisionProg {n : Wasm.Module} {b : Wasm.Store Unit}
    {Q : Wasm.Assertion Unit} {v : UInt32} {sl : Wasm.Locals} {rest : Wasm.Program}
    (hSl : sl.values = [])
    (done : Q (.Return b [.i32 v])) :
    Wasm.wp n (returnDecisionProg v ++ rest) Q b sl {} := by
  have hWrap : UInt32.ofNat ((UInt64.ofNat v.toNat).toNat % 2 ^ 32) = v := by
    apply UInt32.toNat_inj.mp
    have hU64 : UInt64.size = 18446744073709551616 := rfl
    have hU32 : UInt32.size = 4294967296 := rfl
    have hLt := v.toNat_lt
    rw [UInt64.toNat_ofNat_of_lt' (by omega), Nat.mod_eq_of_lt hLt,
      UInt32.toNat_ofNat_of_lt' (by omega)]
  rcases sl with ⟨ps, ls, vs⟩
  simp only at hSl; subst hSl
  simp only [returnDecisionProg, List.cons_append, Wasm.wp_const_cons, Wasm.wp_extendUI32_cons,
    Wasm.wp_wrapI64_cons, hWrap, Wasm.wp_ret_cons]
  exact done

private theorem wp_validateNodeProg {n : Wasm.Module} {b : Wasm.Store Unit}
    {Q : Wasm.Assertion Unit} {paramIdx : Nat} {addr : Word32} {tag preW compW : UInt32}
    {ps ls : List Wasm.Value} {rest : Wasm.Program}
    (hGet : (⟨ps, ls, []⟩ : Wasm.Locals).get paramIdx = some (.i32 (UInt32.ofNat addr.value)))
    (node : NameNodeAt b.mem addr tag preW compW)
    (next : Wasm.wp n rest Q b ⟨ps, ls, []⟩ {}) :
    Wasm.wp n (validateNodeProg paramIdx ++ rest) Q b ⟨ps, ls, []⟩ {} := by
  have hU : UInt32.size = 4294967296 := rfl
  have hWlt : addr.value < UInt32.size := by simpa [wordModulus, UInt32.size] using addr.isLt
  have hWnat : (UInt32.ofNat addr.value).toNat = addr.value := UInt32.toNat_ofNat_of_lt' hWlt
  have hNotLtBase : ¬ (UInt32.ofNat addr.value < UInt32.ofNat heapBase) := by
    rw [UInt32.lt_iff_toNat_lt, hWnat, UInt32.toNat_ofNat_of_lt' (by decide)]
    have := node.base; omega
  have hAligned : (UInt32.ofNat (target.heapAlignment - 1) &&& UInt32.ofNat addr.value) = 0 := by
    apply UInt32.toNat_inj.mp
    rw [UInt32.toNat_and, UInt32.toNat_ofNat_of_lt' (by decide), hWnat, Nat.and_comm]
    change (addr.value &&& 7) = 0
    rw [Nat.and_two_pow_sub_one_eq_mod addr.value 3]
    exact node.aligned
  have hBoundOff : ∀ (off : Nat), off ≤ 28 →
      ¬ ((UInt32.ofNat addr.value).toNat + (UInt32.ofNat off).toNat + 4 > b.mem.pages * 65536) := by
    intro off hoff
    rw [hWnat, UInt32.toNat_ofNat_of_lt' (by omega)]
    have hP := node.inPages; unfold wasmPageBytes headerBytes objectSlotBytes at hP; omega
  have hLiveNe : (liveFlag &&& b.mem.read32 (UInt32.ofNat addr.value + UInt32.ofNat headerFlagsOffset)) ≠ 0 := by
    rw [UInt32.and_comm]; exact node.live
  have hGetV : ∀ vs, (⟨ps, ls, vs⟩ : Wasm.Locals).get paramIdx = some (.i32 (UInt32.ofNat addr.value)) := by
    intro vs; simpa [Wasm.Locals.get] using hGet
  simp only [validateNodeProg, List.cons_append, Wasm.wp_localGet_cons, hGetV,
    Wasm.wp_const_cons, Wasm.wp_ltU_cons, ite_eq_right hNotLtBase]
  apply Wasm.wp_iff_cons rfl; rw [ite_eq_right (by decide)]; refine Wasm.wp_nil.mpr ?_
  simp only [Wasm.wp_localGet_cons, hGetV, Wasm.wp_const_cons, Wasm.wp_and_cons, hAligned]
  apply Wasm.wp_iff_cons rfl; rw [ite_eq_right (by decide)]; refine Wasm.wp_nil.mpr ?_
  simp only [Wasm.wp_localGet_cons, hGetV, Wasm.wp_load32_cons,
    ite_eq_right (hBoundOff headerFlagsOffset (by decide)), Wasm.wp_const_cons,
    Wasm.wp_and_cons, Wasm.wp_eq_cons, ite_eq_right hLiveNe]
  apply Wasm.wp_iff_cons rfl; rw [ite_eq_right (by decide)]; refine Wasm.wp_nil.mpr ?_
  simp only [Wasm.wp_localGet_cons, hGetV, Wasm.wp_load32_cons,
    ite_eq_right (hBoundOff headerKindOffset (by decide)), node.kind,
    Wasm.wp_const_cons, Wasm.wp_eq_cons, ↓reduceIte,
    show ((1 : UInt32) = 0) = False from by decide]
  apply Wasm.wp_iff_cons rfl; rw [ite_eq_right (by decide)]; refine Wasm.wp_nil.mpr ?_
  simp only [Wasm.wp_localGet_cons, hGetV, Wasm.wp_load32_cons,
    ite_eq_right (hBoundOff headerAux1Offset (by decide)), node.aux1,
    Wasm.wp_const_cons, Wasm.wp_eq_cons, ↓reduceIte,
    show ((1 : UInt32) = 0) = False from by decide]
  apply Wasm.wp_iff_cons rfl; rw [ite_eq_right (by decide)]; refine Wasm.wp_nil.mpr ?_
  exact next

private def nameDepth : Name → Nat
  | .anonymous => 0
  | .str p _ => nameDepth p + 1
  | .num p _ => nameDepth p + 1

private noncomputable def nameDepthOfWord (s : MemoryState) (mem : Wasm.Mem) (w : UInt32) : Nat :=
  open Classical in
  if h : ∃ a, NameAt s mem w a then nameDepth (Classical.choose h) else 0

private theorem nameDepthOfWord_eq {s : MemoryState} {mem : Wasm.Mem} {w : UInt32} {a : Name}
    (h : NameAt s mem w a) : nameDepthOfWord s mem w = nameDepth a := by
  classical
  unfold nameDepthOfWord
  rw [dite_eq_left ⟨a, h⟩]
  exact congrArg nameDepth (NameAt.unique (Classical.choose_spec (⟨a, h⟩ : ∃ x, NameAt s mem w x)) h)

private theorem or_one_ne_zero (x : UInt32) : (x ||| 1) ≠ 0 := by
  intro h
  have hTb := congrArg (fun v : UInt32 => v.toNat.testBit 0) h
  simp [UInt32.toNat_or] at hTb

/-- **`ResidentName.beqFunction` (`Lean.Name.beq`) full Wasm execution proof:**
On any two `NameAt s b.mem` trees `(lw, n₁)` and `(rw, n₂)` (arbitrary depth, arbitrary
UTF-8 strings, arbitrary multi-limb canonical `Nat` components), terminates with unchanged
store (`b' = b`) and returns `.i32 (if n₁ == n₂ then 1 else 0)`. -/
theorem nameBeq_runs {sm : Fir.Wasm.Module} {n : Wasm.Module}
    {idx strEqIdx cmpIdx valIdx lenIdx expIdx natEqIdx : Nat}
    {gf gStrEq gCmp gVal gLen gExp gNatEq : Wasm.Function}
    {s : MemoryState} {b : Wasm.Store Unit} {lw rw : UInt32} {n1 n2 : Name}
    {tail : List Wasm.Value}
    (hClosed : n.imports = [])
    (memRel : ResidentMemoryRel s b.mem)
    (hPages : 0 < b.mem.pages)
    (natCore : NatDecisionCoreInstalled sm n)
    (hStrEqCall : FirTalos.callIndex? sm (.declaration (ResidentString.externalName `String.decEq)) = some strEqIdx)
    (hNatEqCall : FirTalos.callIndex? sm (.declaration (ResidentBigNumeric.externalName `Nat.decEq)) = some natEqIdx)
    (hCmpCall : FirTalos.callIndex? sm (.declaration (ResidentString.externalName ``String.compare)) = some cmpIdx)
    (hValCall : FirTalos.callIndex? sm (.declaration ResidentString.validateName) = some valIdx)
    (hLenCall : FirTalos.callIndex? sm (.declaration ResidentString.byteLengthName) = some lenIdx)
    (hExpCall : FirTalos.callIndex? sm (.declaration ResidentString.expectedAllocationName) = some expIdx)
    (hAdapt : FirTalos.function sm ResidentName.beqFunction = .ok gf)
    (hFound : n.funcs[idx]? = some gf)
    (hStrEqAdapt : FirTalos.function sm ResidentString.stringDecEqFunction = .ok gStrEq)
    (hStrEqFound : n.funcs[strEqIdx]? = some gStrEq)
    (hCmpAdapt : FirTalos.function sm ResidentString.stringCompareFunction = .ok gCmp)
    (hCmpFound : n.funcs[cmpIdx]? = some gCmp)
    (hValAdapt : FirTalos.function sm ResidentString.validateFunction = .ok gVal)
    (hValFound : n.funcs[valIdx]? = some gVal)
    (hLenAdapt : FirTalos.function sm ResidentString.byteLengthFunction = .ok gLen)
    (hLenFound : n.funcs[lenIdx]? = some gLen)
    (hExpAdapt : FirTalos.function sm ResidentString.expectedAllocationFunction = .ok gExp)
    (hExpFound : n.funcs[expIdx]? = some gExp)
    (hNatEqAdapt : FirTalos.function sm ResidentBigNumeric.natDecEqFunction = .ok gNatEq)
    (hNatEqFound : n.funcs[natEqIdx]? = some gNatEq)
    (hL : NameAt s b.mem lw n1) (hR : NameAt s b.mem rw n2) :
    Wasm.TerminatesWith {} n idx b (.i32 rw :: .i32 lw :: tail)
      (fun b' out => b' = b ∧ out = .i32 (if n1 == n2 then 1 else 0) :: tail) := by
  have hBody : gf.body = [.loop 0 0 (nameLoopBodyProg strEqIdx natEqIdx)] ++
      FirTalos.functionTerminal sm ResidentName.beqFunction := by
    refine ResidentPrimitives.adaptedFunction_body_of_exact hAdapt ?_
    have hP0 : FirTalos.findFVar? (ResidentName.beqFunction.params.toList ++
        ResidentName.beqFunction.locals.toList) ⟨`left⟩ = some 0 := by decide
    have hP1 : FirTalos.findFVar? (ResidentName.beqFunction.params.toList ++
        ResidentName.beqFunction.locals.toList) ⟨`right⟩ = some 1 := by decide
    have hL0 : FirTalos.findFVar? (ResidentName.beqFunction.params.toList ++
        ResidentName.beqFunction.locals.toList) ⟨`leftTag⟩ = some 2 := by decide
    have hL1 : FirTalos.findFVar? (ResidentName.beqFunction.params.toList ++
        ResidentName.beqFunction.locals.toList) ⟨`rightTag⟩ = some 3 := by decide
    have hL2 : FirTalos.findFVar? (ResidentName.beqFunction.params.toList ++
        ResidentName.beqFunction.locals.toList) ⟨`decision⟩ = some 4 := by decide
    have hLbl : FirTalos.findLabel? [some ⟨`nameEqualityLoop⟩] ⟨`nameEqualityLoop⟩ = some 0 := by decide
    let lbls : FirTalos.LabelContext := [some ⟨`nameEqualityLoop⟩]
    have hInstAppend : ∀ a b pa pb,
        FirTalos.instructions sm ResidentName.beqFunction lbls a = .ok pa →
        FirTalos.instructions sm ResidentName.beqFunction lbls b = .ok pb →
        FirTalos.instructions sm ResidentName.beqFunction lbls (a ++ b) = .ok (pa ++ pb) := by
      intro a b pa pb ha hb
      induction a generalizing pa with
      | nil =>
        simp only [FirTalos.instructions, pure, Except.pure] at ha
        cases ha; simpa using hb
      | cons x xs ih =>
        simp only [List.cons_append, FirTalos.instructions, Bind.bind, Except.bind, pure, Except.pure] at ha ⊢
        cases hx : FirTalos.instruction sm ResidentName.beqFunction lbls x with
        | error e => rw [hx] at ha; cases ha
        | ok px =>
          rw [hx] at ha
          cases hxs : FirTalos.instructions sm ResidentName.beqFunction lbls xs with
          | error e => rw [hxs] at ha; cases ha
          | ok pxs =>
            rw [hxs] at ha; cases ha
            rw [ih pxs hxs]; rfl
    have hHeadA :
        FirTalos.instructions sm ResidentName.beqFunction lbls
          [.localGet ⟨`left⟩, .localGet ⟨`right⟩, .i32Eq,
           .ifElse [.i32Const .uint32 1, .i64ExtendI32U .uint64, .i32WrapI64 .uint8, .ret] [],
           .localGet ⟨`left⟩, .i32Const .uint32 1, .i32And,
           .localGet ⟨`right⟩, .i32Const .uint32 1, .i32And, .i32Or,
           .ifElse [.i32Const .uint32 0, .i64ExtendI32U .uint64, .i32WrapI64 .uint8, .ret] []] =
        .ok [.localGet 0, .localGet 1, .eq, .iff 0 0 (returnDecisionProg 1) [],
             .localGet 0, .const 1, .and, .localGet 1, .const 1, .and, .or,
             .iff 0 0 (returnDecisionProg 0) []] := by
      simp only [FirTalos.instructions, FirTalos.instruction, lbls,
        hP0, hP1, Bind.bind, Except.bind, pure, Except.pure, returnDecisionProg]
    have hVal0A :
        FirTalos.instructions sm ResidentName.beqFunction lbls
          [.localGet ⟨`left⟩, .i32Const .uint32 (UInt32.ofNat heapBase), .i32LtU, .ifElse [.unreachable] [],
           .localGet ⟨`left⟩, .i32Const .uint32 (UInt32.ofNat (target.heapAlignment - 1)), .i32And, .ifElse [.unreachable] [],
           .localGet ⟨`left⟩, .i32Load .uint32 (UInt32.ofNat headerFlagsOffset), .i32Const .uint32 liveFlag, .i32And,
             .i32Const .uint32 0, .i32Eq, .ifElse [.unreachable] [],
           .localGet ⟨`left⟩, .i32Load .uint32 (UInt32.ofNat headerKindOffset), .i32Const .uint32 ObjectKind.constructor.code, .i32Eq,
             .i32Const .uint32 0, .i32Eq, .ifElse [.unreachable] [],
           .localGet ⟨`left⟩, .i32Load .uint32 (UInt32.ofNat headerAux1Offset), .i32Const .uint32 2, .i32Eq,
             .i32Const .uint32 0, .i32Eq, .ifElse [.unreachable] []] =
        .ok (validateNodeProg 0) := by
      simp only [FirTalos.instructions, FirTalos.instruction, lbls,
        hP0, Bind.bind, Except.bind, pure, Except.pure, validateNodeProg]
    have hVal1A :
        FirTalos.instructions sm ResidentName.beqFunction lbls
          [.localGet ⟨`right⟩, .i32Const .uint32 (UInt32.ofNat heapBase), .i32LtU, .ifElse [.unreachable] [],
           .localGet ⟨`right⟩, .i32Const .uint32 (UInt32.ofNat (target.heapAlignment - 1)), .i32And, .ifElse [.unreachable] [],
           .localGet ⟨`right⟩, .i32Load .uint32 (UInt32.ofNat headerFlagsOffset), .i32Const .uint32 liveFlag, .i32And,
             .i32Const .uint32 0, .i32Eq, .ifElse [.unreachable] [],
           .localGet ⟨`right⟩, .i32Load .uint32 (UInt32.ofNat headerKindOffset), .i32Const .uint32 ObjectKind.constructor.code, .i32Eq,
             .i32Const .uint32 0, .i32Eq, .ifElse [.unreachable] [],
           .localGet ⟨`right⟩, .i32Load .uint32 (UInt32.ofNat headerAux1Offset), .i32Const .uint32 2, .i32Eq,
             .i32Const .uint32 0, .i32Eq, .ifElse [.unreachable] []] =
        .ok (validateNodeProg 1) := by
      simp only [FirTalos.instructions, FirTalos.instruction, lbls,
        hP1, Bind.bind, Except.bind, pure, Except.pure, validateNodeProg]
    have hMidA :
        FirTalos.instructions sm ResidentName.beqFunction lbls
          [.localGet ⟨`left⟩, .i32Load .uint32 (UInt32.ofNat headerAux0Offset), .localSet ⟨`leftTag⟩,
           .localGet ⟨`right⟩, .i32Load .uint32 (UInt32.ofNat headerAux0Offset), .localSet ⟨`rightTag⟩,
           .localGet ⟨`leftTag⟩, .localGet ⟨`rightTag⟩, .i32Eq, .i32Eqz,
           .ifElse [.i32Const .uint32 0, .i64ExtendI32U .uint64, .i32WrapI64 .uint8, .ret] [],
           .localGet ⟨`leftTag⟩, .i32Const .uint32 1, .i32LtU, .i32Eqz,
           .localGet ⟨`leftTag⟩, .i32Const .uint32 3, .i32LtU, .i32And] =
        .ok [.localGet 0, .load32 (UInt32.ofNat headerAux0Offset), .localSet 2,
             .localGet 1, .load32 (UInt32.ofNat headerAux0Offset), .localSet 3,
             .localGet 2, .localGet 3, .eq, .eqz, .iff 0 0 (returnDecisionProg 0) [],
             .localGet 2, .const 1, .ltU, .eqz,
             .localGet 2, .const 3, .ltU, .and] := by
      simp only [FirTalos.instructions, FirTalos.instruction, lbls,
        hP0, hP1, hL0, hL1, Bind.bind, Except.bind, pure, Except.pure, returnDecisionProg]
    have hTrapA :
        FirTalos.instructions sm ResidentName.beqFunction lbls
          [.i32Const .uint32 0, .i32Eq, .ifElse [.unreachable] []] =
        .ok [.const 0, .eq, .iff 0 0 [.unreachable] []] := by
      simp only [FirTalos.instructions, FirTalos.instruction, lbls,
        Bind.bind, Except.bind, pure, Except.pure]
    have hCompA :
        FirTalos.instructions sm ResidentName.beqFunction lbls
          [.localGet ⟨`leftTag⟩, .i32Const .uint32 1, .i32Eq,
           .ifElse
             [.localGet ⟨`left⟩, .i32Load .object (UInt32.ofNat (headerBytes + objectSlotBytes)),
              .localGet ⟨`right⟩, .i32Load .object (UInt32.ofNat (headerBytes + objectSlotBytes)),
              .call (.declaration (ResidentString.externalName `String.decEq)), .localSet ⟨`decision⟩]
             [.localGet ⟨`left⟩, .i32Load .tobject (UInt32.ofNat (headerBytes + objectSlotBytes)),
              .localGet ⟨`right⟩, .i32Load .tobject (UInt32.ofNat (headerBytes + objectSlotBytes)),
              .call (.declaration (ResidentBigNumeric.externalName `Nat.decEq)), .localSet ⟨`decision⟩],
           .localGet ⟨`decision⟩, .i32Eqz,
           .ifElse [.i32Const .uint32 0, .i64ExtendI32U .uint64, .i32WrapI64 .uint8, .ret] []] =
        .ok [.localGet 2, .const 1, .eq,
             .iff 0 0
               [.localGet 0, .load32 (UInt32.ofNat (headerBytes + objectSlotBytes)),
                .localGet 1, .load32 (UInt32.ofNat (headerBytes + objectSlotBytes)),
                .call strEqIdx, .localSet 4]
               [.localGet 0, .load32 (UInt32.ofNat (headerBytes + objectSlotBytes)),
                .localGet 1, .load32 (UInt32.ofNat (headerBytes + objectSlotBytes)),
                .call natEqIdx, .localSet 4],
             .localGet 4, .eqz, .iff 0 0 (returnDecisionProg 0) []] := by
      simp only [FirTalos.instructions, FirTalos.instruction, lbls,
        hP0, hP1, hL0, hL2, hStrEqCall, hNatEqCall,
        Bind.bind, Except.bind, pure, Except.pure, returnDecisionProg]
    have hEndA :
        FirTalos.instructions sm ResidentName.beqFunction lbls
          [.localGet ⟨`left⟩, .i32Load .tobject (UInt32.ofNat headerBytes), .localSet ⟨`left⟩,
           .localGet ⟨`right⟩, .i32Load .tobject (UInt32.ofNat headerBytes), .localSet ⟨`right⟩,
           .br ⟨`nameEqualityLoop⟩] =
        .ok [.localGet 0, .load32 (UInt32.ofNat headerBytes), .localSet 0,
             .localGet 1, .load32 (UInt32.ofNat headerBytes), .localSet 1,
             .br 0] := by
      simp only [FirTalos.instructions, FirTalos.instruction, lbls,
        hP0, hP1, hLbl, Bind.bind, Except.bind, pure, Except.pure]
    have hTailA :=
      hInstAppend _ _ _ _ (hInstAppend _ _ _ _ (hInstAppend _ _ _ _ hMidA hTrapA) hCompA) hEndA
    have hLoopBodyA :=
      hInstAppend _ _ _ _ (hInstAppend _ _ _ _ (hInstAppend _ _ _ _ hHeadA hVal0A) hVal1A) hTailA
    have hEqBody : ResidentName.beqFunction.body =
        [.loop ⟨`nameEqualityLoop⟩ (
          ((([.localGet ⟨`left⟩, .localGet ⟨`right⟩, .i32Eq,
             .ifElse [.i32Const .uint32 1, .i64ExtendI32U .uint64, .i32WrapI64 .uint8, .ret] [],
             .localGet ⟨`left⟩, .i32Const .uint32 1, .i32And,
             .localGet ⟨`right⟩, .i32Const .uint32 1, .i32And, .i32Or,
             .ifElse [.i32Const .uint32 0, .i64ExtendI32U .uint64, .i32WrapI64 .uint8, .ret] []] ++
            [.localGet ⟨`left⟩, .i32Const .uint32 (UInt32.ofNat heapBase), .i32LtU, .ifElse [.unreachable] [],
             .localGet ⟨`left⟩, .i32Const .uint32 (UInt32.ofNat (target.heapAlignment - 1)), .i32And, .ifElse [.unreachable] [],
             .localGet ⟨`left⟩, .i32Load .uint32 (UInt32.ofNat headerFlagsOffset), .i32Const .uint32 liveFlag, .i32And,
               .i32Const .uint32 0, .i32Eq, .ifElse [.unreachable] [],
             .localGet ⟨`left⟩, .i32Load .uint32 (UInt32.ofNat headerKindOffset), .i32Const .uint32 ObjectKind.constructor.code, .i32Eq,
               .i32Const .uint32 0, .i32Eq, .ifElse [.unreachable] [],
             .localGet ⟨`left⟩, .i32Load .uint32 (UInt32.ofNat headerAux1Offset), .i32Const .uint32 2, .i32Eq,
               .i32Const .uint32 0, .i32Eq, .ifElse [.unreachable] []]) ++
            [.localGet ⟨`right⟩, .i32Const .uint32 (UInt32.ofNat heapBase), .i32LtU, .ifElse [.unreachable] [],
             .localGet ⟨`right⟩, .i32Const .uint32 (UInt32.ofNat (target.heapAlignment - 1)), .i32And, .ifElse [.unreachable] [],
             .localGet ⟨`right⟩, .i32Load .uint32 (UInt32.ofNat headerFlagsOffset), .i32Const .uint32 liveFlag, .i32And,
               .i32Const .uint32 0, .i32Eq, .ifElse [.unreachable] [],
             .localGet ⟨`right⟩, .i32Load .uint32 (UInt32.ofNat headerKindOffset), .i32Const .uint32 ObjectKind.constructor.code, .i32Eq,
               .i32Const .uint32 0, .i32Eq, .ifElse [.unreachable] [],
             .localGet ⟨`right⟩, .i32Load .uint32 (UInt32.ofNat headerAux1Offset), .i32Const .uint32 2, .i32Eq,
               .i32Const .uint32 0, .i32Eq, .ifElse [.unreachable] []]) ++
           ((([.localGet ⟨`left⟩, .i32Load .uint32 (UInt32.ofNat headerAux0Offset), .localSet ⟨`leftTag⟩,
              .localGet ⟨`right⟩, .i32Load .uint32 (UInt32.ofNat headerAux0Offset), .localSet ⟨`rightTag⟩,
              .localGet ⟨`leftTag⟩, .localGet ⟨`rightTag⟩, .i32Eq, .i32Eqz,
              .ifElse [.i32Const .uint32 0, .i64ExtendI32U .uint64, .i32WrapI64 .uint8, .ret] [],
              .localGet ⟨`leftTag⟩, .i32Const .uint32 1, .i32LtU, .i32Eqz,
              .localGet ⟨`leftTag⟩, .i32Const .uint32 3, .i32LtU, .i32And] ++
             [.i32Const .uint32 0, .i32Eq, .ifElse [.unreachable] []]) ++
            [.localGet ⟨`leftTag⟩, .i32Const .uint32 1, .i32Eq,
             .ifElse
               [.localGet ⟨`left⟩, .i32Load .object (UInt32.ofNat (headerBytes + objectSlotBytes)),
                .localGet ⟨`right⟩, .i32Load .object (UInt32.ofNat (headerBytes + objectSlotBytes)),
                .call (.declaration (ResidentString.externalName `String.decEq)), .localSet ⟨`decision⟩]
               [.localGet ⟨`left⟩, .i32Load .tobject (UInt32.ofNat (headerBytes + objectSlotBytes)),
                .localGet ⟨`right⟩, .i32Load .tobject (UInt32.ofNat (headerBytes + objectSlotBytes)),
                .call (.declaration (ResidentBigNumeric.externalName `Nat.decEq)), .localSet ⟨`decision⟩],
             .localGet ⟨`decision⟩, .i32Eqz,
             .ifElse [.i32Const .uint32 0, .i64ExtendI32U .uint64, .i32WrapI64 .uint8, .ret] []]) ++
            [.localGet ⟨`left⟩, .i32Load .tobject (UInt32.ofNat headerBytes), .localSet ⟨`left⟩,
             .localGet ⟨`right⟩, .i32Load .tobject (UInt32.ofNat headerBytes), .localSet ⟨`right⟩,
             .br ⟨`nameEqualityLoop⟩])))] := by
      simp only [List.append_assoc]; rfl
    rw [hEqBody]
    simp only [FirTalos.instructions, FirTalos.instruction, Bind.bind, Except.bind, pure, Except.pure]
    rw [show [some ⟨`nameEqualityLoop⟩] = lbls from rfl, hLoopBodyA]
    simp only [nameLoopBodyProg, List.append_assoc]
    rfl
  have hSig := FirTalos.Correctness.function_preserves_signature hAdapt
  have hNP : gf.numParams = 2 := by rw [Wasm.Function.numParams, hSig.1]; rfl
  have hNR : gf.results.length = 1 := by rw [hSig.2.2]; rfl
  have hLoc : gf.locals = [.i32, .i32, .i32] := by rw [hSig.2.1]; rfl
  refine terminatesWith_of_wp_closed hClosed hFound ?_
  rw [hBody]
  have hInit : gf.toLocals ((.i32 rw :: .i32 lw :: tail).take gf.numParams).reverse =
      { params := [.i32 lw, .i32 rw], locals := [.i32 0, .i32 0, .i32 0], values := [] } := by
    simp [Wasm.Function.toLocals, hNP, hLoc, Wasm.ValueType.zero]
  rw [hInit]
  let Q := FunctionBodyPost gf (.i32 rw :: .i32 lw :: tail)
    (fun b' out => b' = b ∧ out = .i32 (if n1 == n2 then 1 else 0) :: tail)
  let Inv : Wasm.AssertionF Unit := fun st sl =>
    st = b ∧ ∃ a1 a2 w1 w2 l2 l3 l4,
      NameAt s b.mem w1 a1 ∧ NameAt s b.mem w2 a2 ∧ (a1 == a2) = (n1 == n2) ∧
      sl = ⟨[.i32 w1, .i32 w2], [.i32 l2, .i32 l3, .i32 l4], []⟩
  let μ : Wasm.Store Unit → Wasm.Locals → Nat := fun _ sl =>
    match sl.params[0]? with
    | some (Wasm.Value.i32 w) => nameDepthOfWord s b.mem w
    | _ => 0
  refine Wasm.wp_loop_cons Inv μ ⟨rfl, n1, n2, lw, rw, 0, 0, 0, hL, hR, rfl, rfl⟩ ?_
  rintro st sl ⟨hSt, a1, a2, w1, w2, l2, l3, l4, h1, h2, hBeq, rfl⟩
  subst st
  cases h1 with
  | anonymous =>
    by_cases hW : (1 : UInt32) = w2
    · subst hW
      have hEqN : Name.anonymous = a2 := NameAt.unique .anonymous h2
      subst hEqN
      simp only [nameLoopBodyProg, List.cons_append, List.append_assoc,
        Wasm.wp_localGet_cons, Wasm.wp_eq_cons, Wasm.Locals.get,
        List.length_cons, List.length_nil, Nat.reduceAdd, Nat.reduceLT, ite_true,
        List.getElem?_cons_zero, List.getElem?_cons_succ]
      apply Wasm.wp_iff_cons rfl
      rw [ite_eq_left (by decide)]
      refine wp_returnDecisionProg rfl ?_
      simp only [FunctionBodyPost, hNP, hNR, List.drop_succ_cons, List.drop_zero,
        List.take_succ_cons, List.take_zero, List.cons_append, List.nil_append, ← hBeq,
        beq_self_eq_true, ↓reduceIte]
      exact ⟨trivial, trivial⟩
    · have hNotEq : (Name.anonymous == a2) = false := by
        cases h2 with
        | anonymous => exact absurd rfl hW
        | str _ _ _ => rfl
        | num _ _ _ => rfl
      have hOrNe : (((1 : UInt32) &&& 1) ||| ((1 : UInt32) &&& w2)) ≠ 0 := by
        rw [UInt32.or_comm]
        simpa only [show ((1 : UInt32) &&& 1) = 1 from rfl] using or_one_ne_zero ((1 : UInt32) &&& w2)
      simp only [nameLoopBodyProg, List.cons_append, List.append_assoc,
        Wasm.wp_localGet_cons, Wasm.wp_eq_cons, ite_eq_right hW, Wasm.Locals.get,
        List.length_cons, List.length_nil, Nat.reduceAdd, Nat.reduceLT, ite_true,
        List.getElem?_cons_zero, List.getElem?_cons_succ]
      apply Wasm.wp_iff_cons rfl
      rw [ite_eq_right (by decide)]
      refine Wasm.wp_nil.mpr ?_
      simp only [Wasm.wp_localGet_cons, Wasm.wp_const_cons, Wasm.wp_and_cons, Wasm.wp_or_cons,
        Wasm.Locals.get, List.length_cons, List.length_nil, Nat.reduceAdd, Nat.reduceLT,
        ite_true, List.getElem?_cons_zero, List.getElem?_cons_succ]
      apply Wasm.wp_iff_cons rfl
      rw [ite_eq_left hOrNe]
      refine wp_returnDecisionProg rfl ?_
      simp only [FunctionBodyPost, hNP, hNR, List.drop_succ_cons, List.drop_zero,
        List.take_succ_cons, List.take_zero, List.cons_append, List.nil_append, ← hBeq, hNotEq,
        Bool.false_eq_true, ↓reduceIte]
      exact ⟨trivial, trivial⟩
  | str node1 hPre1 hStr1 =>
    rename_i addr1 strW1 preW1 pre1 str1
    by_cases hW : UInt32.ofNat addr1.value = w2
    · subst hW
      have hEqN : Name.str pre1 str1 = a2 := NameAt.unique (.str node1 hPre1 hStr1) h2
      subst hEqN
      simp only [nameLoopBodyProg, List.cons_append, List.append_assoc,
        Wasm.wp_localGet_cons, Wasm.wp_eq_cons, Wasm.Locals.get,
        List.length_cons, List.length_nil, Nat.reduceAdd, Nat.reduceLT, ite_true,
        List.getElem?_cons_zero, List.getElem?_cons_succ]
      apply Wasm.wp_iff_cons rfl
      rw [ite_eq_left (by decide)]
      refine wp_returnDecisionProg rfl ?_
      simp only [FunctionBodyPost, hNP, hNR, List.drop_succ_cons, List.drop_zero,
        List.take_succ_cons, List.take_zero, List.cons_append, List.nil_append, ← hBeq,
        beq_self_eq_true, ↓reduceIte]
      exact ⟨trivial, trivial⟩
    · simp only [nameLoopBodyProg, List.cons_append, List.append_assoc,
        Wasm.wp_localGet_cons, Wasm.wp_eq_cons, ite_eq_right hW, Wasm.Locals.get,
        List.length_cons, List.length_nil, Nat.reduceAdd, Nat.reduceLT, ite_true,
        List.getElem?_cons_zero, List.getElem?_cons_succ]
      apply Wasm.wp_iff_cons rfl
      rw [ite_eq_right (by decide)]
      refine Wasm.wp_nil.mpr ?_
      have hEv1 : ((1 : UInt32) &&& UInt32.ofNat addr1.value) = 0 := by
        rw [UInt32.and_comm]; exact nameNode_addr_even node1
      cases h2 with
      | anonymous =>
        have hOr1 : (((1 : UInt32) &&& UInt32.ofNat addr1.value) ||| ((1 : UInt32) &&& 1)) = 1 := by
          rw [hEv1]; decide
        simp only [Wasm.wp_localGet_cons, Wasm.wp_const_cons, Wasm.wp_and_cons, Wasm.wp_or_cons,
          Wasm.Locals.get, List.length_cons, List.length_nil, Nat.reduceAdd, Nat.reduceLT,
          ite_true, List.getElem?_cons_zero, List.getElem?_cons_succ, hOr1]
        apply Wasm.wp_iff_cons rfl
        rw [ite_eq_left (by decide)]
        refine wp_returnDecisionProg rfl ?_
        have hF : (Name.str pre1 str1 == Name.anonymous) = false := rfl
        simp only [FunctionBodyPost, hNP, hNR, List.drop_succ_cons, List.drop_zero,
          List.take_succ_cons, List.take_zero, List.cons_append, List.nil_append, ← hBeq, hF,
          Bool.false_eq_true, ↓reduceIte]
        exact ⟨trivial, trivial⟩
      | num node2 hPre2 hNum2 =>
        rename_i addr2 preW2 numW2 pre2 k2
        have hEv2 : ((1 : UInt32) &&& UInt32.ofNat addr2.value) = 0 := by
          rw [UInt32.and_comm]; exact nameNode_addr_even node2
        have hOr0 : (((1 : UInt32) &&& UInt32.ofNat addr1.value) |||
            ((1 : UInt32) &&& UInt32.ofNat addr2.value)) = 0 := by
          rw [hEv1, hEv2]; decide
        simp only [Wasm.wp_localGet_cons, Wasm.wp_const_cons, Wasm.wp_and_cons, Wasm.wp_or_cons,
          Wasm.Locals.get, List.length_cons, List.length_nil, Nat.reduceAdd, Nat.reduceLT,
          ite_true, List.getElem?_cons_zero, List.getElem?_cons_succ, hOr0]
        apply Wasm.wp_iff_cons rfl
        rw [ite_eq_right (by decide)]
        refine Wasm.wp_nil.mpr ?_
        refine wp_validateNodeProg (paramIdx := 0) rfl node1 ?_
        refine wp_validateNodeProg (paramIdx := 1) rfl node2 ?_
        have hB1 : ¬ ((UInt32.ofNat addr1.value).toNat + (UInt32.ofNat headerAux0Offset).toNat + 4 >
            b.mem.pages * 65536) := by
          have hLt : addr1.value < UInt32.size := by simpa [wordModulus, UInt32.size] using addr1.isLt
          rw [UInt32.toNat_ofNat_of_lt' hLt, UInt32.toNat_ofNat_of_lt' (by decide)]
          have := node1.inPages; unfold wasmPageBytes headerBytes headerAux0Offset objectSlotBytes target at *; simp at *; omega
        have hB2 : ¬ ((UInt32.ofNat addr2.value).toNat + (UInt32.ofNat headerAux0Offset).toNat + 4 >
            b.mem.pages * 65536) := by
          have hLt : addr2.value < UInt32.size := by simpa [wordModulus, UInt32.size] using addr2.isLt
          rw [UInt32.toNat_ofNat_of_lt' hLt, UInt32.toNat_ofNat_of_lt' (by decide)]
          have := node2.inPages; unfold wasmPageBytes headerBytes headerAux0Offset objectSlotBytes target at *; simp at *; omega
        simp only [Wasm.wp_localGet_cons, Wasm.wp_load32_cons, ite_eq_right hB1, ite_eq_right hB2,
          node1.aux0, node2.aux0, Wasm.wp_localSet_cons, Wasm.wp_eq_cons, Wasm.wp_eqz_cons,
          Wasm.Locals.get, Wasm.Locals.set?, List.length_cons, List.length_nil,
          Nat.reduceAdd, Nat.reduceLT, Nat.reduceSub, ite_true, ite_false,
          List.getElem?_cons_zero, List.getElem?_cons_succ, List.set_cons_zero, List.set_cons_succ,
          show ((1 : UInt32) = 2) = False from by decide]
        apply Wasm.wp_iff_cons rfl
        rw [ite_eq_left (by decide)]
        refine wp_returnDecisionProg rfl ?_
        have hF : (Name.str pre1 str1 == Name.num pre2 k2) = false := rfl
        simp only [FunctionBodyPost, hNP, hNR, List.drop_succ_cons, List.drop_zero,
          List.take_succ_cons, List.take_zero, List.cons_append, List.nil_append, ← hBeq, hF,
          Bool.false_eq_true, ↓reduceIte]
        exact ⟨trivial, trivial⟩
      | str node2 hPre2 hStr2 =>
        rename_i addr2 strW2 preW2 pre2 str2
        have hEv2 : ((1 : UInt32) &&& UInt32.ofNat addr2.value) = 0 := by
          rw [UInt32.and_comm]; exact nameNode_addr_even node2
        have hOr0 : (((1 : UInt32) &&& UInt32.ofNat addr1.value) |||
            ((1 : UInt32) &&& UInt32.ofNat addr2.value)) = 0 := by
          rw [hEv1, hEv2]; decide
        simp only [Wasm.wp_localGet_cons, Wasm.wp_const_cons, Wasm.wp_and_cons, Wasm.wp_or_cons,
          Wasm.Locals.get, List.length_cons, List.length_nil, Nat.reduceAdd, Nat.reduceLT,
          ite_true, List.getElem?_cons_zero, List.getElem?_cons_succ, hOr0]
        apply Wasm.wp_iff_cons rfl
        rw [ite_eq_right (by decide)]
        refine Wasm.wp_nil.mpr ?_
        refine wp_validateNodeProg (paramIdx := 0) rfl node1 ?_
        refine wp_validateNodeProg (paramIdx := 1) rfl node2 ?_
        have hB : ∀ {a : Word32} {tg pW cW : UInt32} (_ : NameNodeAt b.mem a tg pW cW)
            (off : Nat) (_ : off ≤ 36),
            ¬ ((UInt32.ofNat a.value).toNat + (UInt32.ofNat off).toNat + 4 > b.mem.pages * 65536) := by
          intro a tg pW cW nd off hoff
          have hLt : a.value < UInt32.size := by simpa [wordModulus, UInt32.size] using a.isLt
          rw [UInt32.toNat_ofNat_of_lt' hLt, UInt32.toNat_ofNat_of_lt' (by unfold UInt32.size; omega)]
          have := nd.inPages; unfold wasmPageBytes headerBytes objectSlotBytes target at *; simp at *; omega
        simp only [Wasm.wp_localGet_cons, Wasm.wp_load32_cons,
          ite_eq_right (hB node1 headerAux0Offset (by decide)),
          ite_eq_right (hB node2 headerAux0Offset (by decide)),
          node1.aux0, node2.aux0, Wasm.wp_localSet_cons, Wasm.wp_eq_cons, Wasm.wp_eqz_cons,
          Wasm.Locals.get, Wasm.Locals.set?, List.length_cons, List.length_nil,
          Nat.reduceAdd, Nat.reduceLT, Nat.reduceSub, ite_true, ite_false,
          List.getElem?_cons_zero, List.getElem?_cons_succ, List.set_cons_zero, List.set_cons_succ,
          show ((1 : UInt32) = 0) = False from by decide]
        apply Wasm.wp_iff_cons rfl
        rw [ite_eq_right (by decide)]
        refine Wasm.wp_nil.mpr ?_
        simp only [Wasm.wp_localGet_cons, Wasm.wp_const_cons, Wasm.wp_ltU_cons,
          Wasm.wp_eqz_cons, Wasm.wp_and_cons, Wasm.wp_eq_cons, Wasm.Locals.get,
          List.length_cons, List.length_nil, Nat.reduceAdd, Nat.reduceLT, Nat.reduceSub,
          ite_true, ite_false, List.getElem?_cons_zero, List.getElem?_cons_succ,
          show ((1 : UInt32) < 1) = False from by decide,
          show ((1 : UInt32) < 3) = True from propext ⟨fun _ => trivial, fun _ => by decide⟩,
          show ((1 : UInt32) &&& 1) = 1 from rfl,
          show ((1 : UInt32) = 0) = False from by decide]
        apply Wasm.wp_iff_cons rfl
        rw [ite_eq_right (by decide)]
        refine Wasm.wp_nil.mpr ?_
        simp only [Wasm.wp_localGet_cons, Wasm.wp_const_cons, Wasm.wp_eq_cons, Wasm.Locals.get,
          List.length_cons, List.length_nil, Nat.reduceAdd, Nat.reduceLT, Nat.reduceSub,
          ite_true, ite_false, List.getElem?_cons_zero, List.getElem?_cons_succ]
        apply Wasm.wp_iff_cons rfl
        rw [ite_eq_left (by decide)]
        simp only [Wasm.wp_localGet_cons, Wasm.wp_load32_cons,
          ite_eq_right (hB node1 (headerBytes + objectSlotBytes) (by decide)),
          ite_eq_right (hB node2 (headerBytes + objectSlotBytes) (by decide)),
          node1.slot1, node2.slot1, Wasm.Locals.get,
          List.length_cons, List.length_nil, Nat.reduceAdd, Nat.reduceLT, ite_true,
          List.getElem?_cons_zero, List.getElem?_cons_succ]
        refine Wasm.wp_call_tw
          (stringDecEq_runs hClosed memRel hPages hCmpCall hValCall hLenCall hExpCall
            hStrEqAdapt hStrEqFound hCmpAdapt hCmpFound hValAdapt hValFound hLenAdapt hLenFound
            hExpAdapt hExpFound hStr1 hStr2) ?_
        rintro b' _ ⟨hEq, rfl⟩; subst b'
        simp only [Wasm.wp_localSet_cons, Wasm.Locals.set?, List.length_cons, List.length_nil,
          Nat.reduceAdd, Nat.reduceLT, Nat.reduceSub, ite_true, ite_false,
          List.set_cons_zero, List.set_cons_succ]
        refine Wasm.wp_nil.mpr ?_
        by_cases hSEq : str1 = str2
        · subst hSEq
          simp only [↓reduceIte, Wasm.wp_eqz_cons,
            List.length_cons, List.length_nil, Nat.reduceAdd, Nat.reduceLT, Nat.reduceSub,
            List.getElem?_cons_zero, List.getElem?_cons_succ,
            show ((1 : UInt32) = 0) = False from by decide]
          apply Wasm.wp_iff_cons rfl
          rw [ite_eq_right (by decide)]
          refine Wasm.wp_nil.mpr ?_
          simp only [Wasm.wp_localGet_cons, Wasm.wp_load32_cons,
            ite_eq_right (hB node1 headerBytes (by decide)),
            ite_eq_right (hB node2 headerBytes (by decide)),
            node1.slot0, node2.slot0, Wasm.wp_localSet_cons,
            Wasm.Locals.get, Wasm.Locals.set?, List.length_cons, List.length_nil,
            Nat.reduceAdd, Nat.reduceLT, ite_true,
            List.getElem?_cons_zero, List.getElem?_cons_succ,
            List.set_cons_zero, List.set_cons_succ, Wasm.wp_br_cons,
            List.take_zero, List.drop_zero, List.nil_append]
          have hBeqPre : (pre1 == pre2) = (n1 == n2) := by
            rw [← hBeq]
            by_cases hp : pre1 = pre2 <;> simp [hp]
          refine ⟨⟨rfl, pre1, pre2, preW1, preW2, 1, 1, 1, hPre1, hPre2, hBeqPre, rfl⟩, ?_⟩
          change nameDepthOfWord s b.mem preW1 < nameDepthOfWord s b.mem (UInt32.ofNat addr1.value)
          rw [nameDepthOfWord_eq hPre1, nameDepthOfWord_eq (.str node1 hPre1 hStr1)]
          simp [nameDepth]
        · simp only [ite_eq_right hSEq, Wasm.wp_eqz_cons,
            List.length_cons, List.length_nil,
            Nat.reduceAdd, Nat.reduceLT, Nat.reduceSub, ite_true, ite_false,
            List.getElem?_cons_zero, List.getElem?_cons_succ]
          apply Wasm.wp_iff_cons rfl
          rw [ite_eq_left (by decide)]
          refine wp_returnDecisionProg rfl ?_
          have hF : (Name.str pre1 str1 == Name.str pre2 str2) = false := by
            simp [hSEq]
          simp only [FunctionBodyPost, hNP, hNR, List.drop_succ_cons, List.drop_zero,
            List.take_succ_cons, List.take_zero, List.cons_append, List.nil_append, ← hBeq, hF,
            Bool.false_eq_true, ↓reduceIte]
          exact ⟨trivial, trivial⟩
  | num node1 hPre1 hNum1 =>
    rename_i addr1 preW1 numW1 pre1 k1
    by_cases hW : UInt32.ofNat addr1.value = w2
    · subst hW
      have hEqN : Name.num pre1 k1 = a2 := NameAt.unique (.num node1 hPre1 hNum1) h2
      subst hEqN
      simp only [nameLoopBodyProg, List.cons_append, List.append_assoc,
        Wasm.wp_localGet_cons, Wasm.wp_eq_cons, Wasm.Locals.get,
        List.length_cons, List.length_nil, Nat.reduceAdd, Nat.reduceLT, ite_true,
        List.getElem?_cons_zero, List.getElem?_cons_succ]
      apply Wasm.wp_iff_cons rfl
      rw [ite_eq_left (by decide)]
      refine wp_returnDecisionProg rfl ?_
      simp only [FunctionBodyPost, hNP, hNR, List.drop_succ_cons, List.drop_zero,
        List.take_succ_cons, List.take_zero, List.cons_append, List.nil_append, ← hBeq,
        beq_self_eq_true, ↓reduceIte]
      exact ⟨trivial, trivial⟩
    · simp only [nameLoopBodyProg, List.cons_append, List.append_assoc,
        Wasm.wp_localGet_cons, Wasm.wp_eq_cons, ite_eq_right hW, Wasm.Locals.get,
        List.length_cons, List.length_nil, Nat.reduceAdd, Nat.reduceLT, ite_true,
        List.getElem?_cons_zero, List.getElem?_cons_succ]
      apply Wasm.wp_iff_cons rfl
      rw [ite_eq_right (by decide)]
      refine Wasm.wp_nil.mpr ?_
      have hEv1 : ((1 : UInt32) &&& UInt32.ofNat addr1.value) = 0 := by
        rw [UInt32.and_comm]; exact nameNode_addr_even node1
      cases h2 with
      | anonymous =>
        have hOr1 : (((1 : UInt32) &&& UInt32.ofNat addr1.value) ||| ((1 : UInt32) &&& 1)) = 1 := by
          rw [hEv1]; decide
        simp only [Wasm.wp_localGet_cons, Wasm.wp_const_cons, Wasm.wp_and_cons, Wasm.wp_or_cons,
          Wasm.Locals.get, List.length_cons, List.length_nil, Nat.reduceAdd, Nat.reduceLT,
          ite_true, List.getElem?_cons_zero, List.getElem?_cons_succ, hOr1]
        apply Wasm.wp_iff_cons rfl
        rw [ite_eq_left (by decide)]
        refine wp_returnDecisionProg rfl ?_
        have hF : (Name.num pre1 k1 == Name.anonymous) = false := rfl
        simp only [FunctionBodyPost, hNP, hNR, List.drop_succ_cons, List.drop_zero,
          List.take_succ_cons, List.take_zero, List.cons_append, List.nil_append, ← hBeq, hF,
          Bool.false_eq_true, ↓reduceIte]
        exact ⟨trivial, trivial⟩
      | str node2 hPre2 hStr2 =>
        rename_i addr2 strW2 preW2 pre2 str2
        have hEv2 : ((1 : UInt32) &&& UInt32.ofNat addr2.value) = 0 := by
          rw [UInt32.and_comm]; exact nameNode_addr_even node2
        have hOr0 : (((1 : UInt32) &&& UInt32.ofNat addr1.value) |||
            ((1 : UInt32) &&& UInt32.ofNat addr2.value)) = 0 := by
          rw [hEv1, hEv2]; decide
        simp only [Wasm.wp_localGet_cons, Wasm.wp_const_cons, Wasm.wp_and_cons, Wasm.wp_or_cons,
          Wasm.Locals.get, List.length_cons, List.length_nil, Nat.reduceAdd, Nat.reduceLT,
          ite_true, List.getElem?_cons_zero, List.getElem?_cons_succ, hOr0]
        apply Wasm.wp_iff_cons rfl
        rw [ite_eq_right (by decide)]
        refine Wasm.wp_nil.mpr ?_
        refine wp_validateNodeProg (paramIdx := 0) rfl node1 ?_
        refine wp_validateNodeProg (paramIdx := 1) rfl node2 ?_
        have hB1 : ¬ ((UInt32.ofNat addr1.value).toNat + (UInt32.ofNat headerAux0Offset).toNat + 4 >
            b.mem.pages * 65536) := by
          have hLt : addr1.value < UInt32.size := by simpa [wordModulus, UInt32.size] using addr1.isLt
          rw [UInt32.toNat_ofNat_of_lt' hLt, UInt32.toNat_ofNat_of_lt' (by decide)]
          have := node1.inPages; unfold wasmPageBytes headerBytes headerAux0Offset objectSlotBytes target at *; simp at *; omega
        have hB2 : ¬ ((UInt32.ofNat addr2.value).toNat + (UInt32.ofNat headerAux0Offset).toNat + 4 >
            b.mem.pages * 65536) := by
          have hLt : addr2.value < UInt32.size := by simpa [wordModulus, UInt32.size] using addr2.isLt
          rw [UInt32.toNat_ofNat_of_lt' hLt, UInt32.toNat_ofNat_of_lt' (by decide)]
          have := node2.inPages; unfold wasmPageBytes headerBytes headerAux0Offset objectSlotBytes target at *; simp at *; omega
        simp only [Wasm.wp_localGet_cons, Wasm.wp_load32_cons, ite_eq_right hB1, ite_eq_right hB2,
          node1.aux0, node2.aux0, Wasm.wp_localSet_cons, Wasm.wp_eq_cons, Wasm.wp_eqz_cons,
          Wasm.Locals.get, Wasm.Locals.set?, List.length_cons, List.length_nil,
          Nat.reduceAdd, Nat.reduceLT, Nat.reduceSub, ite_true, ite_false,
          List.getElem?_cons_zero, List.getElem?_cons_succ, List.set_cons_zero, List.set_cons_succ,
          show ((2 : UInt32) = 1) = False from by decide]
        apply Wasm.wp_iff_cons rfl
        rw [ite_eq_left (by decide)]
        refine wp_returnDecisionProg rfl ?_
        have hF : (Name.num pre1 k1 == Name.str pre2 str2) = false := rfl
        simp only [FunctionBodyPost, hNP, hNR, List.drop_succ_cons, List.drop_zero,
          List.take_succ_cons, List.take_zero, List.cons_append, List.nil_append, ← hBeq, hF,
          Bool.false_eq_true, ↓reduceIte]
        exact ⟨trivial, trivial⟩
      | num node2 hPre2 hNum2 =>
        rename_i addr2 preW2 numW2 pre2 k2
        have hEv2 : ((1 : UInt32) &&& UInt32.ofNat addr2.value) = 0 := by
          rw [UInt32.and_comm]; exact nameNode_addr_even node2
        have hOr0 : (((1 : UInt32) &&& UInt32.ofNat addr1.value) |||
            ((1 : UInt32) &&& UInt32.ofNat addr2.value)) = 0 := by
          rw [hEv1, hEv2]; decide
        simp only [Wasm.wp_localGet_cons, Wasm.wp_const_cons, Wasm.wp_and_cons, Wasm.wp_or_cons,
          Wasm.Locals.get, List.length_cons, List.length_nil, Nat.reduceAdd, Nat.reduceLT,
          ite_true, List.getElem?_cons_zero, List.getElem?_cons_succ, hOr0]
        apply Wasm.wp_iff_cons rfl
        rw [ite_eq_right (by decide)]
        refine Wasm.wp_nil.mpr ?_
        refine wp_validateNodeProg (paramIdx := 0) rfl node1 ?_
        refine wp_validateNodeProg (paramIdx := 1) rfl node2 ?_
        have hB : ∀ {a : Word32} {tg pW cW : UInt32} (_ : NameNodeAt b.mem a tg pW cW)
            (off : Nat) (_ : off ≤ 36),
            ¬ ((UInt32.ofNat a.value).toNat + (UInt32.ofNat off).toNat + 4 > b.mem.pages * 65536) := by
          intro a tg pW cW nd off hoff
          have hLt : a.value < UInt32.size := by simpa [wordModulus, UInt32.size] using a.isLt
          rw [UInt32.toNat_ofNat_of_lt' hLt, UInt32.toNat_ofNat_of_lt' (by unfold UInt32.size; omega)]
          have := nd.inPages; unfold wasmPageBytes headerBytes objectSlotBytes target at *; simp at *; omega
        simp only [Wasm.wp_localGet_cons, Wasm.wp_load32_cons,
          ite_eq_right (hB node1 headerAux0Offset (by decide)),
          ite_eq_right (hB node2 headerAux0Offset (by decide)),
          node1.aux0, node2.aux0, Wasm.wp_localSet_cons, Wasm.wp_eq_cons, Wasm.wp_eqz_cons,
          Wasm.Locals.get, Wasm.Locals.set?, List.length_cons, List.length_nil,
          Nat.reduceAdd, Nat.reduceLT, Nat.reduceSub, ite_true, ite_false,
          List.getElem?_cons_zero, List.getElem?_cons_succ, List.set_cons_zero, List.set_cons_succ,
          show ((1 : UInt32) = 0) = False from by decide]
        apply Wasm.wp_iff_cons rfl
        rw [ite_eq_right (by decide)]
        refine Wasm.wp_nil.mpr ?_
        simp only [Wasm.wp_localGet_cons, Wasm.wp_const_cons, Wasm.wp_ltU_cons,
          Wasm.wp_eqz_cons, Wasm.wp_and_cons, Wasm.wp_eq_cons, Wasm.Locals.get,
          List.length_cons, List.length_nil, Nat.reduceAdd, Nat.reduceLT, Nat.reduceSub,
          ite_true, ite_false, List.getElem?_cons_zero, List.getElem?_cons_succ,
          show ((2 : UInt32) < 1) = False from by decide,
          show ((2 : UInt32) < 3) = True from propext ⟨fun _ => trivial, fun _ => by decide⟩,
          show ((1 : UInt32) &&& 1) = 1 from rfl,
          show ((1 : UInt32) = 0) = False from by decide]
        apply Wasm.wp_iff_cons rfl
        rw [ite_eq_right (by decide)]
        refine Wasm.wp_nil.mpr ?_
        simp only [Wasm.wp_localGet_cons, Wasm.wp_const_cons, Wasm.wp_eq_cons, Wasm.Locals.get,
          List.length_cons, List.length_nil, Nat.reduceAdd, Nat.reduceLT, Nat.reduceSub,
          ite_true, ite_false, List.getElem?_cons_zero, List.getElem?_cons_succ,
          show ((2 : UInt32) = 1) = False from by decide]
        apply Wasm.wp_iff_cons rfl
        rw [ite_eq_right (by decide)]
        simp only [Wasm.wp_localGet_cons, Wasm.wp_load32_cons,
          ite_eq_right (hB node1 (headerBytes + objectSlotBytes) (by decide)),
          ite_eq_right (hB node2 (headerBytes + objectSlotBytes) (by decide)),
          node1.slot1, node2.slot1, Wasm.Locals.get,
          List.length_cons, List.length_nil, Nat.reduceAdd, Nat.reduceLT, ite_true,
          List.getElem?_cons_zero, List.getElem?_cons_succ]
        have hNatEqRuns := natDecision_runs (env := ({} : Wasm.HostEnv Unit)) (sm := sm) (n := n)
          natCore (kind := .eq) (g := gNatEq) (i := natEqIdx) (s := s) (store := b)
          (lw := numW1) (rw := numW2) (x := k1) (y := k2) (tail := [])
          memRel hNatEqAdapt (by rw [hClosed]; rfl) (by rw [hClosed]; exact hNatEqFound)
          hNum1 hNum2
        refine Wasm.wp_call_tw hNatEqRuns ?_
        rintro b' _ ⟨hEq, rfl⟩; subst b'
        simp only [Wasm.wp_localSet_cons, Wasm.Locals.set?, List.length_cons, List.length_nil,
          Nat.reduceAdd, Nat.reduceLT, Nat.reduceSub, ite_true, ite_false,
          List.set_cons_zero, List.set_cons_succ]
        refine Wasm.wp_nil.mpr ?_
        by_cases hKEq : k1 = k2
        · subst hKEq
          have hBW : boolWord (natDecisionBool .eq k1 k1) = 1 := by
            simp [boolWord, natDecisionBool]
          simp only [hBW, Wasm.wp_eqz_cons,
            List.length_cons, List.length_nil, Nat.reduceAdd, Nat.reduceLT, Nat.reduceSub,
            ite_true, ite_false, List.getElem?_cons_zero, List.getElem?_cons_succ,
            show ((1 : UInt32) = 0) = False from by decide]
          apply Wasm.wp_iff_cons rfl
          rw [ite_eq_right (by decide)]
          refine Wasm.wp_nil.mpr ?_
          simp only [Wasm.wp_localGet_cons, Wasm.wp_load32_cons,
            ite_eq_right (hB node1 headerBytes (by decide)),
            ite_eq_right (hB node2 headerBytes (by decide)),
            node1.slot0, node2.slot0, Wasm.wp_localSet_cons,
            Wasm.Locals.get, Wasm.Locals.set?, List.length_cons, List.length_nil,
            Nat.reduceAdd, Nat.reduceLT, ite_true,
            List.getElem?_cons_zero, List.getElem?_cons_succ,
            List.set_cons_zero, List.set_cons_succ, Wasm.wp_br_cons,
            List.take_zero, List.drop_zero, List.nil_append]
          have hBeqPre : (pre1 == pre2) = (n1 == n2) := by
            rw [← hBeq]
            by_cases hp : pre1 = pre2 <;> simp [hp]
          refine ⟨⟨rfl, pre1, pre2, preW1, preW2, 2, 2, 1, hPre1, hPre2, hBeqPre, rfl⟩, ?_⟩
          change nameDepthOfWord s b.mem preW1 < nameDepthOfWord s b.mem (UInt32.ofNat addr1.value)
          rw [nameDepthOfWord_eq hPre1, nameDepthOfWord_eq (.num node1 hPre1 hNum1)]
          simp [nameDepth]
        · have hBW : boolWord (natDecisionBool .eq k1 k2) = 0 := by
            simp [boolWord, natDecisionBool, hKEq]
          simp only [hBW, Wasm.wp_eqz_cons,
            List.length_cons, List.length_nil,
            Nat.reduceAdd, Nat.reduceLT, Nat.reduceSub, ite_true, ite_false,
            List.getElem?_cons_zero, List.getElem?_cons_succ]
          apply Wasm.wp_iff_cons rfl
          rw [ite_eq_left (by decide)]
          refine wp_returnDecisionProg rfl ?_
          have hF : (Name.num pre1 k1 == Name.num pre2 k2) = false := by
            simp [hKEq]
          simp only [FunctionBodyPost, hNP, hNR, List.drop_succ_cons, List.drop_zero,
            List.take_succ_cons, List.take_zero, List.cons_append, List.nil_append, ← hBeq, hF,
            Bool.false_eq_true, ↓reduceIte]
          exact ⟨trivial, trivial⟩

/-! ### 3.6 `HostedStoreRel` / Disjoint-Heap Frame Preservation Corollaries -/

/-- Any pure helper whose execution preserves `b' = b` trivially preserves `HostedStoreRel`
(and every disjoint memory region, frontier global, and live heap invariant). -/
theorem hostedStoreRel_of_store_unchanged
    {n : Wasm.Module} {T : Table} {start g world0 : Nat}
    {dispatch : ClosureDispatchTable} {descriptors : ClosureDescriptorTable}
    {lowInv : (Nat → UInt8) → Array ConcreteExternalEvent → Prop}
    {a : Wasm.Store Host} {b b' : Wasm.Store Unit}
    (rel : HostedStoreRel n T start g world0 dispatch descriptors lowInv a b) (hEq : b' = b) :
    HostedStoreRel n T start g world0 dispatch descriptors lowInv a b' := by
  subst hEq; exact rel

end FirTalos.Binary.LinkerMiscResident
