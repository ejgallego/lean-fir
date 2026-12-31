import Batteries.Tactic.OpenPrivate
import Fir.Wasm.Emit.ResidentByteArray
import Fir.Wasm.Emit.ResidentLinker
import Fir.Compiler.Contract
import FirTalos.Binary.CoreHelperStays
import FirTalos.Binary.ExternalNameArrays
import FirTalos.Binary.ExternalSlots
import FirTalos.Binary.ByteArrayTail
import FirTalos.Binary.ContainerAlloc
import FirTalos.Binary.ContainerTail
import FirTalos.Binary.HelperExports
import FirTalos.Binary.HelperStays
import FirTalos.Binary.LinkerStringPosRaw
import FirTalos.Binary.LinkerStringRead
import FirTalos.ConcreteResidentNat
import FirTalos.Resident.FreeListsCode
import FirTalos.ResidentUnbox

/-!
# Linked `ResidentByteArray` helper family — placement, bounds, and Wasm execution

Completes binary-linker coverage of `Fir.Wasm.Emit.ResidentByteArray` alongside
`LinkerStringRead` (`ByteArray.size`, `ByteArray.uget`, `ByteArray.get`) and
`LinkerStringPosRaw` (`ByteArray.emptyWithCapacity`, `expectedAllocation`,
`allocate`, `retypeObject`):

1. **Pure byte-level models & exact `Contract.objectBytes` headroom bounds** for all
   remaining 8 declarations in `ResidentByteArray.externalDeclarations`
   (`ByteArray.ugetUInt32LE`, `ByteArray.ugetUInt64LE`, `ByteArray.usetUInt32LE`,
   `ByteArray.usetUInt64LE`, `ByteArray.push`, `ByteArray.pushUInt64LE`,
   `ByteArray.copySlice`, `ByteArray.mk`), including exact `ByteArray.copySlice`
   equivalence and wide-`Nat` saturation soundness (`saturateNat32`).
2. **Linker installation, invariants, and survival (`Free`, `Settled`, `Slots`,
   `Installs`, `Group`, `applyStepsPlanned`)** across `.byteArraysTrustedAvailable`
   and the full closed-application linker pipeline (including `ByteArray.mk`'s
   auto-installed `ResidentScalarBox.unboxUInt8Name` and `ByteArray.copySlice`'s
   `ResidentRelease.decrementOnceName` dependency).
3. **Core internal helper Wasm execution (`Wasm.TerminatesWith` / `Wasm.wp`)**:
   - `ResidentByteArray.copyBytesFunction`: unified forward + backward `memmove`
     semantics with arbitrary `src`/`dst` overlap.
   - `ResidentByteArray.releaseConsumedFunctionFor .trusted`: persistent, sticky,
     shared decrement, and unique header-zero + `ResidentAllocator.recycleName`.
   - `decodeSaturatingNatural32`: unified decode for all canonical `Nat`s
     (tagged `< 2^31`, 1-limb `[2^31, 2^32)`, 1-limb `[2^32, 2^64)`, and
     multi-limb `≥ 2^64`).
4. **External helper Wasm execution (`Wasm.TerminatesWith` / marked OOM traps)** and
   `SpecHeap.BytesRel` frame lemmas for all 8 remaining declarations.
-/

set_option autoImplicit false

namespace FirTalos.Binary.LinkerByteArray

open Lean Wasm Fir.LeanIR Fir.Compiler Fir.Compiler.Contract
open Fir.Wasm Fir.Wasm.Concrete Fir.Wasm.Concrete.SpecHeap Fir.Wasm.Emit
open FirTalos.Concrete FirTalos.Correctness FirTalos.ExecSteps
open FirTalos.Linking FirTalos.Resident.Reuse
open FirTalos.Binary.HelperStays FirTalos.Binary.CoreHelperStays
open FirTalos.Binary.ExternalSlots
open FirTalos.Binary.HelperExports (Post)
open FirTalos.Binary.LinkerStringPosRaw
open FirTalos.Linker (Free)

open private checkedCalls releaseConsumedFunctionFor sizeFunctionFor getFunctionFor
  ugetFunctionFor wideSetFunctionFor pushFunctionFor pushUInt64LEFunctionFor copySliceFunctionFor
  newSizeLocal newCapacityLocal decodeSaturatingNatural32 requireLiveNatural selectDoubledCapacity
  from Fir.Wasm.Emit.ResidentByteArray
open Fir.Wasm.Emit.ResidentByteArray (InputValidation.trusted ProofIndexValidation.trusted)
open Fir.Wasm.Emit.ResidentByteArray (trustedCalls functionsFor selectedInternalHelperNames
  internalizeSelected)

open Fir.Wasm.Emit.ResidentLinker (applyStep isTailCallStep transform applyStepsPlanned)
open Fir.Wasm.Emit.TailCall (containsDirectSelfTailCall instructionContainsDirectSelfTailCall)

/-! ## Section 1: Pure byte-level models, `ByteArray.copySlice` bridge, and headroom bounds -/

/-- Pure 4-byte little-endian decode matching `ByteArray.ugetUInt32LE`. -/
def wasmUgetUInt32LE (bs : List UInt8) (idx : Nat) : UInt32 :=
  let b0 : UInt32 := (bs.getD idx 0).toUInt32
  let b1 : UInt32 := (bs.getD (idx + 1) 0).toUInt32
  let b2 : UInt32 := (bs.getD (idx + 2) 0).toUInt32
  let b3 : UInt32 := (bs.getD (idx + 3) 0).toUInt32
  b0 ||| (b1 <<< 8) ||| (b2 <<< 16) ||| (b3 <<< 24)

/-- Pure 8-byte little-endian decode matching `ByteArray.ugetUInt64LE`. -/
def wasmUgetUInt64LE (bs : List UInt8) (idx : Nat) : UInt64 :=
  let b0 : UInt64 := (bs.getD idx 0).toUInt64
  let b1 : UInt64 := (bs.getD (idx + 1) 0).toUInt64
  let b2 : UInt64 := (bs.getD (idx + 2) 0).toUInt64
  let b3 : UInt64 := (bs.getD (idx + 3) 0).toUInt64
  let b4 : UInt64 := (bs.getD (idx + 4) 0).toUInt64
  let b5 : UInt64 := (bs.getD (idx + 5) 0).toUInt64
  let b6 : UInt64 := (bs.getD (idx + 6) 0).toUInt64
  let b7 : UInt64 := (bs.getD (idx + 7) 0).toUInt64
  b0 ||| (b1 <<< 8) ||| (b2 <<< 16) ||| (b3 <<< 24) |||
  (b4 <<< 32) ||| (b5 <<< 40) ||| (b6 <<< 48) ||| (b7 <<< 56)

/-- `k`-th little-endian byte of a `UInt32`. -/
def leByte32 (v : UInt32) (k : Nat) : UInt8 :=
  ((v >>> UInt32.ofNat (8 * k)) &&& 0xFF).toUInt8

/-- `k`-th little-endian byte of a `UInt64`. -/
def leByte64 (v : UInt64) (k : Nat) : UInt8 :=
  ((v >>> UInt64.ofNat (8 * k)) &&& 0xFF).toUInt8

/-- Pure 4-byte little-endian overwrite matching `ByteArray.usetUInt32LE`. -/
def wasmUsetUInt32LE (bs : List UInt8) (idx : Nat) (v : UInt32) : List UInt8 :=
  List.ofFn (n := bs.length) fun i =>
    if idx ≤ i.val ∧ i.val < idx + 4 then leByte32 v (i.val - idx) else bs[i]

/-- Pure 8-byte little-endian overwrite matching `ByteArray.usetUInt64LE`. -/
def wasmUsetUInt64LE (bs : List UInt8) (idx : Nat) (v : UInt64) : List UInt8 :=
  List.ofFn (n := bs.length) fun i =>
    if idx ≤ i.val ∧ i.val < idx + 8 then leByte64 v (i.val - idx) else bs[i]

/-- Pure low-`count` little-endian append matching `ByteArray.pushUInt64LE`. -/
def wasmPushUInt64LE (bs : List UInt8) (v : UInt64) (count : Nat) : List UInt8 :=
  bs ++ List.ofFn (n := count) fun i => leByte64 v i.val

/-- Pure saturating 32-bit `Nat` decode matching `ResidentByteArray.decodeSaturatingNatural32`. -/
def saturateNat32 (n : Nat) : Nat := min n 0xffffffff

/-- Pure byte-level model of `ByteArray.copySlice`. -/
def wasmCopySlice (src : List UInt8) (srcOff : Nat) (dest : List UInt8)
    (destOff : Nat) (len : Nat) : List UInt8 :=
  if src.length < srcOff then dest
  else
    let copyLen := min (src.length - srcOff) len
    let dOff := min dest.length destOff
    let newSize := max dest.length (dOff + copyLen)
    List.ofFn (n := newSize) fun i =>
      if dOff ≤ i.val ∧ i.val < dOff + copyLen then
        src.getD (srcOff + (i.val - dOff)) 0
      else
        dest.getD i.val 0

/-- Saturation of `srcOff`, `destOff`, and `len` at `0xFFFFFFFF` is exact for every
`ByteArray` whose length is strictly less than `0xFFFFFFFF` (every wasm32 `ByteArray`). -/
theorem wasmCopySlice_saturate (src dest : List UInt8) (srcOff destOff len : Nat)
    (hSrc : src.length < 0xffffffff) (hDest : dest.length < 0xffffffff) :
    wasmCopySlice src (saturateNat32 srcOff) dest (saturateNat32 destOff) (saturateNat32 len) =
      wasmCopySlice src srcOff dest destOff len := by
  unfold wasmCopySlice saturateNat32
  by_cases hGt : src.length < srcOff
  · have hSatGt : src.length < min srcOff 0xffffffff := by omega
    simp only [hGt, hSatGt, ↓reduceIte]
  · have hSrcEq : min srcOff 0xffffffff = srcOff := by omega
    have hCopyEq : min (src.length - srcOff) (min len 0xffffffff) = min (src.length - srcOff) len := by
      omega
    have hDestEq : min dest.length (min destOff 0xffffffff) = min dest.length destOff := by omega
    simp only [hGt, ↓reduceIte, hSrcEq, hCopyEq, hDestEq, Fin.val_cast]

/-- Exact equivalence between `wasmCopySlice` and Lean's `ByteArray.copySlice` for ALL
`src`, `dest`, `srcOff`, `destOff`, `len`, and `exact` (including out-of-bounds offsets
and self-overlapping `src = dest`). -/
theorem wasmCopySlice_eq_byteArray_copySlice (src dest : ByteArray)
    (srcOff destOff len : Nat) (exact : Bool) :
    (ByteArray.copySlice src srcOff dest destOff len exact).data.toList =
      wasmCopySlice src.data.toList srcOff dest.data.toList destOff len := by
  have hSrcLen : src.data.toList.length = src.data.size := Array.length_toList
  have hDestLen : dest.data.toList.length = dest.data.size := Array.length_toList
  unfold ByteArray.copySlice wasmCopySlice
  simp only [Array.toList_append, Array.toList_extract, Array.length_toList,
    List.extract_eq_take_drop, List.drop_zero, Nat.sub_zero]
  change (dest.data.toList.take destOff ++ (src.data.toList.drop srcOff).take (srcOff + len - srcOff) ++
      (dest.data.toList.drop (destOff + min len (src.data.size - srcOff))).take
        (dest.data.size - (destOff + min len (src.data.size - srcOff)))) =
    if src.data.size < srcOff then dest.data.toList
    else List.ofFn (n := max dest.data.size (min dest.data.size destOff + min (src.data.size - srcOff) len))
      fun i =>
        if min dest.data.size destOff ≤ i.val ∧
            i.val < min dest.data.size destOff + min (src.data.size - srcOff) len then
          src.data.toList.getD (srcOff + (i.val - min dest.data.size destOff)) 0
        else dest.data.toList.getD i.val 0
  by_cases hGt : src.data.size < srcOff
  · simp only [hGt, ↓reduceIte]
    have hDrop0 : src.data.toList.drop srcOff = [] := List.drop_eq_nil_of_le (by omega)
    have hMid : min len (src.data.size - srcOff) = 0 := by omega
    simp only [hDrop0, List.take_nil, List.append_nil, hMid, Nat.add_zero]
    rw [show dest.data.size - destOff = (dest.data.toList.drop destOff).length by simp [hDestLen]]
    rw [List.take_length]
    exact List.take_append_drop destOff dest.data.toList
  · simp only [hGt, ↓reduceIte]
    apply List.ext_getElem
    · simp only [List.length_append, List.length_take, List.length_drop, List.length_ofFn,
        hSrcLen, hDestLen]
      omega
    · intro i hiL hiR
      simp only [List.length_ofFn] at hiR
      simp only [List.getElem_ofFn]
      have hL1 : (dest.data.toList.take destOff).length =
          min dest.data.size destOff := by rw [List.length_take, hDestLen]; omega
      have hL2 : ((src.data.toList.drop srcOff).take (srcOff + len - srcOff)).length =
          min (src.data.size - srcOff) len := by rw [List.length_take, List.length_drop, hSrcLen]; omega
      by_cases h1 : i < min dest.data.size destOff
      · have hNotMid : ¬ (min dest.data.size destOff ≤ i ∧
            i < min dest.data.size destOff + min (src.data.size - srcOff) len) := by
          omega
        rw [ite_eq_right hNotMid]
        rw [List.getElem_append_left (by rw [List.length_append, hL1]; omega)]
        rw [List.getElem_append_left (by rw [hL1]; omega)]
        rw [List.getElem_take, List.getD_eq_getElem?_getD,
          List.getElem?_eq_getElem (show i < dest.data.toList.length by omega)]
        rfl
      · by_cases h2 : i < min dest.data.size destOff +
            min (src.data.size - srcOff) len
        · have hMid : min dest.data.size destOff ≤ i ∧
              i < min dest.data.size destOff + min (src.data.size - srcOff) len :=
            ⟨by omega, h2⟩
          rw [ite_eq_left hMid]
          rw [List.getElem_append_left (by rw [List.length_append, hL1, hL2]; omega)]
          rw [List.getElem_append_right (by rw [hL1]; omega)]
          have hIdx : srcOff + (i - min dest.data.size destOff) < src.data.toList.length := by omega
          simp only [List.getElem_take, List.getElem_drop, hL1, List.getD_eq_getElem?_getD,
            List.getElem?_eq_getElem hIdx]
          rfl
        · have hNotMid : ¬ (min dest.data.size destOff ≤ i ∧
              i < min dest.data.size destOff + min (src.data.size - srcOff) len) := by
            omega
          rw [ite_eq_right hNotMid]
          rw [List.getElem_append_right (by rw [List.length_append, hL1, hL2]; omega)]
          have hLtDest : i < dest.data.toList.length := by omega
          have hEqOff : destOff + min len (src.data.size - srcOff) +
              (i - ((dest.data.toList.take destOff).length +
                ((src.data.toList.drop srcOff).take (srcOff + len - srcOff)).length)) = i := by
            rw [hL1, hL2]; omega
          simp only [List.getElem_take, List.getElem_drop, List.length_append, hEqOff,
            List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hLtDest]
          rfl

/-! ### Exact memory & `Contract.objectBytes` headroom bounds -/

/-- Every live wasm32 `ByteArray` cell has `b.size < 0xFFFFFFFF`, justifying
`decodeSaturatingNatural32` saturation at `0xFFFFFFFF`. -/
theorem byteArray_live_size_lt_maxU32 {tables : ClosureTables} {state : MemoryState}
    {addrMap : AddrMap} {addr : Word32} {cell : Spec.HeapCell .bits32} {b : ByteArray}
    (hObj : cell.object = .byteArray b)
    (hCell : CellRel tables state addrMap addr cell) :
    b.size < 0xffffffff := by
  obtain ⟨hdr, _, _, _, hRel⟩ := hCell
  unfold ObjectRel at hRel
  rw [hObj] at hRel
  obtain ⟨_, _, hSz, hLeCap, _, hAllocLe, _⟩ := hRel
  have hLt : hdr.allocationBytes.toNat < UInt32.size := UInt32.toNat_lt hdr.allocationBytes
  have hB : headerBytes = 32 := rfl
  have hU : UInt32.size = 4294967296 := rfl
  omega

/-- A live `ByteArray` cell admitted by the tagged heap contract has both its
logical size and its stored capacity at most the shared runtime allocation cap.
This is the source invariant used to split successful growth from the marked
over-cap trap branch. -/
theorem byteArray_live_size_capacity_le_maxContainer
    {tables : ClosureTables} {state : MemoryState}
    {addrMap : AddrMap} {addr : Word32} {cell : Spec.HeapCell .bits32} {b : ByteArray}
    (hObj : cell.object = .byteArray b)
    (hCell : CellRel tables state addrMap addr cell) :
    ∃ hdr, state.readLiveHeader addr = .ok hdr ∧
      b.size ≤ hdr.aux2.toNat ∧
      hdr.aux2.toNat ≤ ResidentContainerLayout.maxContainerBytes ∧
      b.size ≤ ResidentContainerLayout.maxContainerBytes := by
  obtain ⟨hdr, hRead, _, _, hRel⟩ := hCell
  unfold ObjectRel at hRel
  rw [hObj] at hRel
  obtain ⟨_, _, _, hSizeLeCap, hCapLeMax, _, _, _⟩ := hRel
  have hSame : Fir.Wasm.Concrete.maxImmediatePayload =
      ResidentContainerLayout.maxContainerBytes := rfl
  have hCapBound : hdr.aux2.toNat ≤ ResidentContainerLayout.maxContainerBytes := by
    simpa [hSame] using hCapLeMax
  exact ⟨hdr, hRead, hSizeLeCap, hCapBound, Nat.le_trans hSizeLeCap hCapBound⟩

/-- `ByteArray.push` shared/grow allocation (`align8 (32 + 2*(size+1))`) fits within
`Contract.objectBytes (.byteArray (b.push v))`. -/
theorem byteArray_push_alloc_le_objectBytes (b : ByteArray) (v : UInt8) :
    align8 (headerBytes + 2 * (b.size + 1)) ≤ Contract.objectBytes (.byteArray (b.push v)) := by
  have hSz : (b.push v).size = b.size + 1 := ByteArray.size_push
  have hRound := Fir.Wasm.Bits32.align8_le_add_seven (headerBytes + 2 * (b.size + 1))
  have hRoundConcrete : Fir.Wasm.Concrete.align8 (headerBytes + 2 * (b.size + 1)) ≤
      headerBytes + 2 * (b.size + 1) + 7 := by
    simpa [Fir.Wasm.Concrete.align8, Fir.Wasm.Bits32.align8] using hRound
  simp only [Contract.objectBytes, hSz]
  omega

/-- `ByteArray.pushUInt64LE` shared/grow allocation fits within `Contract.objectBytes`. -/
theorem byteArray_pushUInt64LE_alloc_le_objectBytes (b' : ByteArray) {sz count : Nat}
    (hSz : b'.size = sz + count) :
    align8 (headerBytes + 2 * (sz + count)) ≤ Contract.objectBytes (.byteArray b') := by
  have hRound := Fir.Wasm.Bits32.align8_le_add_seven (headerBytes + 2 * (sz + count))
  have hRoundConcrete : Fir.Wasm.Concrete.align8 (headerBytes + 2 * (sz + count)) ≤
      headerBytes + 2 * (sz + count) + 7 := by
    simpa [Fir.Wasm.Concrete.align8, Fir.Wasm.Bits32.align8] using hRound
  simp only [Contract.objectBytes, hSz]
  omega

/-- `ByteArray.usetUInt32LE` / `ByteArray.usetUInt64LE` shared-copy allocation fits within
`Contract.objectBytes`. -/
theorem byteArray_wideSet_alloc_le_objectBytes (b' : ByteArray) {sz : Nat} (hSz : b'.size = sz) :
    align8 (headerBytes + sz) ≤ Contract.objectBytes (.byteArray b') := by
  have hB : headerBytes = 32 := rfl
  have hE := ResidentByteArray.sharedExactCapacity_allocation_le sz
  simp only [ResidentByteArray.sharedExactCapacity] at hE
  simp only [Contract.objectBytes, hSz]
  omega

/-- `ByteArray.copySlice` shared/grow allocation fits within `Contract.objectBytes` for BOTH
`exact = true` and `exact = false`. -/
theorem byteArray_copySlice_alloc_le_objectBytes (b' : ByteArray) {newSize : Nat} (exact : Bool)
    (hSz : b'.size = newSize) :
    align8 (headerBytes + if exact then newSize else 2 * newSize) ≤
      Contract.objectBytes (.byteArray b') := by
  have hB : headerBytes = 32 := rfl
  simp only [Contract.objectBytes, hSz]
  cases exact
  · have hRound := Fir.Wasm.Bits32.align8_le_add_seven (headerBytes + 2 * newSize)
    have hRoundConcrete : Fir.Wasm.Concrete.align8 (headerBytes + 2 * newSize) ≤
        headerBytes + 2 * newSize + 7 := by
      simpa [Fir.Wasm.Concrete.align8, Fir.Wasm.Bits32.align8] using hRound
    simp only [Bool.false_eq_true, ↓reduceIte]; omega
  · have hE := ResidentByteArray.sharedExactCapacity_allocation_le newSize
    simp only [ResidentByteArray.sharedExactCapacity] at hE
    simp only [↓reduceIte]; omega

/-- `ByteArray.mk` allocation (`align8 (32 + arr.size)`) fits within `Contract.objectBytes`. -/
theorem byteArray_mk_alloc_le_objectBytes (b' : ByteArray) {n : Nat} (hSz : b'.size = n) :
    align8 (headerBytes + n) ≤ Contract.objectBytes (.byteArray b') := by
  have hB : headerBytes = 32 := rfl
  have hE := ResidentByteArray.sharedExactCapacity_allocation_le n
  simp only [ResidentByteArray.sharedExactCapacity] at hE
  simp only [Contract.objectBytes, hSz]
  omega

/-! ### Pure `memmove` memory transformation -/

/-- Pure linear-memory `memmove`: copies `cnt` bytes from `src` to `dst` simultaneously
(equivalent to backward copy when `src < dst` and forward copy when `dst ≤ src`). -/
def memmoveMem (mem : Wasm.Mem) (dst src : UInt32) (cnt : Nat) : Wasm.Mem :=
  { pages := mem.pages
    bytes := fun x =>
      if dst.toNat ≤ x ∧ x < dst.toNat + cnt then mem.bytes (src.toNat + (x - dst.toNat))
      else mem.bytes x }

@[simp] theorem memmoveMem_pages (mem : Wasm.Mem) (dst src : UInt32) (cnt : Nat) :
    (memmoveMem mem dst src cnt).pages = mem.pages := rfl

theorem memmoveMem_outside (mem : Wasm.Mem) {dst src : UInt32} {cnt x : Nat}
    (out : x < dst.toNat ∨ dst.toNat + cnt ≤ x) :
    (memmoveMem mem dst src cnt).bytes x = mem.bytes x := by
  unfold memmoveMem; dsimp only
  rw [ite_eq_right (by omega)]

/-- A copy ending before an allocator-cleared suffix preserves every zero byte
in that suffix. This is the frame needed when growth copies old payload bytes
into a fresh `ContainerTail.zeroTailFill` allocation. -/
theorem memmoveMem_preserves_zeroTailFill_byte (mem : Wasm.Mem)
    {address cursor endOffset dst src i : UInt32} {cnt : Nat}
    (inside : address.toNat + cursor.toNat ≤ i.toNat ∧
      i.toNat < address.toNat + endOffset.toNat)
    (copyEndsBefore : dst.toNat + cnt ≤ i.toNat) :
    (memmoveMem (FirTalos.Binary.ContainerTail.zeroTailFill mem address cursor endOffset)
      dst src cnt).read8 i = 0 := by
  change (memmoveMem (FirTalos.Binary.ContainerTail.zeroTailFill mem address cursor endOffset)
    dst src cnt).bytes i.toNat = 0
  rw [memmoveMem_outside _ (Or.inr copyEndsBefore)]
  change (FirTalos.Binary.ContainerTail.zeroTailFill mem address cursor endOffset).read8 i = 0
  exact FirTalos.Binary.ContainerTail.zeroTailFill_byte mem address cursor endOffset i inside

/-- A byte store leaves every other byte unchanged. Growth uses this after the
copied prefix to install the newly appended byte beside the cleared tail. -/
theorem write8_read8_outside (mem : Wasm.Mem) {addr i : UInt32} (value : UInt8)
    (outside : i.toNat ≠ addr.toNat) :
    (mem.write8 addr value).read8 i = mem.read8 i := by
  change (if i.toNat = addr.toNat then value else mem.bytes i.toNat) = mem.bytes i.toNat
  simp [outside]

theorem write32_bytes_outside (mem : Wasm.Mem) (addr value : UInt32) {i : Nat}
    (outside : i < addr.toNat ∨ addr.toNat + 4 ≤ i) :
    (mem.write32 addr value).bytes i = mem.bytes i := by
  exact mem_write32_byte_outside outside

theorem write64_bytes_outside (mem : Wasm.Mem) (addr : UInt32) (value : UInt64) {i : Nat}
    (outside : i < addr.toNat ∨ addr.toNat + 8 ≤ i) :
    (mem.write64 addr value).bytes i = mem.bytes i := by
  exact mem_write64_byte_outside outside

/-- Copying an old payload prefix and then writing one appended byte preserves
the allocator's zeroed suffix, provided both writes end before the suffix. -/
theorem memmoveMem_write8_preserves_zeroTailFill_byte (mem : Wasm.Mem)
    {address cursor endOffset copyDst src writeDst i : UInt32} {copyCount : Nat}
    (inside : address.toNat + cursor.toNat ≤ i.toNat ∧
      i.toNat < address.toNat + endOffset.toNat)
    (copyEndsBefore : copyDst.toNat + copyCount ≤ address.toNat + cursor.toNat)
    (writeStartsBefore : writeDst.toNat < address.toNat + cursor.toNat)
    (value : UInt8) :
    ((memmoveMem (FirTalos.Binary.ContainerTail.zeroTailFill mem address cursor endOffset)
      copyDst src copyCount).write8 writeDst value).read8 i = 0 := by
  rw [write8_read8_outside _ value (by omega)]
  exact memmoveMem_preserves_zeroTailFill_byte mem inside
    (Nat.le_trans copyEndsBefore inside.1)

theorem memmoveMem_inside (mem : Wasm.Mem) {dst src : UInt32} {cnt i : Nat}
    (hi : i < cnt) :
    (memmoveMem mem dst src cnt).bytes (dst.toNat + i) = mem.bytes (src.toNat + i) := by
  unfold memmoveMem; dsimp only
  rw [ite_eq_left ⟨by omega, by omega⟩]
  congr 1; omega

theorem memmoveMem_zero (mem : Wasm.Mem) (dst src : UInt32) :
    memmoveMem mem dst src 0 = mem := by
  cases mem with
  | mk p bs =>
    unfold memmoveMem
    congr 1; funext x; rw [ite_eq_right (by omega)]

/-- Partial backward `memmove` state after copying suffix `[r, cnt)`. -/
def memmoveBack (mem : Wasm.Mem) (dst src : UInt32) (cnt r : Nat) : Wasm.Mem :=
  { pages := mem.pages
    bytes := fun x =>
      if dst.toNat + r ≤ x ∧ x < dst.toNat + cnt then mem.bytes (src.toNat + (x - dst.toNat))
      else mem.bytes x }

@[simp] theorem memmoveBack_pages (mem : Wasm.Mem) (dst src : UInt32) (cnt r : Nat) :
    (memmoveBack mem dst src cnt r).pages = mem.pages := rfl

theorem memmoveBack_cnt (mem : Wasm.Mem) (dst src : UInt32) (cnt : Nat) :
    memmoveBack mem dst src cnt cnt = mem := by
  cases mem with
  | mk p bs =>
    unfold memmoveBack
    congr 1; funext x; rw [ite_eq_right (by omega)]

theorem memmoveBack_zero (mem : Wasm.Mem) (dst src : UInt32) (cnt : Nat) :
    memmoveBack mem dst src cnt 0 = memmoveMem mem dst src cnt := by
  unfold memmoveBack memmoveMem
  simp

theorem memmoveBack_step (mem : Wasm.Mem) {dst src : UInt32} {cnt k : Nat}
    (hLt : src.toNat < dst.toNat) (hk : k < cnt)
    (hDstFit : dst.toNat + cnt ≤ UInt32.size) (hSrcFit : src.toNat + cnt ≤ UInt32.size) :
    (memmoveBack mem dst src cnt (k + 1)).write8 (dst + UInt32.ofNat k)
      ((memmoveBack mem dst src cnt (k + 1)).read8 (src + UInt32.ofNat k)) =
      memmoveBack mem dst src cnt k := by
  have hU : UInt32.size = 4294967296 := rfl
  have hDstK : (dst + UInt32.ofNat k).toNat = dst.toNat + k := by
    rw [UInt32.toNat_add, UInt32.toNat_ofNat_of_lt' (by omega), Nat.mod_eq_of_lt (by omega)]
  have hSrcK : (src + UInt32.ofNat k).toNat = src.toNat + k := by
    rw [UInt32.toNat_add, UInt32.toNat_ofNat_of_lt' (by omega), Nat.mod_eq_of_lt (by omega)]
  have hRead : (memmoveBack mem dst src cnt (k + 1)).read8 (src + UInt32.ofNat k) =
      mem.bytes (src.toNat + k) := by
    unfold Wasm.Mem.read8 memmoveBack; dsimp only
    rw [hSrcK, ite_eq_right (by omega)]
  rw [hRead]
  unfold Wasm.Mem.write8 memmoveBack
  congr 1; funext x
  dsimp only
  rw [hDstK]
  by_cases hx : x = dst.toNat + k
  · subst hx
    simp only [↓reduceIte, show dst.toNat + k ≤ dst.toNat + k ∧ dst.toNat + k < dst.toNat + cnt by omega]
    congr 1; omega
  · simp only [hx, ↓reduceIte]
    by_cases hIn : dst.toNat + (k + 1) ≤ x ∧ x < dst.toNat + cnt
    · simp only [hIn, show dst.toNat + k ≤ x ∧ x < dst.toNat + cnt by omega]
    · simp only [hIn, ↓reduceIte, show ¬ (dst.toNat + k ≤ x ∧ x < dst.toNat + cnt) by omega]

/-- Partial forward `memmove` state after copying prefix `[0, k)`. -/
def memmoveFwd (mem : Wasm.Mem) (dst src : UInt32) (k : Nat) : Wasm.Mem :=
  { pages := mem.pages
    bytes := fun x =>
      if dst.toNat ≤ x ∧ x < dst.toNat + k then mem.bytes (src.toNat + (x - dst.toNat))
      else mem.bytes x }

@[simp] theorem memmoveFwd_pages (mem : Wasm.Mem) (dst src : UInt32) (k : Nat) :
    (memmoveFwd mem dst src k).pages = mem.pages := rfl

theorem memmoveFwd_zero (mem : Wasm.Mem) (dst src : UInt32) :
    memmoveFwd mem dst src 0 = mem := by
  cases mem with
  | mk p bs =>
    unfold memmoveFwd
    congr 1; funext x; rw [ite_eq_right (by omega)]

theorem memmoveFwd_eq (mem : Wasm.Mem) (dst src : UInt32) (cnt : Nat) :
    memmoveFwd mem dst src cnt = memmoveMem mem dst src cnt := rfl

theorem memmoveFwd_step (mem : Wasm.Mem) {dst src : UInt32} {cnt k : Nat}
    (hLe : dst.toNat ≤ src.toNat) (hk : k < cnt)
    (hDstFit : dst.toNat + cnt ≤ UInt32.size) (hSrcFit : src.toNat + cnt ≤ UInt32.size) :
    (memmoveFwd mem dst src k).write8 (dst + UInt32.ofNat k)
      ((memmoveFwd mem dst src k).read8 (src + UInt32.ofNat k)) =
      memmoveFwd mem dst src (k + 1) := by
  have hU : UInt32.size = 4294967296 := rfl
  have hDstK : (dst + UInt32.ofNat k).toNat = dst.toNat + k := by
    rw [UInt32.toNat_add, UInt32.toNat_ofNat_of_lt' (by omega), Nat.mod_eq_of_lt (by omega)]
  have hSrcK : (src + UInt32.ofNat k).toNat = src.toNat + k := by
    rw [UInt32.toNat_add, UInt32.toNat_ofNat_of_lt' (by omega), Nat.mod_eq_of_lt (by omega)]
  have hRead : (memmoveFwd mem dst src k).read8 (src + UInt32.ofNat k) =
      mem.bytes (src.toNat + k) := by
    unfold Wasm.Mem.read8 memmoveFwd; dsimp only
    rw [hSrcK, ite_eq_right (by omega)]
  rw [hRead]
  unfold Wasm.Mem.write8 memmoveFwd
  congr 1; funext x
  dsimp only
  rw [hDstK]
  by_cases hx : x = dst.toNat + k
  · subst hx
    simp only [↓reduceIte, show dst.toNat ≤ dst.toNat + k ∧ dst.toNat + k < dst.toNat + (k + 1) by omega]
    congr 1; omega
  · simp only [hx, ↓reduceIte]
    by_cases hIn : dst.toNat ≤ x ∧ x < dst.toNat + k
    · simp only [hIn, show dst.toNat ≤ x ∧ x < dst.toNat + (k + 1) by omega]
    · simp only [hIn, ↓reduceIte, show ¬ (dst.toNat ≤ x ∧ x < dst.toNat + (k + 1)) by omega]

/-- Write the zeroed freed-block header (all 8 words = 0, with `ObjectKind.freed.code = 0`). -/
def writeFreedHeader32 (mem : Wasm.Mem) (addr : UInt32) : Wasm.Mem :=
  let m0 := mem.write32 (addr + UInt32.ofNat headerKindOffset) ObjectKind.freed.code
  let m1 := m0.write32 (addr + UInt32.ofNat headerFlagsOffset) 0
  let m2 := m1.write32 (addr + UInt32.ofNat headerRefCountOffset) 0
  let m3 := m2.write32 (addr + UInt32.ofNat headerAux0Offset) 0
  let m4 := m3.write32 (addr + UInt32.ofNat headerAux1Offset) 0
  let m5 := m4.write32 (addr + UInt32.ofNat headerAux2Offset) 0
  m5.write32 (addr + UInt32.ofNat headerAux3Offset) 0

@[simp] theorem writeFreedHeader32_pages (mem : Wasm.Mem) (addr : UInt32) :
    (writeFreedHeader32 mem addr).pages = mem.pages := rfl

theorem writeFreedHeader32_outside (mem : Wasm.Mem) {addr : UInt32} {x : Nat}
    (hFit : addr.toNat + headerBytes ≤ UInt32.size)
    (out : x < addr.toNat ∨ addr.toNat + headerBytes ≤ x) :
    (writeFreedHeader32 mem addr).bytes x = mem.bytes x := by
  unfold writeFreedHeader32
  have hU : UInt32.size = 4294967296 := rfl
  have hB : headerBytes = 32 := rfl
  have hAdd : ∀ off, off < 32 → (addr + UInt32.ofNat off).toNat = addr.toNat + off := fun off ho => by
    rw [UInt32.toNat_add, UInt32.toNat_ofNat_of_lt' (by omega), Nat.mod_eq_of_lt (by omega)]
  have h0 : (addr + UInt32.ofNat headerKindOffset).toNat = addr.toNat + 0 := hAdd 0 (by decide)
  have h4 : (addr + UInt32.ofNat headerFlagsOffset).toNat = addr.toNat + 4 := hAdd 4 (by decide)
  have h8 : (addr + UInt32.ofNat headerRefCountOffset).toNat = addr.toNat + 8 := hAdd 8 (by decide)
  have h16 : (addr + UInt32.ofNat headerAux0Offset).toNat = addr.toNat + 16 := hAdd 16 (by decide)
  have h20 : (addr + UInt32.ofNat headerAux1Offset).toNat = addr.toNat + 20 := hAdd 20 (by decide)
  have h24 : (addr + UInt32.ofNat headerAux2Offset).toNat = addr.toNat + 24 := hAdd 24 (by decide)
  have h28 : (addr + UInt32.ofNat headerAux3Offset).toNat = addr.toNat + 28 := hAdd 28 (by decide)
  rw [mem_write32_byte_outside (by omega), mem_write32_byte_outside (by omega),
      mem_write32_byte_outside (by omega), mem_write32_byte_outside (by omega),
      mem_write32_byte_outside (by omega), mem_write32_byte_outside (by omega),
      mem_write32_byte_outside (by omega)]

/-- `writeFreedHeader32` preserves `allocationBytes` at offset 12 (for `ResidentAllocator.recycleName`). -/
theorem writeFreedHeader32_allocBytes (mem : Wasm.Mem) {addr : UInt32} {r : Nat}
    (hFit : addr.toNat + headerBytes ≤ UInt32.size) (hr : r < 4) :
    (writeFreedHeader32 mem addr).bytes (addr.toNat + headerAllocationBytesOffset + r) =
      mem.bytes (addr.toNat + headerAllocationBytesOffset + r) := by
  unfold writeFreedHeader32
  have hU : UInt32.size = 4294967296 := rfl
  have hB : headerBytes = 32 := rfl
  have hOff : headerAllocationBytesOffset = 12 := rfl
  have hAdd : ∀ off, off < 32 → (addr + UInt32.ofNat off).toNat = addr.toNat + off := fun off ho => by
    rw [UInt32.toNat_add, UInt32.toNat_ofNat_of_lt' (by omega), Nat.mod_eq_of_lt (by omega)]
  have h0 : (addr + UInt32.ofNat headerKindOffset).toNat = addr.toNat + 0 := hAdd 0 (by decide)
  have h4 : (addr + UInt32.ofNat headerFlagsOffset).toNat = addr.toNat + 4 := hAdd 4 (by decide)
  have h8 : (addr + UInt32.ofNat headerRefCountOffset).toNat = addr.toNat + 8 := hAdd 8 (by decide)
  have h16 : (addr + UInt32.ofNat headerAux0Offset).toNat = addr.toNat + 16 := hAdd 16 (by decide)
  have h20 : (addr + UInt32.ofNat headerAux1Offset).toNat = addr.toNat + 20 := hAdd 20 (by decide)
  have h24 : (addr + UInt32.ofNat headerAux2Offset).toNat = addr.toNat + 24 := hAdd 24 (by decide)
  have h28 : (addr + UInt32.ofNat headerAux3Offset).toNat = addr.toNat + 28 := hAdd 28 (by decide)
  rw [mem_write32_byte_outside (by omega), mem_write32_byte_outside (by omega),
      mem_write32_byte_outside (by omega), mem_write32_byte_outside (by omega),
      mem_write32_byte_outside (by omega), mem_write32_byte_outside (by omega),
      mem_write32_byte_outside (by omega)]

/-! ## Section 2: Trusted helpers, linker invariants, installation, and survival -/

mutual
private def hasRtCallOne : Fir.Wasm.Instruction → Bool
  | .call (.runtime _) => true
  | .block _ b => hasRtCall b
  | .loop _ b => hasRtCall b
  | .ifElse a b => hasRtCall a || hasRtCall b
  | _ => false

private def hasRtCall : List Fir.Wasm.Instruction → Bool
  | [] => false
  | i :: is => hasRtCallOne i || hasRtCall is
end

mutual
private def declCallsOne : Fir.Wasm.Instruction → List Name
  | .call (.declaration n) => [n]
  | .block _ b => declCalls b
  | .loop _ b => declCalls b
  | .ifElse a b => declCalls a ++ declCalls b
  | _ => []

private def declCalls : List Fir.Wasm.Instruction → List Name
  | [] => []
  | i :: is => declCallsOne i ++ declCalls is
end

mutual
private theorem callsOne_of_declCalls {P : Name → Prop} (i : Fir.Wasm.Instruction)
    (hNoRt : hasRtCallOne i = false) (hAll : ∀ n ∈ declCallsOne i, P n) :
    CallsOne P i := by
  cases i with
  | call t =>
    cases t with
    | declaration n => rw [CallsOne]; exact hAll n (by simp [declCallsOne])
    | runtime _ => simp [hasRtCallOne] at hNoRt
  | block _ b =>
    rw [CallsOne]
    exact calls_of_declCalls b (by simpa [hasRtCallOne] using hNoRt)
      (fun n hn => hAll n (by simpa [declCallsOne] using hn))
  | loop _ b =>
    rw [CallsOne]
    exact calls_of_declCalls b (by simpa [hasRtCallOne] using hNoRt)
      (fun n hn => hAll n (by simpa [declCallsOne] using hn))
  | ifElse a b =>
    rw [CallsOne]
    simp only [hasRtCallOne, Bool.or_eq_false_iff] at hNoRt
    exact ⟨calls_of_declCalls a hNoRt.1 (fun n hn => hAll n (by simp [declCallsOne, hn])),
           calls_of_declCalls b hNoRt.2 (fun n hn => hAll n (by simp [declCallsOne, hn]))⟩
  | _ => rw [CallsOne] <;> simp

private theorem calls_of_declCalls {P : Name → Prop} (p : List Fir.Wasm.Instruction)
    (hNoRt : hasRtCall p = false) (hAll : ∀ n ∈ declCalls p, P n) :
    Calls P p := by
  cases p with
  | nil => rw [Calls]; trivial
  | cons i is =>
    rw [Calls]
    simp only [hasRtCall, Bool.or_eq_false_iff] at hNoRt
    exact ⟨callsOne_of_declCalls i hNoRt.1 (fun n hn => hAll n (by simp [declCalls, hn])),
           calls_of_declCalls is hNoRt.2 (fun n hn => hAll n (by simp [declCalls, hn]))⟩
end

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
    cases i with
    | block _ body =>
      rw [instructionContainsDirectSelfTailCall]; rw [CallsOne] at h
      exact noSelfTail_of_callsNe body h
    | loop _ body =>
      rw [instructionContainsDirectSelfTailCall]; rw [CallsOne] at h
      exact noSelfTail_of_callsNe body h
    | ifElse a b =>
      rw [instructionContainsDirectSelfTailCall]; rw [CallsOne] at h
      rw [noSelfTail_of_callsNe a h.1, noSelfTail_of_callsNe b h.2]; rfl
    | _ => rfl
termination_by i => sizeOf i
end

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

private theorem name_toString_ba (b : String)
    (hbP : b.utf8ByteSize > 0) (hbF : Lean.isIdFirst b.front = true)
    (hbR : ((b.toRawSubstring.drop 1).toSlice?.get!.copy.toList.all Lean.isIdRest) = true) :
    (Name.str (Name.str .anonymous "ByteArray") b).toString = "ByteArray." ++ b := by
  have h1 : ∀ esc, Name.toStringWithSep "." esc (Name.str .anonymous "ByteArray") (fun _ => false) = "ByteArray" :=
    fun esc => by
      rw [Name.toStringWithSep.eq_2]
      exact maybeEscape_eq_self esc "ByteArray" (by decide) (by decide) (by decide)
  exact name_toStringWithSep_step _ b "ByteArray" (by intro h; cases h) h1 hbP hbF hbR _

private theorem byteArrayExtName_eq (s : String)
    (hPos : s.utf8ByteSize > 0) (hF : Lean.isIdFirst s.front = true)
    (hR : ((s.toRawSubstring.drop 1).toSlice?.get!.copy.toList.all Lean.isIdRest) = true)
    (hAscii : ("ByteArray." ++ s).toList.all (fun c => c.toNat < 128) = true)
    (hMap : (("ByteArray." ++ s).toList.map fun c => if c == '.' then '_' else c) =
      ("ByteArray_" ++ s).toList) :
    ResidentByteArray.externalName (Name.str (Name.str .anonymous "ByteArray") s) =
      Name.mkSimple ("fir_ext_ByteArray_" ++ s) := by
  unfold ResidentByteArray.externalName
  have hA : ∀ c ∈ ("ByteArray." ++ s).toList, c.toNat < 128 :=
    fun c hc => of_decide_eq_true (List.all_eq_true.mp hAscii c hc)
  rw [name_toString_ba s hPos hF hR, LinkerStringPosRaw.replace_dot_ascii ("ByteArray." ++ s) hA,
    hMap, String.ofList_toList]
  rfl

private theorem isHelper_of_simple (n : Name) (s : String) (heq : n = .str .anonymous s)
    (hPref : "fir_".toList.isPrefixOf s.toList = true)
    (hNotNum : !([
      `fir_ext_Int_ofNat, `fir_ext_Int_decLt, `fir_ext_Int_natAbs, `fir_ext_Int_sub,
      `fir_ext_Nat_add, `fir_ext_Nat_decEq, `fir_ext_Nat_sub, `fir_ext_Int_add,
      `fir_ext_Nat_decLt, `fir_ext_Nat_decLe, `fir_ext_Int_negSucc, `fir_ext_Int_neg,
      `fir_ext_Int_decEq, `fir_ext_Int_decLe] : List Name).contains (.str .anonymous s) = true) :
    isHelper n = true := by
  rw [heq]
  unfold isHelper
  rw [LinkerStringPosRaw.numericExternalNames_eq, hPref]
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
      simpa [Array.contains_iff_mem] using hMem
    have hC : ([
      `fir_ext_Int_ofNat, `fir_ext_Int_decLt, `fir_ext_Int_natAbs, `fir_ext_Int_sub,
      `fir_ext_Nat_add, `fir_ext_Nat_decEq, `fir_ext_Nat_sub, `fir_ext_Int_add,
      `fir_ext_Nat_decLt, `fir_ext_Nat_decLe, `fir_ext_Int_negSucc, `fir_ext_Int_neg,
      `fir_ext_Int_decEq, `fir_ext_Int_decLe] : List Name).contains (.str .anonymous s) = true :=
      List.contains_iff_mem.mpr hInList
    rw [hC] at hNotNum; cases hNotNum
  rw [hArr]; rfl

private theorem isHelper_ba_internal {nm : Name}
    (h : nm = ResidentAllocator.recycleName ∨
         nm = ResidentAllocator.oomTrapName ∨
         nm = ResidentByteArray.allocateName ∨
         nm = ResidentByteArray.copyBytesName ∨
         nm = ResidentByteArray.releaseConsumedName ∨
         nm = ResidentByteArray.retypeObjectName ∨
         nm = ResidentRelease.decrementOnceName ∨
         nm = ResidentScalarBox.unboxUInt8Name) :
    isHelper nm = true := by
  rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact isHelper_of_simple _ "fir_heap_recycle" rfl (by decide) (by decide)
  · exact isHelper_of_simple _ "fir_heap_oom" rfl (by decide) (by decide)
  · exact isHelper_of_simple _ "fir_byte_array_allocate" rfl (by decide) (by decide)
  · exact isHelper_of_simple _ "fir_byte_array_copy_bytes" rfl (by decide) (by decide)
  · exact isHelper_of_simple _ "fir_byte_array_release_consumed" rfl (by decide) (by decide)
  · exact isHelper_of_simple _ "fir_byte_array_retype_object" rfl (by decide) (by decide)
  · exact isHelper_of_simple _ "fir_dec_once" rfl (by decide) (by decide)
  · exact isHelper_of_simple _ "fir_unbox_uint8" rfl (by decide) (by decide)

private theorem settled_of_declCalls (f : Fir.Wasm.Function)
    (hNotRew : f.name ≠ ResidentAllocator.rewindName)
    (hNoRt : hasRtCall f.body = false)
    (hHelper : ∀ nm ∈ declCalls f.body, isHelper nm = true)
    (hNoSelf : ∀ nm ∈ declCalls f.body, nm ≠ f.name) :
    Settled f :=
  ⟨hNotRew,
   calls_of_declCalls f.body hNoRt hHelper,
   noSelfTail_of_callsNe f.body (calls_of_declCalls f.body hNoRt hNoSelf)⟩

/-- Trusted `releaseConsumed` helper installed by `.byteArraysTrustedAvailable`. -/
def releaseConsumedTrusted : Fir.Wasm.Function := releaseConsumedFunctionFor InputValidation.trusted

/-- Trusted `ByteArray.ugetUInt32LE` helper installed by `.byteArraysTrustedAvailable`. -/
def ugetUInt32LETrusted : Fir.Wasm.Function :=
  ugetFunctionFor InputValidation.trusted ProofIndexValidation.trusted
    `ByteArray.ugetUInt32LE 4 .uint32 (.i32Load .uint32 0)

/-- Trusted `ByteArray.ugetUInt64LE` helper installed by `.byteArraysTrustedAvailable`. -/
def ugetUInt64LETrusted : Fir.Wasm.Function :=
  ugetFunctionFor InputValidation.trusted ProofIndexValidation.trusted
    `ByteArray.ugetUInt64LE 8 .uint64 (.i64Load .uint64 0)

/-- Trusted `ByteArray.usetUInt32LE` helper installed by `.byteArraysTrustedAvailable`. -/
def usetUInt32LETrusted : Fir.Wasm.Function :=
  wideSetFunctionFor InputValidation.trusted ProofIndexValidation.trusted
    `ByteArray.usetUInt32LE 4 .uint32 (.i32Store .uint32 0)

/-- Trusted `ByteArray.usetUInt64LE` helper installed by `.byteArraysTrustedAvailable`. -/
def usetUInt64LETrusted : Fir.Wasm.Function :=
  wideSetFunctionFor InputValidation.trusted ProofIndexValidation.trusted
    `ByteArray.usetUInt64LE 8 .uint64 (.i64Store .uint64 0)

/-- Trusted `ByteArray.push` helper installed by `.byteArraysTrustedAvailable`. -/
def pushTrusted : Fir.Wasm.Function := pushFunctionFor InputValidation.trusted

/-- Trusted `ByteArray.pushUInt64LE` helper installed by `.byteArraysTrustedAvailable`. -/
def pushUInt64LETrusted : Fir.Wasm.Function :=
  pushUInt64LEFunctionFor InputValidation.trusted ProofIndexValidation.trusted

/-- Trusted `ByteArray.copySlice` helper installed by `.byteArraysTrustedAvailable`. -/
def copySliceTrusted : Fir.Wasm.Function := copySliceFunctionFor InputValidation.trusted

/-- The 8 declarations in `ResidentByteArray.externalDeclarations` beyond the 4 already
covered in `LinkerStringRead` (`size`, `uget`, `get`) and `LinkerStringPosRaw`
(`emptyWithCapacity`). -/
def ByteArrayOpDecl (d : Name) : Prop :=
  d = `ByteArray.ugetUInt32LE ∨ d = `ByteArray.ugetUInt64LE ∨
  d = `ByteArray.usetUInt32LE ∨ d = `ByteArray.usetUInt64LE ∨
  d = `ByteArray.push ∨ d = `ByteArray.pushUInt64LE ∨
  d = `ByteArray.copySlice ∨ d = `ByteArray.mk

/-- The trusted `Fir.Wasm.Function` emitted for each `ByteArrayOpDecl`. -/
def byteArrayOpHelper (d : Name) : Fir.Wasm.Function :=
  if d == `ByteArray.ugetUInt32LE then ugetUInt32LETrusted
  else if d == `ByteArray.ugetUInt64LE then ugetUInt64LETrusted
  else if d == `ByteArray.usetUInt32LE then usetUInt32LETrusted
  else if d == `ByteArray.usetUInt64LE then usetUInt64LETrusted
  else if d == `ByteArray.push then pushTrusted
  else if d == `ByteArray.pushUInt64LE then pushUInt64LETrusted
  else if d == `ByteArray.copySlice then copySliceTrusted
  else ResidentByteArray.mkFunction

theorem byteArrayOpHelper_name {d : Name} (h : ByteArrayOpDecl d) :
    (byteArrayOpHelper d).name = ResidentByteArray.externalName d := by
  rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> rfl

theorem byteArrayOpHelper_mem_functionsFor {d : Name} (h : ByteArrayOpDecl d) :
    byteArrayOpHelper d ∈ functionsFor trustedCalls := by
  rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · change ugetUInt32LETrusted ∈ functionsFor trustedCalls; simp [functionsFor, ugetUInt32LETrusted, trustedCalls]
  · change ugetUInt64LETrusted ∈ functionsFor trustedCalls; simp [functionsFor, ugetUInt64LETrusted, trustedCalls]
  · change usetUInt32LETrusted ∈ functionsFor trustedCalls; simp [functionsFor, usetUInt32LETrusted, trustedCalls]
  · change usetUInt64LETrusted ∈ functionsFor trustedCalls; simp [functionsFor, usetUInt64LETrusted, trustedCalls]
  · change pushTrusted ∈ functionsFor trustedCalls; simp [functionsFor, pushTrusted, trustedCalls]
  · change pushUInt64LETrusted ∈ functionsFor trustedCalls; simp [functionsFor, pushUInt64LETrusted, trustedCalls]
  · change copySliceTrusted ∈ functionsFor trustedCalls; simp [functionsFor, copySliceTrusted, trustedCalls]
  · change ResidentByteArray.mkFunction ∈ functionsFor trustedCalls; simp [functionsFor]

theorem byteArrayOpDecl_mem_externalDeclarations {d : Name} (h : ByteArrayOpDecl d) :
    d ∈ ResidentByteArray.externalDeclarations := by
  rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
    simp [ResidentByteArray.externalDeclarations]

/-- Helper invariants: `Settled`, `isHelper`, non-empty body, and exact `Calls` sets. -/
theorem copyBytes_invariants :
    Settled ResidentByteArray.copyBytesFunction ∧
    isHelper ResidentByteArray.copyBytesFunction.name = true ∧
    ResidentByteArray.copyBytesFunction.body ≠ [] ∧
    Calls (fun _ => False) ResidentByteArray.copyBytesFunction.body := by
  have hL : declCalls ResidentByteArray.copyBytesFunction.body = [] := rfl
  refine ⟨settled_of_declCalls _ (by decide) (by decide +kernel)
      (fun nm h => by rw [hL] at h; cases h) (fun nm h => by rw [hL] at h; cases h),
    isHelper_ba_internal (by right; right; right; left; rfl),
    by decide +kernel,
    calls_of_declCalls _ (by decide +kernel) (fun _ h => by rw [hL] at h; cases h)⟩

theorem releaseConsumedTrusted_invariants :
    Settled releaseConsumedTrusted ∧
    isHelper releaseConsumedTrusted.name = true ∧
    releaseConsumedTrusted.body ≠ [] ∧
    Calls (fun nm => nm = ResidentAllocator.recycleName) releaseConsumedTrusted.body := by
  have hL : declCalls releaseConsumedTrusted.body = [ResidentAllocator.recycleName] := rfl
  refine ⟨settled_of_declCalls _ (by decide) (by decide +kernel)
      (fun nm h => by rw [hL] at h; rcases List.mem_singleton.mp h with rfl; exact isHelper_ba_internal (by simp))
      (fun nm h => by rw [hL] at h; rcases List.mem_singleton.mp h with rfl; decide),
    isHelper_ba_internal (by right; right; right; right; left; rfl),
    by decide +kernel,
    calls_of_declCalls _ (by decide +kernel) (fun nm h => by rw [hL] at h; exact List.mem_singleton.mp h)⟩

theorem ugetUInt32LETrusted_invariants :
    Settled ugetUInt32LETrusted ∧
    isHelper ugetUInt32LETrusted.name = true ∧
    ugetUInt32LETrusted.body ≠ [] ∧
    Calls (fun _ => False) ugetUInt32LETrusted.body := by
  have hNm : ugetUInt32LETrusted.name = `fir_ext_ByteArray_ugetUInt32LE :=
    byteArrayExtName_eq "ugetUInt32LE" (by decide) (by decide) (by decide) (by decide) (by decide)
  have hL : declCalls ugetUInt32LETrusted.body = [] := rfl
  refine ⟨settled_of_declCalls _ (by rw [hNm]; decide) (by decide +kernel)
      (fun nm h => by rw [hL] at h; cases h) (fun nm h => by rw [hL] at h; cases h),
    isHelper_of_simple _ "fir_ext_ByteArray_ugetUInt32LE" hNm (by decide) (by decide),
    by decide +kernel,
    calls_of_declCalls _ (by decide +kernel) (fun _ h => by rw [hL] at h; cases h)⟩

theorem ugetUInt64LETrusted_invariants :
    Settled ugetUInt64LETrusted ∧
    isHelper ugetUInt64LETrusted.name = true ∧
    ugetUInt64LETrusted.body ≠ [] ∧
    Calls (fun _ => False) ugetUInt64LETrusted.body := by
  have hNm : ugetUInt64LETrusted.name = `fir_ext_ByteArray_ugetUInt64LE :=
    byteArrayExtName_eq "ugetUInt64LE" (by decide) (by decide) (by decide) (by decide) (by decide)
  have hL : declCalls ugetUInt64LETrusted.body = [] := rfl
  refine ⟨settled_of_declCalls _ (by rw [hNm]; decide) (by decide +kernel)
      (fun nm h => by rw [hL] at h; cases h) (fun nm h => by rw [hL] at h; cases h),
    isHelper_of_simple _ "fir_ext_ByteArray_ugetUInt64LE" hNm (by decide) (by decide),
    by decide +kernel,
    calls_of_declCalls _ (by decide +kernel) (fun _ h => by rw [hL] at h; cases h)⟩

/-- Helper predicate covering all callees of mutating `ResidentByteArray` ops
(`push`, `pushUInt64LE`, `usetUInt32LE`, `usetUInt64LE`). -/
def ByteArrayMutCallee (nm : Name) : Prop :=
  nm = ResidentAllocator.oomTrapName ∨
  nm = ResidentByteArray.allocateName ∨
  nm = ResidentByteArray.copyBytesName ∨
  nm = ResidentByteArray.releaseConsumedName ∨
  nm = ResidentByteArray.retypeObjectName

theorem usetUInt32LETrusted_invariants :
    Settled usetUInt32LETrusted ∧
    isHelper usetUInt32LETrusted.name = true ∧
    usetUInt32LETrusted.body ≠ [] ∧
    Calls ByteArrayMutCallee usetUInt32LETrusted.body := by
  have hNm : usetUInt32LETrusted.name = `fir_ext_ByteArray_usetUInt32LE :=
    byteArrayExtName_eq "usetUInt32LE" (by decide) (by decide) (by decide) (by decide) (by decide)
  have hL : declCalls usetUInt32LETrusted.body =
      [ResidentByteArray.allocateName, ResidentByteArray.copyBytesName,
       ResidentByteArray.releaseConsumedName, ResidentByteArray.retypeObjectName] := rfl
  refine ⟨settled_of_declCalls _ (by rw [hNm]; decide) (by decide +kernel)
      (fun nm h => by rw [hL] at h; simp only [List.mem_cons, List.not_mem_nil, or_false] at h
                      rcases h with rfl | rfl | rfl | rfl <;> exact isHelper_ba_internal (by simp))
      (fun nm h => by rw [hL] at h; rw [hNm]; simp only [List.mem_cons, List.not_mem_nil, or_false] at h
                      rcases h with rfl | rfl | rfl | rfl <;> decide),
    isHelper_of_simple _ "fir_ext_ByteArray_usetUInt32LE" hNm (by decide) (by decide),
    by decide +kernel,
    calls_of_declCalls _ (by decide +kernel) (fun nm h => by
      rw [hL] at h; simp only [List.mem_cons, List.not_mem_nil, or_false] at h
      rcases h with rfl | rfl | rfl | rfl <;> simp [ByteArrayMutCallee])⟩

theorem usetUInt64LETrusted_invariants :
    Settled usetUInt64LETrusted ∧
    isHelper usetUInt64LETrusted.name = true ∧
    usetUInt64LETrusted.body ≠ [] ∧
    Calls ByteArrayMutCallee usetUInt64LETrusted.body := by
  have hNm : usetUInt64LETrusted.name = `fir_ext_ByteArray_usetUInt64LE :=
    byteArrayExtName_eq "usetUInt64LE" (by decide) (by decide) (by decide) (by decide) (by decide)
  have hL : declCalls usetUInt64LETrusted.body =
      [ResidentByteArray.allocateName, ResidentByteArray.copyBytesName,
       ResidentByteArray.releaseConsumedName, ResidentByteArray.retypeObjectName] := rfl
  refine ⟨settled_of_declCalls _ (by rw [hNm]; decide) (by decide +kernel)
      (fun nm h => by rw [hL] at h; simp only [List.mem_cons, List.not_mem_nil, or_false] at h
                      rcases h with rfl | rfl | rfl | rfl <;> exact isHelper_ba_internal (by simp))
      (fun nm h => by rw [hL] at h; rw [hNm]; simp only [List.mem_cons, List.not_mem_nil, or_false] at h
                      rcases h with rfl | rfl | rfl | rfl <;> decide),
    isHelper_of_simple _ "fir_ext_ByteArray_usetUInt64LE" hNm (by decide) (by decide),
    by decide +kernel,
    calls_of_declCalls _ (by decide +kernel) (fun nm h => by
      rw [hL] at h; simp only [List.mem_cons, List.not_mem_nil, or_false] at h
      rcases h with rfl | rfl | rfl | rfl <;> simp [ByteArrayMutCallee])⟩

theorem pushTrusted_invariants :
    Settled pushTrusted ∧
    isHelper pushTrusted.name = true ∧
    pushTrusted.body ≠ [] ∧
    Calls ByteArrayMutCallee pushTrusted.body := by
  have hNm : pushTrusted.name = `fir_ext_ByteArray_push :=
    byteArrayExtName_eq "push" (by decide) (by decide) (by decide) (by decide) (by decide)
  have hL : declCalls pushTrusted.body =
      [ResidentAllocator.oomTrapName, ResidentAllocator.oomTrapName,
       ResidentByteArray.allocateName, ResidentByteArray.copyBytesName,
       ResidentByteArray.releaseConsumedName, ResidentByteArray.retypeObjectName] := rfl
  refine ⟨settled_of_declCalls _ (by rw [hNm]; decide) (by decide +kernel)
      (fun nm h => by rw [hL] at h; simp only [List.mem_cons, List.not_mem_nil, or_false] at h
                      rcases h with rfl | rfl | rfl | rfl | rfl | rfl <;> exact isHelper_ba_internal (by simp))
      (fun nm h => by rw [hL] at h; rw [hNm]; simp only [List.mem_cons, List.not_mem_nil, or_false] at h
                      rcases h with rfl | rfl | rfl | rfl | rfl | rfl <;> decide),
    isHelper_of_simple _ "fir_ext_ByteArray_push" hNm (by decide) (by decide),
    by decide +kernel,
    calls_of_declCalls _ (by decide +kernel) (fun nm h => by
      rw [hL] at h; simp only [List.mem_cons, List.not_mem_nil, or_false] at h
      rcases h with rfl | rfl | rfl | rfl | rfl | rfl <;> simp [ByteArrayMutCallee])⟩

theorem pushUInt64LETrusted_invariants :
    Settled pushUInt64LETrusted ∧
    isHelper pushUInt64LETrusted.name = true ∧
    pushUInt64LETrusted.body ≠ [] ∧
    Calls ByteArrayMutCallee pushUInt64LETrusted.body := by
  have hNm : pushUInt64LETrusted.name = `fir_ext_ByteArray_pushUInt64LE :=
    byteArrayExtName_eq "pushUInt64LE" (by decide) (by decide) (by decide) (by decide) (by decide)
  have hL : declCalls pushUInt64LETrusted.body =
      [ResidentAllocator.oomTrapName, ResidentAllocator.oomTrapName,
       ResidentByteArray.allocateName, ResidentByteArray.copyBytesName,
       ResidentByteArray.releaseConsumedName, ResidentByteArray.retypeObjectName] := rfl
  refine ⟨settled_of_declCalls _ (by rw [hNm]; decide) (by decide +kernel)
      (fun nm h => by rw [hL] at h; simp only [List.mem_cons, List.not_mem_nil, or_false] at h
                      rcases h with rfl | rfl | rfl | rfl | rfl | rfl <;> exact isHelper_ba_internal (by simp))
      (fun nm h => by rw [hL] at h; rw [hNm]; simp only [List.mem_cons, List.not_mem_nil, or_false] at h
                      rcases h with rfl | rfl | rfl | rfl | rfl | rfl <;> decide),
    isHelper_of_simple _ "fir_ext_ByteArray_pushUInt64LE" hNm (by decide) (by decide),
    by decide +kernel,
    calls_of_declCalls _ (by decide +kernel) (fun nm h => by
      rw [hL] at h; simp only [List.mem_cons, List.not_mem_nil, or_false] at h
      rcases h with rfl | rfl | rfl | rfl | rfl | rfl <;> simp [ByteArrayMutCallee])⟩

/-- Callees of `ByteArray.copySlice` (including `ResidentRelease.decrementOnceName` for
owned `Nat` release). -/
def ByteArrayCopySliceCallee (nm : Name) : Prop :=
  nm = ResidentRelease.decrementOnceName ∨ ByteArrayMutCallee nm

theorem copySliceTrusted_invariants :
    Settled copySliceTrusted ∧
    isHelper copySliceTrusted.name = true ∧
    copySliceTrusted.body ≠ [] ∧
    Calls ByteArrayCopySliceCallee copySliceTrusted.body := by
  have hNm : copySliceTrusted.name = `fir_ext_ByteArray_copySlice :=
    byteArrayExtName_eq "copySlice" (by decide) (by decide) (by decide) (by decide) (by decide)
  have hAll : (declCalls copySliceTrusted.body).all (fun nm =>
      nm == ResidentRelease.decrementOnceName ||
      nm == ResidentAllocator.oomTrapName ||
      nm == ResidentByteArray.allocateName ||
      nm == ResidentByteArray.copyBytesName ||
      nm == ResidentByteArray.releaseConsumedName ||
      nm == ResidentByteArray.retypeObjectName) = true := by decide +kernel
  have hMem : ∀ nm ∈ declCalls copySliceTrusted.body,
      nm = ResidentRelease.decrementOnceName ∨ nm = ResidentAllocator.oomTrapName ∨
      nm = ResidentByteArray.allocateName ∨ nm = ResidentByteArray.copyBytesName ∨
      nm = ResidentByteArray.releaseConsumedName ∨ nm = ResidentByteArray.retypeObjectName := by
    intro nm h
    have h1 := List.all_eq_true.mp hAll nm h
    simp only [Bool.or_eq_true, beq_iff_eq] at h1
    rcases h1 with (((((rfl | rfl) | rfl) | rfl) | rfl) | rfl) <;> simp
  refine ⟨settled_of_declCalls _ (by rw [hNm]; decide) (by decide +kernel)
      (fun nm h => by rcases hMem nm h with rfl | rfl | rfl | rfl | rfl | rfl <;> exact isHelper_ba_internal (by simp))
      (fun nm h => by rw [hNm]; rcases hMem nm h with rfl | rfl | rfl | rfl | rfl | rfl <;> decide),
    isHelper_of_simple _ "fir_ext_ByteArray_copySlice" hNm (by decide) (by decide),
    by decide +kernel,
    calls_of_declCalls _ (by decide +kernel) (fun nm h => by
      rcases hMem nm h with rfl | rfl | rfl | rfl | rfl | rfl <;>
        simp [ByteArrayCopySliceCallee, ByteArrayMutCallee])⟩

/-- Callees of `ByteArray.mk`. -/
def ByteArrayMkCallee (nm : Name) : Prop :=
  nm = ResidentByteArray.allocateName ∨
  nm = ResidentScalarBox.unboxUInt8Name ∨
  nm = ResidentRelease.decrementOnceName ∨
  nm = ResidentByteArray.retypeObjectName

theorem mkFunction_invariants :
    Settled ResidentByteArray.mkFunction ∧
    isHelper ResidentByteArray.mkFunction.name = true ∧
    ResidentByteArray.mkFunction.body ≠ [] ∧
    Calls ByteArrayMkCallee ResidentByteArray.mkFunction.body := by
  have hNm : ResidentByteArray.mkFunction.name = `fir_ext_ByteArray_mk :=
    byteArrayExtName_eq "mk" (by decide) (by decide) (by decide) (by decide) (by decide)
  have hL : declCalls ResidentByteArray.mkFunction.body =
      [ResidentByteArray.allocateName, ResidentScalarBox.unboxUInt8Name,
       ResidentRelease.decrementOnceName, ResidentByteArray.retypeObjectName] := rfl
  refine ⟨settled_of_declCalls _ (by rw [hNm]; decide) (by decide +kernel)
      (fun nm h => by rw [hL] at h; simp only [List.mem_cons, List.not_mem_nil, or_false] at h
                      rcases h with rfl | rfl | rfl | rfl <;> exact isHelper_ba_internal (by simp))
      (fun nm h => by rw [hL] at h; rw [hNm]; simp only [List.mem_cons, List.not_mem_nil, or_false] at h
                      rcases h with rfl | rfl | rfl | rfl <;> decide),
    isHelper_of_simple _ "fir_ext_ByteArray_mk" hNm (by decide) (by decide),
    by decide +kernel,
    calls_of_declCalls _ (by decide +kernel) (fun nm h => by
      rw [hL] at h; simp only [List.mem_cons, List.not_mem_nil, or_false] at h
      rcases h with rfl | rfl | rfl | rfl <;> simp [ByteArrayMkCallee])⟩

/-! ### Linker installation across `.byteArraysTrustedAvailable` -/

open private byteArrayRewriteFn byteArray_rewriteFunctions_slots
  from FirTalos.Binary.LinkerStringPosRaw

private theorem ba_internalizeSelected_post {m out : Fir.Wasm.Module} {ds : Array Name}
    (ok : internalizeSelected m ds trustedCalls false = .ok out) :
    out.functions = m.functions.map (byteArrayRewriteFn ds) ++
      (functionsFor trustedCalls).filter (fun fn =>
        (selectedInternalHelperNames ds trustedCalls ++
          ds.map ResidentByteArray.externalName).contains fn.name) := by
  have hP : Post (fun r =>
      r.functions = m.functions.map (byteArrayRewriteFn ds) ++
        (functionsFor trustedCalls).filter (fun fn =>
          (selectedInternalHelperNames ds trustedCalls ++
            ds.map ResidentByteArray.externalName).contains fn.name))
      (internalizeSelected m ds trustedCalls false) := by
    unfold internalizeSelected
    simp only [Bool.false_eq_true, ite_false]
    post
    all_goals rfl
  exact hP out ok

/-- Helper internal dependencies required for a given `ByteArrayOpDecl`. -/
def byteArrayOpInternalDeps (d : Name) : List Fir.Wasm.Function :=
  if d == `ByteArray.ugetUInt32LE || d == `ByteArray.ugetUInt64LE then []
  else if d == `ByteArray.mk then
    [ResidentByteArray.expectedAllocationFunction,
     ResidentByteArray.allocateFunction,
     ResidentByteArray.retypeObjectFunction]
  else
    [ResidentByteArray.expectedAllocationFunction,
     ResidentByteArray.allocateFunction,
     ResidentByteArray.retypeObjectFunction,
     ResidentByteArray.copyBytesFunction,
     releaseConsumedTrusted]

/-- `internalizeSelected` in `.trusted` mode rewrites calls to `d` and installs `byteArrayOpHelper d`
plus every internal `ResidentByteArray` dependency in `byteArrayOpInternalDeps d`. -/
theorem byteArray_internalizeSelected_trusted {m out : Fir.Wasm.Module} {ds : Array Name}
    {d : Name} (hDecl : ByteArrayOpDecl d) (hIn : ds.contains d = true)
    (ok : internalizeSelected m ds trustedCalls false = .ok out) :
    Slots d (ResidentByteArray.externalName d) m.functions out.functions ∧
    byteArrayOpHelper d ∈ out.functions ∧
    ∀ dep ∈ byteArrayOpInternalDeps d, dep ∈ out.functions := by
  have hFns := ba_internalizeSelected_post ok
  have hSlots := byteArray_rewriteFunctions_slots ds d m.functions
    ((functionsFor trustedCalls).filter (fun fn =>
      (selectedInternalHelperNames ds trustedCalls ++
        ds.map ResidentByteArray.externalName).contains fn.name))
  simp only [hIn, ↓reduceIte, ← hFns] at hSlots
  have hOwn : byteArrayOpHelper d ∈ out.functions := by
    rw [hFns]; apply Array.mem_append_right
    refine Array.mem_filter.mpr ⟨byteArrayOpHelper_mem_functionsFor hDecl, ?_⟩
    rw [byteArrayOpHelper_name hDecl]
    exact Array.contains_iff_mem.mpr
      (Array.mem_append_right _ (Array.mem_map_of_mem (Array.contains_iff_mem.mp hIn)))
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
  have hMemSel : ∀ (f : Fir.Wasm.Function), f ∈ functionsFor trustedCalls →
      (selectedInternalHelperNames ds trustedCalls).contains f.name = true →
      f ∈ out.functions := fun f hf hC => by
    rw [hFns]; apply Array.mem_append_right
    exact Array.mem_filter.mpr ⟨hf, Array.contains_iff_mem.mpr
      (Array.mem_append_left _ (Array.contains_iff_mem.mp hC))⟩
  have hAnyMut : ∀ (x : Name), x ∈ #[`ByteArray.usetUInt32LE, `ByteArray.usetUInt64LE,
      `ByteArray.pushUInt64LE, `ByteArray.push] → ds.contains x = true →
      (ds.any fun decl => #[`ByteArray.usetUInt32LE, `ByteArray.usetUInt64LE,
        `ByteArray.pushUInt64LE, `ByteArray.push].contains decl) = true := fun x hx hCx => by
    obtain ⟨i, hi, hEq⟩ := Array.mem_iff_getElem.mp (Array.contains_iff_mem.mp hCx)
    exact Array.any_eq_true.mpr ⟨i, hi, by rw [hEq]; exact Array.contains_iff_mem.mpr hx⟩
  refine ⟨hSlots, hOwn, fun dep hDep => ?_⟩
  rcases hDecl with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · simp [byteArrayOpInternalDeps] at hDep
  · simp [byteArrayOpInternalDeps] at hDep
  · have hMut := hAnyMut `ByteArray.usetUInt32LE (by simp) hIn
    change dep ∈ [ResidentByteArray.expectedAllocationFunction, ResidentByteArray.allocateFunction,
      ResidentByteArray.retypeObjectFunction, ResidentByteArray.copyBytesFunction,
      releaseConsumedTrusted] at hDep
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hDep
    rcases hDep with rfl | rfl | rfl | rfl | rfl
    · exact hMemSel _ (by simp [functionsFor]) (by
        unfold selectedInternalHelperNames; simp only [hMut, Bool.or_true, ↓reduceIte]
        exact hPush _ _ _ (hPush _ _ _ (hPushIf _ _ _ _ (hPush _ _ _ (hPush _ _ _ (hPushSelf _ _))))))
    · exact hMemSel _ (by simp [functionsFor]) (by
        unfold selectedInternalHelperNames; simp only [hMut, Bool.or_true, ↓reduceIte]
        exact hPush _ _ _ (hPush _ _ _ (hPushIf _ _ _ _ (hPush _ _ _ (hPushSelf _ _)))))
    · exact hMemSel _ (by simp [functionsFor]) (by
        unfold selectedInternalHelperNames; simp only [hMut, Bool.or_true, ↓reduceIte]
        exact hPush _ _ _ (hPush _ _ _ (hPushIf _ _ _ _ (hPushSelf _ _))))
    · exact hMemSel _ (by simp [functionsFor]) (by
        unfold selectedInternalHelperNames; simp only [hMut, Bool.or_true, ↓reduceIte]
        exact hPush _ _ _ (hPushSelf _ _))
    · exact hMemSel _ (by simp [functionsFor, releaseConsumedTrusted, trustedCalls]) (by
        unfold selectedInternalHelperNames; simp only [hMut, Bool.or_true, ↓reduceIte]
        exact hPushSelf _ _)
  · have hMut := hAnyMut `ByteArray.usetUInt64LE (by simp) hIn
    change dep ∈ [ResidentByteArray.expectedAllocationFunction, ResidentByteArray.allocateFunction,
      ResidentByteArray.retypeObjectFunction, ResidentByteArray.copyBytesFunction,
      releaseConsumedTrusted] at hDep
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hDep
    rcases hDep with rfl | rfl | rfl | rfl | rfl
    · exact hMemSel _ (by simp [functionsFor]) (by
        unfold selectedInternalHelperNames; simp only [hMut, Bool.or_true, ↓reduceIte]
        exact hPush _ _ _ (hPush _ _ _ (hPushIf _ _ _ _ (hPush _ _ _ (hPush _ _ _ (hPushSelf _ _))))))
    · exact hMemSel _ (by simp [functionsFor]) (by
        unfold selectedInternalHelperNames; simp only [hMut, Bool.or_true, ↓reduceIte]
        exact hPush _ _ _ (hPush _ _ _ (hPushIf _ _ _ _ (hPush _ _ _ (hPushSelf _ _)))))
    · exact hMemSel _ (by simp [functionsFor]) (by
        unfold selectedInternalHelperNames; simp only [hMut, Bool.or_true, ↓reduceIte]
        exact hPush _ _ _ (hPush _ _ _ (hPushIf _ _ _ _ (hPushSelf _ _))))
    · exact hMemSel _ (by simp [functionsFor]) (by
        unfold selectedInternalHelperNames; simp only [hMut, Bool.or_true, ↓reduceIte]
        exact hPush _ _ _ (hPushSelf _ _))
    · exact hMemSel _ (by simp [functionsFor, releaseConsumedTrusted, trustedCalls]) (by
        unfold selectedInternalHelperNames; simp only [hMut, Bool.or_true, ↓reduceIte]
        exact hPushSelf _ _)
  · have hMut := hAnyMut `ByteArray.push (by simp) hIn
    change dep ∈ [ResidentByteArray.expectedAllocationFunction, ResidentByteArray.allocateFunction,
      ResidentByteArray.retypeObjectFunction, ResidentByteArray.copyBytesFunction,
      releaseConsumedTrusted] at hDep
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hDep
    rcases hDep with rfl | rfl | rfl | rfl | rfl
    · exact hMemSel _ (by simp [functionsFor]) (by
        unfold selectedInternalHelperNames; simp only [hMut, Bool.or_true, ↓reduceIte]
        exact hPush _ _ _ (hPush _ _ _ (hPushIf _ _ _ _ (hPush _ _ _ (hPush _ _ _ (hPushSelf _ _))))))
    · exact hMemSel _ (by simp [functionsFor]) (by
        unfold selectedInternalHelperNames; simp only [hMut, Bool.or_true, ↓reduceIte]
        exact hPush _ _ _ (hPush _ _ _ (hPushIf _ _ _ _ (hPush _ _ _ (hPushSelf _ _)))))
    · exact hMemSel _ (by simp [functionsFor]) (by
        unfold selectedInternalHelperNames; simp only [hMut, Bool.or_true, ↓reduceIte]
        exact hPush _ _ _ (hPush _ _ _ (hPushIf _ _ _ _ (hPushSelf _ _))))
    · exact hMemSel _ (by simp [functionsFor]) (by
        unfold selectedInternalHelperNames; simp only [hMut, Bool.or_true, ↓reduceIte]
        exact hPush _ _ _ (hPushSelf _ _))
    · exact hMemSel _ (by simp [functionsFor, releaseConsumedTrusted, trustedCalls]) (by
        unfold selectedInternalHelperNames; simp only [hMut, Bool.or_true, ↓reduceIte]
        exact hPushSelf _ _)
  · have hMut := hAnyMut `ByteArray.pushUInt64LE (by simp) hIn
    change dep ∈ [ResidentByteArray.expectedAllocationFunction, ResidentByteArray.allocateFunction,
      ResidentByteArray.retypeObjectFunction, ResidentByteArray.copyBytesFunction,
      releaseConsumedTrusted] at hDep
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hDep
    rcases hDep with rfl | rfl | rfl | rfl | rfl
    · exact hMemSel _ (by simp [functionsFor]) (by
        unfold selectedInternalHelperNames; simp only [hMut, Bool.or_true, ↓reduceIte]
        exact hPush _ _ _ (hPush _ _ _ (hPushIf _ _ _ _ (hPush _ _ _ (hPush _ _ _ (hPushSelf _ _))))))
    · exact hMemSel _ (by simp [functionsFor]) (by
        unfold selectedInternalHelperNames; simp only [hMut, Bool.or_true, ↓reduceIte]
        exact hPush _ _ _ (hPush _ _ _ (hPushIf _ _ _ _ (hPush _ _ _ (hPushSelf _ _)))))
    · exact hMemSel _ (by simp [functionsFor]) (by
        unfold selectedInternalHelperNames; simp only [hMut, Bool.or_true, ↓reduceIte]
        exact hPush _ _ _ (hPush _ _ _ (hPushIf _ _ _ _ (hPushSelf _ _))))
    · exact hMemSel _ (by simp [functionsFor]) (by
        unfold selectedInternalHelperNames; simp only [hMut, Bool.or_true, ↓reduceIte]
        exact hPush _ _ _ (hPushSelf _ _))
    · exact hMemSel _ (by simp [functionsFor, releaseConsumedTrusted, trustedCalls]) (by
        unfold selectedInternalHelperNames; simp only [hMut, Bool.or_true, ↓reduceIte]
        exact hPushSelf _ _)
  · change dep ∈ [ResidentByteArray.expectedAllocationFunction, ResidentByteArray.allocateFunction,
      ResidentByteArray.retypeObjectFunction, ResidentByteArray.copyBytesFunction,
      releaseConsumedTrusted] at hDep
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hDep
    rcases hDep with rfl | rfl | rfl | rfl | rfl
    · exact hMemSel _ (by simp [functionsFor]) (by
        unfold selectedInternalHelperNames; simp only [hIn, Bool.true_or, Bool.or_true, ↓reduceIte]
        exact hPush _ _ _ (hPush _ _ _ (hPush _ _ _ (hPush _ _ _ (hPush _ _ _ (hPushSelf _ _))))))
    · exact hMemSel _ (by simp [functionsFor]) (by
        unfold selectedInternalHelperNames; simp only [hIn, Bool.true_or, Bool.or_true, ↓reduceIte]
        exact hPush _ _ _ (hPush _ _ _ (hPush _ _ _ (hPush _ _ _ (hPushSelf _ _)))))
    · exact hMemSel _ (by simp [functionsFor]) (by
        unfold selectedInternalHelperNames; simp only [hIn, Bool.true_or, Bool.or_true, ↓reduceIte]
        exact hPush _ _ _ (hPush _ _ _ (hPush _ _ _ (hPushSelf _ _))))
    · exact hMemSel _ (by simp [functionsFor]) (by
        unfold selectedInternalHelperNames; simp only [hIn, Bool.true_or, Bool.or_true, ↓reduceIte]
        exact hPush _ _ _ (hPushSelf _ _))
    · exact hMemSel _ (by simp [functionsFor, releaseConsumedTrusted, trustedCalls]) (by
        unfold selectedInternalHelperNames; simp only [hIn, Bool.true_or, Bool.or_true, ↓reduceIte]
        exact hPushSelf _ _)
  · change dep ∈ [ResidentByteArray.expectedAllocationFunction, ResidentByteArray.allocateFunction,
      ResidentByteArray.retypeObjectFunction] at hDep
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hDep
    rcases hDep with rfl | rfl | rfl
    · exact hMemSel _ (by simp [functionsFor]) (by
        unfold selectedInternalHelperNames; simp only [hIn, Bool.true_or, Bool.or_true, ↓reduceIte]
        exact hPushIf2 _ _ _ _ _ (hPushIf _ _ _ _ (hPush _ _ _ (hPush _ _ _ (hPushSelf _ _)))))
    · exact hMemSel _ (by simp [functionsFor]) (by
        unfold selectedInternalHelperNames; simp only [hIn, Bool.true_or, Bool.or_true, ↓reduceIte]
        exact hPushIf2 _ _ _ _ _ (hPushIf _ _ _ _ (hPush _ _ _ (hPushSelf _ _))))
    · exact hMemSel _ (by simp [functionsFor]) (by
        unfold selectedInternalHelperNames; simp only [hIn, Bool.true_or, Bool.or_true, ↓reduceIte]
        exact hPushIf2 _ _ _ _ _ (hPushIf _ _ _ _ (hPushSelf _ _)))

open private scalarBox_slots_id from FirTalos.Binary.LinkerStringRead in
private theorem scalarBox_unboxUInt8_slot {m mid : Fir.Wasm.Module} {d : Name}
    (hNe : d ≠ `UInt32.decEq)
    (ok : (ResidentScalarBox.internalizeOperations m #[.unbox .uint8] false).mapError
      ResidentByteArray.LinkError.scalarHelperLink = .ok mid) :
    Slots d d m.functions mid.functions :=
  scalarBox_slots_id (n := d) (by simp [ResidentScalarBox.externalDeclarations, hNe])
    m #[.unbox .uint8] mid (CompiledAbi.mapError_ok ok)

/-- Top-level `ResidentByteArray.internalizeAvailableTrusted` installs `byteArrayOpHelper d`,
every internal dependency in `byteArrayOpInternalDeps d`, and rewrites all source calls to `d`
for EVERY `d ∈ ByteArrayOpDecl` (handling both the `ByteArray.mk` auto-unbox branch and the
skip branch, with ZERO extra preconditions!). -/
theorem byteArray_internalizeAvailableTrusted_installs {m out : Fir.Wasm.Module} {d : Name}
    (hDecl : ByteArrayOpDecl d)
    (hImp : m.imports.any (·.declaration? == some d) = true)
    (ok : ResidentByteArray.internalizeAvailableTrusted m false = .ok out) :
    Slots d (ResidentByteArray.externalName d) m.functions out.functions ∧
    byteArrayOpHelper d ∈ out.functions ∧
    ∀ dep ∈ byteArrayOpInternalDeps d, dep ∈ out.functions := by
  have hNeU32 : d ≠ `UInt32.decEq := by
    rcases hDecl with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> decide
  unfold ResidentByteArray.internalizeAvailableTrusted at ok
  dsimp only at ok
  set ds := ResidentByteArray.externalDeclarations.filter fun decl =>
    m.imports.any (·.declaration? == some decl)
  have hIn : ds.contains d = true := by
    rw [Array.contains_iff_mem, Array.mem_filter]
    exact ⟨byteArrayOpDecl_mem_externalDeclarations hDecl, hImp⟩
  have hNonEmpty : ds.isEmpty = false := by
    rw [Bool.eq_false_iff]; intro hE
    rw [Array.isEmpty_iff] at hE
    have hm := Array.contains_iff_mem.mp hIn
    rw [hE] at hm; simp at hm
  simp only [hNonEmpty, Bool.false_eq_true, ↓reduceIte] at ok
  by_cases hSkip : ((!ds.contains `ByteArray.mk) ||
      m.functions.any (·.name == ResidentScalarBox.unboxUInt8Name)) = true
  · simp only [hSkip, ↓reduceIte, Bind.bind, Except.bind, pure, Except.pure] at ok
    exact byteArray_internalizeSelected_trusted hDecl hIn ok
  · simp only [hSkip, Bind.bind, Except.bind] at ok
    cases hBox : (ResidentScalarBox.internalizeOperations m #[.unbox .uint8] false).mapError
        ResidentByteArray.LinkError.scalarHelperLink with
    | error _ => rw [hBox] at ok; cases ok
    | ok mid =>
      rw [hBox] at ok; dsimp only at ok
      have hSlots1 := scalarBox_unboxUInt8_slot hNeU32 hBox
      obtain ⟨hSlots2, hOwn, hDeps⟩ := byteArray_internalizeSelected_trusted hDecl hIn ok
      exact ⟨Slots.trans hSlots1 hSlots2, hOwn, hDeps⟩

/-- Zero-dependency `ExternalSlots.Installs` for trusted `ByteArray.ugetUInt32LE` and
`ByteArray.ugetUInt64LE` under `.byteArraysTrustedAvailable`. -/
theorem byteArrayWideUget_step_installs {d : Name}
    (hWide : d = `ByteArray.ugetUInt32LE ∨ d = `ByteArray.ugetUInt64LE) :
    Installs (fun n f => n = d ∧ f = byteArrayOpHelper d) d .byteArraysTrustedAvailable := by
  intro m out ok
  have hDecl : ByteArrayOpDecl d := by rcases hWide with rfl | rfl <;> simp [ByteArrayOpDecl]
  unfold applyStep at ok; dsimp only at ok
  have ok' : ResidentByteArray.internalizeAvailableTrusted m false = .ok out := by
    cases h0 : ResidentByteArray.internalizeAvailableTrusted m false with
    | error e => simp [transform, h0] at ok
    | ok r => simp [transform, h0] at ok; subst ok; rfl
  by_cases hImp : m.imports.any (·.declaration? == some d) = true
  · right
    obtain ⟨hSlots, hOwn, _⟩ := byteArray_internalizeAvailableTrusted_installs hDecl hImp ok'
    refine ⟨byteArrayOpHelper d, ⟨rfl, rfl⟩, ?_, ?_, ?_⟩
    · rcases hWide with rfl | rfl
      · exact ⟨⟨_, hOwn, .refl _⟩, ugetUInt32LETrusted_invariants.1,
          ugetUInt32LETrusted_invariants.2.2.2.imp (fun _ h => h.elim) _,
          ugetUInt32LETrusted_invariants.2.1, ugetUInt32LETrusted_invariants.2.2.1⟩
      · exact ⟨⟨_, hOwn, .refl _⟩, ugetUInt64LETrusted_invariants.1,
          ugetUInt64LETrusted_invariants.2.2.2.imp (fun _ h => h.elim) _,
          ugetUInt64LETrusted_invariants.2.1, ugetUInt64LETrusted_invariants.2.2.1⟩
    · rcases hWide with rfl | rfl
      · exact ugetUInt32LETrusted_invariants.2.2.2
      · exact ugetUInt64LETrusted_invariants.2.2.2
    · rw [byteArrayOpHelper_name hDecl]; exact hSlots
  · left
    have hNo : m.imports.any (·.declaration? == some d) = false := Bool.eq_false_iff.mpr hImp
    unfold ResidentByteArray.internalizeAvailableTrusted at ok'
    dsimp only at ok'
    set ds := ResidentByteArray.externalDeclarations.filter fun decl =>
      m.imports.any (·.declaration? == some decl)
    have hNotIn : ds.contains d = false := by
      rw [Bool.eq_false_iff]; intro hC
      have hM := (Array.mem_filter.mp (Array.contains_iff_mem.mp hC)).2
      rw [hNo] at hM; cases hM
    by_cases hEmpty : ds.isEmpty = true
    · simp only [hEmpty, ↓reduceIte] at ok'; cases ok'; exact Slots.refl d m.functions
    · simp only [hEmpty] at ok'
      have hNeU32 : d ≠ `UInt32.decEq := by rcases hWide with rfl | rfl <;> decide
      by_cases hSkip : ((!ds.contains `ByteArray.mk) ||
          m.functions.any (·.name == ResidentScalarBox.unboxUInt8Name)) = true
      · simp only [hSkip, ↓reduceIte, Bind.bind, Except.bind, pure, Except.pure] at ok'
        have hFns := ba_internalizeSelected_post ok'
        rw [hFns]
        have hS := byteArray_rewriteFunctions_slots ds d m.functions
          ((functionsFor trustedCalls).filter fun fn =>
            (selectedInternalHelperNames ds trustedCalls ++
              ds.map ResidentByteArray.externalName).contains fn.name)
        rw [hNotIn] at hS; exact hS
      · simp only [hSkip, Bind.bind, Except.bind] at ok'
        cases hBox : (ResidentScalarBox.internalizeOperations m #[.unbox .uint8] false).mapError
            ResidentByteArray.LinkError.scalarHelperLink with
        | error _ => rw [hBox] at ok'; cases ok'
        | ok mid =>
          rw [hBox] at ok'; dsimp only at ok'
          have hSlots1 := scalarBox_unboxUInt8_slot hNeU32 hBox
          have hFns := ba_internalizeSelected_post ok'
          rw [hFns]
          have hS := byteArray_rewriteFunctions_slots ds d mid.functions
            ((functionsFor trustedCalls).filter fun fn =>
              (selectedInternalHelperNames ds trustedCalls ++
                ds.map ResidentByteArray.externalName).contains fn.name)
          rw [hNotIn] at hS; exact Slots.trans hSlots1 hS

/-- Full `Group` of `ResidentByteArray` mutating/allocating helpers (closed under internal
helper calls relative to allocator, `unboxUInt8`, and `decrementOnce`). -/
def byteArrayCoreGroup (g : Nat) : List Fir.Wasm.Function := [
  ResidentAllocator.allocateFunction g,
  ResidentAllocator.recycleFunction g,
  ResidentAllocator.oomTrapFunction g,
  ResidentByteArray.expectedAllocationFunction,
  ResidentByteArray.allocateFunction,
  ResidentByteArray.retypeObjectFunction,
  ResidentByteArray.copyBytesFunction,
  releaseConsumedTrusted]

/-- Every helper in `byteArrayCoreGroup g` has `Settled` and calls only names in
`byteArrayCoreGroup g` (hence stays `Kept` across all non-tail linker steps). -/
theorem byteArrayCoreGroup_group (g : Nat) : Group (byteArrayCoreGroup g) := by
  have hNames : ∀ nm ∈ [ResidentAllocator.allocateName, ResidentAllocator.recycleName,
      ResidentAllocator.oomTrapName, ResidentByteArray.expectedAllocationName,
      ResidentByteArray.allocateName, ResidentByteArray.retypeObjectName,
      ResidentByteArray.copyBytesName, ResidentByteArray.releaseConsumedName],
      ∃ h ∈ byteArrayCoreGroup g, h.name = nm := by
    intro nm hnm
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hnm
    rcases hnm with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · exact ⟨ResidentAllocator.allocateFunction g, by simp [byteArrayCoreGroup], rfl⟩
    · exact ⟨ResidentAllocator.recycleFunction g, by simp [byteArrayCoreGroup], rfl⟩
    · exact ⟨ResidentAllocator.oomTrapFunction g, by simp [byteArrayCoreGroup], rfl⟩
    · exact ⟨ResidentByteArray.expectedAllocationFunction, by simp [byteArrayCoreGroup], rfl⟩
    · exact ⟨ResidentByteArray.allocateFunction, by simp [byteArrayCoreGroup], rfl⟩
    · exact ⟨ResidentByteArray.retypeObjectFunction, by simp [byteArrayCoreGroup], rfl⟩
    · exact ⟨ResidentByteArray.copyBytesFunction, by simp [byteArrayCoreGroup], rfl⟩
    · exact ⟨releaseConsumedTrusted, by simp [byteArrayCoreGroup], rfl⟩
  have hCoreAlloc := byteArrayEmptyWithCapacityGroup_group g
  intro f hf
  simp only [byteArrayCoreGroup, List.mem_cons, List.not_mem_nil, or_false] at hf
  rcases hf with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact ⟨allocateFunction_settled g, (allocateFunction_silent g).imp (fun _ h => h.elim) _⟩
  · exact ⟨recycle_settled g, (recycle_silent g).imp (fun _ h => h.elim) _⟩
  · have hOomSilent : Calls (fun _ => False) (ResidentAllocator.oomTrapFunction g).body := by
      simp [ResidentAllocator.oomTrapFunction, Calls, CallsOne]
    exact ⟨(hCoreAlloc (ResidentAllocator.oomTrapFunction g) (by simp [byteArrayEmptyWithCapacityGroup])).1,
      hOomSilent.imp (fun _ h => h.elim) _⟩
  · exact ⟨(hCoreAlloc ResidentByteArray.expectedAllocationFunction (by simp [byteArrayEmptyWithCapacityGroup])).1,
      calls_of_declCalls _ (by decide +kernel) (fun _ h => by cases h)⟩
  · refine ⟨(hCoreAlloc ResidentByteArray.allocateFunction (by simp [byteArrayEmptyWithCapacityGroup])).1,
      calls_of_declCalls _ (by decide +kernel) (fun nm h => ?_)⟩
    have hL : declCalls ResidentByteArray.allocateFunction.body =
        [ResidentAllocator.oomTrapName, ResidentByteArray.expectedAllocationName,
         ResidentAllocator.allocateName] := rfl
    rw [hL] at h
    simp only [List.mem_cons, List.not_mem_nil, or_false] at h
    rcases h with rfl | rfl | rfl <;> exact hNames _ (by simp)
  · exact ⟨(hCoreAlloc ResidentByteArray.retypeObjectFunction (by simp [byteArrayEmptyWithCapacityGroup])).1,
      calls_of_declCalls _ (by decide +kernel) (fun _ h => by cases h)⟩
  · exact ⟨copyBytes_invariants.1, copyBytes_invariants.2.2.2.imp (fun _ h => h.elim) _⟩
  · exact ⟨releaseConsumedTrusted_invariants.1,
      releaseConsumedTrusted_invariants.2.2.2.imp (fun nm h => by subst h; exact hNames _ (by simp)) _⟩

/-- Full mutating `ByteArray` helper group (covering `usetUInt32LE`, `usetUInt64LE`, `push`,
`pushUInt64LE`) closed under internal calls. -/
def byteArrayMutGroup (g : Nat) : List Fir.Wasm.Function :=
  [usetUInt32LETrusted, usetUInt64LETrusted, pushTrusted, pushUInt64LETrusted] ++
    byteArrayCoreGroup g

theorem byteArrayMutGroup_group (g : Nat) : Group (byteArrayMutGroup g) := by
  have hCore := byteArrayCoreGroup_group g
  have hMutIn : ∀ nm, ByteArrayMutCallee nm → ∃ h ∈ byteArrayMutGroup g, h.name = nm := by
    intro nm hnm
    rcases hnm with rfl | rfl | rfl | rfl | rfl
    · exact ⟨ResidentAllocator.oomTrapFunction g, by simp [byteArrayMutGroup, byteArrayCoreGroup], rfl⟩
    · exact ⟨ResidentByteArray.allocateFunction, by simp [byteArrayMutGroup, byteArrayCoreGroup], rfl⟩
    · exact ⟨ResidentByteArray.copyBytesFunction, by simp [byteArrayMutGroup, byteArrayCoreGroup], rfl⟩
    · exact ⟨releaseConsumedTrusted, by simp [byteArrayMutGroup, byteArrayCoreGroup], rfl⟩
    · exact ⟨ResidentByteArray.retypeObjectFunction, by simp [byteArrayMutGroup, byteArrayCoreGroup], rfl⟩
  intro f hf
  simp only [byteArrayMutGroup, List.mem_append, List.mem_cons, List.not_mem_nil, or_false] at hf
  rcases hf with (rfl | rfl | rfl | rfl) | hC
  · exact ⟨usetUInt32LETrusted_invariants.1, usetUInt32LETrusted_invariants.2.2.2.imp hMutIn _⟩
  · exact ⟨usetUInt64LETrusted_invariants.1, usetUInt64LETrusted_invariants.2.2.2.imp hMutIn _⟩
  · exact ⟨pushTrusted_invariants.1, pushTrusted_invariants.2.2.2.imp hMutIn _⟩
  · exact ⟨pushUInt64LETrusted_invariants.1, pushUInt64LETrusted_invariants.2.2.2.imp hMutIn _⟩
  · exact ⟨(hCore f hC).1, (hCore f hC).2.imp (fun nm ⟨h, hh, heq⟩ =>
      ⟨h, by simp [byteArrayMutGroup, hh], heq⟩) _⟩

/-- Full `ByteArray` helper group including `copySlice`, `mk`, `unboxUInt8`, and any
`ResidentRelease.decrementOnceFunction` (`df`) closed under internal calls. -/
def byteArrayFullGroup (g : Nat) (df : Fir.Wasm.Function) : List Fir.Wasm.Function :=
  [copySliceTrusted, ResidentByteArray.mkFunction, ResidentScalarBox.unboxUInt8Function, df] ++
    byteArrayMutGroup g

theorem byteArrayFullGroup_group (g : Nat) {df : Fir.Wasm.Function}
    (hDfName : df.name = ResidentRelease.decrementOnceName)
    (hDfSettled : Settled df)
    (hDfCalls : Calls (fun nm => nm = ResidentRelease.decrementOnceName ∨
      nm = ResidentAllocator.recycleName) df.body) :
    Group (byteArrayFullGroup g df) := by
  have hMut := byteArrayMutGroup_group g
  have hMutIn : ∀ nm, ByteArrayMutCallee nm → ∃ h ∈ byteArrayFullGroup g df, h.name = nm := by
    intro nm hnm
    rcases hnm with rfl | rfl | rfl | rfl | rfl
    · exact ⟨ResidentAllocator.oomTrapFunction g, by simp [byteArrayFullGroup, byteArrayMutGroup, byteArrayCoreGroup], rfl⟩
    · exact ⟨ResidentByteArray.allocateFunction, by simp [byteArrayFullGroup, byteArrayMutGroup, byteArrayCoreGroup], rfl⟩
    · exact ⟨ResidentByteArray.copyBytesFunction, by simp [byteArrayFullGroup, byteArrayMutGroup, byteArrayCoreGroup], rfl⟩
    · exact ⟨releaseConsumedTrusted, by simp [byteArrayFullGroup, byteArrayMutGroup, byteArrayCoreGroup], rfl⟩
    · exact ⟨ResidentByteArray.retypeObjectFunction, by simp [byteArrayFullGroup, byteArrayMutGroup, byteArrayCoreGroup], rfl⟩
  have hUnbox : Settled ResidentScalarBox.unboxUInt8Function ∧
      Calls (fun _ => False) ResidentScalarBox.unboxUInt8Function.body := by
    refine ⟨settled_of_declCalls _ (by decide +kernel) (by decide +kernel)
        (by decide +kernel) (by decide +kernel),
      calls_of_declCalls _ (by decide +kernel) (fun _ h => by cases h)⟩
  intro fn hfn
  simp only [byteArrayFullGroup, List.mem_append, List.mem_cons, List.not_mem_nil, or_false] at hfn
  rcases hfn with (rfl | rfl | rfl | hEqDf) | hM
  · refine ⟨copySliceTrusted_invariants.1, copySliceTrusted_invariants.2.2.2.imp (fun nm h => ?_) _⟩
    rcases h with rfl | hMutC
    · exact ⟨df, by simp [byteArrayFullGroup], hDfName⟩
    · exact hMutIn nm hMutC
  · refine ⟨mkFunction_invariants.1, mkFunction_invariants.2.2.2.imp (fun nm h => ?_) _⟩
    rcases h with rfl | rfl | rfl | rfl
    · exact hMutIn _ (Or.inr (Or.inl rfl))
    · exact ⟨ResidentScalarBox.unboxUInt8Function, by simp [byteArrayFullGroup], rfl⟩
    · exact ⟨df, by simp [byteArrayFullGroup], hDfName⟩
    · exact hMutIn _ (Or.inr (Or.inr (Or.inr (Or.inr rfl))))
  · exact ⟨hUnbox.1, hUnbox.2.imp (fun _ h => h.elim) _⟩
  · subst hEqDf
    refine ⟨hDfSettled, hDfCalls.imp (fun nm h => ?_) _⟩
    rcases h with rfl | rfl
    · exact ⟨fn, by simp [byteArrayFullGroup], hDfName⟩
    · exact ⟨ResidentAllocator.recycleFunction g,
        by simp [byteArrayFullGroup, byteArrayMutGroup, byteArrayCoreGroup], rfl⟩
  · exact ⟨(hMut fn hM).1, (hMut fn hM).2.imp (fun nm ⟨h, hh, heq⟩ =>
      ⟨h, by simp [byteArrayFullGroup, hh], heq⟩) _⟩

/-- Every helper in `byteArrayFullGroup g df` stays `Has` across `applyStepsPlanned` for any
sequence of linker steps (including all remaining steps of `closedApplicationAvailablePolicy`). -/
theorem byteArrayFullGroup_planned_stays {g n : Nat} {df : Fir.Wasm.Function}
    {steps : List ResidentLinker.Step} {pending : Array ResidentLinker.Step}
    {m out : Fir.Wasm.Module}
    (hDfName : df.name = ResidentRelease.decrementOnceName)
    (hDfSettled : Settled df)
    (hDfCalls : Calls (fun nm => nm = ResidentRelease.decrementOnceName ∨
      nm = ResidentAllocator.recycleName) df.body)
    (hHas : Has m.functions (byteArrayFullGroup g df))
    (ok : applyStepsPlanned n steps pending m = .ok out) :
    Has out.functions (byteArrayFullGroup g df) :=
  HelperStays.planned_keeps n (byteArrayFullGroup_group g hDfName hDfSettled hDfCalls)
    steps pending m out ok hHas

/-! ## Section 3: Core internal helpers — Wasm execution (`memmove`, `releaseConsumed`, `decodeSaturatingNatural32`) -/

/-- Unified `memmove` execution theorem for `ResidentByteArray.copyBytesFunction`:
copies `cnt` bytes from `src` to `dst` in linear memory with ZERO disjointness assumption
(handles both backward overlap `src < dst` and forward overlap `dst ≤ src` identically). -/
theorem copyBytes_runs {sm : Fir.Wasm.Module} {n : Wasm.Module} {idx : Nat}
    {gf : Wasm.Function} {b : Wasm.Store Unit} {dst src : UInt32} {cnt : Nat}
    {tail : List Wasm.Value}
    (hClosed : n.imports = [])
    (hAdapt : FirTalos.function sm ResidentByteArray.copyBytesFunction = .ok gf)
    (hFound : n.funcs[idx]? = some gf)
    (hDstFit : dst.toNat + cnt ≤ b.mem.pages * wasmPageBytes)
    (hSrcFit : src.toNat + cnt ≤ b.mem.pages * wasmPageBytes)
    (hDstU32 : dst.toNat + cnt ≤ UInt32.size)
    (hSrcU32 : src.toNat + cnt ≤ UInt32.size)
    (hCntU32 : cnt < UInt32.size) :
    Wasm.TerminatesWith {} n idx b
      ([.i32 (UInt32.ofNat cnt), .i32 src, .i32 dst] ++ tail)
      (fun b' out => b' = { b with mem := memmoveMem b.mem dst src cnt } ∧ out = tail) := by
  have hBody : gf.body = [
      .localGet 1, .localGet 0, .ltU,
      .iff 0 0
        [.loop 0 0 [
          .localGet 2, .const 0, .eq, .iff 0 0 [.ret] [],
          .localGet 2, .const 1, .sub, .localSet 2,
          .localGet 0, .localGet 2, .add,
          .localGet 1, .localGet 2, .add, .load8U 0, .store8 0,
          .br 0]]
        [.loop 0 0 [
          .localGet 2, .const 0, .eq, .iff 0 0 [.ret] [],
          .localGet 0, .localGet 1, .load8U 0, .store8 0,
          .localGet 0, .const 1, .add, .localSet 0,
          .localGet 1, .const 1, .add, .localSet 1,
          .localGet 2, .const 1, .sub, .localSet 2,
          .br 0]]] ++
      FirTalos.functionTerminal sm ResidentByteArray.copyBytesFunction :=
    adapted_body_of_map [] hAdapt (by simp) rfl
  have hSig := FirTalos.Correctness.function_preserves_signature hAdapt
  have hNP : gf.numParams = 3 := by
    simp [Wasm.Function.numParams, hSig.1, ResidentByteArray.copyBytesFunction]
  have hNR : gf.results.length = 0 := by
    simp [hSig.2.2, ResidentByteArray.copyBytesFunction]
  have hLoc : gf.locals = [] := by
    simp [hSig.2.1, ResidentByteArray.copyBytesFunction]
  refine terminatesWith_of_wp_closed hClosed hFound ?_
  rw [hBody]
  have hInitEq : gf.toLocals (([Wasm.Value.i32 (UInt32.ofNat cnt), Wasm.Value.i32 src,
      Wasm.Value.i32 dst] ++ tail).take gf.numParams).reverse =
      { params := [.i32 dst, .i32 src, .i32 (UInt32.ofNat cnt)], locals := [], values := [] } := by
    simp [Wasm.Function.toLocals, hNP, hLoc]
  rw [hInitEq]
  simp only [List.cons_append, Wasm.wp_localGet_cons, Wasm.Locals.get,
    List.length_cons, List.length_nil, show 0 < 3 by decide, show 1 < 3 by decide, ↓reduceIte,
    List.getElem?_cons_zero, List.getElem?_cons_succ, Wasm.wp_ltU_cons]
  apply Wasm.wp_iff_cons rfl
  by_cases hBack : src.toNat < dst.toNat
  · have hLtTrue : src < dst := hBack
    rw [ite_eq_left (by simp [hLtTrue])]
    let Inv : Wasm.AssertionF Unit := fun st s =>
      ∃ r, r ≤ cnt ∧
        st = { b with mem := memmoveBack b.mem dst src cnt r } ∧
        s = { params := [.i32 dst, .i32 src, .i32 (UInt32.ofNat r)], locals := [], values := [] }
    let μ : Wasm.Store Unit → Wasm.Locals → Nat := fun _ s =>
      match s.params with
      | [_, _, .i32 r] => r.toNat
      | _ => 0
    refine Wasm.wp_loop_cons Inv μ ⟨cnt, le_rfl, by rw [memmoveBack_cnt], rfl⟩ ?_
    rintro st s ⟨r, hrLe, rfl, rfl⟩
    simp only [Wasm.wp_localGet_cons, Wasm.Locals.get, List.length_cons, List.length_nil,
      show 2 < 3 by decide, ↓reduceIte, List.getElem?_cons_succ, List.getElem?_cons_zero,
      Wasm.wp_const_cons, Wasm.wp_eq_cons]
    apply Wasm.wp_iff_cons rfl
    cases r with
    | zero =>
      rw [ite_eq_left (by decide)]
      simp only [Wasm.wp_ret_cons, FunctionBodyPost, hNP, hNR,
        List.drop_succ_cons, List.drop_zero, List.take_zero, List.nil_append, memmoveBack_zero]
      exact ⟨trivial, trivial⟩
    | succ k =>
      have hU : UInt32.size = 4294967296 := rfl
      have hNe0 : UInt32.ofNat (k + 1) ≠ 0 := by
        intro h0
        have := congrArg UInt32.toNat h0
        rw [UInt32.toNat_ofNat_of_lt' (by omega), show (0 : UInt32).toNat = 0 from rfl] at this
        omega
      rw [ite_eq_right (by intro h; exact hNe0 (by simpa using h))]
      rw [Wasm.wp_nil]; dsimp only
      have hSub : UInt32.ofNat (k + 1) - 1 = UInt32.ofNat k := by
        apply UInt32.toNat_inj.mp
        rw [UInt32.toNat_sub, UInt32.toNat_ofNat_of_lt' (by omega),
          UInt32.toNat_ofNat_of_lt' (by omega), show (1 : UInt32).toNat = 1 by decide]
        omega
      have hDstK : (UInt32.ofNat k + dst).toNat = dst.toNat + k := by
        rw [UInt32.add_comm, UInt32.toNat_add, UInt32.toNat_ofNat_of_lt' (by omega),
          Nat.mod_eq_of_lt (by omega)]
      have hSrcK : (UInt32.ofNat k + src).toNat = src.toNat + k := by
        rw [UInt32.add_comm, UInt32.toNat_add, UInt32.toNat_ofNat_of_lt' (by omega),
          Nat.mod_eq_of_lt (by omega)]
      have hInSrc : ¬ ((UInt32.ofNat k + src).toNat + (0 : UInt32).toNat + 1 >
          (memmoveBack b.mem dst src cnt (k + 1)).pages * 65536) := by
        rw [memmoveBack_pages, hSrcK]; unfold wasmPageBytes at hSrcFit; simp; omega
      have hInDst : ¬ ((UInt32.ofNat k + dst).toNat + (0 : UInt32).toNat + 1 >
          (memmoveBack b.mem dst src cnt (k + 1)).pages * 65536) := by
        rw [memmoveBack_pages, hDstK]; unfold wasmPageBytes at hDstFit; simp; omega
      have hByteRt : ∀ x : UInt8, x.toUInt32.toUInt8 = x := fun x => by
        apply UInt8.toNat_inj.mp; simp
      have hStep := memmoveBack_step b.mem (cnt := cnt) (k := k) hBack (by omega) hDstU32 hSrcU32
      simp only [List.take_zero, List.drop_zero, List.nil_append,
        Wasm.wp_localGet_cons, Wasm.Locals.get, Wasm.wp_const_cons, Wasm.wp_sub_cons,
        Wasm.wp_localSet_cons, Wasm.Locals.set?, Wasm.wp_add_cons,
        Wasm.wp_load8U_cons, ite_eq_right hInSrc, Wasm.wp_store8_cons, ite_eq_right hInDst,
        UInt32.add_zero, hByteRt, Wasm.wp_br_cons, List.length_cons, List.length_nil,
        show 0 < 3 by decide, show 1 < 3 by decide, show 2 < 3 by decide, ↓reduceIte,
        List.getElem?_cons_zero, List.getElem?_cons_succ, List.set_cons_zero, List.set_cons_succ,
        hSub]
      rw [UInt32.add_comm (UInt32.ofNat k) src, UInt32.add_comm (UInt32.ofNat k) dst, hStep]
      refine ⟨⟨k, by omega, rfl, rfl⟩, ?_⟩
      dsimp only [μ]
      rw [UInt32.toNat_ofNat_of_lt' (by omega), UInt32.toNat_ofNat_of_lt' (by omega)]
      omega
  · have hLe : dst.toNat ≤ src.toNat := by omega
    have hLtFalse : ¬ (src < dst) := hBack
    rw [ite_eq_right (by simp [hLtFalse])]
    let Inv : Wasm.AssertionF Unit := fun st s =>
      ∃ k, k ≤ cnt ∧
        st = { b with mem := memmoveFwd b.mem dst src k } ∧
        s = { params := [.i32 (dst + UInt32.ofNat k), .i32 (src + UInt32.ofNat k),
              .i32 (UInt32.ofNat (cnt - k))],
              locals := [], values := [] }
    let μ : Wasm.Store Unit → Wasm.Locals → Nat := fun _ s =>
      match s.params with
      | [_, _, .i32 rem] => rem.toNat
      | _ => 0
    refine Wasm.wp_loop_cons Inv μ ⟨0, Nat.zero_le _, by rw [memmoveFwd_zero], by simp⟩ ?_
    rintro st s ⟨k, hkLe, rfl, rfl⟩
    simp only [Wasm.wp_localGet_cons, Wasm.Locals.get, List.length_cons, List.length_nil,
      show 2 < 3 by decide, ↓reduceIte, List.getElem?_cons_succ, List.getElem?_cons_zero,
      Wasm.wp_const_cons, Wasm.wp_eq_cons]
    apply Wasm.wp_iff_cons rfl
    by_cases hDone : k = cnt
    · subst hDone
      rw [Nat.sub_self, ite_eq_left (by decide)]
      simp only [Wasm.wp_ret_cons, FunctionBodyPost, hNP, hNR,
        List.drop_succ_cons, List.drop_zero, List.take_zero, List.nil_append, memmoveFwd_eq]
      exact ⟨trivial, trivial⟩
    · have hU : UInt32.size = 4294967296 := rfl
      have hRemNe : UInt32.ofNat (cnt - k) ≠ 0 := by
        intro h0
        have := congrArg UInt32.toNat h0
        rw [UInt32.toNat_ofNat_of_lt' (by omega), show (0 : UInt32).toNat = 0 from rfl] at this
        omega
      rw [ite_eq_right (by simp [hRemNe])]
      rw [Wasm.wp_nil]; dsimp only
      have hDstK : (dst + UInt32.ofNat k).toNat = dst.toNat + k := by
        rw [UInt32.toNat_add, UInt32.toNat_ofNat_of_lt' (by omega), Nat.mod_eq_of_lt (by omega)]
      have hSrcK : (src + UInt32.ofNat k).toNat = src.toNat + k := by
        rw [UInt32.toNat_add, UInt32.toNat_ofNat_of_lt' (by omega), Nat.mod_eq_of_lt (by omega)]
      have hInSrc : ¬ ((src + UInt32.ofNat k).toNat + (0 : UInt32).toNat + 1 >
          (memmoveFwd b.mem dst src k).pages * 65536) := by
        rw [memmoveFwd_pages, hSrcK]; unfold wasmPageBytes at hSrcFit; simp; omega
      have hInDst : ¬ ((dst + UInt32.ofNat k).toNat + (0 : UInt32).toNat + 1 >
          (memmoveFwd b.mem dst src k).pages * 65536) := by
        rw [memmoveFwd_pages, hDstK]; unfold wasmPageBytes at hDstFit; simp; omega
      have hByteRt : ∀ x : UInt8, x.toUInt32.toUInt8 = x := fun x => by
        apply UInt8.toNat_inj.mp; simp
      have hNextDst : (1 : UInt32) + (dst + UInt32.ofNat k) = dst + UInt32.ofNat (k + 1) := by
        apply UInt32.toNat_inj.mp
        rw [UInt32.toNat_add, hDstK, UInt32.toNat_add, UInt32.toNat_ofNat_of_lt' (by omega),
          show (1 : UInt32).toNat = 1 by decide]
        by_cases hEnd : dst.toNat + (k + 1) = UInt32.size
        · rw [show 1 + (dst.toNat + k) = UInt32.size by omega, hEnd, Nat.mod_self]
        · rw [Nat.mod_eq_of_lt (by omega), Nat.mod_eq_of_lt (by omega)]; omega
      have hNextSrc : (1 : UInt32) + (src + UInt32.ofNat k) = src + UInt32.ofNat (k + 1) := by
        apply UInt32.toNat_inj.mp
        rw [UInt32.toNat_add, hSrcK, UInt32.toNat_add, UInt32.toNat_ofNat_of_lt' (by omega),
          show (1 : UInt32).toNat = 1 by decide]
        by_cases hEnd : src.toNat + (k + 1) = UInt32.size
        · rw [show 1 + (src.toNat + k) = UInt32.size by omega, hEnd, Nat.mod_self]
        · rw [Nat.mod_eq_of_lt (by omega), Nat.mod_eq_of_lt (by omega)]; omega
      have hNextRem : UInt32.ofNat (cnt - k) - 1 = UInt32.ofNat (cnt - (k + 1)) := by
        apply UInt32.toNat_inj.mp
        rw [UInt32.toNat_sub, UInt32.toNat_ofNat_of_lt' (by omega),
          UInt32.toNat_ofNat_of_lt' (by omega), show (1 : UInt32).toNat = 1 by decide]
        omega
      have hStep := memmoveFwd_step b.mem (cnt := cnt) (k := k) hLe (by omega) hDstU32 hSrcU32
      simp only [List.take_zero, List.drop_zero, List.nil_append,
        Wasm.wp_localGet_cons, Wasm.Locals.get, Wasm.wp_load8U_cons, ite_eq_right hInSrc,
        Wasm.wp_store8_cons, ite_eq_right hInDst, UInt32.add_zero, hByteRt,
        Wasm.wp_const_cons, Wasm.wp_add_cons, Wasm.wp_sub_cons, Wasm.wp_localSet_cons,
        Wasm.Locals.set?, Wasm.wp_br_cons, List.length_cons, List.length_nil,
        show 0 < 3 by decide, show 1 < 3 by decide, show 2 < 3 by decide, ↓reduceIte,
        List.getElem?_cons_zero, List.getElem?_cons_succ, List.set_cons_zero, List.set_cons_succ,
        hNextDst, hNextSrc, hNextRem, hStep]
      refine ⟨⟨k + 1, by omega, rfl, rfl⟩, ?_⟩
      dsimp only [μ]
      rw [UInt32.toNat_ofNat_of_lt' (by omega), UInt32.toNat_ofNat_of_lt' (by omega)]
      omega

/-! ### `releaseConsumedTrusted` Wasm execution (all 4 ownership regimes) -/

private theorem releaseConsumedTrusted_body {sm : Fir.Wasm.Module} {gf : Wasm.Function}
    {recIdx : Nat}
    (hRecCall : FirTalos.callIndex? sm (.declaration ResidentAllocator.recycleName) = some recIdx)
    (hAdapt : FirTalos.function sm releaseConsumedTrusted = .ok gf) :
    gf.body = [
      .localGet 0, .const 0, .add, .localSet 1,
      .localGet 1, .load32 (UInt32.ofNat headerFlagsOffset), .localSet 2,
      .localGet 2, .const persistentFlag, .and, .const persistentFlag, .eq,
      .iff 0 0 [.ret] [],
      .localGet 1, .load32 (UInt32.ofNat headerRefCountOffset), .localSet 3,
      .localGet 3, .const 0, .eq, .iff 0 0 [.unreachable] [],
      .const 1, .localGet 3, .ltU,
      .iff 0 0
        [.const stickyRefCountThresholdU32, .localGet 3, .ltU,
          .iff 0 0 [.ret]
            [.localGet 1, .localGet 3, .const 1, .sub,
             .store32 (UInt32.ofNat headerRefCountOffset), .ret]]
        [],
      .localGet 1, .const ObjectKind.freed.code, .store32 (UInt32.ofNat headerKindOffset),
      .localGet 1, .const 0, .store32 (UInt32.ofNat headerFlagsOffset),
      .localGet 1, .const 0, .store32 (UInt32.ofNat headerRefCountOffset),
      .localGet 1, .const 0, .store32 (UInt32.ofNat headerAux0Offset),
      .localGet 1, .const 0, .store32 (UInt32.ofNat headerAux1Offset),
      .localGet 1, .const 0, .store32 (UInt32.ofNat headerAux2Offset),
      .localGet 1, .const 0, .store32 (UInt32.ofNat headerAux3Offset),
      .localGet 1, .call recIdx, .ret] ++
      FirTalos.functionTerminal sm releaseConsumedTrusted :=
  adapted_body_of_map [(ResidentAllocator.recycleName, recIdx)] hAdapt (by simp [hRecCall]) rfl

/-- Persistent `ByteArray`: `releaseConsumedTrusted` returns immediately with store unchanged. -/
theorem releaseConsumed_persistent_runs {sm : Fir.Wasm.Module} {n : Wasm.Module}
    {idx recIdx : Nat} {gf : Wasm.Function} {b : Wasm.Store Unit} {addr flags : UInt32}
    {tail : List Wasm.Value}
    (hClosed : n.imports = [])
    (hRecCall : FirTalos.callIndex? sm (.declaration ResidentAllocator.recycleName) = some recIdx)
    (hAdapt : FirTalos.function sm releaseConsumedTrusted = .ok gf)
    (hFound : n.funcs[idx]? = some gf)
    (hInFlags : addr.toNat + headerFlagsOffset + 4 ≤ b.mem.pages * wasmPageBytes)
    (hFlags : b.mem.read32 (addr + UInt32.ofNat headerFlagsOffset) = flags)
    (hPers : persistentFlag &&& flags = persistentFlag) :
    Wasm.TerminatesWith {} n idx b (.i32 addr :: tail)
      (fun b' out => b' = b ∧ out = tail) := by
  have hSig := FirTalos.Correctness.function_preserves_signature hAdapt
  have hNP : gf.numParams = 1 := by
    simp [Wasm.Function.numParams, hSig.1, releaseConsumedTrusted, releaseConsumedFunctionFor]
  have hNR : gf.results.length = 0 := by
    simp [hSig.2.2, releaseConsumedTrusted, releaseConsumedFunctionFor]
  have hLoc : gf.locals = [.i32, .i32, .i32] := by
    simp [hSig.2.1, releaseConsumedTrusted, releaseConsumedFunctionFor,
      FirTalos.abiKind, FirTalos.valueType, AbiKind.valueType]
  refine terminatesWith_of_wp_closed hClosed hFound ?_
  rw [releaseConsumedTrusted_body hRecCall hAdapt]
  have hInitEq : gf.toLocals ((.i32 addr :: tail).take gf.numParams).reverse =
      { params := [.i32 addr], locals := [.i32 0, .i32 0, .i32 0], values := [] } := by
    simp [Wasm.Function.toLocals, hNP, hLoc, Wasm.ValueType.zero]
  rw [hInitEq]
  have hBound : ¬ (addr.toNat + (UInt32.ofNat headerFlagsOffset).toNat + 4 > b.mem.pages * 65536) := by
    unfold wasmPageBytes headerFlagsOffset at *; simp; omega
  simp only [List.cons_append, Wasm.wp_localGet_cons, Wasm.Locals.get, Wasm.wp_const_cons,
    Wasm.wp_add_cons, UInt32.zero_add, Wasm.wp_localSet_cons, Wasm.Locals.set?,
    Wasm.wp_load32_cons, ite_eq_right hBound, hFlags, Wasm.wp_and_cons, hPers, Wasm.wp_eq_cons,
    List.length_cons, List.length_nil, show 0 < 1 by decide, show ¬ (1 < 1) by decide,
    show ¬ (2 < 1) by decide, show 1 < 1 + 3 by decide, show 2 < 1 + 3 by decide, ↓reduceIte,
    List.getElem?_cons_zero, List.getElem?_cons_succ, List.set_cons_zero, List.set_cons_succ,
    Nat.sub_self, show 2 - 1 = 1 by decide]
  apply Wasm.wp_iff_cons rfl
  rw [ite_eq_left (by decide)]
  simp only [Wasm.wp_ret_cons, FunctionBodyPost, hNP, hNR, List.drop_succ_cons, List.drop_zero,
    List.take_zero, List.nil_append]
  exact ⟨trivial, trivial⟩

/-- Sticky `ByteArray` (`rc > stickyRefCountThresholdU32`): `releaseConsumedTrusted` leaves
store unchanged. -/
theorem releaseConsumed_sticky_runs {sm : Fir.Wasm.Module} {n : Wasm.Module}
    {idx recIdx : Nat} {gf : Wasm.Function} {b : Wasm.Store Unit} {addr flags rc : UInt32}
    {tail : List Wasm.Value}
    (hClosed : n.imports = [])
    (hRecCall : FirTalos.callIndex? sm (.declaration ResidentAllocator.recycleName) = some recIdx)
    (hAdapt : FirTalos.function sm releaseConsumedTrusted = .ok gf)
    (hFound : n.funcs[idx]? = some gf)
    (hInHdr : addr.toNat + headerBytes ≤ b.mem.pages * wasmPageBytes)
    (hFlags : b.mem.read32 (addr + UInt32.ofNat headerFlagsOffset) = flags)
    (hNotPers : persistentFlag &&& flags ≠ persistentFlag)
    (hRc : b.mem.read32 (addr + UInt32.ofNat headerRefCountOffset) = rc)
    (hSticky : stickyRefCountThresholdU32.toNat < rc.toNat) :
    Wasm.TerminatesWith {} n idx b (.i32 addr :: tail)
      (fun b' out => b' = b ∧ out = tail) := by
  have hSig := FirTalos.Correctness.function_preserves_signature hAdapt
  have hNP : gf.numParams = 1 := by
    simp [Wasm.Function.numParams, hSig.1, releaseConsumedTrusted, releaseConsumedFunctionFor]
  have hNR : gf.results.length = 0 := by
    simp [hSig.2.2, releaseConsumedTrusted, releaseConsumedFunctionFor]
  have hLoc : gf.locals = [.i32, .i32, .i32] := by
    simp [hSig.2.1, releaseConsumedTrusted, releaseConsumedFunctionFor,
      FirTalos.abiKind, FirTalos.valueType, AbiKind.valueType]
  refine terminatesWith_of_wp_closed hClosed hFound ?_
  rw [releaseConsumedTrusted_body hRecCall hAdapt]
  have hInitEq : gf.toLocals ((.i32 addr :: tail).take gf.numParams).reverse =
      { params := [.i32 addr], locals := [.i32 0, .i32 0, .i32 0], values := [] } := by
    simp [Wasm.Function.toLocals, hNP, hLoc, Wasm.ValueType.zero]
  rw [hInitEq]
  have hB : headerBytes = 32 := rfl
  have hBoundF : ¬ (addr.toNat + (UInt32.ofNat headerFlagsOffset).toNat + 4 > b.mem.pages * 65536) := by
    unfold wasmPageBytes headerFlagsOffset at *; simp; omega
  have hBoundR : ¬ (addr.toNat + (UInt32.ofNat headerRefCountOffset).toNat + 4 > b.mem.pages * 65536) := by
    unfold wasmPageBytes headerRefCountOffset at *; simp; omega
  have hRcNe0 : rc ≠ 0 := by
    intro h0; subst h0; have : stickyRefCountThresholdU32.toNat = 0x7fffffff := by decide
    have : (0 : UInt32).toNat = 0 := rfl; omega
  have hRcGt1 : (1 : UInt32) < rc := by
    change (1 : UInt32).toNat < rc.toNat
    have : stickyRefCountThresholdU32.toNat = 0x7fffffff := by decide
    have : (1 : UInt32).toNat = 1 := rfl; omega
  simp only [List.cons_append, Wasm.wp_localGet_cons, Wasm.Locals.get, Wasm.wp_const_cons,
    Wasm.wp_add_cons, UInt32.zero_add, Wasm.wp_localSet_cons, Wasm.Locals.set?,
    Wasm.wp_load32_cons, ite_eq_right hBoundF, hFlags, Wasm.wp_and_cons, Wasm.wp_eq_cons,
    List.length_cons, List.length_nil, show 0 < 1 by decide, show ¬ (1 < 1) by decide,
    show ¬ (2 < 1) by decide, show 1 < 1 + 3 by decide,
    show 2 < 1 + 3 by decide, ↓reduceIte,
    List.getElem?_cons_zero, List.getElem?_cons_succ, List.set_cons_zero, List.set_cons_succ,
    Nat.sub_self, show 2 - 1 = 1 by decide]
  apply Wasm.wp_iff_cons rfl
  rw [ite_eq_right (by simp [hNotPers])]
  rw [Wasm.wp_nil]; dsimp only
  simp only [List.take_zero, List.drop_zero, List.nil_append,
    Wasm.wp_localGet_cons, Wasm.Locals.get, Wasm.wp_load32_cons, ite_eq_right hBoundR, hRc,
    Wasm.wp_localSet_cons, Wasm.Locals.set?, Wasm.wp_const_cons, Wasm.wp_eq_cons,
    List.length_cons, List.length_nil, show ¬ (1 < 1) by decide, show ¬ (3 < 1) by decide,
    show 1 < 1 + 3 by decide, show 3 < 1 + 3 by decide, ↓reduceIte, List.getElem?_cons_zero, List.getElem?_cons_succ,
    List.set_cons_zero, List.set_cons_succ, Nat.sub_self, show 3 - 1 = 2 by decide]
  apply Wasm.wp_iff_cons rfl
  rw [ite_eq_right (by simp [hRcNe0])]
  rw [Wasm.wp_nil]; dsimp only
  simp only [List.take_zero, List.drop_zero, List.nil_append,
    Wasm.wp_const_cons, Wasm.wp_localGet_cons, Wasm.Locals.get, Wasm.wp_ltU_cons,
    List.length_cons, List.length_nil, show ¬ (3 < 1) by decide, ↓reduceIte,
    List.getElem?_cons_zero, List.getElem?_cons_succ, show 3 - 1 = 2 by decide]
  apply Wasm.wp_iff_cons rfl
  rw [ite_eq_left (by simp [hRcGt1])]
  simp only [Wasm.wp_const_cons, Wasm.wp_localGet_cons, Wasm.Locals.get,
    Wasm.wp_ltU_cons, List.length_cons, List.length_nil, show ¬ (3 < 1) by decide, ↓reduceIte,
    List.getElem?_cons_zero, List.getElem?_cons_succ, show 3 - 1 = 2 by decide]
  apply Wasm.wp_iff_cons rfl
  have hStLt : stickyRefCountThresholdU32 < rc := hSticky
  rw [ite_eq_left (by simp [hStLt])]
  simp only [Wasm.wp_ret_cons, FunctionBodyPost, hNP, hNR, List.drop_succ_cons, List.drop_zero,
    List.take_zero, List.nil_append]
  exact ⟨trivial, trivial⟩

/-- Shared `ByteArray` (`1 < rc ≤ stickyRefCountThresholdU32`): `releaseConsumedTrusted`
decrements `rc` in place at `addr + headerRefCountOffset` and leaves all other bytes unchanged. -/
theorem releaseConsumed_shared_runs {sm : Fir.Wasm.Module} {n : Wasm.Module}
    {idx recIdx : Nat} {gf : Wasm.Function} {b : Wasm.Store Unit} {addr flags rc : UInt32}
    {tail : List Wasm.Value}
    (hClosed : n.imports = [])
    (hRecCall : FirTalos.callIndex? sm (.declaration ResidentAllocator.recycleName) = some recIdx)
    (hAdapt : FirTalos.function sm releaseConsumedTrusted = .ok gf)
    (hFound : n.funcs[idx]? = some gf)
    (hInHdr : addr.toNat + headerBytes ≤ b.mem.pages * wasmPageBytes)
    (hFlags : b.mem.read32 (addr + UInt32.ofNat headerFlagsOffset) = flags)
    (hNotPers : persistentFlag &&& flags ≠ persistentFlag)
    (hRc : b.mem.read32 (addr + UInt32.ofNat headerRefCountOffset) = rc)
    (hGt1 : 1 < rc.toNat)
    (hNotSticky : rc.toNat ≤ stickyRefCountThresholdU32.toNat) :
    Wasm.TerminatesWith {} n idx b (.i32 addr :: tail)
      (fun b' out =>
        b' = { b with mem := b.mem.write32 (addr + UInt32.ofNat headerRefCountOffset) (rc - 1) } ∧
        out = tail) := by
  have hSig := FirTalos.Correctness.function_preserves_signature hAdapt
  have hNP : gf.numParams = 1 := by
    simp [Wasm.Function.numParams, hSig.1, releaseConsumedTrusted, releaseConsumedFunctionFor]
  have hNR : gf.results.length = 0 := by
    simp [hSig.2.2, releaseConsumedTrusted, releaseConsumedFunctionFor]
  have hLoc : gf.locals = [.i32, .i32, .i32] := by
    simp [hSig.2.1, releaseConsumedTrusted, releaseConsumedFunctionFor,
      FirTalos.abiKind, FirTalos.valueType, AbiKind.valueType]
  refine terminatesWith_of_wp_closed hClosed hFound ?_
  rw [releaseConsumedTrusted_body hRecCall hAdapt]
  have hInitEq : gf.toLocals ((.i32 addr :: tail).take gf.numParams).reverse =
      { params := [.i32 addr], locals := [.i32 0, .i32 0, .i32 0], values := [] } := by
    simp [Wasm.Function.toLocals, hNP, hLoc, Wasm.ValueType.zero]
  rw [hInitEq]
  have hB : headerBytes = 32 := rfl
  have hBoundF : ¬ (addr.toNat + (UInt32.ofNat headerFlagsOffset).toNat + 4 > b.mem.pages * 65536) := by
    unfold wasmPageBytes headerFlagsOffset at *; simp; omega
  have hBoundR : ¬ (addr.toNat + (UInt32.ofNat headerRefCountOffset).toNat + 4 > b.mem.pages * 65536) := by
    unfold wasmPageBytes headerRefCountOffset at *; simp; omega
  have hRcNe0 : rc ≠ 0 := by
    intro h0; subst h0; have : (0 : UInt32).toNat = 0 := rfl; omega
  have hRcGt1 : (1 : UInt32) < rc := hGt1
  have hNotSt : ¬ (stickyRefCountThresholdU32 < rc) := by
    change ¬ (stickyRefCountThresholdU32.toNat < rc.toNat); omega
  simp only [List.cons_append, Wasm.wp_localGet_cons, Wasm.Locals.get, Wasm.wp_const_cons,
    Wasm.wp_add_cons, UInt32.zero_add, Wasm.wp_localSet_cons, Wasm.Locals.set?,
    Wasm.wp_load32_cons, ite_eq_right hBoundF, hFlags, Wasm.wp_and_cons, Wasm.wp_eq_cons,
    List.length_cons, List.length_nil, show 0 < 1 by decide, show ¬ (1 < 1) by decide,
    show ¬ (2 < 1) by decide, show 1 < 1 + 3 by decide,
    show 2 < 1 + 3 by decide, ↓reduceIte,
    List.getElem?_cons_zero, List.getElem?_cons_succ, List.set_cons_zero, List.set_cons_succ,
    Nat.sub_self, show 2 - 1 = 1 by decide]
  apply Wasm.wp_iff_cons rfl
  rw [ite_eq_right (by simp [hNotPers])]
  rw [Wasm.wp_nil]; dsimp only
  simp only [List.take_zero, List.drop_zero, List.nil_append,
    Wasm.wp_localGet_cons, Wasm.Locals.get, Wasm.wp_load32_cons, ite_eq_right hBoundR, hRc,
    Wasm.wp_localSet_cons, Wasm.Locals.set?, Wasm.wp_const_cons, Wasm.wp_eq_cons,
    List.length_cons, List.length_nil, show ¬ (1 < 1) by decide, show ¬ (3 < 1) by decide,
    show 1 < 1 + 3 by decide, show 3 < 1 + 3 by decide, ↓reduceIte, List.getElem?_cons_zero, List.getElem?_cons_succ,
    List.set_cons_zero, List.set_cons_succ, Nat.sub_self, show 3 - 1 = 2 by decide]
  apply Wasm.wp_iff_cons rfl
  rw [ite_eq_right (by simp [hRcNe0])]
  rw [Wasm.wp_nil]; dsimp only
  simp only [List.take_zero, List.drop_zero, List.nil_append,
    Wasm.wp_const_cons, Wasm.wp_localGet_cons, Wasm.Locals.get, Wasm.wp_ltU_cons,
    List.length_cons, List.length_nil, show ¬ (3 < 1) by decide, ↓reduceIte,
    List.getElem?_cons_zero, List.getElem?_cons_succ, show 3 - 1 = 2 by decide]
  apply Wasm.wp_iff_cons rfl
  rw [ite_eq_left (by simp [hRcGt1])]
  simp only [Wasm.wp_const_cons, Wasm.wp_localGet_cons, Wasm.Locals.get,
    Wasm.wp_ltU_cons, List.length_cons, List.length_nil, show ¬ (3 < 1) by decide, ↓reduceIte,
    List.getElem?_cons_zero, List.getElem?_cons_succ, show 3 - 1 = 2 by decide]
  apply Wasm.wp_iff_cons rfl
  rw [ite_eq_right (by simp [hNotSt])]
  simp only [Wasm.wp_localGet_cons, Wasm.Locals.get, Wasm.wp_const_cons,
    Wasm.wp_sub_cons, Wasm.wp_store32_cons, ite_eq_right hBoundR, Wasm.wp_ret_cons,
    List.length_cons, List.length_nil, show ¬ (1 < 1) by decide, show ¬ (3 < 1) by decide,
    show 1 < 1 + 3 by decide, show 3 < 1 + 3 by decide,
    ↓reduceIte, List.getElem?_cons_zero, List.getElem?_cons_succ, Nat.sub_self,
    show 3 - 1 = 2 by decide, FunctionBodyPost, hNP, hNR, List.drop_succ_cons, List.drop_zero,
    List.take_zero, List.nil_append]
  exact ⟨trivial, trivial⟩

/-- Unique `ByteArray` (`rc == 1`): `releaseConsumedTrusted` zeroes all non-allocation header
words (`writeFreedHeader32`) and invokes `ResidentAllocator.recycleName(addr)`. -/
theorem releaseConsumed_unique_runs {sm : Fir.Wasm.Module} {n : Wasm.Module}
    {idx recIdx : Nat} {gf : Wasm.Function} {b b1 : Wasm.Store Unit} {addr flags : UInt32}
    {tail : List Wasm.Value}
    (hClosed : n.imports = [])
    (hRecCall : FirTalos.callIndex? sm (.declaration ResidentAllocator.recycleName) = some recIdx)
    (hAdapt : FirTalos.function sm releaseConsumedTrusted = .ok gf)
    (hFound : n.funcs[idx]? = some gf)
    (hInHdr : addr.toNat + headerBytes ≤ b.mem.pages * wasmPageBytes)
    (hFlags : b.mem.read32 (addr + UInt32.ofNat headerFlagsOffset) = flags)
    (hNotPers : persistentFlag &&& flags ≠ persistentFlag)
    (hRc : b.mem.read32 (addr + UInt32.ofNat headerRefCountOffset) = 1)
    (hRecRun : Wasm.TerminatesWith {} n recIdx { b with mem := writeFreedHeader32 b.mem addr }
      [.i32 addr] (fun st' vs => st' = b1 ∧ vs = [])) :
    Wasm.TerminatesWith {} n idx b (.i32 addr :: tail)
      (fun b' out => b' = b1 ∧ out = tail) := by
  have hSig := FirTalos.Correctness.function_preserves_signature hAdapt
  have hNP : gf.numParams = 1 := by
    simp [Wasm.Function.numParams, hSig.1, releaseConsumedTrusted, releaseConsumedFunctionFor]
  have hNR : gf.results.length = 0 := by
    simp [hSig.2.2, releaseConsumedTrusted, releaseConsumedFunctionFor]
  have hLoc : gf.locals = [.i32, .i32, .i32] := by
    simp [hSig.2.1, releaseConsumedTrusted, releaseConsumedFunctionFor,
      FirTalos.abiKind, FirTalos.valueType, AbiKind.valueType]
  refine terminatesWith_of_wp_closed hClosed hFound ?_
  rw [releaseConsumedTrusted_body hRecCall hAdapt]
  have hInitEq : gf.toLocals ((.i32 addr :: tail).take gf.numParams).reverse =
      { params := [.i32 addr], locals := [.i32 0, .i32 0, .i32 0], values := [] } := by
    simp [Wasm.Function.toLocals, hNP, hLoc, Wasm.ValueType.zero]
  rw [hInitEq]
  have hB : headerBytes = 32 := rfl
  have hIn : ∀ off : Nat, off + 4 ≤ 32 →
      ¬ (addr.toNat + (UInt32.ofNat off).toNat + 4 > b.mem.pages * 65536) := fun off ho => by
    have hOff : (UInt32.ofNat off).toNat = off := UInt32.toNat_ofNat_of_lt' (by unfold UInt32.size; omega)
    rw [hOff]; unfold wasmPageBytes at hInHdr; omega
  have hB0 := hIn headerKindOffset (by decide)
  have hB4 := hIn headerFlagsOffset (by decide)
  have hB8 := hIn headerRefCountOffset (by decide)
  have hB16 := hIn headerAux0Offset (by decide)
  have hB20 := hIn headerAux1Offset (by decide)
  have hB24 := hIn headerAux2Offset (by decide)
  have hB28 := hIn headerAux3Offset (by decide)
  simp only [List.cons_append, Wasm.wp_localGet_cons, Wasm.Locals.get, Wasm.wp_const_cons,
    Wasm.wp_add_cons, UInt32.zero_add, Wasm.wp_localSet_cons, Wasm.Locals.set?,
    Wasm.wp_load32_cons, ite_eq_right hB4, hFlags, Wasm.wp_and_cons, Wasm.wp_eq_cons,
    List.length_cons, List.length_nil, show 0 < 1 by decide, show ¬ (1 < 1) by decide,
    show ¬ (2 < 1) by decide, show 1 < 1 + 3 by decide,
    show 2 < 1 + 3 by decide, ↓reduceIte,
    List.getElem?_cons_zero, List.getElem?_cons_succ, List.set_cons_zero, List.set_cons_succ,
    Nat.sub_self, show 2 - 1 = 1 by decide]
  apply Wasm.wp_iff_cons rfl
  rw [ite_eq_right (by simp [hNotPers])]
  rw [Wasm.wp_nil]; dsimp only
  simp only [List.take_zero, List.drop_zero, List.nil_append,
    Wasm.wp_localGet_cons, Wasm.Locals.get, Wasm.wp_load32_cons, ite_eq_right hB8, hRc,
    Wasm.wp_localSet_cons, Wasm.Locals.set?, Wasm.wp_const_cons, Wasm.wp_eq_cons,
    List.length_cons, List.length_nil, show ¬ (1 < 1) by decide, show ¬ (3 < 1) by decide,
    show 1 < 1 + 3 by decide, show 3 < 1 + 3 by decide, ↓reduceIte, List.getElem?_cons_zero, List.getElem?_cons_succ,
    List.set_cons_zero, List.set_cons_succ, Nat.sub_self, show 3 - 1 = 2 by decide]
  apply Wasm.wp_iff_cons rfl
  rw [ite_eq_right (by decide)]
  rw [Wasm.wp_nil]; dsimp only
  simp only [List.take_zero, List.drop_zero, List.nil_append,
    Wasm.wp_const_cons, Wasm.wp_localGet_cons, Wasm.Locals.get, Wasm.wp_ltU_cons,
    List.length_cons, List.length_nil, show ¬ (3 < 1) by decide, ↓reduceIte,
    List.getElem?_cons_zero, List.getElem?_cons_succ, show 3 - 1 = 2 by decide]
  apply Wasm.wp_iff_cons rfl
  rw [ite_eq_right (by decide)]
  rw [Wasm.wp_nil]; dsimp only
  have hWrPages : ∀ (mem : Wasm.Mem) (a v : UInt32), (mem.write32 a v).pages = mem.pages :=
    fun _ _ _ => rfl
  simp only [List.take_zero, List.drop_zero, List.nil_append,
    Wasm.wp_localGet_cons, Wasm.Locals.get, Wasm.wp_const_cons, Wasm.wp_store32_cons,
    List.length_cons, List.length_nil, show ¬ (1 < 1) by decide, show 1 < 1 + 3 by decide,
    ↓reduceIte, List.getElem?_cons_zero, Nat.sub_self, hWrPages,
    ite_eq_right hB0, ite_eq_right hB4, ite_eq_right hB8, ite_eq_right hB16,
    ite_eq_right hB20, ite_eq_right hB24, ite_eq_right hB28]
  change Wasm.wp n (.call recIdx :: .ret :: _) _
    { b with mem := writeFreedHeader32 b.mem addr }
    { params := [.i32 addr], locals := [.i32 addr, .i32 flags, .i32 1], values := [.i32 addr] } {}
  refine Wasm.wp_call_tw hRecRun ?_
  rintro b' vs ⟨rfl, rfl⟩
  simp only [Wasm.wp_ret_cons, FunctionBodyPost, hNP, hNR, List.drop_succ_cons, List.drop_zero,
    List.take_zero, List.nil_append]
  exact ⟨trivial, trivial⟩

/-! ### `decodeSaturatingNatural32` — unified Wasm `wp` theorem for ALL canonical `Nat`s -/

/-- Adapted Talos program for `ResidentByteArray.decodeSaturatingNatural32` with value local
index `vIdx` and destination local index `dIdx`. -/
def decodeSatNat32Prog (vIdx dIdx : Nat) : Wasm.Program := [
  .localGet vIdx, .const 1, .and,
  .iff 0 0
    [.localGet vIdx, .const 1, .shrU, .localSet dIdx]
    [.localGet vIdx, .const (UInt32.ofNat heapBase), .ltU, .iff 0 0 [.unreachable] [],
     .localGet vIdx, .const (UInt32.ofNat (target.heapAlignment - 1)), .and, .iff 0 0 [.unreachable] [],
     .localGet vIdx, .load32 (UInt32.ofNat headerFlagsOffset), .const liveFlag, .eq,
     .iff 0 0
       [.localGet vIdx, .load32 (UInt32.ofNat headerRefCountOffset), .const 0, .eq,
        .iff 0 0 [.unreachable] []]
       [.localGet vIdx, .load32 (UInt32.ofNat headerFlagsOffset),
        .const (persistentFlag + liveFlag), .eq, .const 0, .eq, .iff 0 0 [.unreachable] [],
        .localGet vIdx, .load32 (UInt32.ofNat headerRefCountOffset), .iff 0 0 [.unreachable] []],
     .localGet vIdx, .load32 (UInt32.ofNat headerKindOffset),
     .const ObjectKind.natural.code, .eq, .const 0, .eq, .iff 0 0 [.unreachable] [],
     .localGet vIdx, .load32 (UInt32.ofNat headerAux0Offset),
     .const bigNaturalMarker, .eq, .const 0, .eq, .iff 0 0 [.unreachable] [],
     .localGet vIdx, .load32 (UInt32.ofNat headerAux3Offset), .iff 0 0 [.unreachable] [],
     .localGet vIdx, .load32 (UInt32.ofNat headerAux1Offset), .const 0, .eq, .iff 0 0 [.unreachable] [],
     .localGet vIdx, .load32 (UInt32.ofNat headerAux1Offset), .const 1, .eq,
     .iff 0 0
       [.localGet vIdx, .load32 (UInt32.ofNat headerAllocationBytesOffset),
        .const (UInt32.ofNat (headerBytes + naturalLimbBytes)), .eq, .const 0, .eq,
        .iff 0 0 [.unreachable] [],
        .localGet vIdx, .load32 (UInt32.ofNat (headerBytes + 4)), .const 0, .eq,
        .iff 0 0
          [.const (UInt32.ofNat maxImmediatePayload),
           .localGet vIdx, .load32 (UInt32.ofNat headerBytes), .ltU, .const 0, .eq,
           .iff 0 0 [.unreachable] [],
           .localGet vIdx, .load32 (UInt32.ofNat headerBytes), .localSet dIdx]
          [.const 0xffffffff, .localSet dIdx]]
       [.const 0xffffffff, .localSet dIdx]]]

/-- Canonical `Nat` value witness in linear memory (matching `ResidentByteArray.decodeSaturatingNatural32`
for all 4 regimes: tagged `< 2^31`, 1-limb `[2^31, 2^32)`, 1-limb `[2^32, 2^64)`, and
multi-limb `≥ 2^64`). -/
inductive CanonicalSatNat (mem : Wasm.Mem) : UInt32 → Nat → Prop where
  | tagged {val : UInt32} {n : Nat}
      (hLt : n ≤ maxImmediatePayload)
      (hVal : val = UInt32.ofNat (2 * n + 1)) :
      CanonicalSatNat mem val n
  | heap1 {addr : UInt32} {n : Nat} {flags rc : UInt32}
      (hBase : heapBase ≤ addr.toNat)
      (hAlign : addr.toNat % target.heapAlignment = 0)
      (hIn : addr.toNat + headerBytes + naturalLimbBytes ≤ mem.pages * wasmPageBytes)
      (hFlags : mem.read32 (addr + UInt32.ofNat headerFlagsOffset) = flags)
      (hRc : mem.read32 (addr + UInt32.ofNat headerRefCountOffset) = rc)
      (hLive : (flags = liveFlag ∧ rc ≠ 0) ∨ (flags = persistentFlag + liveFlag ∧ rc = 0))
      (hKind : mem.read32 (addr + UInt32.ofNat headerKindOffset) = ObjectKind.natural.code)
      (hAux0 : mem.read32 (addr + UInt32.ofNat headerAux0Offset) = bigNaturalMarker)
      (hAux1 : mem.read32 (addr + UInt32.ofNat headerAux1Offset) = 1)
      (hAux3 : mem.read32 (addr + UInt32.ofNat headerAux3Offset) = 0)
      (hAlloc : mem.read32 (addr + UInt32.ofNat headerAllocationBytesOffset) =
        UInt32.ofNat (headerBytes + naturalLimbBytes))
      (hRange : maxImmediatePayload < n ∧ n < 2 ^ 64)
      (hLo : mem.read32 (addr + UInt32.ofNat headerBytes) = UInt32.ofNat (n % UInt32.size))
      (hHi : mem.read32 (addr + UInt32.ofNat (headerBytes + 4)) = UInt32.ofNat (n / UInt32.size)) :
      CanonicalSatNat mem addr n
  | heapMulti {addr : UInt32} {n : Nat} {flags rc limbs : UInt32}
      (hBase : heapBase ≤ addr.toNat)
      (hAlign : addr.toNat % target.heapAlignment = 0)
      (hIn : addr.toNat + headerBytes ≤ mem.pages * wasmPageBytes)
      (hFlags : mem.read32 (addr + UInt32.ofNat headerFlagsOffset) = flags)
      (hRc : mem.read32 (addr + UInt32.ofNat headerRefCountOffset) = rc)
      (hLive : (flags = liveFlag ∧ rc ≠ 0) ∨ (flags = persistentFlag + liveFlag ∧ rc = 0))
      (hKind : mem.read32 (addr + UInt32.ofNat headerKindOffset) = ObjectKind.natural.code)
      (hAux0 : mem.read32 (addr + UInt32.ofNat headerAux0Offset) = bigNaturalMarker)
      (hAux1 : mem.read32 (addr + UInt32.ofNat headerAux1Offset) = limbs)
      (hLimbs : 2 ≤ limbs.toNat)
      (hAux3 : mem.read32 (addr + UInt32.ofNat headerAux3Offset) = 0)
      (hBig : 0xffffffff ≤ n) :
      CanonicalSatNat mem addr n

private theorem wp_requireLiveFlag {nMod : Wasm.Module} {rest : Wasm.Program}
    {Q : Wasm.Assertion Unit} {st : Wasm.Store Unit} {ps ls : List Wasm.Value}
    {vIdx : Nat} {val flags rc : UInt32}
    (hGetV : ∀ vs', ({ params := ps, locals := ls, values := vs' } : Wasm.Locals).get vIdx = some (.i32 val))
    (hB4 : ¬ (val.toNat + (UInt32.ofNat headerFlagsOffset).toNat + 4 > st.mem.pages * 65536))
    (hB8 : ¬ (val.toNat + (UInt32.ofNat headerRefCountOffset).toNat + 4 > st.mem.pages * 65536))
    (hFlags : st.mem.read32 (val + UInt32.ofNat headerFlagsOffset) = flags)
    (hRc : st.mem.read32 (val + UInt32.ofNat headerRefCountOffset) = rc)
    (hLive : (flags = liveFlag ∧ rc ≠ 0) ∨ (flags = persistentFlag + liveFlag ∧ rc = 0))
    (hNext : Wasm.wp nMod rest Q st { params := ps, locals := ls, values := [] } {}) :
    Wasm.wp nMod
      (.localGet vIdx :: .load32 (UInt32.ofNat headerFlagsOffset) :: .const liveFlag :: .eq ::
        .iff 0 0
          [.localGet vIdx, .load32 (UInt32.ofNat headerRefCountOffset), .const 0, .eq,
           .iff 0 0 [.unreachable] []]
          [.localGet vIdx, .load32 (UInt32.ofNat headerFlagsOffset),
           .const (persistentFlag + liveFlag), .eq, .const 0, .eq, .iff 0 0 [.unreachable] [],
           .localGet vIdx, .load32 (UInt32.ofNat headerRefCountOffset), .iff 0 0 [.unreachable] []] ::
        rest)
      Q st { params := ps, locals := ls, values := [] } {} := by
  simp only [Wasm.wp_localGet_cons, hGetV [],
    Wasm.wp_load32_cons, ite_eq_right hB4, hFlags, Wasm.wp_const_cons, Wasm.wp_eq_cons]
  apply Wasm.wp_iff_cons rfl
  rcases hLive with ⟨rfl, hRcNe0⟩ | ⟨rfl, rfl⟩
  · rw [ite_eq_left (by decide)]
    simp only [Wasm.wp_localGet_cons, hGetV [],
      Wasm.wp_load32_cons, ite_eq_right hB8, hRc, Wasm.wp_const_cons, Wasm.wp_eq_cons]
    apply Wasm.wp_iff_cons rfl; rw [ite_eq_right (by simp [hRcNe0])]
    rw [Wasm.wp_nil]; dsimp only
    rw [Wasm.wp_nil]; dsimp only
    simpa only [List.take_zero, List.drop_zero, List.nil_append] using hNext
  · rw [ite_eq_right (by decide)]
    simp only [Wasm.wp_localGet_cons, hGetV [],
      Wasm.wp_load32_cons, ite_eq_right hB4, hFlags, Wasm.wp_const_cons, Wasm.wp_eq_cons]
    apply Wasm.wp_iff_cons rfl; rw [ite_eq_right (by decide)]; rw [Wasm.wp_nil]; dsimp only
    simp only [List.take_zero, List.drop_zero, List.nil_append,
      Wasm.wp_localGet_cons, hGetV [], Wasm.wp_load32_cons, ite_eq_right hB8, hRc]
    apply Wasm.wp_iff_cons rfl; rw [ite_eq_right (by decide)]
    rw [Wasm.wp_nil]; dsimp only
    rw [Wasm.wp_nil]; dsimp only
    simpa only [List.take_zero, List.drop_zero, List.nil_append] using hNext

/-- Unified `Wasm.wp` step for `decodeSatNat32Prog`: for EVERY canonical `Nat` (`tagged`,
1-limb `[2^31, 2^32)`, 1-limb `[2^32, 2^64)`, or multi-limb `≥ 2^64`), executes cleanly with
zero memory writes and stores `UInt32.ofNat (saturateNat32 n)` into local `dIdx`. -/
theorem wp_decodeSatNat32Prog {nMod : Wasm.Module} {rest : Wasm.Program}
    {Q : Wasm.Assertion Unit} {st : Wasm.Store Unit} {loc loc' : Wasm.Locals}
    {vIdx dIdx : Nat} {val : UInt32} {n : Nat}
    (hVal : loc.get vIdx = some (.i32 val))
    (hEmpty : loc.values = [])
    (hNat : CanonicalSatNat st.mem val n)
    (hSet : loc.set? dIdx (.i32 (UInt32.ofNat (saturateNat32 n))) = some loc')
    (hNext : Wasm.wp nMod rest Q st loc' {}) :
    Wasm.wp nMod (decodeSatNat32Prog vIdx dIdx ++ rest) Q st loc {} := by
  cases loc with
  | mk ps ls vs =>
  cases hEmpty
  have hGetV : ∀ vs', ({ params := ps, locals := ls, values := vs' } : Wasm.Locals).get vIdx = some (.i32 val) := by
    intro vs'; simpa [Wasm.Locals.get] using hVal
  have hSetV : ∀ vs', ({ params := ps, locals := ls, values := vs' } : Wasm.Locals).set? dIdx
      (.i32 (UInt32.ofNat (saturateNat32 n))) = some { loc' with values := vs' } := by
    intro vs'
    unfold Wasm.Locals.set? at hSet ⊢
    by_cases h1 : dIdx < ps.length
    · simp only [h1, ↓reduceIte, Option.some.injEq] at hSet ⊢; subst hSet; rfl
    · simp only [h1, ↓reduceIte] at hSet ⊢
      by_cases h2 : dIdx < ps.length + ls.length
      · simp only [h2, ↓reduceIte, Option.some.injEq] at hSet ⊢; subst hSet; rfl
      · simp only [h2, ↓reduceIte] at hSet; cases hSet
  have hLoc'Val : ({ loc' with values := [] } : Wasm.Locals) = loc' := by
    unfold Wasm.Locals.set? at hSet
    split at hSet
    · cases hSet; rfl
    · split at hSet
      · cases hSet; rfl
      · cases hSet
  unfold decodeSatNat32Prog
  simp only [List.cons_append, List.nil_append, Wasm.wp_localGet_cons, hVal,
    Wasm.wp_const_cons, Wasm.wp_and_cons]
  apply Wasm.wp_iff_cons rfl
  cases hNat with
  | tagged hLt hEq =>
    subst hEq
    have hMax : maxImmediatePayload = 2147483647 := rfl
    have hU : UInt32.size = 4294967296 := rfl
    have hAnd1 : (1 : UInt32) &&& UInt32.ofNat (2 * n + 1) = 1 := by
      apply UInt32.toNat_inj.mp
      rw [UInt32.toNat_and, UInt32.toNat_ofNat_of_lt' (by omega),
        show (1 : UInt32).toNat = 1 by decide, Nat.and_comm,
        Nat.and_two_pow_sub_one_eq_mod _ 1]
      omega
    have hShr : UInt32.ofNat (2 * n + 1) >>> ((1 : UInt32) % 32) =
        UInt32.ofNat (saturateNat32 n) := by
      apply UInt32.toNat_inj.mp
      rw [show (1 : UInt32) % 32 = 1 from rfl, UInt32.toNat_shiftRight,
        UInt32.toNat_ofNat_of_lt' (by omega),
        show saturateNat32 n = n by unfold saturateNat32; omega,
        UInt32.toNat_ofNat_of_lt' (by omega)]
      change (2 * n + 1) >>> (1 % 32) = n
      rw [show 1 % 32 = 1 from rfl, Nat.shiftRight_eq_div_pow]; omega
    rw [hAnd1, ite_eq_left (by decide)]
    simp only [Wasm.wp_localGet_cons, hGetV [], Wasm.wp_const_cons, Wasm.wp_shrU_cons, hShr,
      Wasm.wp_localSet_cons, hSetV, Wasm.wp_nil, List.take_zero, List.drop_zero, List.nil_append,
      hLoc'Val]
    exact hNext
  | heap1 hBase hAlign hIn hFlags hRc hLive hKind hAux0 hAux1 hAux3 hAlloc hRange hLo hHi =>
    have hA : target.heapAlignment = 8 := rfl
    rw [hA] at hAlign
    have hAlignBit : (1 : UInt32) &&& val = 0 := by
      apply UInt32.toNat_inj.mp
      rw [UInt32.toNat_and, show (1 : UInt32).toNat = 1 by decide,
        Nat.and_comm, Nat.and_two_pow_sub_one_eq_mod _ 1, show (0 : UInt32).toNat = 0 from rfl]
      omega
    have hAlign7 : UInt32.ofNat (target.heapAlignment - 1) &&& val = 0 := by
      apply UInt32.toNat_inj.mp
      rw [UInt32.toNat_and, UInt32.toNat_ofNat_of_lt' (by unfold UInt32.size; omega),
        Nat.and_comm, show target.heapAlignment - 1 = 2 ^ 3 - 1 by decide,
        Nat.and_two_pow_sub_one_eq_mod _ 3, show (0 : UInt32).toNat = 0 from rfl]
      omega
    have hNotLtBase : ¬ (val < UInt32.ofNat heapBase) := by
      change ¬ (val.toNat < (UInt32.ofNat heapBase).toNat)
      have : (UInt32.ofNat heapBase).toNat = heapBase := by decide
      omega
    have hInOff : ∀ off : Nat, off + 4 ≤ headerBytes + naturalLimbBytes →
        ¬ (val.toNat + (UInt32.ofNat off).toNat + 4 > st.mem.pages * 65536) := fun off ho => by
      have hOff : (UInt32.ofNat off).toNat = off :=
        UInt32.toNat_ofNat_of_lt' (by unfold UInt32.size headerBytes naturalLimbBytes at *; omega)
      rw [hOff]; unfold wasmPageBytes at hIn; omega
    have hB0 := hInOff headerKindOffset (by decide)
    have hB4 := hInOff headerFlagsOffset (by decide)
    have hB8 := hInOff headerRefCountOffset (by decide)
    have hB12 := hInOff headerAllocationBytesOffset (by decide)
    have hB16 := hInOff headerAux0Offset (by decide)
    have hB20 := hInOff headerAux1Offset (by decide)
    have hB28 := hInOff headerAux3Offset (by decide)
    have hB32 := hInOff headerBytes (by decide)
    have hB36 := hInOff (headerBytes + 4) (by decide)
    rw [hAlignBit, ite_eq_right (by decide)]
    simp only [Wasm.wp_localGet_cons, hGetV [], Wasm.wp_const_cons, Wasm.wp_ltU_cons]
    apply Wasm.wp_iff_cons rfl; rw [ite_eq_right (by simp [hNotLtBase])]; rw [Wasm.wp_nil]; dsimp only
    simp only [List.take_zero, List.drop_zero, List.nil_append, Wasm.wp_localGet_cons, hGetV [],
      Wasm.wp_const_cons, Wasm.wp_and_cons, hAlign7]
    apply Wasm.wp_iff_cons rfl; rw [ite_eq_right (by decide)]; rw [Wasm.wp_nil]; dsimp only
    simp only [List.take_zero, List.drop_zero, List.nil_append]
    refine wp_requireLiveFlag hGetV hB4 hB8 hFlags hRc hLive ?_
    simp only [Wasm.wp_localGet_cons, hGetV [],
      Wasm.wp_load32_cons, ite_eq_right hB0, hKind, Wasm.wp_const_cons, Wasm.wp_eq_cons]
    apply Wasm.wp_iff_cons rfl; rw [ite_eq_right (by decide)]; rw [Wasm.wp_nil]; dsimp only
    simp only [List.take_zero, List.drop_zero, List.nil_append, Wasm.wp_localGet_cons, hGetV [],
      Wasm.wp_load32_cons, ite_eq_right hB16, hAux0, Wasm.wp_const_cons, Wasm.wp_eq_cons]
    apply Wasm.wp_iff_cons rfl; rw [ite_eq_right (by decide)]; rw [Wasm.wp_nil]; dsimp only
    simp only [List.take_zero, List.drop_zero, List.nil_append, Wasm.wp_localGet_cons, hGetV [],
      Wasm.wp_load32_cons, ite_eq_right hB28, hAux3]
    apply Wasm.wp_iff_cons rfl; rw [ite_eq_right (by decide)]; rw [Wasm.wp_nil]; dsimp only
    simp only [List.take_zero, List.drop_zero, List.nil_append, Wasm.wp_localGet_cons, hGetV [],
      Wasm.wp_load32_cons, ite_eq_right hB20, hAux1, Wasm.wp_const_cons, Wasm.wp_eq_cons]
    apply Wasm.wp_iff_cons rfl; rw [ite_eq_right (by decide)]; rw [Wasm.wp_nil]; dsimp only
    simp only [List.take_zero, List.drop_zero, List.nil_append, Wasm.wp_localGet_cons, hGetV [],
      Wasm.wp_load32_cons, ite_eq_right hB20, hAux1, Wasm.wp_const_cons, Wasm.wp_eq_cons]
    apply Wasm.wp_iff_cons rfl; rw [ite_eq_left (by decide)]
    simp only [Wasm.wp_localGet_cons, hGetV [],
      Wasm.wp_load32_cons, ite_eq_right hB12, hAlloc, Wasm.wp_const_cons, Wasm.wp_eq_cons]
    apply Wasm.wp_iff_cons rfl; rw [ite_eq_right (by decide)]; rw [Wasm.wp_nil]; dsimp only
    simp only [List.take_zero, List.drop_zero, List.nil_append, Wasm.wp_localGet_cons, hGetV [],
      Wasm.wp_load32_cons, ite_eq_right hB36, hHi, Wasm.wp_const_cons, Wasm.wp_eq_cons]
    apply Wasm.wp_iff_cons rfl
    have hU : UInt32.size = 4294967296 := rfl
    by_cases hLt32 : n < UInt32.size
    · have hDiv0 : n / UInt32.size = 0 := Nat.div_eq_of_lt hLt32
      have hModN : n % UInt32.size = n := Nat.mod_eq_of_lt hLt32
      have hSatN : UInt32.ofNat n = UInt32.ofNat (saturateNat32 n) := by
        congr 1; unfold saturateNat32; omega
      rw [hDiv0, ite_eq_left (by decide)]
      have hGtMax : UInt32.ofNat maxImmediatePayload < UInt32.ofNat n := by
        change (UInt32.ofNat maxImmediatePayload).toNat < (UInt32.ofNat n).toNat
        rw [UInt32.toNat_ofNat_of_lt' (by unfold maxImmediatePayload; omega),
            UInt32.toNat_ofNat_of_lt' hLt32]
        exact hRange.1
      simp only [Wasm.wp_const_cons, Wasm.wp_localGet_cons,
        hGetV [.i32 (UInt32.ofNat maxImmediatePayload)],
        Wasm.wp_load32_cons, ite_eq_right hB32, hLo, hModN, Wasm.wp_ltU_cons, Wasm.wp_eq_cons]
      apply Wasm.wp_iff_cons rfl; rw [ite_eq_right (by simp [hGtMax])]; rw [Wasm.wp_nil]; dsimp only
      simp only [List.take_zero, List.drop_zero, List.nil_append,
        Wasm.wp_localGet_cons, hGetV [], Wasm.wp_load32_cons, ite_eq_right hB32,
        hLo, hModN, Wasm.wp_localSet_cons, hSatN, hSetV, Wasm.wp_nil, hLoc'Val]
      exact hNext
    · have hDivPos : 0 < n / UInt32.size ∧ n / UInt32.size < UInt32.size := by
        rw [hU]; have := hRange.2; omega
      have hDivNe0 : UInt32.ofNat (n / UInt32.size) ≠ 0 := by
        intro h0; have := congrArg UInt32.toNat h0
        rw [UInt32.toNat_ofNat_of_lt' hDivPos.2, show (0 : UInt32).toNat = 0 from rfl] at this
        omega
      have hSatMax : saturateNat32 n = 0xffffffff := by unfold saturateNat32; omega
      rw [ite_eq_right (by simp [hDivNe0])]
      simp only [Wasm.wp_const_cons, Wasm.wp_localSet_cons]
      rw [show (0xffffffff : UInt32) = UInt32.ofNat (saturateNat32 n) by rw [hSatMax]; rfl, hSetV]
      simp only [Wasm.wp_nil, List.take_zero, List.drop_zero, List.nil_append, hLoc'Val]
      exact hNext
  | heapMulti hBase hAlign hIn hFlags hRc hLive hKind hAux0 hAux1 hLimbs hAux3 hBig =>
    have hA : target.heapAlignment = 8 := rfl
    rw [hA] at hAlign
    have hAlignBit : (1 : UInt32) &&& val = 0 := by
      apply UInt32.toNat_inj.mp
      rw [UInt32.toNat_and, show (1 : UInt32).toNat = 1 by decide,
        Nat.and_comm, Nat.and_two_pow_sub_one_eq_mod _ 1, show (0 : UInt32).toNat = 0 from rfl]
      omega
    have hAlign7 : UInt32.ofNat (target.heapAlignment - 1) &&& val = 0 := by
      apply UInt32.toNat_inj.mp
      rw [UInt32.toNat_and, UInt32.toNat_ofNat_of_lt' (by unfold UInt32.size; omega),
        Nat.and_comm, show target.heapAlignment - 1 = 2 ^ 3 - 1 by decide,
        Nat.and_two_pow_sub_one_eq_mod _ 3, show (0 : UInt32).toNat = 0 from rfl]
      omega
    have hNotLtBase : ¬ (val < UInt32.ofNat heapBase) := by
      change ¬ (val.toNat < (UInt32.ofNat heapBase).toNat)
      have : (UInt32.ofNat heapBase).toNat = heapBase := by decide
      omega
    have hInOff : ∀ off : Nat, off + 4 ≤ headerBytes →
        ¬ (val.toNat + (UInt32.ofNat off).toNat + 4 > st.mem.pages * 65536) := fun off ho => by
      have hOff : (UInt32.ofNat off).toNat = off :=
        UInt32.toNat_ofNat_of_lt' (by unfold UInt32.size headerBytes at *; omega)
      rw [hOff]; unfold wasmPageBytes at hIn; omega
    have hB0 := hInOff headerKindOffset (by decide)
    have hB4 := hInOff headerFlagsOffset (by decide)
    have hB8 := hInOff headerRefCountOffset (by decide)
    have hB16 := hInOff headerAux0Offset (by decide)
    have hB20 := hInOff headerAux1Offset (by decide)
    have hB28 := hInOff headerAux3Offset (by decide)
    have hLimbsNe0 : st.mem.read32 (val + UInt32.ofNat headerAux1Offset) ≠ (0 : UInt32) := by
      intro h0; rw [hAux1] at h0; rw [h0] at hLimbs; have : (0 : UInt32).toNat = 0 := rfl; omega
    have hLimbsNe1 : st.mem.read32 (val + UInt32.ofNat headerAux1Offset) ≠ (1 : UInt32) := by
      intro h1; rw [hAux1] at h1; rw [h1] at hLimbs; have : (1 : UInt32).toNat = 1 := rfl; omega
    have hSatMax : saturateNat32 n = 0xffffffff := by unfold saturateNat32; omega
    rw [hAlignBit, ite_eq_right (by decide)]
    simp only [Wasm.wp_localGet_cons, hGetV [], Wasm.wp_const_cons, Wasm.wp_ltU_cons]
    apply Wasm.wp_iff_cons rfl; rw [ite_eq_right (by simp [hNotLtBase])]; rw [Wasm.wp_nil]; dsimp only
    simp only [List.take_zero, List.drop_zero, List.nil_append, Wasm.wp_localGet_cons, hGetV [],
      Wasm.wp_const_cons, Wasm.wp_and_cons, hAlign7]
    apply Wasm.wp_iff_cons rfl; rw [ite_eq_right (by decide)]; rw [Wasm.wp_nil]; dsimp only
    simp only [List.take_zero, List.drop_zero, List.nil_append]
    refine wp_requireLiveFlag hGetV hB4 hB8 hFlags hRc hLive ?_
    simp only [Wasm.wp_localGet_cons, hGetV [],
      Wasm.wp_load32_cons, ite_eq_right hB0, hKind, Wasm.wp_const_cons, Wasm.wp_eq_cons]
    apply Wasm.wp_iff_cons rfl; rw [ite_eq_right (by decide)]; rw [Wasm.wp_nil]; dsimp only
    simp only [List.take_zero, List.drop_zero, List.nil_append, Wasm.wp_localGet_cons, hGetV [],
      Wasm.wp_load32_cons, ite_eq_right hB16, hAux0, Wasm.wp_const_cons, Wasm.wp_eq_cons]
    apply Wasm.wp_iff_cons rfl; rw [ite_eq_right (by decide)]; rw [Wasm.wp_nil]; dsimp only
    simp only [List.take_zero, List.drop_zero, List.nil_append, Wasm.wp_localGet_cons, hGetV [],
      Wasm.wp_load32_cons, ite_eq_right hB28, hAux3]
    apply Wasm.wp_iff_cons rfl; rw [ite_eq_right (by decide)]; rw [Wasm.wp_nil]; dsimp only
    simp only [List.take_zero, List.drop_zero, List.nil_append, Wasm.wp_localGet_cons, hGetV [],
      Wasm.wp_load32_cons, ite_eq_right hB20, hAux1, Wasm.wp_const_cons, Wasm.wp_eq_cons]
    rw [hAux1] at hLimbsNe0 hLimbsNe1
    apply Wasm.wp_iff_cons rfl; rw [ite_eq_right (by simp only [hLimbsNe0, ↓reduceIte]; decide)]; rw [Wasm.wp_nil]; dsimp only
    simp only [List.take_zero, List.drop_zero, List.nil_append, Wasm.wp_localGet_cons, hGetV [],
      Wasm.wp_load32_cons, ite_eq_right hB20, hAux1, Wasm.wp_const_cons, Wasm.wp_eq_cons]
    apply Wasm.wp_iff_cons rfl; rw [ite_eq_right (by simp only [hLimbsNe1, ↓reduceIte]; decide)]
    simp only [Wasm.wp_const_cons, Wasm.wp_localSet_cons]
    rw [show (0xffffffff : UInt32) = UInt32.ofNat (saturateNat32 n) by rw [hSatMax]; rfl, hSetV]
    simp only [Wasm.wp_nil, List.take_zero, List.drop_zero, List.nil_append, hLoc'Val]
    exact hNext

/-! ### Full-instruction body adapter covering 64-bit loads/stores/shifts used by `ResidentByteArray` -/

mutual
def adaptBAInstr (locals : List (FVarId × AbiKind)) (calls : List (Name × Nat))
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
  | .i32And => some .and
  | .i32ShrU => some .shrU
  | .i64ShrU => some .shrUI64
  | .i64ExtendI32U _ => some .extendUI32
  | .i32WrapI64 _ => some .wrapI64
  | .i32Load _ off => some (.load32 off)
  | .i32Load8U _ off => some (.load8U off)
  | .i64Load _ off => some (.load64 off)
  | .i32Store _ off => some (.store32 off)
  | .i32Store8 _ off => some (.store8 off)
  | .i64Store _ off => some (.store64 off)
  | .block l body => (adaptBAInstrs locals calls (some l :: labels) body).map (.block 0 0)
  | .loop l body => (adaptBAInstrs locals calls (some l :: labels) body).map (.loop 0 0)
  | .ifElse t e =>
      match adaptBAInstrs locals calls (none :: labels) t,
            adaptBAInstrs locals calls (none :: labels) e with
      | some wt, some we => some (.iff 0 0 wt we)
      | _, _ => none
  | .br l => (FirTalos.findLabel? labels l).map .br
  | .ret => some .ret
  | .unreachable => some .unreachable
  | _ => none

def adaptBAInstrs (locals : List (FVarId × AbiKind)) (calls : List (Name × Nat))
    (labels : FirTalos.LabelContext) : List Fir.Wasm.Instruction → Option Wasm.Program
  | [] => some []
  | i :: is =>
      match adaptBAInstr locals calls labels i, adaptBAInstrs locals calls labels is with
      | some w, some ws => some (w :: ws)
      | _, _ => none
end

private theorem mem_of_lookup_eq_some {α β : Type} [BEq α] [LawfulBEq α]
    {xs : List (α × β)} {k : α} {v : β} (h : xs.lookup k = some v) : (k, v) ∈ xs := by
  induction xs with
  | nil => simp [List.lookup] at h
  | cons hd tl ih =>
    rcases hd with ⟨a, b⟩
    simp only [List.lookup] at h
    by_cases heq : (k == a) = true
    · simp only [heq, Option.some.injEq] at h
      have hka : k = a := beq_iff_eq.mp heq
      subst hka; subst h; exact List.Mem.head _
    · simp only [Bool.eq_false_iff.mpr heq] at h
      exact List.Mem.tail _ (ih h)

mutual
private theorem adaptBAInstr_sound (sm : Fir.Wasm.Module) (f : Fir.Wasm.Function)
    (calls : List (Name × Nat))
    (hCalls : ∀ p ∈ calls, FirTalos.callIndex? sm (.declaration p.1) = some p.2) :
    ∀ L i w, adaptBAInstr (f.params.toList ++ f.locals.toList) calls L i = some w →
      FirTalos.instruction sm f L i = .ok w
  | L, i, w, h => by
    cases i with
    | localGet fv =>
      simp only [adaptBAInstr, Option.map_eq_some_iff] at h
      obtain ⟨idx, hidx, rfl⟩ := h
      simp [FirTalos.instruction, hidx, pure, Except.pure]
    | localGetObject fv =>
      simp only [adaptBAInstr, Option.map_eq_some_iff] at h
      obtain ⟨idx, hidx, rfl⟩ := h
      simp [FirTalos.instruction, hidx, pure, Except.pure]
    | localSet fv =>
      simp only [adaptBAInstr, Option.map_eq_some_iff] at h
      obtain ⟨idx, hidx, rfl⟩ := h
      simp [FirTalos.instruction, hidx, pure, Except.pure]
    | call t =>
      cases t with
      | declaration nm =>
        simp only [adaptBAInstr, Option.map_eq_some_iff] at h
        obtain ⟨idx, hidx, rfl⟩ := h
        have hMem : (nm, idx) ∈ calls := mem_of_lookup_eq_some hidx
        simp [FirTalos.instruction, hCalls _ hMem, pure, Except.pure]
      | runtime _ => simp [adaptBAInstr] at h
    | block l body =>
      simp only [adaptBAInstr, Option.map_eq_some_iff] at h
      obtain ⟨wb, hwb, rfl⟩ := h
      simp [FirTalos.instruction, adaptBAInstrs_sound sm f calls hCalls (some l :: L) body wb hwb,
        Bind.bind, Except.bind, pure, Except.pure]
    | loop l body =>
      simp only [adaptBAInstr, Option.map_eq_some_iff] at h
      obtain ⟨wb, hwb, rfl⟩ := h
      simp [FirTalos.instruction, adaptBAInstrs_sound sm f calls hCalls (some l :: L) body wb hwb,
        Bind.bind, Except.bind, pure, Except.pure]
    | ifElse t e =>
      simp only [adaptBAInstr] at h
      cases ht : adaptBAInstrs (f.params.toList ++ f.locals.toList) calls (none :: L) t with
      | none => simp [ht] at h
      | some wt =>
        cases he : adaptBAInstrs (f.params.toList ++ f.locals.toList) calls (none :: L) e with
        | none => simp [ht, he] at h
        | some we =>
          simp only [ht, he, Option.some.injEq] at h; subst h
          simp [FirTalos.instruction,
            adaptBAInstrs_sound sm f calls hCalls (none :: L) t wt ht,
            adaptBAInstrs_sound sm f calls hCalls (none :: L) e we he,
            Bind.bind, Except.bind, pure, Except.pure]
    | br l =>
      simp only [adaptBAInstr, Option.map_eq_some_iff] at h
      obtain ⟨idx, hidx, rfl⟩ := h
      simp [FirTalos.instruction, hidx, pure, Except.pure]
    | _ =>
      first
      | (simp [adaptBAInstr] at h; done)
      | (simp [adaptBAInstr] at h; subst h; simp [FirTalos.instruction, pure, Except.pure])
termination_by _ i _ _ => sizeOf i

private theorem adaptBAInstrs_sound (sm : Fir.Wasm.Module) (f : Fir.Wasm.Function)
    (calls : List (Name × Nat))
    (hCalls : ∀ p ∈ calls, FirTalos.callIndex? sm (.declaration p.1) = some p.2) :
    ∀ L is ws, adaptBAInstrs (f.params.toList ++ f.locals.toList) calls L is = some ws →
      FirTalos.instructions sm f L is = .ok ws
  | _, [], ws, h => by simp [adaptBAInstrs] at h; subst h; simp [FirTalos.instructions]; rfl
  | L, i :: is, ws, h => by
      simp only [adaptBAInstrs] at h
      cases hi : adaptBAInstr (f.params.toList ++ f.locals.toList) calls L i with
      | none => simp [hi] at h
      | some w =>
        cases his : adaptBAInstrs (f.params.toList ++ f.locals.toList) calls L is with
        | none => simp [hi, his] at h
        | some ws' =>
          simp only [hi, his, Option.some.injEq] at h; subst h
          simp [FirTalos.instructions, adaptBAInstr_sound sm f calls hCalls L i w hi,
            adaptBAInstrs_sound sm f calls hCalls L is ws' his,
            Bind.bind, Except.bind, pure, Except.pure]
termination_by _ is _ _ => sizeOf is
end

theorem adapted_ba_body {sm : Fir.Wasm.Module} {f : Fir.Wasm.Function} {g : Wasm.Function}
    {prog : Wasm.Program} (calls : List (Name × Nat))
    (hAdapt : FirTalos.function sm f = .ok g)
    (hCalls : ∀ p ∈ calls, FirTalos.callIndex? sm (.declaration p.1) = some p.2)
    (hEq : adaptBAInstrs (f.params.toList ++ f.locals.toList) calls [] f.body = some prog) :
    g.body = prog ++ FirTalos.functionTerminal sm f :=
  ResidentPrimitives.adaptedFunction_body_of_exact hAdapt
    (adaptBAInstrs_sound sm f calls hCalls [] f.body prog hEq)

/-- Adapt the emitter's one shared clamped-growth helper into the linked Wasm
instruction language. The executable helper stays the source of truth; these
three equations only expose its local-index instantiations to WP proofs. -/
private def adaptedSelectDoubledCapacity (f : Fir.Wasm.Function) (oomIdx : Nat) : Wasm.Program :=
  (adaptBAInstrs (f.params.toList ++ f.locals.toList)
    [(ResidentAllocator.oomTrapName, oomIdx)] []
    (selectDoubledCapacity newSizeLocal newCapacityLocal)).getD []

private theorem adaptedSelectDoubledCapacity_push (oomIdx : Nat) :
    adaptedSelectDoubledCapacity pushTrusted oomIdx = [
      .const (UInt32.ofNat ResidentContainerLayout.maxContainerBytes),
      .localGet 5, .ltU, .iff 0 0 [.call oomIdx] [],
      .localGet 5, .localGet 5, .add, .localSet 6,
      .const (UInt32.ofNat ResidentContainerLayout.maxContainerBytes),
      .localGet 6, .ltU,
      .iff 0 0 [.const (UInt32.ofNat ResidentContainerLayout.maxContainerBytes), .localSet 6] []] := by
  rfl

private theorem adaptedSelectDoubledCapacity_push64 (oomIdx : Nat) :
    adaptedSelectDoubledCapacity pushUInt64LETrusted oomIdx = [
      .const (UInt32.ofNat ResidentContainerLayout.maxContainerBytes),
      .localGet 7, .ltU, .iff 0 0 [.call oomIdx] [],
      .localGet 7, .localGet 7, .add, .localSet 8,
      .const (UInt32.ofNat ResidentContainerLayout.maxContainerBytes),
      .localGet 8, .ltU,
      .iff 0 0 [.const (UInt32.ofNat ResidentContainerLayout.maxContainerBytes), .localSet 8] []] := by
  rfl

private theorem adaptedSelectDoubledCapacity_copySlice (oomIdx : Nat) :
    adaptedSelectDoubledCapacity copySliceTrusted oomIdx = [
      .const (UInt32.ofNat ResidentContainerLayout.maxContainerBytes),
      .localGet 16, .ltU, .iff 0 0 [.call oomIdx] [],
      .localGet 16, .localGet 16, .add, .localSet 17,
      .const (UInt32.ofNat ResidentContainerLayout.maxContainerBytes),
      .localGet 17, .ltU,
      .iff 0 0 [.const (UInt32.ofNat ResidentContainerLayout.maxContainerBytes), .localSet 17] []] := by
  rfl

/-! ## Section 4: Non-allocating wide reads (`ByteArray.ugetUInt32LE`, `ByteArray.ugetUInt64LE`) -/

/-- `ByteArray.ugetUInt32LE` (trusted): zero memory writes, returns exact little-endian `UInt32`
loaded from `addr + headerBytes + idx`. -/
theorem ugetUInt32LE_trusted_runs {sm : Fir.Wasm.Module} {n : Wasm.Module} {fIdx : Nat}
    {gf : Wasm.Function} {b : Wasm.Store Unit} {addr idx proof : UInt32}
    {bs : List UInt8} {tail : List Wasm.Value}
    (hClosed : n.imports = [])
    (hAdapt : FirTalos.function sm ugetUInt32LETrusted = .ok gf)
    (hFound : n.funcs[fIdx]? = some gf)
    (hIn : addr.toNat + headerBytes + idx.toNat + 4 ≤ b.mem.pages * wasmPageBytes)
    (hU32 : addr.toNat + headerBytes + idx.toNat ≤ UInt32.size - 4)
    (hBytes : ∀ k < 4, b.mem.bytes (addr.toNat + headerBytes + idx.toNat + k) =
      bs.getD (idx.toNat + k) 0) :
    Wasm.TerminatesWith {} n fIdx b
      ([.i32 proof, .i32 idx, .i32 addr] ++ tail)
      (fun b' out => b' = b ∧ out = .i32 (wasmUgetUInt32LE bs idx.toNat) :: tail) := by
  have hBody : gf.body = [
      .localGet 1, .extendUI32, .wrapI64, .localSet 4,
      .localGet 0, .const (UInt32.ofNat headerBytes), .add, .localGet 4, .add,
      .load32 0, .ret] ++
      FirTalos.functionTerminal sm ugetUInt32LETrusted :=
    adapted_ba_body [] hAdapt (by simp) rfl
  have hSig := FirTalos.Correctness.function_preserves_signature hAdapt
  have hNP : gf.numParams = 3 := by
    simp [Wasm.Function.numParams, hSig.1, ugetUInt32LETrusted, ugetFunctionFor]
  have hNR : gf.results.length = 1 := by
    simp [hSig.2.2, ugetUInt32LETrusted, ugetFunctionFor]
  have hLoc : gf.locals = [.i32, .i32] := by
    simp [hSig.2.1, ugetUInt32LETrusted, ugetFunctionFor,
      FirTalos.abiKind, FirTalos.valueType, AbiKind.valueType]
  refine terminatesWith_of_wp_closed hClosed hFound ?_
  rw [hBody]
  have hInitEq : gf.toLocals (([Wasm.Value.i32 proof, Wasm.Value.i32 idx, Wasm.Value.i32 addr] ++ tail).take gf.numParams).reverse =
      { params := [.i32 addr, .i32 idx, .i32 proof], locals := [.i32 0, .i32 0], values := [] } := by
    simp [Wasm.Function.toLocals, hNP, hLoc, Wasm.ValueType.zero]
  rw [hInitEq]
  have hU : UInt32.size = 4294967296 := rfl
  have hWrap : UInt32.ofNat ((UInt64.ofNat idx.toNat).toNat % 2 ^ 32) = idx := by
    apply UInt32.toNat_inj.mp
    have hLt := UInt32.toNat_lt idx
    rw [UInt64.toNat_ofNat_of_lt' (by unfold UInt64.size; omega),
      Nat.mod_eq_of_lt (by omega), UInt32.toNat_ofNat_of_lt' hLt]
  have hB : headerBytes = 32 := rfl
  have hPtr : (idx + (UInt32.ofNat headerBytes + addr)).toNat =
      addr.toNat + headerBytes + idx.toNat := by
    have h1 : (UInt32.ofNat headerBytes + addr).toNat = addr.toNat + headerBytes := by
      rw [UInt32.toNat_add, UInt32.toNat_ofNat_of_lt' (by omega),
        Nat.mod_eq_of_lt (by omega)]; omega
    rw [UInt32.toNat_add, h1, Nat.mod_eq_of_lt (by omega)]; omega
  have hBound : ¬ ((idx + (UInt32.ofNat headerBytes + addr)).toNat + (0 : UInt32).toNat + 4 >
      b.mem.pages * 65536) := by
    rw [hPtr]; unfold wasmPageBytes at hIn; simp; omega
  have hRead : b.mem.read32 (idx + (UInt32.ofNat headerBytes + addr) + 0) =
      wasmUgetUInt32LE bs idx.toNat := by
    rw [UInt32.add_zero]
    unfold Wasm.Mem.read32 wasmUgetUInt32LE
    rw [hPtr]
    have h0 := hBytes 0 (by decide)
    have h1 := hBytes 1 (by decide)
    have h2 := hBytes 2 (by decide)
    have h3 := hBytes 3 (by decide)
    simp only [Nat.add_zero] at h0
    rw [h0, h1, h2, h3]
  simp only [List.cons_append, Wasm.wp_localGet_cons, Wasm.Locals.get,
    Wasm.wp_extendUI32_cons, Wasm.wp_wrapI64_cons, hWrap, Wasm.wp_localSet_cons, Wasm.Locals.set?,
    Wasm.wp_const_cons, Wasm.wp_add_cons, Wasm.wp_load32_cons, ite_eq_right hBound, hRead,
    Wasm.wp_ret_cons, List.length_cons, List.length_nil,
    show 0 < 3 by decide, show 1 < 3 by decide, show ¬ (4 < 3) by decide, show 4 < 3 + 2 by decide,
    ↓reduceIte, List.getElem?_cons_zero, List.getElem?_cons_succ,
    List.set_cons_zero, List.set_cons_succ, show 4 - 3 = 1 by decide,
    FunctionBodyPost, hNP, hNR, List.drop_succ_cons, List.drop_zero, List.take_succ_cons,
    List.take_zero, List.nil_append]
  exact ⟨trivial, trivial⟩

/-- `ByteArray.ugetUInt64LE` (trusted): zero memory writes, returns exact little-endian `UInt64`
loaded from `addr + headerBytes + idx`. -/
theorem ugetUInt64LE_trusted_runs {sm : Fir.Wasm.Module} {n : Wasm.Module} {fIdx : Nat}
    {gf : Wasm.Function} {b : Wasm.Store Unit} {addr idx proof : UInt32}
    {bs : List UInt8} {tail : List Wasm.Value}
    (hClosed : n.imports = [])
    (hAdapt : FirTalos.function sm ugetUInt64LETrusted = .ok gf)
    (hFound : n.funcs[fIdx]? = some gf)
    (hIn : addr.toNat + headerBytes + idx.toNat + 8 ≤ b.mem.pages * wasmPageBytes)
    (hU32 : addr.toNat + headerBytes + idx.toNat ≤ UInt32.size - 8)
    (hBytes : ∀ k < 8, b.mem.bytes (addr.toNat + headerBytes + idx.toNat + k) =
      bs.getD (idx.toNat + k) 0) :
    Wasm.TerminatesWith {} n fIdx b
      ([.i32 proof, .i32 idx, .i32 addr] ++ tail)
      (fun b' out => b' = b ∧ out = .i64 (wasmUgetUInt64LE bs idx.toNat) :: tail) := by
  have hBody : gf.body = [
      .localGet 1, .extendUI32, .wrapI64, .localSet 4,
      .localGet 0, .const (UInt32.ofNat headerBytes), .add, .localGet 4, .add,
      .load64 0, .ret] ++
      FirTalos.functionTerminal sm ugetUInt64LETrusted :=
    adapted_ba_body [] hAdapt (by simp) rfl
  have hSig := FirTalos.Correctness.function_preserves_signature hAdapt
  have hNP : gf.numParams = 3 := by
    simp [Wasm.Function.numParams, hSig.1, ugetUInt64LETrusted, ugetFunctionFor]
  have hNR : gf.results.length = 1 := by
    simp [hSig.2.2, ugetUInt64LETrusted, ugetFunctionFor]
  have hLoc : gf.locals = [.i32, .i32] := by
    simp [hSig.2.1, ugetUInt64LETrusted, ugetFunctionFor,
      FirTalos.abiKind, FirTalos.valueType, AbiKind.valueType]
  refine terminatesWith_of_wp_closed hClosed hFound ?_
  rw [hBody]
  have hInitEq : gf.toLocals (([Wasm.Value.i32 proof, Wasm.Value.i32 idx, Wasm.Value.i32 addr] ++ tail).take gf.numParams).reverse =
      { params := [.i32 addr, .i32 idx, .i32 proof], locals := [.i32 0, .i32 0], values := [] } := by
    simp [Wasm.Function.toLocals, hNP, hLoc, Wasm.ValueType.zero]
  rw [hInitEq]
  have hU : UInt32.size = 4294967296 := rfl
  have hWrap : UInt32.ofNat ((UInt64.ofNat idx.toNat).toNat % 2 ^ 32) = idx := by
    apply UInt32.toNat_inj.mp
    have hLt := UInt32.toNat_lt idx
    rw [UInt64.toNat_ofNat_of_lt' (by unfold UInt64.size; omega),
      Nat.mod_eq_of_lt (by omega), UInt32.toNat_ofNat_of_lt' hLt]
  have hB : headerBytes = 32 := rfl
  have hPtr : (idx + (UInt32.ofNat headerBytes + addr)).toNat =
      addr.toNat + headerBytes + idx.toNat := by
    have h1 : (UInt32.ofNat headerBytes + addr).toNat = addr.toNat + headerBytes := by
      rw [UInt32.toNat_add, UInt32.toNat_ofNat_of_lt' (by omega),
        Nat.mod_eq_of_lt (by omega)]; omega
    rw [UInt32.toNat_add, h1, Nat.mod_eq_of_lt (by omega)]; omega
  have hBound : ¬ ((idx + (UInt32.ofNat headerBytes + addr)).toNat + (0 : UInt32).toNat + 8 >
      b.mem.pages * 65536) := by
    rw [hPtr]; unfold wasmPageBytes at hIn; simp; omega
  have hRead : b.mem.read64 (idx + (UInt32.ofNat headerBytes + addr) + 0) =
      wasmUgetUInt64LE bs idx.toNat := by
    rw [UInt32.add_zero]
    unfold Wasm.Mem.read64 wasmUgetUInt64LE
    rw [hPtr]
    have h0 := hBytes 0 (by decide)
    have h1 := hBytes 1 (by decide)
    have h2 := hBytes 2 (by decide)
    have h3 := hBytes 3 (by decide)
    have h4 := hBytes 4 (by decide)
    have h5 := hBytes 5 (by decide)
    have h6 := hBytes 6 (by decide)
    have h7 := hBytes 7 (by decide)
    simp only [Nat.add_zero] at h0
    rw [h0, h1, h2, h3, h4, h5, h6, h7]
  simp only [List.cons_append, Wasm.wp_localGet_cons, Wasm.Locals.get,
    Wasm.wp_extendUI32_cons, Wasm.wp_wrapI64_cons, hWrap, Wasm.wp_localSet_cons, Wasm.Locals.set?,
    Wasm.wp_const_cons, Wasm.wp_add_cons, Wasm.wp_load64_cons, ite_eq_right hBound, hRead,
    Wasm.wp_ret_cons, List.length_cons, List.length_nil,
    show 0 < 3 by decide, show 1 < 3 by decide, show ¬ (4 < 3) by decide, show 4 < 3 + 2 by decide,
    ↓reduceIte, List.getElem?_cons_zero, List.getElem?_cons_succ,
    List.set_cons_zero, List.set_cons_succ, show 4 - 3 = 1 by decide,
    FunctionBodyPost, hNP, hNR, List.drop_succ_cons, List.drop_zero, List.take_succ_cons,
    List.take_zero, List.nil_append]
  exact ⟨trivial, trivial⟩

/-! ## Section 5: Mutating and allocating `ResidentByteArray` Wasm execution theorems -/

/-! ### Byte-level memory write lemmas and reusable `Wasm.wp` control-flow combinators -/

theorem mem_write8_bytes_eq (mem : Wasm.Mem) (a : UInt32) (v : UInt8) (x : Nat) :
    (mem.write8 a v).bytes x = if x = a.toNat then v else mem.bytes x := rfl

theorem mem_write32_bytes_eq (mem : Wasm.Mem) (a v : UInt32) (x : Nat) :
    (mem.write32 a v).bytes x =
      if a.toNat ≤ x ∧ x < a.toNat + 4 then leByte32 v (x - a.toNat) else mem.bytes x := by
  unfold Wasm.Mem.write32 leByte32; dsimp only
  by_cases h0 : x = a.toNat
  · subst h0; simp
  · by_cases h1 : x = a.toNat + 1
    · subst h1; simp [show a.toNat + 1 - a.toNat = 1 by omega]
    · by_cases h2 : x = a.toNat + 2
      · subst h2; simp [show a.toNat + 2 - a.toNat = 2 by omega]
      · by_cases h3 : x = a.toNat + 3
        · subst h3; simp [show a.toNat + 3 - a.toNat = 3 by omega]
        · have hOut : ¬ (a.toNat ≤ x ∧ x < a.toNat + 4) := by omega
          simp [h0, h1, h2, h3, hOut]

theorem mem_write64_bytes_eq (mem : Wasm.Mem) (a : UInt32) (v : UInt64) (x : Nat) :
    (mem.write64 a v).bytes x =
      if a.toNat ≤ x ∧ x < a.toNat + 8 then leByte64 v (x - a.toNat) else mem.bytes x := by
  unfold Wasm.Mem.write64 leByte64; dsimp only
  by_cases h0 : x = a.toNat
  · subst h0; simp
  · by_cases h1 : x = a.toNat + 1
    · subst h1; simp [show a.toNat + 1 - a.toNat = 1 by omega]
    · by_cases h2 : x = a.toNat + 2
      · subst h2; simp [show a.toNat + 2 - a.toNat = 2 by omega]
      · by_cases h3 : x = a.toNat + 3
        · subst h3; simp [show a.toNat + 3 - a.toNat = 3 by omega]
        · by_cases h4 : x = a.toNat + 4
          · subst h4; simp [show a.toNat + 4 - a.toNat = 4 by omega]
          · by_cases h5 : x = a.toNat + 5
            · subst h5; simp [show a.toNat + 5 - a.toNat = 5 by omega]
            · by_cases h6 : x = a.toNat + 6
              · subst h6; simp [show a.toNat + 6 - a.toNat = 6 by omega]
              · by_cases h7 : x = a.toNat + 7
                · subst h7; simp [show a.toNat + 7 - a.toNat = 7 by omega]
                · have hOut : ¬ (a.toNat ≤ x ∧ x < a.toNat + 8) := by omega
                  simp [h0, h1, h2, h3, h4, h5, h6, h7, hOut]

/-- Memory state after writing the low `cnt` little-endian bytes of `v : UInt64` at `dst`. -/
def writeBytesLE64 (mem : Wasm.Mem) (dst : UInt32) (v : UInt64) (cnt : Nat) : Wasm.Mem :=
  { pages := mem.pages
    bytes := fun x =>
      if dst.toNat ≤ x ∧ x < dst.toNat + cnt then leByte64 v (x - dst.toNat)
      else mem.bytes x }

@[simp] theorem writeBytesLE64_pages (mem : Wasm.Mem) (dst : UInt32) (v : UInt64) (cnt : Nat) :
    (writeBytesLE64 mem dst v cnt).pages = mem.pages := rfl

theorem writeBytesLE64_outside (mem : Wasm.Mem) (dst : UInt32) (v : UInt64)
    {cnt x : Nat} (out : x < dst.toNat ∨ dst.toNat + cnt ≤ x) :
    (writeBytesLE64 mem dst v cnt).bytes x = mem.bytes x := by
  unfold writeBytesLE64; dsimp only
  rw [ite_eq_right (by omega)]

/-- A copied prefix followed by an LE wide append still leaves the untouched
spare-capacity suffix zero. -/
theorem memmoveMem_writeBytesLE64_preserves_zeroTailFill_byte (mem : Wasm.Mem)
    {address cursor endOffset copyDst src writeDst i : UInt32} {copyCount writeCount : Nat}
    (v : UInt64)
    (inside : address.toNat + cursor.toNat ≤ i.toNat ∧
      i.toNat < address.toNat + endOffset.toNat)
    (copyEndsBefore : copyDst.toNat + copyCount ≤ address.toNat + cursor.toNat)
    (writeEndsBefore : writeDst.toNat + writeCount ≤ address.toNat + cursor.toNat) :
    (writeBytesLE64
      (memmoveMem (FirTalos.Binary.ContainerTail.zeroTailFill mem address cursor endOffset)
        copyDst src copyCount) writeDst v writeCount).read8 i = 0 := by
  change (writeBytesLE64
    (memmoveMem (FirTalos.Binary.ContainerTail.zeroTailFill mem address cursor endOffset)
      copyDst src copyCount) writeDst v writeCount).bytes i.toNat = 0
  rw [writeBytesLE64_outside _ _ _ (Or.inr (Nat.le_trans writeEndsBefore inside.1))]
  change (memmoveMem (FirTalos.Binary.ContainerTail.zeroTailFill mem address cursor endOffset)
    copyDst src copyCount).read8 i = 0
  exact memmoveMem_preserves_zeroTailFill_byte mem inside
    (Nat.le_trans copyEndsBefore inside.1)

theorem writeBytesLE64_zero (mem : Wasm.Mem) (dst : UInt32) (v : UInt64) :
    writeBytesLE64 mem dst v 0 = mem := by
  cases mem with
  | mk p bs => unfold writeBytesLE64; congr 1; funext x; rw [ite_eq_right (by omega)]

theorem writeBytesLE64_step (mem : Wasm.Mem) (dst : UInt32) (v : UInt64) {k : Nat}
    (hk : k < 8) (hDstU32 : dst.toNat + k < UInt32.size) :
    (writeBytesLE64 mem dst v k).write8 (dst + UInt32.ofNat k) (leByte64 v k) =
      writeBytesLE64 mem dst v (k + 1) := by
  have hU : UInt32.size = 4294967296 := rfl
  have hK : (dst + UInt32.ofNat k).toNat = dst.toNat + k := by
    rw [UInt32.toNat_add, UInt32.toNat_ofNat_of_lt' (by omega), Nat.mod_eq_of_lt (by omega)]
  unfold Wasm.Mem.write8 writeBytesLE64
  congr 1; funext x; dsimp only; rw [hK]
  by_cases hx : x = dst.toNat + k
  · subst hx
    simp only [↓reduceIte, show dst.toNat ≤ dst.toNat + k ∧ dst.toNat + k < dst.toNat + (k + 1) by omega]
    congr 1; omega
  · simp only [hx, ↓reduceIte]
    by_cases hIn : dst.toNat ≤ x ∧ x < dst.toNat + k
    · simp only [hIn, show dst.toNat ≤ x ∧ x < dst.toNat + (k + 1) by omega]
    · simp only [hIn, ↓reduceIte, show ¬ (dst.toNat ≤ x ∧ x < dst.toNat + (k + 1)) by omega]

/-- `pushUInt64LE`'s 8-byte fast path (`mem.write64 dst v`) agrees byte-for-byte with
`writeBytesLE64 mem dst v cnt` on `[dst, dst + cnt)` and leaves all bytes outside
`[dst, dst + 8)` unchanged. -/
theorem write64_agrees_writeBytesLE64 (mem : Wasm.Mem) (dst : UInt32) (v : UInt64)
    {cnt : Nat} (hCnt : cnt ≤ 8) :
    (∀ x, dst.toNat ≤ x → x < dst.toNat + cnt →
      (mem.write64 dst v).bytes x = (writeBytesLE64 mem dst v cnt).bytes x) ∧
    (∀ x, x < dst.toNat ∨ dst.toNat + 8 ≤ x →
      (mem.write64 dst v).bytes x = mem.bytes x) := by
  constructor
  · intro x hLo hHi
    rw [mem_write64_bytes_eq, writeBytesLE64]; dsimp only
    rw [ite_eq_left (by omega), ite_eq_left (by omega)]
  · intro x hOut
    rw [mem_write64_bytes_eq, ite_eq_right (by omega)]

/-- Adapted program for `ResidentByteArray.selectReusableDestination`. -/
def selectReusableProg (destIdx capIdx newSizeIdx reuseIdx : Nat) : Wasm.Program := [
  .localGet capIdx, .localGet newSizeIdx, .ltU,
  .iff 0 0 [] [
    .localGet destIdx, .load32 (UInt32.ofNat headerFlagsOffset), .const liveFlag, .eq,
    .iff 0 0 [
      .localGet destIdx, .load32 (UInt32.ofNat headerRefCountOffset), .const 1, .eq,
      .iff 0 0 [.const 1, .localSet reuseIdx] []] []]]

private theorem wp_selectReusable_true {nMod : Wasm.Module} {rest : Wasm.Program}
    {Q : Wasm.Assertion Unit} {st : Wasm.Store Unit} {ps ls : List Wasm.Value}
    {destIdx capIdx newSizeIdx reuseIdx : Nat} {dest cap newSize : UInt32} {loc' : Wasm.Locals}
    (hDest : ({ params := ps, locals := ls, values := [] } : Wasm.Locals).get destIdx = some (.i32 dest))
    (hCap : ({ params := ps, locals := ls, values := [] } : Wasm.Locals).get capIdx = some (.i32 cap))
    (hNew : ({ params := ps, locals := ls, values := [] } : Wasm.Locals).get newSizeIdx = some (.i32 newSize))
    (hSet : ({ params := ps, locals := ls, values := [] } : Wasm.Locals).set? reuseIdx (.i32 1) = some loc')
    (hFit : newSize.toNat ≤ cap.toNat)
    (hInHdr : dest.toNat + headerBytes ≤ st.mem.pages * wasmPageBytes)
    (hFlags : st.mem.read32 (dest + UInt32.ofNat headerFlagsOffset) = liveFlag)
    (hRc : st.mem.read32 (dest + UInt32.ofNat headerRefCountOffset) = 1)
    (hNext : Wasm.wp nMod rest Q st loc' {}) :
    Wasm.wp nMod (selectReusableProg destIdx capIdx newSizeIdx reuseIdx ++ rest)
      Q st { params := ps, locals := ls, values := [] } {} := by
  have hNewV : ({ params := ps, locals := ls, values := [.i32 cap] } : Wasm.Locals).get newSizeIdx = some (.i32 newSize) := by
    simpa [Wasm.Locals.get] using hNew
  have hSetV : ({ params := ps, locals := ls, values := [.i32 1] } : Wasm.Locals).set? reuseIdx (.i32 1) =
      some { loc' with values := [.i32 1] } := by
    unfold Wasm.Locals.set? at hSet ⊢
    split at hSet
    · next h1 => cases hSet; simp [h1]
    · next h1 =>
      split at hSet
      · next h2 => cases hSet; simp [h1, h2]
      · cases hSet
  have hLoc'Val : ({ loc' with values := [] } : Wasm.Locals) = loc' := by
    unfold Wasm.Locals.set? at hSet
    split at hSet
    · cases hSet; rfl
    · split at hSet
      · cases hSet; rfl
      · cases hSet
  have hNotLt : ¬ (cap < newSize) := by change ¬ (cap.toNat < newSize.toNat); omega
  have hB4 : ¬ (dest.toNat + (UInt32.ofNat headerFlagsOffset).toNat + 4 > st.mem.pages * 65536) := by
    unfold wasmPageBytes headerBytes headerFlagsOffset at *; simp; omega
  have hB8 : ¬ (dest.toNat + (UInt32.ofNat headerRefCountOffset).toNat + 4 > st.mem.pages * 65536) := by
    unfold wasmPageBytes headerBytes headerRefCountOffset at *; simp; omega
  unfold selectReusableProg
  simp only [List.cons_append, Wasm.wp_localGet_cons, hCap, hNewV, Wasm.wp_ltU_cons]
  apply Wasm.wp_iff_cons rfl; rw [ite_eq_right (by simp [hNotLt])]
  simp only [Wasm.wp_localGet_cons, hDest, Wasm.wp_load32_cons, ite_eq_right hB4, hFlags,
    Wasm.wp_const_cons, Wasm.wp_eq_cons]
  apply Wasm.wp_iff_cons rfl; rw [ite_eq_left (by decide)]
  simp only [Wasm.wp_localGet_cons, hDest, Wasm.wp_load32_cons, ite_eq_right hB8, hRc,
    Wasm.wp_const_cons, Wasm.wp_eq_cons]
  apply Wasm.wp_iff_cons rfl; rw [ite_eq_left (by decide)]
  simp only [Wasm.wp_const_cons, Wasm.wp_localSet_cons, hSetV, Wasm.wp_nil,
    List.take_zero, List.drop_zero, List.nil_append, hLoc'Val]
  exact hNext

private theorem wp_selectReusable_false {nMod : Wasm.Module} {rest : Wasm.Program}
    {Q : Wasm.Assertion Unit} {st : Wasm.Store Unit} {ps ls : List Wasm.Value}
    {destIdx capIdx newSizeIdx reuseIdx : Nat} {dest cap newSize flags rc : UInt32}
    (hDest : ({ params := ps, locals := ls, values := [] } : Wasm.Locals).get destIdx = some (.i32 dest))
    (hCap : ({ params := ps, locals := ls, values := [] } : Wasm.Locals).get capIdx = some (.i32 cap))
    (hNew : ({ params := ps, locals := ls, values := [] } : Wasm.Locals).get newSizeIdx = some (.i32 newSize))
    (hInHdr : dest.toNat + headerBytes ≤ st.mem.pages * wasmPageBytes)
    (hFlags : st.mem.read32 (dest + UInt32.ofNat headerFlagsOffset) = flags)
    (hRc : st.mem.read32 (dest + UInt32.ofNat headerRefCountOffset) = rc)
    (hNoReuse : cap.toNat < newSize.toNat ∨ flags ≠ liveFlag ∨ rc ≠ 1)
    (hNext : Wasm.wp nMod rest Q st { params := ps, locals := ls, values := [] } {}) :
    Wasm.wp nMod (selectReusableProg destIdx capIdx newSizeIdx reuseIdx ++ rest)
      Q st { params := ps, locals := ls, values := [] } {} := by
  have hNewV : ({ params := ps, locals := ls, values := [.i32 cap] } : Wasm.Locals).get newSizeIdx = some (.i32 newSize) := by
    simpa [Wasm.Locals.get] using hNew
  have hB4 : ¬ (dest.toNat + (UInt32.ofNat headerFlagsOffset).toNat + 4 > st.mem.pages * 65536) := by
    unfold wasmPageBytes headerBytes headerFlagsOffset at *; simp; omega
  have hB8 : ¬ (dest.toNat + (UInt32.ofNat headerRefCountOffset).toNat + 4 > st.mem.pages * 65536) := by
    unfold wasmPageBytes headerBytes headerRefCountOffset at *; simp; omega
  unfold selectReusableProg
  simp only [List.cons_append, Wasm.wp_localGet_cons, hCap, hNewV, Wasm.wp_ltU_cons]
  apply Wasm.wp_iff_cons rfl
  by_cases hLt : cap.toNat < newSize.toNat
  · have hLtU : cap < newSize := hLt
    rw [ite_eq_left (by simp [hLtU])]
    simp only [Wasm.wp_nil, List.take_zero, List.drop_zero, List.nil_append]
    exact hNext
  · have hNotLt : ¬ (cap < newSize) := hLt
    rw [ite_eq_right (by simp [hNotLt])]
    simp only [Wasm.wp_localGet_cons, hDest, Wasm.wp_load32_cons, ite_eq_right hB4, hFlags,
      Wasm.wp_const_cons, Wasm.wp_eq_cons]
    apply Wasm.wp_iff_cons rfl
    by_cases hFl : flags = liveFlag
    · subst hFl
      rw [ite_eq_left (by decide)]
      simp only [Wasm.wp_localGet_cons, hDest, Wasm.wp_load32_cons, ite_eq_right hB8, hRc,
        Wasm.wp_const_cons, Wasm.wp_eq_cons]
      apply Wasm.wp_iff_cons rfl
      have hRcNe1 : rc ≠ 1 := by rcases hNoReuse with h | h | h; exact absurd h hLt; exact absurd rfl h; exact h
      rw [ite_eq_right (by simp [hRcNe1])]
      simp only [Wasm.wp_nil, List.take_zero, List.drop_zero, List.nil_append]
      exact hNext
    · rw [ite_eq_right (by simp [hFl])]
      simp only [Wasm.wp_nil, List.take_zero, List.drop_zero, List.nil_append]
      exact hNext

/-- Adapted program for `ResidentRelease.checkedDecrementLocal`. -/
def checkedDecProg (valIdx decIdx : Nat) : Wasm.Program := [
  .localGet valIdx, .const 1, .and,
  .iff 0 0 [] [
    .localGet valIdx, .const 0, .eq,
    .iff 0 0 [] [.localGet valIdx, .const 1, .call decIdx]]]

private theorem wp_checkedDec {nMod : Wasm.Module} {rest : Wasm.Program}
    {Q : Wasm.Assertion Unit} {st st' : Wasm.Store Unit} {ps ls : List Wasm.Value}
    {valIdx decIdx : Nat} {val : UInt32}
    (hGet : ({ params := ps, locals := ls, values := [] } : Wasm.Locals).get valIdx = some (.i32 val))
    (hStep : ((1 : UInt32) &&& val = 1 ∨ val = 0) ∧ st' = st ∨
      ((1 : UInt32) &&& val ≠ 1 ∧ val ≠ 0 ∧
        Wasm.TerminatesWith {} nMod decIdx st [.i32 1, .i32 val]
          (fun b' vs => b' = st' ∧ vs = [])))
    (hNext : Wasm.wp nMod rest Q st' { params := ps, locals := ls, values := [] } {}) :
    Wasm.wp nMod (checkedDecProg valIdx decIdx ++ rest)
      Q st { params := ps, locals := ls, values := [] } {} := by
  unfold checkedDecProg
  simp only [List.cons_append, Wasm.wp_localGet_cons, hGet, Wasm.wp_const_cons, Wasm.wp_and_cons]
  apply Wasm.wp_iff_cons rfl
  rcases hStep with ⟨hSkip, rfl⟩ | ⟨hEven, hNe0, hRun⟩
  · rcases hSkip with hOdd | rfl
    · rw [hOdd, ite_eq_left (by decide)]
      simp only [Wasm.wp_nil, List.take_zero, List.drop_zero, List.nil_append]
      exact hNext
    · rw [show (1 : UInt32) &&& 0 = 0 by decide, ite_eq_right (by decide)]
      simp only [Wasm.wp_localGet_cons, hGet, Wasm.wp_const_cons, Wasm.wp_eq_cons]
      apply Wasm.wp_iff_cons rfl; rw [ite_eq_left (by decide)]
      simp only [Wasm.wp_nil, List.take_zero, List.drop_zero, List.nil_append]
      exact hNext
  · have hAnd0 : (1 : UInt32) &&& val = 0 := by
      apply UInt32.toNat_inj.mp
      rw [UInt32.toNat_and, show (1 : UInt32).toNat = 1 by decide,
        Nat.and_comm, Nat.and_two_pow_sub_one_eq_mod _ 1, show (0 : UInt32).toNat = 0 from rfl]
      have hNe1 : val.toNat % 2 ≠ 1 := by
        intro h1; apply hEven; apply UInt32.toNat_inj.mp
        rw [UInt32.toNat_and, show (1 : UInt32).toNat = 1 by decide,
          Nat.and_comm, Nat.and_two_pow_sub_one_eq_mod _ 1, h1]
      omega
    rw [hAnd0, ite_eq_right (by decide)]
    simp only [Wasm.wp_localGet_cons, hGet, Wasm.wp_const_cons, Wasm.wp_eq_cons]
    apply Wasm.wp_iff_cons rfl; rw [ite_eq_right (by simp [hNe0])]
    simp only [Wasm.wp_localGet_cons, hGet, Wasm.wp_const_cons]
    refine Wasm.wp_call_tw hRun ?_
    rintro b' vs ⟨rfl, rfl⟩
    simp only [Wasm.wp_nil, List.take_zero, List.drop_zero, List.nil_append]
    exact hNext

/-- Adapted program for `ResidentByteArray.appendWideBytes`. -/
def appendWideBytesProg (objIdx sizeIdx curIdx cntIdx valIdx : Nat) : Wasm.Program := [
  .localGet objIdx, .const (UInt32.ofNat headerBytes), .add, .localGet sizeIdx, .add,
  .localSet curIdx,
  .loop 0 0 [
    .localGet cntIdx, .const 0, .eq,
    .iff 0 0 [] [
      .localGet curIdx, .localGet valIdx, .wrapI64, .store8 0,
      .localGet curIdx, .const 1, .add, .localSet curIdx,
      .localGet valIdx, .constI64 8, .shrUI64, .localSet valIdx,
      .localGet cntIdx, .const 1, .sub, .localSet cntIdx,
      .br 1]]]

private theorem leByte64_wrap_shr (v : UInt64) (k : Nat) (_hk : k < 8) :
    (UInt32.ofNat ((v >>> UInt64.ofNat (8 * k)).toNat % 2 ^ 32)).toUInt8 = leByte64 v k := by
  unfold leByte64
  apply UInt8.toNat_inj.mp
  have hMod : ((v >>> UInt64.ofNat (8 * k)).toNat % 2 ^ 32) < UInt32.size := by
    unfold UInt32.size; omega
  rw [UInt32.toNat_toUInt8, UInt32.toNat_ofNat_of_lt' hMod, UInt64.toNat_toUInt8,
    UInt64.toNat_and, show (0xFF : UInt64).toNat = 2 ^ 8 - 1 by decide,
    Nat.and_two_pow_sub_one_eq_mod]
  omega

private theorem shrUI64_step (v : UInt64) (k : Nat) (hk : k < 7) :
    (v >>> UInt64.ofNat (8 * k)) >>> ((8 : UInt64) % 64) = v >>> UInt64.ofNat (8 * (k + 1)) := by
  apply UInt64.toNat_inj.mp
  have h8 : ((8 : UInt64) % 64).toNat = 8 := by decide
  have h8k : (UInt64.ofNat (8 * k)).toNat = 8 * k :=
    UInt64.toNat_ofNat_of_lt' (by unfold UInt64.size; omega)
  have h8k1 : (UInt64.ofNat (8 * (k + 1))).toNat = 8 * (k + 1) :=
    UInt64.toNat_ofNat_of_lt' (by unfold UInt64.size; omega)
  simp only [UInt64.toNat_shiftRight, h8, h8k, h8k1,
    show 8 % 64 = 8 by decide, show (8 * k) % 64 = 8 * k by omega,
    show (8 * (k + 1)) % 64 = 8 * (k + 1) by omega, Nat.shiftRight_eq_div_pow,
    Nat.div_div_eq_div_mul, ← Nat.pow_add]
  rw [show 8 * k + 8 = 8 * (k + 1) by omega]

/-! ### 5a–5b: `ByteArray.usetUInt32LE` and `ByteArray.usetUInt64LE` (reuse & shared-copy paths) -/

/-- `ByteArray.usetUInt32LE` (trusted, exclusive reuse): writes 4 little-endian bytes in-place at
`dest + headerBytes + idx` and returns `dest`. -/
theorem usetUInt32LE_reuse_runs {sm : Fir.Wasm.Module} {n : Wasm.Module}
    {fIdx allocIdx copyIdx relIdx retIdx : Nat} {gf : Wasm.Function}
    {b : Wasm.Store Unit} {dest idx val proof : UInt32} {size cap : Nat}
    {tail : List Wasm.Value}
    (hClosed : n.imports = [])
    (hAllocCall : FirTalos.callIndex? sm (.declaration ResidentByteArray.allocateName) = some allocIdx)
    (hCopyCall : FirTalos.callIndex? sm (.declaration ResidentByteArray.copyBytesName) = some copyIdx)
    (hRelCall : FirTalos.callIndex? sm (.declaration ResidentByteArray.releaseConsumedName) = some relIdx)
    (hRetCall : FirTalos.callIndex? sm (.declaration ResidentByteArray.retypeObjectName) = some retIdx)
    (hAdapt : FirTalos.function sm usetUInt32LETrusted = .ok gf)
    (hFound : n.funcs[fIdx]? = some gf)
    (hSizeU32 : size < UInt32.size) (hCapU32 : cap < UInt32.size) (hLe : size ≤ cap)
    (hInHdr : dest.toNat + headerBytes ≤ b.mem.pages * wasmPageBytes)
    (hFlags : b.mem.read32 (dest + UInt32.ofNat headerFlagsOffset) = liveFlag)
    (hRc : b.mem.read32 (dest + UInt32.ofNat headerRefCountOffset) = 1)
    (hSz : b.mem.read32 (dest + UInt32.ofNat headerAux1Offset) = UInt32.ofNat size)
    (hCap : b.mem.read32 (dest + UInt32.ofNat headerAux2Offset) = UInt32.ofNat cap)
    (hInWr : dest.toNat + headerBytes + idx.toNat + 4 ≤ b.mem.pages * wasmPageBytes)
    (hU32Wr : dest.toNat + headerBytes + idx.toNat ≤ UInt32.size - 4) :
    Wasm.TerminatesWith {} n fIdx b
      ([.i32 proof, .i32 val, .i32 idx, .i32 dest] ++ tail)
      (fun b' out =>
        b' = { b with mem := b.mem.write32 (dest + UInt32.ofNat headerBytes + idx) val } ∧
        out = .i32 dest :: tail) := by
  have hBody : gf.body = ([
      .localGet 0, .load32 (UInt32.ofNat headerAux1Offset), .localSet 5,
      .localGet 0, .load32 (UInt32.ofNat headerAux2Offset), .localSet 6,
      .localGet 1, .extendUI32, .wrapI64, .localSet 9,
      .localGet 5, .localSet 7, .const 0, .localSet 8] ++
      selectReusableProg 0 6 7 8 ++ [
      .localGet 8,
      .iff 0 0
        [.localGet 0, .const (UInt32.ofNat headerBytes), .add, .localGet 9, .add,
         .localGet 2, .store32 0, .localGet 0, .ret]
        [.localGet 5, .localGet 5, .call allocIdx, .localSet 4,
         .localGet 4, .const (UInt32.ofNat headerBytes), .add,
         .localGet 0, .const (UInt32.ofNat headerBytes), .add,
         .localGet 5, .call copyIdx,
         .localGet 4, .const (UInt32.ofNat headerBytes), .add, .localGet 9, .add,
         .localGet 2, .store32 0,
         .localGet 0, .call relIdx, .localGet 4, .call retIdx, .ret]]) ++
      FirTalos.functionTerminal sm usetUInt32LETrusted :=
    adapted_ba_body
      [(ResidentByteArray.allocateName, allocIdx), (ResidentByteArray.copyBytesName, copyIdx),
       (ResidentByteArray.releaseConsumedName, relIdx), (ResidentByteArray.retypeObjectName, retIdx)]
      hAdapt (by intro p hp; simp only [List.mem_cons, List.not_mem_nil, or_false] at hp
                 rcases hp with rfl | rfl | rfl | rfl <;> assumption) rfl
  have hSig := FirTalos.Correctness.function_preserves_signature hAdapt
  have hNP : gf.numParams = 4 := by simp [Wasm.Function.numParams, hSig.1, usetUInt32LETrusted, wideSetFunctionFor]
  have hNR : gf.results.length = 1 := by simp [hSig.2.2, usetUInt32LETrusted, wideSetFunctionFor]
  have hLoc : gf.locals = [.i32, .i32, .i32, .i32, .i32, .i32, .i32, .i32, .i32] := by
    simp [hSig.2.1, usetUInt32LETrusted, wideSetFunctionFor, FirTalos.abiKind, FirTalos.valueType, AbiKind.valueType]
  refine terminatesWith_of_wp_closed hClosed hFound ?_
  rw [hBody]
  have hInitEq : gf.toLocals (([Wasm.Value.i32 proof, Wasm.Value.i32 val, Wasm.Value.i32 idx, Wasm.Value.i32 dest] ++ tail).take gf.numParams).reverse =
      { params := [.i32 dest, .i32 idx, .i32 val, .i32 proof],
        locals := [.i32 0, .i32 0, .i32 0, .i32 0, .i32 0, .i32 0, .i32 0, .i32 0, .i32 0],
        values := [] } := by
    simp [Wasm.Function.toLocals, hNP, hLoc, Wasm.ValueType.zero]
  rw [hInitEq]
  have hU : UInt32.size = 4294967296 := rfl
  have hWrap : UInt32.ofNat ((UInt64.ofNat idx.toNat).toNat % 2 ^ 32) = idx := by
    apply UInt32.toNat_inj.mp
    have hLt := UInt32.toNat_lt idx
    rw [UInt64.toNat_ofNat_of_lt' (by unfold UInt64.size; omega),
      Nat.mod_eq_of_lt (by omega), UInt32.toNat_ofNat_of_lt' hLt]
  have hB20 : ¬ (dest.toNat + (UInt32.ofNat headerAux1Offset).toNat + 4 > b.mem.pages * 65536) := by
    unfold wasmPageBytes headerBytes headerAux1Offset at *; simp; omega
  have hB24 : ¬ (dest.toNat + (UInt32.ofNat headerAux2Offset).toNat + 4 > b.mem.pages * 65536) := by
    unfold wasmPageBytes headerBytes headerAux2Offset at *; simp; omega
  simp only [List.append_assoc, List.cons_append, Wasm.wp_localGet_cons, Wasm.Locals.get,
    Wasm.wp_load32_cons, ite_eq_right hB20, ite_eq_right hB24, hSz, hCap,
    Wasm.wp_extendUI32_cons, Wasm.wp_wrapI64_cons, hWrap, Wasm.wp_const_cons,
    Wasm.wp_localSet_cons, Wasm.Locals.set?, List.length_cons, List.length_nil,
    show 0 < 4 by decide, show 1 < 4 by decide, show ¬ (5 < 4) by decide, show 5 < 4 + 9 by decide,
    show ¬ (6 < 4) by decide, show 6 < 4 + 9 by decide, show ¬ (7 < 4) by decide, show 7 < 4 + 9 by decide,
    show ¬ (8 < 4) by decide, show 8 < 4 + 9 by decide, show ¬ (9 < 4) by decide, show 9 < 4 + 9 by decide,
    ↓reduceIte, List.getElem?_cons_zero, List.getElem?_cons_succ, List.set_cons_zero, List.set_cons_succ,
    show 5 - 4 = 1 by decide, show 6 - 4 = 2 by decide, show 7 - 4 = 3 by decide,
    show 8 - 4 = 4 by decide, show 9 - 4 = 5 by decide]
  refine wp_selectReusable_true
    (loc' := {
      params := [.i32 dest, .i32 idx, .i32 val, .i32 proof],
      locals := [.i32 0, .i32 (UInt32.ofNat size), .i32 (UInt32.ofNat cap),
        .i32 (UInt32.ofNat size), .i32 1, .i32 idx, .i32 0, .i32 0, .i32 0],
      values := [] })
    (by rfl) (by rfl) (by rfl) (by rfl)
    (by rw [UInt32.toNat_ofNat_of_lt' hSizeU32, UInt32.toNat_ofNat_of_lt' hCapU32]; exact hLe)
    hInHdr hFlags hRc ?_
  have hPtr : (idx + (UInt32.ofNat headerBytes + dest)).toNat =
      dest.toNat + headerBytes + idx.toNat := by
    have hB : headerBytes = 32 := rfl
    have h1 : (UInt32.ofNat headerBytes + dest).toNat = dest.toNat + headerBytes := by
      rw [UInt32.toNat_add, UInt32.toNat_ofNat_of_lt' (by omega),
        Nat.mod_eq_of_lt (by omega)]; omega
    rw [UInt32.toNat_add, h1, Nat.mod_eq_of_lt (by omega)]; omega
  have hPtrEq : idx + (UInt32.ofNat headerBytes + dest) = dest + UInt32.ofNat headerBytes + idx := by
    rw [UInt32.add_comm (UInt32.ofNat headerBytes) dest, UInt32.add_comm]
  have hBoundWr : ¬ ((dest + UInt32.ofNat headerBytes + idx).toNat + (0 : UInt32).toNat + 4 >
      b.mem.pages * 65536) := by
    rw [← hPtrEq, hPtr]; unfold wasmPageBytes at hInWr; simp; omega
  simp only [Wasm.wp_localGet_cons, Wasm.Locals.get, List.length_cons, List.length_nil,
    show ¬ (8 < 4) by decide, show 8 < 4 + 9 by decide, ↓reduceIte,
    List.getElem?_cons_zero, List.getElem?_cons_succ, show 8 - 4 = 4 by decide]
  apply Wasm.wp_iff_cons rfl; rw [ite_eq_left (by decide)]
  simp only [Wasm.wp_localGet_cons, Wasm.Locals.get, Wasm.wp_const_cons, Wasm.wp_add_cons,
    Wasm.wp_store32_cons, ite_eq_right hBoundWr, UInt32.add_zero, hPtrEq, Wasm.wp_ret_cons,
    List.length_cons, List.length_nil, show 0 < 4 by decide, show 2 < 4 by decide,
    show ¬ (9 < 4) by decide, show 9 < 4 + 9 by decide, ↓reduceIte,
    List.getElem?_cons_zero, List.getElem?_cons_succ, show 9 - 4 = 5 by decide,
    FunctionBodyPost, hNP, hNR, List.drop_succ_cons, List.drop_zero, List.take_succ_cons,
    List.take_zero, List.nil_append]
  exact ⟨trivial, rfl⟩

/-- `ByteArray.usetUInt32LE` (trusted, shared/persistent copy): allocates exact `(size, size)`,
copies bytes via `copyBytes`, writes 4 LE bytes, calls `releaseConsumed(dest)` and
`retypeObject(newAddr)`, and returns `newAddr`. -/
theorem usetUInt32LE_copy_runs {sm : Fir.Wasm.Module} {n : Wasm.Module}
    {fIdx allocIdx copyIdx relIdx retIdx : Nat} {gf : Wasm.Function}
    {b b1 b2 b3 : Wasm.Store Unit} {dest newAddr idx val proof flags rc : UInt32}
    {size cap : Nat} {tail : List Wasm.Value}
    (hClosed : n.imports = [])
    (hAllocCall : FirTalos.callIndex? sm (.declaration ResidentByteArray.allocateName) = some allocIdx)
    (hCopyCall : FirTalos.callIndex? sm (.declaration ResidentByteArray.copyBytesName) = some copyIdx)
    (hRelCall : FirTalos.callIndex? sm (.declaration ResidentByteArray.releaseConsumedName) = some relIdx)
    (hRetCall : FirTalos.callIndex? sm (.declaration ResidentByteArray.retypeObjectName) = some retIdx)
    (hAdapt : FirTalos.function sm usetUInt32LETrusted = .ok gf)
    (hFound : n.funcs[fIdx]? = some gf)
    (hSizeU32 : size < UInt32.size) (hCapU32 : cap < UInt32.size)
    (hInHdr : dest.toNat + headerBytes ≤ b.mem.pages * wasmPageBytes)
    (hFlags : b.mem.read32 (dest + UInt32.ofNat headerFlagsOffset) = flags)
    (hRc : b.mem.read32 (dest + UInt32.ofNat headerRefCountOffset) = rc)
    (hSz : b.mem.read32 (dest + UInt32.ofNat headerAux1Offset) = UInt32.ofNat size)
    (hCap : b.mem.read32 (dest + UInt32.ofNat headerAux2Offset) = UInt32.ofNat cap)
    (hNoReuse : cap < size ∨ flags ≠ liveFlag ∨ rc ≠ 1)
    (hAllocRun : Wasm.TerminatesWith {} n allocIdx b
      [.i32 (UInt32.ofNat size), .i32 (UInt32.ofNat size)]
      (fun st' vs => st' = b1 ∧ vs = [.i32 newAddr]))
    (hCopyRun : Wasm.TerminatesWith {} n copyIdx b1
      [.i32 (UInt32.ofNat size), .i32 (UInt32.ofNat headerBytes + dest),
       .i32 (UInt32.ofNat headerBytes + newAddr)]
      (fun st' vs => st' = b2 ∧ vs = []))
    (hInWr : newAddr.toNat + headerBytes + idx.toNat + 4 ≤ b2.mem.pages * wasmPageBytes)
    (hU32Wr : newAddr.toNat + headerBytes + idx.toNat ≤ UInt32.size - 4)
    (hRelRun : Wasm.TerminatesWith {} n relIdx
      { b2 with mem := b2.mem.write32 (newAddr + UInt32.ofNat headerBytes + idx) val }
      [.i32 dest] (fun st' vs => st' = b3 ∧ vs = []))
    (hRetRun : Wasm.TerminatesWith {} n retIdx b3 [.i32 newAddr]
      (fun st' vs => st' = b3 ∧ vs = [.i32 newAddr])) :
    Wasm.TerminatesWith {} n fIdx b
      ([.i32 proof, .i32 val, .i32 idx, .i32 dest] ++ tail)
      (fun b' out => b' = b3 ∧ out = .i32 newAddr :: tail) := by
  have hBody : gf.body = ([
      .localGet 0, .load32 (UInt32.ofNat headerAux1Offset), .localSet 5,
      .localGet 0, .load32 (UInt32.ofNat headerAux2Offset), .localSet 6,
      .localGet 1, .extendUI32, .wrapI64, .localSet 9,
      .localGet 5, .localSet 7, .const 0, .localSet 8] ++
      selectReusableProg 0 6 7 8 ++ [
      .localGet 8,
      .iff 0 0
        [.localGet 0, .const (UInt32.ofNat headerBytes), .add, .localGet 9, .add,
         .localGet 2, .store32 0, .localGet 0, .ret]
        [.localGet 5, .localGet 5, .call allocIdx, .localSet 4,
         .localGet 4, .const (UInt32.ofNat headerBytes), .add,
         .localGet 0, .const (UInt32.ofNat headerBytes), .add,
         .localGet 5, .call copyIdx,
         .localGet 4, .const (UInt32.ofNat headerBytes), .add, .localGet 9, .add,
         .localGet 2, .store32 0,
         .localGet 0, .call relIdx, .localGet 4, .call retIdx, .ret]]) ++
      FirTalos.functionTerminal sm usetUInt32LETrusted :=
    adapted_ba_body
      [(ResidentByteArray.allocateName, allocIdx), (ResidentByteArray.copyBytesName, copyIdx),
       (ResidentByteArray.releaseConsumedName, relIdx), (ResidentByteArray.retypeObjectName, retIdx)]
      hAdapt (by intro p hp; simp only [List.mem_cons, List.not_mem_nil, or_false] at hp
                 rcases hp with rfl | rfl | rfl | rfl <;> assumption) rfl
  have hSig := FirTalos.Correctness.function_preserves_signature hAdapt
  have hNP : gf.numParams = 4 := by simp [Wasm.Function.numParams, hSig.1, usetUInt32LETrusted, wideSetFunctionFor]
  have hNR : gf.results.length = 1 := by simp [hSig.2.2, usetUInt32LETrusted, wideSetFunctionFor]
  have hLoc : gf.locals = [.i32, .i32, .i32, .i32, .i32, .i32, .i32, .i32, .i32] := by
    simp [hSig.2.1, usetUInt32LETrusted, wideSetFunctionFor, FirTalos.abiKind, FirTalos.valueType, AbiKind.valueType]
  refine terminatesWith_of_wp_closed hClosed hFound ?_
  rw [hBody]
  have hInitEq : gf.toLocals (([Wasm.Value.i32 proof, Wasm.Value.i32 val, Wasm.Value.i32 idx, Wasm.Value.i32 dest] ++ tail).take gf.numParams).reverse =
      { params := [.i32 dest, .i32 idx, .i32 val, .i32 proof],
        locals := [.i32 0, .i32 0, .i32 0, .i32 0, .i32 0, .i32 0, .i32 0, .i32 0, .i32 0],
        values := [] } := by
    simp [Wasm.Function.toLocals, hNP, hLoc, Wasm.ValueType.zero]
  rw [hInitEq]
  have hU : UInt32.size = 4294967296 := rfl
  have hWrap : UInt32.ofNat ((UInt64.ofNat idx.toNat).toNat % 2 ^ 32) = idx := by
    apply UInt32.toNat_inj.mp
    have hLt := UInt32.toNat_lt idx
    rw [UInt64.toNat_ofNat_of_lt' (by unfold UInt64.size; omega),
      Nat.mod_eq_of_lt (by omega), UInt32.toNat_ofNat_of_lt' hLt]
  have hB20 : ¬ (dest.toNat + (UInt32.ofNat headerAux1Offset).toNat + 4 > b.mem.pages * 65536) := by
    unfold wasmPageBytes headerBytes headerAux1Offset at *; simp; omega
  have hB24 : ¬ (dest.toNat + (UInt32.ofNat headerAux2Offset).toNat + 4 > b.mem.pages * 65536) := by
    unfold wasmPageBytes headerBytes headerAux2Offset at *; simp; omega
  simp only [List.append_assoc, List.cons_append, Wasm.wp_localGet_cons, Wasm.Locals.get,
    Wasm.wp_load32_cons, ite_eq_right hB20, ite_eq_right hB24, hSz, hCap,
    Wasm.wp_extendUI32_cons, Wasm.wp_wrapI64_cons, hWrap, Wasm.wp_const_cons,
    Wasm.wp_localSet_cons, Wasm.Locals.set?, List.length_cons, List.length_nil,
    show 0 < 4 by decide, show 1 < 4 by decide, show ¬ (5 < 4) by decide, show 5 < 4 + 9 by decide,
    show ¬ (6 < 4) by decide, show 6 < 4 + 9 by decide, show ¬ (7 < 4) by decide, show 7 < 4 + 9 by decide,
    show ¬ (8 < 4) by decide, show 8 < 4 + 9 by decide, show ¬ (9 < 4) by decide, show 9 < 4 + 9 by decide,
    ↓reduceIte, List.getElem?_cons_zero, List.getElem?_cons_succ, List.set_cons_zero, List.set_cons_succ,
    show 5 - 4 = 1 by decide, show 6 - 4 = 2 by decide, show 7 - 4 = 3 by decide,
    show 8 - 4 = 4 by decide, show 9 - 4 = 5 by decide]
  refine wp_selectReusable_false (by rfl) (by rfl) (by rfl) hInHdr hFlags hRc
    (by rw [UInt32.toNat_ofNat_of_lt' hCapU32, UInt32.toNat_ofNat_of_lt' hSizeU32]; exact hNoReuse) ?_
  simp only [Wasm.wp_localGet_cons, Wasm.Locals.get, List.length_cons, List.length_nil,
    show ¬ (8 < 4) by decide, show 8 < 4 + 9 by decide, ↓reduceIte,
    List.getElem?_cons_zero, List.getElem?_cons_succ, show 8 - 4 = 4 by decide]
  apply Wasm.wp_iff_cons rfl; rw [ite_eq_right (by decide)]
  simp only [Wasm.wp_localGet_cons, Wasm.Locals.get, List.length_cons, List.length_nil,
    show ¬ (5 < 4) by decide, show 5 < 4 + 9 by decide, ↓reduceIte,
    List.getElem?_cons_zero, List.getElem?_cons_succ, show 5 - 4 = 1 by decide]
  refine Wasm.wp_call_tw hAllocRun ?_
  rintro _ _ ⟨rfl, rfl⟩
  simp only [Wasm.wp_localSet_cons, Wasm.Locals.set?, Wasm.wp_localGet_cons, Wasm.Locals.get,
    Wasm.wp_const_cons, Wasm.wp_add_cons, List.length_cons, List.length_nil,
    show 0 < 4 by decide, show ¬ (4 < 4) by decide, show 4 < 4 + 9 by decide,
    show ¬ (5 < 4) by decide, show 5 < 4 + 9 by decide, ↓reduceIte,
    List.getElem?_cons_zero, List.getElem?_cons_succ, List.set_cons_zero,
    Nat.sub_self, show 5 - 4 = 1 by decide]
  refine Wasm.wp_call_tw hCopyRun ?_
  rintro st2 _ ⟨hEq2, rfl⟩; subst st2
  have hPtr : (idx + (UInt32.ofNat headerBytes + newAddr)).toNat =
      newAddr.toNat + headerBytes + idx.toNat := by
    have hB : headerBytes = 32 := rfl
    have h1 : (UInt32.ofNat headerBytes + newAddr).toNat = newAddr.toNat + headerBytes := by
      rw [UInt32.toNat_add, UInt32.toNat_ofNat_of_lt' (by omega),
        Nat.mod_eq_of_lt (by omega)]; omega
    rw [UInt32.toNat_add, h1, Nat.mod_eq_of_lt (by omega)]; omega
  have hPtrEq : idx + (UInt32.ofNat headerBytes + newAddr) = newAddr + UInt32.ofNat headerBytes + idx := by
    rw [UInt32.add_comm (UInt32.ofNat headerBytes) newAddr, UInt32.add_comm]
  have hBoundWr : ¬ ((newAddr + UInt32.ofNat headerBytes + idx).toNat + (0 : UInt32).toNat + 4 >
      b2.mem.pages * 65536) := by
    rw [← hPtrEq, hPtr]; unfold wasmPageBytes at hInWr; simp; omega
  simp only [Wasm.wp_localGet_cons, Wasm.Locals.get, Wasm.wp_const_cons, Wasm.wp_add_cons,
    Wasm.wp_store32_cons, ite_eq_right hBoundWr, UInt32.add_zero, hPtrEq,
    List.length_cons, List.length_nil, show 0 < 4 by decide, show 2 < 4 by decide,
    show ¬ (4 < 4) by decide, show 4 < 4 + 9 by decide,
    show ¬ (9 < 4) by decide, show 9 < 4 + 9 by decide, ↓reduceIte,
    List.getElem?_cons_zero, List.getElem?_cons_succ, Nat.sub_self, show 9 - 4 = 5 by decide]
  refine Wasm.wp_call_tw hRelRun ?_
  rintro _ _ ⟨rfl, rfl⟩
  simp only [Wasm.wp_localGet_cons, Wasm.Locals.get, List.length_cons, List.length_nil,
    show ¬ (4 < 4) by decide, show 4 < 4 + 9 by decide, ↓reduceIte,
    List.getElem?_cons_zero, Nat.sub_self]
  refine Wasm.wp_call_tw hRetRun ?_
  rintro _ _ ⟨rfl, rfl⟩
  simp only [Wasm.wp_ret_cons, FunctionBodyPost, hNP, hNR, List.drop_succ_cons, List.drop_zero,
    List.take_succ_cons, List.take_zero, List.nil_append]
  exact ⟨trivial, rfl⟩

/-- `ByteArray.usetUInt64LE` (trusted, exclusive reuse): writes 8 little-endian bytes in-place at
`dest + headerBytes + idx` and returns `dest`. -/
theorem usetUInt64LE_reuse_runs {sm : Fir.Wasm.Module} {n : Wasm.Module}
    {fIdx allocIdx copyIdx relIdx retIdx : Nat} {gf : Wasm.Function}
    {b : Wasm.Store Unit} {dest idx proof : UInt32} {val : UInt64} {size cap : Nat}
    {tail : List Wasm.Value}
    (hClosed : n.imports = [])
    (hAllocCall : FirTalos.callIndex? sm (.declaration ResidentByteArray.allocateName) = some allocIdx)
    (hCopyCall : FirTalos.callIndex? sm (.declaration ResidentByteArray.copyBytesName) = some copyIdx)
    (hRelCall : FirTalos.callIndex? sm (.declaration ResidentByteArray.releaseConsumedName) = some relIdx)
    (hRetCall : FirTalos.callIndex? sm (.declaration ResidentByteArray.retypeObjectName) = some retIdx)
    (hAdapt : FirTalos.function sm usetUInt64LETrusted = .ok gf)
    (hFound : n.funcs[fIdx]? = some gf)
    (hSizeU32 : size < UInt32.size) (hCapU32 : cap < UInt32.size) (hLe : size ≤ cap)
    (hInHdr : dest.toNat + headerBytes ≤ b.mem.pages * wasmPageBytes)
    (hFlags : b.mem.read32 (dest + UInt32.ofNat headerFlagsOffset) = liveFlag)
    (hRc : b.mem.read32 (dest + UInt32.ofNat headerRefCountOffset) = 1)
    (hSz : b.mem.read32 (dest + UInt32.ofNat headerAux1Offset) = UInt32.ofNat size)
    (hCap : b.mem.read32 (dest + UInt32.ofNat headerAux2Offset) = UInt32.ofNat cap)
    (hInWr : dest.toNat + headerBytes + idx.toNat + 8 ≤ b.mem.pages * wasmPageBytes)
    (hU32Wr : dest.toNat + headerBytes + idx.toNat ≤ UInt32.size - 8) :
    Wasm.TerminatesWith {} n fIdx b
      ([.i32 proof, .i64 val, .i32 idx, .i32 dest] ++ tail)
      (fun b' out =>
        b' = { b with mem := b.mem.write64 (dest + UInt32.ofNat headerBytes + idx) val } ∧
        out = .i32 dest :: tail) := by
  have hBody : gf.body = ([
      .localGet 0, .load32 (UInt32.ofNat headerAux1Offset), .localSet 5,
      .localGet 0, .load32 (UInt32.ofNat headerAux2Offset), .localSet 6,
      .localGet 1, .extendUI32, .wrapI64, .localSet 9,
      .localGet 5, .localSet 7, .const 0, .localSet 8] ++
      selectReusableProg 0 6 7 8 ++ [
      .localGet 8,
      .iff 0 0
        [.localGet 0, .const (UInt32.ofNat headerBytes), .add, .localGet 9, .add,
         .localGet 2, .store64 0, .localGet 0, .ret]
        [.localGet 5, .localGet 5, .call allocIdx, .localSet 4,
         .localGet 4, .const (UInt32.ofNat headerBytes), .add,
         .localGet 0, .const (UInt32.ofNat headerBytes), .add,
         .localGet 5, .call copyIdx,
         .localGet 4, .const (UInt32.ofNat headerBytes), .add, .localGet 9, .add,
         .localGet 2, .store64 0,
         .localGet 0, .call relIdx, .localGet 4, .call retIdx, .ret]]) ++
      FirTalos.functionTerminal sm usetUInt64LETrusted :=
    adapted_ba_body
      [(ResidentByteArray.allocateName, allocIdx), (ResidentByteArray.copyBytesName, copyIdx),
       (ResidentByteArray.releaseConsumedName, relIdx), (ResidentByteArray.retypeObjectName, retIdx)]
      hAdapt (by intro p hp; simp only [List.mem_cons, List.not_mem_nil, or_false] at hp
                 rcases hp with rfl | rfl | rfl | rfl <;> assumption) rfl
  have hSig := FirTalos.Correctness.function_preserves_signature hAdapt
  have hNP : gf.numParams = 4 := by simp [Wasm.Function.numParams, hSig.1, usetUInt64LETrusted, wideSetFunctionFor]
  have hNR : gf.results.length = 1 := by simp [hSig.2.2, usetUInt64LETrusted, wideSetFunctionFor]
  have hLoc : gf.locals = [.i32, .i32, .i32, .i32, .i32, .i32, .i32, .i32, .i32] := by
    simp [hSig.2.1, usetUInt64LETrusted, wideSetFunctionFor, FirTalos.abiKind, FirTalos.valueType, AbiKind.valueType]
  refine terminatesWith_of_wp_closed hClosed hFound ?_
  rw [hBody]
  have hInitEq : gf.toLocals (([Wasm.Value.i32 proof, Wasm.Value.i64 val, Wasm.Value.i32 idx, Wasm.Value.i32 dest] ++ tail).take gf.numParams).reverse =
      { params := [.i32 dest, .i32 idx, .i64 val, .i32 proof],
        locals := [.i32 0, .i32 0, .i32 0, .i32 0, .i32 0, .i32 0, .i32 0, .i32 0, .i32 0],
        values := [] } := by
    simp [Wasm.Function.toLocals, hNP, hLoc, Wasm.ValueType.zero]
  rw [hInitEq]
  have hU : UInt32.size = 4294967296 := rfl
  have hWrap : UInt32.ofNat ((UInt64.ofNat idx.toNat).toNat % 2 ^ 32) = idx := by
    apply UInt32.toNat_inj.mp
    have hLt := UInt32.toNat_lt idx
    rw [UInt64.toNat_ofNat_of_lt' (by unfold UInt64.size; omega),
      Nat.mod_eq_of_lt (by omega), UInt32.toNat_ofNat_of_lt' hLt]
  have hB20 : ¬ (dest.toNat + (UInt32.ofNat headerAux1Offset).toNat + 4 > b.mem.pages * 65536) := by
    unfold wasmPageBytes headerBytes headerAux1Offset at *; simp; omega
  have hB24 : ¬ (dest.toNat + (UInt32.ofNat headerAux2Offset).toNat + 4 > b.mem.pages * 65536) := by
    unfold wasmPageBytes headerBytes headerAux2Offset at *; simp; omega
  simp only [List.append_assoc, List.cons_append, Wasm.wp_localGet_cons, Wasm.Locals.get,
    Wasm.wp_load32_cons, ite_eq_right hB20, ite_eq_right hB24, hSz, hCap,
    Wasm.wp_extendUI32_cons, Wasm.wp_wrapI64_cons, hWrap, Wasm.wp_const_cons,
    Wasm.wp_localSet_cons, Wasm.Locals.set?, List.length_cons, List.length_nil,
    show 0 < 4 by decide, show 1 < 4 by decide, show ¬ (5 < 4) by decide, show 5 < 4 + 9 by decide,
    show ¬ (6 < 4) by decide, show 6 < 4 + 9 by decide, show ¬ (7 < 4) by decide, show 7 < 4 + 9 by decide,
    show ¬ (8 < 4) by decide, show 8 < 4 + 9 by decide, show ¬ (9 < 4) by decide, show 9 < 4 + 9 by decide,
    ↓reduceIte, List.getElem?_cons_zero, List.getElem?_cons_succ, List.set_cons_zero, List.set_cons_succ,
    show 5 - 4 = 1 by decide, show 6 - 4 = 2 by decide, show 7 - 4 = 3 by decide,
    show 8 - 4 = 4 by decide, show 9 - 4 = 5 by decide]
  refine wp_selectReusable_true
    (loc' := {
      params := [.i32 dest, .i32 idx, .i64 val, .i32 proof],
      locals := [.i32 0, .i32 (UInt32.ofNat size), .i32 (UInt32.ofNat cap),
        .i32 (UInt32.ofNat size), .i32 1, .i32 idx, .i32 0, .i32 0, .i32 0],
      values := [] })
    (by rfl) (by rfl) (by rfl) (by rfl)
    (by rw [UInt32.toNat_ofNat_of_lt' hSizeU32, UInt32.toNat_ofNat_of_lt' hCapU32]; exact hLe)
    hInHdr hFlags hRc ?_
  have hPtr : (idx + (UInt32.ofNat headerBytes + dest)).toNat =
      dest.toNat + headerBytes + idx.toNat := by
    have hB : headerBytes = 32 := rfl
    have h1 : (UInt32.ofNat headerBytes + dest).toNat = dest.toNat + headerBytes := by
      rw [UInt32.toNat_add, UInt32.toNat_ofNat_of_lt' (by omega),
        Nat.mod_eq_of_lt (by omega)]; omega
    rw [UInt32.toNat_add, h1, Nat.mod_eq_of_lt (by omega)]; omega
  have hPtrEq : idx + (UInt32.ofNat headerBytes + dest) = dest + UInt32.ofNat headerBytes + idx := by
    rw [UInt32.add_comm (UInt32.ofNat headerBytes) dest, UInt32.add_comm]
  have hBoundWr : ¬ ((dest + UInt32.ofNat headerBytes + idx).toNat + (0 : UInt32).toNat + 8 >
      b.mem.pages * 65536) := by
    rw [← hPtrEq, hPtr]; unfold wasmPageBytes at hInWr; simp; omega
  simp only [Wasm.wp_localGet_cons, Wasm.Locals.get, List.length_cons, List.length_nil,
    show ¬ (8 < 4) by decide, show 8 < 4 + 9 by decide, ↓reduceIte,
    List.getElem?_cons_zero, List.getElem?_cons_succ, show 8 - 4 = 4 by decide]
  apply Wasm.wp_iff_cons rfl; rw [ite_eq_left (by decide)]
  simp only [Wasm.wp_localGet_cons, Wasm.Locals.get, Wasm.wp_const_cons, Wasm.wp_add_cons,
    Wasm.wp_store64_cons, ite_eq_right hBoundWr, UInt32.add_zero, hPtrEq, Wasm.wp_ret_cons,
    List.length_cons, List.length_nil, show 0 < 4 by decide, show 2 < 4 by decide,
    show ¬ (9 < 4) by decide, show 9 < 4 + 9 by decide, ↓reduceIte,
    List.getElem?_cons_zero, List.getElem?_cons_succ, show 9 - 4 = 5 by decide,
    FunctionBodyPost, hNP, hNR, List.drop_succ_cons, List.drop_zero, List.take_succ_cons,
    List.take_zero, List.nil_append]
  exact ⟨trivial, rfl⟩

/-- `ByteArray.usetUInt64LE` (trusted, shared/persistent copy): allocates exact `(size, size)`,
copies bytes via `copyBytes`, writes 8 LE bytes, calls `releaseConsumed(dest)` and
`retypeObject(newAddr)`, and returns `newAddr`. -/
theorem usetUInt64LE_copy_runs {sm : Fir.Wasm.Module} {n : Wasm.Module}
    {fIdx allocIdx copyIdx relIdx retIdx : Nat} {gf : Wasm.Function}
    {b b1 b2 b3 : Wasm.Store Unit} {dest newAddr idx proof flags rc : UInt32} {val : UInt64}
    {size cap : Nat} {tail : List Wasm.Value}
    (hClosed : n.imports = [])
    (hAllocCall : FirTalos.callIndex? sm (.declaration ResidentByteArray.allocateName) = some allocIdx)
    (hCopyCall : FirTalos.callIndex? sm (.declaration ResidentByteArray.copyBytesName) = some copyIdx)
    (hRelCall : FirTalos.callIndex? sm (.declaration ResidentByteArray.releaseConsumedName) = some relIdx)
    (hRetCall : FirTalos.callIndex? sm (.declaration ResidentByteArray.retypeObjectName) = some retIdx)
    (hAdapt : FirTalos.function sm usetUInt64LETrusted = .ok gf)
    (hFound : n.funcs[fIdx]? = some gf)
    (hSizeU32 : size < UInt32.size) (hCapU32 : cap < UInt32.size)
    (hInHdr : dest.toNat + headerBytes ≤ b.mem.pages * wasmPageBytes)
    (hFlags : b.mem.read32 (dest + UInt32.ofNat headerFlagsOffset) = flags)
    (hRc : b.mem.read32 (dest + UInt32.ofNat headerRefCountOffset) = rc)
    (hSz : b.mem.read32 (dest + UInt32.ofNat headerAux1Offset) = UInt32.ofNat size)
    (hCap : b.mem.read32 (dest + UInt32.ofNat headerAux2Offset) = UInt32.ofNat cap)
    (hNoReuse : cap < size ∨ flags ≠ liveFlag ∨ rc ≠ 1)
    (hAllocRun : Wasm.TerminatesWith {} n allocIdx b
      [.i32 (UInt32.ofNat size), .i32 (UInt32.ofNat size)]
      (fun st' vs => st' = b1 ∧ vs = [.i32 newAddr]))
    (hCopyRun : Wasm.TerminatesWith {} n copyIdx b1
      [.i32 (UInt32.ofNat size), .i32 (UInt32.ofNat headerBytes + dest),
       .i32 (UInt32.ofNat headerBytes + newAddr)]
      (fun st' vs => st' = b2 ∧ vs = []))
    (hInWr : newAddr.toNat + headerBytes + idx.toNat + 8 ≤ b2.mem.pages * wasmPageBytes)
    (hU32Wr : newAddr.toNat + headerBytes + idx.toNat ≤ UInt32.size - 8)
    (hRelRun : Wasm.TerminatesWith {} n relIdx
      { b2 with mem := b2.mem.write64 (newAddr + UInt32.ofNat headerBytes + idx) val }
      [.i32 dest] (fun st' vs => st' = b3 ∧ vs = []))
    (hRetRun : Wasm.TerminatesWith {} n retIdx b3 [.i32 newAddr]
      (fun st' vs => st' = b3 ∧ vs = [.i32 newAddr])) :
    Wasm.TerminatesWith {} n fIdx b
      ([.i32 proof, .i64 val, .i32 idx, .i32 dest] ++ tail)
      (fun b' out => b' = b3 ∧ out = .i32 newAddr :: tail) := by
  have hBody : gf.body = ([
      .localGet 0, .load32 (UInt32.ofNat headerAux1Offset), .localSet 5,
      .localGet 0, .load32 (UInt32.ofNat headerAux2Offset), .localSet 6,
      .localGet 1, .extendUI32, .wrapI64, .localSet 9,
      .localGet 5, .localSet 7, .const 0, .localSet 8] ++
      selectReusableProg 0 6 7 8 ++ [
      .localGet 8,
      .iff 0 0
        [.localGet 0, .const (UInt32.ofNat headerBytes), .add, .localGet 9, .add,
         .localGet 2, .store64 0, .localGet 0, .ret]
        [.localGet 5, .localGet 5, .call allocIdx, .localSet 4,
         .localGet 4, .const (UInt32.ofNat headerBytes), .add,
         .localGet 0, .const (UInt32.ofNat headerBytes), .add,
         .localGet 5, .call copyIdx,
         .localGet 4, .const (UInt32.ofNat headerBytes), .add, .localGet 9, .add,
         .localGet 2, .store64 0,
         .localGet 0, .call relIdx, .localGet 4, .call retIdx, .ret]]) ++
      FirTalos.functionTerminal sm usetUInt64LETrusted :=
    adapted_ba_body
      [(ResidentByteArray.allocateName, allocIdx), (ResidentByteArray.copyBytesName, copyIdx),
       (ResidentByteArray.releaseConsumedName, relIdx), (ResidentByteArray.retypeObjectName, retIdx)]
      hAdapt (by intro p hp; simp only [List.mem_cons, List.not_mem_nil, or_false] at hp
                 rcases hp with rfl | rfl | rfl | rfl <;> assumption) rfl
  have hSig := FirTalos.Correctness.function_preserves_signature hAdapt
  have hNP : gf.numParams = 4 := by simp [Wasm.Function.numParams, hSig.1, usetUInt64LETrusted, wideSetFunctionFor]
  have hNR : gf.results.length = 1 := by simp [hSig.2.2, usetUInt64LETrusted, wideSetFunctionFor]
  have hLoc : gf.locals = [.i32, .i32, .i32, .i32, .i32, .i32, .i32, .i32, .i32] := by
    simp [hSig.2.1, usetUInt64LETrusted, wideSetFunctionFor, FirTalos.abiKind, FirTalos.valueType, AbiKind.valueType]
  refine terminatesWith_of_wp_closed hClosed hFound ?_
  rw [hBody]
  have hInitEq : gf.toLocals (([Wasm.Value.i32 proof, Wasm.Value.i64 val, Wasm.Value.i32 idx, Wasm.Value.i32 dest] ++ tail).take gf.numParams).reverse =
      { params := [.i32 dest, .i32 idx, .i64 val, .i32 proof],
        locals := [.i32 0, .i32 0, .i32 0, .i32 0, .i32 0, .i32 0, .i32 0, .i32 0, .i32 0],
        values := [] } := by
    simp [Wasm.Function.toLocals, hNP, hLoc, Wasm.ValueType.zero]
  rw [hInitEq]
  have hU : UInt32.size = 4294967296 := rfl
  have hWrap : UInt32.ofNat ((UInt64.ofNat idx.toNat).toNat % 2 ^ 32) = idx := by
    apply UInt32.toNat_inj.mp
    have hLt := UInt32.toNat_lt idx
    rw [UInt64.toNat_ofNat_of_lt' (by unfold UInt64.size; omega),
      Nat.mod_eq_of_lt (by omega), UInt32.toNat_ofNat_of_lt' hLt]
  have hB20 : ¬ (dest.toNat + (UInt32.ofNat headerAux1Offset).toNat + 4 > b.mem.pages * 65536) := by
    unfold wasmPageBytes headerBytes headerAux1Offset at *; simp; omega
  have hB24 : ¬ (dest.toNat + (UInt32.ofNat headerAux2Offset).toNat + 4 > b.mem.pages * 65536) := by
    unfold wasmPageBytes headerBytes headerAux2Offset at *; simp; omega
  simp only [List.append_assoc, List.cons_append, Wasm.wp_localGet_cons, Wasm.Locals.get,
    Wasm.wp_load32_cons, ite_eq_right hB20, ite_eq_right hB24, hSz, hCap,
    Wasm.wp_extendUI32_cons, Wasm.wp_wrapI64_cons, hWrap, Wasm.wp_const_cons,
    Wasm.wp_localSet_cons, Wasm.Locals.set?, List.length_cons, List.length_nil,
    show 0 < 4 by decide, show 1 < 4 by decide, show ¬ (5 < 4) by decide, show 5 < 4 + 9 by decide,
    show ¬ (6 < 4) by decide, show 6 < 4 + 9 by decide, show ¬ (7 < 4) by decide, show 7 < 4 + 9 by decide,
    show ¬ (8 < 4) by decide, show 8 < 4 + 9 by decide, show ¬ (9 < 4) by decide, show 9 < 4 + 9 by decide,
    ↓reduceIte, List.getElem?_cons_zero, List.getElem?_cons_succ, List.set_cons_zero, List.set_cons_succ,
    show 5 - 4 = 1 by decide, show 6 - 4 = 2 by decide, show 7 - 4 = 3 by decide,
    show 8 - 4 = 4 by decide, show 9 - 4 = 5 by decide]
  refine wp_selectReusable_false (by rfl) (by rfl) (by rfl) hInHdr hFlags hRc
    (by rw [UInt32.toNat_ofNat_of_lt' hCapU32, UInt32.toNat_ofNat_of_lt' hSizeU32]; exact hNoReuse) ?_
  simp only [Wasm.wp_localGet_cons, Wasm.Locals.get, List.length_cons, List.length_nil,
    show ¬ (8 < 4) by decide, show 8 < 4 + 9 by decide, ↓reduceIte,
    List.getElem?_cons_zero, List.getElem?_cons_succ, show 8 - 4 = 4 by decide]
  apply Wasm.wp_iff_cons rfl; rw [ite_eq_right (by decide)]
  simp only [Wasm.wp_localGet_cons, Wasm.Locals.get, List.length_cons, List.length_nil,
    show ¬ (5 < 4) by decide, show 5 < 4 + 9 by decide, ↓reduceIte,
    List.getElem?_cons_zero, List.getElem?_cons_succ, show 5 - 4 = 1 by decide]
  refine Wasm.wp_call_tw hAllocRun ?_
  rintro _ _ ⟨rfl, rfl⟩
  simp only [Wasm.wp_localSet_cons, Wasm.Locals.set?, Wasm.wp_localGet_cons, Wasm.Locals.get,
    Wasm.wp_const_cons, Wasm.wp_add_cons, List.length_cons, List.length_nil,
    show 0 < 4 by decide, show ¬ (4 < 4) by decide, show 4 < 4 + 9 by decide,
    show ¬ (5 < 4) by decide, show 5 < 4 + 9 by decide, ↓reduceIte,
    List.getElem?_cons_zero, List.getElem?_cons_succ, List.set_cons_zero,
    Nat.sub_self, show 5 - 4 = 1 by decide]
  refine Wasm.wp_call_tw hCopyRun ?_
  rintro st2 _ ⟨hEq2, rfl⟩; subst st2
  have hPtr : (idx + (UInt32.ofNat headerBytes + newAddr)).toNat =
      newAddr.toNat + headerBytes + idx.toNat := by
    have hB : headerBytes = 32 := rfl
    have h1 : (UInt32.ofNat headerBytes + newAddr).toNat = newAddr.toNat + headerBytes := by
      rw [UInt32.toNat_add, UInt32.toNat_ofNat_of_lt' (by omega),
        Nat.mod_eq_of_lt (by omega)]; omega
    rw [UInt32.toNat_add, h1, Nat.mod_eq_of_lt (by omega)]; omega
  have hPtrEq : idx + (UInt32.ofNat headerBytes + newAddr) = newAddr + UInt32.ofNat headerBytes + idx := by
    rw [UInt32.add_comm (UInt32.ofNat headerBytes) newAddr, UInt32.add_comm]
  have hBoundWr : ¬ ((newAddr + UInt32.ofNat headerBytes + idx).toNat + (0 : UInt32).toNat + 8 >
      b2.mem.pages * 65536) := by
    rw [← hPtrEq, hPtr]; unfold wasmPageBytes at hInWr; simp; omega
  simp only [Wasm.wp_localGet_cons, Wasm.Locals.get, Wasm.wp_const_cons, Wasm.wp_add_cons,
    Wasm.wp_store64_cons, ite_eq_right hBoundWr, UInt32.add_zero, hPtrEq,
    List.length_cons, List.length_nil, show 0 < 4 by decide, show 2 < 4 by decide,
    show ¬ (4 < 4) by decide, show 4 < 4 + 9 by decide,
    show ¬ (9 < 4) by decide, show 9 < 4 + 9 by decide, ↓reduceIte,
    List.getElem?_cons_zero, List.getElem?_cons_succ, Nat.sub_self, show 9 - 4 = 5 by decide]
  refine Wasm.wp_call_tw hRelRun ?_
  rintro _ _ ⟨rfl, rfl⟩
  simp only [Wasm.wp_localGet_cons, Wasm.Locals.get, List.length_cons, List.length_nil,
    show ¬ (4 < 4) by decide, show 4 < 4 + 9 by decide, ↓reduceIte,
    List.getElem?_cons_zero, Nat.sub_self]
  refine Wasm.wp_call_tw hRetRun ?_
  rintro _ _ ⟨rfl, rfl⟩
  simp only [Wasm.wp_ret_cons, FunctionBodyPost, hNP, hNR, List.drop_succ_cons, List.drop_zero,
    List.take_succ_cons, List.take_zero, List.nil_append]
  exact ⟨trivial, rfl⟩

/-! ### 5c: `ByteArray.push` (exclusive reuse, grow/copy, and marked OOM trap) -/

private theorem pushTrusted_body {sm : Fir.Wasm.Module} {gf : Wasm.Function}
    {oomIdx allocIdx copyIdx relIdx retIdx : Nat}
    (hOomCall : FirTalos.callIndex? sm (.declaration ResidentAllocator.oomTrapName) = some oomIdx)
    (hAllocCall : FirTalos.callIndex? sm (.declaration ResidentByteArray.allocateName) = some allocIdx)
    (hCopyCall : FirTalos.callIndex? sm (.declaration ResidentByteArray.copyBytesName) = some copyIdx)
    (hRelCall : FirTalos.callIndex? sm (.declaration ResidentByteArray.releaseConsumedName) = some relIdx)
    (hRetCall : FirTalos.callIndex? sm (.declaration ResidentByteArray.retypeObjectName) = some retIdx)
    (hAdapt : FirTalos.function sm pushTrusted = .ok gf) :
    gf.body = ([
      .const 1, .localSet 7,
      .localGet 0, .load32 (UInt32.ofNat headerAux1Offset), .localSet 3,
      .localGet 0, .load32 (UInt32.ofNat headerAux2Offset), .localSet 4,
      .localGet 3, .localGet 7, .add, .localSet 5,
      .localGet 5, .localGet 3, .ltU, .iff 0 0 [.call oomIdx] [],
      .localGet 7, .const 0, .eq, .iff 0 0 [.localGet 0, .ret] [],
      .const 0, .localSet 8] ++
      selectReusableProg 0 4 5 8 ++ [
      .localGet 8, .iff 0 0 [] (adaptedSelectDoubledCapacity pushTrusted oomIdx),
      .localGet 8,
      .iff 0 0
        [.localGet 0, .const (UInt32.ofNat headerBytes), .add, .localGet 3, .add,
         .localGet 1, .store8 0,
         .localGet 0, .const 0, .add, .localGet 5, .store32 (UInt32.ofNat headerAux1Offset),
         .localGet 0, .ret]
        [.localGet 5, .localGet 6, .call allocIdx, .localSet 2,
         .localGet 2, .const (UInt32.ofNat headerBytes), .add,
         .localGet 0, .const (UInt32.ofNat headerBytes), .add,
         .localGet 3, .call copyIdx,
         .localGet 2, .const (UInt32.ofNat headerBytes), .add, .localGet 3, .add,
         .localGet 1, .store8 0,
         .localGet 0, .call relIdx, .localGet 2, .call retIdx, .ret]]) ++
      FirTalos.functionTerminal sm pushTrusted :=
  adapted_ba_body
    [(ResidentAllocator.oomTrapName, oomIdx), (ResidentByteArray.allocateName, allocIdx),
     (ResidentByteArray.copyBytesName, copyIdx), (ResidentByteArray.releaseConsumedName, relIdx),
     (ResidentByteArray.retypeObjectName, retIdx)]
    hAdapt (by intro p hp; simp only [List.mem_cons, List.not_mem_nil, or_false] at hp
               rcases hp with rfl | rfl | rfl | rfl | rfl <;> assumption) rfl

/-- `ByteArray.push` (trusted, exclusive reuse): appends `val` at `dest + headerBytes + size`,
updates `aux1 := size + 1`, and returns `dest`. -/
theorem push_reuse_runs {sm : Fir.Wasm.Module} {n : Wasm.Module}
    {fIdx oomIdx allocIdx copyIdx relIdx retIdx : Nat} {gf : Wasm.Function}
    {b : Wasm.Store Unit} {dest : UInt32} {val : UInt8} {size cap : Nat}
    {tail : List Wasm.Value}
    (hClosed : n.imports = [])
    (hOomCall : FirTalos.callIndex? sm (.declaration ResidentAllocator.oomTrapName) = some oomIdx)
    (hAllocCall : FirTalos.callIndex? sm (.declaration ResidentByteArray.allocateName) = some allocIdx)
    (hCopyCall : FirTalos.callIndex? sm (.declaration ResidentByteArray.copyBytesName) = some copyIdx)
    (hRelCall : FirTalos.callIndex? sm (.declaration ResidentByteArray.releaseConsumedName) = some relIdx)
    (hRetCall : FirTalos.callIndex? sm (.declaration ResidentByteArray.retypeObjectName) = some retIdx)
    (hAdapt : FirTalos.function sm pushTrusted = .ok gf)
    (hFound : n.funcs[fIdx]? = some gf)
    (hSizeCap : size + 1 ≤ cap) (hCapU32 : cap < UInt32.size)
    (hInHdr : dest.toNat + headerBytes ≤ b.mem.pages * wasmPageBytes)
    (hFlags : b.mem.read32 (dest + UInt32.ofNat headerFlagsOffset) = liveFlag)
    (hRc : b.mem.read32 (dest + UInt32.ofNat headerRefCountOffset) = 1)
    (hSz : b.mem.read32 (dest + UInt32.ofNat headerAux1Offset) = UInt32.ofNat size)
    (hCap : b.mem.read32 (dest + UInt32.ofNat headerAux2Offset) = UInt32.ofNat cap)
    (hInWr : dest.toNat + headerBytes + size + 1 ≤ b.mem.pages * wasmPageBytes)
    (hU32Wr : dest.toNat + headerBytes + size < UInt32.size) :
    Wasm.TerminatesWith {} n fIdx b
      ([.i32 val.toUInt32, .i32 dest] ++ tail)
      (fun b' out =>
        b' = { b with mem := ((b.mem.write8 (dest + UInt32.ofNat headerBytes + UInt32.ofNat size) val).write32
            (dest + UInt32.ofNat headerAux1Offset) (UInt32.ofNat (size + 1))) } ∧
        out = .i32 dest :: tail) := by
  have hSig := FirTalos.Correctness.function_preserves_signature hAdapt
  have hNP : gf.numParams = 2 := by simp [Wasm.Function.numParams, hSig.1, pushTrusted, pushFunctionFor]
  have hNR : gf.results.length = 1 := by simp [hSig.2.2, pushTrusted, pushFunctionFor]
  have hLoc : gf.locals = [.i32, .i32, .i32, .i32, .i32, .i32, .i32, .i32, .i32, .i32] := by
    simp [hSig.2.1, pushTrusted, pushFunctionFor, FirTalos.abiKind, FirTalos.valueType, AbiKind.valueType]
  refine terminatesWith_of_wp_closed hClosed hFound ?_
  rw [pushTrusted_body hOomCall hAllocCall hCopyCall hRelCall hRetCall hAdapt]
  have hInitEq : gf.toLocals (([Wasm.Value.i32 val.toUInt32, Wasm.Value.i32 dest] ++ tail).take gf.numParams).reverse =
      { params := [.i32 dest, .i32 val.toUInt32],
        locals := [.i32 0, .i32 0, .i32 0, .i32 0, .i32 0, .i32 0, .i32 0, .i32 0, .i32 0, .i32 0],
        values := [] } := by
    simp [Wasm.Function.toLocals, hNP, hLoc, Wasm.ValueType.zero]
  rw [hInitEq]
  have hU : UInt32.size = 4294967296 := rfl
  have hAdd1 : (1 : UInt32) + UInt32.ofNat size = UInt32.ofNat (size + 1) := by
    apply UInt32.toNat_inj.mp
    rw [UInt32.toNat_add, UInt32.toNat_ofNat_of_lt' (by omega), UInt32.toNat_ofNat_of_lt' (by omega),
      show (1 : UInt32).toNat = 1 by decide, Nat.mod_eq_of_lt (by omega)]; omega
  have hNoOv : ¬ (UInt32.ofNat (size + 1) < UInt32.ofNat size) := by
    change ¬ ((UInt32.ofNat (size + 1)).toNat < (UInt32.ofNat size).toNat)
    rw [UInt32.toNat_ofNat_of_lt' (by omega), UInt32.toNat_ofNat_of_lt' (by omega)]; omega
  have hB20 : ¬ (dest.toNat + (UInt32.ofNat headerAux1Offset).toNat + 4 > b.mem.pages * 65536) := by
    unfold wasmPageBytes headerBytes headerAux1Offset at *; simp; omega
  have hB24 : ¬ (dest.toNat + (UInt32.ofNat headerAux2Offset).toNat + 4 > b.mem.pages * 65536) := by
    unfold wasmPageBytes headerBytes headerAux2Offset at *; simp; omega
  simp only [List.append_assoc, List.cons_append, Wasm.wp_const_cons, Wasm.wp_localSet_cons,
    Wasm.Locals.set?, Wasm.wp_localGet_cons, Wasm.Locals.get, Wasm.wp_load32_cons,
    ite_eq_right hB20, ite_eq_right hB24, hSz, hCap, Wasm.wp_add_cons, hAdd1, Wasm.wp_ltU_cons,
    List.length_cons, List.length_nil, show 0 < 2 by decide,
    show ¬ (3 < 2) by decide, show 3 < 2 + 10 by decide,
    show ¬ (4 < 2) by decide, show 4 < 2 + 10 by decide,
    show ¬ (5 < 2) by decide, show 5 < 2 + 10 by decide,
    show ¬ (7 < 2) by decide, show 7 < 2 + 10 by decide, ↓reduceIte,
    List.getElem?_cons_zero, List.getElem?_cons_succ, List.set_cons_zero, List.set_cons_succ,
    show 3 - 2 = 1 by decide, show 4 - 2 = 2 by decide, show 5 - 2 = 3 by decide,
    show 7 - 2 = 5 by decide]
  apply Wasm.wp_iff_cons rfl; rw [ite_eq_right (by simp only [hNoOv, ↓reduceIte]; decide)]; rw [Wasm.wp_nil]; dsimp only
  simp only [List.take_zero, List.drop_zero, List.nil_append, Wasm.wp_localGet_cons, Wasm.Locals.get,
    Wasm.wp_const_cons, Wasm.wp_eq_cons, List.length_cons, List.length_nil,
    show ¬ (7 < 2) by decide, show 7 < 2 + 10 by decide, ↓reduceIte,
    List.getElem?_cons_zero, List.getElem?_cons_succ, show 7 - 2 = 5 by decide]
  apply Wasm.wp_iff_cons rfl; rw [ite_eq_right (by decide)]; rw [Wasm.wp_nil]; dsimp only
  simp only [List.take_zero, List.drop_zero, List.nil_append, Wasm.wp_const_cons,
    Wasm.wp_localSet_cons, Wasm.Locals.set?, List.length_cons, List.length_nil,
    show ¬ (8 < 2) by decide, show 8 < 2 + 10 by decide, ↓reduceIte,
    List.set_cons_zero, List.set_cons_succ, show 8 - 2 = 6 by decide]
  refine wp_selectReusable_true
    (loc' := {
      params := [.i32 dest, .i32 val.toUInt32],
      locals := [.i32 0, .i32 (UInt32.ofNat size), .i32 (UInt32.ofNat cap),
        .i32 (UInt32.ofNat (size + 1)), .i32 0, .i32 1, .i32 1, .i32 0, .i32 0, .i32 0],
      values := [] })
    (by rfl) (by rfl) (by rfl) (by rfl)
    (by rw [UInt32.toNat_ofNat_of_lt' (by omega), UInt32.toNat_ofNat_of_lt' hCapU32]; exact hSizeCap)
    hInHdr hFlags hRc ?_
  simp only [Wasm.wp_localGet_cons, Wasm.Locals.get, List.length_cons, List.length_nil,
    show ¬ (8 < 2) by decide, show 8 < 2 + 10 by decide, ↓reduceIte,
    List.getElem?_cons_zero, List.getElem?_cons_succ, show 8 - 2 = 6 by decide]
  apply Wasm.wp_iff_cons rfl; rw [ite_eq_left (by decide)]; rw [Wasm.wp_nil]; dsimp only
  simp only [List.take_zero, List.drop_zero, List.nil_append, Wasm.wp_localGet_cons, Wasm.Locals.get,
    List.length_cons, List.length_nil, show ¬ (8 < 2) by decide, show 8 < 2 + 10 by decide, ↓reduceIte,
    List.getElem?_cons_zero, List.getElem?_cons_succ, show 8 - 2 = 6 by decide]
  apply Wasm.wp_iff_cons rfl; rw [ite_eq_left (by decide)]
  have hPtr : (UInt32.ofNat size + (UInt32.ofNat headerBytes + dest)).toNat =
      dest.toNat + headerBytes + size := by
    have hB : headerBytes = 32 := rfl
    have h1 : (UInt32.ofNat headerBytes + dest).toNat = dest.toNat + headerBytes := by
      rw [UInt32.toNat_add, UInt32.toNat_ofNat_of_lt' (by omega),
        Nat.mod_eq_of_lt (by omega)]; omega
    rw [UInt32.toNat_add, h1, UInt32.toNat_ofNat_of_lt' (by omega), Nat.mod_eq_of_lt (by omega)]; omega
  have hPtrEq : UInt32.ofNat size + (UInt32.ofNat headerBytes + dest) =
      dest + UInt32.ofNat headerBytes + UInt32.ofNat size := by
    rw [UInt32.add_comm (UInt32.ofNat headerBytes) dest, UInt32.add_comm]
  have hBoundWr : ¬ ((dest + UInt32.ofNat headerBytes + UInt32.ofNat size).toNat + (0 : UInt32).toNat + 1 >
      b.mem.pages * 65536) := by
    rw [← hPtrEq, hPtr]; unfold wasmPageBytes at hInWr; simp; omega
  have hValRt : val.toUInt32.toUInt8 = val := by apply UInt8.toNat_inj.mp; simp
  have hWr8Pages : ∀ (m : Wasm.Mem) a v, (m.write8 a v).pages = m.pages := fun _ _ _ => rfl
  simp only [Wasm.wp_localGet_cons, Wasm.Locals.get, Wasm.wp_const_cons, Wasm.wp_add_cons,
    UInt32.zero_add, Wasm.wp_store8_cons, ite_eq_right hBoundWr, UInt32.add_zero, hPtrEq, hValRt,
    Wasm.wp_store32_cons, hWr8Pages, ite_eq_right hB20, Wasm.wp_ret_cons,
    List.length_cons, List.length_nil, show 0 < 2 by decide, show 1 < 2 by decide,
    show ¬ (3 < 2) by decide, show 3 < 2 + 10 by decide,
    show ¬ (5 < 2) by decide, show 5 < 2 + 10 by decide, ↓reduceIte,
    List.getElem?_cons_zero, List.getElem?_cons_succ,
    show 3 - 2 = 1 by decide, show 5 - 2 = 3 by decide,
    FunctionBodyPost, hNP, hNR, List.drop_succ_cons, List.drop_zero, List.take_succ_cons,
    List.take_zero, List.nil_append]
  exact ⟨trivial, rfl⟩

/-- `ByteArray.push` (trusted, shared/grow path): allocates with the emitter's clamped doubled
capacity, copies
prefix bytes via `copyBytes`, writes `val` at `newAddr + headerBytes + size`, releases `dest`,
retypes `newAddr`, and returns `newAddr`. -/
theorem push_grow_runs {sm : Fir.Wasm.Module} {n : Wasm.Module}
    {fIdx oomIdx allocIdx copyIdx relIdx retIdx : Nat} {gf : Wasm.Function}
    {b b1 b2 b3 : Wasm.Store Unit} {dest newAddr flags rc : UInt32} {val : UInt8}
    {size cap : Nat} {tail : List Wasm.Value}
    (hClosed : n.imports = [])
    (hOomCall : FirTalos.callIndex? sm (.declaration ResidentAllocator.oomTrapName) = some oomIdx)
    (hAllocCall : FirTalos.callIndex? sm (.declaration ResidentByteArray.allocateName) = some allocIdx)
    (hCopyCall : FirTalos.callIndex? sm (.declaration ResidentByteArray.copyBytesName) = some copyIdx)
    (hRelCall : FirTalos.callIndex? sm (.declaration ResidentByteArray.releaseConsumedName) = some relIdx)
    (hRetCall : FirTalos.callIndex? sm (.declaration ResidentByteArray.retypeObjectName) = some retIdx)
    (hAdapt : FirTalos.function sm pushTrusted = .ok gf)
    (hFound : n.funcs[fIdx]? = some gf)
    (hRequiredLeMax : size + 1 ≤ ResidentContainerLayout.maxContainerBytes)
    (hCapU32 : cap < UInt32.size)
    (hInHdr : dest.toNat + headerBytes ≤ b.mem.pages * wasmPageBytes)
    (hFlags : b.mem.read32 (dest + UInt32.ofNat headerFlagsOffset) = flags)
    (hRc : b.mem.read32 (dest + UInt32.ofNat headerRefCountOffset) = rc)
    (hSz : b.mem.read32 (dest + UInt32.ofNat headerAux1Offset) = UInt32.ofNat size)
    (hCap : b.mem.read32 (dest + UInt32.ofNat headerAux2Offset) = UInt32.ofNat cap)
    (hNoReuse : cap < size + 1 ∨ flags ≠ liveFlag ∨ rc ≠ 1)
    (hAllocRun : Wasm.TerminatesWith {} n allocIdx b
      [.i32 (UInt32.ofNat (ResidentByteArray.sharedGrowthCapacity (size + 1))),
       .i32 (UInt32.ofNat (size + 1))]
      (fun st' vs => st' = b1 ∧ vs = [.i32 newAddr]))
    (hCopyRun : Wasm.TerminatesWith {} n copyIdx b1
      [.i32 (UInt32.ofNat size), .i32 (UInt32.ofNat headerBytes + dest),
       .i32 (UInt32.ofNat headerBytes + newAddr)]
      (fun st' vs => st' = b2 ∧ vs = []))
    (hInWr : newAddr.toNat + headerBytes + size + 1 ≤ b2.mem.pages * wasmPageBytes)
    (hU32Wr : newAddr.toNat + headerBytes + size < UInt32.size)
    (hRelRun : Wasm.TerminatesWith {} n relIdx
      { b2 with mem := b2.mem.write8 (newAddr + UInt32.ofNat headerBytes + UInt32.ofNat size) val }
      [.i32 dest] (fun st' vs => st' = b3 ∧ vs = []))
    (hRetRun : Wasm.TerminatesWith {} n retIdx b3 [.i32 newAddr]
      (fun st' vs => st' = b3 ∧ vs = [.i32 newAddr])) :
    Wasm.TerminatesWith {} n fIdx b
      ([.i32 val.toUInt32, .i32 dest] ++ tail)
      (fun b' out => b' = b3 ∧ out = .i32 newAddr :: tail) := by
  have hSig := FirTalos.Correctness.function_preserves_signature hAdapt
  have hNP : gf.numParams = 2 := by simp [Wasm.Function.numParams, hSig.1, pushTrusted, pushFunctionFor]
  have hNR : gf.results.length = 1 := by simp [hSig.2.2, pushTrusted, pushFunctionFor]
  have hLoc : gf.locals = [.i32, .i32, .i32, .i32, .i32, .i32, .i32, .i32, .i32, .i32] := by
    simp [hSig.2.1, pushTrusted, pushFunctionFor, FirTalos.abiKind, FirTalos.valueType, AbiKind.valueType]
  refine terminatesWith_of_wp_closed hClosed hFound ?_
  rw [pushTrusted_body hOomCall hAllocCall hCopyCall hRelCall hRetCall hAdapt]
  have hInitEq : gf.toLocals (([Wasm.Value.i32 val.toUInt32, Wasm.Value.i32 dest] ++ tail).take gf.numParams).reverse =
      { params := [.i32 dest, .i32 val.toUInt32],
        locals := [.i32 0, .i32 0, .i32 0, .i32 0, .i32 0, .i32 0, .i32 0, .i32 0, .i32 0, .i32 0],
        values := [] } := by
    simp [Wasm.Function.toLocals, hNP, hLoc, Wasm.ValueType.zero]
  rw [hInitEq]
  have hU : UInt32.size = 4294967296 := rfl
  have hGrowU32 :=
    FirTalos.Binary.ByteArrayTail.doubledRequired_lt_u32 (size + 1) hRequiredLeMax
  have hAdd1 : (1 : UInt32) + UInt32.ofNat size = UInt32.ofNat (size + 1) := by
    apply UInt32.toNat_inj.mp
    rw [UInt32.toNat_add, UInt32.toNat_ofNat_of_lt' (by omega), UInt32.toNat_ofNat_of_lt' (by omega),
      show (1 : UInt32).toNat = 1 by decide, Nat.mod_eq_of_lt (by omega)]; omega
  have hDouble : UInt32.ofNat (size + 1) + UInt32.ofNat (size + 1) = UInt32.ofNat (2 * (size + 1)) := by
    apply UInt32.toNat_inj.mp
    rw [UInt32.toNat_add, UInt32.toNat_ofNat_of_lt' (by omega), UInt32.toNat_ofNat_of_lt' hGrowU32,
      Nat.mod_eq_of_lt (by omega)]; omega
  have hNoOv1 : ¬ (UInt32.ofNat (size + 1) < UInt32.ofNat size) := by
    change ¬ ((UInt32.ofNat (size + 1)).toNat < (UInt32.ofNat size).toNat)
    rw [UInt32.toNat_ofNat_of_lt' (by omega), UInt32.toNat_ofNat_of_lt' (by omega)]; omega
  have hNoOv2 : ¬ (UInt32.ofNat (2 * (size + 1)) < UInt32.ofNat (size + 1)) := by
    change ¬ ((UInt32.ofNat (2 * (size + 1))).toNat < (UInt32.ofNat (size + 1)).toNat)
    rw [UInt32.toNat_ofNat_of_lt' hGrowU32, UInt32.toNat_ofNat_of_lt' (by omega)]; omega
  have hNoReqOom : ¬ (UInt32.ofNat ResidentContainerLayout.maxContainerBytes <
      UInt32.ofNat (size + 1)) := by
    change ¬ ((UInt32.ofNat ResidentContainerLayout.maxContainerBytes).toNat <
      (UInt32.ofNat (size + 1)).toNat)
    rw [UInt32.toNat_ofNat_of_lt' (by unfold ResidentContainerLayout.maxContainerBytes; decide),
      UInt32.toNat_ofNat_of_lt' (by omega)]
    omega
  have hB20 : ¬ (dest.toNat + (UInt32.ofNat headerAux1Offset).toNat + 4 > b.mem.pages * 65536) := by
    unfold wasmPageBytes headerBytes headerAux1Offset at *; simp; omega
  have hB24 : ¬ (dest.toNat + (UInt32.ofNat headerAux2Offset).toNat + 4 > b.mem.pages * 65536) := by
    unfold wasmPageBytes headerBytes headerAux2Offset at *; simp; omega
  simp only [List.append_assoc, List.cons_append, Wasm.wp_const_cons, Wasm.wp_localSet_cons,
    Wasm.Locals.set?, Wasm.wp_localGet_cons, Wasm.Locals.get, Wasm.wp_load32_cons,
    ite_eq_right hB20, ite_eq_right hB24, hSz, hCap, Wasm.wp_add_cons, hAdd1, Wasm.wp_ltU_cons,
    List.length_cons, List.length_nil, show 0 < 2 by decide,
    show ¬ (3 < 2) by decide, show 3 < 2 + 10 by decide,
    show ¬ (4 < 2) by decide, show 4 < 2 + 10 by decide,
    show ¬ (5 < 2) by decide, show 5 < 2 + 10 by decide,
    show ¬ (7 < 2) by decide, show 7 < 2 + 10 by decide, ↓reduceIte,
    List.getElem?_cons_zero, List.getElem?_cons_succ, List.set_cons_zero, List.set_cons_succ,
    show 3 - 2 = 1 by decide, show 4 - 2 = 2 by decide, show 5 - 2 = 3 by decide,
    show 7 - 2 = 5 by decide]
  apply Wasm.wp_iff_cons rfl; rw [ite_eq_right (by simp only [hNoOv1, ↓reduceIte]; decide)]; rw [Wasm.wp_nil]; dsimp only
  simp only [List.take_zero, List.drop_zero, List.nil_append, Wasm.wp_localGet_cons, Wasm.Locals.get,
    Wasm.wp_const_cons, Wasm.wp_eq_cons, List.length_cons, List.length_nil,
    show ¬ (7 < 2) by decide, show 7 < 2 + 10 by decide, ↓reduceIte,
    List.getElem?_cons_zero, List.getElem?_cons_succ, show 7 - 2 = 5 by decide]
  apply Wasm.wp_iff_cons rfl; rw [ite_eq_right (by decide)]; rw [Wasm.wp_nil]; dsimp only
  simp only [List.take_zero, List.drop_zero, List.nil_append, Wasm.wp_const_cons,
    Wasm.wp_localSet_cons, Wasm.Locals.set?, List.length_cons, List.length_nil,
    show ¬ (8 < 2) by decide, show 8 < 2 + 10 by decide, ↓reduceIte,
    List.set_cons_zero, List.set_cons_succ, show 8 - 2 = 6 by decide]
  have hReuseZero :
      ({ params := [.i32 dest, .i32 val.toUInt32],
         locals := [.i32 0, .i32 (UInt32.ofNat size), .i32 (UInt32.ofNat cap),
           .i32 (UInt32.ofNat (size + 1)),
           .i32 (UInt32.ofNat (ResidentByteArray.sharedGrowthCapacity (size + 1))),
           .i32 1, .i32 0, .i32 0, .i32 0, .i32 0], values := [] } : Wasm.Locals).get 8 =
        some (.i32 0) := by rfl
  refine wp_selectReusable_false (by rfl) (by rfl) (by rfl) hInHdr hFlags hRc
    (by rw [UInt32.toNat_ofNat_of_lt' hCapU32, UInt32.toNat_ofNat_of_lt' (by omega)]; exact hNoReuse) ?_
  simp only [Wasm.wp_localGet_cons, hReuseZero]
  apply Wasm.wp_iff_cons rfl; rw [ite_eq_right (by decide)]
  rw [adaptedSelectDoubledCapacity_push]
  wp_run [hNoReqOom]
  apply Wasm.wp_iff_cons rfl
  rw [ite_eq_right (by simp only [hNoReqOom, ↓reduceIte]; decide)]
  rw [Wasm.wp_nil]; dsimp only
  have hClamp : ResidentContainerLayout.maxContainerBytes < 2 * (size + 1) ∨
      2 * (size + 1) ≤ ResidentContainerLayout.maxContainerBytes := by omega
  wp_run [hDouble]
  apply Wasm.wp_iff_cons rfl
  rcases hClamp with hClamp | hNoClamp
  all_goals
    first
    | have hClamp32 : UInt32.ofNat ResidentContainerLayout.maxContainerBytes <
          UInt32.ofNat (2 * (size + 1)) := by
        change (UInt32.ofNat ResidentContainerLayout.maxContainerBytes).toNat <
          (UInt32.ofNat (2 * (size + 1))).toNat
        rw [UInt32.toNat_ofNat_of_lt' (by unfold ResidentContainerLayout.maxContainerBytes; decide),
          UInt32.toNat_ofNat_of_lt' hGrowU32]
        exact hClamp
      have hClamp32Sum : UInt32.ofNat ResidentContainerLayout.maxContainerBytes <
          UInt32.ofNat (size + 1) + UInt32.ofNat (size + 1) := by
        rw [hDouble]
        exact hClamp32
      rw [ite_eq_left (by simp only [hClamp32Sum, ↓reduceIte]; decide)]
      have hGrowthEq : ResidentByteArray.sharedGrowthCapacity (size + 1) =
          ResidentContainerLayout.maxContainerBytes :=
        FirTalos.Binary.ByteArrayTail.sharedGrowthCapacity_eq_max (size + 1) hClamp
      have hGrowthWord : UInt32.ofNat (ResidentByteArray.sharedGrowthCapacity (size + 1)) =
          UInt32.ofNat ResidentContainerLayout.maxContainerBytes := by rw [hGrowthEq]
      rw [← hGrowthWord]
      have hReuseZeroAfterClamp :
          ({ params := [.i32 dest, .i32 val.toUInt32],
             locals := [.i32 0, .i32 (UInt32.ofNat size), .i32 (UInt32.ofNat cap),
               .i32 (UInt32.ofNat (size + 1)),
               .i32 (UInt32.ofNat ResidentContainerLayout.maxContainerBytes), .i32 1,
               .i32 0, .i32 0, .i32 0, .i32 0],
             values := [] } : Wasm.Locals).get 8 = some (.i32 0) := by rfl
      have hReuseZeroAfterClamp' :
          ({ params := [.i32 dest, .i32 val.toUInt32],
             locals := [.i32 0, .i32 (UInt32.ofNat size), .i32 (UInt32.ofNat cap),
               .i32 (UInt32.ofNat (size + 1)),
               .i32 (UInt32.ofNat (ResidentByteArray.sharedGrowthCapacity (size + 1))), .i32 1,
               .i32 0, .i32 0, .i32 0, .i32 0],
             values := [] } : Wasm.Locals).get 8 = some (.i32 0) := by
        rw [hGrowthEq]
        exact hReuseZeroAfterClamp
      have hReuseZeroAfterClampAny (values : List Wasm.Value) :
          ({ params := [.i32 dest, .i32 val.toUInt32],
             locals := [.i32 0, .i32 (UInt32.ofNat size), .i32 (UInt32.ofNat cap),
               .i32 (UInt32.ofNat (size + 1)),
               .i32 (UInt32.ofNat (ResidentByteArray.sharedGrowthCapacity (size + 1))), .i32 1,
               .i32 0, .i32 0, .i32 0, .i32 0], values := values } : Wasm.Locals).get 8 =
            some (.i32 0) := by
        exact hReuseZeroAfterClamp'
      simp only [Wasm.Locals.get] at hReuseZeroAfterClampAny
      simp only [Wasm.wp_const_cons, Wasm.wp_localSet_cons, Wasm.Locals.set?,
        List.set_nil, List.set_cons_zero, List.set_cons_succ,
        List.cons_append, List.length_cons, List.length_nil, show ¬ (8 < 2) by decide,
        show 6 < 2 + 10 by decide, show ¬ (6 < 2) by decide,
        show 8 < 2 + 10 by decide, Nat.reduceAdd, ↓reduceIte,
        show 6 - 2 = 4 by decide]
      repeat' simp only [Wasm.wp_nil]
      rw [hReuseZeroAfterClampAny []]
      simp only [Wasm.wp_nil]
    | have hNoClamp32 : ¬ (UInt32.ofNat ResidentContainerLayout.maxContainerBytes <
          UInt32.ofNat (2 * (size + 1))) := by
        change ¬ (UInt32.ofNat ResidentContainerLayout.maxContainerBytes).toNat <
          (UInt32.ofNat (2 * (size + 1))).toNat
        rw [UInt32.toNat_ofNat_of_lt' (by unfold ResidentContainerLayout.maxContainerBytes; decide),
          UInt32.toNat_ofNat_of_lt' hGrowU32]
        omega
      have hNoClamp32Sum : ¬ (UInt32.ofNat ResidentContainerLayout.maxContainerBytes <
          UInt32.ofNat (size + 1) + UInt32.ofNat (size + 1)) := by
        rw [hDouble]
        exact hNoClamp32
      rw [ite_eq_right (by simp only [hNoClamp32Sum, ↓reduceIte]; decide)]
      have hGrowthEq : ResidentByteArray.sharedGrowthCapacity (size + 1) =
          2 * (size + 1) :=
        FirTalos.Binary.ByteArrayTail.sharedGrowthCapacity_eq_double (size + 1) hNoClamp
      have hGrowthWord : UInt32.ofNat (ResidentByteArray.sharedGrowthCapacity (size + 1)) =
          UInt32.ofNat (size + 1) + UInt32.ofNat (size + 1) := by
        rw [hGrowthEq, ← hDouble]
      rw [← hGrowthWord]
      have hReuseZeroAfterDouble :
          ({ params := [.i32 dest, .i32 val.toUInt32],
             locals := [.i32 0, .i32 (UInt32.ofNat size), .i32 (UInt32.ofNat cap),
               .i32 (UInt32.ofNat (size + 1)),
               .i32 (UInt32.ofNat (ResidentByteArray.sharedGrowthCapacity (size + 1))), .i32 1,
               .i32 0, .i32 0, .i32 0, .i32 0],
             values := [] } : Wasm.Locals).get 8 = some (.i32 0) := by rfl
      have hReuseZeroAfterDouble' :
          ({ params := [.i32 dest, .i32 val.toUInt32],
             locals := [.i32 0, .i32 (UInt32.ofNat size), .i32 (UInt32.ofNat cap),
               .i32 (UInt32.ofNat (size + 1)),
               .i32 (UInt32.ofNat (2 * (size + 1))), .i32 1,
               .i32 0, .i32 0, .i32 0, .i32 0],
             values := [] } : Wasm.Locals).get 8 = some (.i32 0) := by
        rw [hGrowthEq] at hReuseZeroAfterDouble
        exact hReuseZeroAfterDouble
      have hReuseZeroAfterDoubleAny (values : List Wasm.Value) :
          ({ params := [.i32 dest, .i32 val.toUInt32],
             locals := [.i32 0, .i32 (UInt32.ofNat size), .i32 (UInt32.ofNat cap),
               .i32 (UInt32.ofNat (size + 1)),
               .i32 (UInt32.ofNat (ResidentByteArray.sharedGrowthCapacity (size + 1))), .i32 1,
               .i32 0, .i32 0, .i32 0, .i32 0], values := values } : Wasm.Locals).get 8 =
            some (.i32 0) := by
        exact hReuseZeroAfterDouble
      simp only [Wasm.Locals.get] at hReuseZeroAfterDoubleAny
      simp only [Wasm.wp_const_cons, Wasm.wp_localSet_cons, Wasm.Locals.set?,
        List.set_nil, List.set_cons_zero, List.set_cons_succ,
        List.cons_append, List.length_cons, List.length_nil, show ¬ (8 < 2) by decide,
        show 6 < 2 + 10 by decide, show ¬ (6 < 2) by decide,
        show 8 < 2 + 10 by decide, Nat.reduceAdd, ↓reduceIte,
        show 6 - 2 = 4 by decide]
      repeat' simp only [Wasm.wp_nil]
      rw [hReuseZeroAfterDoubleAny []]
      simp only [Wasm.wp_nil]
  all_goals
    simp only [FirTalos.Correctness.FunctionBodyPost, List.take_zero, List.drop_zero,
      List.nil_append, Nat.reduceAdd,
      hNP, hNR, hLoc, Wasm.wp_localGet_cons, Wasm.Locals.get,
      List.length_cons, List.length_nil,
      show ¬ (8 < 2) by decide, show 8 < 2 + 10 by decide, ↓reduceIte,
      List.getElem?_cons_zero, List.getElem?_cons_succ, show 8 - 2 = 6 by decide]
    apply Wasm.wp_iff_cons rfl; rw [ite_eq_right (by decide)]
    simp only [Wasm.wp_localGet_cons, Wasm.Locals.get, List.length_cons, List.length_nil,
      show ¬ (5 < 2) by decide, show 5 < 2 + 10 by decide,
      show ¬ (6 < 2) by decide, show 6 < 2 + 10 by decide, ↓reduceIte,
      List.getElem?_cons_zero, List.getElem?_cons_succ, show 5 - 2 = 3 by decide, show 6 - 2 = 4 by decide]
    refine Wasm.wp_call_tw hAllocRun ?_
    rintro _ _ ⟨rfl, rfl⟩
    simp only [Wasm.wp_localSet_cons, Wasm.Locals.set?, Wasm.wp_localGet_cons, Wasm.Locals.get,
      Wasm.wp_const_cons, Wasm.wp_add_cons, List.length_cons, List.length_nil,
      show 0 < 2 by decide, show ¬ (2 < 2) by decide, show 2 < 2 + 10 by decide,
      show ¬ (3 < 2) by decide, show 3 < 2 + 10 by decide, ↓reduceIte,
      List.getElem?_cons_zero, List.getElem?_cons_succ, List.set_cons_zero,
      Nat.sub_self, show 3 - 2 = 1 by decide]
    refine Wasm.wp_call_tw hCopyRun ?_
    rintro st2 _ ⟨hEq2, rfl⟩; subst st2
    have hPtr : (UInt32.ofNat size + (UInt32.ofNat headerBytes + newAddr)).toNat =
        newAddr.toNat + headerBytes + size := by
      have hB : headerBytes = 32 := rfl
      have h1 : (UInt32.ofNat headerBytes + newAddr).toNat = newAddr.toNat + headerBytes := by
        rw [UInt32.toNat_add, UInt32.toNat_ofNat_of_lt' (by omega),
          Nat.mod_eq_of_lt (by omega)]; omega
      rw [UInt32.toNat_add, h1, UInt32.toNat_ofNat_of_lt' (by omega), Nat.mod_eq_of_lt (by omega)]; omega
    have hPtrEq : UInt32.ofNat size + (UInt32.ofNat headerBytes + newAddr) =
        newAddr + UInt32.ofNat headerBytes + UInt32.ofNat size := by
      rw [UInt32.add_comm (UInt32.ofNat headerBytes) newAddr, UInt32.add_comm]
    have hBoundWr : ¬ ((newAddr + UInt32.ofNat headerBytes + UInt32.ofNat size).toNat + (0 : UInt32).toNat + 1 >
        b2.mem.pages * 65536) := by
      rw [← hPtrEq, hPtr]; unfold wasmPageBytes at hInWr; simp; omega
    have hValRt : val.toUInt32.toUInt8 = val := by apply UInt8.toNat_inj.mp; simp
    simp only [Wasm.wp_localGet_cons, Wasm.Locals.get, Wasm.wp_const_cons, Wasm.wp_add_cons,
      Wasm.wp_store8_cons, ite_eq_right hBoundWr, UInt32.add_zero, hPtrEq, hValRt,
      List.length_cons, List.length_nil, show 0 < 2 by decide, show 1 < 2 by decide,
      show ¬ (2 < 2) by decide, show 2 < 2 + 10 by decide,
      show ¬ (3 < 2) by decide, show 3 < 2 + 10 by decide, ↓reduceIte,
      List.getElem?_cons_zero, List.getElem?_cons_succ, Nat.sub_self, show 3 - 2 = 1 by decide]
    refine Wasm.wp_call_tw hRelRun ?_
    rintro _ _ ⟨rfl, rfl⟩
    simp only [Wasm.wp_localGet_cons, Wasm.Locals.get, List.length_cons, List.length_nil,
      show ¬ (2 < 2) by decide, show 2 < 2 + 10 by decide, ↓reduceIte,
      List.getElem?_cons_zero, Nat.sub_self]
    refine Wasm.wp_call_tw hRetRun ?_
    rintro _ _ ⟨rfl, rfl⟩
    simp only [Wasm.wp_ret_cons, FunctionBodyPost, hNP, hNR, List.drop_succ_cons, List.drop_zero,
      List.take_succ_cons, List.take_zero, List.nil_append]
    exact ⟨trivial, rfl⟩

  /-- `ByteArray.push` (trusted) marked OOM trap when `size + 1` overflows `uint32` (`size = 0xFFFFFFFF`):
  routes through `ResidentAllocator.oomTrapName`, setting `oomFrontierMark`. -/
  theorem push_oom_size_runs {sm : Fir.Wasm.Module} {n : Wasm.Module}
      {g fIdx oomIdx allocIdx copyIdx relIdx retIdx : Nat} {gf gOom : Wasm.Function}
      {b : Wasm.Store Unit} {dest cap : UInt32} {val : UInt8}
      (hClosed : n.imports = [])
      (hOomCall : FirTalos.callIndex? sm (.declaration ResidentAllocator.oomTrapName) = some oomIdx)
      (hAllocCall : FirTalos.callIndex? sm (.declaration ResidentByteArray.allocateName) = some allocIdx)
      (hCopyCall : FirTalos.callIndex? sm (.declaration ResidentByteArray.copyBytesName) = some copyIdx)
      (hRelCall : FirTalos.callIndex? sm (.declaration ResidentByteArray.releaseConsumedName) = some relIdx)
      (hRetCall : FirTalos.callIndex? sm (.declaration ResidentByteArray.retypeObjectName) = some retIdx)
      (hAdapt : FirTalos.function sm pushTrusted = .ok gf)
      (hFound : n.funcs[fIdx]? = some gf)
      (hOomAdapt : FirTalos.function sm (ResidentAllocator.oomTrapFunction g) = .ok gOom)
      (hOomFound : n.funcs[oomIdx]? = some gOom)
      (hGlobal : ∃ v, b.globals.globals[g]? = some v)
      (hInHdr : dest.toNat + headerBytes ≤ b.mem.pages * wasmPageBytes)
      (hSz : b.mem.read32 (dest + UInt32.ofNat headerAux1Offset) = 0xffffffff)
      (hCap : b.mem.read32 (dest + UInt32.ofNat headerAux2Offset) = cap) :
      ∃ N, ∀ fuel ≥ N, Wasm.run fuel n fIdx b [.i32 val.toUInt32, .i32 dest] {} =
        .Trap (FirTalos.Concrete.ResidentAllocator.setFrontierStore b g ResidentAllocator.oomFrontierMark) "unreachable" := by
    have hSig := FirTalos.Correctness.function_preserves_signature hAdapt
    have hNP : gf.numParams = 2 := by simp [Wasm.Function.numParams, hSig.1, pushTrusted, pushFunctionFor]
    have hLoc : gf.locals = [.i32, .i32, .i32, .i32, .i32, .i32, .i32, .i32, .i32, .i32] := by
      simp [hSig.2.1, pushTrusted, pushFunctionFor, FirTalos.abiKind, FirTalos.valueType, AbiKind.valueType]
    refine run_trap_of_wp_closed hClosed hFound ?_
    rw [pushTrusted_body hOomCall hAllocCall hCopyCall hRelCall hRetCall hAdapt]
    have hInitEq : gf.toLocals (([Wasm.Value.i32 val.toUInt32, Wasm.Value.i32 dest]).take gf.numParams).reverse =
        { params := [.i32 dest, .i32 val.toUInt32],
          locals := [.i32 0, .i32 0, .i32 0, .i32 0, .i32 0, .i32 0, .i32 0, .i32 0, .i32 0, .i32 0],
          values := [] } := by
      simp [Wasm.Function.toLocals, hNP, hLoc, Wasm.ValueType.zero]
    rw [hInitEq]
    have hB20 : ¬ (dest.toNat + (UInt32.ofNat headerAux1Offset).toNat + 4 > b.mem.pages * 65536) := by
      unfold wasmPageBytes headerBytes headerAux1Offset at *; simp; omega
    have hB24 : ¬ (dest.toNat + (UInt32.ofNat headerAux2Offset).toNat + 4 > b.mem.pages * 65536) := by
      unfold wasmPageBytes headerBytes headerAux2Offset at *; simp; omega
    simp only [List.append_assoc, List.cons_append, Wasm.wp_const_cons, Wasm.wp_localSet_cons,
      Wasm.Locals.set?, Wasm.wp_localGet_cons, Wasm.Locals.get, Wasm.wp_load32_cons,
      ite_eq_right hB20, ite_eq_right hB24, hSz, hCap, Wasm.wp_add_cons, Wasm.wp_ltU_cons,
      List.length_cons, List.length_nil, show 0 < 2 by decide,
      show ¬ (3 < 2) by decide, show 3 < 2 + 10 by decide,
      show ¬ (4 < 2) by decide, show 4 < 2 + 10 by decide,
      show ¬ (5 < 2) by decide, show 5 < 2 + 10 by decide,
      show ¬ (7 < 2) by decide, show 7 < 2 + 10 by decide, ↓reduceIte,
      List.getElem?_cons_zero, List.getElem?_cons_succ, List.set_cons_zero, List.set_cons_succ,
      show 3 - 2 = 1 by decide, show 4 - 2 = 2 by decide, show 5 - 2 = 3 by decide,
      show 7 - 2 = 5 by decide]
    apply Wasm.wp_iff_cons rfl; rw [ite_eq_left (by decide)]
    exact wp_call_trap (oomTrap_traps hClosed hOomAdapt hOomFound hGlobal) rfl

def byteArrayAllocatedStore (raw : Wasm.Store Unit) (addr : UInt32)
    (size capacity : Nat) : Wasm.Store Unit :=
  containerAllocationStore raw addr ObjectKind.byteArray.code
    ResidentByteArray.byteArrayMarker (UInt32.ofNat size) (UInt32.ofNat capacity)
    (UInt32.ofNat (align8 (headerBytes + capacity)))
    (UInt32.ofNat (headerBytes + size))

/-- Store produced after `copyBytes` copies `copiedBytes` old payload bytes to
the fresh allocation named by `byteArrayAllocatedStore`. -/
def byteArrayCopiedStore (raw : Wasm.Store Unit) (addr src : UInt32)
    (size capacity copiedBytes : Nat) : Wasm.Store Unit :=
  { byteArrayAllocatedStore raw addr size capacity with
    mem := memmoveMem (byteArrayAllocatedStore raw addr size capacity).mem
      (UInt32.ofNat headerBytes + addr) (UInt32.ofNat headerBytes + src) copiedBytes }

/-- Copying no farther than the new logical end preserves the zeroed padding
tail installed by `containerAllocationStore`. This shared postcondition is
used by the exact-copy `usetUInt32LE` and `usetUInt64LE` consumers. -/
theorem byteArrayCopiedStore_padding_zero
    (raw : Wasm.Store Unit) (addr src : UInt32)
    (size capacity copiedBytes : Nat)
    (hSizePos : 0 < size) (hSizeLe : size ≤ capacity)
    (hCapLeMax : capacity ≤ ResidentContainerLayout.maxContainerBytes)
    (hAddrEnd : addr.toNat + align8 (headerBytes + capacity) ≤ UInt32.size)
    (i : Nat)
    (hStart : addr.toNat + headerBytes + size ≤ i)
    (hEnd : i < addr.toNat + align8 (headerBytes + capacity))
    (hCopyLe : copiedBytes ≤ size) :
    (byteArrayCopiedStore raw addr src size capacity copiedBytes).mem.bytes i = 0 := by
  have hEndLtU32 : align8 (headerBytes + capacity) < UInt32.size := by
    have hU : UInt32.size = 4294967296 := rfl
    unfold align8 headerBytes ResidentContainerLayout.maxContainerBytes at *
    omega
  have hPayloadLe : headerBytes + size ≤ align8 (headerBytes + capacity) := by
    calc
      headerBytes + size ≤ headerBytes + capacity := Nat.add_le_add_left hSizeLe _
      _ ≤ align8 (headerBytes + capacity) := align8_ge _
  have hPayloadLtU32 : headerBytes + size < UInt32.size :=
    Nat.lt_of_le_of_lt hPayloadLe hEndLtU32
  have hPayloadNat : (UInt32.ofNat (headerBytes + size)).toNat = headerBytes + size :=
    UInt32.toNat_ofNat_of_lt' hPayloadLtU32
  have hEndNat : (UInt32.ofNat (align8 (headerBytes + capacity))).toNat =
      align8 (headerBytes + capacity) := UInt32.toNat_ofNat_of_lt' hEndLtU32
  have hExtentAboveHeader : headerBytes < align8 (headerBytes + capacity) := by
    calc
      headerBytes < headerBytes + size := by omega
      _ ≤ headerBytes + capacity := Nat.add_le_add_left hSizeLe _
      _ ≤ align8 (headerBytes + capacity) := align8_ge _
  have hDataBaseNoWrap : headerBytes + addr.toNat < UInt32.size := by
    calc
      headerBytes + addr.toNat = addr.toNat + headerBytes := by omega
      _ < addr.toNat + align8 (headerBytes + capacity) := Nat.add_lt_add_left hExtentAboveHeader _
      _ ≤ UInt32.size := hAddrEnd
  have hDataBaseNat : (UInt32.ofNat headerBytes + addr).toNat =
      headerBytes + addr.toNat := by
    rw [UInt32.toNat_add, UInt32.toNat_ofNat_of_lt' (by have := hDataBaseNoWrap; omega),
      Nat.mod_eq_of_lt hDataBaseNoWrap]
  have hCopyEndsBefore : (UInt32.ofNat headerBytes + addr).toNat + copiedBytes ≤
      addr.toNat + (UInt32.ofNat (headerBytes + size)).toNat := by
    rw [hDataBaseNat, hPayloadNat]
    omega
  have hIltU32 : i < UInt32.size := by omega
  have hInside : addr.toNat + (UInt32.ofNat (headerBytes + size)).toNat ≤
        (UInt32.ofNat i).toNat ∧
      (UInt32.ofNat i).toNat < addr.toNat +
        (UInt32.ofNat (align8 (headerBytes + capacity))).toNat := by
    rw [hPayloadNat, hEndNat, UInt32.toNat_ofNat_of_lt' hIltU32]
    omega
  have hZero := memmoveMem_preserves_zeroTailFill_byte
    (writeHeader32Aux2 raw.mem addr ObjectKind.byteArray.code
      ResidentByteArray.byteArrayMarker (UInt32.ofNat size) (UInt32.ofNat capacity)
      (UInt32.ofNat (align8 (headerBytes + capacity))))
    (address := addr)
    (cursor := UInt32.ofNat (headerBytes + size))
    (endOffset := UInt32.ofNat (align8 (headerBytes + capacity)))
    (dst := UInt32.ofNat headerBytes + addr)
    (src := UInt32.ofNat headerBytes + src)
    (i := UInt32.ofNat i)
    (cnt := copiedBytes)
    hInside (Nat.le_trans hCopyEndsBefore hInside.1)
  simpa [byteArrayCopiedStore, byteArrayAllocatedStore, containerAllocationStore,
    Wasm.Mem.read8, UInt32.toNat_ofNat_of_lt' hIltU32] using hZero

def byteArrayCopiedWrite32Store (raw : Wasm.Store Unit) (addr src : UInt32) (size : Nat)
    (idx value : UInt32) : Wasm.Store Unit :=
  { byteArrayCopiedStore raw addr src size size size with
    mem := (byteArrayCopiedStore raw addr src size size size).mem.write32
      (addr + UInt32.ofNat headerBytes + idx) value }

def byteArrayCopiedWrite64Store (raw : Wasm.Store Unit) (addr src : UInt32) (size : Nat)
    (idx : UInt32) (value : UInt64) : Wasm.Store Unit :=
  { byteArrayCopiedStore raw addr src size size size with
    mem := (byteArrayCopiedStore raw addr src size size size).mem.write64
      (addr + UInt32.ofNat headerBytes + idx) value }

/-- An exact copy followed by an in-bounds UInt32 write leaves the allocator's
rounded payload suffix zero. `hPtr` records the no-wrap address conversion so
the write interval can be compared with the logical payload end. -/
theorem byteArrayCopiedWrite32Store_padding_zero
    (raw : Wasm.Store Unit) (addr src idx value : UInt32) (size i : Nat)
    (hSizePos : 0 < size)
    (hSizeLeMax : size ≤ ResidentContainerLayout.maxContainerBytes)
    (hAddrEnd : addr.toNat + align8 (headerBytes + size) ≤ UInt32.size)
    (hIdxEnd : idx.toNat + 4 ≤ size)
    (hPtr : (addr + UInt32.ofNat headerBytes + idx).toNat =
      addr.toNat + headerBytes + idx.toNat)
    (hStart : addr.toNat + headerBytes + size ≤ i)
    (hEnd : i < addr.toNat + align8 (headerBytes + size)) :
    (byteArrayCopiedWrite32Store raw addr src size idx value).mem.bytes i = 0 := by
  have hCopy := byteArrayCopiedStore_padding_zero raw addr src size size size
    hSizePos (by omega) hSizeLeMax hAddrEnd i hStart hEnd (by omega)
  change ((byteArrayCopiedStore raw addr src size size size).mem.write32
    (addr + UInt32.ofNat headerBytes + idx) value).bytes i = 0
  have hWriteBeforeTail : (addr + UInt32.ofNat headerBytes + idx).toNat + 4 ≤ i := by
    rw [hPtr]
    omega
  rw [write32_bytes_outside _ _ _ (Or.inr hWriteBeforeTail)]
  exact hCopy

/-- UInt64 counterpart of `byteArrayCopiedWrite32Store_padding_zero`, sharing
the exact same copy-tail theorem and changing only the written width. -/
theorem byteArrayCopiedWrite64Store_padding_zero
    (raw : Wasm.Store Unit) (addr src idx : UInt32) (value : UInt64) (size i : Nat)
    (hSizePos : 0 < size)
    (hSizeLeMax : size ≤ ResidentContainerLayout.maxContainerBytes)
    (hAddrEnd : addr.toNat + align8 (headerBytes + size) ≤ UInt32.size)
    (hIdxEnd : idx.toNat + 8 ≤ size)
    (hPtr : (addr + UInt32.ofNat headerBytes + idx).toNat =
      addr.toNat + headerBytes + idx.toNat)
    (hStart : addr.toNat + headerBytes + size ≤ i)
    (hEnd : i < addr.toNat + align8 (headerBytes + size)) :
    (byteArrayCopiedWrite64Store raw addr src size idx value).mem.bytes i = 0 := by
  have hCopy := byteArrayCopiedStore_padding_zero raw addr src size size size
    hSizePos (by omega) hSizeLeMax hAddrEnd i hStart hEnd (by omega)
  change ((byteArrayCopiedStore raw addr src size size size).mem.write64
    (addr + UInt32.ofNat headerBytes + idx) value).bytes i = 0
  have hWriteBeforeTail : (addr + UInt32.ofNat headerBytes + idx).toNat + 8 ≤ i := by
    rw [hPtr]
    omega
  rw [write64_bytes_outside _ _ _ (Or.inr hWriteBeforeTail)]
  exact hCopy

/-- Exact `(size, size)` allocation for an allocating `uset` copy, followed by
the real linked `copyBytes` call from that allocator result. The copy entry
store is the allocation's header and zeroed tail, not an unconstrained store.

Tags: `program-instance`, `retain-control`. -/
private theorem byteArrayAllocateExactCopy_runs
    {sm : Fir.Wasm.Module} {n : Wasm.Module}
    {oomIdx allocIdx expIdx heapAllocIdx copyIdx : Nat}
    {gAlloc gExp gCopy : Wasm.Function}
    {b raw : Wasm.Store Unit} {dest newAddr : UInt32} {size : Nat}
    (hClosed : n.imports = [])
    (hOomCall : FirTalos.callIndex? sm (.declaration ResidentAllocator.oomTrapName) = some oomIdx)
    (hAllocCall : FirTalos.callIndex? sm (.declaration ResidentByteArray.allocateName) = some allocIdx)
    (hExpCall : FirTalos.callIndex? sm (.declaration ResidentByteArray.expectedAllocationName) = some expIdx)
    (hHeapAllocCall : FirTalos.callIndex? sm (.declaration ResidentAllocator.allocateName) = some heapAllocIdx)
    (hCopyCall : FirTalos.callIndex? sm (.declaration ResidentByteArray.copyBytesName) = some copyIdx)
    (hAllocAdapt : FirTalos.function sm ResidentByteArray.allocateFunction = .ok gAlloc)
    (hAllocFound : n.funcs[allocIdx]? = some gAlloc)
    (hExpAdapt : FirTalos.function sm ResidentByteArray.expectedAllocationFunction = .ok gExp)
    (hExpFound : n.funcs[expIdx]? = some gExp)
    (hCopyAdapt : FirTalos.function sm ResidentByteArray.copyBytesFunction = .ok gCopy)
    (hCopyFound : n.funcs[copyIdx]? = some gCopy)
    (hSizePos : 0 < size)
    (hSizeLeMax : size ≤ ResidentContainerLayout.maxContainerBytes)
    (hHeapAllocRun : Wasm.TerminatesWith {} n heapAllocIdx b
      [.i32 (UInt32.ofNat (align8 (headerBytes + size)))]
      (fun st' vs => st' = raw ∧ vs = [.i32 newAddr] ∧
        newAddr.toNat % target.heapAlignment = 0 ∧
        newAddr.toNat + align8 (headerBytes + size) ≤ UInt32.size ∧
        newAddr.toNat + align8 (headerBytes + size) ≤ raw.mem.pages * wasmPageBytes))
    (hSrcFit : (UInt32.ofNat headerBytes + dest).toNat + size ≤
      (byteArrayAllocatedStore raw newAddr size size).mem.pages * wasmPageBytes)
    (hSrcU32 : (UInt32.ofNat headerBytes + dest).toNat + size ≤ UInt32.size) :
    Wasm.TerminatesWith {} n allocIdx b
        [.i32 (UInt32.ofNat size), .i32 (UInt32.ofNat size)]
        (fun st' vs => st' = byteArrayAllocatedStore raw newAddr size size ∧
          vs = [.i32 newAddr]) ∧
      Wasm.TerminatesWith {} n copyIdx
        (byteArrayAllocatedStore raw newAddr size size)
        [.i32 (UInt32.ofNat size), .i32 (UInt32.ofNat headerBytes + dest),
          .i32 (UInt32.ofNat headerBytes + newAddr)]
        (fun st' vs => st' = byteArrayCopiedStore raw newAddr dest size size size ∧ vs = []) ∧
      newAddr.toNat % target.heapAlignment = 0 ∧
      newAddr.toNat + align8 (headerBytes + size) ≤ UInt32.size ∧
      newAddr.toNat + align8 (headerBytes + size) ≤ raw.mem.pages * wasmPageBytes := by
  have hAllocFull :=
    FirTalos.Binary.LinkerStringPosRaw.byteArrayAllocate_runs
      (hClosed := hClosed) (hOomCall := hOomCall) (hExpCall := hExpCall)
      (hAllocCall := hHeapAllocCall) (hAdapt := hAllocAdapt) (hFound := hAllocFound)
      (hExpAdapt := hExpAdapt) (hExpFound := hExpFound)
      (hLe := le_rfl) (hFits := hSizeLeMax) (hAllocRun := hHeapAllocRun) (tail := [])
  have hAllocRun : Wasm.TerminatesWith {} n allocIdx b
      [.i32 (UInt32.ofNat size), .i32 (UInt32.ofNat size)]
      (fun st' vs => st' = byteArrayAllocatedStore raw newAddr size size ∧ vs = [.i32 newAddr]) :=
    FirTalos.Concrete.ResidentNat.terminatesWith_conseq hAllocFull
      (fun _ _ h => ⟨by simpa [byteArrayAllocatedStore] using h.1, h.2.1⟩)
  obtain ⟨_, _, hAllocatedPost, _⟩ :=
    FirTalos.Concrete.ResidentNat.terminatesWith_exists_exact hAllocFull
  rcases hAllocatedPost with ⟨_, _, hExtentU32, hExtentPages, hAligned⟩
  have hSizeLtU32 : size < UInt32.size := by
    have hMax : ResidentContainerLayout.maxContainerBytes < UInt32.size := by
      unfold ResidentContainerLayout.maxContainerBytes
      decide
    omega
  have hHeaderLtEnd : headerBytes < align8 (headerBytes + size) := by
    calc
      headerBytes < headerBytes + size := by omega
      _ ≤ align8 (headerBytes + size) := align8_ge _
  have hHeaderBaseNoWrap : headerBytes + newAddr.toNat < UInt32.size := by
    calc
      headerBytes + newAddr.toNat = newAddr.toNat + headerBytes := by omega
      _ < newAddr.toNat + align8 (headerBytes + size) := Nat.add_lt_add_left hHeaderLtEnd _
      _ ≤ UInt32.size := hExtentU32
  have hHeaderBaseNat : (UInt32.ofNat headerBytes + newAddr).toNat =
      headerBytes + newAddr.toNat := by
    rw [UInt32.toNat_add, UInt32.toNat_ofNat_of_lt' (by omega),
      Nat.mod_eq_of_lt hHeaderBaseNoWrap]
  have hAllocatedPages :
      (byteArrayAllocatedStore raw newAddr size size).mem.pages = raw.mem.pages := by
    simp [byteArrayAllocatedStore, containerAllocationStore]
  have hCopyDstFit : (UInt32.ofNat headerBytes + newAddr).toNat + size ≤
      (byteArrayAllocatedStore raw newAddr size size).mem.pages * wasmPageBytes := by
    rw [hHeaderBaseNat, hAllocatedPages]
    calc
      headerBytes + newAddr.toNat + size = newAddr.toNat + (headerBytes + size) := by omega
      _ ≤ newAddr.toNat + align8 (headerBytes + size) := Nat.add_le_add_left (align8_ge _) _
      _ ≤ raw.mem.pages * wasmPageBytes := hExtentPages
  have hCopyDstU32 : (UInt32.ofNat headerBytes + newAddr).toNat + size ≤ UInt32.size := by
    rw [hHeaderBaseNat]
    calc
      headerBytes + newAddr.toNat + size = newAddr.toNat + (headerBytes + size) := by omega
      _ ≤ newAddr.toNat + align8 (headerBytes + size) := Nat.add_le_add_left (align8_ge _) _
      _ ≤ UInt32.size := hExtentU32
  have hCopyRaw := copyBytes_runs (tail := []) hClosed hCopyAdapt hCopyFound
    hCopyDstFit hSrcFit hCopyDstU32 hSrcU32 hSizeLtU32
  have hCopyRun : Wasm.TerminatesWith {} n copyIdx
      (byteArrayAllocatedStore raw newAddr size size)
      [.i32 (UInt32.ofNat size), .i32 (UInt32.ofNat headerBytes + dest),
        .i32 (UInt32.ofNat headerBytes + newAddr)]
      (fun st' vs => st' = byteArrayCopiedStore raw newAddr dest size size size ∧ vs = []) := by
    simpa [byteArrayCopiedStore] using hCopyRaw
  exact ⟨hAllocRun, hCopyRun, hAligned, hExtentU32, hExtentPages⟩

/-- `ByteArray.push` with allocation discharged by the linked
`ResidentByteArray.allocateFunction` theorem. The copy premise starts from
that allocator's exact result, including its zeroed spare-capacity suffix;
this prevents a successful growth proof from silently treating allocation as
memory preserving. The lower-level allocator run remains an explicit premise,
as it is owned by the allocator proof lane. This module has no linked
`StoreView` consumer for `releaseConsumed`, so preservation of the new tail
across that call remains an explicit release-frame premise.

Tags: `program-instance`, `retain-control`. -/
theorem push_grow_allocated_runs {sm : Fir.Wasm.Module} {n : Wasm.Module}
    {fIdx oomIdx allocIdx expIdx heapAllocIdx copyIdx relIdx retIdx : Nat}
    {gf gAlloc gExp gCopy : Wasm.Function}
    {b bRaw b3 : Wasm.Store Unit} {dest newAddr flags rc : UInt32} {val : UInt8}
    {size cap : Nat} {tail : List Wasm.Value}
    (hClosed : n.imports = [])
    (hOomCall : FirTalos.callIndex? sm (.declaration ResidentAllocator.oomTrapName) = some oomIdx)
    (hAllocCall : FirTalos.callIndex? sm (.declaration ResidentByteArray.allocateName) = some allocIdx)
    (hExpCall : FirTalos.callIndex? sm (.declaration ResidentByteArray.expectedAllocationName) = some expIdx)
    (hHeapAllocCall : FirTalos.callIndex? sm (.declaration ResidentAllocator.allocateName) = some heapAllocIdx)
    (hCopyCall : FirTalos.callIndex? sm (.declaration ResidentByteArray.copyBytesName) = some copyIdx)
    (hRelCall : FirTalos.callIndex? sm (.declaration ResidentByteArray.releaseConsumedName) = some relIdx)
    (hRetCall : FirTalos.callIndex? sm (.declaration ResidentByteArray.retypeObjectName) = some retIdx)
    (hAdapt : FirTalos.function sm pushTrusted = .ok gf)
    (hFound : n.funcs[fIdx]? = some gf)
    (hAllocAdapt : FirTalos.function sm ResidentByteArray.allocateFunction = .ok gAlloc)
    (hAllocFound : n.funcs[allocIdx]? = some gAlloc)
    (hExpAdapt : FirTalos.function sm ResidentByteArray.expectedAllocationFunction = .ok gExp)
    (hExpFound : n.funcs[expIdx]? = some gExp)
    (hCopyAdapt : FirTalos.function sm ResidentByteArray.copyBytesFunction = .ok gCopy)
    (hCopyFound : n.funcs[copyIdx]? = some gCopy)
    (hRequiredLeMax : size + 1 ≤ ResidentContainerLayout.maxContainerBytes)
    (hCapU32 : cap < UInt32.size)
    (hInHdr : dest.toNat + headerBytes ≤ b.mem.pages * wasmPageBytes)
    (hFlags : b.mem.read32 (dest + UInt32.ofNat headerFlagsOffset) = flags)
    (hRc : b.mem.read32 (dest + UInt32.ofNat headerRefCountOffset) = rc)
    (hSz : b.mem.read32 (dest + UInt32.ofNat headerAux1Offset) = UInt32.ofNat size)
    (hCap : b.mem.read32 (dest + UInt32.ofNat headerAux2Offset) = UInt32.ofNat cap)
    (hNoReuse : cap < size + 1 ∨ flags ≠ liveFlag ∨ rc ≠ 1)
    (hHeapAllocRun : Wasm.TerminatesWith {} n heapAllocIdx b
      [.i32 (UInt32.ofNat (align8 (headerBytes +
        ResidentByteArray.sharedGrowthCapacity (size + 1))))]
      (fun st' vs => st' = bRaw ∧ vs = [.i32 newAddr] ∧
        newAddr.toNat % target.heapAlignment = 0 ∧
        newAddr.toNat + align8 (headerBytes +
          ResidentByteArray.sharedGrowthCapacity (size + 1)) ≤ UInt32.size ∧
        newAddr.toNat + align8 (headerBytes +
          ResidentByteArray.sharedGrowthCapacity (size + 1)) ≤ bRaw.mem.pages * wasmPageBytes))
    (hSrcFitAfterAlloc : (UInt32.ofNat headerBytes + dest).toNat + size ≤
      (byteArrayAllocatedStore bRaw newAddr (size + 1)
        (ResidentByteArray.sharedGrowthCapacity (size + 1))).mem.pages * wasmPageBytes)
    (hSrcU32 : (UInt32.ofNat headerBytes + dest).toNat + size ≤ UInt32.size)
    (hRelRun : Wasm.TerminatesWith {} n relIdx
      { byteArrayCopiedStore bRaw newAddr dest (size + 1)
          (ResidentByteArray.sharedGrowthCapacity (size + 1)) size with
        mem := ((byteArrayCopiedStore bRaw newAddr dest (size + 1)
          (ResidentByteArray.sharedGrowthCapacity (size + 1)) size).mem.write8
        (newAddr + UInt32.ofNat headerBytes + UInt32.ofNat size) val) }
      [.i32 dest] (fun st' vs => st' = b3 ∧ vs = [] ∧
        ∀ i, newAddr.toNat + headerBytes + size + 1 ≤ i →
          i < newAddr.toNat + align8 (headerBytes +
            ResidentByteArray.sharedGrowthCapacity (size + 1)) →
          st'.mem.bytes i =
            ({ byteArrayCopiedStore bRaw newAddr dest (size + 1)
                (ResidentByteArray.sharedGrowthCapacity (size + 1)) size with
              mem := ((byteArrayCopiedStore bRaw newAddr dest (size + 1)
                (ResidentByteArray.sharedGrowthCapacity (size + 1)) size).mem.write8
              (newAddr + UInt32.ofNat headerBytes + UInt32.ofNat size) val) }).mem.bytes i))
    (hRetRun : Wasm.TerminatesWith {} n retIdx b3 [.i32 newAddr]
      (fun st' vs => st' = b3 ∧ vs = [.i32 newAddr])) :
    Wasm.TerminatesWith {} n fIdx b
      ([.i32 val.toUInt32, .i32 dest] ++ tail)
      (fun b' out => b' = b3 ∧ out = .i32 newAddr :: tail ∧
        ∀ i, newAddr.toNat + headerBytes + size + 1 ≤ i →
          i < newAddr.toNat + align8 (headerBytes +
            ResidentByteArray.sharedGrowthCapacity (size + 1)) →
          b'.mem.bytes i = 0) := by
  have hGrowthBounds :=
    FirTalos.Binary.ByteArrayTail.sharedGrowthCapacity_allocator_bounds
      (size + 1) hRequiredLeMax
  have hSizeLtU32 : size < UInt32.size := by
    have hMax : ResidentContainerLayout.maxContainerBytes < UInt32.size := by
      unfold ResidentContainerLayout.maxContainerBytes
      decide
    omega
  have hAllocFull :=
      (FirTalos.Binary.LinkerStringPosRaw.byteArrayAllocate_runs
        (hClosed := hClosed)
        (hOomCall := hOomCall)
        (hExpCall := hExpCall)
        (hAllocCall := hHeapAllocCall)
        (hAdapt := hAllocAdapt)
        (hFound := hAllocFound)
        (hExpAdapt := hExpAdapt)
        (hExpFound := hExpFound)
        (hLe := hGrowthBounds.1)
        (hFits := hGrowthBounds.2.1)
        (hAllocRun := hHeapAllocRun)
        (tail := []))
  have hAllocRun : Wasm.TerminatesWith {} n allocIdx b
      [.i32 (UInt32.ofNat (ResidentByteArray.sharedGrowthCapacity (size + 1))),
       .i32 (UInt32.ofNat (size + 1))]
      (fun st' vs => st' = byteArrayAllocatedStore bRaw newAddr (size + 1)
        (ResidentByteArray.sharedGrowthCapacity (size + 1)) ∧ vs = [.i32 newAddr]) :=
    FirTalos.Concrete.ResidentNat.terminatesWith_conseq hAllocFull
      (fun _ _ h => ⟨by simpa [byteArrayAllocatedStore] using h.1, h.2.1⟩)
  obtain ⟨_, _, hAllocatedPost, _hAllocatedExact⟩ :=
    FirTalos.Concrete.ResidentNat.terminatesWith_exists_exact hAllocFull
  rcases hAllocatedPost with ⟨_, _, hExtentU32, hExtentPages, _⟩
  have hGrowthSizeLe : size ≤ ResidentByteArray.sharedGrowthCapacity (size + 1) := by
    omega
  have hPayloadLe :=
    FirTalos.Binary.ContainerAlloc.containerPayloadEnd_le_allocation hGrowthSizeLe
  have hPayloadNextLe :=
    FirTalos.Binary.ContainerAlloc.containerPayloadEnd_le_allocation hGrowthBounds.1
  have hAllocHeaderLe : headerBytes <
      align8 (headerBytes + ResidentByteArray.sharedGrowthCapacity (size + 1)) := by
    have hCapPos : 0 < ResidentByteArray.sharedGrowthCapacity (size + 1) := by omega
    calc
      headerBytes < headerBytes + ResidentByteArray.sharedGrowthCapacity (size + 1) := by omega
      _ ≤ align8 (headerBytes + ResidentByteArray.sharedGrowthCapacity (size + 1)) :=
        align8_ge _
  have hAllocHeaderEnd : headerBytes + newAddr.toNat < UInt32.size := by
    calc
      headerBytes + newAddr.toNat = newAddr.toNat + headerBytes := by omega
      _ < newAddr.toNat + align8 (headerBytes +
          ResidentByteArray.sharedGrowthCapacity (size + 1)) :=
        Nat.add_lt_add_left hAllocHeaderLe _
      _ ≤ UInt32.size := hExtentU32
  have hHeaderLtU32 : headerBytes < UInt32.size := by omega
  have hAllocatedPages :
      (byteArrayAllocatedStore bRaw newAddr (size + 1)
        (ResidentByteArray.sharedGrowthCapacity (size + 1))).mem.pages = bRaw.mem.pages := by
    simp [byteArrayAllocatedStore, containerAllocationStore]
  have hDstToNat : (UInt32.ofNat headerBytes + newAddr).toNat =
      headerBytes + newAddr.toNat := by
    have hBaseLt : headerBytes + newAddr.toNat < UInt32.size := hAllocHeaderEnd
    rw [UInt32.toNat_add, UInt32.toNat_ofNat_of_lt' hHeaderLtU32,
      Nat.mod_eq_of_lt hBaseLt]
  have hDstFit : (UInt32.ofNat headerBytes + newAddr).toNat + size ≤
      (byteArrayAllocatedStore bRaw newAddr (size + 1)
        (ResidentByteArray.sharedGrowthCapacity (size + 1))).mem.pages * wasmPageBytes := by
    rw [hDstToNat, hAllocatedPages]
    calc
      headerBytes + newAddr.toNat + size = newAddr.toNat + (headerBytes + size) := by omega
      _ ≤ newAddr.toNat + align8 (headerBytes + ResidentByteArray.sharedGrowthCapacity (size + 1)) :=
        Nat.add_le_add_left hPayloadLe _
      _ ≤ bRaw.mem.pages * wasmPageBytes := by simpa [wasmPageBytes] using hExtentPages
  have hDstU32 : (UInt32.ofNat headerBytes + newAddr).toNat + size ≤ UInt32.size := by
    rw [hDstToNat]
    calc
      headerBytes + newAddr.toNat + size = newAddr.toNat + (headerBytes + size) := by omega
      _ ≤ newAddr.toNat + align8 (headerBytes + ResidentByteArray.sharedGrowthCapacity (size + 1)) :=
        Nat.add_le_add_left hPayloadLe _
      _ ≤ UInt32.size := by simpa using hExtentU32
  have hB2Pages :
      (byteArrayCopiedStore bRaw newAddr dest (size + 1)
        (ResidentByteArray.sharedGrowthCapacity (size + 1)) size).mem.pages = bRaw.mem.pages := by
    simp [byteArrayCopiedStore, byteArrayAllocatedStore, containerAllocationStore,
      memmoveMem_pages, hAllocatedPages]
  have hInWr : newAddr.toNat + headerBytes + size + 1 ≤
      (byteArrayCopiedStore bRaw newAddr dest (size + 1)
        (ResidentByteArray.sharedGrowthCapacity (size + 1)) size).mem.pages * wasmPageBytes := by
    rw [hB2Pages]
    calc
      newAddr.toNat + headerBytes + size + 1 = newAddr.toNat + (headerBytes + (size + 1)) := by omega
      _ ≤ newAddr.toNat + align8 (headerBytes + ResidentByteArray.sharedGrowthCapacity (size + 1)) :=
        Nat.add_le_add_left hPayloadNextLe _
      _ ≤ bRaw.mem.pages * wasmPageBytes := hExtentPages
  have hU32Wr : newAddr.toNat + headerBytes + size < UInt32.size := by
    calc
      newAddr.toNat + headerBytes + size < newAddr.toNat + (headerBytes + (size + 1)) := by omega
      _ ≤ newAddr.toNat + align8 (headerBytes + ResidentByteArray.sharedGrowthCapacity (size + 1)) :=
        Nat.add_le_add_left hPayloadNextLe _
      _ ≤ UInt32.size := hExtentU32
  have hCopyRunBase : Wasm.TerminatesWith {} n copyIdx
      (byteArrayAllocatedStore bRaw newAddr (size + 1)
        (ResidentByteArray.sharedGrowthCapacity (size + 1)))
      [.i32 (UInt32.ofNat size), .i32 (UInt32.ofNat headerBytes + dest),
       .i32 (UInt32.ofNat headerBytes + newAddr)]
      (fun st' vs => st' = byteArrayCopiedStore bRaw newAddr dest (size + 1)
        (ResidentByteArray.sharedGrowthCapacity (size + 1)) size ∧ vs = []) :=
    copyBytes_runs hClosed hCopyAdapt hCopyFound hDstFit hSrcFitAfterAlloc hDstU32 hSrcU32 hSizeLtU32
  have hRelRunWeak : Wasm.TerminatesWith {} n relIdx
      ({ byteArrayCopiedStore bRaw newAddr dest (size + 1)
          (ResidentByteArray.sharedGrowthCapacity (size + 1)) size with
        mem := ((byteArrayCopiedStore bRaw newAddr dest (size + 1)
          (ResidentByteArray.sharedGrowthCapacity (size + 1)) size).mem.write8
          (newAddr + UInt32.ofNat headerBytes + UInt32.ofNat size) val) })
      [.i32 dest] (fun st' vs => st' = b3 ∧ vs = []) :=
    FirTalos.Concrete.ResidentNat.terminatesWith_conseq hRelRun
      (fun _ _ h => ⟨h.1, h.2.1⟩)
  have hRelTailFrame : ∀ i,
      newAddr.toNat + headerBytes + size + 1 ≤ i →
      i < newAddr.toNat + align8 (headerBytes +
        ResidentByteArray.sharedGrowthCapacity (size + 1)) →
      b3.mem.bytes i =
        ({ byteArrayCopiedStore bRaw newAddr dest (size + 1)
            (ResidentByteArray.sharedGrowthCapacity (size + 1)) size with
          mem := ((byteArrayCopiedStore bRaw newAddr dest (size + 1)
            (ResidentByteArray.sharedGrowthCapacity (size + 1)) size).mem.write8
          (newAddr + UInt32.ofNat headerBytes + UInt32.ofNat size) val) }).mem.bytes i := by
    obtain ⟨final, values, hPost, _hExact⟩ :=
      FirTalos.Concrete.ResidentNat.terminatesWith_exists_exact hRelRun
    rcases hPost with ⟨hFinal, _, hFrame⟩
    subst final
    exact hFrame
  have hPushRun := push_grow_runs (tail := tail)
    (hClosed := hClosed)
    (hOomCall := hOomCall)
    (hAllocCall := hAllocCall)
    (hCopyCall := hCopyCall)
    (hRelCall := hRelCall)
    (hRetCall := hRetCall)
    (hAdapt := hAdapt)
    (hFound := hFound)
    (hRequiredLeMax := hRequiredLeMax)
    (hCapU32 := hCapU32)
    (hInHdr := hInHdr)
    (hFlags := hFlags)
    (hRc := hRc)
    (hSz := hSz)
    (hCap := hCap)
    (hNoReuse := hNoReuse)
    (hAllocRun := hAllocRun)
    (hCopyRun := hCopyRunBase)
    (hInWr := hInWr)
    (hU32Wr := hU32Wr)
    (hRelRun := hRelRunWeak)
    (hRetRun := hRetRun)
  have hCursorToNat :=
    FirTalos.Binary.ContainerAlloc.containerPayloadEnd_toNat
      (size := size + 1) hGrowthBounds.1 hGrowthBounds.2.1
  have hCursorToNat' : (UInt32.ofNat (headerBytes + size + 1)).toNat =
      headerBytes + size + 1 := by
    simpa [Fir.Wasm.Bits32.headerBytes, Fir.Wasm.Concrete.headerBytes,
      Nat.add_assoc] using hCursorToNat
  have hEndToNat :=
    FirTalos.Binary.ContainerAlloc.containerAllocation_end_toNat hGrowthBounds.2.1
  have hEndToNat' :
      (UInt32.ofNat (align8 (headerBytes +
        ResidentByteArray.sharedGrowthCapacity (size + 1)))).toNat =
      align8 (headerBytes + ResidentByteArray.sharedGrowthCapacity (size + 1)) := by
    simpa [Fir.Wasm.Bits32.headerBytes, Fir.Wasm.Concrete.headerBytes,
      Fir.Wasm.Bits32.align8, Fir.Wasm.Concrete.align8] using hEndToNat
  have hTailZero : ∀ i,
      newAddr.toNat + headerBytes + size + 1 ≤ i →
      i < newAddr.toNat + align8 (headerBytes +
        ResidentByteArray.sharedGrowthCapacity (size + 1)) →
      b3.mem.bytes i = 0 := by
    intro i hStart hEnd
    have hIltU32 : i < UInt32.size := by
      have hExtentLt : align8 (headerBytes +
          ResidentByteArray.sharedGrowthCapacity (size + 1)) < UInt32.size :=
        hGrowthBounds.2.2.2
      omega
    have hInside : newAddr.toNat + (UInt32.ofNat (headerBytes + size + 1)).toNat ≤
          (UInt32.ofNat i).toNat ∧
        (UInt32.ofNat i).toNat < newAddr.toNat +
          (UInt32.ofNat (align8 (headerBytes +
            ResidentByteArray.sharedGrowthCapacity (size + 1)))).toNat := by
      rw [hCursorToNat', hEndToNat', UInt32.toNat_ofNat_of_lt' hIltU32]
      omega
    have hCopyEndsBefore : (UInt32.ofNat headerBytes + newAddr).toNat + size ≤
        newAddr.toNat + (UInt32.ofNat (headerBytes + size + 1)).toNat := by
      rw [hDstToNat, hCursorToNat']
      omega
    have hWriteHead : (newAddr + UInt32.ofNat headerBytes).toNat =
        newAddr.toNat + headerBytes := by
      calc
        (newAddr + UInt32.ofNat headerBytes).toNat =
            (UInt32.ofNat headerBytes + newAddr).toNat := by rw [UInt32.add_comm]
        _ = headerBytes + newAddr.toNat := hDstToNat
        _ = newAddr.toNat + headerBytes := by omega
    have hWriteToNat :
        (newAddr + UInt32.ofNat headerBytes + UInt32.ofNat size).toNat =
          newAddr.toNat + headerBytes + size := by
      rw [UInt32.toNat_add, hWriteHead, UInt32.toNat_ofNat_of_lt' (by omega),
        Nat.mod_eq_of_lt (by omega)]
    have hWriteStartsBefore :
        (newAddr + UInt32.ofNat headerBytes + UInt32.ofNat size).toNat <
          newAddr.toNat + (UInt32.ofNat (headerBytes + size + 1)).toNat := by
      rw [hWriteToNat, hCursorToNat']
      omega
    let allocMem : Wasm.Mem := writeHeader32Aux2 bRaw.mem newAddr ObjectKind.byteArray.code
        ResidentByteArray.byteArrayMarker (UInt32.ofNat (size + 1))
        (UInt32.ofNat (ResidentByteArray.sharedGrowthCapacity (size + 1)))
        (UInt32.ofNat (align8 (headerBytes +
          ResidentByteArray.sharedGrowthCapacity (size + 1))))
    have hAppendZero := memmoveMem_write8_preserves_zeroTailFill_byte
        allocMem
        (address := newAddr)
        (cursor := UInt32.ofNat (headerBytes + (size + 1)))
        (endOffset := UInt32.ofNat (align8 (headerBytes +
          ResidentByteArray.sharedGrowthCapacity (size + 1))))
        (copyDst := UInt32.ofNat headerBytes + newAddr)
        (src := UInt32.ofNat headerBytes + dest)
        (writeDst := newAddr + UInt32.ofNat headerBytes + UInt32.ofNat size)
        (i := UInt32.ofNat i)
        (copyCount := size)
        hInside hCopyEndsBefore hWriteStartsBefore val
    have hWrittenZero :
        ({ byteArrayCopiedStore bRaw newAddr dest (size + 1)
            (ResidentByteArray.sharedGrowthCapacity (size + 1)) size with
          mem := ((byteArrayCopiedStore bRaw newAddr dest (size + 1)
            (ResidentByteArray.sharedGrowthCapacity (size + 1)) size).mem.write8
          (newAddr + UInt32.ofNat headerBytes + UInt32.ofNat size) val) }).mem.bytes i = 0 := by
      have hRequiredLtU32 : size + 1 < UInt32.size := by
        have hMax : ResidentContainerLayout.maxContainerBytes < UInt32.size := by
          unfold ResidentContainerLayout.maxContainerBytes
          decide
        omega
      have hSizeWord : UInt32.ofNat (size + 1) = UInt32.ofNat size + 1 := by
        apply UInt32.toNat_inj.mp
        rw [UInt32.toNat_ofNat_of_lt' hRequiredLtU32, UInt32.toNat_add,
          UInt32.toNat_ofNat_of_lt' hSizeLtU32,
          show (1 : UInt32).toNat = 1 by decide]
        rw [Nat.mod_eq_of_lt hRequiredLtU32]
      simpa [byteArrayCopiedStore, byteArrayAllocatedStore,
        containerAllocationStore, allocMem, Wasm.Mem.read8, hSizeWord,
        Fir.Wasm.Bits32.align8, Fir.Wasm.Concrete.align8,
        Fir.Wasm.Bits32.headerBytes, Fir.Wasm.Concrete.headerBytes,
        UInt32.toNat_ofNat_of_lt' hIltU32] using hAppendZero
    exact (hRelTailFrame i hStart hEnd).trans hWrittenZero
  refine FirTalos.Concrete.ResidentNat.terminatesWith_conseq hPushRun ?_
  intro final out hPost
  rcases hPost with ⟨rfl, rfl⟩
  exact ⟨rfl, rfl, hTailZero⟩

/-- `ByteArray.push` takes the marked OOM path for a U32-representable required
size above the shared cap. The allocator cap bound rules out reuse. -/
theorem push_oom_required_runs {sm : Fir.Wasm.Module} {n : Wasm.Module}
    {g fIdx oomIdx allocIdx copyIdx relIdx retIdx : Nat} {gf gOom : Wasm.Function}
    {b : Wasm.Store Unit} {dest flags rc : UInt32} {cap size : Nat} {val : UInt8}
    (hClosed : n.imports = [])
    (hOomCall : FirTalos.callIndex? sm (.declaration ResidentAllocator.oomTrapName) = some oomIdx)
    (hAllocCall : FirTalos.callIndex? sm (.declaration ResidentByteArray.allocateName) = some allocIdx)
    (hCopyCall : FirTalos.callIndex? sm (.declaration ResidentByteArray.copyBytesName) = some copyIdx)
    (hRelCall : FirTalos.callIndex? sm (.declaration ResidentByteArray.releaseConsumedName) = some relIdx)
    (hRetCall : FirTalos.callIndex? sm (.declaration ResidentByteArray.retypeObjectName) = some retIdx)
    (hAdapt : FirTalos.function sm pushTrusted = .ok gf)
    (hFound : n.funcs[fIdx]? = some gf)
    (hOomAdapt : FirTalos.function sm (ResidentAllocator.oomTrapFunction g) = .ok gOom)
    (hOomFound : n.funcs[oomIdx]? = some gOom)
    (hGlobal : ∃ v, b.globals.globals[g]? = some v)
    (hInHdr : dest.toNat + headerBytes ≤ b.mem.pages * wasmPageBytes)
    (hRequiredU32 : size + 1 < UInt32.size)
    (hRequiredOver : ResidentContainerLayout.maxContainerBytes < size + 1)
    (hCapLeMax : cap ≤ ResidentContainerLayout.maxContainerBytes)
    (hFlags : b.mem.read32 (dest + UInt32.ofNat headerFlagsOffset) = flags)
    (hRc : b.mem.read32 (dest + UInt32.ofNat headerRefCountOffset) = rc)
    (hSz : b.mem.read32 (dest + UInt32.ofNat headerAux1Offset) = UInt32.ofNat size)
    (hCap : b.mem.read32 (dest + UInt32.ofNat headerAux2Offset) = UInt32.ofNat cap) :
    ∃ N, ∀ fuel ≥ N, Wasm.run fuel n fIdx b [.i32 val.toUInt32, .i32 dest] {} =
      .Trap (FirTalos.Concrete.ResidentAllocator.setFrontierStore b g ResidentAllocator.oomFrontierMark) "unreachable" := by
  have hSig := FirTalos.Correctness.function_preserves_signature hAdapt
  have hNP : gf.numParams = 2 := by simp [Wasm.Function.numParams, hSig.1, pushTrusted, pushFunctionFor]
  have hLoc : gf.locals = [.i32, .i32, .i32, .i32, .i32, .i32, .i32, .i32, .i32, .i32] := by
    simp [hSig.2.1, pushTrusted, pushFunctionFor, FirTalos.abiKind, FirTalos.valueType, AbiKind.valueType]
  refine run_trap_of_wp_closed hClosed hFound ?_
  rw [pushTrusted_body hOomCall hAllocCall hCopyCall hRelCall hRetCall hAdapt]
  have hInitEq : gf.toLocals (([Wasm.Value.i32 val.toUInt32, Wasm.Value.i32 dest]).take gf.numParams).reverse =
      { params := [.i32 dest, .i32 val.toUInt32],
        locals := [.i32 0, .i32 0, .i32 0, .i32 0, .i32 0, .i32 0, .i32 0, .i32 0, .i32 0, .i32 0],
        values := [] } := by
    simp [Wasm.Function.toLocals, hNP, hLoc, Wasm.ValueType.zero]
  rw [hInitEq]
  have hAdd1 : (1 : UInt32) + UInt32.ofNat size = UInt32.ofNat (size + 1) := by
    apply UInt32.toNat_inj.mp
    rw [UInt32.toNat_add, UInt32.toNat_ofNat_of_lt' (by omega),
      show (1 : UInt32).toNat = 1 by decide,
      UInt32.toNat_ofNat_of_lt' hRequiredU32]
    rw [show 1 + size = size + 1 by omega, Nat.mod_eq_of_lt hRequiredU32]
  have hNoOverflow : ¬ (UInt32.ofNat (size + 1) < UInt32.ofNat size) := by
    change ¬ (UInt32.ofNat (size + 1)).toNat < (UInt32.ofNat size).toNat
    rw [UInt32.toNat_ofNat_of_lt' hRequiredU32, UInt32.toNat_ofNat_of_lt' (by omega)]
    omega
  have hReqOver32 : UInt32.ofNat ResidentContainerLayout.maxContainerBytes < UInt32.ofNat (size + 1) := by
    change (UInt32.ofNat ResidentContainerLayout.maxContainerBytes).toNat <
      (UInt32.ofNat (size + 1)).toNat
    rw [UInt32.toNat_ofNat_of_lt' (by unfold ResidentContainerLayout.maxContainerBytes; decide),
      UInt32.toNat_ofNat_of_lt' hRequiredU32]
    exact hRequiredOver
  have hCapU32 : cap < UInt32.size := by
    have hMax : ResidentContainerLayout.maxContainerBytes < UInt32.size := by
      unfold ResidentContainerLayout.maxContainerBytes; decide
    exact Nat.lt_of_le_of_lt hCapLeMax hMax
  have hNoReuse : cap < size + 1 ∨ flags ≠ liveFlag ∨ rc ≠ 1 :=
    Or.inl (by omega)
  have hB20 : ¬ (dest.toNat + (UInt32.ofNat headerAux1Offset).toNat + 4 > b.mem.pages * 65536) := by
    unfold wasmPageBytes headerBytes headerAux1Offset at *; simp; omega
  have hB24 : ¬ (dest.toNat + (UInt32.ofNat headerAux2Offset).toNat + 4 > b.mem.pages * 65536) := by
    unfold wasmPageBytes headerBytes headerAux2Offset at *; simp; omega
  simp only [List.append_assoc, List.cons_append, Wasm.wp_const_cons, Wasm.wp_localSet_cons,
    Wasm.Locals.set?, Wasm.wp_localGet_cons, Wasm.Locals.get, Wasm.wp_load32_cons,
    ite_eq_right hB20, ite_eq_right hB24, hSz, hCap, Wasm.wp_add_cons, hAdd1, Wasm.wp_ltU_cons,
    List.length_cons, List.length_nil, show 0 < 2 by decide,
    show ¬ (3 < 2) by decide, show 3 < 2 + 10 by decide,
    show ¬ (4 < 2) by decide, show 4 < 2 + 10 by decide,
    show ¬ (5 < 2) by decide, show 5 < 2 + 10 by decide,
    show ¬ (7 < 2) by decide, show 7 < 2 + 10 by decide, ↓reduceIte,
    List.getElem?_cons_zero, List.getElem?_cons_succ, List.set_cons_zero, List.set_cons_succ,
    show 3 - 2 = 1 by decide, show 4 - 2 = 2 by decide, show 5 - 2 = 3 by decide,
    show 7 - 2 = 5 by decide]
  apply Wasm.wp_iff_cons rfl
  rw [ite_eq_right (by simp only [hNoOverflow, ↓reduceIte]; decide)]
  rw [Wasm.wp_nil]; dsimp only
  simp only [List.take_zero, List.drop_zero, List.nil_append, Wasm.wp_localGet_cons,
    Wasm.Locals.get, Wasm.wp_const_cons, Wasm.wp_eq_cons, List.length_cons, List.length_nil,
    show ¬ (7 < 2) by decide, show 7 < 2 + 10 by decide, ↓reduceIte,
    List.getElem?_cons_zero, List.getElem?_cons_succ, show 7 - 2 = 5 by decide]
  apply Wasm.wp_iff_cons rfl
  rw [ite_eq_right (by decide)]
  rw [Wasm.wp_nil]; dsimp only
  simp only [List.take_zero, List.drop_zero, List.nil_append, Wasm.wp_const_cons,
    Wasm.wp_localSet_cons, Wasm.Locals.set?, List.length_cons, List.length_nil,
    show ¬ (8 < 2) by decide, show 8 < 2 + 10 by decide, ↓reduceIte,
    List.set_cons_zero, List.set_cons_succ, show 8 - 2 = 6 by decide]
  refine wp_selectReusable_false (by rfl) (by rfl) (by rfl) hInHdr hFlags hRc
    (by rw [UInt32.toNat_ofNat_of_lt' hCapU32, UInt32.toNat_ofNat_of_lt' hRequiredU32]; exact hNoReuse) ?_
  simp only [Wasm.wp_localGet_cons, Wasm.Locals.get, List.length_cons, List.length_nil,
    show ¬ (8 < 2) by decide, show 8 < 2 + 10 by decide, ↓reduceIte,
    List.getElem?_cons_zero, List.getElem?_cons_succ, show 8 - 2 = 6 by decide]
  apply Wasm.wp_iff_cons rfl
  rw [ite_eq_right (by decide)]
  rw [adaptedSelectDoubledCapacity_push]
  wp_run [hReqOver32]
  apply Wasm.wp_iff_cons rfl
  rw [ite_eq_left (by simp only [hReqOver32, ↓reduceIte]; decide)]
  exact wp_call_trap (oomTrap_traps hClosed hOomAdapt hOomFound hGlobal) rfl

/-! ### 5d: `ByteArray.pushUInt64LE` (zero, tight-reuse, 8-byte fast-slack reuse, and grow/copy) -/

private theorem pushUInt64LETrusted_body {sm : Fir.Wasm.Module} {gf : Wasm.Function}
    {oomIdx allocIdx copyIdx relIdx retIdx : Nat}
    (hOomCall : FirTalos.callIndex? sm (.declaration ResidentAllocator.oomTrapName) = some oomIdx)
    (hAllocCall : FirTalos.callIndex? sm (.declaration ResidentByteArray.allocateName) = some allocIdx)
    (hCopyCall : FirTalos.callIndex? sm (.declaration ResidentByteArray.copyBytesName) = some copyIdx)
    (hRelCall : FirTalos.callIndex? sm (.declaration ResidentByteArray.releaseConsumedName) = some relIdx)
    (hRetCall : FirTalos.callIndex? sm (.declaration ResidentByteArray.retypeObjectName) = some retIdx)
    (hAdapt : FirTalos.function sm pushUInt64LETrusted = .ok gf) :
    gf.body = ([
      .localGet 2, .extendUI32, .wrapI64, .localSet 9,
      .localGet 1, .localSet 12,
      .localGet 0, .load32 (UInt32.ofNat headerAux1Offset), .localSet 5,
      .localGet 0, .load32 (UInt32.ofNat headerAux2Offset), .localSet 6,
      .localGet 5, .localGet 9, .add, .localSet 7,
      .localGet 7, .localGet 5, .ltU, .iff 0 0 [.call oomIdx] [],
      .localGet 9, .const 0, .eq, .iff 0 0 [.localGet 0, .ret] [],
      .const 0, .localSet 10] ++
      selectReusableProg 0 6 7 10 ++ [
      .localGet 10, .iff 0 0 [] (adaptedSelectDoubledCapacity pushUInt64LETrusted oomIdx),
      .localGet 10,
      .iff 0 0
        ([.localGet 6, .localGet 5, .sub, .const 8, .ltU,
          .iff 0 0
            (appendWideBytesProg 0 5 11 9 12)
            [.localGet 0, .const (UInt32.ofNat headerBytes), .add, .localGet 5, .add,
             .localGet 12, .store64 0],
          .localGet 0, .const 0, .add, .localGet 7, .store32 (UInt32.ofNat headerAux1Offset),
          .localGet 0, .ret])
        ([.localGet 7, .localGet 8, .call allocIdx, .localSet 4,
          .localGet 4, .const (UInt32.ofNat headerBytes), .add,
          .localGet 0, .const (UInt32.ofNat headerBytes), .add,
          .localGet 5, .call copyIdx] ++
         appendWideBytesProg 4 5 11 9 12 ++ [
          .localGet 0, .call relIdx, .localGet 4, .call retIdx, .ret])]) ++
      FirTalos.functionTerminal sm pushUInt64LETrusted :=
  adapted_ba_body
    [(ResidentAllocator.oomTrapName, oomIdx), (ResidentByteArray.allocateName, allocIdx),
     (ResidentByteArray.copyBytesName, copyIdx), (ResidentByteArray.releaseConsumedName, relIdx),
     (ResidentByteArray.retypeObjectName, retIdx)]
    hAdapt (by intro p hp; simp only [List.mem_cons, List.not_mem_nil, or_false] at hp
               rcases hp with rfl | rfl | rfl | rfl | rfl <;> assumption) rfl

/-- Loop `Wasm.wp` theorem for `appendWideBytesProg` inside `pushUInt64LETrusted` (params length 4,
locals length 12, with `objIdx ∈ {0, 4}`, `sizeIdx = 5`, `curIdx = 11`, `cntIdx = 9`, `valIdx = 12`). -/
private theorem wp_appendWideBytes_push64 {nMod : Wasm.Module} {rest : Wasm.Program}
    {Q : Wasm.Assertion Unit} {b : Wasm.Store Unit}
    {dest proof addrObj : UInt32} {val : UInt64} {cnt : Nat}
    {l0 l1 l2 l3 l4 l6 l9 l10 l11 : Wasm.Value}
    {objIdx : Nat} {size : Nat}
    (hObj : objIdx = 0 ∧ addrObj = dest ∨ objIdx = 4 ∧ l0 = .i32 addrObj)
    (hSizeL : l1 = .i32 (UInt32.ofNat size))
    (hCntPos : 0 < cnt) (hCntLe : cnt ≤ 8) (hSizeU32 : size < UInt32.size)
    (hInWr : addrObj.toNat + headerBytes + size + cnt ≤ b.mem.pages * wasmPageBytes)
    (hU32Wr : addrObj.toNat + headerBytes + size + cnt ≤ UInt32.size)
    (hNext : ∀ cur' val',
      Wasm.wp nMod rest Q { b with mem := writeBytesLE64 b.mem (addrObj + UInt32.ofNat headerBytes + UInt32.ofNat size) val cnt }
        { params := [.i32 dest, .i64 val, .i32 (UInt32.ofNat cnt), .i32 proof],
          locals := [l0, l1, l2, l3, l4, .i32 0, l6, .i32 cur', .i64 val', l9, l10, l11],
          values := [] } {}) :
    Wasm.wp nMod (appendWideBytesProg objIdx 5 11 9 12 ++ rest) Q b
      { params := [.i32 dest, .i64 val, .i32 (UInt32.ofNat cnt), .i32 proof],
        locals := [l0, l1, l2, l3, l4, .i32 (UInt32.ofNat cnt), l6, .i32 0, .i64 val, l9, l10, l11],
        values := [] } {} := by
  subst hSizeL
  have hU : UInt32.size = 4294967296 := rfl
  have hBaseAddr : UInt32.ofNat size + (UInt32.ofNat headerBytes + addrObj) =
      addrObj + UInt32.ofNat headerBytes + UInt32.ofNat size := by
    rw [UInt32.add_comm (UInt32.ofNat headerBytes) addrObj, UInt32.add_comm]
  set base := addrObj + UInt32.ofNat headerBytes + UInt32.ofNat size
  have hBaseNat : base.toNat = addrObj.toNat + headerBytes + size := by
    have hB : headerBytes = 32 := rfl
    have h1 : (addrObj + UInt32.ofNat headerBytes).toNat = addrObj.toNat + headerBytes := by
      rw [UInt32.toNat_add, UInt32.toNat_ofNat_of_lt' (by omega),
        Nat.mod_eq_of_lt (by omega)]
    rw [UInt32.toNat_add, h1, UInt32.toNat_ofNat_of_lt' hSizeU32, Nat.mod_eq_of_lt (by omega)]
  have hGetObj : ({
      params := [.i32 dest, .i64 val, .i32 (UInt32.ofNat cnt), .i32 proof],
      locals := [l0, .i32 (UInt32.ofNat size), l2, l3, l4, .i32 (UInt32.ofNat cnt), l6, .i32 0, .i64 val, l9, l10, l11],
      values := [] } : Wasm.Locals).get objIdx = some (.i32 addrObj) := by
    rcases hObj with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> rfl
  unfold appendWideBytesProg
  rw [List.cons_append, Wasm.wp_localGet_cons, hGetObj]
  simp only [List.cons_append, Wasm.wp_localGet_cons, Wasm.Locals.get,
    Wasm.wp_const_cons, Wasm.wp_add_cons, hBaseAddr, Wasm.wp_localSet_cons, Wasm.Locals.set?,
    List.length_cons, List.length_nil,
    show ¬ (5 < 4) by decide, show 5 < 4 + 12 by decide,
    show ¬ (11 < 4) by decide, show 11 < 4 + 12 by decide, ↓reduceIte,
    List.getElem?_cons_zero, List.getElem?_cons_succ, List.set_cons_zero, List.set_cons_succ,
    show 5 - 4 = 1 by decide, show 11 - 4 = 7 by decide]
  let Inv : Wasm.AssertionF Unit := fun st s =>
    ∃ k curVal, k ≤ cnt ∧
      (k < cnt → curVal = val >>> UInt64.ofNat (8 * k)) ∧
      st = { b with mem := writeBytesLE64 b.mem base val k } ∧
      s = { params := [.i32 dest, .i64 val, .i32 (UInt32.ofNat cnt), .i32 proof],
            locals := [l0, .i32 (UInt32.ofNat size), l2, l3, l4, .i32 (UInt32.ofNat (cnt - k)),
              l6, .i32 (base + UInt32.ofNat k), .i64 curVal, l9, l10, l11],
            values := [] }
  let μ : Wasm.Store Unit → Wasm.Locals → Nat := fun _ s =>
    match s.locals[5]? with
    | some (Wasm.Value.i32 rem) => rem.toNat
    | _ => 0
  have hShr0 : val >>> UInt64.ofNat (8 * 0) = val := by
    apply UInt64.toNat_inj.mp; simp
  refine Wasm.wp_loop_cons Inv μ ⟨0, val, Nat.zero_le _, fun _ => hShr0.symm, by rw [writeBytesLE64_zero], by simp⟩ ?_
  rintro st s ⟨k, curVal, hkLe, hCurVal, rfl, rfl⟩
  simp only [Wasm.wp_localGet_cons, Wasm.Locals.get, Wasm.wp_const_cons, Wasm.wp_eq_cons,
    List.length_cons, List.length_nil, show ¬ (9 < 4) by decide, show 9 < 4 + 12 by decide,
    ↓reduceIte, List.getElem?_cons_zero, List.getElem?_cons_succ, show 9 - 4 = 5 by decide]
  apply Wasm.wp_iff_cons rfl
  by_cases hDone : k = cnt
  · subst hDone
    rw [Nat.sub_self, ite_eq_left (by decide)]
    simp only [Wasm.wp_nil, List.take_zero, List.drop_zero, List.nil_append]
    exact hNext _ _
  · have hRemNe : UInt32.ofNat (cnt - k) ≠ 0 := by
      intro h0; have := congrArg UInt32.toNat h0
      rw [UInt32.toNat_ofNat_of_lt' (by omega), show (0 : UInt32).toNat = 0 from rfl] at this
      omega
    have hCV : curVal = val >>> UInt64.ofNat (8 * k) := hCurVal (by omega)
    subst hCV
    rw [ite_eq_right (by simp [hRemNe])]
    have hCurK : (base + UInt32.ofNat k).toNat = base.toNat + k := by
      rw [UInt32.toNat_add, UInt32.toNat_ofNat_of_lt' (by omega), Nat.mod_eq_of_lt (by omega)]
    have hInK : ¬ ((base + UInt32.ofNat k).toNat + (0 : UInt32).toNat + 1 >
        (writeBytesLE64 b.mem base val k).pages * 65536) := by
      rw [writeBytesLE64_pages, hCurK, hBaseNat]; unfold wasmPageBytes at hInWr; simp; omega
    have hByte := leByte64_wrap_shr val k (by omega)
    have hStep := writeBytesLE64_step b.mem base val (k := k) (by omega) (by omega)
    have hNextCur : (1 : UInt32) + (base + UInt32.ofNat k) = base + UInt32.ofNat (k + 1) := by
      rw [UInt32.add_comm 1 (base + UInt32.ofNat k), UInt32.add_assoc]
      congr 1; apply UInt32.toNat_inj.mp
      rw [UInt32.toNat_add, UInt32.toNat_ofNat_of_lt' (by omega), UInt32.toNat_ofNat_of_lt' (by omega),
        show (1 : UInt32).toNat = 1 by decide, Nat.mod_eq_of_lt (by omega)]
    have hNextRem : UInt32.ofNat (cnt - k) - 1 = UInt32.ofNat (cnt - (k + 1)) := by
      apply UInt32.toNat_inj.mp
      rw [UInt32.toNat_sub, UInt32.toNat_ofNat_of_lt' (by omega),
        UInt32.toNat_ofNat_of_lt' (by omega), show (1 : UInt32).toNat = 1 by decide]
      omega
    simp only [Wasm.wp_localGet_cons, Wasm.Locals.get, Wasm.wp_wrapI64_cons, Wasm.wp_store8_cons,
      ite_eq_right hInK, UInt32.add_zero, hByte, hStep, Wasm.wp_const_cons, Wasm.wp_add_cons,
      hNextCur, Wasm.wp_constI64_cons, Wasm.wp_shrUI64_cons, Wasm.wp_sub_cons, hNextRem,
      Wasm.wp_localSet_cons, Wasm.Locals.set?, Wasm.wp_br_cons,
      List.length_cons, List.length_nil,
      show ¬ (9 < 4) by decide, show 9 < 4 + 12 by decide,
      show ¬ (11 < 4) by decide, show 11 < 4 + 12 by decide,
      show ¬ (12 < 4) by decide, show 12 < 4 + 12 by decide, ↓reduceIte,
      List.getElem?_cons_zero, List.getElem?_cons_succ, List.set_cons_zero, List.set_cons_succ,
      show 9 - 4 = 5 by decide, show 11 - 4 = 7 by decide, show 12 - 4 = 8 by decide]
    refine ⟨⟨k + 1, (val >>> UInt64.ofNat (8 * k)) >>> ((8 : UInt64) % 64), by omega,
      fun hLt => shrUI64_step val k (by omega), rfl, rfl⟩, ?_⟩
    dsimp only [μ, List.getElem?_cons_zero, List.getElem?_cons_succ]
    rw [UInt32.toNat_ofNat_of_lt' (by omega), UInt32.toNat_ofNat_of_lt' (by omega)]
    omega

/-- `ByteArray.pushUInt64LE` (trusted, `count = 0`): returns `dest` unchanged with zero writes. -/
theorem pushUInt64LE_zero_runs {sm : Fir.Wasm.Module} {n : Wasm.Module}
    {fIdx oomIdx allocIdx copyIdx relIdx retIdx : Nat} {gf : Wasm.Function}
    {b : Wasm.Store Unit} {dest proof : UInt32} {val : UInt64} {size cap : Nat}
    {tail : List Wasm.Value}
    (hClosed : n.imports = [])
    (hOomCall : FirTalos.callIndex? sm (.declaration ResidentAllocator.oomTrapName) = some oomIdx)
    (hAllocCall : FirTalos.callIndex? sm (.declaration ResidentByteArray.allocateName) = some allocIdx)
    (hCopyCall : FirTalos.callIndex? sm (.declaration ResidentByteArray.copyBytesName) = some copyIdx)
    (hRelCall : FirTalos.callIndex? sm (.declaration ResidentByteArray.releaseConsumedName) = some relIdx)
    (hRetCall : FirTalos.callIndex? sm (.declaration ResidentByteArray.retypeObjectName) = some retIdx)
    (hAdapt : FirTalos.function sm pushUInt64LETrusted = .ok gf)
    (hFound : n.funcs[fIdx]? = some gf)
    (hInHdr : dest.toNat + headerBytes ≤ b.mem.pages * wasmPageBytes)
    (hSz : b.mem.read32 (dest + UInt32.ofNat headerAux1Offset) = UInt32.ofNat size)
    (hCap : b.mem.read32 (dest + UInt32.ofNat headerAux2Offset) = UInt32.ofNat cap) :
    Wasm.TerminatesWith {} n fIdx b
      ([.i32 proof, .i32 0, .i64 val, .i32 dest] ++ tail)
      (fun b' out => b' = b ∧ out = .i32 dest :: tail) := by
  have hSig := FirTalos.Correctness.function_preserves_signature hAdapt
  have hNP : gf.numParams = 4 := by simp [Wasm.Function.numParams, hSig.1, pushUInt64LETrusted, pushUInt64LEFunctionFor]
  have hNR : gf.results.length = 1 := by simp [hSig.2.2, pushUInt64LETrusted, pushUInt64LEFunctionFor]
  have hLoc : gf.locals = [.i32, .i32, .i32, .i32, .i32, .i32, .i32, .i32, .i64, .i32, .i32, .i32] := by
    simp [hSig.2.1, pushUInt64LETrusted, pushUInt64LEFunctionFor, FirTalos.abiKind, FirTalos.valueType, AbiKind.valueType]
  refine terminatesWith_of_wp_closed hClosed hFound ?_
  rw [pushUInt64LETrusted_body hOomCall hAllocCall hCopyCall hRelCall hRetCall hAdapt]
  have hInitEq : gf.toLocals (([Wasm.Value.i32 proof, Wasm.Value.i32 0, Wasm.Value.i64 val, Wasm.Value.i32 dest] ++ tail).take gf.numParams).reverse =
      { params := [.i32 dest, .i64 val, .i32 0, .i32 proof],
        locals := [.i32 0, .i32 0, .i32 0, .i32 0, .i32 0, .i32 0, .i32 0, .i32 0, .i64 0, .i32 0, .i32 0, .i32 0],
        values := [] } := by
    simp [Wasm.Function.toLocals, hNP, hLoc, Wasm.ValueType.zero]
  rw [hInitEq]
  have hB20 : ¬ (dest.toNat + (UInt32.ofNat headerAux1Offset).toNat + 4 > b.mem.pages * 65536) := by
    unfold wasmPageBytes headerBytes headerAux1Offset at *; simp; omega
  have hB24 : ¬ (dest.toNat + (UInt32.ofNat headerAux2Offset).toNat + 4 > b.mem.pages * 65536) := by
    unfold wasmPageBytes headerBytes headerAux2Offset at *; simp; omega
  have hWrap0 : UInt32.ofNat ((UInt64.ofNat (0 : UInt32).toNat).toNat % 2 ^ 32) = 0 := by decide
  have hNotLtSelf : ¬ (UInt32.ofNat size < UInt32.ofNat size) := Nat.lt_irrefl _
  simp only [List.append_assoc, List.cons_append, Wasm.wp_localGet_cons, Wasm.Locals.get,
    Wasm.wp_extendUI32_cons, Wasm.wp_wrapI64_cons, hWrap0, Wasm.wp_localSet_cons, Wasm.Locals.set?,
    Wasm.wp_load32_cons, ite_eq_right hB20, ite_eq_right hB24, hSz, hCap, Wasm.wp_add_cons,
    UInt32.zero_add, Wasm.wp_ltU_cons,
    List.length_cons, List.length_nil, show 0 < 4 by decide, show 1 < 4 by decide, show 2 < 4 by decide,
    show ¬ (5 < 4) by decide, show 5 < 4 + 12 by decide,
    show ¬ (6 < 4) by decide, show 6 < 4 + 12 by decide,
    show ¬ (7 < 4) by decide, show 7 < 4 + 12 by decide,
    show ¬ (9 < 4) by decide, show 9 < 4 + 12 by decide,
    show ¬ (12 < 4) by decide, show 12 < 4 + 12 by decide, ↓reduceIte,
    List.getElem?_cons_zero, List.getElem?_cons_succ, List.set_cons_zero, List.set_cons_succ,
    show 5 - 4 = 1 by decide, show 6 - 4 = 2 by decide, show 7 - 4 = 3 by decide,
    show 9 - 4 = 5 by decide, show 12 - 4 = 8 by decide]
  apply Wasm.wp_iff_cons rfl; rw [ite_eq_right (by simp [hNotLtSelf])]; rw [Wasm.wp_nil]; dsimp only
  simp only [List.take_zero, List.drop_zero, List.nil_append, Wasm.wp_localGet_cons, Wasm.Locals.get,
    Wasm.wp_const_cons, Wasm.wp_eq_cons, List.length_cons, List.length_nil,
    show ¬ (9 < 4) by decide, show 9 < 4 + 12 by decide, ↓reduceIte,
    List.getElem?_cons_zero, List.getElem?_cons_succ, show 9 - 4 = 5 by decide]
  apply Wasm.wp_iff_cons rfl; rw [ite_eq_left (by decide)]
  simp only [Wasm.wp_localGet_cons, Wasm.Locals.get, Wasm.wp_ret_cons,
    List.length_cons, List.length_nil, show 0 < 4 by decide, ↓reduceIte, List.getElem?_cons_zero,
    FunctionBodyPost, hNP, hNR, List.drop_succ_cons, List.drop_zero, List.take_succ_cons,
    List.take_zero, List.nil_append]
  exact ⟨trivial, rfl⟩

/-- `ByteArray.pushUInt64LE` (trusted, exclusive reuse, 8-byte fast path `8 ≤ cap - size`):
writes 8 bytes via `i64Store` strictly inside allocated capacity slack `[size, size + 8) ⊆ [size, cap)`,
updates `aux1 := size + cnt`, and returns `dest`. -/
theorem pushUInt64LE_reuse_fast_runs {sm : Fir.Wasm.Module} {n : Wasm.Module}
    {fIdx oomIdx allocIdx copyIdx relIdx retIdx : Nat} {gf : Wasm.Function}
    {b : Wasm.Store Unit} {dest proof : UInt32} {val : UInt64} {size cap cnt : Nat}
    {tail : List Wasm.Value}
    (hClosed : n.imports = [])
    (hOomCall : FirTalos.callIndex? sm (.declaration ResidentAllocator.oomTrapName) = some oomIdx)
    (hAllocCall : FirTalos.callIndex? sm (.declaration ResidentByteArray.allocateName) = some allocIdx)
    (hCopyCall : FirTalos.callIndex? sm (.declaration ResidentByteArray.copyBytesName) = some copyIdx)
    (hRelCall : FirTalos.callIndex? sm (.declaration ResidentByteArray.releaseConsumedName) = some relIdx)
    (hRetCall : FirTalos.callIndex? sm (.declaration ResidentByteArray.retypeObjectName) = some retIdx)
    (hAdapt : FirTalos.function sm pushUInt64LETrusted = .ok gf)
    (hFound : n.funcs[fIdx]? = some gf)
    (hCntPos : 0 < cnt) (hCntLe : cnt ≤ 8)
    (hSlack : size + 8 ≤ cap) (hCapU32 : cap < UInt32.size)
    (hInHdr : dest.toNat + headerBytes ≤ b.mem.pages * wasmPageBytes)
    (hFlags : b.mem.read32 (dest + UInt32.ofNat headerFlagsOffset) = liveFlag)
    (hRc : b.mem.read32 (dest + UInt32.ofNat headerRefCountOffset) = 1)
    (hSz : b.mem.read32 (dest + UInt32.ofNat headerAux1Offset) = UInt32.ofNat size)
    (hCap : b.mem.read32 (dest + UInt32.ofNat headerAux2Offset) = UInt32.ofNat cap)
    (hInWr : dest.toNat + headerBytes + size + 8 ≤ b.mem.pages * wasmPageBytes)
    (hU32Wr : dest.toNat + headerBytes + size ≤ UInt32.size - 8) :
    Wasm.TerminatesWith {} n fIdx b
      ([.i32 proof, .i32 (UInt32.ofNat cnt), .i64 val, .i32 dest] ++ tail)
      (fun b' out =>
        b' = { b with mem := ((b.mem.write64 (dest + UInt32.ofNat headerBytes + UInt32.ofNat size) val).write32
            (dest + UInt32.ofNat headerAux1Offset) (UInt32.ofNat (size + cnt))) } ∧
        out = .i32 dest :: tail) := by
  have hSig := FirTalos.Correctness.function_preserves_signature hAdapt
  have hNP : gf.numParams = 4 := by simp [Wasm.Function.numParams, hSig.1, pushUInt64LETrusted, pushUInt64LEFunctionFor]
  have hNR : gf.results.length = 1 := by simp [hSig.2.2, pushUInt64LETrusted, pushUInt64LEFunctionFor]
  have hLoc : gf.locals = [.i32, .i32, .i32, .i32, .i32, .i32, .i32, .i32, .i64, .i32, .i32, .i32] := by
    simp [hSig.2.1, pushUInt64LETrusted, pushUInt64LEFunctionFor, FirTalos.abiKind, FirTalos.valueType, AbiKind.valueType]
  refine terminatesWith_of_wp_closed hClosed hFound ?_
  rw [pushUInt64LETrusted_body hOomCall hAllocCall hCopyCall hRelCall hRetCall hAdapt]
  have hInitEq : gf.toLocals (([Wasm.Value.i32 proof, Wasm.Value.i32 (UInt32.ofNat cnt), Wasm.Value.i64 val, Wasm.Value.i32 dest] ++ tail).take gf.numParams).reverse =
      { params := [.i32 dest, .i64 val, .i32 (UInt32.ofNat cnt), .i32 proof],
        locals := [.i32 0, .i32 0, .i32 0, .i32 0, .i32 0, .i32 0, .i32 0, .i32 0, .i64 0, .i32 0, .i32 0, .i32 0],
        values := [] } := by
    simp [Wasm.Function.toLocals, hNP, hLoc, Wasm.ValueType.zero]
  rw [hInitEq]
  have hU : UInt32.size = 4294967296 := rfl
  have hWrap : UInt32.ofNat ((UInt64.ofNat (UInt32.ofNat cnt).toNat).toNat % 2 ^ 32) = UInt32.ofNat cnt := by
    have hCntU32 : (UInt32.ofNat cnt).toNat = cnt := UInt32.toNat_ofNat_of_lt' (by omega)
    apply UInt32.toNat_inj.mp
    rw [hCntU32, UInt64.toNat_ofNat_of_lt' (by unfold UInt64.size; omega),
      Nat.mod_eq_of_lt (by omega), UInt32.toNat_ofNat_of_lt' (by omega)]
  have hAddCnt : UInt32.ofNat cnt + UInt32.ofNat size = UInt32.ofNat (size + cnt) := by
    apply UInt32.toNat_inj.mp
    rw [UInt32.toNat_add, UInt32.toNat_ofNat_of_lt' (by omega), UInt32.toNat_ofNat_of_lt' (by omega),
      UInt32.toNat_ofNat_of_lt' (by omega), Nat.mod_eq_of_lt (by omega)]; omega
  have hNoOv : ¬ (UInt32.ofNat (size + cnt) < UInt32.ofNat size) := by
    change ¬ ((UInt32.ofNat (size + cnt)).toNat < (UInt32.ofNat size).toNat)
    rw [UInt32.toNat_ofNat_of_lt' (by omega), UInt32.toNat_ofNat_of_lt' (by omega)]; omega
  have hCntNe0 : UInt32.ofNat cnt ≠ 0 := by
    intro h0; have := congrArg UInt32.toNat h0
    rw [UInt32.toNat_ofNat_of_lt' (by omega), show (0 : UInt32).toNat = 0 from rfl] at this; omega
  have hSubSlack : ¬ (UInt32.ofNat cap - UInt32.ofNat size < 8) := by
    change ¬ ((UInt32.ofNat cap - UInt32.ofNat size).toNat < (8 : UInt32).toNat)
    rw [UInt32.toNat_sub, UInt32.toNat_ofNat_of_lt' hCapU32, UInt32.toNat_ofNat_of_lt' (by omega),
      show (8 : UInt32).toNat = 8 by decide]; omega
  have hB20 : ¬ (dest.toNat + (UInt32.ofNat headerAux1Offset).toNat + 4 > b.mem.pages * 65536) := by
    unfold wasmPageBytes headerBytes headerAux1Offset at *; simp; omega
  have hB24 : ¬ (dest.toNat + (UInt32.ofNat headerAux2Offset).toNat + 4 > b.mem.pages * 65536) := by
    unfold wasmPageBytes headerBytes headerAux2Offset at *; simp; omega
  simp only [List.append_assoc, List.cons_append, Wasm.wp_localGet_cons, Wasm.Locals.get,
    Wasm.wp_extendUI32_cons, Wasm.wp_wrapI64_cons, hWrap, Wasm.wp_localSet_cons, Wasm.Locals.set?,
    Wasm.wp_load32_cons, ite_eq_right hB20, ite_eq_right hB24, hSz, hCap, Wasm.wp_add_cons,
    hAddCnt, Wasm.wp_ltU_cons,
    List.length_cons, List.length_nil, show 0 < 4 by decide, show 1 < 4 by decide, show 2 < 4 by decide,
    show ¬ (5 < 4) by decide, show 5 < 4 + 12 by decide,
    show ¬ (6 < 4) by decide, show 6 < 4 + 12 by decide,
    show ¬ (7 < 4) by decide, show 7 < 4 + 12 by decide,
    show ¬ (9 < 4) by decide, show 9 < 4 + 12 by decide,
    show ¬ (12 < 4) by decide, show 12 < 4 + 12 by decide, ↓reduceIte,
    List.getElem?_cons_zero, List.getElem?_cons_succ, List.set_cons_zero, List.set_cons_succ,
    show 5 - 4 = 1 by decide, show 6 - 4 = 2 by decide, show 7 - 4 = 3 by decide,
    show 9 - 4 = 5 by decide, show 12 - 4 = 8 by decide]
  apply Wasm.wp_iff_cons rfl; rw [ite_eq_right (by simp only [hNoOv, ↓reduceIte]; decide)]; rw [Wasm.wp_nil]; dsimp only
  simp only [List.take_zero, List.drop_zero, List.nil_append, Wasm.wp_localGet_cons, Wasm.Locals.get,
    Wasm.wp_const_cons, Wasm.wp_eq_cons, List.length_cons, List.length_nil,
    show ¬ (9 < 4) by decide, show 9 < 4 + 12 by decide, ↓reduceIte,
    List.getElem?_cons_zero, List.getElem?_cons_succ, show 9 - 4 = 5 by decide]
  apply Wasm.wp_iff_cons rfl; rw [ite_eq_right (by simp only [hCntNe0, ↓reduceIte]; decide)]; rw [Wasm.wp_nil]; dsimp only
  simp only [List.take_zero, List.drop_zero, List.nil_append, Wasm.wp_const_cons,
    Wasm.wp_localSet_cons, Wasm.Locals.set?, List.length_cons, List.length_nil,
    show ¬ (10 < 4) by decide, show 10 < 4 + 12 by decide, ↓reduceIte,
    List.set_cons_zero, List.set_cons_succ, show 10 - 4 = 6 by decide]
  refine wp_selectReusable_true
    (loc' := {
      params := [.i32 dest, .i64 val, .i32 (UInt32.ofNat cnt), .i32 proof],
      locals := [.i32 0, .i32 (UInt32.ofNat size), .i32 (UInt32.ofNat cap),
        .i32 (UInt32.ofNat (size + cnt)), .i32 0, .i32 (UInt32.ofNat cnt), .i32 1,
        .i32 0, .i64 val, .i32 0, .i32 0, .i32 0],
      values := [] })
    (by rfl) (by rfl) (by rfl) (by rfl)
    (by rw [UInt32.toNat_ofNat_of_lt' (by omega), UInt32.toNat_ofNat_of_lt' hCapU32]; omega)
    hInHdr hFlags hRc ?_
  simp only [Wasm.wp_localGet_cons, Wasm.Locals.get, List.length_cons, List.length_nil,
    show ¬ (10 < 4) by decide, show 10 < 4 + 12 by decide, ↓reduceIte,
    List.getElem?_cons_zero, List.getElem?_cons_succ, show 10 - 4 = 6 by decide]
  apply Wasm.wp_iff_cons rfl; rw [ite_eq_left (by decide)]; rw [Wasm.wp_nil]; dsimp only
  simp only [List.take_zero, List.drop_zero, List.nil_append, Wasm.wp_localGet_cons, Wasm.Locals.get,
    List.length_cons, List.length_nil, show ¬ (10 < 4) by decide, show 10 < 4 + 12 by decide, ↓reduceIte,
    List.getElem?_cons_zero, List.getElem?_cons_succ, show 10 - 4 = 6 by decide]
  apply Wasm.wp_iff_cons rfl; rw [ite_eq_left (by decide)]
  simp only [Wasm.wp_localGet_cons, Wasm.Locals.get, Wasm.wp_sub_cons, Wasm.wp_const_cons,
    Wasm.wp_ltU_cons, List.length_cons, List.length_nil,
    show ¬ (5 < 4) by decide, show 5 < 4 + 12 by decide,
    show ¬ (6 < 4) by decide, show 6 < 4 + 12 by decide, ↓reduceIte,
    List.getElem?_cons_zero, List.getElem?_cons_succ, show 5 - 4 = 1 by decide, show 6 - 4 = 2 by decide]
  apply Wasm.wp_iff_cons rfl; rw [ite_eq_right (by simp only [hSubSlack, ↓reduceIte]; decide)]
  have hPtr : (UInt32.ofNat size + (UInt32.ofNat headerBytes + dest)).toNat =
      dest.toNat + headerBytes + size := by
    have hB : headerBytes = 32 := rfl
    have h1 : (UInt32.ofNat headerBytes + dest).toNat = dest.toNat + headerBytes := by
      rw [UInt32.toNat_add, UInt32.toNat_ofNat_of_lt' (by omega),
        Nat.mod_eq_of_lt (by omega)]; omega
    rw [UInt32.toNat_add, h1, UInt32.toNat_ofNat_of_lt' (by omega), Nat.mod_eq_of_lt (by omega)]; omega
  have hPtrEq : UInt32.ofNat size + (UInt32.ofNat headerBytes + dest) =
      dest + UInt32.ofNat headerBytes + UInt32.ofNat size := by
    rw [UInt32.add_comm (UInt32.ofNat headerBytes) dest, UInt32.add_comm]
  have hBoundWr : ¬ ((dest + UInt32.ofNat headerBytes + UInt32.ofNat size).toNat + (0 : UInt32).toNat + 8 >
      b.mem.pages * 65536) := by
    rw [← hPtrEq, hPtr]; unfold wasmPageBytes at hInWr; simp; omega
  have hWr64Pages : ∀ (m : Wasm.Mem) a v, (m.write64 a v).pages = m.pages := fun _ _ _ => rfl
  simp only [Wasm.wp_localGet_cons, Wasm.Locals.get, Wasm.wp_const_cons, Wasm.wp_add_cons,
    Wasm.wp_store64_cons, ite_eq_right hBoundWr, UInt32.add_zero, hPtrEq, Wasm.wp_nil,
    List.take_zero, List.drop_zero, List.nil_append, UInt32.zero_add,
    Wasm.wp_store32_cons, hWr64Pages, ite_eq_right hB20, Wasm.wp_ret_cons,
    List.length_cons, List.length_nil, show 0 < 4 by decide,
    show ¬ (5 < 4) by decide, show 5 < 4 + 12 by decide,
    show ¬ (7 < 4) by decide, show 7 < 4 + 12 by decide,
    show ¬ (12 < 4) by decide, show 12 < 4 + 12 by decide, ↓reduceIte,
    List.getElem?_cons_zero, List.getElem?_cons_succ,
    show 5 - 4 = 1 by decide, show 7 - 4 = 3 by decide, show 12 - 4 = 8 by decide,
    FunctionBodyPost, hNP, hNR, List.drop_succ_cons, List.drop_zero, List.take_succ_cons,
    List.take_zero, List.nil_append]
  exact ⟨trivial, rfl⟩

set_option maxRecDepth 2048 in
/-- `ByteArray.pushUInt64LE` (trusted, exclusive reuse, tight capacity `cap - size < 8`):
uses byte-wise `appendWideBytes` loop so zero bytes past `size + cnt` are touched, updates
`aux1 := size + cnt`, and returns `dest`. -/
theorem pushUInt64LE_reuse_tight_runs {sm : Fir.Wasm.Module} {n : Wasm.Module}
    {fIdx oomIdx allocIdx copyIdx relIdx retIdx : Nat} {gf : Wasm.Function}
    {b : Wasm.Store Unit} {dest proof : UInt32} {val : UInt64} {size cap cnt : Nat}
    {tail : List Wasm.Value}
    (hClosed : n.imports = [])
    (hOomCall : FirTalos.callIndex? sm (.declaration ResidentAllocator.oomTrapName) = some oomIdx)
    (hAllocCall : FirTalos.callIndex? sm (.declaration ResidentByteArray.allocateName) = some allocIdx)
    (hCopyCall : FirTalos.callIndex? sm (.declaration ResidentByteArray.copyBytesName) = some copyIdx)
    (hRelCall : FirTalos.callIndex? sm (.declaration ResidentByteArray.releaseConsumedName) = some relIdx)
    (hRetCall : FirTalos.callIndex? sm (.declaration ResidentByteArray.retypeObjectName) = some retIdx)
    (hAdapt : FirTalos.function sm pushUInt64LETrusted = .ok gf)
    (hFound : n.funcs[fIdx]? = some gf)
    (hCntPos : 0 < cnt) (hCntLt : cnt < 8)
    (hFit : size + cnt ≤ cap) (hTight : cap < size + 8) (hCapU32 : cap < UInt32.size)
    (hInHdr : dest.toNat + headerBytes ≤ b.mem.pages * wasmPageBytes)
    (hFlags : b.mem.read32 (dest + UInt32.ofNat headerFlagsOffset) = liveFlag)
    (hRc : b.mem.read32 (dest + UInt32.ofNat headerRefCountOffset) = 1)
    (hSz : b.mem.read32 (dest + UInt32.ofNat headerAux1Offset) = UInt32.ofNat size)
    (hCap : b.mem.read32 (dest + UInt32.ofNat headerAux2Offset) = UInt32.ofNat cap)
    (hInWr : dest.toNat + headerBytes + size + cnt ≤ b.mem.pages * wasmPageBytes)
    (hU32Wr : dest.toNat + headerBytes + size + cnt ≤ UInt32.size) :
    Wasm.TerminatesWith {} n fIdx b
      ([.i32 proof, .i32 (UInt32.ofNat cnt), .i64 val, .i32 dest] ++ tail)
      (fun b' out =>
        b' = { b with mem := ((writeBytesLE64 b.mem (dest + UInt32.ofNat headerBytes + UInt32.ofNat size) val cnt).write32
            (dest + UInt32.ofNat headerAux1Offset) (UInt32.ofNat (size + cnt))) } ∧
        out = .i32 dest :: tail) := by
  have hSig := FirTalos.Correctness.function_preserves_signature hAdapt
  have hNP : gf.numParams = 4 := by simp [Wasm.Function.numParams, hSig.1, pushUInt64LETrusted, pushUInt64LEFunctionFor]
  have hNR : gf.results.length = 1 := by simp [hSig.2.2, pushUInt64LETrusted, pushUInt64LEFunctionFor]
  have hLoc : gf.locals = [.i32, .i32, .i32, .i32, .i32, .i32, .i32, .i32, .i64, .i32, .i32, .i32] := by
    simp [hSig.2.1, pushUInt64LETrusted, pushUInt64LEFunctionFor, FirTalos.abiKind, FirTalos.valueType, AbiKind.valueType]
  refine terminatesWith_of_wp_closed hClosed hFound ?_
  rw [pushUInt64LETrusted_body hOomCall hAllocCall hCopyCall hRelCall hRetCall hAdapt]
  have hInitEq : gf.toLocals (([Wasm.Value.i32 proof, Wasm.Value.i32 (UInt32.ofNat cnt), Wasm.Value.i64 val, Wasm.Value.i32 dest] ++ tail).take gf.numParams).reverse =
      { params := [.i32 dest, .i64 val, .i32 (UInt32.ofNat cnt), .i32 proof],
        locals := [.i32 0, .i32 0, .i32 0, .i32 0, .i32 0, .i32 0, .i32 0, .i32 0, .i64 0, .i32 0, .i32 0, .i32 0],
        values := [] } := by
    simp [Wasm.Function.toLocals, hNP, hLoc, Wasm.ValueType.zero]
  rw [hInitEq]
  have hU : UInt32.size = 4294967296 := rfl
  have hWrap : UInt32.ofNat ((UInt64.ofNat (UInt32.ofNat cnt).toNat).toNat % 2 ^ 32) = UInt32.ofNat cnt := by
    have hCntU32 : (UInt32.ofNat cnt).toNat = cnt := UInt32.toNat_ofNat_of_lt' (by omega)
    apply UInt32.toNat_inj.mp
    rw [hCntU32, UInt64.toNat_ofNat_of_lt' (by unfold UInt64.size; omega),
      Nat.mod_eq_of_lt (by omega), UInt32.toNat_ofNat_of_lt' (by omega)]
  have hAddCnt : UInt32.ofNat cnt + UInt32.ofNat size = UInt32.ofNat (size + cnt) := by
    apply UInt32.toNat_inj.mp
    rw [UInt32.toNat_add, UInt32.toNat_ofNat_of_lt' (by omega), UInt32.toNat_ofNat_of_lt' (by omega),
      UInt32.toNat_ofNat_of_lt' (by omega), Nat.mod_eq_of_lt (by omega)]; omega
  have hNoOv : ¬ (UInt32.ofNat (size + cnt) < UInt32.ofNat size) := by
    change ¬ ((UInt32.ofNat (size + cnt)).toNat < (UInt32.ofNat size).toNat)
    rw [UInt32.toNat_ofNat_of_lt' (by omega), UInt32.toNat_ofNat_of_lt' (by omega)]; omega
  have hCntNe0 : UInt32.ofNat cnt ≠ 0 := by
    intro h0; have := congrArg UInt32.toNat h0
    rw [UInt32.toNat_ofNat_of_lt' (by omega), show (0 : UInt32).toNat = 0 from rfl] at this; omega
  have hSubTight : UInt32.ofNat cap - UInt32.ofNat size < 8 := by
    change (UInt32.ofNat cap - UInt32.ofNat size).toNat < (8 : UInt32).toNat
    rw [UInt32.toNat_sub, UInt32.toNat_ofNat_of_lt' hCapU32, UInt32.toNat_ofNat_of_lt' (by omega),
      show (8 : UInt32).toNat = 8 by decide]; omega
  have hB20 : ¬ (dest.toNat + (UInt32.ofNat headerAux1Offset).toNat + 4 > b.mem.pages * 65536) := by
    unfold wasmPageBytes headerBytes headerAux1Offset at *; simp; omega
  have hB24 : ¬ (dest.toNat + (UInt32.ofNat headerAux2Offset).toNat + 4 > b.mem.pages * 65536) := by
    unfold wasmPageBytes headerBytes headerAux2Offset at *; simp; omega
  simp only [List.append_assoc, List.cons_append, Wasm.wp_localGet_cons, Wasm.Locals.get,
    Wasm.wp_extendUI32_cons, Wasm.wp_wrapI64_cons, hWrap, Wasm.wp_localSet_cons, Wasm.Locals.set?,
    Wasm.wp_load32_cons, ite_eq_right hB20, ite_eq_right hB24, hSz, hCap, Wasm.wp_add_cons,
    hAddCnt, Wasm.wp_ltU_cons,
    List.length_cons, List.length_nil, show 0 < 4 by decide, show 1 < 4 by decide, show 2 < 4 by decide,
    show ¬ (5 < 4) by decide, show 5 < 4 + 12 by decide,
    show ¬ (6 < 4) by decide, show 6 < 4 + 12 by decide,
    show ¬ (7 < 4) by decide, show 7 < 4 + 12 by decide,
    show ¬ (9 < 4) by decide, show 9 < 4 + 12 by decide,
    show ¬ (12 < 4) by decide, show 12 < 4 + 12 by decide, ↓reduceIte,
    List.getElem?_cons_zero, List.getElem?_cons_succ, List.set_cons_zero, List.set_cons_succ,
    show 5 - 4 = 1 by decide, show 6 - 4 = 2 by decide, show 7 - 4 = 3 by decide,
    show 9 - 4 = 5 by decide, show 12 - 4 = 8 by decide]
  apply Wasm.wp_iff_cons rfl; rw [ite_eq_right (by simp only [hNoOv, ↓reduceIte]; decide)]; rw [Wasm.wp_nil]; dsimp only
  simp only [List.take_zero, List.drop_zero, List.nil_append, Wasm.wp_localGet_cons, Wasm.Locals.get,
    Wasm.wp_const_cons, Wasm.wp_eq_cons, List.length_cons, List.length_nil,
    show ¬ (9 < 4) by decide, show 9 < 4 + 12 by decide, ↓reduceIte,
    List.getElem?_cons_zero, List.getElem?_cons_succ, show 9 - 4 = 5 by decide]
  apply Wasm.wp_iff_cons rfl; rw [ite_eq_right (by simp only [hCntNe0, ↓reduceIte]; decide)]; rw [Wasm.wp_nil]; dsimp only
  simp only [List.take_zero, List.drop_zero, List.nil_append, Wasm.wp_const_cons,
    Wasm.wp_localSet_cons, Wasm.Locals.set?, List.length_cons, List.length_nil,
    show ¬ (10 < 4) by decide, show 10 < 4 + 12 by decide, ↓reduceIte,
    List.set_cons_zero, List.set_cons_succ, show 10 - 4 = 6 by decide]
  refine wp_selectReusable_true
    (loc' := {
      params := [.i32 dest, .i64 val, .i32 (UInt32.ofNat cnt), .i32 proof],
      locals := [.i32 0, .i32 (UInt32.ofNat size), .i32 (UInt32.ofNat cap),
        .i32 (UInt32.ofNat (size + cnt)), .i32 0, .i32 (UInt32.ofNat cnt), .i32 1,
        .i32 0, .i64 val, .i32 0, .i32 0, .i32 0],
      values := [] })
    (by rfl) (by rfl) (by rfl) (by rfl)
    (by rw [UInt32.toNat_ofNat_of_lt' (by omega), UInt32.toNat_ofNat_of_lt' hCapU32]; exact hFit)
    hInHdr hFlags hRc ?_
  simp only [Wasm.wp_localGet_cons, Wasm.Locals.get, List.length_cons, List.length_nil,
    show ¬ (10 < 4) by decide, show 10 < 4 + 12 by decide, ↓reduceIte,
    List.getElem?_cons_zero, List.getElem?_cons_succ, show 10 - 4 = 6 by decide]
  apply Wasm.wp_iff_cons rfl; rw [ite_eq_left (by decide)]; rw [Wasm.wp_nil]; dsimp only
  simp only [List.take_zero, List.drop_zero, List.nil_append, Wasm.wp_localGet_cons, Wasm.Locals.get,
    List.length_cons, List.length_nil, show ¬ (10 < 4) by decide, show 10 < 4 + 12 by decide, ↓reduceIte,
    List.getElem?_cons_zero, List.getElem?_cons_succ, show 10 - 4 = 6 by decide]
  apply Wasm.wp_iff_cons rfl; rw [ite_eq_left (by decide)]
  simp only [Wasm.wp_localGet_cons, Wasm.Locals.get, Wasm.wp_sub_cons, Wasm.wp_const_cons,
    Wasm.wp_ltU_cons, List.length_cons, List.length_nil,
    show ¬ (5 < 4) by decide, show 5 < 4 + 12 by decide,
    show ¬ (6 < 4) by decide, show 6 < 4 + 12 by decide, ↓reduceIte,
    List.getElem?_cons_zero, List.getElem?_cons_succ, show 5 - 4 = 1 by decide, show 6 - 4 = 2 by decide]
  apply Wasm.wp_iff_cons rfl; rw [ite_eq_left (by simp only [hSubTight, ↓reduceIte]; decide)]
  rw [← List.append_nil (appendWideBytesProg 0 5 11 9 12)]
  refine wp_appendWideBytes_push64 (Or.inl ⟨rfl, rfl⟩) rfl hCntPos (by omega) (by omega) hInWr hU32Wr ?_
  intro cur' val'
  rw [Wasm.wp_nil]; dsimp only
  simp only [List.take_zero, List.drop_zero, List.nil_append]
  simp only [Wasm.wp_localGet_cons, Wasm.Locals.get, Wasm.wp_const_cons, Wasm.wp_add_cons,
    UInt32.zero_add, List.length_cons, List.length_nil, show 0 < 4 by decide,
    show ¬ (7 < 4) by decide, show 7 < 4 + 12 by decide, ↓reduceIte,
    List.getElem?_cons_zero, List.getElem?_cons_succ, show 7 - 4 = 3 by decide]
  rw [Wasm.wp_store32_cons]; dsimp only
  rw [writeBytesLE64_pages, ite_eq_right hB20]
  simp only [Wasm.wp_localGet_cons, Wasm.Locals.get, Wasm.wp_ret_cons,
    List.length_cons, List.length_nil, show 0 < 4 by decide, ↓reduceIte, List.getElem?_cons_zero,
    FunctionBodyPost, hNP, hNR, List.drop_succ_cons, List.drop_zero, List.take_succ_cons,
    List.take_zero]
  exact ⟨trivial, rfl⟩

/-- `ByteArray.pushUInt64LE` (trusted, shared/grow path): allocates with the emitter's clamped
doubled capacity,
copies prefix via `copyBytes`, writes low `cnt` LE bytes of `val` via `appendWideBytes`, releases
`dest`, retypes `newAddr`, and returns `newAddr`. -/
theorem pushUInt64LE_grow_runs {sm : Fir.Wasm.Module} {n : Wasm.Module}
    {fIdx oomIdx allocIdx copyIdx relIdx retIdx : Nat} {gf : Wasm.Function}
    {b b1 b2 b3 : Wasm.Store Unit} {dest newAddr proof flags rc : UInt32} {val : UInt64}
    {size cap cnt : Nat} {tail : List Wasm.Value}
    (hClosed : n.imports = [])
    (hOomCall : FirTalos.callIndex? sm (.declaration ResidentAllocator.oomTrapName) = some oomIdx)
    (hAllocCall : FirTalos.callIndex? sm (.declaration ResidentByteArray.allocateName) = some allocIdx)
    (hCopyCall : FirTalos.callIndex? sm (.declaration ResidentByteArray.copyBytesName) = some copyIdx)
    (hRelCall : FirTalos.callIndex? sm (.declaration ResidentByteArray.releaseConsumedName) = some relIdx)
    (hRetCall : FirTalos.callIndex? sm (.declaration ResidentByteArray.retypeObjectName) = some retIdx)
    (hAdapt : FirTalos.function sm pushUInt64LETrusted = .ok gf)
    (hFound : n.funcs[fIdx]? = some gf)
    (hCntPos : 0 < cnt) (hCntLe : cnt ≤ 8)
    (hRequiredLeMax : size + cnt ≤ ResidentContainerLayout.maxContainerBytes)
    (hCapU32 : cap < UInt32.size)
    (hInHdr : dest.toNat + headerBytes ≤ b.mem.pages * wasmPageBytes)
    (hFlags : b.mem.read32 (dest + UInt32.ofNat headerFlagsOffset) = flags)
    (hRc : b.mem.read32 (dest + UInt32.ofNat headerRefCountOffset) = rc)
    (hSz : b.mem.read32 (dest + UInt32.ofNat headerAux1Offset) = UInt32.ofNat size)
    (hCap : b.mem.read32 (dest + UInt32.ofNat headerAux2Offset) = UInt32.ofNat cap)
    (hNoReuse : cap < size + cnt ∨ flags ≠ liveFlag ∨ rc ≠ 1)
    (hAllocRun : Wasm.TerminatesWith {} n allocIdx b
      [.i32 (UInt32.ofNat (ResidentByteArray.sharedGrowthCapacity (size + cnt))),
       .i32 (UInt32.ofNat (size + cnt))]
      (fun st' vs => st' = b1 ∧ vs = [.i32 newAddr]))
    (hCopyRun : Wasm.TerminatesWith {} n copyIdx b1
      [.i32 (UInt32.ofNat size), .i32 (UInt32.ofNat headerBytes + dest),
       .i32 (UInt32.ofNat headerBytes + newAddr)]
      (fun st' vs => st' = b2 ∧ vs = []))
    (hInWr : newAddr.toNat + headerBytes + size + cnt ≤ b2.mem.pages * wasmPageBytes)
    (hU32Wr : newAddr.toNat + headerBytes + size + cnt ≤ UInt32.size)
    (hRelRun : Wasm.TerminatesWith {} n relIdx
      { b2 with mem := writeBytesLE64 b2.mem (newAddr + UInt32.ofNat headerBytes + UInt32.ofNat size) val cnt }
      [.i32 dest] (fun st' vs => st' = b3 ∧ vs = []))
    (hRetRun : Wasm.TerminatesWith {} n retIdx b3 [.i32 newAddr]
      (fun st' vs => st' = b3 ∧ vs = [.i32 newAddr])) :
    Wasm.TerminatesWith {} n fIdx b
      ([.i32 proof, .i32 (UInt32.ofNat cnt), .i64 val, .i32 dest] ++ tail)
      (fun b' out => b' = b3 ∧ out = .i32 newAddr :: tail) := by
  have hSig := FirTalos.Correctness.function_preserves_signature hAdapt
  have hNP : gf.numParams = 4 := by simp [Wasm.Function.numParams, hSig.1, pushUInt64LETrusted, pushUInt64LEFunctionFor]
  have hNR : gf.results.length = 1 := by simp [hSig.2.2, pushUInt64LETrusted, pushUInt64LEFunctionFor]
  have hLoc : gf.locals = [.i32, .i32, .i32, .i32, .i32, .i32, .i32, .i32, .i64, .i32, .i32, .i32] := by
    simp [hSig.2.1, pushUInt64LETrusted, pushUInt64LEFunctionFor, FirTalos.abiKind, FirTalos.valueType, AbiKind.valueType]
  refine terminatesWith_of_wp_closed hClosed hFound ?_
  rw [pushUInt64LETrusted_body hOomCall hAllocCall hCopyCall hRelCall hRetCall hAdapt]
  have hInitEq : gf.toLocals (([Wasm.Value.i32 proof, Wasm.Value.i32 (UInt32.ofNat cnt), Wasm.Value.i64 val, Wasm.Value.i32 dest] ++ tail).take gf.numParams).reverse =
      { params := [.i32 dest, .i64 val, .i32 (UInt32.ofNat cnt), .i32 proof],
        locals := [.i32 0, .i32 0, .i32 0, .i32 0, .i32 0, .i32 0, .i32 0, .i32 0, .i64 0, .i32 0, .i32 0, .i32 0],
        values := [] } := by
    simp [Wasm.Function.toLocals, hNP, hLoc, Wasm.ValueType.zero]
  rw [hInitEq]
  have hU : UInt32.size = 4294967296 := rfl
  have hGrowU32 :=
    FirTalos.Binary.ByteArrayTail.doubledRequired_lt_u32 (size + cnt) hRequiredLeMax
  have hWrap : UInt32.ofNat ((UInt64.ofNat (UInt32.ofNat cnt).toNat).toNat % 2 ^ 32) = UInt32.ofNat cnt := by
    have hCntU32 : (UInt32.ofNat cnt).toNat = cnt := UInt32.toNat_ofNat_of_lt' (by omega)
    apply UInt32.toNat_inj.mp
    rw [hCntU32, UInt64.toNat_ofNat_of_lt' (by unfold UInt64.size; omega),
      Nat.mod_eq_of_lt (by omega), UInt32.toNat_ofNat_of_lt' (by omega)]
  have hAddCnt : UInt32.ofNat cnt + UInt32.ofNat size = UInt32.ofNat (size + cnt) := by
    apply UInt32.toNat_inj.mp
    rw [UInt32.toNat_add, UInt32.toNat_ofNat_of_lt' (by omega), UInt32.toNat_ofNat_of_lt' (by omega),
      UInt32.toNat_ofNat_of_lt' (by omega), Nat.mod_eq_of_lt (by omega)]; omega
  have hDouble : UInt32.ofNat (size + cnt) + UInt32.ofNat (size + cnt) = UInt32.ofNat (2 * (size + cnt)) := by
    apply UInt32.toNat_inj.mp
    rw [UInt32.toNat_add, UInt32.toNat_ofNat_of_lt' (by omega), UInt32.toNat_ofNat_of_lt' hGrowU32,
      Nat.mod_eq_of_lt (by omega)]; omega
  have hNoOv1 : ¬ (UInt32.ofNat (size + cnt) < UInt32.ofNat size) := by
    change ¬ ((UInt32.ofNat (size + cnt)).toNat < (UInt32.ofNat size).toNat)
    rw [UInt32.toNat_ofNat_of_lt' (by omega), UInt32.toNat_ofNat_of_lt' (by omega)]; omega
  have hNoOv2 : ¬ (UInt32.ofNat (2 * (size + cnt)) < UInt32.ofNat (size + cnt)) := by
    change ¬ ((UInt32.ofNat (2 * (size + cnt))).toNat < (UInt32.ofNat (size + cnt)).toNat)
    rw [UInt32.toNat_ofNat_of_lt' hGrowU32, UInt32.toNat_ofNat_of_lt' (by omega)]; omega
  have hNoReqOom : ¬ (UInt32.ofNat ResidentContainerLayout.maxContainerBytes <
      UInt32.ofNat (size + cnt)) := by
    change ¬ ((UInt32.ofNat ResidentContainerLayout.maxContainerBytes).toNat <
      (UInt32.ofNat (size + cnt)).toNat)
    rw [UInt32.toNat_ofNat_of_lt' (by unfold ResidentContainerLayout.maxContainerBytes; decide),
      UInt32.toNat_ofNat_of_lt' (by omega)]
    omega
  have hCntNe0 : UInt32.ofNat cnt ≠ 0 := by
    intro h0; have := congrArg UInt32.toNat h0
    rw [UInt32.toNat_ofNat_of_lt' (by omega), show (0 : UInt32).toNat = 0 from rfl] at this; omega
  have hB20 : ¬ (dest.toNat + (UInt32.ofNat headerAux1Offset).toNat + 4 > b.mem.pages * 65536) := by
    unfold wasmPageBytes headerBytes headerAux1Offset at *; simp; omega
  have hB24 : ¬ (dest.toNat + (UInt32.ofNat headerAux2Offset).toNat + 4 > b.mem.pages * 65536) := by
    unfold wasmPageBytes headerBytes headerAux2Offset at *; simp; omega
  simp only [List.append_assoc, List.cons_append, Wasm.wp_localGet_cons, Wasm.Locals.get,
    Wasm.wp_extendUI32_cons, Wasm.wp_wrapI64_cons, hWrap, Wasm.wp_localSet_cons, Wasm.Locals.set?,
    Wasm.wp_load32_cons, ite_eq_right hB20, ite_eq_right hB24, hSz, hCap, Wasm.wp_add_cons,
    hAddCnt, Wasm.wp_ltU_cons,
    List.length_cons, List.length_nil, show 0 < 4 by decide, show 1 < 4 by decide, show 2 < 4 by decide,
    show ¬ (5 < 4) by decide, show 5 < 4 + 12 by decide,
    show ¬ (6 < 4) by decide, show 6 < 4 + 12 by decide,
    show ¬ (7 < 4) by decide, show 7 < 4 + 12 by decide,
    show ¬ (9 < 4) by decide, show 9 < 4 + 12 by decide,
    show ¬ (12 < 4) by decide, show 12 < 4 + 12 by decide, ↓reduceIte,
    List.getElem?_cons_zero, List.getElem?_cons_succ, List.set_cons_zero, List.set_cons_succ,
    show 5 - 4 = 1 by decide, show 6 - 4 = 2 by decide, show 7 - 4 = 3 by decide,
    show 9 - 4 = 5 by decide, show 12 - 4 = 8 by decide]
  apply Wasm.wp_iff_cons rfl; rw [ite_eq_right (by simp only [hNoOv1, ↓reduceIte]; decide)]; rw [Wasm.wp_nil]; dsimp only
  simp only [List.take_zero, List.drop_zero, List.nil_append, Wasm.wp_localGet_cons, Wasm.Locals.get,
    Wasm.wp_const_cons, Wasm.wp_eq_cons, List.length_cons, List.length_nil,
    show ¬ (9 < 4) by decide, show 9 < 4 + 12 by decide, ↓reduceIte,
    List.getElem?_cons_zero, List.getElem?_cons_succ, show 9 - 4 = 5 by decide]
  apply Wasm.wp_iff_cons rfl; rw [ite_eq_right (by simp only [hCntNe0, ↓reduceIte]; decide)]; rw [Wasm.wp_nil]; dsimp only
  simp only [List.take_zero, List.drop_zero, List.nil_append, Wasm.wp_const_cons,
    Wasm.wp_localSet_cons, Wasm.Locals.set?, List.length_cons, List.length_nil,
    show ¬ (10 < 4) by decide, show 10 < 4 + 12 by decide, ↓reduceIte,
    List.set_cons_zero, List.set_cons_succ, show 10 - 4 = 6 by decide]
  have hReuseZero :
      ({ params := [.i32 dest, .i64 val, .i32 (UInt32.ofNat cnt), .i32 proof],
         locals := [.i32 0, .i32 (UInt32.ofNat size), .i32 (UInt32.ofNat cap),
           .i32 (UInt32.ofNat (size + cnt)),
           .i32 (UInt32.ofNat (ResidentByteArray.sharedGrowthCapacity (size + cnt))),
           .i32 (UInt32.ofNat cnt), .i32 0, .i32 0, .i64 val, .i32 0, .i32 0, .i32 0],
         values := [] } : Wasm.Locals).get 10 = some (.i32 0) := by rfl
  refine wp_selectReusable_false (by rfl) (by rfl) (by rfl) hInHdr hFlags hRc
    (by rw [UInt32.toNat_ofNat_of_lt' hCapU32, UInt32.toNat_ofNat_of_lt' (by omega)]; exact hNoReuse) ?_
  simp only [Wasm.wp_localGet_cons, hReuseZero]
  apply Wasm.wp_iff_cons rfl; rw [ite_eq_right (by decide)]
  rw [adaptedSelectDoubledCapacity_push64]
  wp_run [hNoReqOom]
  apply Wasm.wp_iff_cons rfl
  rw [ite_eq_right (by simp only [hNoReqOom, ↓reduceIte]; decide)]
  rw [Wasm.wp_nil]; dsimp only
  have hClamp : ResidentContainerLayout.maxContainerBytes < 2 * (size + cnt) ∨
      2 * (size + cnt) ≤ ResidentContainerLayout.maxContainerBytes := by omega
  wp_run [hDouble]
  apply Wasm.wp_iff_cons rfl
  rcases hClamp with hClamp | hNoClamp
  all_goals
    first
    | have hClamp32 : UInt32.ofNat ResidentContainerLayout.maxContainerBytes <
          UInt32.ofNat (2 * (size + cnt)) := by
        change (UInt32.ofNat ResidentContainerLayout.maxContainerBytes).toNat <
          (UInt32.ofNat (2 * (size + cnt))).toNat
        rw [UInt32.toNat_ofNat_of_lt' (by unfold ResidentContainerLayout.maxContainerBytes; decide),
          UInt32.toNat_ofNat_of_lt' hGrowU32]
        exact hClamp
      have hClamp32Sum : UInt32.ofNat ResidentContainerLayout.maxContainerBytes <
          UInt32.ofNat (size + cnt) + UInt32.ofNat (size + cnt) := by
        rw [hDouble]
        exact hClamp32
      rw [ite_eq_left (by simp only [hClamp32Sum, ↓reduceIte]; decide)]
      have hGrowthEq : ResidentByteArray.sharedGrowthCapacity (size + cnt) =
          ResidentContainerLayout.maxContainerBytes :=
        FirTalos.Binary.ByteArrayTail.sharedGrowthCapacity_eq_max (size + cnt) hClamp
      have hGrowthWord : UInt32.ofNat (ResidentByteArray.sharedGrowthCapacity (size + cnt)) =
          UInt32.ofNat ResidentContainerLayout.maxContainerBytes := by rw [hGrowthEq]
      rw [← hGrowthWord]
      have hReuseZeroAfterClamp :
          ({ params := [.i32 dest, .i64 val, .i32 (UInt32.ofNat cnt), .i32 proof],
             locals := [.i32 0, .i32 (UInt32.ofNat size), .i32 (UInt32.ofNat cap),
               .i32 (UInt32.ofNat (size + cnt)),
               .i32 (UInt32.ofNat ResidentContainerLayout.maxContainerBytes),
               .i32 (UInt32.ofNat cnt), .i32 0, .i32 0, .i64 val, .i32 0, .i32 0, .i32 0],
             values := [] } : Wasm.Locals).get 10 = some (.i32 0) := by rfl
      have hReuseZeroAfterClamp' :
          ({ params := [.i32 dest, .i64 val, .i32 (UInt32.ofNat cnt), .i32 proof],
             locals := [.i32 0, .i32 (UInt32.ofNat size), .i32 (UInt32.ofNat cap),
               .i32 (UInt32.ofNat (size + cnt)),
               .i32 (UInt32.ofNat (ResidentByteArray.sharedGrowthCapacity (size + cnt))),
               .i32 (UInt32.ofNat cnt), .i32 0, .i32 0, .i64 val, .i32 0, .i32 0, .i32 0],
             values := [] } : Wasm.Locals).get 10 = some (.i32 0) := by
        rw [hGrowthEq]
        exact hReuseZeroAfterClamp
      have hReuseZeroAfterClampAny (values : List Wasm.Value) :
          ({ params := [.i32 dest, .i64 val, .i32 (UInt32.ofNat cnt), .i32 proof],
             locals := [.i32 0, .i32 (UInt32.ofNat size), .i32 (UInt32.ofNat cap),
               .i32 (UInt32.ofNat (size + cnt)),
               .i32 (UInt32.ofNat (ResidentByteArray.sharedGrowthCapacity (size + cnt))),
               .i32 (UInt32.ofNat cnt), .i32 0, .i32 0, .i64 val, .i32 0, .i32 0, .i32 0],
             values := values } : Wasm.Locals).get 10 = some (.i32 0) := by
        exact hReuseZeroAfterClamp'
      simp only [Wasm.Locals.get] at hReuseZeroAfterClampAny
      simp only [Wasm.wp_const_cons, Wasm.wp_localSet_cons, Wasm.Locals.set?,
        List.set_nil, List.set_cons_zero, List.set_cons_succ,
        List.cons_append, List.length_cons, List.length_nil, show ¬ (10 < 4) by decide,
        show 8 < 4 + 12 by decide, show ¬ (8 < 4) by decide,
        show 10 < 4 + 12 by decide, Nat.reduceAdd, ↓reduceIte,
        show 8 - 4 = 4 by decide]
      repeat' simp only [Wasm.wp_nil]
      rw [hReuseZeroAfterClampAny []]
      simp only [Wasm.wp_nil]
    | have hNoClamp32 : ¬ (UInt32.ofNat ResidentContainerLayout.maxContainerBytes <
          UInt32.ofNat (2 * (size + cnt))) := by
        change ¬ (UInt32.ofNat ResidentContainerLayout.maxContainerBytes).toNat <
          (UInt32.ofNat (2 * (size + cnt))).toNat
        rw [UInt32.toNat_ofNat_of_lt' (by unfold ResidentContainerLayout.maxContainerBytes; decide),
          UInt32.toNat_ofNat_of_lt' hGrowU32]
        omega
      have hNoClamp32Sum : ¬ (UInt32.ofNat ResidentContainerLayout.maxContainerBytes <
          UInt32.ofNat (size + cnt) + UInt32.ofNat (size + cnt)) := by
        rw [hDouble]
        exact hNoClamp32
      rw [ite_eq_right (by simp only [hNoClamp32Sum, ↓reduceIte]; decide)]
      have hGrowthEq : ResidentByteArray.sharedGrowthCapacity (size + cnt) =
          2 * (size + cnt) :=
        FirTalos.Binary.ByteArrayTail.sharedGrowthCapacity_eq_double (size + cnt) hNoClamp
      have hGrowthWord : UInt32.ofNat (ResidentByteArray.sharedGrowthCapacity (size + cnt)) =
          UInt32.ofNat (size + cnt) + UInt32.ofNat (size + cnt) := by
        rw [hGrowthEq, ← hDouble]
      rw [← hGrowthWord]
      have hReuseZeroAfterDouble :
          ({ params := [.i32 dest, .i64 val, .i32 (UInt32.ofNat cnt), .i32 proof],
             locals := [.i32 0, .i32 (UInt32.ofNat size), .i32 (UInt32.ofNat cap),
               .i32 (UInt32.ofNat (size + cnt)),
               .i32 (UInt32.ofNat (ResidentByteArray.sharedGrowthCapacity (size + cnt))),
               .i32 (UInt32.ofNat cnt), .i32 0, .i32 0, .i64 val, .i32 0, .i32 0, .i32 0],
             values := [] } : Wasm.Locals).get 10 = some (.i32 0) := by rfl
      have hReuseZeroAfterDouble' :
          ({ params := [.i32 dest, .i64 val, .i32 (UInt32.ofNat cnt), .i32 proof],
             locals := [.i32 0, .i32 (UInt32.ofNat size), .i32 (UInt32.ofNat cap),
               .i32 (UInt32.ofNat (size + cnt)),
               .i32 (UInt32.ofNat (2 * (size + cnt))),
               .i32 (UInt32.ofNat cnt), .i32 0, .i32 0, .i64 val, .i32 0, .i32 0, .i32 0],
             values := [] } : Wasm.Locals).get 10 = some (.i32 0) := by
        rw [hGrowthEq] at hReuseZeroAfterDouble
        exact hReuseZeroAfterDouble
      have hReuseZeroAfterDoubleAny (values : List Wasm.Value) :
          ({ params := [.i32 dest, .i64 val, .i32 (UInt32.ofNat cnt), .i32 proof],
             locals := [.i32 0, .i32 (UInt32.ofNat size), .i32 (UInt32.ofNat cap),
               .i32 (UInt32.ofNat (size + cnt)),
               .i32 (UInt32.ofNat (ResidentByteArray.sharedGrowthCapacity (size + cnt))),
               .i32 (UInt32.ofNat cnt), .i32 0, .i32 0, .i64 val, .i32 0, .i32 0, .i32 0],
             values := values } : Wasm.Locals).get 10 = some (.i32 0) := by
        exact hReuseZeroAfterDouble
      simp only [Wasm.Locals.get] at hReuseZeroAfterDoubleAny
      simp only [Wasm.wp_const_cons, Wasm.wp_localSet_cons, Wasm.Locals.set?,
        List.set_nil, List.set_cons_zero, List.set_cons_succ,
        List.cons_append, List.length_cons, List.length_nil, show ¬ (10 < 4) by decide,
        show 8 < 4 + 12 by decide, show ¬ (8 < 4) by decide,
        show 10 < 4 + 12 by decide, Nat.reduceAdd, ↓reduceIte,
        show 8 - 4 = 4 by decide]
      repeat' simp only [Wasm.wp_nil]
      rw [hReuseZeroAfterDoubleAny []]
      simp only [Wasm.wp_nil]
  all_goals
    simp only [FirTalos.Correctness.FunctionBodyPost, List.take_zero, List.drop_zero,
      List.nil_append, Nat.reduceAdd,
      hNP, hNR, hLoc, Wasm.wp_localGet_cons, Wasm.Locals.get,
      List.length_cons, List.length_nil,
      show ¬ (10 < 4) by decide, show 10 < 4 + 12 by decide, ↓reduceIte,
      List.getElem?_cons_zero, List.getElem?_cons_succ, show 10 - 4 = 6 by decide]
    apply Wasm.wp_iff_cons rfl; rw [ite_eq_right (by decide)]
    simp only [Wasm.wp_localGet_cons, Wasm.Locals.get, List.length_cons, List.length_nil,
      show ¬ (7 < 4) by decide, show 7 < 4 + 12 by decide,
      show ¬ (8 < 4) by decide, show 8 < 4 + 12 by decide, ↓reduceIte,
      List.getElem?_cons_zero, List.getElem?_cons_succ, show 7 - 4 = 3 by decide, show 8 - 4 = 4 by decide]
    refine Wasm.wp_call_tw hAllocRun ?_
    rintro _ _ ⟨rfl, rfl⟩
    simp only [Wasm.wp_localSet_cons, Wasm.Locals.set?, Wasm.wp_localGet_cons, Wasm.Locals.get,
      Wasm.wp_const_cons, Wasm.wp_add_cons, List.length_cons, List.length_nil,
      show 0 < 4 by decide, show ¬ (4 < 4) by decide, show 4 < 4 + 12 by decide,
      show ¬ (5 < 4) by decide, show 5 < 4 + 12 by decide, ↓reduceIte,
      List.getElem?_cons_zero, List.getElem?_cons_succ, List.set_cons_zero,
      Nat.sub_self, show 5 - 4 = 1 by decide]
    refine Wasm.wp_call_tw hCopyRun ?_
    rintro st2 _ ⟨hEq2, rfl⟩; subst st2
    refine wp_appendWideBytes_push64 (Or.inr ⟨rfl, rfl⟩) rfl hCntPos hCntLe (by omega) hInWr hU32Wr ?_
    intro cur' val'
    simp only [Wasm.wp_localGet_cons, Wasm.Locals.get, List.length_cons, List.length_nil,
      show 0 < 4 by decide, ↓reduceIte, List.getElem?_cons_zero]
    refine Wasm.wp_call_tw hRelRun ?_
    rintro _ _ ⟨rfl, rfl⟩
    simp only [Wasm.wp_localGet_cons, Wasm.Locals.get, List.length_cons, List.length_nil,
      show ¬ (4 < 4) by decide, show 4 < 4 + 12 by decide, ↓reduceIte,
      List.getElem?_cons_zero, Nat.sub_self]
    refine Wasm.wp_call_tw hRetRun ?_
    rintro _ _ ⟨rfl, rfl⟩
    simp only [Wasm.wp_ret_cons, FunctionBodyPost, hNP, hNR, List.drop_succ_cons, List.drop_zero,
      List.take_succ_cons, List.take_zero, List.nil_append]
    exact ⟨trivial, rfl⟩

/-- `ByteArray.pushUInt64LE` with allocation discharged by the linked allocator
proof. The exact allocation result carries a zeroed suffix; copying the old
prefix and writing the requested low LE bytes stop at the new payload end.
The release boundary explicitly carries the remaining suffix-frame premise.

Tags: `program-instance`, `retain-control`. -/
theorem pushUInt64LE_grow_allocated_runs {sm : Fir.Wasm.Module} {n : Wasm.Module}
    {fIdx oomIdx allocIdx expIdx heapAllocIdx copyIdx relIdx retIdx : Nat}
    {gf gAlloc gExp gCopy : Wasm.Function}
    {b bRaw b3 : Wasm.Store Unit} {dest newAddr proof flags rc : UInt32} {val : UInt64}
    {size cap cnt : Nat} {tail : List Wasm.Value}
    (hClosed : n.imports = [])
    (hOomCall : FirTalos.callIndex? sm (.declaration ResidentAllocator.oomTrapName) = some oomIdx)
    (hAllocCall : FirTalos.callIndex? sm (.declaration ResidentByteArray.allocateName) = some allocIdx)
    (hExpCall : FirTalos.callIndex? sm (.declaration ResidentByteArray.expectedAllocationName) = some expIdx)
    (hHeapAllocCall : FirTalos.callIndex? sm (.declaration ResidentAllocator.allocateName) = some heapAllocIdx)
    (hCopyCall : FirTalos.callIndex? sm (.declaration ResidentByteArray.copyBytesName) = some copyIdx)
    (hRelCall : FirTalos.callIndex? sm (.declaration ResidentByteArray.releaseConsumedName) = some relIdx)
    (hRetCall : FirTalos.callIndex? sm (.declaration ResidentByteArray.retypeObjectName) = some retIdx)
    (hAdapt : FirTalos.function sm pushUInt64LETrusted = .ok gf)
    (hFound : n.funcs[fIdx]? = some gf)
    (hAllocAdapt : FirTalos.function sm ResidentByteArray.allocateFunction = .ok gAlloc)
    (hAllocFound : n.funcs[allocIdx]? = some gAlloc)
    (hExpAdapt : FirTalos.function sm ResidentByteArray.expectedAllocationFunction = .ok gExp)
    (hExpFound : n.funcs[expIdx]? = some gExp)
    (hCopyAdapt : FirTalos.function sm ResidentByteArray.copyBytesFunction = .ok gCopy)
    (hCopyFound : n.funcs[copyIdx]? = some gCopy)
    (hCntPos : 0 < cnt) (hCntLe : cnt ≤ 8)
    (hRequiredLeMax : size + cnt ≤ ResidentContainerLayout.maxContainerBytes)
    (hCapU32 : cap < UInt32.size)
    (hInHdr : dest.toNat + headerBytes ≤ b.mem.pages * wasmPageBytes)
    (hFlags : b.mem.read32 (dest + UInt32.ofNat headerFlagsOffset) = flags)
    (hRc : b.mem.read32 (dest + UInt32.ofNat headerRefCountOffset) = rc)
    (hSz : b.mem.read32 (dest + UInt32.ofNat headerAux1Offset) = UInt32.ofNat size)
    (hCap : b.mem.read32 (dest + UInt32.ofNat headerAux2Offset) = UInt32.ofNat cap)
    (hNoReuse : cap < size + cnt ∨ flags ≠ liveFlag ∨ rc ≠ 1)
    (hHeapAllocRun : Wasm.TerminatesWith {} n heapAllocIdx b
      [.i32 (UInt32.ofNat (align8 (headerBytes +
        ResidentByteArray.sharedGrowthCapacity (size + cnt))))]
      (fun st' vs => st' = bRaw ∧ vs = [.i32 newAddr] ∧
        newAddr.toNat % target.heapAlignment = 0 ∧
        newAddr.toNat + align8 (headerBytes +
          ResidentByteArray.sharedGrowthCapacity (size + cnt)) ≤ UInt32.size ∧
        newAddr.toNat + align8 (headerBytes +
          ResidentByteArray.sharedGrowthCapacity (size + cnt)) ≤ bRaw.mem.pages * wasmPageBytes))
    (hSrcFitAfterAlloc : (UInt32.ofNat headerBytes + dest).toNat + size ≤
      (byteArrayAllocatedStore bRaw newAddr (size + cnt)
        (ResidentByteArray.sharedGrowthCapacity (size + cnt))).mem.pages * wasmPageBytes)
    (hSrcU32 : (UInt32.ofNat headerBytes + dest).toNat + size ≤ UInt32.size)
    (hRelRun : Wasm.TerminatesWith {} n relIdx
      { byteArrayCopiedStore bRaw newAddr dest (size + cnt)
          (ResidentByteArray.sharedGrowthCapacity (size + cnt)) size with
        mem := (writeBytesLE64 (byteArrayCopiedStore bRaw newAddr dest (size + cnt)
          (ResidentByteArray.sharedGrowthCapacity (size + cnt)) size).mem
          (newAddr + UInt32.ofNat headerBytes + UInt32.ofNat size) val cnt) }
      [.i32 dest] (fun st' vs => st' = b3 ∧ vs = [] ∧
        ∀ i, newAddr.toNat + headerBytes + size + cnt ≤ i →
          i < newAddr.toNat + align8 (headerBytes +
            ResidentByteArray.sharedGrowthCapacity (size + cnt)) →
          st'.mem.bytes i =
            ({ byteArrayCopiedStore bRaw newAddr dest (size + cnt)
                (ResidentByteArray.sharedGrowthCapacity (size + cnt)) size with
              mem := (writeBytesLE64 (byteArrayCopiedStore bRaw newAddr dest (size + cnt)
                (ResidentByteArray.sharedGrowthCapacity (size + cnt)) size).mem
                (newAddr + UInt32.ofNat headerBytes + UInt32.ofNat size) val cnt) }).mem.bytes i))
    (hRetRun : Wasm.TerminatesWith {} n retIdx b3 [.i32 newAddr]
      (fun st' vs => st' = b3 ∧ vs = [.i32 newAddr])) :
    Wasm.TerminatesWith {} n fIdx b
      ([.i32 proof, .i32 (UInt32.ofNat cnt), .i64 val, .i32 dest] ++ tail)
      (fun b' out => b' = b3 ∧ out = .i32 newAddr :: tail ∧
        ∀ i, newAddr.toNat + headerBytes + size + cnt ≤ i →
          i < newAddr.toNat + align8 (headerBytes +
            ResidentByteArray.sharedGrowthCapacity (size + cnt)) →
          b'.mem.bytes i = 0) := by
  have hGrowthBounds :=
    FirTalos.Binary.ByteArrayTail.sharedGrowthCapacity_allocator_bounds
      (size + cnt) hRequiredLeMax
  have hSizeLtU32 : size < UInt32.size := by
    have hMax : ResidentContainerLayout.maxContainerBytes < UInt32.size := by
      unfold ResidentContainerLayout.maxContainerBytes
      decide
    omega
  have hAllocFull :=
      (FirTalos.Binary.LinkerStringPosRaw.byteArrayAllocate_runs
        (hClosed := hClosed)
        (hOomCall := hOomCall)
        (hExpCall := hExpCall)
        (hAllocCall := hHeapAllocCall)
        (hAdapt := hAllocAdapt)
        (hFound := hAllocFound)
        (hExpAdapt := hExpAdapt)
        (hExpFound := hExpFound)
        (hLe := hGrowthBounds.1)
        (hFits := hGrowthBounds.2.1)
        (hAllocRun := hHeapAllocRun)
        (tail := []))
  have hAllocRun : Wasm.TerminatesWith {} n allocIdx b
      [.i32 (UInt32.ofNat (ResidentByteArray.sharedGrowthCapacity (size + cnt))),
       .i32 (UInt32.ofNat (size + cnt))]
      (fun st' vs => st' = byteArrayAllocatedStore bRaw newAddr (size + cnt)
        (ResidentByteArray.sharedGrowthCapacity (size + cnt)) ∧ vs = [.i32 newAddr]) :=
    FirTalos.Concrete.ResidentNat.terminatesWith_conseq hAllocFull
      (fun _ _ h => ⟨by simpa [byteArrayAllocatedStore] using h.1, h.2.1⟩)
  obtain ⟨_, _, hAllocatedPost, _hAllocatedExact⟩ :=
    FirTalos.Concrete.ResidentNat.terminatesWith_exists_exact hAllocFull
  rcases hAllocatedPost with ⟨_, _, hExtentU32, hExtentPages, _⟩
  have hGrowthSizeLe : size ≤ ResidentByteArray.sharedGrowthCapacity (size + cnt) := by
    omega
  have hPayloadLe :=
    FirTalos.Binary.ContainerAlloc.containerPayloadEnd_le_allocation hGrowthSizeLe
  have hPayloadNextLe :=
    FirTalos.Binary.ContainerAlloc.containerPayloadEnd_le_allocation hGrowthBounds.1
  have hAllocHeaderLe : headerBytes <
      align8 (headerBytes + ResidentByteArray.sharedGrowthCapacity (size + cnt)) := by
    have hCapPos : 0 < ResidentByteArray.sharedGrowthCapacity (size + cnt) := by omega
    calc
      headerBytes < headerBytes + ResidentByteArray.sharedGrowthCapacity (size + cnt) := by omega
      _ ≤ align8 (headerBytes + ResidentByteArray.sharedGrowthCapacity (size + cnt)) :=
        align8_ge _
  have hAllocHeaderEnd : headerBytes + newAddr.toNat < UInt32.size := by
    calc
      headerBytes + newAddr.toNat = newAddr.toNat + headerBytes := by omega
      _ < newAddr.toNat + align8 (headerBytes +
          ResidentByteArray.sharedGrowthCapacity (size + cnt)) :=
        Nat.add_lt_add_left hAllocHeaderLe _
      _ ≤ UInt32.size := hExtentU32
  have hHeaderLtU32 : headerBytes < UInt32.size := by omega
  have hAllocatedPages :
      (byteArrayAllocatedStore bRaw newAddr (size + cnt)
        (ResidentByteArray.sharedGrowthCapacity (size + cnt))).mem.pages = bRaw.mem.pages := by
    simp [byteArrayAllocatedStore, containerAllocationStore]
  have hDstToNat : (UInt32.ofNat headerBytes + newAddr).toNat =
      headerBytes + newAddr.toNat := by
    have hBaseLt : headerBytes + newAddr.toNat < UInt32.size := hAllocHeaderEnd
    rw [UInt32.toNat_add, UInt32.toNat_ofNat_of_lt' hHeaderLtU32,
      Nat.mod_eq_of_lt hBaseLt]
  have hDstFit : (UInt32.ofNat headerBytes + newAddr).toNat + size ≤
      (byteArrayAllocatedStore bRaw newAddr (size + cnt)
        (ResidentByteArray.sharedGrowthCapacity (size + cnt))).mem.pages * wasmPageBytes := by
    rw [hDstToNat, hAllocatedPages]
    calc
      headerBytes + newAddr.toNat + size = newAddr.toNat + (headerBytes + size) := by omega
      _ ≤ newAddr.toNat + align8 (headerBytes + ResidentByteArray.sharedGrowthCapacity (size + cnt)) :=
        Nat.add_le_add_left hPayloadLe _
      _ ≤ bRaw.mem.pages * wasmPageBytes := by simpa [wasmPageBytes] using hExtentPages
  have hDstU32 : (UInt32.ofNat headerBytes + newAddr).toNat + size ≤ UInt32.size := by
    rw [hDstToNat]
    calc
      headerBytes + newAddr.toNat + size = newAddr.toNat + (headerBytes + size) := by omega
      _ ≤ newAddr.toNat + align8 (headerBytes + ResidentByteArray.sharedGrowthCapacity (size + cnt)) :=
        Nat.add_le_add_left hPayloadLe _
      _ ≤ UInt32.size := by simpa using hExtentU32
  have hB2Pages :
      (byteArrayCopiedStore bRaw newAddr dest (size + cnt)
        (ResidentByteArray.sharedGrowthCapacity (size + cnt)) size).mem.pages = bRaw.mem.pages := by
    simp [byteArrayCopiedStore, byteArrayAllocatedStore, containerAllocationStore,
      memmoveMem_pages, hAllocatedPages]
  have hInWr : newAddr.toNat + headerBytes + size + cnt ≤
      (byteArrayCopiedStore bRaw newAddr dest (size + cnt)
        (ResidentByteArray.sharedGrowthCapacity (size + cnt)) size).mem.pages * wasmPageBytes := by
    rw [hB2Pages]
    calc
      newAddr.toNat + headerBytes + size + cnt = newAddr.toNat + (headerBytes + (size + cnt)) := by omega
      _ ≤ newAddr.toNat + align8 (headerBytes + ResidentByteArray.sharedGrowthCapacity (size + cnt)) :=
        Nat.add_le_add_left hPayloadNextLe _
      _ ≤ bRaw.mem.pages * wasmPageBytes := hExtentPages
  have hU32Wr : newAddr.toNat + headerBytes + size + cnt ≤ UInt32.size := by
    calc
      newAddr.toNat + headerBytes + size + cnt = newAddr.toNat + (headerBytes + (size + cnt)) := by omega
      _ ≤ newAddr.toNat + align8 (headerBytes + ResidentByteArray.sharedGrowthCapacity (size + cnt)) :=
        Nat.add_le_add_left hPayloadNextLe _
      _ ≤ UInt32.size := hExtentU32
  have hCopyRunBase : Wasm.TerminatesWith {} n copyIdx
      (byteArrayAllocatedStore bRaw newAddr (size + cnt)
        (ResidentByteArray.sharedGrowthCapacity (size + cnt)))
      [.i32 (UInt32.ofNat size), .i32 (UInt32.ofNat headerBytes + dest),
       .i32 (UInt32.ofNat headerBytes + newAddr)]
      (fun st' vs => st' = byteArrayCopiedStore bRaw newAddr dest (size + cnt)
        (ResidentByteArray.sharedGrowthCapacity (size + cnt)) size ∧ vs = []) :=
    copyBytes_runs hClosed hCopyAdapt hCopyFound hDstFit hSrcFitAfterAlloc hDstU32 hSrcU32 hSizeLtU32
  have hRelRunWeak : Wasm.TerminatesWith {} n relIdx
      ({ byteArrayCopiedStore bRaw newAddr dest (size + cnt)
          (ResidentByteArray.sharedGrowthCapacity (size + cnt)) size with
        mem := writeBytesLE64 (byteArrayCopiedStore bRaw newAddr dest (size + cnt)
          (ResidentByteArray.sharedGrowthCapacity (size + cnt)) size).mem
          (newAddr + UInt32.ofNat headerBytes + UInt32.ofNat size) val cnt })
      [.i32 dest] (fun st' vs => st' = b3 ∧ vs = []) :=
    FirTalos.Concrete.ResidentNat.terminatesWith_conseq hRelRun
      (fun _ _ h => ⟨h.1, h.2.1⟩)
  have hRelTailFrame : ∀ i,
      newAddr.toNat + headerBytes + size + cnt ≤ i →
      i < newAddr.toNat + align8 (headerBytes +
        ResidentByteArray.sharedGrowthCapacity (size + cnt)) →
      b3.mem.bytes i =
        ({ byteArrayCopiedStore bRaw newAddr dest (size + cnt)
            (ResidentByteArray.sharedGrowthCapacity (size + cnt)) size with
          mem := writeBytesLE64 (byteArrayCopiedStore bRaw newAddr dest (size + cnt)
            (ResidentByteArray.sharedGrowthCapacity (size + cnt)) size).mem
            (newAddr + UInt32.ofNat headerBytes + UInt32.ofNat size) val cnt }).mem.bytes i := by
    obtain ⟨final, values, hPost, _hExact⟩ :=
      FirTalos.Concrete.ResidentNat.terminatesWith_exists_exact hRelRun
    rcases hPost with ⟨hFinal, _, hFrame⟩
    subst final
    exact hFrame
  have hPushRun := pushUInt64LE_grow_runs (proof := proof) (tail := tail)
    (hClosed := hClosed)
    (hOomCall := hOomCall)
    (hAllocCall := hAllocCall)
    (hCopyCall := hCopyCall)
    (hRelCall := hRelCall)
    (hRetCall := hRetCall)
    (hAdapt := hAdapt)
    (hFound := hFound)
    (hCntPos := hCntPos)
    (hCntLe := hCntLe)
    (hRequiredLeMax := hRequiredLeMax)
    (hCapU32 := hCapU32)
    (hInHdr := hInHdr)
    (hFlags := hFlags)
    (hRc := hRc)
    (hSz := hSz)
    (hCap := hCap)
    (hNoReuse := hNoReuse)
    (hAllocRun := hAllocRun)
    (hCopyRun := hCopyRunBase)
    (hInWr := hInWr)
    (hU32Wr := hU32Wr)
    (hRelRun := hRelRunWeak)
    (hRetRun := hRetRun)
  have hCursorToNat :=
    FirTalos.Binary.ContainerAlloc.containerPayloadEnd_toNat
      (size := size + cnt) hGrowthBounds.1 hGrowthBounds.2.1
  have hCursorToNat' : (UInt32.ofNat (headerBytes + size + cnt)).toNat =
      headerBytes + size + cnt := by
    simpa [Fir.Wasm.Bits32.headerBytes, Fir.Wasm.Concrete.headerBytes,
      Nat.add_assoc] using hCursorToNat
  have hEndToNat :=
    FirTalos.Binary.ContainerAlloc.containerAllocation_end_toNat hGrowthBounds.2.1
  have hEndToNat' :
      (UInt32.ofNat (align8 (headerBytes +
        ResidentByteArray.sharedGrowthCapacity (size + cnt)))).toNat =
      align8 (headerBytes + ResidentByteArray.sharedGrowthCapacity (size + cnt)) := by
    simpa [Fir.Wasm.Bits32.headerBytes, Fir.Wasm.Concrete.headerBytes,
      Fir.Wasm.Bits32.align8, Fir.Wasm.Concrete.align8] using hEndToNat
  have hTailZero : ∀ i,
      newAddr.toNat + headerBytes + size + cnt ≤ i →
      i < newAddr.toNat + align8 (headerBytes +
        ResidentByteArray.sharedGrowthCapacity (size + cnt)) →
      b3.mem.bytes i = 0 := by
    intro i hStart hEnd
    have hIltU32 : i < UInt32.size := by
      have hExtentLt : align8 (headerBytes +
          ResidentByteArray.sharedGrowthCapacity (size + cnt)) < UInt32.size :=
        hGrowthBounds.2.2.2
      omega
    have hInside : newAddr.toNat + (UInt32.ofNat (headerBytes + size + cnt)).toNat ≤
          (UInt32.ofNat i).toNat ∧
        (UInt32.ofNat i).toNat < newAddr.toNat +
          (UInt32.ofNat (align8 (headerBytes +
            ResidentByteArray.sharedGrowthCapacity (size + cnt)))).toNat := by
      rw [hCursorToNat', hEndToNat', UInt32.toNat_ofNat_of_lt' hIltU32]
      omega
    have hCopyEndsBefore : (UInt32.ofNat headerBytes + newAddr).toNat + size ≤
        newAddr.toNat + (UInt32.ofNat (headerBytes + size + cnt)).toNat := by
      rw [hDstToNat, hCursorToNat']
      omega
    have hWriteHead : (newAddr + UInt32.ofNat headerBytes + UInt32.ofNat size).toNat =
        newAddr.toNat + headerBytes + size := by
      have hFirst : (newAddr + UInt32.ofNat headerBytes).toNat =
          newAddr.toNat + headerBytes := by
        calc
          (newAddr + UInt32.ofNat headerBytes).toNat =
              (UInt32.ofNat headerBytes + newAddr).toNat := by rw [UInt32.add_comm]
          _ = headerBytes + newAddr.toNat := hDstToNat
          _ = newAddr.toNat + headerBytes := by omega
      have hSizeLt : size < UInt32.size := by
        unfold headerBytes at hU32Wr
        omega
      have hWriteHeadLt : (newAddr + UInt32.ofNat headerBytes).toNat + size < UInt32.size := by
        rw [hFirst]
        unfold headerBytes at hU32Wr
        omega
      calc
        (newAddr + UInt32.ofNat headerBytes + UInt32.ofNat size).toNat =
            ((newAddr + UInt32.ofNat headerBytes).toNat + size) % UInt32.size := by
          rw [UInt32.toNat_add, UInt32.toNat_ofNat_of_lt' hSizeLt]
        _ = newAddr.toNat + headerBytes + size := by
          rw [← hFirst]
          exact Nat.mod_eq_of_lt hWriteHeadLt
    have hWriteEndsBefore : (newAddr + UInt32.ofNat headerBytes + UInt32.ofNat size).toNat + cnt ≤
        newAddr.toNat + (UInt32.ofNat (headerBytes + size + cnt)).toNat := by
      rw [hWriteHead, hCursorToNat']
      omega
    let allocMem : Wasm.Mem := writeHeader32Aux2 bRaw.mem newAddr ObjectKind.byteArray.code
        ResidentByteArray.byteArrayMarker (UInt32.ofNat (size + cnt))
        (UInt32.ofNat (ResidentByteArray.sharedGrowthCapacity (size + cnt)))
        (UInt32.ofNat (align8 (headerBytes +
          ResidentByteArray.sharedGrowthCapacity (size + cnt))))
    have hAppendZero := memmoveMem_writeBytesLE64_preserves_zeroTailFill_byte allocMem val
        (address := newAddr)
        (cursor := UInt32.ofNat (headerBytes + size + cnt))
        (endOffset := UInt32.ofNat (align8 (headerBytes +
          ResidentByteArray.sharedGrowthCapacity (size + cnt))))
        (copyDst := UInt32.ofNat headerBytes + newAddr)
        (src := UInt32.ofNat headerBytes + dest)
        (writeDst := newAddr + UInt32.ofNat headerBytes + UInt32.ofNat size)
        (i := UInt32.ofNat i)
        (copyCount := size)
        (writeCount := cnt)
        hInside hCopyEndsBefore hWriteEndsBefore
    have hWrittenZero :
        ({ byteArrayCopiedStore bRaw newAddr dest (size + cnt)
            (ResidentByteArray.sharedGrowthCapacity (size + cnt)) size with
          mem := (writeBytesLE64 (byteArrayCopiedStore bRaw newAddr dest (size + cnt)
            (ResidentByteArray.sharedGrowthCapacity (size + cnt)) size).mem
            (newAddr + UInt32.ofNat headerBytes + UInt32.ofNat size) val cnt) }).mem.bytes i = 0 := by
      simpa [byteArrayCopiedStore, byteArrayAllocatedStore,
        containerAllocationStore, allocMem, Wasm.Mem.read8,
        Nat.add_assoc,
        Fir.Wasm.Bits32.align8, Fir.Wasm.Concrete.align8,
        Fir.Wasm.Bits32.headerBytes, Fir.Wasm.Concrete.headerBytes,
        UInt32.toNat_ofNat_of_lt' hIltU32] using hAppendZero
    exact (hRelTailFrame i hStart hEnd).trans hWrittenZero
  refine FirTalos.Concrete.ResidentNat.terminatesWith_conseq hPushRun ?_
  intro final out hPost
  rcases hPost with ⟨rfl, rfl⟩
  exact ⟨rfl, rfl, hTailZero⟩

/-- `ByteArray.pushUInt64LE` takes the marked OOM path for a U32-representable
required size above the shared cap. The allocator cap bound rules out reuse. -/
theorem pushUInt64LE_oom_required_runs {sm : Fir.Wasm.Module} {n : Wasm.Module}
    {g fIdx oomIdx allocIdx copyIdx relIdx retIdx : Nat} {gf gOom : Wasm.Function}
    {b : Wasm.Store Unit} {dest flags rc proof : UInt32} {cap size cnt : Nat} {val : UInt64}
    (hClosed : n.imports = [])
    (hOomCall : FirTalos.callIndex? sm (.declaration ResidentAllocator.oomTrapName) = some oomIdx)
    (hAllocCall : FirTalos.callIndex? sm (.declaration ResidentByteArray.allocateName) = some allocIdx)
    (hCopyCall : FirTalos.callIndex? sm (.declaration ResidentByteArray.copyBytesName) = some copyIdx)
    (hRelCall : FirTalos.callIndex? sm (.declaration ResidentByteArray.releaseConsumedName) = some relIdx)
    (hRetCall : FirTalos.callIndex? sm (.declaration ResidentByteArray.retypeObjectName) = some retIdx)
    (hAdapt : FirTalos.function sm pushUInt64LETrusted = .ok gf)
    (hFound : n.funcs[fIdx]? = some gf)
    (hOomAdapt : FirTalos.function sm (ResidentAllocator.oomTrapFunction g) = .ok gOom)
    (hOomFound : n.funcs[oomIdx]? = some gOom)
    (hGlobal : ∃ v, b.globals.globals[g]? = some v)
    (hCntPos : 0 < cnt)
    (hRequiredU32 : size + cnt < UInt32.size)
    (hRequiredOver : ResidentContainerLayout.maxContainerBytes < size + cnt)
    (hCapLeMax : cap ≤ ResidentContainerLayout.maxContainerBytes)
    (hInHdr : dest.toNat + headerBytes ≤ b.mem.pages * wasmPageBytes)
    (hFlags : b.mem.read32 (dest + UInt32.ofNat headerFlagsOffset) = flags)
    (hRc : b.mem.read32 (dest + UInt32.ofNat headerRefCountOffset) = rc)
    (hSz : b.mem.read32 (dest + UInt32.ofNat headerAux1Offset) = UInt32.ofNat size)
    (hCap : b.mem.read32 (dest + UInt32.ofNat headerAux2Offset) = UInt32.ofNat cap) :
    ∃ N, ∀ fuel ≥ N, Wasm.run fuel n fIdx b
      [.i32 proof, .i32 (UInt32.ofNat cnt), .i64 val, .i32 dest] {} =
      .Trap (FirTalos.Concrete.ResidentAllocator.setFrontierStore b g ResidentAllocator.oomFrontierMark) "unreachable" := by
  have hSig := FirTalos.Correctness.function_preserves_signature hAdapt
  have hNP : gf.numParams = 4 := by
    simp [Wasm.Function.numParams, hSig.1, pushUInt64LETrusted, pushUInt64LEFunctionFor]
  have hLoc : gf.locals = [.i32, .i32, .i32, .i32, .i32, .i32, .i32, .i32, .i64, .i32, .i32, .i32] := by
    simp [hSig.2.1, pushUInt64LETrusted, pushUInt64LEFunctionFor,
      FirTalos.abiKind, FirTalos.valueType, AbiKind.valueType]
  refine run_trap_of_wp_closed hClosed hFound ?_
  rw [pushUInt64LETrusted_body hOomCall hAllocCall hCopyCall hRelCall hRetCall hAdapt]
  have hInitEq : gf.toLocals (([Wasm.Value.i32 proof, Wasm.Value.i32 (UInt32.ofNat cnt),
      Wasm.Value.i64 val, Wasm.Value.i32 dest]).take gf.numParams).reverse =
      { params := [.i32 dest, .i64 val, .i32 (UInt32.ofNat cnt), .i32 proof],
        locals := [.i32 0, .i32 0, .i32 0, .i32 0, .i32 0, .i32 0, .i32 0, .i32 0,
          .i64 0, .i32 0, .i32 0, .i32 0], values := [] } := by
    simp [Wasm.Function.toLocals, hNP, hLoc, Wasm.ValueType.zero]
  rw [hInitEq]
  have hCntLtU32 : cnt < UInt32.size := by omega
  have hSizeLtU32 : size < UInt32.size := by omega
  have hCntU64 : cnt < UInt64.size := by
    exact Nat.lt_trans hCntLtU32 (by decide)
  have hWrap : UInt32.ofNat ((UInt64.ofNat (UInt32.ofNat cnt).toNat).toNat % 2 ^ 32) = UInt32.ofNat cnt := by
    have hCntU32 : (UInt32.ofNat cnt).toNat = cnt := UInt32.toNat_ofNat_of_lt' hCntLtU32
    have hWrapNatLt :
        (UInt64.ofNat (UInt32.ofNat cnt).toNat).toNat % 2 ^ 32 < UInt32.size := by
      have hMod := Nat.mod_lt (UInt64.ofNat (UInt32.ofNat cnt).toNat).toNat (by norm_num : 0 < 2 ^ 32)
      simpa [UInt32.size] using hMod
    apply UInt32.toNat_inj.mp
    calc
      (UInt32.ofNat ((UInt64.ofNat (UInt32.ofNat cnt).toNat).toNat % 2 ^ 32)).toNat =
          (UInt64.ofNat (UInt32.ofNat cnt).toNat).toNat % 2 ^ 32 :=
        UInt32.toNat_ofNat_of_lt' hWrapNatLt
      _ = (UInt64.ofNat cnt).toNat % 2 ^ 32 := by rw [hCntU32]
      _ = cnt % 2 ^ 32 := by rw [UInt64.toNat_ofNat_of_lt' hCntU64]
      _ = cnt := Nat.mod_eq_of_lt hCntLtU32
      _ = (UInt32.ofNat cnt).toNat := by rw [UInt32.toNat_ofNat_of_lt' hCntLtU32]
  have hAddCnt : UInt32.ofNat cnt + UInt32.ofNat size = UInt32.ofNat (size + cnt) := by
    have hCntU32 : (UInt32.ofNat cnt).toNat = cnt := UInt32.toNat_ofNat_of_lt' hCntLtU32
    have hSizeU32 : (UInt32.ofNat size).toNat = size := UInt32.toNat_ofNat_of_lt' hSizeLtU32
    apply UInt32.toNat_inj.mp
    rw [UInt32.toNat_add, hCntU32, hSizeU32, UInt32.toNat_ofNat_of_lt' hRequiredU32]
    rw [Nat.add_comm cnt size, Nat.mod_eq_of_lt hRequiredU32]
  have hNoOverflow : ¬ (UInt32.ofNat (size + cnt) < UInt32.ofNat size) := by
    change ¬ (UInt32.ofNat (size + cnt)).toNat < (UInt32.ofNat size).toNat
    rw [UInt32.toNat_ofNat_of_lt' hRequiredU32, UInt32.toNat_ofNat_of_lt' (by omega)]
    omega
  have hCntNe0 : UInt32.ofNat cnt ≠ 0 := by
    intro h0
    have hz := congrArg UInt32.toNat h0
    rw [UInt32.toNat_ofNat_of_lt' (by omega), show (0 : UInt32).toNat = 0 from rfl] at hz
    omega
  have hReqOver32 : UInt32.ofNat ResidentContainerLayout.maxContainerBytes < UInt32.ofNat (size + cnt) := by
    change (UInt32.ofNat ResidentContainerLayout.maxContainerBytes).toNat <
      (UInt32.ofNat (size + cnt)).toNat
    rw [UInt32.toNat_ofNat_of_lt' (by unfold ResidentContainerLayout.maxContainerBytes; decide),
      UInt32.toNat_ofNat_of_lt' hRequiredU32]
    exact hRequiredOver
  have hCapU32 : cap < UInt32.size := by
    have hMax : ResidentContainerLayout.maxContainerBytes < UInt32.size := by
      unfold ResidentContainerLayout.maxContainerBytes; decide
    omega
  have hNoReuse : cap < size + cnt ∨ flags ≠ liveFlag ∨ rc ≠ 1 :=
    Or.inl (by omega)
  have hB20 : ¬ (dest.toNat + (UInt32.ofNat headerAux1Offset).toNat + 4 > b.mem.pages * 65536) := by
    unfold wasmPageBytes headerBytes headerAux1Offset at *; simp; omega
  have hB24 : ¬ (dest.toNat + (UInt32.ofNat headerAux2Offset).toNat + 4 > b.mem.pages * 65536) := by
    unfold wasmPageBytes headerBytes headerAux2Offset at *; simp; omega
  simp only [List.append_assoc, List.cons_append, Wasm.wp_localGet_cons, Wasm.Locals.get,
    Wasm.wp_extendUI32_cons, Wasm.wp_wrapI64_cons, hWrap, Wasm.wp_localSet_cons, Wasm.Locals.set?,
    Wasm.wp_load32_cons, ite_eq_right hB20, ite_eq_right hB24, hSz, hCap, Wasm.wp_add_cons,
    hAddCnt, Wasm.wp_ltU_cons, List.length_cons, List.length_nil,
    show 0 < 4 by decide, show 1 < 4 by decide, show 2 < 4 by decide,
    show ¬ (5 < 4) by decide, show 5 < 4 + 12 by decide,
    show ¬ (6 < 4) by decide, show 6 < 4 + 12 by decide,
    show ¬ (7 < 4) by decide, show 7 < 4 + 12 by decide,
    show ¬ (9 < 4) by decide, show 9 < 4 + 12 by decide,
    show ¬ (12 < 4) by decide, show 12 < 4 + 12 by decide, ↓reduceIte,
    List.getElem?_cons_zero, List.getElem?_cons_succ, List.set_cons_zero, List.set_cons_succ,
    show 5 - 4 = 1 by decide, show 6 - 4 = 2 by decide, show 7 - 4 = 3 by decide,
    show 9 - 4 = 5 by decide, show 12 - 4 = 8 by decide]
  apply Wasm.wp_iff_cons rfl
  rw [ite_eq_right (by simp only [hNoOverflow, ↓reduceIte]; decide)]
  rw [Wasm.wp_nil]; dsimp only
  simp only [List.take_zero, List.drop_zero, List.nil_append, Wasm.wp_localGet_cons,
    Wasm.Locals.get, Wasm.wp_const_cons, Wasm.wp_eq_cons, List.length_cons, List.length_nil,
    show ¬ (9 < 4) by decide, show 9 < 4 + 12 by decide, ↓reduceIte,
    List.getElem?_cons_zero, List.getElem?_cons_succ, show 9 - 4 = 5 by decide]
  apply Wasm.wp_iff_cons rfl
  rw [ite_eq_right (by simp only [hCntNe0, ↓reduceIte]; decide)]
  rw [Wasm.wp_nil]; dsimp only
  simp only [List.take_zero, List.drop_zero, List.nil_append, Wasm.wp_const_cons,
    Wasm.wp_localSet_cons, Wasm.Locals.set?, List.length_cons, List.length_nil,
    show ¬ (10 < 4) by decide, show 10 < 4 + 12 by decide, ↓reduceIte,
    List.set_cons_zero, List.set_cons_succ, show 10 - 4 = 6 by decide]
  refine wp_selectReusable_false (by rfl) (by rfl) (by rfl) hInHdr hFlags hRc
    (by rw [UInt32.toNat_ofNat_of_lt' hCapU32, UInt32.toNat_ofNat_of_lt' hRequiredU32]; exact hNoReuse) ?_
  simp only [Wasm.wp_localGet_cons, Wasm.Locals.get, List.length_cons, List.length_nil,
    show ¬ (10 < 4) by decide, show 10 < 4 + 12 by decide, ↓reduceIte,
    List.getElem?_cons_zero, List.getElem?_cons_succ, show 10 - 4 = 6 by decide]
  apply Wasm.wp_iff_cons rfl
  rw [ite_eq_right (by decide)]
  rw [adaptedSelectDoubledCapacity_push64]
  wp_run [hReqOver32]
  apply Wasm.wp_iff_cons rfl
  rw [ite_eq_left (by simp only [hReqOver32, ↓reduceIte]; decide)]
  exact wp_call_trap (oomTrap_traps hClosed hOomAdapt hOomFound hGlobal) rfl

/-! ### 5e: `ByteArray.copySlice` (wide-Nat decode, owned-Nat release, overlap `memmove`, reuse/copy/OOM) -/

set_option maxRecDepth 2048 in
private theorem copySliceTrusted_body {sm : Fir.Wasm.Module} {gf : Wasm.Function}
    {decIdx oomIdx allocIdx copyIdx relIdx retIdx : Nat}
    (hDecCall : FirTalos.callIndex? sm (.declaration ResidentRelease.decrementOnceName) = some decIdx)
    (hOomCall : FirTalos.callIndex? sm (.declaration ResidentAllocator.oomTrapName) = some oomIdx)
    (hAllocCall : FirTalos.callIndex? sm (.declaration ResidentByteArray.allocateName) = some allocIdx)
    (hCopyCall : FirTalos.callIndex? sm (.declaration ResidentByteArray.copyBytesName) = some copyIdx)
    (hRelCall : FirTalos.callIndex? sm (.declaration ResidentByteArray.releaseConsumedName) = some relIdx)
    (hRetCall : FirTalos.callIndex? sm (.declaration ResidentByteArray.retypeObjectName) = some retIdx)
    (hAdapt : FirTalos.function sm copySliceTrusted = .ok gf) :
    gf.body = ([
      .localGet 0, .load32 (UInt32.ofNat headerAux1Offset), .localSet 7,
      .localGet 2, .load32 (UInt32.ofNat headerAux1Offset), .localSet 8,
      .localGet 2, .load32 (UInt32.ofNat headerAux2Offset), .localSet 9] ++
      decodeSatNat32Prog 1 10 ++
      decodeSatNat32Prog 3 11 ++
      decodeSatNat32Prog 4 12 ++
      checkedDecProg 1 decIdx ++
      checkedDecProg 3 decIdx ++
      checkedDecProg 4 decIdx ++ [
      .localGet 7, .localGet 10, .ltU, .iff 0 0 [.localGet 2, .ret] [],
      .localGet 7, .localGet 10, .sub, .localSet 14,
      .localGet 14, .localGet 12, .ltU,
        .iff 0 0 [.localGet 14, .localSet 13] [.localGet 12, .localSet 13],
      .localGet 8, .localGet 11, .ltU, .iff 0 0 [.localGet 8, .localSet 11] [],
      .localGet 11, .localGet 13, .add, .localSet 15,
      .localGet 15, .localGet 11, .ltU, .iff 0 0 [.call oomIdx] [],
      .localGet 8, .localSet 16,
      .localGet 8, .localGet 15, .ltU, .iff 0 0 [.localGet 15, .localSet 16] [],
      .const 0, .localSet 18] ++
      selectReusableProg 2 9 16 18 ++ [
      .localGet 18, .iff 0 0 [] [
        .const (UInt32.ofNat ResidentContainerLayout.maxContainerBytes),
        .localGet 16, .ltU, .iff 0 0 [.call oomIdx] [],
        .localGet 5, .const 0, .eq,
        .iff 0 0 (adaptedSelectDoubledCapacity copySliceTrusted oomIdx)
          [.localGet 16, .localSet 17]],
      .localGet 18,
      .iff 0 0
        [.localGet 2, .const 0, .add, .localGet 16, .store32 (UInt32.ofNat headerAux1Offset),
         .localGet 2, .const (UInt32.ofNat headerBytes), .add, .localGet 11, .add,
         .localGet 0, .const (UInt32.ofNat headerBytes), .add, .localGet 10, .add,
         .localGet 13, .call copyIdx,
         .localGet 2, .ret]
        [.localGet 16, .localGet 17, .call allocIdx, .localSet 6,
         .localGet 6, .const (UInt32.ofNat headerBytes), .add,
         .localGet 2, .const (UInt32.ofNat headerBytes), .add,
         .localGet 8, .call copyIdx,
         .localGet 6, .const (UInt32.ofNat headerBytes), .add, .localGet 11, .add,
         .localGet 0, .const (UInt32.ofNat headerBytes), .add, .localGet 10, .add,
         .localGet 13, .call copyIdx,
         .localGet 2, .call relIdx, .localGet 6, .call retIdx, .ret]]) ++
      FirTalos.functionTerminal sm copySliceTrusted :=
  adapted_ba_body
    [(ResidentRelease.decrementOnceName, decIdx), (ResidentAllocator.oomTrapName, oomIdx),
     (ResidentByteArray.allocateName, allocIdx), (ResidentByteArray.copyBytesName, copyIdx),
     (ResidentByteArray.releaseConsumedName, relIdx), (ResidentByteArray.retypeObjectName, retIdx)]
    hAdapt (by intro p hp; simp only [List.mem_cons, List.not_mem_nil, or_false] at hp
               rcases hp with rfl | rfl | rfl | rfl | rfl | rfl <;> assumption) rfl

/-- Shared prefix lemma for `copySliceTrusted`: loads `srcSize`, `destSize`, `cap`, decodes all
3 canonical `Nat`s (including `≥ 2^32` and multi-limb `≥ 2^64` via `decodeSaturatingNatural32`),
and decrements all 3 owned `Nat`s via `checkedDecrementLocal`. -/
private theorem wp_copySlice_prefix {nMod : Wasm.Module} {rest : Wasm.Program}
    {Q : Wasm.Assertion Unit} {b bDec1 bDec2 bDec3 : Wasm.Store Unit}
    {decIdx : Nat} {src srcOffW dest destOffW lenW exactW : UInt32}
    {srcSize destSize cap srcOff destOff reqLen : Nat}
    (hInSrcHdr : src.toNat + headerBytes ≤ b.mem.pages * wasmPageBytes)
    (hInDestHdr : dest.toNat + headerBytes ≤ b.mem.pages * wasmPageBytes)
    (hSrcSz : b.mem.read32 (src + UInt32.ofNat headerAux1Offset) = UInt32.ofNat srcSize)
    (hDestSz : b.mem.read32 (dest + UInt32.ofNat headerAux1Offset) = UInt32.ofNat destSize)
    (hCap : b.mem.read32 (dest + UInt32.ofNat headerAux2Offset) = UInt32.ofNat cap)
    (hNat1 : CanonicalSatNat b.mem srcOffW srcOff)
    (hNat2 : CanonicalSatNat b.mem destOffW destOff)
    (hNat3 : CanonicalSatNat b.mem lenW reqLen)
    (hDec1 : ((1 : UInt32) &&& srcOffW = 1 ∨ srcOffW = 0) ∧ bDec1 = b ∨
      ((1 : UInt32) &&& srcOffW ≠ 1 ∧ srcOffW ≠ 0 ∧
        Wasm.TerminatesWith {} nMod decIdx b [.i32 1, .i32 srcOffW] (fun st' vs => st' = bDec1 ∧ vs = [])))
    (hDec2 : ((1 : UInt32) &&& destOffW = 1 ∨ destOffW = 0) ∧ bDec2 = bDec1 ∨
      ((1 : UInt32) &&& destOffW ≠ 1 ∧ destOffW ≠ 0 ∧
        Wasm.TerminatesWith {} nMod decIdx bDec1 [.i32 1, .i32 destOffW] (fun st' vs => st' = bDec2 ∧ vs = [])))
    (hDec3 : ((1 : UInt32) &&& lenW = 1 ∨ lenW = 0) ∧ bDec3 = bDec2 ∨
      ((1 : UInt32) &&& lenW ≠ 1 ∧ lenW ≠ 0 ∧
        Wasm.TerminatesWith {} nMod decIdx bDec2 [.i32 1, .i32 lenW] (fun st' vs => st' = bDec3 ∧ vs = [])))
    (hNext : Wasm.wp nMod rest Q bDec3
      { params := [.i32 src, .i32 srcOffW, .i32 dest, .i32 destOffW, .i32 lenW, .i32 exactW],
        locals := [.i32 0, .i32 (UInt32.ofNat srcSize), .i32 (UInt32.ofNat destSize), .i32 (UInt32.ofNat cap),
          .i32 (UInt32.ofNat (saturateNat32 srcOff)), .i32 (UInt32.ofNat (saturateNat32 destOff)),
          .i32 (UInt32.ofNat (saturateNat32 reqLen)),
          .i32 0, .i32 0, .i32 0, .i32 0, .i32 0, .i32 0, .i32 0, .i32 0, .i32 0],
        values := [] } {}) :
    Wasm.wp nMod
      (([.localGet 0, .load32 (UInt32.ofNat headerAux1Offset), .localSet 7,
         .localGet 2, .load32 (UInt32.ofNat headerAux1Offset), .localSet 8,
         .localGet 2, .load32 (UInt32.ofNat headerAux2Offset), .localSet 9] ++
        decodeSatNat32Prog 1 10 ++
        decodeSatNat32Prog 3 11 ++
        decodeSatNat32Prog 4 12 ++
        checkedDecProg 1 decIdx ++
        checkedDecProg 3 decIdx ++
        checkedDecProg 4 decIdx) ++ rest)
      Q b
      { params := [.i32 src, .i32 srcOffW, .i32 dest, .i32 destOffW, .i32 lenW, .i32 exactW],
        locals := [.i32 0, .i32 0, .i32 0, .i32 0, .i32 0, .i32 0, .i32 0, .i32 0,
                   .i32 0, .i32 0, .i32 0, .i32 0, .i32 0, .i32 0, .i32 0, .i32 0],
        values := [] } {} := by
  have hBSrc20 : ¬ (src.toNat + (UInt32.ofNat headerAux1Offset).toNat + 4 > b.mem.pages * 65536) := by
    unfold wasmPageBytes headerBytes headerAux1Offset at *; simp; omega
  have hBDst20 : ¬ (dest.toNat + (UInt32.ofNat headerAux1Offset).toNat + 4 > b.mem.pages * 65536) := by
    unfold wasmPageBytes headerBytes headerAux1Offset at *; simp; omega
  have hBDst24 : ¬ (dest.toNat + (UInt32.ofNat headerAux2Offset).toNat + 4 > b.mem.pages * 65536) := by
    unfold wasmPageBytes headerBytes headerAux2Offset at *; simp; omega
  simp only [List.append_assoc, List.cons_append, Wasm.wp_localGet_cons, Wasm.Locals.get,
    Wasm.wp_load32_cons, ite_eq_right hBSrc20, ite_eq_right hBDst20, ite_eq_right hBDst24,
    hSrcSz, hDestSz, hCap, Wasm.wp_localSet_cons, Wasm.Locals.set?,
    List.length_cons, List.length_nil, show 0 < 6 by decide, show 2 < 6 by decide,
    show ¬ (7 < 6) by decide, show 7 < 6 + 16 by decide,
    show ¬ (8 < 6) by decide, show 8 < 6 + 16 by decide,
    show ¬ (9 < 6) by decide, show 9 < 6 + 16 by decide, ↓reduceIte,
    List.getElem?_cons_zero, List.getElem?_cons_succ, List.set_cons_zero, List.set_cons_succ,
    show 7 - 6 = 1 by decide, show 8 - 6 = 2 by decide, show 9 - 6 = 3 by decide]
  refine wp_decodeSatNat32Prog (by rfl) rfl hNat1 (by rfl) ?_
  refine wp_decodeSatNat32Prog (by rfl) rfl hNat2 (by rfl) ?_
  refine wp_decodeSatNat32Prog (by rfl) rfl hNat3 (by rfl) ?_
  refine wp_checkedDec (by rfl) hDec1 ?_
  refine wp_checkedDec (by rfl) hDec2 ?_
  refine wp_checkedDec (by rfl) hDec3 hNext

/-- `ByteArray.copySlice` (trusted, out-of-bounds `srcSize < srcOff`, including wide/multi-limb
`Nat` positions): decodes & decrements all 3 owned `Nat`s and returns `dest` unchanged. -/
theorem copySlice_outOfBounds_runs {sm : Fir.Wasm.Module} {n : Wasm.Module}
    {fIdx decIdx oomIdx allocIdx copyIdx relIdx retIdx : Nat} {gf : Wasm.Function}
    {b bDec1 bDec2 bDec3 : Wasm.Store Unit}
    {src srcOffW dest destOffW lenW exactW : UInt32}
    {srcSize destSize cap srcOff destOff reqLen : Nat} {tail : List Wasm.Value}
    (hClosed : n.imports = [])
    (hDecCall : FirTalos.callIndex? sm (.declaration ResidentRelease.decrementOnceName) = some decIdx)
    (hOomCall : FirTalos.callIndex? sm (.declaration ResidentAllocator.oomTrapName) = some oomIdx)
    (hAllocCall : FirTalos.callIndex? sm (.declaration ResidentByteArray.allocateName) = some allocIdx)
    (hCopyCall : FirTalos.callIndex? sm (.declaration ResidentByteArray.copyBytesName) = some copyIdx)
    (hRelCall : FirTalos.callIndex? sm (.declaration ResidentByteArray.releaseConsumedName) = some relIdx)
    (hRetCall : FirTalos.callIndex? sm (.declaration ResidentByteArray.retypeObjectName) = some retIdx)
    (hAdapt : FirTalos.function sm copySliceTrusted = .ok gf)
    (hFound : n.funcs[fIdx]? = some gf)
    (hSrcLtMax : srcSize < 0xffffffff) (hOob : srcSize < srcOff)
    (hInSrcHdr : src.toNat + headerBytes ≤ b.mem.pages * wasmPageBytes)
    (hInDestHdr : dest.toNat + headerBytes ≤ b.mem.pages * wasmPageBytes)
    (hSrcSz : b.mem.read32 (src + UInt32.ofNat headerAux1Offset) = UInt32.ofNat srcSize)
    (hDestSz : b.mem.read32 (dest + UInt32.ofNat headerAux1Offset) = UInt32.ofNat destSize)
    (hCap : b.mem.read32 (dest + UInt32.ofNat headerAux2Offset) = UInt32.ofNat cap)
    (hNat1 : CanonicalSatNat b.mem srcOffW srcOff)
    (hNat2 : CanonicalSatNat b.mem destOffW destOff)
    (hNat3 : CanonicalSatNat b.mem lenW reqLen)
    (hDec1 : ((1 : UInt32) &&& srcOffW = 1 ∨ srcOffW = 0) ∧ bDec1 = b ∨
      ((1 : UInt32) &&& srcOffW ≠ 1 ∧ srcOffW ≠ 0 ∧
        Wasm.TerminatesWith {} n decIdx b [.i32 1, .i32 srcOffW] (fun st' vs => st' = bDec1 ∧ vs = [])))
    (hDec2 : ((1 : UInt32) &&& destOffW = 1 ∨ destOffW = 0) ∧ bDec2 = bDec1 ∨
      ((1 : UInt32) &&& destOffW ≠ 1 ∧ destOffW ≠ 0 ∧
        Wasm.TerminatesWith {} n decIdx bDec1 [.i32 1, .i32 destOffW] (fun st' vs => st' = bDec2 ∧ vs = [])))
    (hDec3 : ((1 : UInt32) &&& lenW = 1 ∨ lenW = 0) ∧ bDec3 = bDec2 ∨
      ((1 : UInt32) &&& lenW ≠ 1 ∧ lenW ≠ 0 ∧
        Wasm.TerminatesWith {} n decIdx bDec2 [.i32 1, .i32 lenW] (fun st' vs => st' = bDec3 ∧ vs = []))) :
    Wasm.TerminatesWith {} n fIdx b
      ([.i32 exactW, .i32 lenW, .i32 destOffW, .i32 dest, .i32 srcOffW, .i32 src] ++ tail)
      (fun b' out => b' = bDec3 ∧ out = .i32 dest :: tail) := by
  have hSig := FirTalos.Correctness.function_preserves_signature hAdapt
  have hNP : gf.numParams = 6 := by simp [Wasm.Function.numParams, hSig.1, copySliceTrusted, copySliceFunctionFor]
  have hNR : gf.results.length = 1 := by simp [hSig.2.2, copySliceTrusted, copySliceFunctionFor]
  have hLoc : gf.locals = List.replicate 16 .i32 := by
    simp [hSig.2.1, copySliceTrusted, copySliceFunctionFor, FirTalos.abiKind, FirTalos.valueType, AbiKind.valueType]
  refine terminatesWith_of_wp_closed hClosed hFound ?_
  rw [copySliceTrusted_body hDecCall hOomCall hAllocCall hCopyCall hRelCall hRetCall hAdapt]
  have hInitEq : gf.toLocals (([Wasm.Value.i32 exactW, Wasm.Value.i32 lenW, Wasm.Value.i32 destOffW,
      Wasm.Value.i32 dest, Wasm.Value.i32 srcOffW, Wasm.Value.i32 src] ++ tail).take gf.numParams).reverse =
      { params := [.i32 src, .i32 srcOffW, .i32 dest, .i32 destOffW, .i32 lenW, .i32 exactW],
        locals := [.i32 0, .i32 0, .i32 0, .i32 0, .i32 0, .i32 0, .i32 0, .i32 0,
                   .i32 0, .i32 0, .i32 0, .i32 0, .i32 0, .i32 0, .i32 0, .i32 0],
        values := [] } := by
    simp [Wasm.Function.toLocals, hNP, hLoc, Wasm.ValueType.zero]
  rw [hInitEq]
  simp only [List.append_assoc]
  refine wp_copySlice_prefix hInSrcHdr hInDestHdr hSrcSz hDestSz hCap hNat1 hNat2 hNat3 hDec1 hDec2 hDec3 ?_
  have hU : UInt32.size = 4294967296 := rfl
  have hLtSat : UInt32.ofNat srcSize < UInt32.ofNat (saturateNat32 srcOff) := by
    change (UInt32.ofNat srcSize).toNat < (UInt32.ofNat (saturateNat32 srcOff)).toNat
    unfold saturateNat32
    rw [UInt32.toNat_ofNat_of_lt' (by omega), UInt32.toNat_ofNat_of_lt' (by omega)]; omega
  simp only [List.cons_append, Wasm.wp_localGet_cons, Wasm.Locals.get, Wasm.wp_ltU_cons,
    List.length_cons, List.length_nil, show ¬ (7 < 6) by decide, show 7 < 6 + 16 by decide,
    show ¬ (10 < 6) by decide, show 10 < 6 + 16 by decide, ↓reduceIte,
    List.getElem?_cons_zero, List.getElem?_cons_succ,
    show 7 - 6 = 1 by decide, show 10 - 6 = 4 by decide]
  apply Wasm.wp_iff_cons rfl; rw [ite_eq_left (by simp only [hLtSat, ↓reduceIte]; decide)]
  simp only [Wasm.wp_localGet_cons, Wasm.Locals.get, Wasm.wp_ret_cons,
    List.length_cons, List.length_nil, show 2 < 6 by decide, ↓reduceIte,
    List.getElem?_cons_zero, List.getElem?_cons_succ,
    FunctionBodyPost, hNP, hNR, List.drop_succ_cons, List.drop_zero, List.take_succ_cons,
    List.take_zero, List.nil_append]
  exact ⟨trivial, rfl⟩

/-- `ByteArray.copySlice` (trusted, exclusive reuse — handles BOTH `src = dest` overlap and
`src ≠ dest` via `copyBytes` `memmove`, plus arbitrary canonical `Nat`s including `≥ 2^64`):
updates `aux1 := newSize`, executes `copyBytes`, and returns `dest`. -/
theorem copySlice_reuse_runs {sm : Fir.Wasm.Module} {n : Wasm.Module}
    {fIdx decIdx oomIdx allocIdx copyIdx relIdx retIdx : Nat} {gf : Wasm.Function}
    {b bDec1 bDec2 bDec3 bCopy : Wasm.Store Unit}
    {src srcOffW dest destOffW lenW exactW : UInt32}
    {srcSize destSize cap srcOff destOff reqLen : Nat} {tail : List Wasm.Value}
    (hClosed : n.imports = [])
    (hDecCall : FirTalos.callIndex? sm (.declaration ResidentRelease.decrementOnceName) = some decIdx)
    (hOomCall : FirTalos.callIndex? sm (.declaration ResidentAllocator.oomTrapName) = some oomIdx)
    (hAllocCall : FirTalos.callIndex? sm (.declaration ResidentByteArray.allocateName) = some allocIdx)
    (hCopyCall : FirTalos.callIndex? sm (.declaration ResidentByteArray.copyBytesName) = some copyIdx)
    (hRelCall : FirTalos.callIndex? sm (.declaration ResidentByteArray.releaseConsumedName) = some relIdx)
    (hRetCall : FirTalos.callIndex? sm (.declaration ResidentByteArray.retypeObjectName) = some retIdx)
    (hAdapt : FirTalos.function sm copySliceTrusted = .ok gf)
    (hFound : n.funcs[fIdx]? = some gf)
    (hSrcLtMax : srcSize < 0xffffffff) (hDestLtMax : destSize < 0xffffffff)
    (hCapU32 : cap < UInt32.size)
    (hInBounds : srcOff ≤ srcSize)
    (hFitCap : max destSize (min destSize destOff + min (srcSize - srcOff) reqLen) ≤ cap)
    (hInSrcHdr : src.toNat + headerBytes ≤ b.mem.pages * wasmPageBytes)
    (hInDestHdr : dest.toNat + headerBytes ≤ b.mem.pages * wasmPageBytes)
    (hInDestHdrDec : dest.toNat + headerBytes ≤ bDec3.mem.pages * wasmPageBytes)
    (hSrcSz : b.mem.read32 (src + UInt32.ofNat headerAux1Offset) = UInt32.ofNat srcSize)
    (hDestSz : b.mem.read32 (dest + UInt32.ofNat headerAux1Offset) = UInt32.ofNat destSize)
    (hCap : b.mem.read32 (dest + UInt32.ofNat headerAux2Offset) = UInt32.ofNat cap)
    (hNat1 : CanonicalSatNat b.mem srcOffW srcOff)
    (hNat2 : CanonicalSatNat b.mem destOffW destOff)
    (hNat3 : CanonicalSatNat b.mem lenW reqLen)
    (hDec1 : ((1 : UInt32) &&& srcOffW = 1 ∨ srcOffW = 0) ∧ bDec1 = b ∨
      ((1 : UInt32) &&& srcOffW ≠ 1 ∧ srcOffW ≠ 0 ∧
        Wasm.TerminatesWith {} n decIdx b [.i32 1, .i32 srcOffW] (fun st' vs => st' = bDec1 ∧ vs = [])))
    (hDec2 : ((1 : UInt32) &&& destOffW = 1 ∨ destOffW = 0) ∧ bDec2 = bDec1 ∨
      ((1 : UInt32) &&& destOffW ≠ 1 ∧ destOffW ≠ 0 ∧
        Wasm.TerminatesWith {} n decIdx bDec1 [.i32 1, .i32 destOffW] (fun st' vs => st' = bDec2 ∧ vs = [])))
    (hDec3 : ((1 : UInt32) &&& lenW = 1 ∨ lenW = 0) ∧ bDec3 = bDec2 ∨
      ((1 : UInt32) &&& lenW ≠ 1 ∧ lenW ≠ 0 ∧
        Wasm.TerminatesWith {} n decIdx bDec2 [.i32 1, .i32 lenW] (fun st' vs => st' = bDec3 ∧ vs = [])))
    (hFlags : bDec3.mem.read32 (dest + UInt32.ofNat headerFlagsOffset) = liveFlag)
    (hRc : bDec3.mem.read32 (dest + UInt32.ofNat headerRefCountOffset) = 1)
    (hCopyRun : Wasm.TerminatesWith {} n copyIdx
      { bDec3 with mem := (bDec3.mem.write32 (dest + UInt32.ofNat headerAux1Offset)
          (UInt32.ofNat (max destSize (min destSize destOff + min (srcSize - srcOff) reqLen)))) }
      [.i32 (UInt32.ofNat (min (srcSize - srcOff) reqLen)),
       .i32 (UInt32.ofNat srcOff + (UInt32.ofNat headerBytes + src)),
       .i32 (UInt32.ofNat (min destSize destOff) + (UInt32.ofNat headerBytes + dest))]
      (fun st' vs => st' = bCopy ∧ vs = [])) :
    Wasm.TerminatesWith {} n fIdx b
      ([.i32 exactW, .i32 lenW, .i32 destOffW, .i32 dest, .i32 srcOffW, .i32 src] ++ tail)
      (fun b' out => b' = bCopy ∧ out = .i32 dest :: tail) := by
  have hSig := FirTalos.Correctness.function_preserves_signature hAdapt
  have hNP : gf.numParams = 6 := by simp [Wasm.Function.numParams, hSig.1, copySliceTrusted, copySliceFunctionFor]
  have hNR : gf.results.length = 1 := by simp [hSig.2.2, copySliceTrusted, copySliceFunctionFor]
  have hLoc : gf.locals = List.replicate 16 .i32 := by
    simp [hSig.2.1, copySliceTrusted, copySliceFunctionFor, FirTalos.abiKind, FirTalos.valueType, AbiKind.valueType]
  refine terminatesWith_of_wp_closed hClosed hFound ?_
  rw [copySliceTrusted_body hDecCall hOomCall hAllocCall hCopyCall hRelCall hRetCall hAdapt]
  have hInitEq : gf.toLocals (([Wasm.Value.i32 exactW, Wasm.Value.i32 lenW, Wasm.Value.i32 destOffW,
      Wasm.Value.i32 dest, Wasm.Value.i32 srcOffW, Wasm.Value.i32 src] ++ tail).take gf.numParams).reverse =
      { params := [.i32 src, .i32 srcOffW, .i32 dest, .i32 destOffW, .i32 lenW, .i32 exactW],
        locals := [.i32 0, .i32 0, .i32 0, .i32 0, .i32 0, .i32 0, .i32 0, .i32 0,
                   .i32 0, .i32 0, .i32 0, .i32 0, .i32 0, .i32 0, .i32 0, .i32 0],
        values := [] } := by
    simp [Wasm.Function.toLocals, hNP, hLoc, Wasm.ValueType.zero]
  rw [hInitEq]
  simp only [List.append_assoc]
  refine wp_copySlice_prefix hInSrcHdr hInDestHdr hSrcSz hDestSz hCap hNat1 hNat2 hNat3 hDec1 hDec2 hDec3 ?_
  have hU : UInt32.size = 4294967296 := rfl
  have hSatSrc : saturateNat32 srcOff = srcOff := by unfold saturateNat32; omega
  set copyLen := min (srcSize - srcOff) reqLen
  set dOff := min destSize destOff
  set endPos := dOff + copyLen
  set newSize := max destSize endPos
  have hNotOob : ¬ (UInt32.ofNat srcSize < UInt32.ofNat srcOff) := by
    change ¬ ((UInt32.ofNat srcSize).toNat < (UInt32.ofNat srcOff).toNat)
    rw [UInt32.toNat_ofNat_of_lt' (by omega), UInt32.toNat_ofNat_of_lt' (by omega)]; omega
  have hAvail : UInt32.ofNat srcSize - UInt32.ofNat srcOff = UInt32.ofNat (srcSize - srcOff) := by
    apply UInt32.toNat_inj.mp
    rw [UInt32.toNat_sub, UInt32.toNat_ofNat_of_lt' (by omega), UInt32.toNat_ofNat_of_lt' (by omega),
      UInt32.toNat_ofNat_of_lt' (by omega)]; omega
  have hCopyLenSet : ∀ (Q' : Wasm.Assertion Unit) (r' : Wasm.Program),
      Wasm.wp n r' Q' bDec3
        { params := [.i32 src, .i32 srcOffW, .i32 dest, .i32 destOffW, .i32 lenW, .i32 exactW],
          locals := [.i32 0, .i32 (UInt32.ofNat srcSize), .i32 (UInt32.ofNat destSize), .i32 (UInt32.ofNat cap),
            .i32 (UInt32.ofNat srcOff), .i32 (UInt32.ofNat (saturateNat32 destOff)),
            .i32 (UInt32.ofNat (saturateNat32 reqLen)),
            .i32 (UInt32.ofNat copyLen), .i32 (UInt32.ofNat (srcSize - srcOff)),
            .i32 0, .i32 0, .i32 0, .i32 0, .i32 0, .i32 0, .i32 0],
          values := [] } {} →
      Wasm.wp n
        ([.localGet 7, .localGet 10, .sub, .localSet 14,
          .localGet 14, .localGet 12, .ltU,
          .iff 0 0 [.localGet 14, .localSet 13] [.localGet 12, .localSet 13]] ++ r')
        Q' bDec3
        { params := [.i32 src, .i32 srcOffW, .i32 dest, .i32 destOffW, .i32 lenW, .i32 exactW],
          locals := [.i32 0, .i32 (UInt32.ofNat srcSize), .i32 (UInt32.ofNat destSize), .i32 (UInt32.ofNat cap),
            .i32 (UInt32.ofNat srcOff), .i32 (UInt32.ofNat (saturateNat32 destOff)),
            .i32 (UInt32.ofNat (saturateNat32 reqLen)),
            .i32 0, .i32 0,
            .i32 0, .i32 0, .i32 0, .i32 0, .i32 0, .i32 0, .i32 0],
          values := [] } {} := by
    intro Q' r' hN
    simp only [List.cons_append, Wasm.wp_localGet_cons, Wasm.Locals.get, Wasm.wp_sub_cons, hAvail,
      Wasm.wp_localSet_cons, Wasm.Locals.set?, Wasm.wp_ltU_cons,
      List.length_cons, List.length_nil,
      show ¬ (7 < 6) by decide, show 7 < 6 + 16 by decide,
      show ¬ (10 < 6) by decide, show 10 < 6 + 16 by decide,
      show ¬ (12 < 6) by decide, show 12 < 6 + 16 by decide,
      show ¬ (14 < 6) by decide, show 14 < 6 + 16 by decide, ↓reduceIte,
      List.getElem?_cons_zero, List.getElem?_cons_succ, List.set_cons_zero, List.set_cons_succ,
      show 7 - 6 = 1 by decide, show 10 - 6 = 4 by decide,
      show 12 - 6 = 6 by decide, show 14 - 6 = 8 by decide]
    apply Wasm.wp_iff_cons rfl
    by_cases hAvLt : srcSize - srcOff < saturateNat32 reqLen
    · have hLt : UInt32.ofNat (srcSize - srcOff) < UInt32.ofNat (saturateNat32 reqLen) := by
        change (UInt32.ofNat (srcSize - srcOff)).toNat < (UInt32.ofNat (saturateNat32 reqLen)).toNat
        unfold saturateNat32 at hAvLt ⊢
        rw [UInt32.toNat_ofNat_of_lt' (by omega), UInt32.toNat_ofNat_of_lt' (by omega)]; omega
      have hEq : srcSize - srcOff = copyLen := by unfold saturateNat32 at hAvLt; omega
      rw [ite_eq_left (by simp only [hLt, ↓reduceIte]; decide)]
      simp only [Wasm.wp_localGet_cons, Wasm.Locals.get, Wasm.wp_localSet_cons, Wasm.Locals.set?,
        Wasm.wp_nil, List.take_zero, List.drop_zero, List.nil_append, List.length_cons, List.length_nil,
        show ¬ (13 < 6) by decide, show 13 < 6 + 16 by decide,
        show ¬ (14 < 6) by decide, show 14 < 6 + 16 by decide, ↓reduceIte,
        List.getElem?_cons_zero, List.getElem?_cons_succ, List.set_cons_zero, List.set_cons_succ,
        show 13 - 6 = 7 by decide, show 14 - 6 = 8 by decide]
      rw [← hEq] at hN; exact hN
    · have hNotLt : ¬ (UInt32.ofNat (srcSize - srcOff) < UInt32.ofNat (saturateNat32 reqLen)) := by
        change ¬ ((UInt32.ofNat (srcSize - srcOff)).toNat < (UInt32.ofNat (saturateNat32 reqLen)).toNat)
        unfold saturateNat32 at hAvLt ⊢
        rw [UInt32.toNat_ofNat_of_lt' (by omega), UInt32.toNat_ofNat_of_lt' (by omega)]; omega
      have hEq : saturateNat32 reqLen = copyLen := by unfold saturateNat32 at hAvLt ⊢; omega
      rw [ite_eq_right (by simp only [hNotLt, ↓reduceIte]; decide)]
      simp only [Wasm.wp_localGet_cons, Wasm.Locals.get, Wasm.wp_localSet_cons, Wasm.Locals.set?,
        Wasm.wp_nil, List.take_zero, List.drop_zero, List.nil_append, List.length_cons, List.length_nil,
        show ¬ (12 < 6) by decide, show 12 < 6 + 16 by decide,
        show ¬ (13 < 6) by decide, show 13 < 6 + 16 by decide, ↓reduceIte,
        List.getElem?_cons_zero, List.getElem?_cons_succ, List.set_cons_zero, List.set_cons_succ,
        show 12 - 6 = 6 by decide, show 13 - 6 = 7 by decide]
      rw [← hEq] at hN; exact hN
  rw [hSatSrc]
  simp only [List.cons_append, Wasm.wp_localGet_cons, Wasm.Locals.get, Wasm.wp_ltU_cons,
    List.length_cons, List.length_nil,
    show ¬ (7 < 6) by decide, show 7 < 6 + 16 by decide,
    show ¬ (10 < 6) by decide, show 10 < 6 + 16 by decide, ↓reduceIte,
    List.getElem?_cons_zero, List.getElem?_cons_succ,
    show 7 - 6 = 1 by decide, show 10 - 6 = 4 by decide]
  apply Wasm.wp_iff_cons rfl; rw [ite_eq_right (by simp only [hNotOob, ↓reduceIte]; decide)]; rw [Wasm.wp_nil]; dsimp only
  simp only [List.take_zero, List.drop_zero, List.nil_append]
  refine hCopyLenSet _ _ ?_
  -- Clamp `destOff` to `dOff = min destSize destOff`
  have hDOffStep : ∀ (Q' : Wasm.Assertion Unit) (r' : Wasm.Program),
      Wasm.wp n r' Q' bDec3
        { params := [.i32 src, .i32 srcOffW, .i32 dest, .i32 destOffW, .i32 lenW, .i32 exactW],
          locals := [.i32 0, .i32 (UInt32.ofNat srcSize), .i32 (UInt32.ofNat destSize), .i32 (UInt32.ofNat cap),
            .i32 (UInt32.ofNat srcOff), .i32 (UInt32.ofNat dOff),
            .i32 (UInt32.ofNat (saturateNat32 reqLen)),
            .i32 (UInt32.ofNat copyLen), .i32 (UInt32.ofNat (srcSize - srcOff)),
            .i32 0, .i32 0, .i32 0, .i32 0, .i32 0, .i32 0, .i32 0],
          values := [] } {} →
      Wasm.wp n
        ([.localGet 8, .localGet 11, .ltU, .iff 0 0 [.localGet 8, .localSet 11] []] ++ r')
        Q' bDec3
        { params := [.i32 src, .i32 srcOffW, .i32 dest, .i32 destOffW, .i32 lenW, .i32 exactW],
          locals := [.i32 0, .i32 (UInt32.ofNat srcSize), .i32 (UInt32.ofNat destSize), .i32 (UInt32.ofNat cap),
            .i32 (UInt32.ofNat srcOff), .i32 (UInt32.ofNat (saturateNat32 destOff)),
            .i32 (UInt32.ofNat (saturateNat32 reqLen)),
            .i32 (UInt32.ofNat copyLen), .i32 (UInt32.ofNat (srcSize - srcOff)),
            .i32 0, .i32 0, .i32 0, .i32 0, .i32 0, .i32 0, .i32 0],
          values := [] } {} := by
    intro Q' r' hN
    simp only [List.cons_append, Wasm.wp_localGet_cons, Wasm.Locals.get, Wasm.wp_ltU_cons,
      List.length_cons, List.length_nil,
      show ¬ (8 < 6) by decide, show 8 < 6 + 16 by decide,
      show ¬ (11 < 6) by decide, show 11 < 6 + 16 by decide, ↓reduceIte,
      List.getElem?_cons_zero, List.getElem?_cons_succ,
      show 8 - 6 = 2 by decide, show 11 - 6 = 5 by decide]
    apply Wasm.wp_iff_cons rfl
    by_cases hDLt : destSize < saturateNat32 destOff
    · have hLt : UInt32.ofNat destSize < UInt32.ofNat (saturateNat32 destOff) := by
        change (UInt32.ofNat destSize).toNat < (UInt32.ofNat (saturateNat32 destOff)).toNat
        unfold saturateNat32 at hDLt ⊢
        rw [UInt32.toNat_ofNat_of_lt' (by omega), UInt32.toNat_ofNat_of_lt' (by omega)]; omega
      have hEq : destSize = dOff := by unfold saturateNat32 at hDLt; omega
      rw [ite_eq_left (by simp only [hLt, ↓reduceIte]; decide)]
      simp only [Wasm.wp_localGet_cons, Wasm.Locals.get, Wasm.wp_localSet_cons, Wasm.Locals.set?,
        Wasm.wp_nil, List.take_zero, List.drop_zero, List.nil_append, List.length_cons, List.length_nil,
        show ¬ (8 < 6) by decide, show 8 < 6 + 16 by decide,
        show ¬ (11 < 6) by decide, show 11 < 6 + 16 by decide, ↓reduceIte,
        List.getElem?_cons_zero, List.getElem?_cons_succ, List.set_cons_zero, List.set_cons_succ,
        show 8 - 6 = 2 by decide, show 11 - 6 = 5 by decide]
      rw [← hEq] at hN; exact hN
    · have hNotLt : ¬ (UInt32.ofNat destSize < UInt32.ofNat (saturateNat32 destOff)) := by
        change ¬ ((UInt32.ofNat destSize).toNat < (UInt32.ofNat (saturateNat32 destOff)).toNat)
        unfold saturateNat32 at hDLt ⊢
        rw [UInt32.toNat_ofNat_of_lt' (by omega), UInt32.toNat_ofNat_of_lt' (by omega)]; omega
      have hEq : saturateNat32 destOff = dOff := by unfold saturateNat32 at hDLt ⊢; omega
      rw [ite_eq_right (by simp only [hNotLt, ↓reduceIte]; decide)]
      simp only [Wasm.wp_nil, List.take_zero, List.drop_zero, List.nil_append]
      rw [← hEq] at hN; exact hN
  refine hDOffStep _ _ ?_
  have hAddEnd : UInt32.ofNat copyLen + UInt32.ofNat dOff = UInt32.ofNat endPos := by
    apply UInt32.toNat_inj.mp
    rw [UInt32.toNat_add, UInt32.toNat_ofNat_of_lt' (by omega), UInt32.toNat_ofNat_of_lt' (by omega),
      UInt32.toNat_ofNat_of_lt' (by omega), Nat.mod_eq_of_lt (by omega)]; omega
  have hNoOvEnd : ¬ (UInt32.ofNat endPos < UInt32.ofNat dOff) := by
    change ¬ ((UInt32.ofNat endPos).toNat < (UInt32.ofNat dOff).toNat)
    rw [UInt32.toNat_ofNat_of_lt' (by omega), UInt32.toNat_ofNat_of_lt' (by omega)]; omega
  simp only [Wasm.wp_localGet_cons, Wasm.Locals.get, Wasm.wp_add_cons, hAddEnd,
    Wasm.wp_localSet_cons, Wasm.Locals.set?, Wasm.wp_ltU_cons,
    List.length_cons, List.length_nil,
    show ¬ (11 < 6) by decide, show 11 < 6 + 16 by decide,
    show ¬ (13 < 6) by decide, show 13 < 6 + 16 by decide,
    show ¬ (15 < 6) by decide, show 15 < 6 + 16 by decide, ↓reduceIte,
    List.getElem?_cons_zero, List.getElem?_cons_succ, List.set_cons_zero, List.set_cons_succ,
    show 11 - 6 = 5 by decide, show 13 - 6 = 7 by decide, show 15 - 6 = 9 by decide]
  apply Wasm.wp_iff_cons rfl; rw [ite_eq_right (by simp only [hNoOvEnd, ↓reduceIte]; decide)]; rw [Wasm.wp_nil]; dsimp only
  simp only [List.take_zero, List.drop_zero, List.nil_append, Wasm.wp_localGet_cons, Wasm.Locals.get,
    Wasm.wp_localSet_cons, Wasm.Locals.set?, Wasm.wp_ltU_cons, List.length_cons, List.length_nil,
    show ¬ (8 < 6) by decide, show 8 < 6 + 16 by decide,
    show ¬ (15 < 6) by decide, show 15 < 6 + 16 by decide,
    show ¬ (16 < 6) by decide, show 16 < 6 + 16 by decide, ↓reduceIte,
    List.getElem?_cons_zero, List.getElem?_cons_succ, List.set_cons_zero, List.set_cons_succ,
    show 8 - 6 = 2 by decide, show 15 - 6 = 9 by decide, show 16 - 6 = 10 by decide]
  -- Compute `newSize = max destSize endPos`
  have hNewSzStep : ∀ (Q' : Wasm.Assertion Unit) (r' : Wasm.Program),
      Wasm.wp n r' Q' bDec3
        { params := [.i32 src, .i32 srcOffW, .i32 dest, .i32 destOffW, .i32 lenW, .i32 exactW],
          locals := [.i32 0, .i32 (UInt32.ofNat srcSize), .i32 (UInt32.ofNat destSize), .i32 (UInt32.ofNat cap),
            .i32 (UInt32.ofNat srcOff), .i32 (UInt32.ofNat dOff),
            .i32 (UInt32.ofNat (saturateNat32 reqLen)),
            .i32 (UInt32.ofNat copyLen), .i32 (UInt32.ofNat (srcSize - srcOff)),
            .i32 (UInt32.ofNat endPos), .i32 (UInt32.ofNat newSize),
            .i32 0, .i32 0, .i32 0, .i32 0, .i32 0],
          values := [] } {} →
      Wasm.wp n (.iff 0 0 [.localGet 15, .localSet 16] [] :: r') Q' bDec3
        { params := [.i32 src, .i32 srcOffW, .i32 dest, .i32 destOffW, .i32 lenW, .i32 exactW],
          locals := [.i32 0, .i32 (UInt32.ofNat srcSize), .i32 (UInt32.ofNat destSize), .i32 (UInt32.ofNat cap),
            .i32 (UInt32.ofNat srcOff), .i32 (UInt32.ofNat dOff),
            .i32 (UInt32.ofNat (saturateNat32 reqLen)),
            .i32 (UInt32.ofNat copyLen), .i32 (UInt32.ofNat (srcSize - srcOff)),
            .i32 (UInt32.ofNat endPos), .i32 (UInt32.ofNat destSize),
            .i32 0, .i32 0, .i32 0, .i32 0, .i32 0],
          values := [.i32 (if UInt32.ofNat destSize < UInt32.ofNat endPos then 1 else 0)] } {} := by
    intro Q' r' hN
    apply Wasm.wp_iff_cons rfl
    by_cases hGrow : destSize < endPos
    · have hLt : UInt32.ofNat destSize < UInt32.ofNat endPos := by
        change (UInt32.ofNat destSize).toNat < (UInt32.ofNat endPos).toNat
        rw [UInt32.toNat_ofNat_of_lt' (by omega), UInt32.toNat_ofNat_of_lt' (by omega)]; omega
      have hEq : endPos = newSize := by omega
      rw [ite_eq_left (by simp only [hLt, ↓reduceIte]; decide)]
      simp only [Wasm.wp_localGet_cons, Wasm.Locals.get, Wasm.wp_localSet_cons, Wasm.Locals.set?,
        Wasm.wp_nil, List.take_zero, List.drop_zero, List.nil_append, List.length_cons, List.length_nil,
        show ¬ (15 < 6) by decide, show 15 < 6 + 16 by decide,
        show ¬ (16 < 6) by decide, show 16 < 6 + 16 by decide, ↓reduceIte,
        List.getElem?_cons_zero, List.getElem?_cons_succ, List.set_cons_zero, List.set_cons_succ,
        show 15 - 6 = 9 by decide, show 16 - 6 = 10 by decide]
      rw [← hEq] at hN; exact hN
    · have hNotLt : ¬ (UInt32.ofNat destSize < UInt32.ofNat endPos) := by
        change ¬ ((UInt32.ofNat destSize).toNat < (UInt32.ofNat endPos).toNat)
        rw [UInt32.toNat_ofNat_of_lt' (by omega), UInt32.toNat_ofNat_of_lt' (by omega)]; omega
      have hEq : destSize = newSize := by omega
      rw [ite_eq_right (by simp only [hNotLt, ↓reduceIte]; decide)]
      simp only [Wasm.wp_nil, List.take_zero, List.drop_zero, List.nil_append]
      rw [← hEq] at hN; exact hN
  refine hNewSzStep _ _ ?_
  simp only [Wasm.wp_const_cons, Wasm.wp_localSet_cons, Wasm.Locals.set?,
    List.length_cons, List.length_nil, show ¬ (18 < 6) by decide, show 18 < 6 + 16 by decide,
    ↓reduceIte, List.set_cons_zero, List.set_cons_succ, show 18 - 6 = 12 by decide]
  refine wp_selectReusable_true
    (loc' := {
      params := [.i32 src, .i32 srcOffW, .i32 dest, .i32 destOffW, .i32 lenW, .i32 exactW],
      locals := [.i32 0, .i32 (UInt32.ofNat srcSize), .i32 (UInt32.ofNat destSize), .i32 (UInt32.ofNat cap),
        .i32 (UInt32.ofNat srcOff), .i32 (UInt32.ofNat dOff),
        .i32 (UInt32.ofNat (saturateNat32 reqLen)),
        .i32 (UInt32.ofNat copyLen), .i32 (UInt32.ofNat (srcSize - srcOff)),
        .i32 (UInt32.ofNat endPos), .i32 (UInt32.ofNat newSize),
        .i32 0, .i32 1, .i32 0, .i32 0, .i32 0],
      values := [] })
    (by rfl) (by rfl) (by rfl) (by rfl)
    (by rw [UInt32.toNat_ofNat_of_lt' (by omega), UInt32.toNat_ofNat_of_lt' hCapU32]; exact hFitCap)
    hInDestHdrDec hFlags hRc ?_
  simp only [Wasm.wp_localGet_cons, Wasm.Locals.get, List.length_cons, List.length_nil,
    show ¬ (18 < 6) by decide, show 18 < 6 + 16 by decide, ↓reduceIte,
    List.getElem?_cons_zero, List.getElem?_cons_succ, show 18 - 6 = 12 by decide]
  apply Wasm.wp_iff_cons rfl; rw [ite_eq_left (by decide)]; rw [Wasm.wp_nil]; dsimp only
  simp only [List.take_zero, List.drop_zero, List.nil_append, Wasm.wp_localGet_cons, Wasm.Locals.get,
    List.length_cons, List.length_nil, show ¬ (18 < 6) by decide, show 18 < 6 + 16 by decide, ↓reduceIte,
    List.getElem?_cons_zero, List.getElem?_cons_succ, show 18 - 6 = 12 by decide]
  apply Wasm.wp_iff_cons rfl; rw [ite_eq_left (by decide)]
  have hBDst20 : ¬ (dest.toNat + (UInt32.ofNat headerAux1Offset).toNat + 4 > bDec3.mem.pages * 65536) := by
    unfold wasmPageBytes headerBytes headerAux1Offset at *; simp; omega
  simp only [Wasm.wp_localGet_cons, Wasm.Locals.get, Wasm.wp_const_cons, Wasm.wp_add_cons,
    UInt32.zero_add, Wasm.wp_store32_cons, ite_eq_right hBDst20,
    List.length_cons, List.length_nil, show 0 < 6 by decide, show 2 < 6 by decide,
    show ¬ (10 < 6) by decide, show 10 < 6 + 16 by decide,
    show ¬ (11 < 6) by decide, show 11 < 6 + 16 by decide,
    show ¬ (13 < 6) by decide, show 13 < 6 + 16 by decide,
    show ¬ (16 < 6) by decide, show 16 < 6 + 16 by decide, ↓reduceIte,
    List.getElem?_cons_zero, List.getElem?_cons_succ,
    show 10 - 6 = 4 by decide, show 11 - 6 = 5 by decide,
    show 13 - 6 = 7 by decide, show 16 - 6 = 10 by decide]
  refine Wasm.wp_call_tw hCopyRun ?_
  rintro _ _ ⟨rfl, rfl⟩
  simp only [Wasm.wp_localGet_cons, Wasm.Locals.get, Wasm.wp_ret_cons,
    List.length_cons, List.length_nil, show 2 < 6 by decide, ↓reduceIte,
    List.getElem?_cons_zero, List.getElem?_cons_succ,
    FunctionBodyPost, hNP, hNR, List.drop_succ_cons, List.drop_zero, List.take_succ_cons,
    List.take_zero, List.nil_append]
  exact ⟨trivial, rfl⟩

/-- `ByteArray.copySlice` (trusted, shared/grow copy — handles BOTH `exact = 0` (clamped doubled
capacity)
and `exact ≠ 0` (`newCap = newSize`), plus arbitrary canonical `Nat`s including `≥ 2^64`):
allocates `(newSize, newCap)`, copies `dest` bytes, copies `src` slice, releases `dest`,
retypes `newAddr`, and returns `newAddr`. -/
theorem copySlice_copy_runs {sm : Fir.Wasm.Module} {n : Wasm.Module}
    {fIdx decIdx oomIdx allocIdx copyIdx relIdx retIdx : Nat} {gf : Wasm.Function}
    {b bDec1 bDec2 bDec3 b1 b2 b3 b4 : Wasm.Store Unit}
    {src srcOffW dest destOffW lenW exactW newAddr flags rc : UInt32}
    {srcSize destSize cap srcOff destOff reqLen : Nat} {tail : List Wasm.Value}
    (hClosed : n.imports = [])
    (hDecCall : FirTalos.callIndex? sm (.declaration ResidentRelease.decrementOnceName) = some decIdx)
    (hOomCall : FirTalos.callIndex? sm (.declaration ResidentAllocator.oomTrapName) = some oomIdx)
    (hAllocCall : FirTalos.callIndex? sm (.declaration ResidentByteArray.allocateName) = some allocIdx)
    (hCopyCall : FirTalos.callIndex? sm (.declaration ResidentByteArray.copyBytesName) = some copyIdx)
    (hRelCall : FirTalos.callIndex? sm (.declaration ResidentByteArray.releaseConsumedName) = some relIdx)
    (hRetCall : FirTalos.callIndex? sm (.declaration ResidentByteArray.retypeObjectName) = some retIdx)
    (hAdapt : FirTalos.function sm copySliceTrusted = .ok gf)
    (hFound : n.funcs[fIdx]? = some gf)
    (hSrcLtMax : srcSize < 0xffffffff) (hDestLtMax : destSize < 0xffffffff)
    (hCapU32 : cap < UInt32.size)
    (hRequiredLeMax : max destSize (min destSize destOff + min (srcSize - srcOff) reqLen) ≤
      ResidentContainerLayout.maxContainerBytes)
    (hInBounds : srcOff ≤ srcSize)
    (hInSrcHdr : src.toNat + headerBytes ≤ b.mem.pages * wasmPageBytes)
    (hInDestHdr : dest.toNat + headerBytes ≤ b.mem.pages * wasmPageBytes)
    (hInDestHdrDec : dest.toNat + headerBytes ≤ bDec3.mem.pages * wasmPageBytes)
    (hSrcSz : b.mem.read32 (src + UInt32.ofNat headerAux1Offset) = UInt32.ofNat srcSize)
    (hDestSz : b.mem.read32 (dest + UInt32.ofNat headerAux1Offset) = UInt32.ofNat destSize)
    (hCap : b.mem.read32 (dest + UInt32.ofNat headerAux2Offset) = UInt32.ofNat cap)
    (hNat1 : CanonicalSatNat b.mem srcOffW srcOff)
    (hNat2 : CanonicalSatNat b.mem destOffW destOff)
    (hNat3 : CanonicalSatNat b.mem lenW reqLen)
    (hDec1 : ((1 : UInt32) &&& srcOffW = 1 ∨ srcOffW = 0) ∧ bDec1 = b ∨
      ((1 : UInt32) &&& srcOffW ≠ 1 ∧ srcOffW ≠ 0 ∧
        Wasm.TerminatesWith {} n decIdx b [.i32 1, .i32 srcOffW] (fun st' vs => st' = bDec1 ∧ vs = [])))
    (hDec2 : ((1 : UInt32) &&& destOffW = 1 ∨ destOffW = 0) ∧ bDec2 = bDec1 ∨
      ((1 : UInt32) &&& destOffW ≠ 1 ∧ destOffW ≠ 0 ∧
        Wasm.TerminatesWith {} n decIdx bDec1 [.i32 1, .i32 destOffW] (fun st' vs => st' = bDec2 ∧ vs = [])))
    (hDec3 : ((1 : UInt32) &&& lenW = 1 ∨ lenW = 0) ∧ bDec3 = bDec2 ∨
      ((1 : UInt32) &&& lenW ≠ 1 ∧ lenW ≠ 0 ∧
        Wasm.TerminatesWith {} n decIdx bDec2 [.i32 1, .i32 lenW] (fun st' vs => st' = bDec3 ∧ vs = [])))
    (hFlags : bDec3.mem.read32 (dest + UInt32.ofNat headerFlagsOffset) = flags)
    (hRc : bDec3.mem.read32 (dest + UInt32.ofNat headerRefCountOffset) = rc)
    (hNoReuse : cap < max destSize (min destSize destOff + min (srcSize - srcOff) reqLen) ∨
      flags ≠ liveFlag ∨ rc ≠ 1)
    (hAllocRun : Wasm.TerminatesWith {} n allocIdx bDec3
      [.i32 (UInt32.ofNat (if exactW = 0
         then ResidentByteArray.sharedGrowthCapacity
           (max destSize (min destSize destOff + min (srcSize - srcOff) reqLen))
         else max destSize (min destSize destOff + min (srcSize - srcOff) reqLen))),
       .i32 (UInt32.ofNat (max destSize (min destSize destOff + min (srcSize - srcOff) reqLen)))]
      (fun st' vs => st' = b1 ∧ vs = [.i32 newAddr]))
    (hCopy1Run : Wasm.TerminatesWith {} n copyIdx b1
      [.i32 (UInt32.ofNat destSize), .i32 (UInt32.ofNat headerBytes + dest),
       .i32 (UInt32.ofNat headerBytes + newAddr)]
      (fun st' vs => st' = b2 ∧ vs = []))
    (hCopy2Run : Wasm.TerminatesWith {} n copyIdx b2
      [.i32 (UInt32.ofNat (min (srcSize - srcOff) reqLen)),
       .i32 (UInt32.ofNat srcOff + (UInt32.ofNat headerBytes + src)),
       .i32 (UInt32.ofNat (min destSize destOff) + (UInt32.ofNat headerBytes + newAddr))]
      (fun st' vs => st' = b3 ∧ vs = []))
    (hRelRun : Wasm.TerminatesWith {} n relIdx b3 [.i32 dest] (fun st' vs => st' = b4 ∧ vs = []))
    (hRetRun : Wasm.TerminatesWith {} n retIdx b4 [.i32 newAddr]
      (fun st' vs => st' = b4 ∧ vs = [.i32 newAddr])) :
    Wasm.TerminatesWith {} n fIdx b
      ([.i32 exactW, .i32 lenW, .i32 destOffW, .i32 dest, .i32 srcOffW, .i32 src] ++ tail)
      (fun b' out => b' = b4 ∧ out = .i32 newAddr :: tail) := by
  have hSig := FirTalos.Correctness.function_preserves_signature hAdapt
  have hNP : gf.numParams = 6 := by simp [Wasm.Function.numParams, hSig.1, copySliceTrusted, copySliceFunctionFor]
  have hNR : gf.results.length = 1 := by simp [hSig.2.2, copySliceTrusted, copySliceFunctionFor]
  have hLoc : gf.locals = List.replicate 16 .i32 := by
    simp [hSig.2.1, copySliceTrusted, copySliceFunctionFor, FirTalos.abiKind, FirTalos.valueType, AbiKind.valueType]
  refine terminatesWith_of_wp_closed hClosed hFound ?_
  rw [copySliceTrusted_body hDecCall hOomCall hAllocCall hCopyCall hRelCall hRetCall hAdapt]
  have hInitEq : gf.toLocals (([Wasm.Value.i32 exactW, Wasm.Value.i32 lenW, Wasm.Value.i32 destOffW,
      Wasm.Value.i32 dest, Wasm.Value.i32 srcOffW, Wasm.Value.i32 src] ++ tail).take gf.numParams).reverse =
      { params := [.i32 src, .i32 srcOffW, .i32 dest, .i32 destOffW, .i32 lenW, .i32 exactW],
        locals := [.i32 0, .i32 0, .i32 0, .i32 0, .i32 0, .i32 0, .i32 0, .i32 0,
                   .i32 0, .i32 0, .i32 0, .i32 0, .i32 0, .i32 0, .i32 0, .i32 0],
        values := [] } := by
    simp [Wasm.Function.toLocals, hNP, hLoc, Wasm.ValueType.zero]
  rw [hInitEq]
  simp only [List.append_assoc]
  refine wp_copySlice_prefix hInSrcHdr hInDestHdr hSrcSz hDestSz hCap hNat1 hNat2 hNat3 hDec1 hDec2 hDec3 ?_
  have hU : UInt32.size = 4294967296 := rfl
  have hSatSrc : saturateNat32 srcOff = srcOff := by unfold saturateNat32; omega
  set copyLen := min (srcSize - srcOff) reqLen
  set dOff := min destSize destOff
  set endPos := dOff + copyLen
  set newSize := max destSize endPos
  set newCap := if exactW = 0 then ResidentByteArray.sharedGrowthCapacity newSize else newSize
  have hNewSizeLeMax : newSize ≤ ResidentContainerLayout.maxContainerBytes := by
    change max destSize (min destSize destOff + min (srcSize - srcOff) reqLen) ≤
      ResidentContainerLayout.maxContainerBytes at hRequiredLeMax
    exact hRequiredLeMax
  have hNewCapU32 : (if exactW = 0 then 2 * newSize else newSize) < UInt32.size := by
    have hDouble := FirTalos.Binary.ByteArrayTail.doubledRequired_lt_u32 newSize hNewSizeLeMax
    have hMaxU32 : ResidentContainerLayout.maxContainerBytes < UInt32.size := by
      unfold ResidentContainerLayout.maxContainerBytes; decide
    by_cases hEx : exactW = 0
    · simpa [hEx] using hDouble
    · have hSize : newSize < UInt32.size := by omega
      simpa [hEx] using hSize
  have hNewSizeU32 : newSize < UInt32.size := by
    have hMax : ResidentContainerLayout.maxContainerBytes < UInt32.size := by
      unfold ResidentContainerLayout.maxContainerBytes; decide
    omega
  have hNotOob : ¬ (UInt32.ofNat srcSize < UInt32.ofNat srcOff) := by
    change ¬ ((UInt32.ofNat srcSize).toNat < (UInt32.ofNat srcOff).toNat)
    rw [UInt32.toNat_ofNat_of_lt' (by omega), UInt32.toNat_ofNat_of_lt' (by omega)]; omega
  have hAvail : UInt32.ofNat srcSize - UInt32.ofNat srcOff = UInt32.ofNat (srcSize - srcOff) := by
    apply UInt32.toNat_inj.mp
    rw [UInt32.toNat_sub, UInt32.toNat_ofNat_of_lt' (by omega), UInt32.toNat_ofNat_of_lt' (by omega),
      UInt32.toNat_ofNat_of_lt' (by omega)]; omega
  rw [hSatSrc]
  simp only [List.cons_append, Wasm.wp_localGet_cons, Wasm.Locals.get, Wasm.wp_ltU_cons,
    List.length_cons, List.length_nil,
    show ¬ (7 < 6) by decide, show 7 < 6 + 16 by decide,
    show ¬ (10 < 6) by decide, show 10 < 6 + 16 by decide, ↓reduceIte,
    List.getElem?_cons_zero, List.getElem?_cons_succ,
    show 7 - 6 = 1 by decide, show 10 - 6 = 4 by decide]
  apply Wasm.wp_iff_cons rfl; rw [ite_eq_right (by simp only [hNotOob, ↓reduceIte]; decide)]; rw [Wasm.wp_nil]; dsimp only
  simp only [List.take_zero, List.drop_zero, List.nil_append]
  have hCopyLenSet : ∀ (Q' : Wasm.Assertion Unit) (r' : Wasm.Program),
      Wasm.wp n r' Q' bDec3
        { params := [.i32 src, .i32 srcOffW, .i32 dest, .i32 destOffW, .i32 lenW, .i32 exactW],
          locals := [.i32 0, .i32 (UInt32.ofNat srcSize), .i32 (UInt32.ofNat destSize), .i32 (UInt32.ofNat cap),
            .i32 (UInt32.ofNat srcOff), .i32 (UInt32.ofNat (saturateNat32 destOff)),
            .i32 (UInt32.ofNat (saturateNat32 reqLen)),
            .i32 (UInt32.ofNat copyLen), .i32 (UInt32.ofNat (srcSize - srcOff)),
            .i32 0, .i32 0, .i32 0, .i32 0, .i32 0, .i32 0, .i32 0],
          values := [] } {} →
      Wasm.wp n
        ([.localGet 7, .localGet 10, .sub, .localSet 14,
          .localGet 14, .localGet 12, .ltU,
          .iff 0 0 [.localGet 14, .localSet 13] [.localGet 12, .localSet 13]] ++ r')
        Q' bDec3
        { params := [.i32 src, .i32 srcOffW, .i32 dest, .i32 destOffW, .i32 lenW, .i32 exactW],
          locals := [.i32 0, .i32 (UInt32.ofNat srcSize), .i32 (UInt32.ofNat destSize), .i32 (UInt32.ofNat cap),
            .i32 (UInt32.ofNat srcOff), .i32 (UInt32.ofNat (saturateNat32 destOff)),
            .i32 (UInt32.ofNat (saturateNat32 reqLen)),
            .i32 0, .i32 0,
            .i32 0, .i32 0, .i32 0, .i32 0, .i32 0, .i32 0, .i32 0],
          values := [] } {} := by
    intro Q' r' hN
    simp only [List.cons_append, Wasm.wp_localGet_cons, Wasm.Locals.get, Wasm.wp_sub_cons, hAvail,
      Wasm.wp_localSet_cons, Wasm.Locals.set?, Wasm.wp_ltU_cons,
      List.length_cons, List.length_nil,
      show ¬ (7 < 6) by decide, show 7 < 6 + 16 by decide,
      show ¬ (10 < 6) by decide, show 10 < 6 + 16 by decide,
      show ¬ (12 < 6) by decide, show 12 < 6 + 16 by decide,
      show ¬ (14 < 6) by decide, show 14 < 6 + 16 by decide, ↓reduceIte,
      List.getElem?_cons_zero, List.getElem?_cons_succ, List.set_cons_zero, List.set_cons_succ,
      show 7 - 6 = 1 by decide, show 10 - 6 = 4 by decide,
      show 12 - 6 = 6 by decide, show 14 - 6 = 8 by decide]
    apply Wasm.wp_iff_cons rfl
    by_cases hAvLt : srcSize - srcOff < saturateNat32 reqLen
    · have hLt : UInt32.ofNat (srcSize - srcOff) < UInt32.ofNat (saturateNat32 reqLen) := by
        change (UInt32.ofNat (srcSize - srcOff)).toNat < (UInt32.ofNat (saturateNat32 reqLen)).toNat
        unfold saturateNat32 at hAvLt ⊢
        rw [UInt32.toNat_ofNat_of_lt' (by omega), UInt32.toNat_ofNat_of_lt' (by omega)]; omega
      have hEq : srcSize - srcOff = copyLen := by unfold saturateNat32 at hAvLt; omega
      rw [ite_eq_left (by simp only [hLt, ↓reduceIte]; decide)]
      simp only [Wasm.wp_localGet_cons, Wasm.Locals.get, Wasm.wp_localSet_cons, Wasm.Locals.set?,
        Wasm.wp_nil, List.take_zero, List.drop_zero, List.nil_append, List.length_cons, List.length_nil,
        show ¬ (13 < 6) by decide, show 13 < 6 + 16 by decide,
        show ¬ (14 < 6) by decide, show 14 < 6 + 16 by decide, ↓reduceIte,
        List.getElem?_cons_zero, List.getElem?_cons_succ, List.set_cons_zero, List.set_cons_succ,
        show 13 - 6 = 7 by decide, show 14 - 6 = 8 by decide]
      rw [← hEq] at hN; exact hN
    · have hNotLt : ¬ (UInt32.ofNat (srcSize - srcOff) < UInt32.ofNat (saturateNat32 reqLen)) := by
        change ¬ ((UInt32.ofNat (srcSize - srcOff)).toNat < (UInt32.ofNat (saturateNat32 reqLen)).toNat)
        unfold saturateNat32 at hAvLt ⊢
        rw [UInt32.toNat_ofNat_of_lt' (by omega), UInt32.toNat_ofNat_of_lt' (by omega)]; omega
      have hEq : saturateNat32 reqLen = copyLen := by unfold saturateNat32 at hAvLt ⊢; omega
      rw [ite_eq_right (by simp only [hNotLt, ↓reduceIte]; decide)]
      simp only [Wasm.wp_localGet_cons, Wasm.Locals.get, Wasm.wp_localSet_cons, Wasm.Locals.set?,
        Wasm.wp_nil, List.take_zero, List.drop_zero, List.nil_append, List.length_cons, List.length_nil,
        show ¬ (12 < 6) by decide, show 12 < 6 + 16 by decide,
        show ¬ (13 < 6) by decide, show 13 < 6 + 16 by decide, ↓reduceIte,
        List.getElem?_cons_zero, List.getElem?_cons_succ, List.set_cons_zero, List.set_cons_succ,
        show 12 - 6 = 6 by decide, show 13 - 6 = 7 by decide]
      rw [← hEq] at hN; exact hN
  refine hCopyLenSet _ _ ?_
  have hDOffStep : ∀ (Q' : Wasm.Assertion Unit) (r' : Wasm.Program),
      Wasm.wp n r' Q' bDec3
        { params := [.i32 src, .i32 srcOffW, .i32 dest, .i32 destOffW, .i32 lenW, .i32 exactW],
          locals := [.i32 0, .i32 (UInt32.ofNat srcSize), .i32 (UInt32.ofNat destSize), .i32 (UInt32.ofNat cap),
            .i32 (UInt32.ofNat srcOff), .i32 (UInt32.ofNat dOff),
            .i32 (UInt32.ofNat (saturateNat32 reqLen)),
            .i32 (UInt32.ofNat copyLen), .i32 (UInt32.ofNat (srcSize - srcOff)),
            .i32 0, .i32 0, .i32 0, .i32 0, .i32 0, .i32 0, .i32 0],
          values := [] } {} →
      Wasm.wp n
        ([.localGet 8, .localGet 11, .ltU, .iff 0 0 [.localGet 8, .localSet 11] []] ++ r')
        Q' bDec3
        { params := [.i32 src, .i32 srcOffW, .i32 dest, .i32 destOffW, .i32 lenW, .i32 exactW],
          locals := [.i32 0, .i32 (UInt32.ofNat srcSize), .i32 (UInt32.ofNat destSize), .i32 (UInt32.ofNat cap),
            .i32 (UInt32.ofNat srcOff), .i32 (UInt32.ofNat (saturateNat32 destOff)),
            .i32 (UInt32.ofNat (saturateNat32 reqLen)),
            .i32 (UInt32.ofNat copyLen), .i32 (UInt32.ofNat (srcSize - srcOff)),
            .i32 0, .i32 0, .i32 0, .i32 0, .i32 0, .i32 0, .i32 0],
          values := [] } {} := by
    intro Q' r' hN
    simp only [List.cons_append, Wasm.wp_localGet_cons, Wasm.Locals.get, Wasm.wp_ltU_cons,
      List.length_cons, List.length_nil,
      show ¬ (8 < 6) by decide, show 8 < 6 + 16 by decide,
      show ¬ (11 < 6) by decide, show 11 < 6 + 16 by decide, ↓reduceIte,
      List.getElem?_cons_zero, List.getElem?_cons_succ,
      show 8 - 6 = 2 by decide, show 11 - 6 = 5 by decide]
    apply Wasm.wp_iff_cons rfl
    by_cases hDLt : destSize < saturateNat32 destOff
    · have hLt : UInt32.ofNat destSize < UInt32.ofNat (saturateNat32 destOff) := by
        change (UInt32.ofNat destSize).toNat < (UInt32.ofNat (saturateNat32 destOff)).toNat
        unfold saturateNat32 at hDLt ⊢
        rw [UInt32.toNat_ofNat_of_lt' (by omega), UInt32.toNat_ofNat_of_lt' (by omega)]; omega
      have hEq : destSize = dOff := by unfold saturateNat32 at hDLt; omega
      rw [ite_eq_left (by simp only [hLt, ↓reduceIte]; decide)]
      simp only [Wasm.wp_localGet_cons, Wasm.Locals.get, Wasm.wp_localSet_cons, Wasm.Locals.set?,
        Wasm.wp_nil, List.take_zero, List.drop_zero, List.nil_append, List.length_cons, List.length_nil,
        show ¬ (8 < 6) by decide, show 8 < 6 + 16 by decide,
        show ¬ (11 < 6) by decide, show 11 < 6 + 16 by decide, ↓reduceIte,
        List.getElem?_cons_zero, List.getElem?_cons_succ, List.set_cons_zero, List.set_cons_succ,
        show 8 - 6 = 2 by decide, show 11 - 6 = 5 by decide]
      rw [← hEq] at hN; exact hN
    · have hNotLt : ¬ (UInt32.ofNat destSize < UInt32.ofNat (saturateNat32 destOff)) := by
        change ¬ ((UInt32.ofNat destSize).toNat < (UInt32.ofNat (saturateNat32 destOff)).toNat)
        unfold saturateNat32 at hDLt ⊢
        rw [UInt32.toNat_ofNat_of_lt' (by omega), UInt32.toNat_ofNat_of_lt' (by omega)]; omega
      have hEq : saturateNat32 destOff = dOff := by unfold saturateNat32 at hDLt ⊢; omega
      rw [ite_eq_right (by simp only [hNotLt, ↓reduceIte]; decide)]
      simp only [Wasm.wp_nil, List.take_zero, List.drop_zero, List.nil_append]
      rw [← hEq] at hN; exact hN
  refine hDOffStep _ _ ?_
  have hAddEnd : UInt32.ofNat copyLen + UInt32.ofNat dOff = UInt32.ofNat endPos := by
    apply UInt32.toNat_inj.mp
    rw [UInt32.toNat_add, UInt32.toNat_ofNat_of_lt' (by omega), UInt32.toNat_ofNat_of_lt' (by omega),
      UInt32.toNat_ofNat_of_lt' (by omega), Nat.mod_eq_of_lt (by omega)]; omega
  have hNoOvEnd : ¬ (UInt32.ofNat endPos < UInt32.ofNat dOff) := by
    change ¬ ((UInt32.ofNat endPos).toNat < (UInt32.ofNat dOff).toNat)
    rw [UInt32.toNat_ofNat_of_lt' (by omega), UInt32.toNat_ofNat_of_lt' (by omega)]; omega
  simp only [Wasm.wp_localGet_cons, Wasm.Locals.get, Wasm.wp_add_cons, hAddEnd,
    Wasm.wp_localSet_cons, Wasm.Locals.set?, Wasm.wp_ltU_cons,
    List.length_cons, List.length_nil,
    show ¬ (11 < 6) by decide, show 11 < 6 + 16 by decide,
    show ¬ (13 < 6) by decide, show 13 < 6 + 16 by decide,
    show ¬ (15 < 6) by decide, show 15 < 6 + 16 by decide, ↓reduceIte,
    List.getElem?_cons_zero, List.getElem?_cons_succ, List.set_cons_zero, List.set_cons_succ,
    show 11 - 6 = 5 by decide, show 13 - 6 = 7 by decide, show 15 - 6 = 9 by decide]
  apply Wasm.wp_iff_cons rfl; rw [ite_eq_right (by simp only [hNoOvEnd, ↓reduceIte]; decide)]; rw [Wasm.wp_nil]; dsimp only
  simp only [List.take_zero, List.drop_zero, List.nil_append, Wasm.wp_localGet_cons, Wasm.Locals.get,
    Wasm.wp_localSet_cons, Wasm.Locals.set?, Wasm.wp_ltU_cons, List.length_cons, List.length_nil,
    show ¬ (8 < 6) by decide, show 8 < 6 + 16 by decide,
    show ¬ (15 < 6) by decide, show 15 < 6 + 16 by decide,
    show ¬ (16 < 6) by decide, show 16 < 6 + 16 by decide, ↓reduceIte,
    List.getElem?_cons_zero, List.getElem?_cons_succ, List.set_cons_zero, List.set_cons_succ,
    show 8 - 6 = 2 by decide, show 15 - 6 = 9 by decide, show 16 - 6 = 10 by decide]
  have hNewSzStep : ∀ (Q' : Wasm.Assertion Unit) (r' : Wasm.Program),
      Wasm.wp n r' Q' bDec3
        { params := [.i32 src, .i32 srcOffW, .i32 dest, .i32 destOffW, .i32 lenW, .i32 exactW],
          locals := [.i32 0, .i32 (UInt32.ofNat srcSize), .i32 (UInt32.ofNat destSize), .i32 (UInt32.ofNat cap),
            .i32 (UInt32.ofNat srcOff), .i32 (UInt32.ofNat dOff),
            .i32 (UInt32.ofNat (saturateNat32 reqLen)),
            .i32 (UInt32.ofNat copyLen), .i32 (UInt32.ofNat (srcSize - srcOff)),
            .i32 (UInt32.ofNat endPos), .i32 (UInt32.ofNat newSize),
            .i32 0, .i32 0, .i32 0, .i32 0, .i32 0],
          values := [] } {} →
      Wasm.wp n (.iff 0 0 [.localGet 15, .localSet 16] [] :: r') Q' bDec3
        { params := [.i32 src, .i32 srcOffW, .i32 dest, .i32 destOffW, .i32 lenW, .i32 exactW],
          locals := [.i32 0, .i32 (UInt32.ofNat srcSize), .i32 (UInt32.ofNat destSize), .i32 (UInt32.ofNat cap),
            .i32 (UInt32.ofNat srcOff), .i32 (UInt32.ofNat dOff),
            .i32 (UInt32.ofNat (saturateNat32 reqLen)),
            .i32 (UInt32.ofNat copyLen), .i32 (UInt32.ofNat (srcSize - srcOff)),
            .i32 (UInt32.ofNat endPos), .i32 (UInt32.ofNat destSize),
            .i32 0, .i32 0, .i32 0, .i32 0, .i32 0],
          values := [.i32 (if UInt32.ofNat destSize < UInt32.ofNat endPos then 1 else 0)] } {} := by
    intro Q' r' hN
    apply Wasm.wp_iff_cons rfl
    by_cases hGrow : destSize < endPos
    · have hLt : UInt32.ofNat destSize < UInt32.ofNat endPos := by
        change (UInt32.ofNat destSize).toNat < (UInt32.ofNat endPos).toNat
        rw [UInt32.toNat_ofNat_of_lt' (by omega), UInt32.toNat_ofNat_of_lt' (by omega)]; omega
      have hEq : endPos = newSize := by omega
      rw [ite_eq_left (by simp only [hLt, ↓reduceIte]; decide)]
      simp only [Wasm.wp_localGet_cons, Wasm.Locals.get, Wasm.wp_localSet_cons, Wasm.Locals.set?,
        Wasm.wp_nil, List.take_zero, List.drop_zero, List.nil_append, List.length_cons, List.length_nil,
        show ¬ (15 < 6) by decide, show 15 < 6 + 16 by decide,
        show ¬ (16 < 6) by decide, show 16 < 6 + 16 by decide, ↓reduceIte,
        List.getElem?_cons_zero, List.getElem?_cons_succ, List.set_cons_zero, List.set_cons_succ,
        show 15 - 6 = 9 by decide, show 16 - 6 = 10 by decide]
      rw [← hEq] at hN; exact hN
    · have hNotLt : ¬ (UInt32.ofNat destSize < UInt32.ofNat endPos) := by
        change ¬ ((UInt32.ofNat destSize).toNat < (UInt32.ofNat endPos).toNat)
        rw [UInt32.toNat_ofNat_of_lt' (by omega), UInt32.toNat_ofNat_of_lt' (by omega)]; omega
      have hEq : destSize = newSize := by omega
      rw [ite_eq_right (by simp only [hNotLt, ↓reduceIte]; decide)]
      simp only [Wasm.wp_nil, List.take_zero, List.drop_zero, List.nil_append]
      rw [← hEq] at hN; exact hN
  refine hNewSzStep _ _ ?_
  simp only [Wasm.wp_const_cons, Wasm.wp_localSet_cons, Wasm.Locals.set?,
    List.length_cons, List.length_nil, show ¬ (18 < 6) by decide, show 18 < 6 + 16 by decide,
    ↓reduceIte, List.set_cons_zero, List.set_cons_succ, show 18 - 6 = 12 by decide]
  refine wp_selectReusable_false (by rfl) (by rfl) (by rfl) hInDestHdrDec hFlags hRc
    (by rw [UInt32.toNat_ofNat_of_lt' hCapU32, UInt32.toNat_ofNat_of_lt' hNewSizeU32]; exact hNoReuse) ?_
  simp only [Wasm.wp_localGet_cons, Wasm.Locals.get, List.length_cons, List.length_nil,
    show ¬ (18 < 6) by decide, show 18 < 6 + 16 by decide, ↓reduceIte,
    List.getElem?_cons_zero, List.getElem?_cons_succ, show 18 - 6 = 12 by decide]
  apply Wasm.wp_iff_cons rfl; rw [ite_eq_right (by decide)]
  -- Compute `newCap` (2 * newSize if exactW = 0, else newSize)
  have hNewCapStep : ∀ (Q' : Wasm.Assertion Unit) (r' : Wasm.Program),
      Wasm.wp n r' Q' bDec3
        { params := [.i32 src, .i32 srcOffW, .i32 dest, .i32 destOffW, .i32 lenW, .i32 exactW],
          locals := [.i32 0, .i32 (UInt32.ofNat srcSize), .i32 (UInt32.ofNat destSize), .i32 (UInt32.ofNat cap),
            .i32 (UInt32.ofNat srcOff), .i32 (UInt32.ofNat dOff),
            .i32 (UInt32.ofNat (saturateNat32 reqLen)),
            .i32 (UInt32.ofNat copyLen), .i32 (UInt32.ofNat (srcSize - srcOff)),
            .i32 (UInt32.ofNat endPos), .i32 (UInt32.ofNat newSize),
            .i32 (UInt32.ofNat newCap), .i32 0, .i32 0, .i32 0, .i32 0],
          values := [] } {} →
      Wasm.wp n
        ([.const (UInt32.ofNat ResidentContainerLayout.maxContainerBytes),
          .localGet 16, .ltU, .iff 0 0 [.call oomIdx] [],
          .localGet 5, .const 0, .eq,
          .iff 0 0 (adaptedSelectDoubledCapacity copySliceTrusted oomIdx)
            [.localGet 16, .localSet 17]] ++ r')
        Q' bDec3
        { params := [.i32 src, .i32 srcOffW, .i32 dest, .i32 destOffW, .i32 lenW, .i32 exactW],
          locals := [.i32 0, .i32 (UInt32.ofNat srcSize), .i32 (UInt32.ofNat destSize), .i32 (UInt32.ofNat cap),
            .i32 (UInt32.ofNat srcOff), .i32 (UInt32.ofNat dOff),
            .i32 (UInt32.ofNat (saturateNat32 reqLen)),
            .i32 (UInt32.ofNat copyLen), .i32 (UInt32.ofNat (srcSize - srcOff)),
            .i32 (UInt32.ofNat endPos), .i32 (UInt32.ofNat newSize),
            .i32 0, .i32 0, .i32 0, .i32 0, .i32 0],
          values := [] } {} := by
    intro Q' r' hN
    have hNoReqOom : ¬ (UInt32.ofNat ResidentContainerLayout.maxContainerBytes <
        UInt32.ofNat newSize) := by
      change ¬ (UInt32.ofNat ResidentContainerLayout.maxContainerBytes).toNat <
        (UInt32.ofNat newSize).toNat
      rw [UInt32.toNat_ofNat_of_lt' (by unfold ResidentContainerLayout.maxContainerBytes; decide),
        UInt32.toNat_ofNat_of_lt' hNewSizeU32]
      omega
    simp only [Wasm.wp_const_cons, Wasm.wp_localGet_cons, Wasm.Locals.get,
      Wasm.wp_ltU_cons, List.length_cons, List.length_nil,
      List.cons_append,
      show ¬ (16 < 6) by decide, show 16 < 6 + 16 by decide,
      ↓reduceIte, List.getElem?_cons_zero, List.getElem?_cons_succ,
      show 16 - 6 = 10 by decide]
    apply Wasm.wp_iff_cons rfl
    rw [ite_eq_right (by simp only [hNoReqOom, ↓reduceIte]; decide)]
    rw [Wasm.wp_nil]; dsimp only
    wp_run
    apply Wasm.wp_iff_cons rfl
    by_cases hEx : exactW = 0
    · have hNC : newCap = ResidentByteArray.sharedGrowthCapacity newSize := by
        simp [newCap, hEx]
      have hDblU32 : 2 * newSize < UInt32.size := by
        simpa [hEx] using hNewCapU32
      have hDbl : UInt32.ofNat newSize + UInt32.ofNat newSize = UInt32.ofNat (2 * newSize) := by
        apply UInt32.toNat_inj.mp
        rw [UInt32.toNat_add, UInt32.toNat_ofNat_of_lt' hNewSizeU32,
          UInt32.toNat_ofNat_of_lt' hDblU32, Nat.mod_eq_of_lt (by omega)]; omega
      rw [hEx, ite_eq_left (by decide)]
      rw [adaptedSelectDoubledCapacity_copySlice]
      simp only [Wasm.wp_const_cons, Wasm.wp_localGet_cons, Wasm.Locals.get,
        Wasm.wp_ltU_cons, List.length_cons, List.length_nil,
        List.cons_append,
        show ¬ (16 < 6) by decide, show 16 < 6 + 16 by decide,
        ↓reduceIte, List.getElem?_cons_zero, List.getElem?_cons_succ,
        show 16 - 6 = 10 by decide]
      apply Wasm.wp_iff_cons rfl
      rw [ite_eq_right (by simp only [hNoReqOom, ↓reduceIte]; decide)]
      rw [Wasm.wp_nil]; dsimp only
      wp_run [hDbl]
      apply Wasm.wp_iff_cons rfl
      by_cases hClamp : ResidentContainerLayout.maxContainerBytes < 2 * newSize
      · have hClamp32 : UInt32.ofNat ResidentContainerLayout.maxContainerBytes <
            UInt32.ofNat (2 * newSize) := by
          change (UInt32.ofNat ResidentContainerLayout.maxContainerBytes).toNat <
            (UInt32.ofNat (2 * newSize)).toNat
          rw [UInt32.toNat_ofNat_of_lt' (by unfold ResidentContainerLayout.maxContainerBytes; decide),
            UInt32.toNat_ofNat_of_lt' hDblU32]
          exact hClamp
        have hClamp32Sum : UInt32.ofNat ResidentContainerLayout.maxContainerBytes <
            UInt32.ofNat newSize + UInt32.ofNat newSize := by
          rw [hDbl]
          exact hClamp32
        have hGrowthEq : ResidentByteArray.sharedGrowthCapacity newSize =
            ResidentContainerLayout.maxContainerBytes :=
          FirTalos.Binary.ByteArrayTail.sharedGrowthCapacity_eq_max newSize hClamp
        rw [ite_eq_left (by simp only [hClamp32Sum, ↓reduceIte]; decide)]
        rw [hEx, hNC, hGrowthEq] at hN
        simp only [Wasm.wp_const_cons, Wasm.wp_localSet_cons, Wasm.Locals.set?,
          List.cons_append,
          List.nil_append,
          List.length_cons, List.length_nil, show ¬ (17 < 6) by decide,
          show 17 < 6 + 16 by decide, ↓reduceIte, List.set_cons_zero,
          List.set_cons_succ, show 17 - 6 = 11 by decide]
        simp only [Wasm.wp_nil, List.nil_append]
        exact hN
      · have hNoClamp32 : ¬ (UInt32.ofNat ResidentContainerLayout.maxContainerBytes <
            UInt32.ofNat (2 * newSize)) := by
          change ¬ (UInt32.ofNat ResidentContainerLayout.maxContainerBytes).toNat <
            (UInt32.ofNat (2 * newSize)).toNat
          rw [UInt32.toNat_ofNat_of_lt' (by unfold ResidentContainerLayout.maxContainerBytes; decide),
            UInt32.toNat_ofNat_of_lt' hDblU32]
          omega
        have hNoClamp32Sum : ¬ (UInt32.ofNat ResidentContainerLayout.maxContainerBytes <
            UInt32.ofNat newSize + UInt32.ofNat newSize) := by
          rw [hDbl]
          exact hNoClamp32
        have hGrowthEq : ResidentByteArray.sharedGrowthCapacity newSize = 2 * newSize :=
          FirTalos.Binary.ByteArrayTail.sharedGrowthCapacity_eq_double newSize (by omega)
        rw [ite_eq_right (by simp only [hNoClamp32Sum, ↓reduceIte]; decide)]
        rw [hEx, hNC, hGrowthEq] at hN
        rw [← hDbl] at hN
        simp only [Wasm.wp_nil, List.nil_append]
        exact hN
    · have hNC : newCap = newSize := by simp [newCap, hEx]
      rw [ite_eq_right (by simp only [hEx, ↓reduceIte]; decide)]
      simp only [Wasm.wp_localGet_cons, Wasm.Locals.get, Wasm.wp_localSet_cons,
        Wasm.Locals.set?, List.cons_append, List.length_cons, List.length_nil,
        show ¬ (16 < 6) by decide, show 16 < 6 + 16 by decide,
        show ¬ (17 < 6) by decide, show 17 < 6 + 16 by decide,
        ↓reduceIte, List.getElem?_cons_zero, List.getElem?_cons_succ,
        List.set_cons_zero, List.set_cons_succ,
        show 16 - 6 = 10 by decide, show 17 - 6 = 11 by decide]
      rw [hNC] at hN
      simp only [Wasm.wp_nil, List.nil_append]
      exact hN
  refine hNewCapStep _ _ ?_
  have hNewCapLt : newCap < UInt32.size := by
    by_cases hEx : exactW = 0
    · have hCapMax := FirTalos.Binary.ByteArrayTail.sharedGrowthCapacity_le_max newSize
      have hMax : ResidentContainerLayout.maxContainerBytes < UInt32.size := by
        unfold ResidentContainerLayout.maxContainerBytes
        decide
      simpa [newCap, hEx] using lt_of_le_of_lt hCapMax hMax
    · simpa [newCap, hEx] using hNewSizeU32
  have hNoOvCap : ¬ (UInt32.ofNat newCap < UInt32.ofNat newSize) := by
    change ¬ ((UInt32.ofNat newCap).toNat < (UInt32.ofNat newSize).toNat)
    rw [UInt32.toNat_ofNat_of_lt' hNewCapLt, UInt32.toNat_ofNat_of_lt' hNewSizeU32]
    exact not_lt_of_ge (by
      by_cases hEx : exactW = 0
      · simp only [newCap, hEx, ↓reduceIte]
        exact FirTalos.Binary.ByteArrayTail.sharedGrowthCapacity_ge_required newSize hNewSizeLeMax
      · simp only [newCap, hEx, ↓reduceIte]
        exact Nat.le_refl newSize)
  simp only [Wasm.wp_localGet_cons, Wasm.Locals.get, Wasm.wp_ltU_cons,
    List.cons_append,
    List.length_cons, List.length_nil,
    show ¬ (16 < 6) by decide, show 16 < 6 + 16 by decide,
    show ¬ (17 < 6) by decide, show 17 < 6 + 16 by decide, ↓reduceIte,
    List.getElem?_cons_zero, List.getElem?_cons_succ,
    show 16 - 6 = 10 by decide, show 17 - 6 = 11 by decide]
  simp only [Wasm.wp_nil, List.take_zero, List.drop_zero, List.nil_append, List.length_cons, List.length_nil,
    show ¬ (18 < 6) by decide, show 18 < 6 + 16 by decide, ↓reduceIte,
    List.getElem?_cons_zero, List.getElem?_cons_succ, show 18 - 6 = 12 by decide]
  apply Wasm.wp_iff_cons rfl; rw [ite_eq_right (by decide)]
  simp only [Wasm.wp_localGet_cons, Wasm.Locals.get, List.length_cons, List.length_nil,
    show ¬ (16 < 6) by decide, show 16 < 6 + 16 by decide,
    show ¬ (17 < 6) by decide, show 17 < 6 + 16 by decide, ↓reduceIte,
    List.getElem?_cons_zero, List.getElem?_cons_succ,
    show 16 - 6 = 10 by decide, show 17 - 6 = 11 by decide]
  refine Wasm.wp_call_tw hAllocRun ?_
  rintro _ _ ⟨rfl, rfl⟩
  simp only [Wasm.wp_localSet_cons, Wasm.Locals.set?, Wasm.wp_localGet_cons, Wasm.Locals.get,
    Wasm.wp_const_cons, Wasm.wp_add_cons, List.length_cons, List.length_nil,
    show 2 < 6 by decide, show ¬ (6 < 6) by decide, show 6 < 6 + 16 by decide,
    show ¬ (8 < 6) by decide, show 8 < 6 + 16 by decide, ↓reduceIte,
    List.getElem?_cons_zero, List.getElem?_cons_succ, List.set_cons_zero,
    Nat.sub_self, show 8 - 6 = 2 by decide]
  refine Wasm.wp_call_tw hCopy1Run ?_
  rintro _ _ ⟨rfl, rfl⟩
  simp only [Wasm.wp_localGet_cons, Wasm.Locals.get, Wasm.wp_const_cons, Wasm.wp_add_cons,
    List.length_cons, List.length_nil, show 0 < 6 by decide,
    show ¬ (6 < 6) by decide, show 6 < 6 + 16 by decide,
    show ¬ (10 < 6) by decide, show 10 < 6 + 16 by decide,
    show ¬ (11 < 6) by decide, show 11 < 6 + 16 by decide,
    show ¬ (13 < 6) by decide, show 13 < 6 + 16 by decide, ↓reduceIte,
    List.getElem?_cons_zero, List.getElem?_cons_succ, Nat.sub_self,
    show 10 - 6 = 4 by decide, show 11 - 6 = 5 by decide, show 13 - 6 = 7 by decide]
  refine Wasm.wp_call_tw hCopy2Run ?_
  rintro _ _ ⟨rfl, rfl⟩
  simp only [Wasm.wp_localGet_cons, Wasm.Locals.get, List.length_cons, List.length_nil,
    show 2 < 6 by decide, ↓reduceIte, List.getElem?_cons_zero, List.getElem?_cons_succ]
  refine Wasm.wp_call_tw hRelRun ?_
  rintro _ _ ⟨rfl, rfl⟩
  simp only [Wasm.wp_localGet_cons, Wasm.Locals.get, List.length_cons, List.length_nil,
    show ¬ (6 < 6) by decide, show 6 < 6 + 16 by decide, ↓reduceIte,
    List.getElem?_cons_zero, Nat.sub_self]
  refine Wasm.wp_call_tw hRetRun ?_
  rintro _ _ ⟨rfl, rfl⟩
  simp only [Wasm.wp_ret_cons, FunctionBodyPost, hNP, hNR, List.drop_succ_cons, List.drop_zero,
    List.take_succ_cons, List.take_zero, List.nil_append]
  exact ⟨trivial, rfl⟩

/-- `ByteArray.copySlice` reaches the marked OOM trap when its U32-representable
computed new size exceeds the shared container cap. `hCapLeMax` gives the real
allocator invariant, so the capacity check also proves that reuse is unavailable. -/
theorem copySlice_oom_required_runs {sm : Fir.Wasm.Module} {n : Wasm.Module}
    {g fIdx decIdx oomIdx allocIdx copyIdx relIdx retIdx : Nat} {gf gOom : Wasm.Function}
    {b bDec1 bDec2 bDec3 : Wasm.Store Unit}
    {src srcOffW dest destOffW lenW exactW : UInt32}
    {srcSize destSize cap srcOff destOff reqLen : Nat} {flags rc : UInt32} {tail : List Wasm.Value}
    (hClosed : n.imports = [])
    (hDecCall : FirTalos.callIndex? sm (.declaration ResidentRelease.decrementOnceName) = some decIdx)
    (hOomCall : FirTalos.callIndex? sm (.declaration ResidentAllocator.oomTrapName) = some oomIdx)
    (hAllocCall : FirTalos.callIndex? sm (.declaration ResidentByteArray.allocateName) = some allocIdx)
    (hCopyCall : FirTalos.callIndex? sm (.declaration ResidentByteArray.copyBytesName) = some copyIdx)
    (hRelCall : FirTalos.callIndex? sm (.declaration ResidentByteArray.releaseConsumedName) = some relIdx)
    (hRetCall : FirTalos.callIndex? sm (.declaration ResidentByteArray.retypeObjectName) = some retIdx)
    (hAdapt : FirTalos.function sm copySliceTrusted = .ok gf)
    (hFound : n.funcs[fIdx]? = some gf)
    (hOomAdapt : FirTalos.function sm (ResidentAllocator.oomTrapFunction g) = .ok gOom)
    (hOomFound : n.funcs[oomIdx]? = some gOom)
    (hGlobal : ∃ v, bDec3.globals.globals[g]? = some v)
    (hSrcLtMax : srcSize < 0xffffffff) (hDestLtMax : destSize < 0xffffffff)
    (hInBounds : srcOff ≤ srcSize)
    (hRequiredOver : ResidentContainerLayout.maxContainerBytes <
      max destSize (min destSize destOff + min (srcSize - srcOff) reqLen))
    (hRequiredU32 : max destSize (min destSize destOff + min (srcSize - srcOff) reqLen) < UInt32.size)
    (hCapLeMax : cap ≤ ResidentContainerLayout.maxContainerBytes)
    (hInSrcHdr : src.toNat + headerBytes ≤ b.mem.pages * wasmPageBytes)
    (hInDestHdr : dest.toNat + headerBytes ≤ b.mem.pages * wasmPageBytes)
    (hInDestHdrDec : dest.toNat + headerBytes ≤ bDec3.mem.pages * wasmPageBytes)
    (hSrcSz : b.mem.read32 (src + UInt32.ofNat headerAux1Offset) = UInt32.ofNat srcSize)
    (hDestSz : b.mem.read32 (dest + UInt32.ofNat headerAux1Offset) = UInt32.ofNat destSize)
    (hCap : b.mem.read32 (dest + UInt32.ofNat headerAux2Offset) = UInt32.ofNat cap)
    (hNat1 : CanonicalSatNat b.mem srcOffW srcOff)
    (hNat2 : CanonicalSatNat b.mem destOffW destOff)
    (hNat3 : CanonicalSatNat b.mem lenW reqLen)
    (hDec1 : ((1 : UInt32) &&& srcOffW = 1 ∨ srcOffW = 0) ∧ bDec1 = b ∨
      ((1 : UInt32) &&& srcOffW ≠ 1 ∧ srcOffW ≠ 0 ∧
        Wasm.TerminatesWith {} n decIdx b [.i32 1, .i32 srcOffW] (fun st' vs => st' = bDec1 ∧ vs = [])))
    (hDec2 : ((1 : UInt32) &&& destOffW = 1 ∨ destOffW = 0) ∧ bDec2 = bDec1 ∨
      ((1 : UInt32) &&& destOffW ≠ 1 ∧ destOffW ≠ 0 ∧
        Wasm.TerminatesWith {} n decIdx bDec1 [.i32 1, .i32 destOffW] (fun st' vs => st' = bDec2 ∧ vs = [])))
    (hDec3 : ((1 : UInt32) &&& lenW = 1 ∨ lenW = 0) ∧ bDec3 = bDec2 ∨
      ((1 : UInt32) &&& lenW ≠ 1 ∧ lenW ≠ 0 ∧
        Wasm.TerminatesWith {} n decIdx bDec2 [.i32 1, .i32 lenW] (fun st' vs => st' = bDec3 ∧ vs = [])))
    (hFlags : bDec3.mem.read32 (dest + UInt32.ofNat headerFlagsOffset) = flags)
    (hRc : bDec3.mem.read32 (dest + UInt32.ofNat headerRefCountOffset) = rc) :
    ∃ N, ∀ fuel ≥ N, Wasm.run fuel n fIdx b
      ([.i32 exactW, .i32 lenW, .i32 destOffW, .i32 dest, .i32 srcOffW, .i32 src] ++ tail) {}
      = .Trap (FirTalos.Concrete.ResidentAllocator.setFrontierStore bDec3 g
          ResidentAllocator.oomFrontierMark) "unreachable" := by
  have hSig := FirTalos.Correctness.function_preserves_signature hAdapt
  have hNP : gf.numParams = 6 := by simp [Wasm.Function.numParams, hSig.1, copySliceTrusted, copySliceFunctionFor]
  have hLoc : gf.locals = List.replicate 16 .i32 := by
    simp [hSig.2.1, copySliceTrusted, copySliceFunctionFor, FirTalos.abiKind, FirTalos.valueType, AbiKind.valueType]
  have hCapU32 : cap < UInt32.size := by
    have hMax : ResidentContainerLayout.maxContainerBytes < UInt32.size := by
      unfold ResidentContainerLayout.maxContainerBytes; decide
    omega
  refine run_trap_of_wp_closed hClosed hFound ?_
  rw [copySliceTrusted_body hDecCall hOomCall hAllocCall hCopyCall hRelCall hRetCall hAdapt]
  have hInitEq : gf.toLocals (([Wasm.Value.i32 exactW, Wasm.Value.i32 lenW, Wasm.Value.i32 destOffW,
      Wasm.Value.i32 dest, Wasm.Value.i32 srcOffW, Wasm.Value.i32 src] ++ tail).take gf.numParams).reverse =
      { params := [.i32 src, .i32 srcOffW, .i32 dest, .i32 destOffW, .i32 lenW, .i32 exactW],
        locals := [.i32 0, .i32 0, .i32 0, .i32 0, .i32 0, .i32 0, .i32 0, .i32 0,
                   .i32 0, .i32 0, .i32 0, .i32 0, .i32 0, .i32 0, .i32 0, .i32 0],
        values := [] } := by
    simp [Wasm.Function.toLocals, hNP, hLoc, Wasm.ValueType.zero]
  rw [hInitEq]
  simp only [List.append_assoc]
  refine wp_copySlice_prefix hInSrcHdr hInDestHdr hSrcSz hDestSz hCap hNat1 hNat2 hNat3 hDec1 hDec2 hDec3 ?_
  have hU : UInt32.size = 4294967296 := rfl
  have hSatSrc : saturateNat32 srcOff = srcOff := by unfold saturateNat32; omega
  set copyLen := min (srcSize - srcOff) reqLen
  set dOff := min destSize destOff
  set endPos := dOff + copyLen
  set newSize := max destSize endPos
  have hNewSizeOver : ResidentContainerLayout.maxContainerBytes < newSize := by
    simpa [newSize, endPos, dOff, copyLen] using hRequiredOver
  have hNewSizeU32 : newSize < UInt32.size := by
    simpa [newSize, endPos, dOff, copyLen] using hRequiredU32
  have hNoReuse : cap < newSize ∨ flags ≠ liveFlag ∨ rc ≠ 1 :=
    Or.inl (by omega)
  have hNotOob : ¬ (UInt32.ofNat srcSize < UInt32.ofNat srcOff) := by
    change ¬ ((UInt32.ofNat srcSize).toNat < (UInt32.ofNat srcOff).toNat)
    rw [UInt32.toNat_ofNat_of_lt' (by omega), UInt32.toNat_ofNat_of_lt' (by omega)]; omega
  have hAvail : UInt32.ofNat srcSize - UInt32.ofNat srcOff = UInt32.ofNat (srcSize - srcOff) := by
    apply UInt32.toNat_inj.mp
    rw [UInt32.toNat_sub, UInt32.toNat_ofNat_of_lt' (by omega), UInt32.toNat_ofNat_of_lt' (by omega),
      UInt32.toNat_ofNat_of_lt' (by omega)]; omega
  rw [hSatSrc]
  simp only [List.cons_append, Wasm.wp_localGet_cons, Wasm.Locals.get, Wasm.wp_ltU_cons,
    List.length_cons, List.length_nil,
    show ¬ (7 < 6) by decide, show 7 < 6 + 16 by decide,
    show ¬ (10 < 6) by decide, show 10 < 6 + 16 by decide, ↓reduceIte,
    List.getElem?_cons_zero, List.getElem?_cons_succ,
    show 7 - 6 = 1 by decide, show 10 - 6 = 4 by decide]
  apply Wasm.wp_iff_cons rfl; rw [ite_eq_right (by simp only [hNotOob, ↓reduceIte]; decide)]; rw [Wasm.wp_nil]; dsimp only
  simp only [List.take_zero, List.drop_zero, List.nil_append]
  have hCopyLenSet : ∀ (Q' : Wasm.Assertion Unit) (r' : Wasm.Program),
      Wasm.wp n r' Q' bDec3
        { params := [.i32 src, .i32 srcOffW, .i32 dest, .i32 destOffW, .i32 lenW, .i32 exactW],
          locals := [.i32 0, .i32 (UInt32.ofNat srcSize), .i32 (UInt32.ofNat destSize), .i32 (UInt32.ofNat cap),
            .i32 (UInt32.ofNat srcOff), .i32 (UInt32.ofNat (saturateNat32 destOff)),
            .i32 (UInt32.ofNat (saturateNat32 reqLen)),
            .i32 (UInt32.ofNat copyLen), .i32 (UInt32.ofNat (srcSize - srcOff)),
            .i32 0, .i32 0, .i32 0, .i32 0, .i32 0, .i32 0, .i32 0],
          values := [] } {} →
      Wasm.wp n
        ([.localGet 7, .localGet 10, .sub, .localSet 14,
          .localGet 14, .localGet 12, .ltU,
          .iff 0 0 [.localGet 14, .localSet 13] [.localGet 12, .localSet 13]] ++ r')
        Q' bDec3
        { params := [.i32 src, .i32 srcOffW, .i32 dest, .i32 destOffW, .i32 lenW, .i32 exactW],
          locals := [.i32 0, .i32 (UInt32.ofNat srcSize), .i32 (UInt32.ofNat destSize), .i32 (UInt32.ofNat cap),
            .i32 (UInt32.ofNat srcOff), .i32 (UInt32.ofNat (saturateNat32 destOff)),
            .i32 (UInt32.ofNat (saturateNat32 reqLen)),
            .i32 0, .i32 0,
            .i32 0, .i32 0, .i32 0, .i32 0, .i32 0, .i32 0, .i32 0],
          values := [] } {} := by
    intro Q' r' hN
    simp only [List.cons_append, Wasm.wp_localGet_cons, Wasm.Locals.get, Wasm.wp_sub_cons, hAvail,
      Wasm.wp_localSet_cons, Wasm.Locals.set?, Wasm.wp_ltU_cons,
      List.length_cons, List.length_nil,
      show ¬ (7 < 6) by decide, show 7 < 6 + 16 by decide,
      show ¬ (10 < 6) by decide, show 10 < 6 + 16 by decide,
      show ¬ (12 < 6) by decide, show 12 < 6 + 16 by decide,
      show ¬ (14 < 6) by decide, show 14 < 6 + 16 by decide, ↓reduceIte,
      List.getElem?_cons_zero, List.getElem?_cons_succ, List.set_cons_zero, List.set_cons_succ,
      show 7 - 6 = 1 by decide, show 10 - 6 = 4 by decide,
      show 12 - 6 = 6 by decide, show 14 - 6 = 8 by decide]
    apply Wasm.wp_iff_cons rfl
    by_cases hAvLt : srcSize - srcOff < saturateNat32 reqLen
    · have hLt : UInt32.ofNat (srcSize - srcOff) < UInt32.ofNat (saturateNat32 reqLen) := by
        change (UInt32.ofNat (srcSize - srcOff)).toNat < (UInt32.ofNat (saturateNat32 reqLen)).toNat
        unfold saturateNat32 at hAvLt ⊢
        rw [UInt32.toNat_ofNat_of_lt' (by omega), UInt32.toNat_ofNat_of_lt' (by omega)]; omega
      have hEq : srcSize - srcOff = copyLen := by unfold saturateNat32 at hAvLt; omega
      rw [ite_eq_left (by simp only [hLt, ↓reduceIte]; decide)]
      simp only [Wasm.wp_localGet_cons, Wasm.Locals.get, Wasm.wp_localSet_cons, Wasm.Locals.set?,
        Wasm.wp_nil, List.take_zero, List.drop_zero, List.nil_append, List.length_cons, List.length_nil,
        show ¬ (13 < 6) by decide, show 13 < 6 + 16 by decide,
        show ¬ (14 < 6) by decide, show 14 < 6 + 16 by decide, ↓reduceIte,
        List.getElem?_cons_zero, List.getElem?_cons_succ, List.set_cons_zero, List.set_cons_succ,
        show 13 - 6 = 7 by decide, show 14 - 6 = 8 by decide]
      rw [← hEq] at hN; exact hN
    · have hNotLt : ¬ (UInt32.ofNat (srcSize - srcOff) < UInt32.ofNat (saturateNat32 reqLen)) := by
        change ¬ ((UInt32.ofNat (srcSize - srcOff)).toNat < (UInt32.ofNat (saturateNat32 reqLen)).toNat)
        unfold saturateNat32 at hAvLt ⊢
        rw [UInt32.toNat_ofNat_of_lt' (by omega), UInt32.toNat_ofNat_of_lt' (by omega)]; omega
      have hEq : saturateNat32 reqLen = copyLen := by unfold saturateNat32 at hAvLt ⊢; omega
      rw [ite_eq_right (by simp only [hNotLt, ↓reduceIte]; decide)]
      simp only [Wasm.wp_localGet_cons, Wasm.Locals.get, Wasm.wp_localSet_cons, Wasm.Locals.set?,
        Wasm.wp_nil, List.take_zero, List.drop_zero, List.nil_append, List.length_cons, List.length_nil,
        show ¬ (12 < 6) by decide, show 12 < 6 + 16 by decide,
        show ¬ (13 < 6) by decide, show 13 < 6 + 16 by decide, ↓reduceIte,
        List.getElem?_cons_zero, List.getElem?_cons_succ, List.set_cons_zero, List.set_cons_succ,
        show 12 - 6 = 6 by decide, show 13 - 6 = 7 by decide]
      rw [← hEq] at hN; exact hN
  refine hCopyLenSet _ _ ?_
  have hDOffStep : ∀ (Q' : Wasm.Assertion Unit) (r' : Wasm.Program),
      Wasm.wp n r' Q' bDec3
        { params := [.i32 src, .i32 srcOffW, .i32 dest, .i32 destOffW, .i32 lenW, .i32 exactW],
          locals := [.i32 0, .i32 (UInt32.ofNat srcSize), .i32 (UInt32.ofNat destSize), .i32 (UInt32.ofNat cap),
            .i32 (UInt32.ofNat srcOff), .i32 (UInt32.ofNat dOff),
            .i32 (UInt32.ofNat (saturateNat32 reqLen)),
            .i32 (UInt32.ofNat copyLen), .i32 (UInt32.ofNat (srcSize - srcOff)),
            .i32 0, .i32 0, .i32 0, .i32 0, .i32 0, .i32 0, .i32 0],
          values := [] } {} →
      Wasm.wp n
        ([.localGet 8, .localGet 11, .ltU, .iff 0 0 [.localGet 8, .localSet 11] []] ++ r')
        Q' bDec3
        { params := [.i32 src, .i32 srcOffW, .i32 dest, .i32 destOffW, .i32 lenW, .i32 exactW],
          locals := [.i32 0, .i32 (UInt32.ofNat srcSize), .i32 (UInt32.ofNat destSize), .i32 (UInt32.ofNat cap),
            .i32 (UInt32.ofNat srcOff), .i32 (UInt32.ofNat (saturateNat32 destOff)),
            .i32 (UInt32.ofNat (saturateNat32 reqLen)),
            .i32 (UInt32.ofNat copyLen), .i32 (UInt32.ofNat (srcSize - srcOff)),
            .i32 0, .i32 0, .i32 0, .i32 0, .i32 0, .i32 0, .i32 0],
          values := [] } {} := by
    intro Q' r' hN
    simp only [List.cons_append, Wasm.wp_localGet_cons, Wasm.Locals.get, Wasm.wp_ltU_cons,
      List.length_cons, List.length_nil,
      show ¬ (8 < 6) by decide, show 8 < 6 + 16 by decide,
      show ¬ (11 < 6) by decide, show 11 < 6 + 16 by decide, ↓reduceIte,
      List.getElem?_cons_zero, List.getElem?_cons_succ,
      show 8 - 6 = 2 by decide, show 11 - 6 = 5 by decide]
    apply Wasm.wp_iff_cons rfl
    by_cases hDLt : destSize < saturateNat32 destOff
    · have hLt : UInt32.ofNat destSize < UInt32.ofNat (saturateNat32 destOff) := by
        change (UInt32.ofNat destSize).toNat < (UInt32.ofNat (saturateNat32 destOff)).toNat
        unfold saturateNat32 at hDLt ⊢
        rw [UInt32.toNat_ofNat_of_lt' (by omega), UInt32.toNat_ofNat_of_lt' (by omega)]; omega
      have hEq : destSize = dOff := by unfold saturateNat32 at hDLt; omega
      rw [ite_eq_left (by simp only [hLt, ↓reduceIte]; decide)]
      simp only [Wasm.wp_localGet_cons, Wasm.Locals.get, Wasm.wp_localSet_cons, Wasm.Locals.set?,
        Wasm.wp_nil, List.take_zero, List.drop_zero, List.nil_append, List.length_cons, List.length_nil,
        show ¬ (8 < 6) by decide, show 8 < 6 + 16 by decide,
        show ¬ (11 < 6) by decide, show 11 < 6 + 16 by decide, ↓reduceIte,
        List.getElem?_cons_zero, List.getElem?_cons_succ, List.set_cons_zero, List.set_cons_succ,
        show 8 - 6 = 2 by decide, show 11 - 6 = 5 by decide]
      rw [← hEq] at hN; exact hN
    · have hNotLt : ¬ (UInt32.ofNat destSize < UInt32.ofNat (saturateNat32 destOff)) := by
        change ¬ ((UInt32.ofNat destSize).toNat < (UInt32.ofNat (saturateNat32 destOff)).toNat)
        unfold saturateNat32 at hDLt ⊢
        rw [UInt32.toNat_ofNat_of_lt' (by omega), UInt32.toNat_ofNat_of_lt' (by omega)]; omega
      have hEq : saturateNat32 destOff = dOff := by unfold saturateNat32 at hDLt ⊢; omega
      rw [ite_eq_right (by simp only [hNotLt, ↓reduceIte]; decide)]
      simp only [Wasm.wp_nil, List.take_zero, List.drop_zero, List.nil_append]
      rw [← hEq] at hN; exact hN
  refine hDOffStep _ _ ?_
  have hAddEnd : UInt32.ofNat copyLen + UInt32.ofNat dOff = UInt32.ofNat endPos := by
    apply UInt32.toNat_inj.mp
    rw [UInt32.toNat_add, UInt32.toNat_ofNat_of_lt' (by omega), UInt32.toNat_ofNat_of_lt' (by omega),
      UInt32.toNat_ofNat_of_lt' (by omega), Nat.mod_eq_of_lt (by omega)]; omega
  have hNoOvEnd : ¬ (UInt32.ofNat endPos < UInt32.ofNat dOff) := by
    change ¬ ((UInt32.ofNat endPos).toNat < (UInt32.ofNat dOff).toNat)
    rw [UInt32.toNat_ofNat_of_lt' (by omega), UInt32.toNat_ofNat_of_lt' (by omega)]; omega
  simp only [Wasm.wp_localGet_cons, Wasm.Locals.get, Wasm.wp_add_cons, hAddEnd,
    Wasm.wp_localSet_cons, Wasm.Locals.set?, Wasm.wp_ltU_cons,
    List.length_cons, List.length_nil,
    show ¬ (11 < 6) by decide, show 11 < 6 + 16 by decide,
    show ¬ (13 < 6) by decide, show 13 < 6 + 16 by decide,
    show ¬ (15 < 6) by decide, show 15 < 6 + 16 by decide, ↓reduceIte,
    List.getElem?_cons_zero, List.getElem?_cons_succ, List.set_cons_zero, List.set_cons_succ,
    show 11 - 6 = 5 by decide, show 13 - 6 = 7 by decide, show 15 - 6 = 9 by decide]
  apply Wasm.wp_iff_cons rfl; rw [ite_eq_right (by simp only [hNoOvEnd, ↓reduceIte]; decide)]; rw [Wasm.wp_nil]; dsimp only
  simp only [List.take_zero, List.drop_zero, List.nil_append, Wasm.wp_localGet_cons, Wasm.Locals.get,
    Wasm.wp_localSet_cons, Wasm.Locals.set?, Wasm.wp_ltU_cons, List.length_cons, List.length_nil,
    show ¬ (8 < 6) by decide, show 8 < 6 + 16 by decide,
    show ¬ (15 < 6) by decide, show 15 < 6 + 16 by decide,
    show ¬ (16 < 6) by decide, show 16 < 6 + 16 by decide, ↓reduceIte,
    List.getElem?_cons_zero, List.getElem?_cons_succ, List.set_cons_zero, List.set_cons_succ,
    show 8 - 6 = 2 by decide, show 15 - 6 = 9 by decide, show 16 - 6 = 10 by decide]
  have hNewSzStep : ∀ (Q' : Wasm.Assertion Unit) (r' : Wasm.Program),
      Wasm.wp n r' Q' bDec3
        { params := [.i32 src, .i32 srcOffW, .i32 dest, .i32 destOffW, .i32 lenW, .i32 exactW],
          locals := [.i32 0, .i32 (UInt32.ofNat srcSize), .i32 (UInt32.ofNat destSize), .i32 (UInt32.ofNat cap),
            .i32 (UInt32.ofNat srcOff), .i32 (UInt32.ofNat dOff),
            .i32 (UInt32.ofNat (saturateNat32 reqLen)),
            .i32 (UInt32.ofNat copyLen), .i32 (UInt32.ofNat (srcSize - srcOff)),
            .i32 (UInt32.ofNat endPos), .i32 (UInt32.ofNat newSize),
            .i32 0, .i32 0, .i32 0, .i32 0, .i32 0],
          values := [] } {} →
      Wasm.wp n (.iff 0 0 [.localGet 15, .localSet 16] [] :: r') Q' bDec3
        { params := [.i32 src, .i32 srcOffW, .i32 dest, .i32 destOffW, .i32 lenW, .i32 exactW],
          locals := [.i32 0, .i32 (UInt32.ofNat srcSize), .i32 (UInt32.ofNat destSize), .i32 (UInt32.ofNat cap),
            .i32 (UInt32.ofNat srcOff), .i32 (UInt32.ofNat dOff),
            .i32 (UInt32.ofNat (saturateNat32 reqLen)),
            .i32 (UInt32.ofNat copyLen), .i32 (UInt32.ofNat (srcSize - srcOff)),
            .i32 (UInt32.ofNat endPos), .i32 (UInt32.ofNat destSize),
            .i32 0, .i32 0, .i32 0, .i32 0, .i32 0],
          values := [.i32 (if UInt32.ofNat destSize < UInt32.ofNat endPos then 1 else 0)] } {} := by
    intro Q' r' hN
    apply Wasm.wp_iff_cons rfl
    by_cases hGrow : destSize < endPos
    · have hLt : UInt32.ofNat destSize < UInt32.ofNat endPos := by
        change (UInt32.ofNat destSize).toNat < (UInt32.ofNat endPos).toNat
        rw [UInt32.toNat_ofNat_of_lt' (by omega), UInt32.toNat_ofNat_of_lt' (by omega)]; omega
      have hEq : endPos = newSize := by omega
      rw [ite_eq_left (by simp only [hLt, ↓reduceIte]; decide)]
      simp only [Wasm.wp_localGet_cons, Wasm.Locals.get, Wasm.wp_localSet_cons, Wasm.Locals.set?,
        Wasm.wp_nil, List.take_zero, List.drop_zero, List.nil_append, List.length_cons, List.length_nil,
        show ¬ (15 < 6) by decide, show 15 < 6 + 16 by decide,
        show ¬ (16 < 6) by decide, show 16 < 6 + 16 by decide, ↓reduceIte,
        List.getElem?_cons_zero, List.getElem?_cons_succ, List.set_cons_zero, List.set_cons_succ,
        show 15 - 6 = 9 by decide, show 16 - 6 = 10 by decide]
      rw [← hEq] at hN; exact hN
    · have hNotLt : ¬ (UInt32.ofNat destSize < UInt32.ofNat endPos) := by
        change ¬ ((UInt32.ofNat destSize).toNat < (UInt32.ofNat endPos).toNat)
        rw [UInt32.toNat_ofNat_of_lt' (by omega), UInt32.toNat_ofNat_of_lt' (by omega)]; omega
      have hEq : destSize = newSize := by omega
      rw [ite_eq_right (by simp only [hNotLt, ↓reduceIte]; decide)]
      simp only [Wasm.wp_nil, List.take_zero, List.drop_zero, List.nil_append]
      rw [← hEq] at hN; exact hN
  refine hNewSzStep _ _ ?_
  simp only [Wasm.wp_const_cons, Wasm.wp_localSet_cons, Wasm.Locals.set?,
    List.length_cons, List.length_nil, show ¬ (18 < 6) by decide, show 18 < 6 + 16 by decide,
    ↓reduceIte, List.set_cons_zero, List.set_cons_succ, show 18 - 6 = 12 by decide]
  refine wp_selectReusable_false (by rfl) (by rfl) (by rfl) hInDestHdrDec hFlags hRc
    (by rw [UInt32.toNat_ofNat_of_lt' hCapU32, UInt32.toNat_ofNat_of_lt' hNewSizeU32]; exact hNoReuse) ?_
  simp only [Wasm.wp_localGet_cons, Wasm.Locals.get, List.length_cons, List.length_nil,
    show ¬ (18 < 6) by decide, show 18 < 6 + 16 by decide, ↓reduceIte,
    List.getElem?_cons_zero, List.getElem?_cons_succ, show 18 - 6 = 12 by decide]
  apply Wasm.wp_iff_cons rfl; rw [ite_eq_right (by decide)]

  have hReqOver32 : UInt32.ofNat ResidentContainerLayout.maxContainerBytes < UInt32.ofNat newSize := by
    change (UInt32.ofNat ResidentContainerLayout.maxContainerBytes).toNat <
      (UInt32.ofNat newSize).toNat
    rw [UInt32.toNat_ofNat_of_lt' (by unfold ResidentContainerLayout.maxContainerBytes; decide),
      UInt32.toNat_ofNat_of_lt' hNewSizeU32]
    exact hNewSizeOver
  wp_run [hReqOver32]
  apply Wasm.wp_iff_cons rfl
  rw [ite_eq_left (by simp only [hReqOver32, ↓reduceIte]; decide)]
  exact wp_call_trap (oomTrap_traps hClosed hOomAdapt hOomFound hGlobal) rfl

/-! ### 5f: `ByteArray.mk` (`requireArray`, scratch-preserving `captureArrayTobject`, `packLoop`, `decrementOnce`, `retypeObject`) -/

/-- Memory state after packing the first `k` bytes of `bs : List UInt8` at `dst`. -/
def packBytesMem (mem : Wasm.Mem) (dst : UInt32) (bs : List UInt8) (k : Nat) : Wasm.Mem :=
  { pages := mem.pages
    bytes := fun x =>
      if dst.toNat ≤ x ∧ x < dst.toNat + k then bs.getD (x - dst.toNat) 0
      else mem.bytes x }

@[simp] theorem packBytesMem_pages (mem : Wasm.Mem) (dst : UInt32) (bs : List UInt8) (k : Nat) :
    (packBytesMem mem dst bs k).pages = mem.pages := rfl

theorem packBytesMem_zero (mem : Wasm.Mem) (dst : UInt32) (bs : List UInt8) :
    packBytesMem mem dst bs 0 = mem := by
  cases mem with
  | mk p mbs => unfold packBytesMem; congr 1; funext x; rw [ite_eq_right (by omega)]

theorem packBytesMem_step (mem : Wasm.Mem) (dst : UInt32) (bs : List UInt8) {k : Nat}
    (hDstU32 : dst.toNat + k < UInt32.size) :
    (packBytesMem mem dst bs k).write8 (dst + UInt32.ofNat k) (bs.getD k 0) =
      packBytesMem mem dst bs (k + 1) := by
  have hU : UInt32.size = 4294967296 := rfl
  have hK : (dst + UInt32.ofNat k).toNat = dst.toNat + k := by
    rw [UInt32.toNat_add, UInt32.toNat_ofNat_of_lt' (by omega), Nat.mod_eq_of_lt (by omega)]
  unfold Wasm.Mem.write8 packBytesMem
  congr 1; funext x; dsimp only; rw [hK]
  by_cases hx : x = dst.toNat + k
  · subst hx
    simp only [↓reduceIte, show dst.toNat ≤ dst.toNat + k ∧ dst.toNat + k < dst.toNat + (k + 1) by omega]
    congr 1; omega
  · simp only [hx, ↓reduceIte]
    by_cases hIn : dst.toNat ≤ x ∧ x < dst.toNat + k
    · simp only [hIn, show dst.toNat ≤ x ∧ x < dst.toNat + (k + 1) by omega]
    · simp only [hIn, ↓reduceIte, show ¬ (dst.toNat ≤ x ∧ x < dst.toNat + (k + 1)) by omega]

set_option maxRecDepth 2048 in
/-- `ByteArray.mk`: validates a live or persistent `Array UInt8` (`requireArray`), saves/restores
scratch word `0` (`captureArrayTobject`), allocates `(bs.length, bs.length)`, packs all `bs.length`
boxed `UInt8` slots via `ResidentScalarBox.unboxUInt8`, decrements the consumed array via
`ResidentRelease.decrementOnce`, retypes the new `ByteArray`, and returns `newAddr`. -/
theorem mk_runs {sm : Fir.Wasm.Module} {n : Wasm.Module}
    {fIdx allocIdx unboxIdx decIdx retIdx : Nat} {gf : Wasm.Function}
    {b b1 b2 : Wasm.Store Unit} {arr newAddr flags rc : UInt32} {cap : Nat}
    {bs : List UInt8} {tail : List Wasm.Value}
    (hClosed : n.imports = [])
    (hAllocCall : FirTalos.callIndex? sm (.declaration ResidentByteArray.allocateName) = some allocIdx)
    (hUnboxCall : FirTalos.callIndex? sm (.declaration ResidentScalarBox.unboxUInt8Name) = some unboxIdx)
    (hDecCall : FirTalos.callIndex? sm (.declaration ResidentRelease.decrementOnceName) = some decIdx)
    (hRetCall : FirTalos.callIndex? sm (.declaration ResidentByteArray.retypeObjectName) = some retIdx)
    (hAdapt : FirTalos.function sm ResidentByteArray.mkFunction = .ok gf)
    (hFound : n.funcs[fIdx]? = some gf)
    (hPages0 : 0 < b.mem.pages)
    (hBase : heapBase ≤ arr.toNat) (hAlign : arr.toNat % target.heapAlignment = 0)
    (hInArrHdr : arr.toNat + headerBytes ≤ b.mem.pages * wasmPageBytes)
    (hKind : b.mem.read32 (arr + UInt32.ofNat headerKindOffset) = ObjectKind.opaque.code)
    (hFlags : b.mem.read32 (arr + UInt32.ofNat headerFlagsOffset) = flags)
    (hRc : b.mem.read32 (arr + UInt32.ofNat headerRefCountOffset) = rc)
    (hLive : (flags = liveFlag ∧ rc ≠ 0) ∨ (flags = persistentFlag + liveFlag ∧ rc = 0))
    (hAux0 : b.mem.read32 (arr + UInt32.ofNat headerAux0Offset) = ResidentArray.arrayMarker)
    (hAux1 : b.mem.read32 (arr + UInt32.ofNat headerAux1Offset) = UInt32.ofNat bs.length)
    (hAux2 : b.mem.read32 (arr + UInt32.ofNat headerAux2Offset) = UInt32.ofNat cap)
    (hAux3 : b.mem.read32 (arr + UInt32.ofNat headerAux3Offset) = 0)
    (hSzLeCap : bs.length ≤ cap) (hCapU32 : cap < UInt32.size)
    (hAllocRun : Wasm.TerminatesWith {} n allocIdx b
      [.i32 (UInt32.ofNat bs.length), .i32 (UInt32.ofNat bs.length)]
      (fun st' vs => st' = b1 ∧ vs = [.i32 newAddr]))
    (hInArrSlots : arr.toNat + headerBytes + 4 * bs.length ≤ b1.mem.pages * wasmPageBytes)
    (hU32ArrSlots : arr.toNat + headerBytes + 4 * bs.length < UInt32.size)
    (hInNewData : newAddr.toNat + headerBytes + bs.length ≤ b1.mem.pages * wasmPageBytes)
    (hU32NewData : newAddr.toNat + headerBytes + bs.length < UInt32.size)
    (hDisj : newAddr.toNat + headerBytes + bs.length ≤ arr.toNat + headerBytes ∨
             arr.toNat + headerBytes + 4 * bs.length ≤ newAddr.toNat + headerBytes)
    (hSlots : ∀ k (hk : k < bs.length),
      b1.mem.read32 (arr + UInt32.ofNat headerBytes + UInt32.ofNat (4 * k)) =
        UInt32.ofNat (2 * (bs[k]'hk).toNat + 1))
    (hUnbox : ∀ (st : Wasm.Store Unit) (v : UInt8) (t : List Wasm.Value),
      Wasm.TerminatesWith {} n unboxIdx st (.i32 (UInt32.ofNat (2 * v.toNat + 1)) :: t)
        (fun st' vs => st' = st ∧ vs = .i32 v.toUInt32 :: t))
    (hDecRun : Wasm.TerminatesWith {} n decIdx
      { b1 with mem := packBytesMem b1.mem (newAddr + UInt32.ofNat headerBytes) bs bs.length }
      [.i32 1, .i32 arr] (fun st' vs => st' = b2 ∧ vs = []))
    (hRetRun : Wasm.TerminatesWith {} n retIdx b2 [.i32 newAddr]
      (fun st' vs => st' = b2 ∧ vs = [.i32 newAddr])) :
    Wasm.TerminatesWith {} n fIdx b (.i32 arr :: tail)
      (fun b' out => b' = b2 ∧ out = .i32 newAddr :: tail) := by
  have hBody : gf.body = ([
      .localGet 0, .const (UInt32.ofNat heapBase), .ltU, .iff 0 0 [.unreachable] [],
      .localGet 0, .const (UInt32.ofNat (target.heapAlignment - 1)), .and, .iff 0 0 [.unreachable] [],
      .localGet 0, .load32 (UInt32.ofNat headerKindOffset), .const ObjectKind.opaque.code, .eq,
        .const 0, .eq, .iff 0 0 [.unreachable] [],
      .localGet 0, .load32 (UInt32.ofNat headerFlagsOffset), .const liveFlag, .eq,
      .iff 0 0
        [.localGet 0, .load32 (UInt32.ofNat headerRefCountOffset), .const 0, .eq,
         .iff 0 0 [.unreachable] []]
        [.localGet 0, .load32 (UInt32.ofNat headerFlagsOffset),
         .const (persistentFlag + liveFlag), .eq, .const 0, .eq, .iff 0 0 [.unreachable] [],
         .localGet 0, .load32 (UInt32.ofNat headerRefCountOffset), .iff 0 0 [.unreachable] []],
      .localGet 0, .load32 (UInt32.ofNat headerAux0Offset), .const ResidentArray.arrayMarker, .eq,
        .const 0, .eq, .iff 0 0 [.unreachable] [],
      .localGet 0, .load32 (UInt32.ofNat headerAux3Offset), .iff 0 0 [.unreachable] [],
      .localGet 0, .load32 (UInt32.ofNat headerAux2Offset),
      .localGet 0, .load32 (UInt32.ofNat headerAux1Offset), .ltU, .iff 0 0 [.unreachable] [],
      .const 0, .load32 0, .localSet 8,
      .const 0, .localGet 0, .store32 0,
      .const 0, .load32 0, .localSet 10,
      .const 0, .localGet 8, .store32 0,
      .localGet 0, .load32 (UInt32.ofNat headerAux1Offset), .localSet 2,
      .localGet 2, .localGet 2, .call allocIdx, .localSet 1,
      .localGet 0, .const (UInt32.ofNat headerBytes), .add, .localSet 3,
      .localGet 1, .const (UInt32.ofNat headerBytes), .add, .localSet 4,
      .const 0, .localSet 5,
      .loop 0 0 [
        .localGet 5, .localGet 2, .ltU,
        .iff 0 0 [
          .localGet 3, .load32 0, .localSet 6,
          .localGet 4, .localGet 6, .call unboxIdx, .store8 0,
          .localGet 3, .const (UInt32.ofNat target.semanticSlotBytes), .add, .localSet 3,
          .localGet 4, .const 1, .add, .localSet 4,
          .localGet 5, .const 1, .add, .localSet 5,
          .br 1] []]] ++
      checkedDecProg 10 decIdx ++ [
      .localGet 1, .call retIdx, .ret]) ++
      FirTalos.functionTerminal sm ResidentByteArray.mkFunction :=
    adapted_ba_body
      [(ResidentByteArray.allocateName, allocIdx), (ResidentScalarBox.unboxUInt8Name, unboxIdx),
       (ResidentRelease.decrementOnceName, decIdx), (ResidentByteArray.retypeObjectName, retIdx)]
      hAdapt (by intro p hp; simp only [List.mem_cons, List.not_mem_nil, or_false] at hp
                 rcases hp with rfl | rfl | rfl | rfl <;> assumption) rfl
  have hSig := FirTalos.Correctness.function_preserves_signature hAdapt
  have hNP : gf.numParams = 1 := by simp [Wasm.Function.numParams, hSig.1, ResidentByteArray.mkFunction]
  have hNR : gf.results.length = 1 := by simp [hSig.2.2, ResidentByteArray.mkFunction]
  have hLoc : gf.locals = List.replicate 10 .i32 := by
    simp [hSig.2.1, ResidentByteArray.mkFunction, FirTalos.abiKind, FirTalos.valueType, AbiKind.valueType]
  refine terminatesWith_of_wp_closed hClosed hFound ?_
  rw [hBody]
  have hInitEq : gf.toLocals ((.i32 arr :: tail).take gf.numParams).reverse =
      { params := [.i32 arr],
        locals := [.i32 0, .i32 0, .i32 0, .i32 0, .i32 0, .i32 0, .i32 0, .i32 0, .i32 0, .i32 0],
        values := [] } := by
    simp [Wasm.Function.toLocals, hNP, hLoc, Wasm.ValueType.zero]
  rw [hInitEq]
  have hU : UInt32.size = 4294967296 := rfl
  have hA : target.heapAlignment = 8 := rfl
  rw [hA] at hAlign
  have hNotLtBase : ¬ (arr < UInt32.ofNat heapBase) := by
    change ¬ (arr.toNat < (UInt32.ofNat heapBase).toNat)
    have : (UInt32.ofNat heapBase).toNat = heapBase := by decide
    omega
  have hAlign7 : UInt32.ofNat (target.heapAlignment - 1) &&& arr = 0 := by
    apply UInt32.toNat_inj.mp
    rw [UInt32.toNat_and, UInt32.toNat_ofNat_of_lt' (by omega),
      Nat.and_comm, show target.heapAlignment - 1 = 2 ^ 3 - 1 by decide,
      Nat.and_two_pow_sub_one_eq_mod _ 3, show (0 : UInt32).toNat = 0 from rfl]
    omega
  have hArrEven : (1 : UInt32) &&& arr ≠ 1 := by
    intro h1; have := congrArg UInt32.toNat h1
    rw [UInt32.toNat_and, show (1 : UInt32).toNat = 1 by decide,
      Nat.and_comm, Nat.and_two_pow_sub_one_eq_mod _ 1] at this; omega
  have hArrNe0 : arr ≠ 0 := by
    intro h0; subst h0; have : 0 < heapBase := by decide
    have : (0 : UInt32).toNat = 0 := rfl; omega
  have hInOff : ∀ off : Nat, off + 4 ≤ headerBytes →
      ¬ (arr.toNat + (UInt32.ofNat off).toNat + 4 > b.mem.pages * 65536) := fun off ho => by
    have hOff : (UInt32.ofNat off).toNat = off :=
      UInt32.toNat_ofNat_of_lt' (by unfold headerBytes at *; omega)
    rw [hOff]; unfold wasmPageBytes at hInArrHdr; omega
  have hB0 := hInOff headerKindOffset (by decide)
  have hB4 := hInOff headerFlagsOffset (by decide)
  have hB8 := hInOff headerRefCountOffset (by decide)
  have hB16 := hInOff headerAux0Offset (by decide)
  have hB20 := hInOff headerAux1Offset (by decide)
  have hB24 := hInOff headerAux2Offset (by decide)
  have hB28 := hInOff headerAux3Offset (by decide)
  have hNotCapLtSz : ¬ (UInt32.ofNat cap < UInt32.ofNat bs.length) := by
    change ¬ ((UInt32.ofNat cap).toNat < (UInt32.ofNat bs.length).toNat)
    rw [UInt32.toNat_ofNat_of_lt' hCapU32, UInt32.toNat_ofNat_of_lt' (by omega)]; omega
  have hScr0 : ¬ ((0 : UInt32).toNat + (0 : UInt32).toNat + 4 > b.mem.pages * 65536) := by
    simp; omega
  have hWr32Pages : ∀ (m : Wasm.Mem) a v, (m.write32 a v).pages = m.pages := fun _ _ _ => rfl
  have hReadAfterWr : (b.mem.write32 0 arr).read32 0 = arr := by
    unfold Wasm.Mem.read32 Wasm.Mem.write32; dsimp only
    apply UInt32.toNat_inj.mp
    simp only [UInt32.toNat_zero, Nat.zero_add, ↓reduceIte,
      show (1 : Nat) ≠ 0 by decide, show (2 : Nat) ≠ 0 by decide, show (3 : Nat) ≠ 0 by decide,
      show (2 : Nat) ≠ 1 by decide, show (3 : Nat) ≠ 1 by decide, show (3 : Nat) ≠ 2 by decide]
    have hLt := UInt32.toNat_lt arr
    -- Use `Nat.eq_of_testBit_eq` to verify 4-byte little-endian round-trip
    apply Nat.eq_of_testBit_eq
    intro i
    simp only [UInt32.toNat_or, UInt32.toNat_shiftLeft, UInt8.toNat_toUInt32,
      UInt32.toNat_toUInt8, UInt32.toNat_and, UInt32.toNat_shiftRight,
      Nat.testBit_or, Nat.testBit_mod_two_pow, Nat.testBit_shiftLeft, Nat.testBit_shiftRight,
      show (8 : UInt32).toNat % 32 = 8 by decide, show (16 : UInt32).toNat % 32 = 16 by decide,
      show (24 : UInt32).toNat % 32 = 24 by decide, show (0xFF : UInt32).toNat = 2 ^ 8 - 1 by decide,
      Nat.and_two_pow_sub_one_eq_mod]
    by_cases hi32 : i < 32
    · by_cases hi8 : i < 8
      · simp [hi32, hi8, show ¬ (i ≥ 8) by omega, show ¬ (i ≥ 16) by omega, show ¬ (i ≥ 24) by omega]
      · by_cases hi16 : i < 16
        · simp [hi32, hi8, show i ≥ 8 by omega, show i - 8 < 8 by omega,
            show ¬ (i ≥ 16) by omega, show ¬ (i ≥ 24) by omega, show 8 + (i - 8) = i by omega]
        · by_cases hi24 : i < 24
          · simp [hi32, hi8, show i ≥ 8 by omega, show ¬ (i - 8 < 8) by omega,
              show i ≥ 16 by omega, show i - 16 < 8 by omega, show ¬ (i ≥ 24) by omega,
              show 16 + (i - 16) = i by omega]
          · simp [hi32, hi8, show i ≥ 8 by omega, show ¬ (i - 8 < 8) by omega,
              show i ≥ 16 by omega, show ¬ (i - 16 < 8) by omega, show i ≥ 24 by omega,
              show i - 24 < 8 by omega, show 24 + (i - 24) = i by omega]
    · have hFalse : arr.toNat.testBit i = false :=
        Nat.testBit_lt_two_pow (Nat.lt_of_lt_of_le hLt
          (Nat.pow_le_pow_right (by decide) (by omega)))
      simp [hi32, hFalse]
  have hRestoreScr : (b.mem.write32 0 arr).write32 0 (b.mem.read32 0) = b.mem := by
    have hByteHi : ∀ (v : UInt8) (j : Nat), 8 ≤ j → v.toNat.testBit j = false := fun v j hj =>
      Nat.testBit_lt_two_pow (Nat.lt_of_lt_of_le v.toNat_lt (Nat.pow_le_pow_right (by decide) hj))
    cases hMem : b.mem with
    | mk p mbs =>
      simp only [Wasm.Mem.write32, Wasm.Mem.read32]; congr 1; funext x
      simp only [UInt32.toNat_zero, Nat.zero_add]
      by_cases h0 : x = 0
      · subst h0; simp only [↓reduceIte]
        apply UInt8.toNat_inj.mp; apply Nat.eq_of_testBit_eq; intro i
        simp only [UInt32.toNat_toUInt8, UInt32.toNat_and, UInt32.toNat_or, UInt32.toNat_shiftLeft,
          UInt8.toNat_toUInt32, show (8 : UInt32).toNat % 32 = 8 by decide,
          show (16 : UInt32).toNat % 32 = 16 by decide, show (24 : UInt32).toNat % 32 = 24 by decide,
          show (0xFF : UInt32).toNat = 2 ^ 8 - 1 by decide, Nat.and_two_pow_sub_one_eq_mod,
          Nat.testBit_mod_two_pow, Nat.testBit_or, Nat.testBit_shiftLeft]
        by_cases hi8 : i < 8
        · simp [hi8, show i < 32 by omega, show ¬ (i ≥ 8) by omega, show ¬ (i ≥ 16) by omega, show ¬ (i ≥ 24) by omega]
        · simp [hi8, hByteHi (mbs 0) i (by omega)]
      · by_cases h1 : x = 1
        · subst h1; simp only [h0, ↓reduceIte]
          apply UInt8.toNat_inj.mp; apply Nat.eq_of_testBit_eq; intro i
          simp only [UInt32.toNat_toUInt8, UInt32.toNat_and, UInt32.toNat_shiftRight, UInt32.toNat_or,
            UInt32.toNat_shiftLeft, UInt8.toNat_toUInt32, show (8 : UInt32).toNat % 32 = 8 by decide,
            show (16 : UInt32).toNat % 32 = 16 by decide, show (24 : UInt32).toNat % 32 = 24 by decide,
            show (0xFF : UInt32).toNat = 2 ^ 8 - 1 by decide, Nat.and_two_pow_sub_one_eq_mod,
            Nat.testBit_mod_two_pow, Nat.testBit_shiftRight, Nat.testBit_or, Nat.testBit_shiftLeft]
          by_cases hi8 : i < 8
          · simp [hi8, hByteHi (mbs 0) (8 + i) (by omega), show 8 + i < 32 by omega, show 8 + i ≥ 8 by omega,
              show ¬ (8 + i ≥ 16) by omega, show ¬ (8 + i ≥ 24) by omega]
          · simp [hi8, hByteHi (mbs 1) i (by omega)]
        · by_cases h2 : x = 2
          · subst h2; simp only [h0, h1, ↓reduceIte]
            apply UInt8.toNat_inj.mp; apply Nat.eq_of_testBit_eq; intro i
            simp only [UInt32.toNat_toUInt8, UInt32.toNat_and, UInt32.toNat_shiftRight, UInt32.toNat_or,
              UInt32.toNat_shiftLeft, UInt8.toNat_toUInt32, show (8 : UInt32).toNat % 32 = 8 by decide,
              show (16 : UInt32).toNat % 32 = 16 by decide, show (24 : UInt32).toNat % 32 = 24 by decide,
              show (0xFF : UInt32).toNat = 2 ^ 8 - 1 by decide, Nat.and_two_pow_sub_one_eq_mod,
              Nat.testBit_mod_two_pow, Nat.testBit_shiftRight, Nat.testBit_or, Nat.testBit_shiftLeft]
            by_cases hi8 : i < 8
            · simp [hi8, hByteHi (mbs 0) (16 + i) (by omega), hByteHi (mbs 1) (16 + i - 8) (by omega),
                show 16 + i < 32 by omega, show 16 + i ≥ 8 by omega,
                show 16 + i ≥ 16 by omega, show ¬ (16 + i ≥ 24) by omega]
            · simp [hi8, hByteHi (mbs 2) i (by omega)]
          · by_cases h3 : x = 3
            · subst h3; simp only [h0, h1, h2, ↓reduceIte]
              apply UInt8.toNat_inj.mp; apply Nat.eq_of_testBit_eq; intro i
              simp only [UInt32.toNat_toUInt8, UInt32.toNat_and, UInt32.toNat_shiftRight, UInt32.toNat_or,
                UInt32.toNat_shiftLeft, UInt8.toNat_toUInt32, show (8 : UInt32).toNat % 32 = 8 by decide,
                show (16 : UInt32).toNat % 32 = 16 by decide, show (24 : UInt32).toNat % 32 = 24 by decide,
                show (0xFF : UInt32).toNat = 2 ^ 8 - 1 by decide, Nat.and_two_pow_sub_one_eq_mod,
                Nat.testBit_mod_two_pow, Nat.testBit_shiftRight, Nat.testBit_or, Nat.testBit_shiftLeft]
              by_cases hi8 : i < 8
              · simp [hi8, hByteHi (mbs 0) (24 + i) (by omega), hByteHi (mbs 1) (24 + i - 8) (by omega),
                  hByteHi (mbs 2) (24 + i - 16) (by omega), show 24 + i < 32 by omega, show 24 + i ≥ 8 by omega,
                  show 24 + i ≥ 16 by omega, show 24 + i ≥ 24 by omega]
              · simp [hi8, hByteHi (mbs 3) i (by omega)]
            · simp [h0, h1, h2, h3]
  have hGet0 : ∀ vs', ({
      params := [.i32 arr],
      locals := [.i32 0, .i32 0, .i32 0, .i32 0, .i32 0, .i32 0, .i32 0, .i32 0, .i32 0, .i32 0],
      values := vs' } : Wasm.Locals).get 0 = some (.i32 arr) := fun _ => rfl
  simp only [List.append_assoc, List.cons_append, Wasm.wp_localGet_cons, hGet0 [],
    Wasm.wp_const_cons, Wasm.wp_ltU_cons]
  apply Wasm.wp_iff_cons rfl; rw [ite_eq_right (by simp [hNotLtBase])]; rw [Wasm.wp_nil]; dsimp only
  simp only [List.take_zero, List.drop_zero, List.nil_append, Wasm.wp_localGet_cons, hGet0 [],
    Wasm.wp_const_cons, Wasm.wp_and_cons, hAlign7]
  apply Wasm.wp_iff_cons rfl; rw [ite_eq_right (by decide)]; rw [Wasm.wp_nil]; dsimp only
  simp only [List.take_zero, List.drop_zero, List.nil_append, Wasm.wp_localGet_cons, hGet0 [],
    Wasm.wp_load32_cons, ite_eq_right hB0, hKind, Wasm.wp_const_cons, Wasm.wp_eq_cons]
  apply Wasm.wp_iff_cons rfl; rw [ite_eq_right (by decide)]; rw [Wasm.wp_nil]; dsimp only
  simp only [List.take_zero, List.drop_zero, List.nil_append]
  refine wp_requireLiveFlag hGet0 hB4 hB8 hFlags hRc hLive ?_
  simp only [Wasm.wp_localGet_cons, hGet0 [], Wasm.wp_load32_cons, ite_eq_right hB16, hAux0,
    Wasm.wp_const_cons, Wasm.wp_eq_cons]
  apply Wasm.wp_iff_cons rfl; rw [ite_eq_right (by decide)]; rw [Wasm.wp_nil]; dsimp only
  simp only [List.take_zero, List.drop_zero, List.nil_append, Wasm.wp_localGet_cons, hGet0 [],
    Wasm.wp_load32_cons, ite_eq_right hB28, hAux3]
  apply Wasm.wp_iff_cons rfl; rw [ite_eq_right (by decide)]; rw [Wasm.wp_nil]; dsimp only
  simp only [List.take_zero, List.drop_zero, List.nil_append, Wasm.wp_localGet_cons, hGet0 [],
    Wasm.wp_load32_cons, ite_eq_right hB24, hAux2, hGet0 [.i32 (UInt32.ofNat cap)],
    ite_eq_right hB20, hAux1, Wasm.wp_ltU_cons]
  apply Wasm.wp_iff_cons rfl; rw [ite_eq_right (by simp [hNotCapLtSz])]; rw [Wasm.wp_nil]; dsimp only
  simp only [List.take_zero, List.drop_zero, List.nil_append, Wasm.wp_const_cons,
    Wasm.wp_load32_cons, ite_eq_right hScr0, Wasm.wp_localSet_cons, Wasm.Locals.set?,
    Wasm.wp_localGet_cons, Wasm.Locals.get, Wasm.wp_store32_cons, hWr32Pages, UInt32.add_zero,
    hReadAfterWr, hRestoreScr, ite_eq_right hB20, hAux1,
    List.length_cons, List.length_nil, show 0 < 1 by decide,
    show ¬ (2 < 1) by decide, show 2 < 1 + 10 by decide,
    show ¬ (8 < 1) by decide, show 8 < 1 + 10 by decide,
    show ¬ (10 < 1) by decide, show 10 < 1 + 10 by decide, ↓reduceIte,
    List.getElem?_cons_zero, List.getElem?_cons_succ, List.set_cons_zero, List.set_cons_succ,
    show 2 - 1 = 1 by decide, show 8 - 1 = 7 by decide, show 10 - 1 = 9 by decide]
  refine Wasm.wp_call_tw hAllocRun ?_
  rintro st1 _ ⟨hEq1, rfl⟩; subst st1
  have hAddHdrArr : UInt32.ofNat headerBytes + arr = arr + UInt32.ofNat headerBytes := UInt32.add_comm _ _
  have hAddHdrNew : UInt32.ofNat headerBytes + newAddr = newAddr + UInt32.ofNat headerBytes := UInt32.add_comm _ _
  simp only [Wasm.wp_localSet_cons, Wasm.Locals.set?, Wasm.wp_localGet_cons, Wasm.Locals.get,
    Wasm.wp_const_cons, Wasm.wp_add_cons, hAddHdrArr, hAddHdrNew,
    List.length_cons, List.length_nil, show 0 < 1 by decide,
    show ¬ (1 < 1) by decide, show 1 < 1 + 10 by decide,
    show ¬ (3 < 1) by decide, show 3 < 1 + 10 by decide,
    show ¬ (4 < 1) by decide, show 4 < 1 + 10 by decide,
    show ¬ (5 < 1) by decide, show 5 < 1 + 10 by decide, ↓reduceIte,
    List.getElem?_cons_zero, List.set_cons_zero, List.set_cons_succ,
    Nat.sub_self, show 3 - 1 = 2 by decide, show 4 - 1 = 3 by decide, show 5 - 1 = 4 by decide]
  set srcBase := arr + UInt32.ofNat headerBytes
  set dstBase := newAddr + UInt32.ofNat headerBytes
  have hB : headerBytes = 32 := rfl
  have hSrcBaseNat : srcBase.toNat = arr.toNat + headerBytes := by
    rw [UInt32.toNat_add, UInt32.toNat_ofNat_of_lt' (by omega),
      Nat.mod_eq_of_lt (by omega)]
  have hDstBaseNat : dstBase.toNat = newAddr.toNat + headerBytes := by
    rw [UInt32.toNat_add, UInt32.toNat_ofNat_of_lt' (by omega),
      Nat.mod_eq_of_lt (by omega)]
  let Inv : Wasm.AssertionF Unit := fun st s =>
    ∃ k elemW, k ≤ bs.length ∧
      st = { b1 with mem := packBytesMem b1.mem dstBase bs k } ∧
      s = { params := [.i32 arr],
            locals := [.i32 newAddr, .i32 (UInt32.ofNat bs.length),
              .i32 (srcBase + UInt32.ofNat (4 * k)), .i32 (dstBase + UInt32.ofNat k),
              .i32 (UInt32.ofNat k), .i32 elemW, .i32 0, .i32 (b.mem.read32 0), .i32 0, .i32 arr],
            values := [] }
  let μ : Wasm.Store Unit → Wasm.Locals → Nat := fun _ s =>
    match s.locals[4]? with
    | some (Wasm.Value.i32 k) => bs.length - k.toNat
    | _ => 0
  refine Wasm.wp_loop_cons Inv μ ⟨0, 0, Nat.zero_le _, by rw [packBytesMem_zero], by simp⟩ ?_
  rintro st s ⟨k, elemW, hkLe, rfl, rfl⟩
  simp only [Wasm.wp_localGet_cons, Wasm.Locals.get, Wasm.wp_ltU_cons,
    List.length_cons, List.length_nil,
    show ¬ (2 < 1) by decide, show 2 < 1 + 10 by decide,
    show ¬ (5 < 1) by decide, show 5 < 1 + 10 by decide, ↓reduceIte,
    List.getElem?_cons_zero, List.getElem?_cons_succ,
    show 2 - 1 = 1 by decide, show 5 - 1 = 4 by decide]
  apply Wasm.wp_iff_cons rfl
  by_cases hDone : k = bs.length
  · subst hDone
    have hNotLt : ¬ (UInt32.ofNat bs.length < UInt32.ofNat bs.length) := Nat.lt_irrefl _
    rw [ite_eq_right (by simp [hNotLt])]
    rw [Wasm.wp_nil]; dsimp only
    rw [Wasm.wp_nil]; dsimp only
    simp only [List.take_zero, List.drop_zero, List.nil_append]
    refine wp_checkedDec (by rfl) (Or.inr ⟨hArrEven, hArrNe0, hDecRun⟩) ?_
    simp only [Wasm.wp_localGet_cons, Wasm.Locals.get, List.length_cons, List.length_nil,
      show ¬ (1 < 1) by decide, show 1 < 1 + 10 by decide, ↓reduceIte,
      List.getElem?_cons_zero, Nat.sub_self]
    refine Wasm.wp_call_tw hRetRun ?_
    rintro _ _ ⟨rfl, rfl⟩
    simp only [Wasm.wp_ret_cons, FunctionBodyPost, hNP, hNR, List.drop_succ_cons, List.drop_zero,
      List.take_succ_cons, List.take_zero]
    exact ⟨trivial, rfl⟩
  · have hkLt : k < bs.length := by omega
    have hLt : UInt32.ofNat k < UInt32.ofNat bs.length := by
      change (UInt32.ofNat k).toNat < (UInt32.ofNat bs.length).toNat
      rw [UInt32.toNat_ofNat_of_lt' (by omega), UInt32.toNat_ofNat_of_lt' (by omega)]; exact hkLt
    rw [ite_eq_left (by simp [hLt])]
    have hSrcK : (srcBase + UInt32.ofNat (4 * k)).toNat = arr.toNat + headerBytes + 4 * k := by
      rw [UInt32.toNat_add, hSrcBaseNat, UInt32.toNat_ofNat_of_lt' (by omega),
        Nat.mod_eq_of_lt (by omega)]
    have hDstK : (dstBase + UInt32.ofNat k).toNat = newAddr.toNat + headerBytes + k := by
      rw [UInt32.toNat_add, hDstBaseNat, UInt32.toNat_ofNat_of_lt' (by omega),
        Nat.mod_eq_of_lt (by omega)]
    have hInSrcK : ¬ ((srcBase + UInt32.ofNat (4 * k)).toNat + (0 : UInt32).toNat + 4 >
        (packBytesMem b1.mem dstBase bs k).pages * 65536) := by
      rw [packBytesMem_pages, hSrcK]; unfold wasmPageBytes at hInArrSlots; simp; omega
    have hInDstK : ¬ ((dstBase + UInt32.ofNat k).toNat + (0 : UInt32).toNat + 1 >
        (packBytesMem b1.mem dstBase bs k).pages * 65536) := by
      rw [packBytesMem_pages, hDstK]; unfold wasmPageBytes at hInNewData; simp; omega
    have hReadSlot : (packBytesMem b1.mem dstBase bs k).read32 (srcBase + UInt32.ofNat (4 * k)) =
        UInt32.ofNat (2 * (bs[k]'hkLt).toNat + 1) := by
      have hSame : (packBytesMem b1.mem dstBase bs k).read32 (srcBase + UInt32.ofNat (4 * k)) =
          b1.mem.read32 (srcBase + UInt32.ofNat (4 * k)) := by
        unfold Wasm.Mem.read32 packBytesMem; dsimp only
        have hOut : ∀ j < 4, ¬ (dstBase.toNat ≤ (srcBase + UInt32.ofNat (4 * k)).toNat + j ∧
            (srcBase + UInt32.ofNat (4 * k)).toNat + j < dstBase.toNat + k) := fun j hj => by
          rw [hSrcK, hDstBaseNat]; omega
        rw [ite_eq_right (by simpa using hOut 0 (by decide)),
            ite_eq_right (hOut 1 (by decide)),
            ite_eq_right (hOut 2 (by decide)),
            ite_eq_right (hOut 3 (by decide))]
      rw [hSame]; exact hSlots k hkLt
    simp only [Wasm.wp_localGet_cons, Wasm.Locals.get, Wasm.wp_load32_cons, ite_eq_right hInSrcK,
      UInt32.add_zero, hReadSlot, Wasm.wp_localSet_cons, Wasm.Locals.set?,
      List.length_cons, List.length_nil,
      show ¬ (3 < 1) by decide, show 3 < 1 + 10 by decide,
      show ¬ (4 < 1) by decide, show 4 < 1 + 10 by decide,
      show ¬ (6 < 1) by decide, show 6 < 1 + 10 by decide, ↓reduceIte,
      List.getElem?_cons_zero, List.getElem?_cons_succ, List.set_cons_zero, List.set_cons_succ,
      show 3 - 1 = 2 by decide, show 4 - 1 = 3 by decide, show 6 - 1 = 5 by decide]
    refine Wasm.wp_call_tw (hUnbox _ (bs[k]'hkLt) [.i32 (dstBase + UInt32.ofNat k)]) ?_
    rintro st' vs' ⟨rfl, rfl⟩
    have hByteRt : (bs[k]'hkLt).toUInt32.toUInt8 = bs.getD k 0 := by
      rw [show (bs[k]'hkLt).toUInt32.toUInt8 = bs[k]'hkLt from by apply UInt8.toNat_inj.mp; simp]
      rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hkLt]; rfl
    have hStep := packBytesMem_step b1.mem dstBase bs (k := k) (by rw [hDstBaseNat]; omega)
    have hNextSrc : UInt32.ofNat target.semanticSlotBytes + (srcBase + UInt32.ofNat (4 * k)) =
        srcBase + UInt32.ofNat (4 * (k + 1)) := by
      have hSlot4 : target.semanticSlotBytes = 4 := rfl
      rw [hSlot4]; apply UInt32.toNat_inj.mp
      rw [UInt32.toNat_add, hSrcK, UInt32.toNat_add, hSrcBaseNat,
        show (UInt32.ofNat 4).toNat = 4 by decide, UInt32.toNat_ofNat_of_lt' (by omega),
        Nat.mod_eq_of_lt (by omega), Nat.mod_eq_of_lt (by omega)]; omega
    have hNextDst : (1 : UInt32) + (dstBase + UInt32.ofNat k) = dstBase + UInt32.ofNat (k + 1) := by
      apply UInt32.toNat_inj.mp
      rw [UInt32.toNat_add, hDstK, UInt32.toNat_add, hDstBaseNat,
        show (1 : UInt32).toNat = 1 by decide, UInt32.toNat_ofNat_of_lt' (by omega),
        Nat.mod_eq_of_lt (by omega), Nat.mod_eq_of_lt (by omega)]; omega
    have hNextK : (1 : UInt32) + UInt32.ofNat k = UInt32.ofNat (k + 1) := by
      apply UInt32.toNat_inj.mp
      rw [UInt32.toNat_add, UInt32.toNat_ofNat_of_lt' (by omega), UInt32.toNat_ofNat_of_lt' (by omega),
        show (1 : UInt32).toNat = 1 by decide, Nat.mod_eq_of_lt (by omega)]; omega
    simp only [Wasm.wp_store8_cons, ite_eq_right hInDstK, UInt32.add_zero, hByteRt, hStep,
      Wasm.wp_localGet_cons, Wasm.Locals.get, Wasm.wp_const_cons, Wasm.wp_add_cons,
      hNextSrc, hNextDst, hNextK, Wasm.wp_localSet_cons, Wasm.Locals.set?, Wasm.wp_br_cons,
      List.length_cons, List.length_nil,
      show ¬ (3 < 1) by decide, show 3 < 1 + 10 by decide,
      show ¬ (4 < 1) by decide, show 4 < 1 + 10 by decide,
      show ¬ (5 < 1) by decide, show 5 < 1 + 10 by decide, ↓reduceIte,
      List.getElem?_cons_zero, List.getElem?_cons_succ, List.set_cons_zero, List.set_cons_succ,
      show 3 - 1 = 2 by decide, show 4 - 1 = 3 by decide, show 5 - 1 = 4 by decide]
    refine ⟨⟨k + 1, UInt32.ofNat (2 * (bs[k]'hkLt).toNat + 1), by omega, rfl, rfl⟩, ?_⟩
    dsimp only [μ, List.getElem?_cons_zero, List.getElem?_cons_succ]
    rw [UInt32.toNat_ofNat_of_lt' (by omega), UInt32.toNat_ofNat_of_lt' (by omega)]
    omega

/-! ## Section 6: Payload & disjoint-heap frame preservation + full-pipeline shipping -/

/-- Disjoint-region byte preservation for `mem.write8`: every byte at `x ≠ addr.toNat` is unchanged. -/
theorem bytes_frame_write8 (mem : Wasm.Mem) (addr : UInt32) (v : UInt8)
    {base len : Nat} {bs : List UInt8}
    (hRel : ∀ i < len, mem.bytes (base + i) = bs.getD i 0)
    (hDisj : addr.toNat < base ∨ base + len ≤ addr.toNat) :
    ∀ i < len, (mem.write8 addr v).bytes (base + i) = bs.getD i 0 := by
  intro i hi
  rw [mem_write8_bytes_eq, ite_eq_right (by omega)]
  exact hRel i hi

/-- In-place `ByteArray.push` establishes the payload bytes `bs ++ [v]` at `[base, base + bs.length + 1)`
and leaves all bytes outside `{base + bs.length}` (and header word `aux1`) unchanged. -/
theorem bytes_push_inPlace (mem : Wasm.Mem) (dest : UInt32) (bs : List UInt8) (v : UInt8)
    (hU32 : dest.toNat + headerBytes + bs.length < UInt32.size)
    (hRel : ∀ i < bs.length, mem.bytes (dest.toNat + headerBytes + i) = bs.getD i 0) :
    let m' := (mem.write8 (dest + UInt32.ofNat headerBytes + UInt32.ofNat bs.length) v).write32
      (dest + UInt32.ofNat headerAux1Offset) (UInt32.ofNat (bs.length + 1))
    (∀ i < bs.length + 1, m'.bytes (dest.toNat + headerBytes + i) = (bs ++ [v]).getD i 0) ∧
    (∀ x, (x < dest.toNat ∨ dest.toNat + headerBytes + bs.length + 1 ≤ x) →
      m'.bytes x = mem.bytes x) := by
  have hU : UInt32.size = 4294967296 := rfl
  have hB : headerBytes = 32 := rfl
  have hAux1 : (dest + UInt32.ofNat headerAux1Offset).toNat = dest.toNat + headerAux1Offset := by
    rw [UInt32.toNat_add, UInt32.toNat_ofNat_of_lt' (by unfold headerAux1Offset; omega),
      Nat.mod_eq_of_lt (by unfold headerAux1Offset; omega)]
  have hWr : (dest + UInt32.ofNat headerBytes + UInt32.ofNat bs.length).toNat =
      dest.toNat + headerBytes + bs.length := by
    have h1 : (dest + UInt32.ofNat headerBytes).toNat = dest.toNat + headerBytes := by
      rw [UInt32.toNat_add, UInt32.toNat_ofNat_of_lt' (by omega), Nat.mod_eq_of_lt (by omega)]
    rw [UInt32.toNat_add, h1, UInt32.toNat_ofNat_of_lt' (by omega), Nat.mod_eq_of_lt (by omega)]
  constructor
  · intro i hi
    rw [mem_write32_bytes_eq, hAux1, ite_eq_right (by unfold headerAux1Offset; omega),
      mem_write8_bytes_eq, hWr]
    by_cases hEnd : i = bs.length
    · subst hEnd
      rw [ite_eq_left rfl, List.getD_eq_getElem?_getD,
        List.getElem?_append_right le_rfl, Nat.sub_self]; rfl
    · rw [ite_eq_right (by omega), hRel i (by omega), List.getD_eq_getElem?_getD,
        List.getD_eq_getElem?_getD, List.getElem?_append_left (by omega)]
  · intro x hOut
    rw [mem_write32_bytes_eq, hAux1, ite_eq_right (by unfold headerAux1Offset; omega),
      mem_write8_bytes_eq, hWr, ite_eq_right (by omega)]

/-- In-place `ByteArray.usetUInt32LE` establishes the exact byte payload `wasmUsetUInt32LE bs idx v`
while preserving all bytes outside `[dest + headerBytes + idx, dest + headerBytes + idx + 4)`. -/
theorem bytes_usetUInt32LE (mem : Wasm.Mem) (dest : UInt32) (bs : List UInt8)
    (idx : Nat) (v : UInt32)
    (_hBound : idx + 4 ≤ bs.length)
    (hU32 : dest.toNat + headerBytes + idx ≤ UInt32.size - 4)
    (hRel : ∀ i < bs.length, mem.bytes (dest.toNat + headerBytes + i) = bs.getD i 0) :
    let m' := mem.write32 (dest + UInt32.ofNat headerBytes + UInt32.ofNat idx) v
    (∀ i < bs.length, m'.bytes (dest.toNat + headerBytes + i) =
      (wasmUsetUInt32LE bs idx v).getD i 0) ∧
    (∀ x, (x < dest.toNat + headerBytes + idx ∨ dest.toNat + headerBytes + idx + 4 ≤ x) →
      m'.bytes x = mem.bytes x) := by
  have hU : UInt32.size = 4294967296 := rfl
  have hB : headerBytes = 32 := rfl
  have hWr : (dest + UInt32.ofNat headerBytes + UInt32.ofNat idx).toNat =
      dest.toNat + headerBytes + idx := by
    have h1 : (dest + UInt32.ofNat headerBytes).toNat = dest.toNat + headerBytes := by
      rw [UInt32.toNat_add, UInt32.toNat_ofNat_of_lt' (by omega), Nat.mod_eq_of_lt (by omega)]
    rw [UInt32.toNat_add, h1, UInt32.toNat_ofNat_of_lt' (by omega), Nat.mod_eq_of_lt (by omega)]
  constructor
  · intro i hi
    rw [mem_write32_bytes_eq, hWr, List.getD_eq_getElem?_getD,
      List.getElem?_eq_getElem (by simp [wasmUsetUInt32LE, hi]), Option.getD_some]
    unfold wasmUsetUInt32LE; simp only [List.getElem_ofFn]
    by_cases hIn : idx ≤ i ∧ i < idx + 4
    · rw [ite_eq_left (by omega), ite_eq_left hIn]; congr 1; omega
    · rw [ite_eq_right (by omega), ite_eq_right hIn, hRel i hi,
        List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hi]; rfl
  · intro x hOut
    rw [mem_write32_bytes_eq, hWr, ite_eq_right (by omega)]

/-- In-place `ByteArray.usetUInt64LE` establishes the exact byte payload `wasmUsetUInt64LE bs idx v`
while preserving all bytes outside `[dest + headerBytes + idx, dest + headerBytes + idx + 8)`. -/
theorem bytes_usetUInt64LE (mem : Wasm.Mem) (dest : UInt32) (bs : List UInt8)
    (idx : Nat) (v : UInt64)
    (_hBound : idx + 8 ≤ bs.length)
    (hU32 : dest.toNat + headerBytes + idx ≤ UInt32.size - 8)
    (hRel : ∀ i < bs.length, mem.bytes (dest.toNat + headerBytes + i) = bs.getD i 0) :
    let m' := mem.write64 (dest + UInt32.ofNat headerBytes + UInt32.ofNat idx) v
    (∀ i < bs.length, m'.bytes (dest.toNat + headerBytes + i) =
      (wasmUsetUInt64LE bs idx v).getD i 0) ∧
    (∀ x, (x < dest.toNat + headerBytes + idx ∨ dest.toNat + headerBytes + idx + 8 ≤ x) →
      m'.bytes x = mem.bytes x) := by
  have hU : UInt32.size = 4294967296 := rfl
  have hB : headerBytes = 32 := rfl
  have hWr : (dest + UInt32.ofNat headerBytes + UInt32.ofNat idx).toNat =
      dest.toNat + headerBytes + idx := by
    have h1 : (dest + UInt32.ofNat headerBytes).toNat = dest.toNat + headerBytes := by
      rw [UInt32.toNat_add, UInt32.toNat_ofNat_of_lt' (by omega), Nat.mod_eq_of_lt (by omega)]
    rw [UInt32.toNat_add, h1, UInt32.toNat_ofNat_of_lt' (by omega), Nat.mod_eq_of_lt (by omega)]
  constructor
  · intro i hi
    rw [mem_write64_bytes_eq, hWr, List.getD_eq_getElem?_getD,
      List.getElem?_eq_getElem (by simp [wasmUsetUInt64LE, hi]), Option.getD_some]
    unfold wasmUsetUInt64LE; simp only [List.getElem_ofFn]
    by_cases hIn : idx ≤ i ∧ i < idx + 8
    · rw [ite_eq_left (by omega), ite_eq_left hIn]; congr 1; omega
    · rw [ite_eq_right (by omega), ite_eq_right hIn, hRel i hi,
        List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hi]; rfl
  · intro x hOut
    rw [mem_write64_bytes_eq, hWr, ite_eq_right (by omega)]

/-- `ByteArray.pushUInt64LE` (BOTH the tight byte-loop `writeBytesLE64` AND the 8-byte fast-slack
`write64` path) establishes the exact logical byte payload `wasmPushUInt64LE bs v cnt` while
preserving all bytes outside the destination `ByteArray` block `[dest, dest + headerBytes + cap)`. -/
theorem bytes_pushUInt64LE_fast (mem : Wasm.Mem) (dest : UInt32) (bs : List UInt8)
    (v : UInt64) (cnt cap : Nat)
    (hCntLe : cnt ≤ 8) (hSlack : bs.length + 8 ≤ cap)
    (hU32 : dest.toNat + headerBytes + bs.length ≤ UInt32.size - 8)
    (hRel : ∀ i < bs.length, mem.bytes (dest.toNat + headerBytes + i) = bs.getD i 0) :
    let m' := (mem.write64 (dest + UInt32.ofNat headerBytes + UInt32.ofNat bs.length) v).write32
      (dest + UInt32.ofNat headerAux1Offset) (UInt32.ofNat (bs.length + cnt))
    (∀ i < bs.length + cnt, m'.bytes (dest.toNat + headerBytes + i) =
      (wasmPushUInt64LE bs v cnt).getD i 0) ∧
    (∀ x, (x < dest.toNat ∨ dest.toNat + headerBytes + cap ≤ x) →
      m'.bytes x = mem.bytes x) := by
  have hU : UInt32.size = 4294967296 := rfl
  have hB : headerBytes = 32 := rfl
  have hAux1 : (dest + UInt32.ofNat headerAux1Offset).toNat = dest.toNat + headerAux1Offset := by
    rw [UInt32.toNat_add, UInt32.toNat_ofNat_of_lt' (by unfold headerAux1Offset; omega),
      Nat.mod_eq_of_lt (by unfold headerAux1Offset; omega)]
  have hWr : (dest + UInt32.ofNat headerBytes + UInt32.ofNat bs.length).toNat =
      dest.toNat + headerBytes + bs.length := by
    have h1 : (dest + UInt32.ofNat headerBytes).toNat = dest.toNat + headerBytes := by
      rw [UInt32.toNat_add, UInt32.toNat_ofNat_of_lt' (by omega), Nat.mod_eq_of_lt (by omega)]
    rw [UInt32.toNat_add, h1, UInt32.toNat_ofNat_of_lt' (by omega), Nat.mod_eq_of_lt (by omega)]
  constructor
  · intro i hi
    rw [mem_write32_bytes_eq, hAux1, ite_eq_right (by unfold headerAux1Offset; omega),
      mem_write64_bytes_eq, hWr]
    unfold wasmPushUInt64LE
    by_cases hOld : i < bs.length
    · rw [ite_eq_right (by omega), hRel i hOld, List.getD_eq_getElem?_getD,
        List.getD_eq_getElem?_getD, List.getElem?_append_left hOld]
    · rw [ite_eq_left (by omega), List.getD_eq_getElem?_getD,
        List.getElem?_append_right (by omega),
        List.getElem?_eq_getElem (by simp; omega), Option.getD_some, List.getElem_ofFn]
      congr 1; dsimp only; omega
  · intro x hOut
    rw [mem_write32_bytes_eq, hAux1, ite_eq_right (by unfold headerAux1Offset; omega),
      mem_write64_bytes_eq, hWr, ite_eq_right (by omega)]

/-- `ByteArray.copySlice` in-place reuse (`memmoveMem` after `aux1 := newSize`, including
self-overlapping `src = dest`!) establishes the EXACT Lean `ByteArray.copySlice` payload on
`[dest + headerBytes, dest + headerBytes + newSize)` and preserves all bytes outside the
destination block `[dest, dest + headerBytes + newSize)`. -/
theorem bytes_copySlice_reuse (mem : Wasm.Mem) (src dest : UInt32) (srcBA destBA : ByteArray)
    (srcOff destOff len : Nat) (exact : Bool)
    (hInBounds : srcOff ≤ srcBA.data.size)
    (hSrcU32 : src.toNat + headerBytes + srcBA.data.size < UInt32.size)
    (hDstU32 : dest.toNat + headerBytes +
      max destBA.data.size (min destBA.data.size destOff + min (srcBA.data.size - srcOff) len) < UInt32.size)
    (hSrcDest : src = dest ∨
      src.toNat + headerBytes + srcBA.data.size ≤ dest.toNat ∨
      dest.toNat + headerBytes ≤ src.toNat + headerBytes)
    (hSrcRel : ∀ i < srcBA.data.size, mem.bytes (src.toNat + headerBytes + i) = srcBA.data.toList.getD i 0)
    (hDstRel : ∀ i < destBA.data.size, mem.bytes (dest.toNat + headerBytes + i) = destBA.data.toList.getD i 0) :
    let copyLen := min (srcBA.data.size - srcOff) len
    let dOff := min destBA.data.size destOff
    let newSize := max destBA.data.size (dOff + copyLen)
    let m0 := mem.write32 (dest + UInt32.ofNat headerAux1Offset) (UInt32.ofNat newSize)
    let m' := memmoveMem m0
      (UInt32.ofNat dOff + (UInt32.ofNat headerBytes + dest))
      (UInt32.ofNat srcOff + (UInt32.ofNat headerBytes + src))
      copyLen
    (∀ i < newSize, m'.bytes (dest.toNat + headerBytes + i) =
      (ByteArray.copySlice srcBA srcOff destBA destOff len exact).data.toList.getD i 0) ∧
    (∀ x, (x < dest.toNat ∨ dest.toNat + headerBytes + newSize ≤ x) →
      m'.bytes x = mem.bytes x) := by
  have hU : UInt32.size = 4294967296 := rfl
  have hB : headerBytes = 32 := rfl
  have hSrcLen : srcBA.data.toList.length = srcBA.data.size := Array.length_toList
  have hDstLen : destBA.data.toList.length = destBA.data.size := Array.length_toList
  have hSrcSz : srcBA.size = srcBA.data.size := rfl
  have hDstSz : destBA.size = destBA.data.size := rfl
  have hAux1 : (dest + UInt32.ofNat headerAux1Offset).toNat = dest.toNat + headerAux1Offset := by
    rw [UInt32.toNat_add, UInt32.toNat_ofNat_of_lt' (by unfold headerAux1Offset; omega),
      Nat.mod_eq_of_lt (by unfold headerAux1Offset; omega)]
  set copyLen := min (srcBA.data.size - srcOff) len
  set dOff := min destBA.data.size destOff
  set newSize := max destBA.data.size (dOff + copyLen)
  have hDstPtr : (UInt32.ofNat dOff + (UInt32.ofNat headerBytes + dest)).toNat =
      dest.toNat + headerBytes + dOff := by
    have h1 : (UInt32.ofNat headerBytes + dest).toNat = dest.toNat + headerBytes := by
      rw [UInt32.toNat_add, UInt32.toNat_ofNat_of_lt' (by omega), Nat.mod_eq_of_lt (by omega)]; omega
    rw [UInt32.toNat_add, h1, UInt32.toNat_ofNat_of_lt' (by omega), Nat.mod_eq_of_lt (by omega)]; omega
  have hSrcPtr : (UInt32.ofNat srcOff + (UInt32.ofNat headerBytes + src)).toNat =
      src.toNat + headerBytes + srcOff := by
    have h1 : (UInt32.ofNat headerBytes + src).toNat = src.toNat + headerBytes := by
      rw [UInt32.toNat_add, UInt32.toNat_ofNat_of_lt' (by omega), Nat.mod_eq_of_lt (by omega)]; omega
    rw [UInt32.toNat_add, h1, UInt32.toNat_ofNat_of_lt' (by omega), Nat.mod_eq_of_lt (by omega)]; omega
  constructor
  · intro i hi
    rw [wasmCopySlice_eq_byteArray_copySlice]
    unfold wasmCopySlice
    rw [hSrcLen, hDstLen, ite_eq_right (by omega)]
    rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem (by simp; omega), Option.getD_some,
      List.getElem_ofFn]
    unfold memmoveMem; dsimp only
    rw [hDstPtr, hSrcPtr]
    by_cases hMid : dOff ≤ i ∧ i < dOff + copyLen
    · rw [ite_eq_left (by omega), ite_eq_left (by omega)]
      rw [mem_write32_bytes_eq, hAux1]
      have hNotAux : ¬ (dest.toNat + headerAux1Offset ≤ src.toNat + headerBytes + srcOff +
          (dest.toNat + headerBytes + i - (dest.toNat + headerBytes + dOff)) ∧
          src.toNat + headerBytes + srcOff +
            (dest.toNat + headerBytes + i - (dest.toNat + headerBytes + dOff)) <
          dest.toNat + headerAux1Offset + 4) := by
        rcases hSrcDest with rfl | hL | hR <;> (unfold headerAux1Offset; omega)
      rw [ite_eq_right hNotAux]
      rw [show src.toNat + headerBytes + srcOff + (dest.toNat + headerBytes + i - (dest.toNat + headerBytes + dOff)) =
        src.toNat + headerBytes + (srcOff + (i - dOff)) by omega]
      exact hSrcRel (srcOff + (i - dOff)) (by omega)
    · rw [ite_eq_right (by omega), ite_eq_right (by omega)]
      rw [mem_write32_bytes_eq, hAux1, ite_eq_right (by unfold headerAux1Offset; omega)]
      exact hDstRel i (by omega)
  · intro x hOut
    unfold memmoveMem; dsimp only
    rw [hDstPtr, ite_eq_right (by omega), mem_write32_bytes_eq, hAux1,
      ite_eq_right (by unfold headerAux1Offset; omega)]

/-- `ByteArray.copySlice` fresh-allocation copy (`memmoveMem` of `dest`, then `memmoveMem` of
`src` slice onto fresh `newAddr`) establishes the EXACT Lean `ByteArray.copySlice` payload on
`[newAddr + headerBytes, newAddr + headerBytes + newSize)` and preserves all bytes outside
`[newAddr + headerBytes, newAddr + headerBytes + newSize)`. -/
theorem bytes_copySlice_copy (mem : Wasm.Mem) (src dest newAddr : UInt32)
    (srcBA destBA : ByteArray) (srcOff destOff len : Nat) (exact : Bool)
    (hInBounds : srcOff ≤ srcBA.data.size)
    (hSrcU32 : src.toNat + headerBytes + srcBA.data.size < UInt32.size)
    (hDstU32 : dest.toNat + headerBytes + destBA.data.size < UInt32.size)
    (hNewU32 : newAddr.toNat + headerBytes +
      max destBA.data.size (min destBA.data.size destOff + min (srcBA.data.size - srcOff) len) < UInt32.size)
    (hSrcDisj : src.toNat + headerBytes + srcBA.data.size ≤ newAddr.toNat + headerBytes ∨
      newAddr.toNat + headerBytes + destBA.data.size ≤ src.toNat + headerBytes)
    (hSrcRel : ∀ i < srcBA.data.size, mem.bytes (src.toNat + headerBytes + i) = srcBA.data.toList.getD i 0)
    (hDstRel : ∀ i < destBA.data.size, mem.bytes (dest.toNat + headerBytes + i) = destBA.data.toList.getD i 0) :
    let copyLen := min (srcBA.data.size - srcOff) len
    let dOff := min destBA.data.size destOff
    let newSize := max destBA.data.size (dOff + copyLen)
    let m1 := memmoveMem mem (UInt32.ofNat headerBytes + newAddr)
      (UInt32.ofNat headerBytes + dest) destBA.data.size
    let m2 := memmoveMem m1 (UInt32.ofNat dOff + (UInt32.ofNat headerBytes + newAddr))
      (UInt32.ofNat srcOff + (UInt32.ofNat headerBytes + src)) copyLen
    (∀ i < newSize, m2.bytes (newAddr.toNat + headerBytes + i) =
      (ByteArray.copySlice srcBA srcOff destBA destOff len exact).data.toList.getD i 0) ∧
    (∀ x, (x < newAddr.toNat + headerBytes ∨ newAddr.toNat + headerBytes + newSize ≤ x) →
      m2.bytes x = mem.bytes x) := by
  have hU : UInt32.size = 4294967296 := rfl
  have hB : headerBytes = 32 := rfl
  have hSrcLen : srcBA.data.toList.length = srcBA.data.size := Array.length_toList
  have hDstLen : destBA.data.toList.length = destBA.data.size := Array.length_toList
  have hSrcSz : srcBA.size = srcBA.data.size := rfl
  have hDstSz : destBA.size = destBA.data.size := rfl
  set copyLen := min (srcBA.data.size - srcOff) len
  set dOff := min destBA.data.size destOff
  set newSize := max destBA.data.size (dOff + copyLen)
  have hNewBase : (UInt32.ofNat headerBytes + newAddr).toNat = newAddr.toNat + headerBytes := by
    rw [UInt32.toNat_add, UInt32.toNat_ofNat_of_lt' (by omega), Nat.mod_eq_of_lt (by omega)]; omega
  have hDstBase : (UInt32.ofNat headerBytes + dest).toNat = dest.toNat + headerBytes := by
    rw [UInt32.toNat_add, UInt32.toNat_ofNat_of_lt' (by omega), Nat.mod_eq_of_lt (by omega)]; omega
  have hSrcBase : (UInt32.ofNat headerBytes + src).toNat = src.toNat + headerBytes := by
    rw [UInt32.toNat_add, UInt32.toNat_ofNat_of_lt' (by omega), Nat.mod_eq_of_lt (by omega)]; omega
  have hNewOff : (UInt32.ofNat dOff + (UInt32.ofNat headerBytes + newAddr)).toNat =
      newAddr.toNat + headerBytes + dOff := by
    rw [UInt32.toNat_add, hNewBase, UInt32.toNat_ofNat_of_lt' (by omega), Nat.mod_eq_of_lt (by omega)]; omega
  have hSrcOff : (UInt32.ofNat srcOff + (UInt32.ofNat headerBytes + src)).toNat =
      src.toNat + headerBytes + srcOff := by
    rw [UInt32.toNat_add, hSrcBase, UInt32.toNat_ofNat_of_lt' (by omega), Nat.mod_eq_of_lt (by omega)]; omega
  constructor
  · intro i hi
    rw [wasmCopySlice_eq_byteArray_copySlice]
    unfold wasmCopySlice
    rw [hSrcLen, hDstLen, ite_eq_right (by omega)]
    rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem (by simp; omega), Option.getD_some,
      List.getElem_ofFn]
    unfold memmoveMem; dsimp only
    rw [hNewOff, hSrcOff, hNewBase, hDstBase]
    by_cases hMid : dOff ≤ i ∧ i < dOff + copyLen
    · conv_rhs => rw [ite_eq_left hMid]
      rw [ite_eq_left (by omega)]
      have hNotInM1 : ¬ (newAddr.toNat + headerBytes ≤ src.toNat + headerBytes + srcOff +
            (newAddr.toNat + headerBytes + i - (newAddr.toNat + headerBytes + dOff)) ∧
          src.toNat + headerBytes + srcOff +
            (newAddr.toNat + headerBytes + i - (newAddr.toNat + headerBytes + dOff)) <
          newAddr.toNat + headerBytes + destBA.data.size) := by
        rcases hSrcDisj with hL | hR <;> omega
      rw [ite_eq_right hNotInM1]
      rw [show src.toNat + headerBytes + srcOff + (newAddr.toNat + headerBytes + i - (newAddr.toNat + headerBytes + dOff)) =
        src.toNat + headerBytes + (srcOff + (i - dOff)) by omega]
      exact hSrcRel (srcOff + (i - dOff)) (by omega)
    · conv_rhs => rw [ite_eq_right hMid]
      rw [ite_eq_right (by omega)]
      rw [ite_eq_left (by omega)]
      rw [show dest.toNat + headerBytes + (newAddr.toNat + headerBytes + i - (newAddr.toNat + headerBytes)) =
        dest.toNat + headerBytes + i by omega]
      exact hDstRel i (by omega)
  · intro x hOut
    unfold memmoveMem; dsimp only
    rw [hNewOff, hNewBase, ite_eq_right (by omega), ite_eq_right (by omega)]

/-- `ByteArray.mk` (`packBytesMem`) establishes the exact `bs` payload on `[dst, dst + bs.length)`
and preserves all bytes outside `[dst, dst + bs.length)`. -/
theorem bytes_mk (mem : Wasm.Mem) (dst : UInt32) (bs : List UInt8)
    (_hU32 : dst.toNat + bs.length ≤ UInt32.size) :
    let m' := packBytesMem mem dst bs bs.length
    (∀ i < bs.length, m'.bytes (dst.toNat + i) = bs.getD i 0) ∧
    (∀ x, (x < dst.toNat ∨ dst.toNat + bs.length ≤ x) → m'.bytes x = mem.bytes x) := by
  constructor
  · intro i hi
    unfold packBytesMem; dsimp only
    rw [ite_eq_left (by omega)]
    rw [show dst.toNat + i - dst.toNat = i by omega]
  · intro x hOut
    unfold packBytesMem; dsimp only
    rw [ite_eq_right (by omega)]

/-! ### Full-pipeline shipping (`applyStepsPlanned` → `pruneToExports` → `installBounds`/`reserveRange`) -/

mutual
private def noGlobalsBA : List Fir.Wasm.Instruction → Bool
  | [] => true
  | i :: rest => noGlobalsOneBA i && noGlobalsBA rest

private def noGlobalsOneBA : Fir.Wasm.Instruction → Bool
  | .globalGet _ _ => false
  | .globalSet _ _ => false
  | .block _ b => noGlobalsBA b
  | .loop _ b => noGlobalsBA b
  | .ifElse a b => noGlobalsBA a && noGlobalsBA b
  | _ => true
end

mutual
private theorem still_of_noGlobalsBA : ∀ p : List Fir.Wasm.Instruction, noGlobalsBA p = true → Still p
  | [], _ => fun _ => by rw [FirTalos.Linker.regl]
  | i :: rest, h => by
    simp only [noGlobalsBA, Bool.and_eq_true] at h
    exact fun ρ => by
      rw [FirTalos.Linker.regl, stillOne_of_noGlobalsOneBA i h.1 ρ, still_of_noGlobalsBA rest h.2 ρ]

private theorem stillOne_of_noGlobalsOneBA : ∀ i : Fir.Wasm.Instruction, noGlobalsOneBA i = true →
    ∀ ρ, FirTalos.Linker.reglOne ρ i = i
  | i, h, ρ => by
    cases i
    case globalGet _ _ => simp [noGlobalsOneBA] at h
    case globalSet _ _ => simp [noGlobalsOneBA] at h
    case block l b =>
      simp only [noGlobalsOneBA] at h
      rw [FirTalos.Linker.reglOne, still_of_noGlobalsBA b h ρ]
    case loop l b =>
      simp only [noGlobalsOneBA] at h
      rw [FirTalos.Linker.reglOne, still_of_noGlobalsBA b h ρ]
    case ifElse a b =>
      simp only [noGlobalsOneBA, Bool.and_eq_true] at h
      rw [FirTalos.Linker.reglOne, still_of_noGlobalsBA a h.1 ρ, still_of_noGlobalsBA b h.2 ρ]
    all_goals simp only [FirTalos.Linker.reglOne]
end

private theorem regl_append (ρ : Nat → Nat) (a b : List Fir.Wasm.Instruction) :
    FirTalos.Linker.regl ρ (a ++ b) = FirTalos.Linker.regl ρ a ++ FirTalos.Linker.regl ρ b := by
  induction a with
  | nil => simp [FirTalos.Linker.regl]
  | cons i a ih => simp [FirTalos.Linker.regl, ih]

private theorem oomTrap_place (ρ : Nat → Nat) (g : Nat) :
    FirTalos.Linker.regl ρ (ResidentAllocator.oomTrapFunction g).body =
      (ResidentAllocator.oomTrapFunction (ρ g)).body := by
  simp [ResidentAllocator.oomTrapFunction, FirTalos.Linker.regl, FirTalos.Linker.reglOne]

open private trapWhenTrue requireAligned pagesForEnd from Fir.Wasm.Emit.ResidentAllocator in
private theorem allocate_place (ρ : Nat → Nat) (g : Nat) :
    FirTalos.Linker.regl ρ (ResidentAllocator.allocateFunction g).body =
      (ResidentAllocator.allocateFunction (ρ g)).body := by
  have hReuse : Still ResidentAllocator.reuseSearchBody := still_of_noGlobalsBA _ (by decide)
  simp only [ResidentAllocator.allocateFunction, ResidentAllocator.oomWhenTrue,
    trapWhenTrue, requireAligned, pagesForEnd, List.cons_append, List.nil_append]
  simp only [regl_append, hReuse ρ, FirTalos.Linker.regl, FirTalos.Linker.reglOne]

private theorem free_of_simple_ba (n : Name) (s : String) (hEq : n = .str .anonymous s)
    (h1 : Name.str .anonymous s ≠ ResidentAllocator.rewindName)
    (h2 : Name.str .anonymous s ≠ ResidentPanicReport.appendBoundsName)
    (h3 : (([`fir_ext_Array_get!InternalBorrowed, `fir_ext_Array_get!Internal, `fir_ext_Array_set!,
      `fir_ext_Array_get!InternalBorrowed, `fir_ext_Array_get!Internal, `fir_ext_Array_set!] : List Name).all
      fun g => g != .str .anonymous s) = true) :
    Free n := by
  rw [hEq]
  refine ⟨h1, h2, fun g hg => ?_⟩
  have hMem : g.name ∈ ResidentArray.boundsFunctions.map (·.name) := Array.mem_map_of_mem hg
  rw [LinkerStringPosRaw.arrayBoundsNames_eq] at hMem
  have hMemL : g.name ∈ [`fir_ext_Array_get!InternalBorrowed, `fir_ext_Array_get!Internal, `fir_ext_Array_set!,
      `fir_ext_Array_get!InternalBorrowed, `fir_ext_Array_get!Internal, `fir_ext_Array_set!] := by
    simpa using hMem
  have h4 := List.all_eq_true.mp h3 g.name hMemL
  simpa [bne_iff_ne] using h4

/-- Pure wide-read `ByteArray` group (`ugetUInt32LE` and `ugetUInt64LE`): completely
self-contained, `Settled`, `Still`, `Free`, ships unchanged through the entire linker,
dead-code pruner, and panic-report passes. -/
def byteArrayWideReadGroup : List Fir.Wasm.Function :=
  [ugetUInt32LETrusted, ugetUInt64LETrusted]

theorem byteArrayWideReadGroup_group : Group byteArrayWideReadGroup := by
  intro f hf
  simp only [byteArrayWideReadGroup, List.mem_cons, List.not_mem_nil, or_false] at hf
  rcases hf with rfl | rfl
  · exact ⟨ugetUInt32LETrusted_invariants.1, ugetUInt32LETrusted_invariants.2.2.2.imp (fun _ h => h.elim) _⟩
  · exact ⟨ugetUInt64LETrusted_invariants.1, ugetUInt64LETrusted_invariants.2.2.2.imp (fun _ h => h.elim) _⟩

theorem byteArrayWideReadGroup_ships
    {d : ResidentPanicReport.Descriptor} {m linked pruned out : Fir.Wasm.Module}
    {n : Nat} {steps : List ResidentLinker.Step} {pending : Array ResidentLinker.Step}
    {exports : Array Name}
    (hHas : Has m.functions byteArrayWideReadGroup)
    (hPlan : applyStepsPlanned n steps pending m = .ok linked)
    (hPrune : ResidentDeadCode.pruneToExports linked exports false = .ok pruned)
    (hLast : ResidentPanicReport.reserveRange d (ResidentPanicReport.installBounds d pruned) = .ok out) :
    Kept out.functions byteArrayWideReadGroup := by
  have hLinked : Has linked.functions byteArrayWideReadGroup :=
    HelperStays.planned_keeps n byteArrayWideReadGroup_group steps pending m linked hPlan hHas
  have hStill : ∀ f ∈ byteArrayWideReadGroup, Still f.body := by
    intro f hf
    simp only [byteArrayWideReadGroup, List.mem_cons, List.not_mem_nil, or_false] at hf
    rcases hf with rfl | rfl <;> exact still_of_noGlobalsBA _ (by decide)
  have hFree : ∀ f ∈ byteArrayWideReadGroup, Free f.name := by
    intro f hf
    simp only [byteArrayWideReadGroup, List.mem_cons, List.not_mem_nil, or_false] at hf
    rcases hf with rfl | rfl
    · exact free_of_simple_ba _ "fir_ext_ByteArray_ugetUInt32LE"
        (byteArrayExtName_eq "ugetUInt32LE" (by decide) (by decide) (by decide) (by decide) (by decide))
        (by decide) (by decide) (by decide)
    · exact free_of_simple_ba _ "fir_ext_ByteArray_ugetUInt64LE"
        (byteArrayExtName_eq "ugetUInt64LE" (by decide) (by decide) (by decide) (by decide) (by decide))
        (by decide) (by decide) (by decide)
  exact CoreHelperStays.kept_post_link_free
    (CoreHelperStays.kept_prune_still hLinked hStill hPrune) hFree hLast

/-- Full-pipeline shipping theorem: EVERY helper in `byteArrayFullGroup g df` (all 6 mutating &
allocating public ops `usetUInt32LE`, `usetUInt64LE`, `push`, `pushUInt64LE`, `copySlice`, `mk`,
plus `expectedAllocation`, `allocate`, `retypeObject`, `copyBytes`, `releaseConsumed`,
`unboxUInt8`, `decrementOnce`, and the 3 allocator helpers `allocate`/`recycle`/`oomTrap`)
survives `applyStepsPlanned`, `ResidentDeadCode.pruneToExports`, `ResidentPanicReport.installBounds`,
and `ResidentPanicReport.reserveRange` (remapping the allocator frontier global `g` to `g'`). -/
theorem byteArrayFullGroup_ships {g n : Nat} {df : Fir.Wasm.Function}
    (hDfName : df.name = ResidentRelease.decrementOnceName)
    (hDfSettled : Settled df)
    (hDfStill : Still df.body)
    (hDfCalls : Calls (fun nm => nm = ResidentRelease.decrementOnceName ∨
      nm = ResidentAllocator.recycleName) df.body)
    {d : ResidentPanicReport.Descriptor} {m linked pruned out : Fir.Wasm.Module}
    {steps : List ResidentLinker.Step} {pending : Array ResidentLinker.Step}
    {exports : Array Name}
    (hHas : Has m.functions (byteArrayFullGroup g df))
    (hPlan : applyStepsPlanned n steps pending m = .ok linked)
    (hPrune : ResidentDeadCode.pruneToExports linked exports false = .ok pruned)
    (hLast : ResidentPanicReport.reserveRange d (ResidentPanicReport.installBounds d pruned) = .ok out) :
    ∃ g', Kept out.functions (byteArrayFullGroup g' df) := by
  have hHasLinked : Has linked.functions (byteArrayFullGroup g df) :=
    byteArrayFullGroup_planned_stays hDfName hDfSettled hDfCalls hHas hPlan
  obtain ⟨live, names, at_, old, new, hPruned⟩ := FirTalos.Linker.prune_shape hPrune
  generalize FirTalos.Linker.place names at_ old new _ = ρ at hPruned
  refine ⟨ρ g, ?_⟩
  have hKeptPruned : Kept pruned.functions (byteArrayFullGroup (ρ g) df) := by
    have key : ∀ f ∈ byteArrayFullGroup g df, ∀ f',
        f'.name = f.name → f'.params = f.params → f'.results = f.results →
        f'.locals = f.locals → f'.body = FirTalos.Linker.regl ρ f.body →
        (∃ h ∈ pruned.functions, h.name = f'.name) → ∃ h ∈ pruned.functions, Same f' h := by
      intro f mem f' hnm hpa hre hlo hbo ⟨h, there, same⟩
      obtain ⟨k, in_, kept⟩ := hHasLinked f mem
      have there' : h ∈ pruned.functions.toList := by simpa using there
      rw [hPruned.functions] at there'
      obtain ⟨h', mem', rfl⟩ := List.mem_map.mp there'
      have alive := (List.mem_filter.mp mem').2
      refine ⟨{ k with body := FirTalos.Linker.regl ρ k.body }, ?_,
        kept.name.trans hnm.symm, kept.params.trans hpa.symm, kept.results.trans hre.symm,
        kept.locals.trans (by rw [hlo]), by rw [hbo]; exact congrArg _ kept.body⟩
      have : { k with body := FirTalos.Linker.regl ρ k.body } ∈ pruned.functions.toList := by
        rw [hPruned.functions]
        refine List.mem_map.mpr ⟨k, List.mem_filter.mpr ⟨by simpa using in_, ?_⟩, rfl⟩
        rw [kept.name, ← hnm, ← same]; exact alive
      simpa using this
    intro f mem
    simp only [byteArrayFullGroup, byteArrayMutGroup, byteArrayCoreGroup, List.mem_append,
      List.mem_cons, List.not_mem_nil, or_false] at mem
    rcases mem with (rfl | rfl | rfl | hEqDf) | ((rfl | rfl | rfl | rfl) |
      (rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl))
    · exact key copySliceTrusted (by simp [byteArrayFullGroup]) _ rfl rfl rfl rfl
        (still_of_noGlobalsBA _ (by decide) ρ).symm
    · exact key ResidentByteArray.mkFunction (by simp [byteArrayFullGroup]) _ rfl rfl rfl rfl
        (still_of_noGlobalsBA _ (by decide) ρ).symm
    · exact key ResidentScalarBox.unboxUInt8Function (by simp [byteArrayFullGroup]) _ rfl rfl rfl rfl
        (CoreHelperStays.unboxUInt8Function_pure.still ρ).symm
    · subst hEqDf
      exact key f (by simp [byteArrayFullGroup]) _ rfl rfl rfl rfl (hDfStill ρ).symm
    · exact key usetUInt32LETrusted (by simp [byteArrayFullGroup, byteArrayMutGroup]) _ rfl rfl rfl rfl
        (still_of_noGlobalsBA _ (by decide) ρ).symm
    · exact key usetUInt64LETrusted (by simp [byteArrayFullGroup, byteArrayMutGroup]) _ rfl rfl rfl rfl
        (still_of_noGlobalsBA _ (by decide) ρ).symm
    · exact key pushTrusted (by simp [byteArrayFullGroup, byteArrayMutGroup]) _ rfl rfl rfl rfl
        (still_of_noGlobalsBA _ (by decide) ρ).symm
    · exact key pushUInt64LETrusted (by simp [byteArrayFullGroup, byteArrayMutGroup]) _ rfl rfl rfl rfl
        (still_of_noGlobalsBA _ (by decide) ρ).symm
    · exact key (ResidentAllocator.allocateFunction g)
        (by simp [byteArrayFullGroup, byteArrayMutGroup, byteArrayCoreGroup]) _ rfl rfl rfl rfl
        (allocate_place ρ g).symm
    · exact key (ResidentAllocator.recycleFunction g)
        (by simp [byteArrayFullGroup, byteArrayMutGroup, byteArrayCoreGroup]) _ rfl rfl rfl rfl
        (HelperStays.recycle_place ρ g).symm
    · exact key (ResidentAllocator.oomTrapFunction g)
        (by simp [byteArrayFullGroup, byteArrayMutGroup, byteArrayCoreGroup]) _ rfl rfl rfl rfl
        (oomTrap_place ρ g).symm
    · exact key ResidentByteArray.expectedAllocationFunction
        (by simp [byteArrayFullGroup, byteArrayMutGroup, byteArrayCoreGroup]) _ rfl rfl rfl rfl
        (still_of_noGlobalsBA _ (by decide) ρ).symm
    · exact key ResidentByteArray.allocateFunction
        (by simp [byteArrayFullGroup, byteArrayMutGroup, byteArrayCoreGroup]) _ rfl rfl rfl rfl
        (still_of_noGlobalsBA _ (by decide) ρ).symm
    · exact key ResidentByteArray.retypeObjectFunction
        (by simp [byteArrayFullGroup, byteArrayMutGroup, byteArrayCoreGroup]) _ rfl rfl rfl rfl
        (still_of_noGlobalsBA _ (by decide) ρ).symm
    · exact key ResidentByteArray.copyBytesFunction
        (by simp [byteArrayFullGroup, byteArrayMutGroup, byteArrayCoreGroup]) _ rfl rfl rfl rfl
        (still_of_noGlobalsBA _ (by decide) ρ).symm
    · exact key releaseConsumedTrusted
        (by simp [byteArrayFullGroup, byteArrayMutGroup, byteArrayCoreGroup]) _ rfl rfl rfl rfl
        (still_of_noGlobalsBA _ (by decide) ρ).symm
  have hFree : ∀ f ∈ byteArrayFullGroup (ρ g) df, Free f.name := by
    intro f hf
    simp only [byteArrayFullGroup, byteArrayMutGroup, byteArrayCoreGroup, List.mem_append,
      List.mem_cons, List.not_mem_nil, or_false] at hf
    rcases hf with (rfl | rfl | rfl | rfl) | ((rfl | rfl | rfl | rfl) |
      (rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl))
    · exact free_of_simple_ba _ "fir_ext_ByteArray_copySlice"
        (byteArrayExtName_eq "copySlice" (by decide) (by decide) (by decide) (by decide) (by decide))
        (by decide) (by decide) (by decide)
    · exact free_of_simple_ba _ "fir_ext_ByteArray_mk"
        (byteArrayExtName_eq "mk" (by decide) (by decide) (by decide) (by decide) (by decide))
        (by decide) (by decide) (by decide)
    · exact CoreHelperStays.unboxUInt8Function_pure.free
    · exact free_of_simple_ba _ "fir_dec_once" hDfName (by decide) (by decide) (by decide)
    · exact free_of_simple_ba _ "fir_ext_ByteArray_usetUInt32LE"
        (byteArrayExtName_eq "usetUInt32LE" (by decide) (by decide) (by decide) (by decide) (by decide))
        (by decide) (by decide) (by decide)
    · exact free_of_simple_ba _ "fir_ext_ByteArray_usetUInt64LE"
        (byteArrayExtName_eq "usetUInt64LE" (by decide) (by decide) (by decide) (by decide) (by decide))
        (by decide) (by decide) (by decide)
    · exact free_of_simple_ba _ "fir_ext_ByteArray_push"
        (byteArrayExtName_eq "push" (by decide) (by decide) (by decide) (by decide) (by decide))
        (by decide) (by decide) (by decide)
    · exact free_of_simple_ba _ "fir_ext_ByteArray_pushUInt64LE"
        (byteArrayExtName_eq "pushUInt64LE" (by decide) (by decide) (by decide) (by decide) (by decide))
        (by decide) (by decide) (by decide)
    · exact free_of_simple_ba _ "fir_heap_alloc" rfl (by decide) (by decide) (by decide)
    · exact free_of_simple_ba _ "fir_heap_recycle" rfl (by decide) (by decide) (by decide)
    · exact LinkerStringPosRaw.oomTrapFunction_free
    · exact free_of_simple_ba _ "fir_byte_array_expected_allocation" rfl (by decide) (by decide) (by decide)
    · exact free_of_simple_ba _ "fir_byte_array_allocate" rfl (by decide) (by decide) (by decide)
    · exact free_of_simple_ba _ "fir_byte_array_retype_object" rfl (by decide) (by decide) (by decide)
    · exact free_of_simple_ba _ "fir_byte_array_copy_bytes" rfl (by decide) (by decide) (by decide)
    · exact free_of_simple_ba _ "fir_byte_array_release_consumed" rfl (by decide) (by decide) (by decide)
  exact CoreHelperStays.kept_post_link_free hKeptPruned hFree hLast

/-- Exact-size `usetUInt32LE` copy path consuming the linked ByteArray allocator.
The zeroed suffix comes from the allocation, survives the shared `copyBytes`
step, and crosses release only under its explicit byte-frame contract.

Tags: `program-instance`, `retain-control`. -/
theorem usetUInt32LE_copy_allocated_runs {sm : Fir.Wasm.Module} {n : Wasm.Module}
    {fIdx oomIdx allocIdx expIdx heapAllocIdx copyIdx relIdx retIdx : Nat}
    {gf gAlloc gExp gCopy : Wasm.Function}
    {b raw b3 : Wasm.Store Unit} {dest newAddr idx val proof flags rc : UInt32}
    {size cap : Nat} {tail : List Wasm.Value}
    (hClosed : n.imports = [])
    (hOomCall : FirTalos.callIndex? sm (.declaration ResidentAllocator.oomTrapName) = some oomIdx)
    (hAllocCall : FirTalos.callIndex? sm (.declaration ResidentByteArray.allocateName) = some allocIdx)
    (hExpCall : FirTalos.callIndex? sm (.declaration ResidentByteArray.expectedAllocationName) = some expIdx)
    (hHeapAllocCall : FirTalos.callIndex? sm (.declaration ResidentAllocator.allocateName) = some heapAllocIdx)
    (hCopyCall : FirTalos.callIndex? sm (.declaration ResidentByteArray.copyBytesName) = some copyIdx)
    (hRelCall : FirTalos.callIndex? sm (.declaration ResidentByteArray.releaseConsumedName) = some relIdx)
    (hRetCall : FirTalos.callIndex? sm (.declaration ResidentByteArray.retypeObjectName) = some retIdx)
    (hAdapt : FirTalos.function sm usetUInt32LETrusted = .ok gf)
    (hFound : n.funcs[fIdx]? = some gf)
    (hAllocAdapt : FirTalos.function sm ResidentByteArray.allocateFunction = .ok gAlloc)
    (hAllocFound : n.funcs[allocIdx]? = some gAlloc)
    (hExpAdapt : FirTalos.function sm ResidentByteArray.expectedAllocationFunction = .ok gExp)
    (hExpFound : n.funcs[expIdx]? = some gExp)
    (hCopyAdapt : FirTalos.function sm ResidentByteArray.copyBytesFunction = .ok gCopy)
    (hCopyFound : n.funcs[copyIdx]? = some gCopy)
    (hSizeU32 : size < UInt32.size) (hCapU32 : cap < UInt32.size)
    (hSizeLeMax : size ≤ ResidentContainerLayout.maxContainerBytes)
    (hInHdr : dest.toNat + headerBytes ≤ b.mem.pages * wasmPageBytes)
    (hFlags : b.mem.read32 (dest + UInt32.ofNat headerFlagsOffset) = flags)
    (hRc : b.mem.read32 (dest + UInt32.ofNat headerRefCountOffset) = rc)
    (hSz : b.mem.read32 (dest + UInt32.ofNat headerAux1Offset) = UInt32.ofNat size)
    (hCap : b.mem.read32 (dest + UInt32.ofNat headerAux2Offset) = UInt32.ofNat cap)
    (hNoReuse : cap < size ∨ flags ≠ liveFlag ∨ rc ≠ 1)
    (hHeapAllocRun : Wasm.TerminatesWith {} n heapAllocIdx b
      [.i32 (UInt32.ofNat (align8 (headerBytes + size)))]
      (fun st' vs => st' = raw ∧ vs = [.i32 newAddr] ∧
        newAddr.toNat % target.heapAlignment = 0 ∧
        newAddr.toNat + align8 (headerBytes + size) ≤ UInt32.size ∧
        newAddr.toNat + align8 (headerBytes + size) ≤ raw.mem.pages * wasmPageBytes))
    (hSrcFit : (UInt32.ofNat headerBytes + dest).toNat + size ≤
      (byteArrayAllocatedStore raw newAddr size size).mem.pages * wasmPageBytes)
    (hSrcU32 : (UInt32.ofNat headerBytes + dest).toNat + size ≤ UInt32.size)
    (hIdxEnd : idx.toNat + 4 ≤ size)
    (hRelRun : Wasm.TerminatesWith {} n relIdx
      (byteArrayCopiedWrite32Store raw newAddr dest size idx val) [.i32 dest]
      (fun st' vs => st' = b3 ∧ vs = [] ∧
        ∀ i, newAddr.toNat + headerBytes + size ≤ i →
          i < newAddr.toNat + align8 (headerBytes + size) →
          st'.mem.bytes i =
            (byteArrayCopiedWrite32Store raw newAddr dest size idx val).mem.bytes i))
    (hRetRun : Wasm.TerminatesWith {} n retIdx b3 [.i32 newAddr]
      (fun st' vs => st' = b3 ∧ vs = [.i32 newAddr])) :
    Wasm.TerminatesWith {} n fIdx b
      ([.i32 proof, .i32 val, .i32 idx, .i32 dest] ++ tail)
      (fun b' out => b' = b3 ∧ out = .i32 newAddr :: tail ∧
        ∀ i, newAddr.toNat + headerBytes + size ≤ i →
          i < newAddr.toNat + align8 (headerBytes + size) → b'.mem.bytes i = 0) := by
  have hSizePos : 0 < size := by omega
  have ⟨hAllocRun, hCopyRun, _hAligned, hExtentU32, hExtentPages⟩ :=
    byteArrayAllocateExactCopy_runs hClosed hOomCall hAllocCall hExpCall hHeapAllocCall hCopyCall
      hAllocAdapt hAllocFound hExpAdapt hExpFound hCopyAdapt hCopyFound
      hSizePos hSizeLeMax hHeapAllocRun hSrcFit hSrcU32
  let b2 := byteArrayCopiedStore raw newAddr dest size size size
  have hCopyPages : b2.mem.pages = raw.mem.pages := by
    simp [b2, byteArrayCopiedStore, byteArrayAllocatedStore, containerAllocationStore]
  have hInWr : newAddr.toNat + headerBytes + idx.toNat + 4 ≤ b2.mem.pages * wasmPageBytes := by
    rw [hCopyPages]
    calc
      newAddr.toNat + headerBytes + idx.toNat + 4 ≤ newAddr.toNat + (headerBytes + size) := by omega
      _ ≤ newAddr.toNat + align8 (headerBytes + size) := Nat.add_le_add_left (align8_ge _) _
      _ ≤ raw.mem.pages * wasmPageBytes := hExtentPages
  have hWriteEndU32 : newAddr.toNat + headerBytes + idx.toNat + 4 ≤ UInt32.size := by
    calc
      newAddr.toNat + headerBytes + idx.toNat + 4 ≤ newAddr.toNat + (headerBytes + size) := by omega
      _ ≤ newAddr.toNat + align8 (headerBytes + size) := Nat.add_le_add_left (align8_ge _) _
      _ ≤ UInt32.size := hExtentU32
  have hU32Wr : newAddr.toNat + headerBytes + idx.toNat ≤ UInt32.size - 4 := by omega
  have hRelRunFull : Wasm.TerminatesWith {} n relIdx
      { b2 with mem := b2.mem.write32 (newAddr + UInt32.ofNat headerBytes + idx) val }
      [.i32 dest]
      (fun st' vs => st' = b3 ∧ vs = [] ∧
        ∀ i, newAddr.toNat + headerBytes + size ≤ i →
          i < newAddr.toNat + align8 (headerBytes + size) →
          st'.mem.bytes i =
            (byteArrayCopiedWrite32Store raw newAddr dest size idx val).mem.bytes i) := by
    simpa [b2, byteArrayCopiedWrite32Store] using hRelRun
  have hRelRunWeak : Wasm.TerminatesWith {} n relIdx
      { b2 with mem := b2.mem.write32 (newAddr + UInt32.ofNat headerBytes + idx) val }
      [.i32 dest] (fun st' vs => st' = b3 ∧ vs = []) :=
    FirTalos.Concrete.ResidentNat.terminatesWith_conseq hRelRunFull
      (fun _ _ h => ⟨h.1, h.2.1⟩)
  have hCore : Wasm.TerminatesWith {} n fIdx b
      ([.i32 proof, .i32 val, .i32 idx, .i32 dest] ++ tail)
      (fun b' out => b' = b3 ∧ out = .i32 newAddr :: tail) := usetUInt32LE_copy_runs
    (proof := proof) (tail := tail)
    (hClosed := hClosed) (hAllocCall := hAllocCall) (hCopyCall := hCopyCall)
    (hRelCall := hRelCall) (hRetCall := hRetCall) (hAdapt := hAdapt) (hFound := hFound)
    (hSizeU32 := hSizeU32) (hCapU32 := hCapU32) (hInHdr := hInHdr)
    (hFlags := hFlags) (hRc := hRc) (hSz := hSz) (hCap := hCap) (hNoReuse := hNoReuse)
    (hAllocRun := hAllocRun) (hCopyRun := hCopyRun) (hInWr := hInWr) (hU32Wr := hU32Wr)
    (hRelRun := hRelRunWeak) (hRetRun := hRetRun)
  obtain ⟨_, _, hRelPost, _⟩ :=
    FirTalos.Concrete.ResidentNat.terminatesWith_exists_exact hRelRunFull
  rcases hRelPost with ⟨rfl, rfl, hFrame⟩
  have hHeaderLtEnd : headerBytes < align8 (headerBytes + size) := by
    calc
      headerBytes < headerBytes + size := by omega
      _ ≤ align8 (headerBytes + size) := align8_ge _
  have hHeaderBaseNoWrap : headerBytes + newAddr.toNat < UInt32.size := by
    calc
      headerBytes + newAddr.toNat = newAddr.toNat + headerBytes := by omega
      _ < newAddr.toNat + align8 (headerBytes + size) := Nat.add_lt_add_left hHeaderLtEnd _
      _ ≤ UInt32.size := hExtentU32
  have hPtr : (idx + (UInt32.ofNat headerBytes + newAddr)).toNat =
      newAddr.toNat + headerBytes + idx.toNat := by
    have hPtrNoWrap : idx.toNat + (newAddr.toNat + headerBytes) < UInt32.size := by omega
    have h1 : (UInt32.ofNat headerBytes + newAddr).toNat = newAddr.toNat + headerBytes := by
      rw [UInt32.toNat_add, UInt32.toNat_ofNat_of_lt' (by omega), Nat.mod_eq_of_lt hHeaderBaseNoWrap]
      omega
    rw [UInt32.toNat_add, h1, Nat.mod_eq_of_lt hPtrNoWrap]
    omega
  have hPtrEq : idx + (UInt32.ofNat headerBytes + newAddr) =
      newAddr + UInt32.ofNat headerBytes + idx := by
    rw [UInt32.add_comm (UInt32.ofNat headerBytes) newAddr, UInt32.add_comm]
  have hWritePtr : (newAddr + UInt32.ofNat headerBytes + idx).toNat =
      newAddr.toNat + headerBytes + idx.toNat := by
    rw [← hPtrEq, hPtr]
  exact FirTalos.Concrete.ResidentNat.terminatesWith_conseq hCore
    (fun _ _ h => by
      rcases h with ⟨rfl, rfl⟩
      refine ⟨rfl, rfl, ?_⟩
      intro i hStart hEnd
      rw [hFrame i hStart hEnd]
      exact byteArrayCopiedWrite32Store_padding_zero raw newAddr dest idx val size i
        hSizePos hSizeLeMax hExtentU32 hIdxEnd hWritePtr hStart hEnd)

/-- UInt64 counterpart of `usetUInt32LE_copy_allocated_runs`: the exact-size
allocation and copy share the same suffix proof, with an eight-byte write
frame at the release boundary.

Tags: `program-instance`, `retain-control`. -/
theorem usetUInt64LE_copy_allocated_runs {sm : Fir.Wasm.Module} {n : Wasm.Module}
    {fIdx oomIdx allocIdx expIdx heapAllocIdx copyIdx relIdx retIdx : Nat}
    {gf gAlloc gExp gCopy : Wasm.Function}
    {b raw b3 : Wasm.Store Unit} {dest newAddr idx proof flags rc : UInt32} {val : UInt64}
    {size cap : Nat} {tail : List Wasm.Value}
    (hClosed : n.imports = [])
    (hOomCall : FirTalos.callIndex? sm (.declaration ResidentAllocator.oomTrapName) = some oomIdx)
    (hAllocCall : FirTalos.callIndex? sm (.declaration ResidentByteArray.allocateName) = some allocIdx)
    (hExpCall : FirTalos.callIndex? sm (.declaration ResidentByteArray.expectedAllocationName) = some expIdx)
    (hHeapAllocCall : FirTalos.callIndex? sm (.declaration ResidentAllocator.allocateName) = some heapAllocIdx)
    (hCopyCall : FirTalos.callIndex? sm (.declaration ResidentByteArray.copyBytesName) = some copyIdx)
    (hRelCall : FirTalos.callIndex? sm (.declaration ResidentByteArray.releaseConsumedName) = some relIdx)
    (hRetCall : FirTalos.callIndex? sm (.declaration ResidentByteArray.retypeObjectName) = some retIdx)
    (hAdapt : FirTalos.function sm usetUInt64LETrusted = .ok gf)
    (hFound : n.funcs[fIdx]? = some gf)
    (hAllocAdapt : FirTalos.function sm ResidentByteArray.allocateFunction = .ok gAlloc)
    (hAllocFound : n.funcs[allocIdx]? = some gAlloc)
    (hExpAdapt : FirTalos.function sm ResidentByteArray.expectedAllocationFunction = .ok gExp)
    (hExpFound : n.funcs[expIdx]? = some gExp)
    (hCopyAdapt : FirTalos.function sm ResidentByteArray.copyBytesFunction = .ok gCopy)
    (hCopyFound : n.funcs[copyIdx]? = some gCopy)
    (hSizeU32 : size < UInt32.size) (hCapU32 : cap < UInt32.size)
    (hSizeLeMax : size ≤ ResidentContainerLayout.maxContainerBytes)
    (hInHdr : dest.toNat + headerBytes ≤ b.mem.pages * wasmPageBytes)
    (hFlags : b.mem.read32 (dest + UInt32.ofNat headerFlagsOffset) = flags)
    (hRc : b.mem.read32 (dest + UInt32.ofNat headerRefCountOffset) = rc)
    (hSz : b.mem.read32 (dest + UInt32.ofNat headerAux1Offset) = UInt32.ofNat size)
    (hCap : b.mem.read32 (dest + UInt32.ofNat headerAux2Offset) = UInt32.ofNat cap)
    (hNoReuse : cap < size ∨ flags ≠ liveFlag ∨ rc ≠ 1)
    (hHeapAllocRun : Wasm.TerminatesWith {} n heapAllocIdx b
      [.i32 (UInt32.ofNat (align8 (headerBytes + size)))]
      (fun st' vs => st' = raw ∧ vs = [.i32 newAddr] ∧
        newAddr.toNat % target.heapAlignment = 0 ∧
        newAddr.toNat + align8 (headerBytes + size) ≤ UInt32.size ∧
        newAddr.toNat + align8 (headerBytes + size) ≤ raw.mem.pages * wasmPageBytes))
    (hSrcFit : (UInt32.ofNat headerBytes + dest).toNat + size ≤
      (byteArrayAllocatedStore raw newAddr size size).mem.pages * wasmPageBytes)
    (hSrcU32 : (UInt32.ofNat headerBytes + dest).toNat + size ≤ UInt32.size)
    (hIdxEnd : idx.toNat + 8 ≤ size)
    (hRelRun : Wasm.TerminatesWith {} n relIdx
      (byteArrayCopiedWrite64Store raw newAddr dest size idx val) [.i32 dest]
      (fun st' vs => st' = b3 ∧ vs = [] ∧
        ∀ i, newAddr.toNat + headerBytes + size ≤ i →
          i < newAddr.toNat + align8 (headerBytes + size) →
          st'.mem.bytes i =
            (byteArrayCopiedWrite64Store raw newAddr dest size idx val).mem.bytes i))
    (hRetRun : Wasm.TerminatesWith {} n retIdx b3 [.i32 newAddr]
      (fun st' vs => st' = b3 ∧ vs = [.i32 newAddr])) :
    Wasm.TerminatesWith {} n fIdx b
      ([.i32 proof, .i64 val, .i32 idx, .i32 dest] ++ tail)
      (fun b' out => b' = b3 ∧ out = .i32 newAddr :: tail ∧
        ∀ i, newAddr.toNat + headerBytes + size ≤ i →
          i < newAddr.toNat + align8 (headerBytes + size) → b'.mem.bytes i = 0) := by
  have hSizePos : 0 < size := by omega
  have ⟨hAllocRun, hCopyRun, _hAligned, hExtentU32, hExtentPages⟩ :=
    byteArrayAllocateExactCopy_runs hClosed hOomCall hAllocCall hExpCall hHeapAllocCall hCopyCall
      hAllocAdapt hAllocFound hExpAdapt hExpFound hCopyAdapt hCopyFound
      hSizePos hSizeLeMax hHeapAllocRun hSrcFit hSrcU32
  let b2 := byteArrayCopiedStore raw newAddr dest size size size
  have hCopyPages : b2.mem.pages = raw.mem.pages := by
    simp [b2, byteArrayCopiedStore, byteArrayAllocatedStore, containerAllocationStore]
  have hInWr : newAddr.toNat + headerBytes + idx.toNat + 8 ≤ b2.mem.pages * wasmPageBytes := by
    rw [hCopyPages]
    calc
      newAddr.toNat + headerBytes + idx.toNat + 8 ≤ newAddr.toNat + (headerBytes + size) := by omega
      _ ≤ newAddr.toNat + align8 (headerBytes + size) := Nat.add_le_add_left (align8_ge _) _
      _ ≤ raw.mem.pages * wasmPageBytes := hExtentPages
  have hWriteEndU32 : newAddr.toNat + headerBytes + idx.toNat + 8 ≤ UInt32.size := by
    calc
      newAddr.toNat + headerBytes + idx.toNat + 8 ≤ newAddr.toNat + (headerBytes + size) := by omega
      _ ≤ newAddr.toNat + align8 (headerBytes + size) := Nat.add_le_add_left (align8_ge _) _
      _ ≤ UInt32.size := hExtentU32
  have hU32Wr : newAddr.toNat + headerBytes + idx.toNat ≤ UInt32.size - 8 := by omega
  have hRelRunFull : Wasm.TerminatesWith {} n relIdx
      { b2 with mem := b2.mem.write64 (newAddr + UInt32.ofNat headerBytes + idx) val }
      [.i32 dest]
      (fun st' vs => st' = b3 ∧ vs = [] ∧
        ∀ i, newAddr.toNat + headerBytes + size ≤ i →
          i < newAddr.toNat + align8 (headerBytes + size) →
          st'.mem.bytes i =
            (byteArrayCopiedWrite64Store raw newAddr dest size idx val).mem.bytes i) := by
    simpa [b2, byteArrayCopiedWrite64Store] using hRelRun
  have hRelRunWeak : Wasm.TerminatesWith {} n relIdx
      { b2 with mem := b2.mem.write64 (newAddr + UInt32.ofNat headerBytes + idx) val }
      [.i32 dest] (fun st' vs => st' = b3 ∧ vs = []) :=
    FirTalos.Concrete.ResidentNat.terminatesWith_conseq hRelRunFull
      (fun _ _ h => ⟨h.1, h.2.1⟩)
  have hCore : Wasm.TerminatesWith {} n fIdx b
      ([.i32 proof, .i64 val, .i32 idx, .i32 dest] ++ tail)
      (fun b' out => b' = b3 ∧ out = .i32 newAddr :: tail) := usetUInt64LE_copy_runs
    (proof := proof) (tail := tail)
    (hClosed := hClosed) (hAllocCall := hAllocCall) (hCopyCall := hCopyCall)
    (hRelCall := hRelCall) (hRetCall := hRetCall) (hAdapt := hAdapt) (hFound := hFound)
    (hSizeU32 := hSizeU32) (hCapU32 := hCapU32) (hInHdr := hInHdr)
    (hFlags := hFlags) (hRc := hRc) (hSz := hSz) (hCap := hCap) (hNoReuse := hNoReuse)
    (hAllocRun := hAllocRun) (hCopyRun := hCopyRun) (hInWr := hInWr) (hU32Wr := hU32Wr)
    (hRelRun := hRelRunWeak) (hRetRun := hRetRun)
  obtain ⟨_, _, hRelPost, _⟩ :=
    FirTalos.Concrete.ResidentNat.terminatesWith_exists_exact hRelRunFull
  rcases hRelPost with ⟨rfl, rfl, hFrame⟩
  have hHeaderLtEnd : headerBytes < align8 (headerBytes + size) := by
    calc
      headerBytes < headerBytes + size := by omega
      _ ≤ align8 (headerBytes + size) := align8_ge _
  have hHeaderBaseNoWrap : headerBytes + newAddr.toNat < UInt32.size := by
    calc
      headerBytes + newAddr.toNat = newAddr.toNat + headerBytes := by omega
      _ < newAddr.toNat + align8 (headerBytes + size) := Nat.add_lt_add_left hHeaderLtEnd _
      _ ≤ UInt32.size := hExtentU32
  have hPtr : (idx + (UInt32.ofNat headerBytes + newAddr)).toNat =
      newAddr.toNat + headerBytes + idx.toNat := by
    have hPtrNoWrap : idx.toNat + (newAddr.toNat + headerBytes) < UInt32.size := by omega
    have h1 : (UInt32.ofNat headerBytes + newAddr).toNat = newAddr.toNat + headerBytes := by
      rw [UInt32.toNat_add, UInt32.toNat_ofNat_of_lt' (by omega), Nat.mod_eq_of_lt hHeaderBaseNoWrap]
      omega
    rw [UInt32.toNat_add, h1, Nat.mod_eq_of_lt hPtrNoWrap]
    omega
  have hPtrEq : idx + (UInt32.ofNat headerBytes + newAddr) =
      newAddr + UInt32.ofNat headerBytes + idx := by
    rw [UInt32.add_comm (UInt32.ofNat headerBytes) newAddr, UInt32.add_comm]
  have hWritePtr : (newAddr + UInt32.ofNat headerBytes + idx).toNat =
      newAddr.toNat + headerBytes + idx.toNat := by
    rw [← hPtrEq, hPtr]
  exact FirTalos.Concrete.ResidentNat.terminatesWith_conseq hCore
    (fun _ _ h => by
      rcases h with ⟨rfl, rfl⟩
      refine ⟨rfl, rfl, ?_⟩
      intro i hStart hEnd
      rw [hFrame i hStart hEnd]
      exact byteArrayCopiedWrite64Store_padding_zero raw newAddr dest idx val size i
        hSizePos hSizeLeMax hExtentU32 hIdxEnd hWritePtr hStart hEnd)

end FirTalos.Binary.LinkerByteArray
