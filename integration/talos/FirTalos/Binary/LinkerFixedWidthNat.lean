import Batteries.Tactic.OpenPrivate
import Fir.Compiler.PrimitiveHost
import Fir.Compiler.PrimitiveTable
import Fir.Wasm.Concrete.NaturalAllocationCorrectness
import Fir.Wasm.Concrete.SpecHeapCanonical
import Fir.Wasm.Emit.ResidentBigNumeric
import Fir.Wasm.Emit.ResidentFixedWidth
import Fir.Wasm.Emit.ResidentFloat
import Fir.Wasm.Emit.ResidentNumeric
import Fir.Wasm.Emit.ResidentString
import Fir.Wasm.Emit.ResidentUSize
import FirTalos.Binary.ExternalLiveGuard
import FirTalos.Binary.ExternalOperations
import FirTalos.Binary.LinkerLiteral
import FirTalos.ConcreteResidentBigNumeric
import FirTalos.ConcreteResidentFixedWidth
import FirTalos.ConcreteResidentNat
import FirTalos.ConcreteResidentUSize
import FirTalos.HostedExternalServiceBridge

/-!
# Resident `Nat ↔ FixedWidth` external linking (`byteTable`, `word32Table`, `word64Table`, `usizeTable`)

Closes all 16 `Nat ↔ FixedWidth` conversion primitives omitted from
`LinkerFixedWidth.lean`, completing 100% coverage of `byteTable`, `word32Table`,
`word64Table`, and `usizeTable` in `Fir.Compiler.Primitives.scalarPrimitives`:

1. **12 non-allocating `Nat → FixedWidth` conversions** (exact over arbitrary
   canonical immediate and multi-limb heap `Nat` values, zero traps, unchanged
   memory/globals):
   - `UInt8.ofBitVec`, `UInt8.ofNat`, `UInt8.ofNatLT`
   - `UInt16.ofNat`
   - `UInt32.ofBitVec`, `UInt32.ofNat`, `UInt32.ofNatLT`
   - `UInt64.ofBitVec`, `UInt64.ofNat`, `UInt64.ofNatLT`
   - `USize.ofNat` (both helper and inline `ofNatCallSiteRewrite`), `USize.ofNatLT`
   Proves `Wasm.TerminatesWith` and `Linking.Operation` over `ScalarStore`
   (simultaneously covering `HostedStoreRel` and `RoomStore`).
2. **3 allocating `FixedWidth → Nat` conversions** (exact on all 4 arms:
   tagged immediate `< 2^31`, 40-byte free-list reuse, 40-byte bump allocation,
   and OOM `oomFrontierMark` trap, preserving `StoreView start g` and matching
   `allocateIn (allocateNatural · v)`):
   - `UInt32.toNat` (`ResidentFixedWidth.uint32ToNatFunction`)
   - `UInt64.toNat` (`ResidentFloat.uint64ToNatFunction`, including `retypeNatural`)
   - `USize.toNat` (`ResidentUSize.toNatFunction` and inline `toNatCallSiteRewrite`)
3. **1 allocating `FixedWidth → String` conversion (`USize.repr`)**:
   - Proves positive exact-size Wasm refinement (`usizeRepr_runs`, `usizeRepr_oom_runs`,
     `usizeRepr_mem_eq_writeStringBytesWasm`, `usizeRepr_exact_allocation_bytes`):
     `ResidentString.usizeReprFunction` computes the exact decimal digit length
     (`1..10`), allocates `40` bytes (`x < 10^8`) or `48` bytes (`10^8 ≤ x < 2^32`)
     via `allocateCapacityName`, zeros payload padding, writes ASCII decimal digits
     backward, and produces a `Wasm.Mem` propositionally equal to
     `writeStringBytesWasm b1.mem addr x.toNat.repr` (matching `Concrete.allocateString`
     and `LinkerLiteral.stringLiteral_objectWriteSpec` under `StoreView`!).
-/

set_option autoImplicit false

namespace FirTalos.Linking.FixedWidthNat

open Lean Wasm Fir.Wasm Fir.Wasm.Concrete Fir.Wasm.Concrete.SpecHeap Fir.Wasm.Emit
open Fir.LeanIR Fir.Compiler Fir.Compiler.Contract Fir.Compiler.Primitives
open FirTalos.Concrete FirTalos.Concrete.ResidentAllocator FirTalos.Correctness
  FirTalos.ExecSteps FirTalos.HostedSteps FirTalos.Resident.Reuse
open FirTalos.Binary.BinaryModel FirTalos.Binary.CompiledDecode
  FirTalos.Binary.ExternalOracleBridge FirTalos.Binary.Endless
open FirTalos.Linking Headroom
open Fir.Wasm.Emit.ResidentAllocator (oomFrontierMark)

open private valueParam proofParam retypeI32Result retypedI32Function
  ofNat32Function ofNatLT32Function uint64OfNaturalFunction
  from Fir.Wasm.Emit.ResidentFixedWidth

open private erasedParam inlineOfNatLocal inlineOfNatResultLocal
  inlineToNatLocal inlineToNatResultLocal retypeUSize boxImmediateUSize
  immediateNatToUSize checkedNatToUSize ofNatBody
  immediateUSizeToNat checkedUSizeToNat ofNatCallSiteRewrite toNatCallSiteRewrite
  from Fir.Wasm.Emit.ResidentUSize

open private lowLocal highLocal raw32Local savedScratchLocal objectResultLocal
  retypeNatural
  from Fir.Wasm.Emit.ResidentFloat

open private kindParam flagsParam refCountParam markerParam aux2Param lowParam highParam
  addressLocal equalsConst callAllocateOneLimb
  from Fir.Wasm.Emit.ResidentNumeric

open private usizeParam decimalRemainderLocal decimalLengthLocal decimalDigitLocal
  decimalCountLoopLabel decimalWriteLoopLabel
  from Fir.Wasm.Emit.ResidentString

open private writeHeader32_rel_eq from FirTalos.Binary.LinkerLiteral

/-! ## 1. Canonical `Nat` relation, mirror transport, and limb arithmetic -/

/-- A canonical Wasm32 `i32` representation of a natural number `n` in memory `s`:
either an odd immediate tagged word (`n ≤ maxTaggedPayload`) or a live canonical
arbitrary-limb heap `Natural` (`maxTaggedPayload < n`). -/
inductive NatWordRel (s : MemoryState) : UInt32 → Nat → Prop where
  | immediate (n : Nat) (h : n ≤ Fir.LeanIR.Impure.maxTaggedPayload) :
      NatWordRel s (UInt32.ofNat (Word32.encodeImmediate n h).value) n
  | heap (addr : Word32) (n : Nat) (hdr : Header)
      (adm : NaturalValidatorAdmission s addr n hdr) :
      NatWordRel s (UInt32.ofNat addr.value) n

/-- Every live `.natural n` cell in `h` satisfies `NaturalValidatorAdmission` in `s`. -/
def CanonicalNaturalHeap (h : Spec.Heap .bits32) (s : MemoryState) (am : AddrMap) : Prop :=
  ∀ l c a n, h[l]? = some c → c.live = true → am l = some a → c.object = .natural n →
    ∃ hdr, NaturalValidatorAdmission s a n hdr

/-- Transport `NaturalValidatorAdmission` across a memory mirror `Mirrors start s t`
for any live cell of `h` disjoint from `s.released`. -/
theorem NaturalValidatorAdmission.mirror {start : Nat} {s t : MemoryState}
    {h : Spec.Heap .bits32} {am : AddrMap} {l : Spec.Location} {c : Spec.HeapCell .bits32}
    {addr : Word32} {n : Nat} {hdr : Header}
    (view : Mirrors start s t) (free : Blocks s.released h s am)
    (cell : h[l]? = some c) (live : c.live = true) (map : am l = some addr)
    (adm : NaturalValidatorAdmission s addr n hdr) :
    NaturalValidatorAdmission t addr n hdr := by
  have hFacts := MemoryState.PrefixExtension.readLiveHeader_facts s addr hdr adm.headerRead
  have hInBounds : addr.value + hdr.allocationBytes.toNat ≤ s.memory.size := hFacts.2.2.2.2.2
  have hMin : headerBytes ≤ hdr.allocationBytes.toNat := hFacts.2.2.2.1
  have hByteEq : ∀ x, addr.value ≤ x → x < addr.value + hdr.allocationBytes.toNat →
      t.memory.readByte x = s.memory.readByte x := fun x lo hi =>
    readByte_of_get (view.bytes x (view.own free cell live map adm.headerRead lo hi) (by omega))
      (by omega)
  have hHdrT : t.readLiveHeader addr = .ok hdr :=
    readLiveHeader_of_bytes_eq view.size adm.headerRead
      (fun x lo hi => hByteEq x lo (by omega))
  have hExactT : hdr.ExactWords t.memory addr :=
    exactWords_of_bytes_eq adm.rawHeader (fun x lo hi => hByteEq x lo (by omega))
  have hRead32Eq : ∀ x, addr.value ≤ x → x + 4 ≤ addr.value + hdr.allocationBytes.toNat →
      t.memory.readUInt32 x = s.memory.readUInt32 x := by
    intro x lo hi
    unfold LinearMemory.readUInt32
    rw [hByteEq x lo (by omega), hByteEq (x + 1) (by omega) (by omega),
      hByteEq (x + 2) (by omega) (by omega), hByteEq (x + 3) (by omega) (by omega)]
  have hRead64Eq : ∀ x, addr.value ≤ x → x + 8 ≤ addr.value + hdr.allocationBytes.toNat →
      t.memory.readUInt64 x = s.memory.readUInt64 x := by
    intro x lo hi
    unfold LinearMemory.readUInt64
    rw [hRead32Eq x lo (by omega), hRead32Eq (x + 4) (by omega) (by omega)]
  refine {
    headerRead := hHdrT
    rawHeader := hExactT
    addressBase := adm.addressBase
    headerKind := adm.headerKind
    marker := adm.marker
    limbCount := adm.limbCount
    reserved2 := adm.reserved2
    reserved3 := adm.reserved3
    allocationBytes := adm.allocationBytes
    limbAt := fun offset limb atOffset => by
      have hLt := (List.getElem?_eq_some_iff.mp atOffset).1
      rw [hRead64Eq (addr.value + headerBytes + naturalLimbBytes * offset) (by omega)
        (by rw [adm.allocationBytes]; unfold naturalLimbBytes; omega)]
      exact adm.limbAt offset limb atOffset
    heapBacked := adm.heapBacked
    ownership := adm.ownership
    extent := by rw [view.cursor]; exact adm.extent }

/-- Extract a canonical `NatWordRel` in the mirrored memory `t` from any
`SpecValueRel`-related non-scalar `Nat` argument (`tagged` or live canonical `.natural`). -/
theorem natWordRel_of_specValueRel_mirror {start : Nat} {tables : ClosureTables}
    {h : Spec.Heap .bits32} {s t : MemoryState} {am : AddrMap}
    {w : Word32} {v : Spec.Value .bits32} {n : Nat}
    (view : Mirrors start s t) (memRel : MemRel true tables h s am)
    (canon : CanonicalNaturalHeap h s am)
    (valRel : SpecValueRel am (.word32 w) v)
    (notScalar : ∀ sv, v ≠ .scalar sv)
    (liveV : LiveValue h v)
    (readN : (do
      let c ← decodeWord s w
      (Leaf.read c : Option Nat)) = some n) :
    NatWordRel t (UInt32.ofNat w.value) n := by
  generalize hCv : ConcreteValue.word32 w = cv at valRel
  cases valRel with
  | tagged payload bound =>
    cases hCv
    have hCl : (Word32.encodeImmediate payload bound).classify = .immediate :=
      Word32.classify_encodeImmediate payload bound
    have hDec : (Word32.encodeImmediate payload bound).decodeImmediate? = some payload :=
      Word32.decode_encodeImmediate payload bound
    have hEq : payload = n := by
      simp only [decodeWord, hCl, hDec, bound, ↓reduceDIte,
        Bind.bind, Option.bind, Leaf.read, Option.some.injEq] at readN
      exact readN
    subst hEq
    exact .immediate payload bound
  | heap l a hMap isHeap =>
    cases hCv
    have ⟨c, hCell, hLive⟩ := liveV l rfl
    have hObj := readObject_eq memRel.1 hMap isHeap hCell hLive
    simp only [decodeWord, isHeap, hObj, Bind.bind, Option.bind] at readN
    cases hCo : c.object with
    | natural m =>
      simp only [hCo, isLeaf, ↓reduceIte, Option.map_some, Leaf.read, Option.some.injEq] at readN
      subst readN
      obtain ⟨hdr, hAdm⟩ := canon l c w m hCell hLive hMap hCo
      exact .heap w m hdr (NaturalValidatorAdmission.mirror view memRel.2.blocks hCell hLive hMap hAdm)
    | string _ | integer _ | boxed _ | byteArray _ =>
      simp [hCo, isLeaf, Leaf.read] at readN
    | ctor _ | closure _ _ _ | array _ | «opaque» _ =>
      simp [hCo, isLeaf] at readN
  | erased =>
    cases hCv
    have hCl : Word32.zero.classify = .sentinel := by decide
    simp [decodeWord, hCl, Leaf.read] at readN
  | uint8 _ | uint16 _ | uint32 _ | usize _ | uint64 _ | float32 _ | float _ =>
    exact (notScalar _ rfl).elim

/-- Extract a canonical `NatWordRel` in the mirrored memory `t` from any
well-formed `SpecValueRel`-related non-scalar `Nat` argument that is GUARANTEED
to be below `maxTaggedPayload + 1` (e.g. `UInt8.ofBitVec` / `UInt8.ofNatLT`,
where `n < 256 ≤ maxTaggedPayload`) WITHOUT requiring `CanonicalNaturalHeap`! -/
theorem natWordRel_of_small_specValueRel {tables : ClosureTables} {m : Spec.Module}
    {h : Spec.Heap .bits32} {s t : MemoryState} {am : AddrMap}
    {w : Word32} {v : Spec.Value .bits32} {n : Nat}
    (memRel : MemRel true tables h s am)
    (heapWF : ∀ (l : Spec.Location) (c : Spec.HeapCell .bits32),
      h[l]? = some c → c.live = true → Spec.ObjectWF m c.object)
    (valRel : SpecValueRel am (.word32 w) v)
    (notScalar : ∀ sv, v ≠ .scalar sv)
    (liveV : LiveValue h v)
    (readN : (do
      let c ← decodeWord s w
      (Leaf.read c : Option Nat)) = some n)
    (small : n ≤ Fir.LeanIR.Impure.maxTaggedPayload) :
    NatWordRel t (UInt32.ofNat w.value) n := by
  generalize hCv : ConcreteValue.word32 w = cv at valRel
  cases valRel with
  | tagged payload bound =>
    cases hCv
    have hCl : (Word32.encodeImmediate payload bound).classify = .immediate :=
      Word32.classify_encodeImmediate payload bound
    have hDec : (Word32.encodeImmediate payload bound).decodeImmediate? = some payload :=
      Word32.decode_encodeImmediate payload bound
    have hEq : payload = n := by
      simp only [decodeWord, hCl, hDec, bound, ↓reduceDIte,
        Bind.bind, Option.bind, Leaf.read, Option.some.injEq] at readN
      exact readN
    subst hEq
    exact .immediate payload bound
  | heap l a hMap isHeap =>
    cases hCv
    have ⟨c, hCell, hLive⟩ := liveV l rfl
    have hObj := readObject_eq memRel.1 hMap isHeap hCell hLive
    simp only [decodeWord, isHeap, hObj, Bind.bind, Option.bind] at readN
    cases hCo : c.object with
    | natural mv =>
      simp only [hCo, isLeaf, ↓reduceIte, Option.map_some, Leaf.read, Option.some.injEq] at readN
      subst readN
      have hWF := heapWF l c hCell hLive
      simp only [hCo, Spec.ObjectWF, WordSize.maxTaggedPayload] at hWF
      have : Fir.LeanIR.Impure.maxTaggedPayload = 2147483647 := rfl
      omega
    | string _ | integer _ | boxed _ | byteArray _ =>
      simp [hCo, isLeaf, Leaf.read] at readN
    | ctor _ | closure _ _ _ | array _ | «opaque» _ =>
      simp [hCo, isLeaf] at readN
  | erased =>
    cases hCv
    have hCl : Word32.zero.classify = .sentinel := by decide
    simp [decodeWord, hCl, Leaf.read] at readN
  | uint8 _ | uint16 _ | uint32 _ | usize _ | uint64 _ | float32 _ | float _ =>
    exact (notScalar _ rfl).elim

/-- First 64-bit limb (low and high 32-bit words) of any `NaturalValidatorAdmission`. -/
theorem naturalAdmission_firstWords {s : MemoryState} {addr : Word32}
    {n : Nat} {hdr : Header}
    (adm : NaturalValidatorAdmission s addr n hdr) :
    ∃ low high : UInt32,
      addr.classify = .heap ∧
      addr.value + headerBytes + 8 ≤ s.memory.size ∧
      s.memory.readUInt32 (addr.value + headerBytes) = .ok low ∧
      s.memory.readUInt32 (addr.value + headerBytes + 4) = .ok high ∧
      low = UInt32.ofNat n ∧
      (UInt64.ofNat high.toNat <<< 32) ||| UInt64.ofNat low.toNat = UInt64.ofNat n := by
  have hFacts := MemoryState.PrefixExtension.readLiveHeader_facts s addr hdr adm.headerRead
  have hCountPos : 0 < hdr.aux1.toNat := by
    rw [adm.limbCount]
    cases hL : naturalLimbs n with
    | nil => exact (naturalLimbs_ne_nil n hL).elim
    | cons _ _ => simp
  have hDecoded := adm.decodedLimbs
  obtain ⟨low, high, hLow, hHigh, hJoin⟩ :=
    ResidentBigNumeric.readNaturalLimbs_firstWords hCountPos hDecoded
  have hSize : addr.value + headerBytes + 8 ≤ s.memory.size := by
    have hExt := hFacts.2.2.2.2.2
    rw [adm.allocationBytes, ← adm.limbCount] at hExt
    unfold naturalLimbBytes at hExt
    omega
  have hLowEq : low = UInt32.ofNat n := by
    have hLow64 : ((UInt64.ofNat high.toNat <<< 32) ||| UInt64.ofNat low.toNat).toUInt32 = low := by
      apply UInt32.toBitVec_inj.mp
      simp [UInt64.toBitVec_shiftLeft, UInt64.toBitVec_ofNat, UInt64.toBitVec_toUInt32]
    have hRhs : (UInt64.ofNat n).toUInt32 = UInt32.ofNat n := by
      apply UInt32.toNat_inj.mp
      rw [UInt64.toNat_toUInt32, UInt64.toNat_ofNat', UInt32.toNat_ofNat']
      have : UInt64.size = 2 ^ 32 * 2 ^ 32 := rfl
      have : UInt32.size = 2 ^ 32 := rfl
      omega
    rw [← hLow64, hJoin, hRhs]
  exact ⟨low, high, hFacts.1, hSize, hLow, hHigh, hLowEq, hJoin⟩

theorem encodeImmediate_and_one (n : Nat) (h : n ≤ Fir.LeanIR.Impure.maxTaggedPayload) :
    (1 : UInt32) &&& UInt32.ofNat (Word32.encodeImmediate n h).value = 1 := by
  have hVal : (Word32.encodeImmediate n h).value = 2 * n + 1 := by
    simp [Word32.encodeImmediate]; omega
  have hMax : Fir.LeanIR.Impure.maxTaggedPayload = 2147483647 := rfl
  have hLt : 2 * n + 1 < UInt32.size := by change 2 * n + 1 < 4294967296; omega
  rw [hVal]
  apply UInt32.toNat_inj.mp
  rw [UInt32.toNat_and, UInt32.toNat_ofNat_of_lt' hLt]
  change 1 &&& (2 * n + 1) = 1
  have hAnd : 1 &&& (2 * n + 1) = (2 * n + 1) % 2 := by
    rw [Nat.and_comm]
    exact Nat.and_two_pow_sub_one_eq_mod (2 * n + 1) 1
  omega

theorem encodeImmediate_shr_one (n : Nat) (h : n ≤ Fir.LeanIR.Impure.maxTaggedPayload) :
    UInt32.ofNat (Word32.encodeImmediate n h).value >>> 1 = UInt32.ofNat n := by
  have hVal : (Word32.encodeImmediate n h).value = 2 * n + 1 := by
    simp [Word32.encodeImmediate]; omega
  have hMax : Fir.LeanIR.Impure.maxTaggedPayload = 2147483647 := rfl
  have hLt1 : 2 * n + 1 < UInt32.size := by change 2 * n + 1 < 4294967296; omega
  have hLt2 : n < UInt32.size := by change n < 4294967296; omega
  rw [hVal]
  apply UInt32.toNat_inj.mp
  rw [UInt32.toNat_shiftRight, UInt32.toNat_ofNat_of_lt' hLt1, UInt32.toNat_ofNat_of_lt' hLt2]
  change (2 * n + 1) >>> (1 % 32) = n
  rw [Nat.shiftRight_eq_div_pow, show 2 ^ (1 % 32) = 2 by decide]
  omega

theorem u32_ofNat_and_mask8 (n : Nat) :
    (0xff : UInt32) &&& UInt32.ofNat n = (UInt8.ofNat n).toUInt32 := by
  apply UInt32.toNat_inj.mp
  rw [UInt32.toNat_and, UInt32.toNat_ofNat', UInt8.toNat_toUInt32, UInt8.toNat_ofNat']
  rw [Nat.and_comm]
  have h1 : (n % UInt32.size) &&& (2 ^ 8 - 1) = (n % UInt32.size) % 2 ^ 8 :=
    Nat.and_two_pow_sub_one_eq_mod _ 8
  change (n % UInt32.size) &&& (2 ^ 8 - 1) = n % UInt8.size
  rw [h1]
  change (n % 4294967296) % 256 = n % 256
  omega

theorem u32_ofNat_and_mask16 (n : Nat) :
    (0xffff : UInt32) &&& UInt32.ofNat n = (UInt16.ofNat n).toUInt32 := by
  apply UInt32.toNat_inj.mp
  rw [UInt32.toNat_and, UInt32.toNat_ofNat', UInt16.toNat_toUInt32, UInt16.toNat_ofNat']
  rw [Nat.and_comm]
  have h1 : (n % UInt32.size) &&& (2 ^ 16 - 1) = (n % UInt32.size) % 2 ^ 16 :=
    Nat.and_two_pow_sub_one_eq_mod _ 16
  change (n % UInt32.size) &&& (2 ^ 16 - 1) = n % UInt16.size
  rw [h1]
  change (n % 4294967296) % 65536 = n % 65536
  omega

theorem u32_ofNat_and_mask32 (n : Nat) :
    (0xffffffff : UInt32) &&& UInt32.ofNat n = UInt32.ofNat n := by
  apply UInt32.toNat_inj.mp
  rw [UInt32.toNat_and, UInt32.toNat_ofNat']
  rw [Nat.and_comm]
  have h1 : (n % UInt32.size) &&& (2 ^ 32 - 1) = (n % UInt32.size) % 2 ^ 32 :=
    Nat.and_two_pow_sub_one_eq_mod _ 32
  change (n % UInt32.size) &&& (2 ^ 32 - 1) = n % UInt32.size
  rw [h1]
  change (n % 4294967296) % 4294967296 = n % 4294967296
  omega

/-! ## 2. Immediate + heap `TerminatesWith` for `ResidentBigNumeric` helpers -/

/-- Immediate arm of `ResidentBigNumeric.validateNaturalFunction`: every odd
word returns immediately without reading linear memory. -/
theorem terminatesWith_validateNatural_immediate
    {host : Type} {sourceModule : Fir.Wasm.Module}
    {module : Wasm.Module} {env : Wasm.HostEnv host}
    {targetFunction : Wasm.Function} {functionIndex : Nat}
    {validateCommonIndex naturalLowIndex naturalHighIndex : Nat}
    {store : Wasm.Store host} {word : UInt32} {tail : List Wasm.Value}
    (adapted : FirTalos.function sourceModule
      ResidentBigNumeric.validateNaturalFunction = .ok targetFunction)
    (validateCommonFound : FirTalos.callIndex? sourceModule
      (.declaration ResidentBigNumeric.validateCommonName) = some validateCommonIndex)
    (naturalLowFound : FirTalos.callIndex? sourceModule
      (.declaration ResidentBigNumeric.naturalLowName) = some naturalLowIndex)
    (naturalHighFound : FirTalos.callIndex? sourceModule
      (.declaration ResidentBigNumeric.naturalHighName) = some naturalHighIndex)
    (notImport : module.imports[functionIndex]? = none)
    (found : module.funcs[functionIndex - module.imports.length]? = some targetFunction)
    (isOdd : (1 : UInt32) &&& word = 1) :
    Wasm.TerminatesWith env module functionIndex store
      (.i32 word :: tail)
      (fun final values => final = store ∧ values = tail) := by
  obtain ⟨paramsEq, _localsEq, resultsEq⟩ :=
    FirTalos.Correctness.function_preserves_signature adapted
  have body :=
    FirTalos.Concrete.ResidentBigNumeric.adaptedValidateNaturalFunction_body adapted
      validateCommonFound naturalLowFound naturalHighFound
  apply FirTalos.Correctness.terminatesWith_of_wp_body_at notImport found
  rw [body]
  set arguments := .i32 word :: tail
  set entry := targetFunction.toLocals (arguments.take targetFunction.numParams).reverse
  have valueLocal : entry.get 0 = some (.i32 word) := by
    simp [entry, arguments, Wasm.Function.toLocals, Wasm.Function.numParams, paramsEq,
      FirTalos.Concrete.ResidentBigNumeric.validateNaturalFunction_params]
  have returned :
      FirTalos.Correctness.FunctionBodyPost targetFunction arguments
        (fun final values => final = store ∧ values = tail)
        (.Return store []) := by
    simp [FirTalos.Correctness.FunctionBodyPost, arguments, Wasm.Function.numParams, paramsEq,
      resultsEq, FirTalos.Concrete.ResidentBigNumeric.validateNaturalFunction_params,
      FirTalos.Concrete.ResidentBigNumeric.validateNaturalFunction_results]
  have hVals : entry.values = [] := by simp [entry, Wasm.Function.toLocals]
  unfold FirTalos.Concrete.ResidentBigNumeric.validateNaturalProgram
  simp only [List.cons_append, List.nil_append, Wasm.wp_localGet_cons, valueLocal, hVals,
    Wasm.wp_const_cons, Wasm.wp_and_cons, isOdd]
  apply Wasm.wp_iff_cons rfl
  rw [ite_eq_left (by decide : (1 : UInt32) ≠ 0)]
  simp only [Wasm.wp_ret_cons]
  exact returned

/-- Immediate arm of `ResidentBigNumeric.naturalLowFunction` and
`naturalHighFunction` at limb index `0`. -/
theorem terminatesWith_naturalLimbZero_immediate
    {host : Type} {sourceModule : Fir.Wasm.Module}
    {module : Wasm.Module} {env : Wasm.HostEnv host}
    {targetFunction : Wasm.Function} {functionIndex : Nat}
    {part : FirTalos.Concrete.ResidentBigNumeric.NaturalLimbPart}
    {store : Wasm.Store host} {word : UInt32} {tail : List Wasm.Value}
    (adapted : FirTalos.function sourceModule
      (FirTalos.Concrete.ResidentBigNumeric.sourceFunction part) = .ok targetFunction)
    (notImport : module.imports[functionIndex]? = none)
    (found : module.funcs[functionIndex - module.imports.length]? = some targetFunction)
    (isOdd : (1 : UInt32) &&& word = 1) :
    Wasm.TerminatesWith env module functionIndex store
      ([.i32 0, .i32 word] ++ tail)
      (fun final values =>
        final = store ∧
          values = .i32 (match part with | .low => word >>> 1 | .high => 0) :: tail) := by
  obtain ⟨paramsEq, _localsEq, resultsEq⟩ :=
    FirTalos.Correctness.function_preserves_signature adapted
  have body := FirTalos.Concrete.ResidentBigNumeric.adaptedSourceFunction_body adapted
  apply FirTalos.Correctness.terminatesWith_of_wp_body_at notImport found
  rw [body]
  set arguments := [.i32 0, .i32 word] ++ tail
  set entry := targetFunction.toLocals (arguments.take targetFunction.numParams).reverse
  have valueLocal : entry.get 0 = some (.i32 word) := by
    simp [entry, arguments, Wasm.Function.toLocals, Wasm.Function.numParams, paramsEq,
      FirTalos.Concrete.ResidentBigNumeric.sourceFunction_params]
  have indexLocal : entry.get 1 = some (.i32 0) := by
    simp [entry, arguments, Wasm.Function.toLocals, Wasm.Function.numParams, paramsEq,
      FirTalos.Concrete.ResidentBigNumeric.sourceFunction_params]
  have returned :
      FirTalos.Correctness.FunctionBodyPost targetFunction arguments
        (fun final values =>
          final = store ∧
            values = .i32 (match part with | .low => word >>> 1 | .high => 0) :: tail)
        (.Return store [.i32 (match part with | .low => word >>> 1 | .high => 0)]) := by
    simp [FirTalos.Correctness.FunctionBodyPost, arguments, Wasm.Function.numParams, paramsEq,
      resultsEq, FirTalos.Concrete.ResidentBigNumeric.sourceFunction_params,
      FirTalos.Concrete.ResidentBigNumeric.sourceFunction_results]
  have hVals : entry.values = [] := by simp [entry, Wasm.Function.toLocals]
  have hGet0 (vs : List Wasm.Value) : ({ entry with values := vs } : Wasm.Locals).get 0 = some (.i32 word) := valueLocal
  have hGet1 (vs : List Wasm.Value) : ({ entry with values := vs } : Wasm.Locals).get 1 = some (.i32 0) := indexLocal
  cases part with
  | low =>
    unfold FirTalos.Concrete.ResidentBigNumeric.naturalLimbProgram
      FirTalos.Concrete.ResidentBigNumeric.immediateLimbProgram
    simp only [List.cons_append, List.nil_append, Wasm.wp_localGet_cons, valueLocal, hVals,
      Wasm.wp_const_cons, Wasm.wp_and_cons, isOdd]
    apply Wasm.wp_iff_cons rfl
    rw [ite_eq_left (by decide : (1 : UInt32) ≠ 0)]
    simp only [Wasm.wp_localGet_cons, hGet1, Wasm.wp_const_cons, Wasm.wp_eq_cons, ↓reduceIte]
    apply Wasm.wp_iff_cons rfl
    rw [ite_eq_left (by decide : (1 : UInt32) ≠ 0)]
    simp only [Wasm.wp_localGet_cons, hGet0, Wasm.wp_const_cons, Wasm.wp_shrU_cons, Wasm.wp_ret_cons]
    exact returned
  | high =>
    unfold FirTalos.Concrete.ResidentBigNumeric.naturalLimbProgram
      FirTalos.Concrete.ResidentBigNumeric.immediateLimbProgram
    simp only [List.cons_append, List.nil_append, Wasm.wp_localGet_cons, valueLocal, hVals,
      Wasm.wp_const_cons, Wasm.wp_and_cons, isOdd]
    apply Wasm.wp_iff_cons rfl
    rw [ite_eq_left (by decide : (1 : UInt32) ≠ 0)]
    simp only [Wasm.wp_localGet_cons, hGet1, Wasm.wp_const_cons, Wasm.wp_eq_cons, ↓reduceIte]
    apply Wasm.wp_iff_cons rfl
    rw [ite_eq_left (by decide : (1 : UInt32) ≠ 0)]
    simp only [Wasm.wp_const_cons, Wasm.wp_ret_cons]
    exact returned

/-- Installed `ResidentBigNumeric` validator and limb-0 accessors in `module`,
linked against a symbolic `sourceModule`. -/
structure BigNumericNatHelpers {host : Type} (sourceModule : Fir.Wasm.Module)
    (module : Wasm.Module) (env : Wasm.HostEnv host) where
  validateCommonIdx : Nat
  validateNaturalIdx : Nat
  naturalLowIdx : Nat
  naturalHighIdx : Nat
  validateCommonFn : Wasm.Function
  validateNaturalFn : Wasm.Function
  naturalLowFn : Wasm.Function
  naturalHighFn : Wasm.Function
  validateCommonCall : FirTalos.callIndex? sourceModule
    (.declaration ResidentBigNumeric.validateCommonName) = some validateCommonIdx
  validateNaturalCall : FirTalos.callIndex? sourceModule
    (.declaration ResidentBigNumeric.validateNaturalName) = some validateNaturalIdx
  naturalLowCall : FirTalos.callIndex? sourceModule
    (.declaration ResidentBigNumeric.naturalLowName) = some naturalLowIdx
  naturalHighCall : FirTalos.callIndex? sourceModule
    (.declaration ResidentBigNumeric.naturalHighName) = some naturalHighIdx
  validateCommonAdapted : FirTalos.function sourceModule
    ResidentBigNumeric.validateCommonFunction = .ok validateCommonFn
  validateNaturalAdapted : FirTalos.function sourceModule
    ResidentBigNumeric.validateNaturalFunction = .ok validateNaturalFn
  naturalLowAdapted : FirTalos.function sourceModule
    ResidentBigNumeric.naturalLowFunction = .ok naturalLowFn
  naturalHighAdapted : FirTalos.function sourceModule
    ResidentBigNumeric.naturalHighFunction = .ok naturalHighFn
  validateCommonNotImport : module.imports[validateCommonIdx]? = none
  validateCommonInstalled :
    module.funcs[validateCommonIdx - module.imports.length]? = some validateCommonFn
  validateNaturalNotImport : module.imports[validateNaturalIdx]? = none
  validateNaturalInstalled :
    module.funcs[validateNaturalIdx - module.imports.length]? = some validateNaturalFn
  naturalLowNotImport : module.imports[naturalLowIdx]? = none
  naturalLowInstalled :
    module.funcs[naturalLowIdx - module.imports.length]? = some naturalLowFn
  naturalHighNotImport : module.imports[naturalHighIdx]? = none
  naturalHighInstalled :
    module.funcs[naturalHighIdx - module.imports.length]? = some naturalHighFn

theorem BigNumericNatHelpers.validateNatural {host : Type} {sm : Fir.Wasm.Module}
    {m : Wasm.Module} {env : Wasm.HostEnv host}
    (H : BigNumericNatHelpers sm m env) {heap : MemoryState} {store : Wasm.Store host}
    {word : UInt32} {n : Nat} {tail : List Wasm.Value}
    (memRel : ResidentMemoryRel heap store.mem)
    (natRel : NatWordRel heap word n) :
    Wasm.TerminatesWith env m H.validateNaturalIdx store (.i32 word :: tail)
      (fun final values => final = store ∧ values = tail) := by
  cases natRel with
  | immediate n h =>
    exact terminatesWith_validateNatural_immediate H.validateNaturalAdapted
      H.validateCommonCall H.naturalLowCall H.naturalHighCall
      H.validateNaturalNotImport H.validateNaturalInstalled
      (encodeImmediate_and_one n h)
  | heap addr n hdr adm =>
    exact FirTalos.Concrete.ResidentBigNumeric.terminatesWith_validateNatural_of_naturalAdmission
      H.validateNaturalAdapted H.validateCommonCall H.naturalLowCall H.naturalHighCall
      H.validateNaturalNotImport H.validateNaturalInstalled
      H.validateCommonAdapted H.validateCommonNotImport H.validateCommonInstalled
      H.naturalLowAdapted H.naturalLowNotImport H.naturalLowInstalled
      H.naturalHighAdapted H.naturalHighNotImport H.naturalHighInstalled
      memRel adm

theorem BigNumericNatHelpers.limbZero {host : Type} {sm : Fir.Wasm.Module}
    {m : Wasm.Module} {env : Wasm.HostEnv host}
    (H : BigNumericNatHelpers sm m env) {heap : MemoryState} {store : Wasm.Store host}
    {word : UInt32} {n : Nat}
    (memRel : ResidentMemoryRel heap store.mem)
    (natRel : NatWordRel heap word n) :
    ∃ low high : UInt32,
      low = UInt32.ofNat n ∧
      (UInt64.ofNat high.toNat <<< 32) ||| UInt64.ofNat low.toNat = UInt64.ofNat n ∧
      (∀ tail, Wasm.TerminatesWith env m H.naturalLowIdx store ([.i32 0, .i32 word] ++ tail)
        (fun final values => final = store ∧ values = .i32 low :: tail)) ∧
      (∀ tail, Wasm.TerminatesWith env m H.naturalHighIdx store ([.i32 0, .i32 word] ++ tail)
        (fun final values => final = store ∧ values = .i32 high :: tail)) := by
  cases natRel with
  | immediate n h =>
    refine ⟨UInt32.ofNat n, 0, rfl, ?_, ?_, ?_⟩
    · have hMax : Fir.LeanIR.Impure.maxTaggedPayload = 2147483647 := rfl
      have hN : n < UInt32.size := by change n < 4294967296; omega
      have hU : UInt32.size < UInt64.size := by decide
      apply UInt64.toNat_inj.mp
      have hZ : UInt64.ofNat (0 : UInt32).toNat = 0 := rfl
      rw [hZ, UInt64.zero_shiftLeft, UInt64.zero_or,
        UInt64.toNat_ofNat_of_lt' (Nat.lt_trans hN hU),
        UInt32.toNat_ofNat_of_lt' hN,
        UInt64.toNat_ofNat_of_lt' (Nat.lt_trans hN hU)]
    · intro tail
      have hRun := terminatesWith_naturalLimbZero_immediate (part := .low) (env := env) (store := store) (tail := tail)
        H.naturalLowAdapted H.naturalLowNotImport H.naturalLowInstalled
        (encodeImmediate_and_one n h)
      simpa [encodeImmediate_shr_one n h] using hRun
    · intro tail
      exact terminatesWith_naturalLimbZero_immediate (part := .high) (env := env) (store := store) (tail := tail)
        H.naturalHighAdapted H.naturalHighNotImport H.naturalHighInstalled
        (encodeImmediate_and_one n h)
  | heap addr n hdr adm =>
    obtain ⟨low, high, hHeap, hSize, hLow, hHigh, hLowEq, hJoin⟩ := naturalAdmission_firstWords adm
    refine ⟨low, high, hLowEq, hJoin, ?_, ?_⟩
    · intro tail
      exact FirTalos.Concrete.ResidentBigNumeric.terminatesWith_naturalLimbZero_of_concreteRead
        (part := .low) (tail := tail) H.naturalLowAdapted H.naturalLowNotImport H.naturalLowInstalled
        memRel hHeap (by simp [FirTalos.Concrete.ResidentBigNumeric.byteOffset]; omega)
        (by simpa [FirTalos.Concrete.ResidentBigNumeric.byteOffset] using hLow)
    · intro tail
      exact FirTalos.Concrete.ResidentBigNumeric.terminatesWith_naturalLimbZero_of_concreteRead
        (part := .high) (tail := tail) H.naturalHighAdapted H.naturalHighNotImport H.naturalHighInstalled
        memRel hHeap (by simp [FirTalos.Concrete.ResidentBigNumeric.byteOffset]; omega)
        (by simpa [FirTalos.Concrete.ResidentBigNumeric.byteOffset] using hHigh)

/-! ## 3. `Wasm.TerminatesWith` for all 12 non-allocating `Nat → FixedWidth` helpers -/

private theorem wp_terminatesWith_call {host : Type} {m : Wasm.Module} {env : Wasm.HostEnv host}
    {idx : Nat} {store : Wasm.Store host} {locals : Wasm.Locals} {rest : Wasm.Program}
    {Q : Wasm.Assertion host} {store' : Wasm.Store host} {values' : List Wasm.Value}
    (hRun : Wasm.TerminatesWith env m idx store locals.values
      (fun final values => final = store' ∧ values = values'))
    (hNext : Wasm.wp m rest Q store' { locals with values := values' } env) :
    Wasm.wp m (.call idx :: rest) Q store locals env :=
  Wasm.wp_call_tw hRun (by rintro final values ⟨rfl, rfl⟩; exact hNext)

/-- Unified `Wasm.TerminatesWith` for the 5 single-parameter 32-bit `ofNat`/`ofBitVec`
helpers in `ResidentFixedWidth`: `UInt8.ofBitVec`, `UInt8.ofNat`, `UInt16.ofNat`,
`UInt32.ofBitVec`, `UInt32.ofNat`. -/
theorem terminatesWith_ofNat32
    {host : Type} {sm : Fir.Wasm.Module} {m : Wasm.Module} {env : Wasm.HostEnv host}
    (H : BigNumericNatHelpers sm m env)
    {decl : Name} {resKind : AbiKind} {mask : UInt32}
    {targetFn : Wasm.Function} {fnIdx : Nat}
    {heap : MemoryState} {store : Wasm.Store host} {word : UInt32} {n : Nat}
    {tail : List Wasm.Value}
    (resI32 : FirTalos.abiKind resKind = .i32)
    (adapted : FirTalos.function sm (ofNat32Function decl resKind mask) = .ok targetFn)
    (notImport : m.imports[fnIdx]? = none)
    (found : m.funcs[fnIdx - m.imports.length]? = some targetFn)
    (memRel : ResidentMemoryRel heap store.mem)
    (natRel : NatWordRel heap word n) :
    Wasm.TerminatesWith env m fnIdx store (.i32 word :: tail)
      (fun final values => final = store ∧ values = .i32 (mask &&& UInt32.ofNat n) :: tail) := by
  obtain ⟨paramsEq, _localsEq, resultsEq⟩ :=
    FirTalos.Correctness.function_preserves_signature adapted
  have hValIdx : FirTalos.findFVar? [(valueParam, AbiKind.tobject)] valueParam = some 0 := by decide
  have hProg : FirTalos.instructions sm (ofNat32Function decl resKind mask) []
      (ofNat32Function decl resKind mask).body =
      .ok [.localGet 0, .call H.validateNaturalIdx, .localGet 0, .const 0,
        .call H.naturalLowIdx, .const mask, .and, .extendUI32, .wrapI64, .ret] := by
    simp [ofNat32Function, retypedI32Function, retypeI32Result, FirTalos.instructions,
      FirTalos.instruction, hValIdx, H.validateNaturalCall, H.naturalLowCall,
      Bind.bind, Except.bind, pure, Except.pure]
  have hBody := adapted_body_eq adapted hProg
  have hRetKind : targetFn.results = [.i32] := by
    rw [resultsEq]; simp [ofNat32Function, retypedI32Function, resI32]
  have hParamKind : targetFn.params = [.i32] := by
    rw [paramsEq]; rfl
  apply FirTalos.Correctness.terminatesWith_of_wp_body_at notImport found
  rw [hBody]
  set arguments := .i32 word :: tail
  set entry := targetFn.toLocals (arguments.take targetFn.numParams).reverse
  have hLoc0 : entry.get 0 = some (.i32 word) := by
    simp [entry, arguments, Wasm.Function.toLocals, Wasm.Function.numParams, hParamKind]
  have hLoc0' (vs : List Wasm.Value) : ({ entry with values := vs } : Wasm.Locals).get 0 = some (.i32 word) := hLoc0
  have hVals : entry.values = [] := by simp [entry, Wasm.Function.toLocals]
  obtain ⟨low, _, hLowEq, _, hLowRun, _⟩ := H.limbZero memRel natRel
  have hValRun := H.validateNatural (tail := []) memRel natRel
  have hWrap : UInt32.ofNat ((UInt64.ofNat (mask &&& low).toNat).toNat % 2 ^ 32) =
      mask &&& UInt32.ofNat n := by
    rw [hLowEq]
    apply UInt32.toNat_inj.mp
    rw [UInt32.toNat_ofNat', UInt64.toNat_ofNat_of_lt' (Nat.lt_trans (mask &&& UInt32.ofNat n).toNat_lt (by decide))]
    have hLt := (mask &&& UInt32.ofNat n).toNat_lt
    change ((mask &&& UInt32.ofNat n).toNat % 4294967296) % 4294967296 = (mask &&& UInt32.ofNat n).toNat
    omega
  simp only [List.cons_append, List.nil_append, Wasm.wp_localGet_cons, hLoc0, hVals]
  refine wp_terminatesWith_call hValRun ?_
  simp only [Wasm.wp_localGet_cons, hLoc0', Wasm.wp_const_cons]
  refine wp_terminatesWith_call (hLowRun []) ?_
  simp only [Wasm.wp_const_cons, Wasm.wp_and_cons, Wasm.wp_extendUI32_cons,
    Wasm.wp_wrapI64_cons, hWrap, Wasm.wp_ret_cons]
  simp [FirTalos.Correctness.FunctionBodyPost, arguments, Wasm.Function.numParams,
    hParamKind, hRetKind]

/-- Unified `Wasm.TerminatesWith` for the 2 proof-carrying 32-bit `ofNatLT`
helpers in `ResidentFixedWidth`: `UInt8.ofNatLT` and `UInt32.ofNatLT`. -/
theorem terminatesWith_ofNatLT32
    {host : Type} {sm : Fir.Wasm.Module} {m : Wasm.Module} {env : Wasm.HostEnv host}
    (H : BigNumericNatHelpers sm m env)
    {decl : Name} {resKind : AbiKind} {mask : UInt32}
    {targetFn : Wasm.Function} {fnIdx : Nat}
    {heap : MemoryState} {store : Wasm.Store host} {word proofWord : UInt32} {n : Nat}
    {tail : List Wasm.Value}
    (resI32 : FirTalos.abiKind resKind = .i32)
    (adapted : FirTalos.function sm (ofNatLT32Function decl resKind mask) = .ok targetFn)
    (notImport : m.imports[fnIdx]? = none)
    (found : m.funcs[fnIdx - m.imports.length]? = some targetFn)
    (memRel : ResidentMemoryRel heap store.mem)
    (natRel : NatWordRel heap word n) :
    Wasm.TerminatesWith env m fnIdx store (.i32 proofWord :: .i32 word :: tail)
      (fun final values => final = store ∧ values = .i32 (mask &&& UInt32.ofNat n) :: tail) := by
  obtain ⟨paramsEq, _localsEq, resultsEq⟩ :=
    FirTalos.Correctness.function_preserves_signature adapted
  have hValIdx : FirTalos.findFVar? [(valueParam, AbiKind.tobject), (proofParam, AbiKind.erased)]
      valueParam = some 0 := by decide
  have hProg : FirTalos.instructions sm (ofNatLT32Function decl resKind mask) []
      (ofNatLT32Function decl resKind mask).body =
      .ok [.localGet 0, .call H.validateNaturalIdx, .localGet 0, .const 0,
        .call H.naturalLowIdx, .const mask, .and, .extendUI32, .wrapI64, .ret] := by
    simp [ofNatLT32Function, retypedI32Function, retypeI32Result, FirTalos.instructions,
      FirTalos.instruction, hValIdx, H.validateNaturalCall, H.naturalLowCall,
      Bind.bind, Except.bind, pure, Except.pure]
  have hBody := adapted_body_eq adapted hProg
  have hRetKind : targetFn.results = [.i32] := by
    rw [resultsEq]; simp [ofNatLT32Function, retypedI32Function, resI32]
  have hParamKind : targetFn.params = [.i32, .i32] := by
    rw [paramsEq]; rfl
  apply FirTalos.Correctness.terminatesWith_of_wp_body_at notImport found
  rw [hBody]
  set arguments := .i32 proofWord :: .i32 word :: tail
  set entry := targetFn.toLocals (arguments.take targetFn.numParams).reverse
  have hLoc0 : entry.get 0 = some (.i32 word) := by
    simp [entry, arguments, Wasm.Function.toLocals, Wasm.Function.numParams, hParamKind]
  have hLoc0' (vs : List Wasm.Value) : ({ entry with values := vs } : Wasm.Locals).get 0 = some (.i32 word) := hLoc0
  have hVals : entry.values = [] := by simp [entry, Wasm.Function.toLocals]
  obtain ⟨low, _, hLowEq, _, hLowRun, _⟩ := H.limbZero memRel natRel
  have hValRun := H.validateNatural (tail := []) memRel natRel
  have hWrap : UInt32.ofNat ((UInt64.ofNat (mask &&& low).toNat).toNat % 2 ^ 32) =
      mask &&& UInt32.ofNat n := by
    rw [hLowEq]
    apply UInt32.toNat_inj.mp
    rw [UInt32.toNat_ofNat', UInt64.toNat_ofNat_of_lt' (Nat.lt_trans (mask &&& UInt32.ofNat n).toNat_lt (by decide))]
    have hLt := (mask &&& UInt32.ofNat n).toNat_lt
    change ((mask &&& UInt32.ofNat n).toNat % 4294967296) % 4294967296 = (mask &&& UInt32.ofNat n).toNat
    omega
  simp only [List.cons_append, List.nil_append, Wasm.wp_localGet_cons, hLoc0, hVals]
  refine wp_terminatesWith_call hValRun ?_
  simp only [Wasm.wp_localGet_cons, hLoc0', Wasm.wp_const_cons]
  refine wp_terminatesWith_call (hLowRun []) ?_
  simp only [Wasm.wp_const_cons, Wasm.wp_and_cons, Wasm.wp_extendUI32_cons,
    Wasm.wp_wrapI64_cons, hWrap, Wasm.wp_ret_cons]
  simp [FirTalos.Correctness.FunctionBodyPost, arguments, Wasm.Function.numParams,
    hParamKind, hRetKind]

/-- Unified `Wasm.TerminatesWith` for `UInt64.ofBitVec` and `UInt64.ofNat`. -/
theorem terminatesWith_uint64OfNatural
    {host : Type} {sm : Fir.Wasm.Module} {m : Wasm.Module} {env : Wasm.HostEnv host}
    (H : BigNumericNatHelpers sm m env)
    {decl : Name} {targetFn : Wasm.Function} {fnIdx : Nat}
    {heap : MemoryState} {store : Wasm.Store host} {word : UInt32} {n : Nat}
    {tail : List Wasm.Value}
    (adapted : FirTalos.function sm (uint64OfNaturalFunction decl) = .ok targetFn)
    (notImport : m.imports[fnIdx]? = none)
    (found : m.funcs[fnIdx - m.imports.length]? = some targetFn)
    (memRel : ResidentMemoryRel heap store.mem)
    (natRel : NatWordRel heap word n) :
    Wasm.TerminatesWith env m fnIdx store (.i32 word :: tail)
      (fun final values => final = store ∧ values = .i64 (UInt64.ofNat n) :: tail) := by
  obtain ⟨paramsEq, _localsEq, resultsEq⟩ :=
    FirTalos.Correctness.function_preserves_signature adapted
  have hValIdx : FirTalos.findFVar? [(valueParam, AbiKind.tobject)] valueParam = some 0 := by decide
  have hProg : FirTalos.instructions sm (uint64OfNaturalFunction decl) []
      (uint64OfNaturalFunction decl).body =
      .ok [.localGet 0, .call H.validateNaturalIdx, .localGet 0, .const 0,
        .call H.naturalHighIdx, .extendUI32, .constI64 32, .shlI64,
        .localGet 0, .const 0, .call H.naturalLowIdx, .extendUI32, .orI64, .ret] := by
    simp [uint64OfNaturalFunction, FirTalos.instructions, FirTalos.instruction,
      hValIdx, H.validateNaturalCall, H.naturalHighCall, H.naturalLowCall,
      Bind.bind, Except.bind, pure, Except.pure]
  have hBody := adapted_body_eq adapted hProg
  have hRetKind : targetFn.results = [.i64] := by rw [resultsEq]; rfl
  have hParamKind : targetFn.params = [.i32] := by rw [paramsEq]; rfl
  apply FirTalos.Correctness.terminatesWith_of_wp_body_at notImport found
  rw [hBody]
  set arguments := .i32 word :: tail
  set entry := targetFn.toLocals (arguments.take targetFn.numParams).reverse
  have hLoc0 : entry.get 0 = some (.i32 word) := by
    simp [entry, arguments, Wasm.Function.toLocals, Wasm.Function.numParams, hParamKind]
  have hLoc0' (vs : List Wasm.Value) : ({ entry with values := vs } : Wasm.Locals).get 0 = some (.i32 word) := hLoc0
  have hVals : entry.values = [] := by simp [entry, Wasm.Function.toLocals]
  obtain ⟨low, high, _, hJoin, hLowRun, hHighRun⟩ := H.limbZero memRel natRel
  have hValRun := H.validateNatural (tail := []) memRel natRel
  have hOrSym : UInt64.ofNat high.toNat <<< 32 ||| UInt64.ofNat low.toNat = UInt64.ofNat n := hJoin
  have hOrSym' : UInt64.ofNat low.toNat ||| UInt64.ofNat high.toNat <<< 32 = UInt64.ofNat n := by
    rw [UInt64.or_comm]; exact hJoin
  simp only [List.cons_append, List.nil_append, Wasm.wp_localGet_cons, hLoc0, hVals]
  refine wp_terminatesWith_call hValRun ?_
  simp only [Wasm.wp_localGet_cons, hLoc0', Wasm.wp_const_cons]
  refine wp_terminatesWith_call (hHighRun []) ?_
  simp only [Wasm.wp_extendUI32_cons, Wasm.wp_constI64_cons, Wasm.wp_shlI64_cons,
    Wasm.wp_localGet_cons, hLoc0', Wasm.wp_const_cons]
  refine wp_terminatesWith_call (hLowRun [.i64 (UInt64.ofNat high.toNat <<< (32 % 64))]) ?_
  simp only [Wasm.wp_extendUI32_cons, Wasm.wp_orI64_cons, show (32 % 64 : UInt64) = 32 by decide,
    hOrSym, Wasm.wp_ret_cons]
  simp [FirTalos.Correctness.FunctionBodyPost, arguments, Wasm.Function.numParams,
    hParamKind, hRetKind]

/-- `Wasm.TerminatesWith` for `UInt64.ofNatLT` (erased proof argument on stack top). -/
theorem terminatesWith_uint64OfNatLT
    {host : Type} {sm : Fir.Wasm.Module} {m : Wasm.Module} {env : Wasm.HostEnv host}
    (H : BigNumericNatHelpers sm m env)
    {targetFn : Wasm.Function} {fnIdx : Nat}
    {heap : MemoryState} {store : Wasm.Store host} {word proofWord : UInt32} {n : Nat}
    {tail : List Wasm.Value}
    (adapted : FirTalos.function sm ResidentFixedWidth.uint64OfNatLTFunction = .ok targetFn)
    (notImport : m.imports[fnIdx]? = none)
    (found : m.funcs[fnIdx - m.imports.length]? = some targetFn)
    (memRel : ResidentMemoryRel heap store.mem)
    (natRel : NatWordRel heap word n) :
    Wasm.TerminatesWith env m fnIdx store (.i32 proofWord :: .i32 word :: tail)
      (fun final values => final = store ∧ values = .i64 (UInt64.ofNat n) :: tail) := by
  obtain ⟨paramsEq, _localsEq, resultsEq⟩ :=
    FirTalos.Correctness.function_preserves_signature adapted
  have hValIdx : FirTalos.findFVar? [(valueParam, AbiKind.tobject), (proofParam, AbiKind.erased)]
      valueParam = some 0 := by decide
  have hProg : FirTalos.instructions sm ResidentFixedWidth.uint64OfNatLTFunction []
      ResidentFixedWidth.uint64OfNatLTFunction.body =
      .ok [.localGet 0, .call H.validateNaturalIdx, .localGet 0, .const 0,
        .call H.naturalHighIdx, .extendUI32, .constI64 32, .shlI64,
        .localGet 0, .const 0, .call H.naturalLowIdx, .extendUI32, .orI64, .ret] := by
    simp [ResidentFixedWidth.uint64OfNatLTFunction, uint64OfNaturalFunction,
      FirTalos.instructions, FirTalos.instruction, hValIdx, H.validateNaturalCall,
      H.naturalHighCall, H.naturalLowCall, Bind.bind, Except.bind, pure, Except.pure]
  have hBody := adapted_body_eq adapted hProg
  have hRetKind : targetFn.results = [.i64] := by rw [resultsEq]; rfl
  have hParamKind : targetFn.params = [.i32, .i32] := by rw [paramsEq]; rfl
  apply FirTalos.Correctness.terminatesWith_of_wp_body_at notImport found
  rw [hBody]
  set arguments := .i32 proofWord :: .i32 word :: tail
  set entry := targetFn.toLocals (arguments.take targetFn.numParams).reverse
  have hLoc0 : entry.get 0 = some (.i32 word) := by
    simp [entry, arguments, Wasm.Function.toLocals, Wasm.Function.numParams, hParamKind]
  have hLoc0' (vs : List Wasm.Value) : ({ entry with values := vs } : Wasm.Locals).get 0 = some (.i32 word) := hLoc0
  have hVals : entry.values = [] := by simp [entry, Wasm.Function.toLocals]
  obtain ⟨low, high, _, hJoin, hLowRun, hHighRun⟩ := H.limbZero memRel natRel
  have hValRun := H.validateNatural (tail := []) memRel natRel
  have hOrSym : UInt64.ofNat high.toNat <<< 32 ||| UInt64.ofNat low.toNat = UInt64.ofNat n := hJoin
  have hOrSym' : UInt64.ofNat low.toNat ||| UInt64.ofNat high.toNat <<< 32 = UInt64.ofNat n := by
    rw [UInt64.or_comm]; exact hJoin
  simp only [List.cons_append, List.nil_append, Wasm.wp_localGet_cons, hLoc0, hVals]
  refine wp_terminatesWith_call hValRun ?_
  simp only [Wasm.wp_localGet_cons, hLoc0', Wasm.wp_const_cons]
  refine wp_terminatesWith_call (hHighRun []) ?_
  simp only [Wasm.wp_extendUI32_cons, Wasm.wp_constI64_cons, Wasm.wp_shlI64_cons,
    Wasm.wp_localGet_cons, hLoc0', Wasm.wp_const_cons]
  refine wp_terminatesWith_call (hLowRun [.i64 (UInt64.ofNat high.toNat <<< (32 % 64))]) ?_
  simp only [Wasm.wp_extendUI32_cons, Wasm.wp_orI64_cons, show (32 % 64 : UInt64) = 32 by decide,
    hOrSym, Wasm.wp_ret_cons]
  simp [FirTalos.Correctness.FunctionBodyPost, arguments, Wasm.Function.numParams,
    hParamKind, hRetKind]

/-- `Wasm.TerminatesWith` for `ResidentUSize.ofNatFunction` and
`ResidentUSize.ofNatLTFunction` over any canonical `NatWordRel`. -/
theorem terminatesWith_usizeOfNatKind
    {host : Type} {sm : Fir.Wasm.Module} {m : Wasm.Module} {env : Wasm.HostEnv host}
    (H : BigNumericNatHelpers sm m env)
    {kind : FirTalos.Concrete.ResidentUSize.NatConversionKind}
    {targetFn : Wasm.Function} {fnIdx : Nat}
    {heap : MemoryState} {store : Wasm.Store host} {word : UInt32} {n : Nat}
    {tail : List Wasm.Value}
    (adapted : FirTalos.function sm
      (FirTalos.Concrete.ResidentUSize.conversionFunction kind) = .ok targetFn)
    (notImport : m.imports[fnIdx]? = none)
    (found : m.funcs[fnIdx - m.imports.length]? = some targetFn)
    (memRel : ResidentMemoryRel heap store.mem)
    (natRel : NatWordRel heap word n) :
    Wasm.TerminatesWith env m fnIdx store
      (FirTalos.Concrete.ResidentUSize.callArguments kind word ++ tail)
      (fun final values => final = store ∧ values = .i32 (UInt32.ofNat n) :: tail) := by
  cases natRel with
  | immediate n h =>
    have hNLt : n < UInt32.size := Nat.lt_of_le_of_lt h (by decide)
    have hFits : (UInt32.ofNat n).toNat ≤ maxImmediatePayload := by
      rw [UInt32.toNat_ofNat_of_lt' hNLt]; exact h
    have hValIdx : FirTalos.findFVar?
        ((FirTalos.Concrete.ResidentUSize.conversionFunction kind).params.toList ++
          (FirTalos.Concrete.ResidentUSize.conversionFunction kind).locals.toList)
        (FirTalos.Concrete.ResidentUSize.conversionFunction kind).params[0]!.1 = some 0 := by
      cases kind <;> decide
    have hFallback :=
      FirTalos.Concrete.ResidentUSize.instructions_checkedSource (labels := [none]) hValIdx
        H.validateNaturalCall H.naturalLowCall
    have hRun := FirTalos.Concrete.ResidentUSize.terminatesWith_conversionFunctionImmediate_of_adapted
      (kind := kind) (env := env) (store := store) (payload := UInt32.ofNat n) (tail := tail)
      hFits adapted notImport found
      (FirTalos.Concrete.ResidentUSize.conversionFunction_shape_exact kind) hFallback
    have hEncEq : (Word32.encodeImmediate (UInt32.ofNat n).toNat hFits).value =
        (Word32.encodeImmediate n h).value := by
      simp [Word32.encodeImmediate, UInt32.toNat_ofNat_of_lt' hNLt]
    rw [hEncEq] at hRun
    exact hRun
  | heap addr n hdr adm =>
    obtain ⟨low, _, hLowEq, _, hLowRun, _⟩ := H.limbZero memRel (.heap addr n hdr adm)
    have hFacts := MemoryState.PrefixExtension.readLiveHeader_facts heap addr hdr adm.headerRead
    have hNotImm : (1 : UInt32) &&& UInt32.ofNat addr.value = 0 :=
      FirTalos.Concrete.ResidentBigNumeric.heapWord_selected addr hFacts.1
    have hCalls : FirTalos.Concrete.ResidentUSize.CheckedNaturalCalls env m
        H.validateNaturalIdx H.naturalLowIdx store (UInt32.ofNat addr.value) n low := {
      modulo := hLowEq
      validate := fun tail => H.validateNatural (tail := tail) memRel (.heap addr n hdr adm)
      low := fun tail => hLowRun tail }
    exact FirTalos.Concrete.ResidentUSize.terminatesWith_conversionFunctionChecked_of_adapted
      adapted H.validateNaturalCall H.naturalLowCall notImport found hCalls hNotImm

/-- Exact WP refinement for `ResidentUSize.ofNatCallSiteRewrite` (fast-path
immediate shift, cold-path call to `fir_ext_USize_ofNat`) over any canonical
`NatWordRel`. -/
theorem wp_usizeOfNatCallSiteRewrite
    {host : Type} {m : Wasm.Module} {env : Wasm.HostEnv host}
    {valSlot resSlot helperIdx : Nat}
    {heap : MemoryState} {store : Wasm.Store host}
    {locals : Wasm.Locals} {word : UInt32} {n : Nat}
    {tail : List Wasm.Value} {rest : Wasm.Program} {Q : Wasm.Assertion host}
    (valInBounds : valSlot < locals.params.length + locals.locals.length)
    (resInBounds : resSlot < locals.params.length + locals.locals.length)
    (_distinct : valSlot ≠ resSlot)
    (natRel : NatWordRel heap word n)
    (coldRun : (1 : UInt32) &&& word = 0 →
      Wasm.TerminatesWith env m helperIdx store (.i32 word :: tail)
        (fun final values => final = store ∧ values = .i32 (UInt32.ofNat n) :: tail))
    (hNext : ∀ locals',
      locals'.values = .i32 (UInt32.ofNat n) :: tail →
      locals'.params.length = locals.params.length →
      locals'.locals.length = locals.locals.length →
      (∀ k, k ≠ valSlot → k ≠ resSlot → locals'.get k = locals.get k) →
      Wasm.wp m rest Q store locals' env) :
    Wasm.wp m ([.localSet valSlot, .localGet valSlot, .const 1, .and,
      .iff 0 0 [.localGet valSlot, .const 1, .shrU, .extendUI32, .wrapI64, .localSet resSlot]
               [.localGet valSlot, .call helperIdx, .localSet resSlot],
      .localGet resSlot] ++ rest) Q store { locals with values := .i32 word :: tail } env := by
  obtain ⟨l1, hSet1⟩ := FirTalos.Correctness.locals_set?_exists
    (locals := { locals with values := .i32 word :: tail }) (index := valSlot)
    (value := .i32 word) valInBounds
  have hUp1 := FirTalos.Correctness.localUpdate_of_set? hSet1
  have hLen1 := FirTalos.Correctness.locals_lengths_of_set? hSet1
  have hResIn1 : resSlot < l1.params.length + l1.locals.length := by
    rw [hLen1.1, hLen1.2]; exact resInBounds
  have hGet1 (vs : List Wasm.Value) : ({ l1 with values := vs } : Wasm.Locals).get valSlot = some (.i32 word) := hUp1.1
  simp only [List.cons_append, List.nil_append, Wasm.wp_localSet_cons, hSet1,
    Wasm.wp_localGet_cons, hGet1, Wasm.wp_const_cons, Wasm.wp_and_cons]
  cases natRel with
  | immediate n h =>
    have hOdd := encodeImmediate_and_one n h
    rw [hOdd]
    apply Wasm.wp_iff_cons rfl
    rw [ite_eq_left (by decide : (1 : UInt32) ≠ 0)]
    have hShr : UInt32.ofNat (Word32.encodeImmediate n h).value >>> (1 % 32) = UInt32.ofNat n :=
      encodeImmediate_shr_one n h
    have hWrap : UInt32.ofNat ((UInt64.ofNat (UInt32.ofNat n).toNat).toNat % 2 ^ 32) = UInt32.ofNat n := by
      apply UInt32.toNat_inj.mp
      rw [UInt32.toNat_ofNat', UInt64.toNat_ofNat_of_lt' (Nat.lt_trans (UInt32.ofNat n).toNat_lt (by decide))]
      have hLt := (UInt32.ofNat n).toNat_lt
      change ((UInt32.ofNat n).toNat % 4294967296) % 4294967296 = (UInt32.ofNat n).toNat
      omega
    obtain ⟨l2, hSet2⟩ := FirTalos.Correctness.locals_set?_exists
      (locals := { l1 with values := .i32 (UInt32.ofNat n) :: tail })
      (index := resSlot) (value := .i32 (UInt32.ofNat n)) hResIn1
    have hUp2 := FirTalos.Correctness.localUpdate_of_set? hSet2
    have hLen2 := FirTalos.Correctness.locals_lengths_of_set? hSet2
    have hGet2 (vs : List Wasm.Value) : ({ l2 with values := vs } : Wasm.Locals).get resSlot = some (.i32 (UInt32.ofNat n)) := hUp2.1
    simp only [Wasm.wp_localGet_cons, hGet1, Wasm.wp_const_cons, Wasm.wp_shrU_cons,
      hShr, Wasm.wp_extendUI32_cons, Wasm.wp_wrapI64_cons, hWrap, Wasm.wp_localSet_cons, hSet2,
      Wasm.wp_nil, List.take_zero, List.drop_zero, List.nil_append, hGet2]
    exact hNext { l2 with values := .i32 (UInt32.ofNat n) :: tail } rfl
      (by simpa [hLen2.1] using hLen1.1) (by simpa [hLen2.2] using hLen1.2)
      (fun k hk1 hk2 => by
        change l2.get k = locals.get k
        rw [hUp2.2 hk2]
        exact hUp1.2 hk1)
  | heap addr n hdr adm =>
    have hFacts := MemoryState.PrefixExtension.readLiveHeader_facts heap addr hdr adm.headerRead
    have hEven : (1 : UInt32) &&& UInt32.ofNat addr.value = 0 :=
      FirTalos.Concrete.ResidentBigNumeric.heapWord_selected addr hFacts.1
    rw [hEven]
    apply Wasm.wp_iff_cons rfl
    simp only [ne_eq, not_true_eq_false, ↓reduceIte]
    simp only [Wasm.wp_localGet_cons, hGet1]
    refine wp_terminatesWith_call (coldRun hEven) ?_
    obtain ⟨l2, hSet2⟩ := FirTalos.Correctness.locals_set?_exists
      (locals := { l1 with values := .i32 (UInt32.ofNat n) :: tail })
      (index := resSlot) (value := .i32 (UInt32.ofNat n)) hResIn1
    have hUp2 := FirTalos.Correctness.localUpdate_of_set? hSet2
    have hLen2 := FirTalos.Correctness.locals_lengths_of_set? hSet2
    have hGet2 (vs : List Wasm.Value) : ({ l2 with values := vs } : Wasm.Locals).get resSlot = some (.i32 (UInt32.ofNat n)) := hUp2.1
    simp only [Wasm.wp_localSet_cons, hSet2, Wasm.wp_nil, List.take_zero, List.drop_zero,
      List.nil_append, hGet2]
    exact hNext { l2 with values := .i32 (UInt32.ofNat n) :: tail } rfl
      (by simpa [hLen2.1] using hLen1.1) (by simpa [hLen2.2] using hLen1.2)
      (fun k hk1 hk2 => by
        change l2.get k = locals.get k
        rw [hUp2.2 hk2]
        exact hUp1.2 hk1)

/-! ### `Linking.Operation` over `ScalarStore` for all 12 non-allocating `Nat → FixedWidth` ops -/

/-- Exact catalog of the 12 non-allocating `Nat → FixedWidth` conversions. -/
inductive NonAllocNatConv where
  | uint8OfBitVec
  | uint8OfNat
  | uint8OfNatLT
  | uint16OfNat
  | uint32OfBitVec
  | uint32OfNat
  | uint32OfNatLT
  | uint64OfBitVec
  | uint64OfNat
  | uint64OfNatLT
  | usizeOfNat
  | usizeOfNatLT
  deriving DecidableEq, Repr

def NonAllocNatConv.declName : NonAllocNatConv → Name
  | .uint8OfBitVec => ``UInt8.ofBitVec
  | .uint8OfNat => ``UInt8.ofNat
  | .uint8OfNatLT => ``UInt8.ofNatLT
  | .uint16OfNat => ``UInt16.ofNat
  | .uint32OfBitVec => ``UInt32.ofBitVec
  | .uint32OfNat => ``UInt32.ofNat
  | .uint32OfNatLT => ``UInt32.ofNatLT
  | .uint64OfBitVec => ``UInt64.ofBitVec
  | .uint64OfNat => ``UInt64.ofNat
  | .uint64OfNatLT => ``UInt64.ofNatLT
  | .usizeOfNat => ``USize.ofNat
  | .usizeOfNatLT => ``USize.ofNatLT

def NonAllocNatConv.helperFn : NonAllocNatConv → Fir.Wasm.Function
  | .uint8OfBitVec => ResidentFixedWidth.uint8OfBitVecFunction
  | .uint8OfNat => ResidentFixedWidth.uint8OfNatFunction
  | .uint8OfNatLT => ResidentFixedWidth.uint8OfNatLTFunction
  | .uint16OfNat => ResidentFixedWidth.ofNatFunction
  | .uint32OfBitVec => ResidentFixedWidth.uint32OfBitVecFunction
  | .uint32OfNat => ResidentFixedWidth.uint32OfNatFunction
  | .uint32OfNatLT => ResidentFixedWidth.uint32OfNatLTFunction
  | .uint64OfBitVec => ResidentFixedWidth.uint64OfBitVecFunction
  | .uint64OfNat => ResidentFixedWidth.uint64OfNatFunction
  | .uint64OfNatLT => ResidentFixedWidth.uint64OfNatLTFunction
  | .usizeOfNat => ResidentUSize.ofNatFunction
  | .usizeOfNatLT => ResidentUSize.ofNatLTFunction

def NonAllocNatConv.hasProof : NonAllocNatConv → Bool
  | .uint8OfNatLT | .uint32OfNatLT | .uint64OfNatLT | .usizeOfNatLT => true
  | _ => false

def NonAllocNatConv.isBounded : NonAllocNatConv → Bool
  | .uint8OfBitVec | .uint8OfNatLT | .uint32OfBitVec | .uint32OfNatLT
  | .uint64OfBitVec | .uint64OfNatLT | .usizeOfNatLT => true
  | _ => false

def NonAllocNatConv.resultScalar : NonAllocNatConv → ScalarType
  | .uint8OfBitVec | .uint8OfNat | .uint8OfNatLT => .uint8
  | .uint16OfNat => .uint16
  | .uint32OfBitVec | .uint32OfNat | .uint32OfNatLT => .uint32
  | .uint64OfBitVec | .uint64OfNat | .uint64OfNatLT => .uint64
  | .usizeOfNat | .usizeOfNatLT => .usize

def NonAllocNatConv.resultAbiKind : NonAllocNatConv → AbiKind
  | .uint8OfBitVec | .uint8OfNat | .uint8OfNatLT => .uint8
  | .uint16OfNat => .uint16
  | .uint32OfBitVec | .uint32OfNat | .uint32OfNatLT => .uint32
  | .uint64OfBitVec | .uint64OfNat | .uint64OfNatLT => .uint64
  | .usizeOfNat | .usizeOfNatLT => .usize

def NonAllocNatConv.evalValue (k : NonAllocNatConv) (n : Nat) : Wasm.Value :=
  match k with
  | .uint8OfBitVec | .uint8OfNat | .uint8OfNatLT => .i32 (UInt8.ofNat n).toUInt32
  | .uint16OfNat => .i32 (UInt16.ofNat n).toUInt32
  | .uint32OfBitVec | .uint32OfNat | .uint32OfNatLT
  | .usizeOfNat | .usizeOfNatLT => .i32 (UInt32.ofNat n)
  | .uint64OfBitVec | .uint64OfNat | .uint64OfNatLT => .i64 (UInt64.ofNat n)

private theorem fn1?_gives_scalar {α β : Type} [Leaf α] [Leaf β] {f : α → Option β}
    (gives : ∀ y : β, ∃ sv, Leaf.give y = .scalar sv) {args : List Content} {c : Content}
    (ok : fn1? f args = some c) : ∃ sv, c = .scalar sv := by
  cases args with
  | nil => simp [fn1?] at ok
  | cons x xs =>
    cases xs with
    | cons _ _ => simp [fn1?] at ok
    | nil =>
      simp only [fn1?, Bind.bind, Option.bind, pure] at ok
      cases h1 : (Leaf.read x : Option α) with
      | none => simp [h1] at ok
      | some a =>
        simp only [h1] at ok
        cases h2 : f a with
        | none => simp [h2] at ok
        | some b =>
          simp only [h2, Option.some.injEq] at ok
          rw [← ok]; exact gives b

private theorem fn2?_gives_scalar {α β γ : Type} [Leaf α] [Leaf β] [Leaf γ] {f : α → β → Option γ}
    (gives : ∀ y : γ, ∃ sv, Leaf.give y = .scalar sv) {args : List Content} {c : Content}
    (ok : fn2? f args = some c) : ∃ sv, c = .scalar sv := by
  cases args with
  | nil => simp [fn2?] at ok
  | cons x xs =>
    cases xs with
    | nil => simp [fn2?] at ok
    | cons y ys =>
      cases ys with
      | cons _ _ => simp [fn2?] at ok
      | nil =>
        simp only [fn2?, Bind.bind, Option.bind, pure] at ok
        cases h1 : (Leaf.read x : Option α) with
        | none => simp [h1] at ok
        | some a =>
          simp only [h1] at ok
          cases h2 : (Leaf.read y : Option β) with
          | none => simp [h2] at ok
          | some b =>
            simp only [h2] at ok
            cases h3 : f a b with
            | none => simp [h3] at ok
            | some r =>
              simp only [h3, Option.some.injEq] at ok
              rw [← ok]; exact gives r

/-- Every `NonAllocNatConv` always returns a scalar (never a heap leaf) in `scalarTable`. -/
theorem NonAllocNatConv.returns_scalar (k : NonAllocNatConv) (args : List Content) (c : Content)
    (ok : scalarTable k.declName args = some c) : ∃ sv, c = .scalar sv := by
  cases k with
  | uint8OfBitVec => exact fn1?_gives_scalar (α := Nat) (β := UInt8) (fun y => ⟨.uint8 y, rfl⟩) ok
  | uint8OfNat => exact fn1?_gives_scalar (α := Nat) (β := UInt8) (fun y => ⟨.uint8 y, rfl⟩) ok
  | uint8OfNatLT => exact fn2?_gives_scalar (α := Nat) (β := Gone) (γ := UInt8) (fun y => ⟨.uint8 y, rfl⟩) ok
  | uint16OfNat => exact fn1?_gives_scalar (α := Nat) (β := UInt16) (fun y => ⟨.uint16 y, rfl⟩) ok
  | uint32OfBitVec => exact fn1?_gives_scalar (α := Nat) (β := UInt32) (fun y => ⟨.uint32 y, rfl⟩) ok
  | uint32OfNat => exact fn1?_gives_scalar (α := Nat) (β := UInt32) (fun y => ⟨.uint32 y, rfl⟩) ok
  | uint32OfNatLT => exact fn2?_gives_scalar (α := Nat) (β := Gone) (γ := UInt32) (fun y => ⟨.uint32 y, rfl⟩) ok
  | uint64OfBitVec => exact fn1?_gives_scalar (α := Nat) (β := UInt64) (fun y => ⟨.uint64 y, rfl⟩) ok
  | uint64OfNat => exact fn1?_gives_scalar (α := Nat) (β := UInt64) (fun y => ⟨.uint64 y, rfl⟩) ok
  | uint64OfNatLT => exact fn2?_gives_scalar (α := Nat) (β := Gone) (γ := UInt64) (fun y => ⟨.uint64 y, rfl⟩) ok
  | usizeOfNat => exact fn1?_gives_scalar (α := Nat) (β := Word) (fun y => ⟨.usize y, rfl⟩) ok
  | usizeOfNatLT => exact fn2?_gives_scalar (α := Nat) (β := Gone) (γ := Word) (fun y => ⟨.usize y, rfl⟩) ok

/-- Every `NonAllocNatConv` is strictly non-allocating in `scalarTable`. -/
theorem NonAllocNatConv.noLeaf (k : NonAllocNatConv) (args : List Content) (c : Content)
    (ok : scalarTable k.declName args = some c) (o) : c ≠ .leaf o := by
  obtain ⟨_, rfl⟩ := k.returns_scalar args c ok
  intro h; cases h

/-- Live external call with canonical heap naturals. -/
def CanonicalNatCall (m : Spec.Module) (tables : ClosureTables) (n : Name)
    (args : Array ConcreteValue) (s : MemoryState) : Prop :=
  ∃ (q : Spec.Request .bits32) (h : Spec.Heap .bits32) (am : AddrMap),
    n = q.name ∧ q.wellFormed m ∧ LiveArgs h q.args ∧
    MemRel true tables h s am ∧ CanonicalNaturalHeap h s am ∧
    TraceRel (SpecValueRel am) args q.args

/-- Target oracle restricted to live calls with canonical heap naturals. -/
noncomputable def canonicalNatTarget (m : Spec.Module) (tables : ClosureTables)
    (tgt : TargetOracle) : TargetOracle := by
  classical
  exact fun n args s w =>
    if CanonicalNatCall m tables n args s then tgt n args s w
    else .refuse "no canonical live natural arguments"

theorem canonicalNatTarget_of_return {m : Spec.Module} {tables : ClosureTables}
    {tgt : TargetOracle} {a a' : Wasm.Store Host} {op : ExternalOperation}
    {kind : Fir.Wasm.AbiKind} {args vs : List Wasm.Value} {lanes : List LaneValue}
    (pinned : a.host.externals = hostedServices.externals (canonicalNatTarget m tables tgt))
    (ordinary : op.isPanicCore = false)
    (decoded : decodePhysicalLanes 0 op.signature.params.toList args = .ok lanes)
    (ran : (externalFn op kind).invoke a args = .Return vs a') :
    CanonicalNatCall m tables op.name (lanes.toArray.map ConcreteValue.ofLaneValue)
      a.host.runtime.heap := by
  by_contra bad
  have refused : a.host.externals.call (concreteExternalRequest op kind lanes.toArray)
      a.host.runtime = .error (.source (.externalFailure op.name "no canonical live natural arguments")) := by
    rw [pinned]
    simp only [hostedServices, concreteExternalRequest, ordinary, Bool.false_eq_true,
      ↓reduceIte, ExternalOracleReply, canonicalNatTarget, bad]
  simp [externalFn, externalStep, decoded, ConcreteExternalImpl.invoke, refused, trap] at ran

theorem call_of_canonicalNat {m : Spec.Module} {tables : ClosureTables} {tgt : TargetOracle}
    {req : ConcreteExternalRequest} {rt : ConcreteRuntimeState}
    {resp : ConcreteExternalResponse}
    (ok : (hostedServices.externals (canonicalNatTarget m tables tgt)).call req rt = .ok resp) :
    (hostedServices.externals tgt).call req rt = .ok resp := by
  cases panic : req.isPanicCore with
  | true => simpa only [hostedServices, panic, ↓reduceIte] using ok
  | false =>
    by_cases pass : CanonicalNatCall m tables req.name (req.args.map ConcreteValue.ofLaneValue) rt.heap
    · simpa only [hostedServices, panic, ExternalOracleReply, canonicalNatTarget, pass, ↓reduceIte] using ok
    · simp [hostedServices, panic, ExternalOracleReply, canonicalNatTarget, pass] at ok

theorem canonicalNat_cursorGrow {Ext : Name → Prop} {m : Spec.Module} {tables : ClosureTables}
    {tgt : TargetOracle}
    (grows : ExternalCallCursorGrow Ext (hostedServices.externals tgt)) :
    ExternalCallCursorGrow Ext (hostedServices.externals (canonicalNatTarget m tables tgt)) := by
  intro _ _ _ member ok
  exact grows member (call_of_canonicalNat ok)

theorem canonicalNat_observe_none {m : Spec.Module} {tables : ClosureTables} {tgt : TargetOracle}
    {e : ConcreteExternalEvent} (silent : hostedServices.observe tgt e = none) :
    hostedServices.observe (canonicalNatTarget m tables tgt) e = none := by
  cases panic : e.isPanicCore with
  | true => simpa only [hostedServices, panic, ↓reduceIte] using silent
  | false =>
    by_cases pass : CanonicalNatCall m tables e.name (e.args.map ConcreteValue.ofLaneValue) e.heapBefore
    · simpa only [hostedServices, panic, canonicalNatTarget, pass, ↓reduceIte] using silent
    · simp [hostedServices, panic, canonicalNatTarget, pass]

/-- Unified `Wasm.TerminatesWith` for all 12 `NonAllocNatConv` helpers. -/
theorem NonAllocNatConv.terminatesWith
    {host : Type} {sm : Fir.Wasm.Module} {m : Wasm.Module} {env : Wasm.HostEnv host}
    (H : BigNumericNatHelpers sm m env) (k : NonAllocNatConv)
    {targetFn : Wasm.Function} {fnIdx : Nat}
    {heap : MemoryState} {store : Wasm.Store host} {word : UInt32} {n : Nat}
    {tail : List Wasm.Value}
    (adapted : FirTalos.function sm k.helperFn = .ok targetFn)
    (notImport : m.imports[fnIdx]? = none)
    (found : m.funcs[fnIdx - m.imports.length]? = some targetFn)
    (memRel : ResidentMemoryRel heap store.mem)
    (natRel : NatWordRel heap word n) :
    Wasm.TerminatesWith env m fnIdx store
      ((if k.hasProof then [.i32 0, .i32 word] else [.i32 word]) ++ tail)
      (fun final values => final = store ∧ values = k.evalValue n :: tail) := by
  cases k with
  | uint8OfBitVec =>
    simpa [NonAllocNatConv.hasProof, NonAllocNatConv.evalValue, u32_ofNat_and_mask8] using
      terminatesWith_ofNat32 H rfl adapted notImport found memRel natRel
  | uint8OfNat =>
    simpa [NonAllocNatConv.hasProof, NonAllocNatConv.evalValue, u32_ofNat_and_mask8] using
      terminatesWith_ofNat32 H rfl adapted notImport found memRel natRel
  | uint8OfNatLT =>
    simpa [NonAllocNatConv.hasProof, NonAllocNatConv.evalValue, u32_ofNat_and_mask8] using
      terminatesWith_ofNatLT32 (proofWord := 0) H rfl adapted notImport found memRel natRel
  | uint16OfNat =>
    simpa [NonAllocNatConv.hasProof, NonAllocNatConv.evalValue, u32_ofNat_and_mask16] using
      terminatesWith_ofNat32 H rfl adapted notImport found memRel natRel
  | uint32OfBitVec =>
    simpa [NonAllocNatConv.hasProof, NonAllocNatConv.evalValue, u32_ofNat_and_mask32] using
      terminatesWith_ofNat32 H rfl adapted notImport found memRel natRel
  | uint32OfNat =>
    simpa [NonAllocNatConv.hasProof, NonAllocNatConv.evalValue, u32_ofNat_and_mask32] using
      terminatesWith_ofNat32 H rfl adapted notImport found memRel natRel
  | uint32OfNatLT =>
    simpa [NonAllocNatConv.hasProof, NonAllocNatConv.evalValue, u32_ofNat_and_mask32] using
      terminatesWith_ofNatLT32 (proofWord := 0) H rfl adapted notImport found memRel natRel
  | uint64OfBitVec =>
    simpa [NonAllocNatConv.hasProof, NonAllocNatConv.evalValue] using
      terminatesWith_uint64OfNatural H adapted notImport found memRel natRel
  | uint64OfNat =>
    simpa [NonAllocNatConv.hasProof, NonAllocNatConv.evalValue] using
      terminatesWith_uint64OfNatural H adapted notImport found memRel natRel
  | uint64OfNatLT =>
    simpa [NonAllocNatConv.hasProof, NonAllocNatConv.evalValue] using
      terminatesWith_uint64OfNatLT (proofWord := 0) H adapted notImport found memRel natRel
  | usizeOfNat =>
    simpa [NonAllocNatConv.hasProof, NonAllocNatConv.evalValue,
      FirTalos.Concrete.ResidentUSize.callArguments] using
      terminatesWith_usizeOfNatKind (kind := .plain) H adapted notImport found memRel natRel
  | usizeOfNatLT =>
    simpa [NonAllocNatConv.hasProof, NonAllocNatConv.evalValue,
      FirTalos.Concrete.ResidentUSize.callArguments] using
      terminatesWith_usizeOfNatKind (kind := .withProof) H adapted notImport found memRel natRel

/-- Exact decoding of a successful `scalarExternalTarget` response for any
`NonAllocNatConv`: extracts the natural `n`, proves the heap and world are
unchanged, and shows the encoded physical return matches `k.evalValue n`. -/
theorem NonAllocNatConv.scalarTarget_ok {mod : Spec.Module} (k : NonAllocNatConv)
    {args : Array ConcreteValue} {s s' : MemoryState} {w w' : Nat} {res : ConcreteValue}
    {obs : Option Observed}
    (hArgsSize : args.size = if k.hasProof then 2 else 1)
    (ok : scalarExternalTarget mod k.declName args s w = .ok res s' w' obs) :
    s' = s ∧ w' = w ∧ obs = none ∧
    ∃ (word : Word32) (n : Nat),
      (if k.hasProof then ∃ pw : Word32, args = #[.word32 word, .word32 pw]
       else args = #[.word32 word]) ∧
      (do let c ← decodeWord s word; (Leaf.read c : Option Nat)) = some n ∧
      (∃ d, mod.program.findDecl? k.declName = some d ∧
        ∃ p0, d.params[0]? = some p0 ∧ ∀ u, ImpureType.ofExpr? p0.type ≠ some (.scalar u)) ∧
      physicalOfLane res.toLaneValue = k.evalValue n := by
  unfold scalarExternalTarget withPublicHost at ok
  split at ok
  · simp at ok
  · unfold leafHost at ok
    cases hFind : mod.program.findDecl? k.declName with
    | none => simp [hFind] at ok
    | some d =>
      simp only [hFind] at ok
      split at ok
      · cases hXs : contentsAt s d.params args with
        | none => simp [hXs] at ok
        | some xs =>
          simp only [hXs, Option.bind_some] at ok
          cases hTab : scalarTable k.declName xs with
          | none => simp [hTab] at ok
          | some c' =>
            simp only [hTab] at ok
            split at ok
            · obtain ⟨sv, rfl⟩ := k.returns_scalar xs c' hTab
              simp only [answer, TargetReply.ok.injEq] at ok
              obtain ⟨rfl, rfl, rfl, rfl⟩ := ok
              refine ⟨rfl, rfl, rfl, ?_⟩
              have hDecode1 : ∀ {x : Content}, xs = [x] → args.size = 1 →
                  ∀ {n : Nat}, (Leaf.read x : Option Nat) = some n →
                  ∃ word : Word32, args = #[.word32 word] ∧
                    (do let c ← decodeWord s word; (Leaf.read c : Option Nat)) = some n ∧
                    (∃ p0, d.params[0]? = some p0 ∧ ∀ u, ImpureType.ofExpr? p0.type ≠ some (.scalar u)) := by
                intro x hxs hAS n hRn
                subst hxs
                unfold contentsAt at hXs
                cases hPs : d.params.toList with
                | nil => simp [hPs] at hXs
                | cons p0 ps =>
                  cases hArgs : args.toList with
                  | nil =>
                    have : args.toList.length = 1 := by simpa using hAS
                    simp [hArgs] at this
                  | cons a0 as0 =>
                    cases as0 with
                    | cons _ _ =>
                      have : args.toList.length = 1 := by simpa using hAS
                      simp [hArgs] at this
                    | nil =>
                      simp only [hPs, hArgs, List.zip_cons_cons, List.zip_nil_right,
                        List.mapM_cons, List.mapM_nil, Bind.bind, Option.bind, pure] at hXs
                      cases hD0 : decode s (paramType p0) a0 with
                      | none => simp [hD0] at hXs
                      | some y0 =>
                        simp only [hD0, Option.some.injEq, List.cons.injEq, and_true] at hXs
                        subst hXs
                        have hNotScalar : ∀ u, paramType p0 ≠ .scalar u := by
                          rintro u hu
                          rw [hu] at hD0
                          cases u <;> cases a0 <;> simp [decode] at hD0
                          all_goals (rw [← hD0] at hRn; simp [Leaf.read] at hRn)
                        have hP0Ns : ∀ u, ImpureType.ofExpr? p0.type ≠ some (.scalar u) := by
                          intro u hu
                          apply hNotScalar u
                          simp [paramType, hu]
                        have hAt0 : d.params[0]? = some p0 := by
                          rw [← Array.getElem?_toList, hPs]; rfl
                        cases a0 with
                        | word32 w =>
                          have hDW : decodeWord s w = some y0 := by
                            cases hT : paramType p0 with
                            | scalar u => exact (hNotScalar u hT).elim
                            | _ => simpa [decode, hT] using hD0
                          refine ⟨w, Array.toList_inj.mp hArgs, ?_, p0, hAt0, hP0Ns⟩
                          simp [hDW, hRn]
                        | word64 _ | float32 _ | float64 _ =>
                          cases hT : paramType p0 with
                          | scalar u => exact (hNotScalar u hT).elim
                          | _ => simp [decode, hT] at hD0
              have hDecode2 : ∀ {x y : Content}, xs = [x, y] → args.size = 2 →
                  ∀ {n : Nat}, (Leaf.read x : Option Nat) = some n →
                  (Leaf.read y : Option Gone) = some {} →
                  ∃ word pw : Word32, args = #[.word32 word, .word32 pw] ∧
                    (do let c ← decodeWord s word; (Leaf.read c : Option Nat)) = some n ∧
                    (∃ p0, d.params[0]? = some p0 ∧ ∀ u, ImpureType.ofExpr? p0.type ≠ some (.scalar u)) := by
                intro x y hxs hAS n hRn hRy
                subst hxs
                unfold contentsAt at hXs
                cases hPs : d.params.toList with
                | nil => simp [hPs] at hXs
                | cons p0 ps =>
                  cases ps with
                  | nil =>
                    cases hArgs : args.toList with
                    | nil => simp [hPs, hArgs] at hXs
                    | cons a0 as0 =>
                      simp only [hPs, hArgs, List.zip_cons_cons, List.zip_nil_left,
                        List.mapM_cons, List.mapM_nil, Bind.bind, Option.bind, pure] at hXs
                      cases hD0 : decode s (paramType p0) a0 <;> simp [hD0] at hXs
                  | cons p1 ps' =>
                    cases hArgs : args.toList with
                    | nil =>
                      have : args.toList.length = 2 := by simpa using hAS
                      simp [hArgs] at this
                    | cons a0 as0 =>
                      cases as0 with
                      | nil =>
                        have : args.toList.length = 2 := by simpa using hAS
                        simp [hArgs] at this
                      | cons a1 as1 =>
                        cases as1 with
                        | cons _ _ =>
                          have : args.toList.length = 2 := by simpa using hAS
                          simp [hArgs] at this
                        | nil =>
                          simp only [hPs, hArgs, List.zip_cons_cons, List.zip_nil_right,
                            List.mapM_cons, List.mapM_nil, Bind.bind, Option.bind, pure] at hXs
                          cases hD0 : decode s (paramType p0) a0 with
                          | none => simp [hD0] at hXs
                          | some y0 =>
                            simp only [hD0] at hXs
                            cases hD1 : decode s (paramType p1) a1 with
                            | none => simp [hD1] at hXs
                            | some y1 =>
                              simp only [hD1, Option.some.injEq, List.cons.injEq, and_true] at hXs
                              obtain ⟨rfl, rfl⟩ := hXs
                              have hNotScalar0 : ∀ u, paramType p0 ≠ .scalar u := by
                                rintro u hu; rw [hu] at hD0
                                cases u <;> cases a0 <;> simp [decode] at hD0
                                all_goals (rw [← hD0] at hRn; simp [Leaf.read] at hRn)
                              have hNotScalar1 : ∀ u, paramType p1 ≠ .scalar u := by
                                rintro u hu; rw [hu] at hD1
                                cases u <;> cases a1 <;> simp [decode] at hD1
                                all_goals (rw [← hD1] at hRy; simp [Leaf.read] at hRy)
                              have hP0Ns : ∀ u, ImpureType.ofExpr? p0.type ≠ some (.scalar u) := by
                                intro u hu; apply hNotScalar0 u; simp [paramType, hu]
                              have hAt0 : d.params[0]? = some p0 := by
                                rw [← Array.getElem?_toList, hPs]; rfl
                              cases a0 with
                              | word32 w =>
                                cases a1 with
                                | word32 pw =>
                                  have hDW : decodeWord s w = some y0 := by
                                    cases hT : paramType p0 with
                                    | scalar u => exact (hNotScalar0 u hT).elim
                                    | _ => simpa [decode, hT] using hD0
                                  refine ⟨w, pw, Array.toList_inj.mp hArgs, ?_, p0, hAt0, hP0Ns⟩
                                  simp [hDW, hRn]
                                | word64 _ | float32 _ | float64 _ =>
                                  cases hT : paramType p1 with
                                  | scalar u => exact (hNotScalar1 u hT).elim
                                  | _ => simp [decode, hT] at hD1
                              | word64 _ | float32 _ | float64 _ =>
                                cases hT : paramType p0 with
                                | scalar u => exact (hNotScalar0 u hT).elim
                                | _ => simp [decode, hT] at hD0
              have hFn1Opt : ∀ {β : Type} [Leaf β] {f : Nat → Option β}
                  (ok1 : fn1? f xs = some (.scalar sv)),
                  ∃ x n b, xs = [x] ∧ (Leaf.read x : Option Nat) = some n ∧ f n = some b ∧
                    Leaf.give b = .scalar sv := by
                intro β _ f ok1
                cases xs with
                | nil => simp [fn1?] at ok1
                | cons x rest =>
                  cases rest with
                  | cons _ _ => simp [fn1?] at ok1
                  | nil =>
                    simp only [fn1?, Bind.bind, Option.bind, pure] at ok1
                    cases h1 : (Leaf.read x : Option Nat) with
                    | none => simp [h1] at ok1
                    | some n =>
                      simp only [h1] at ok1
                      cases h2 : f n with
                      | none => simp [h2] at ok1
                      | some b =>
                        simp only [h2, Option.some.injEq] at ok1
                        exact ⟨x, n, b, rfl, h1, h2, ok1⟩
              have hFn2Opt : ∀ {β : Type} [Leaf β] {f : Nat → Gone → Option β}
                  (ok2 : fn2? f xs = some (.scalar sv)),
                  ∃ x y n g b, xs = [x, y] ∧ (Leaf.read x : Option Nat) = some n ∧
                    (Leaf.read y : Option Gone) = some g ∧ f n g = some b ∧
                    Leaf.give b = .scalar sv := by
                intro β _ f ok2
                cases xs with
                | nil => simp [fn2?] at ok2
                | cons x rest =>
                  cases rest with
                  | nil => simp [fn2?] at ok2
                  | cons y rest2 =>
                    cases rest2 with
                    | cons _ _ => simp [fn2?] at ok2
                    | nil =>
                      simp only [fn2?, Bind.bind, Option.bind, pure] at ok2
                      cases h1 : (Leaf.read x : Option Nat) with
                      | none => simp [h1] at ok2
                      | some n =>
                        simp only [h1] at ok2
                        cases h2 : (Leaf.read y : Option Gone) with
                        | none => simp [h2] at ok2
                        | some g =>
                          simp only [h2] at ok2
                          cases h3 : f n g with
                          | none => simp [h3] at ok2
                          | some b =>
                            simp only [h3, Option.some.injEq] at ok2
                            exact ⟨x, y, n, g, b, rfl, h1, h2, h3, ok2⟩
              cases k with
              | uint8OfBitVec =>
                obtain ⟨x, n, b, rfl, hRn, hF, hG⟩ := hFn1Opt (β := UInt8) hTab
                have hSv : sv = .uint8 b := by cases hG; rfl
                subst hSv
                have hB : b = UInt8.ofNat n := by
                  split at hF
                  · cases hF; rfl
                  · cases hF
                subst hB
                obtain ⟨w, hArgs, hDW, hP0⟩ := hDecode1 rfl (by simpa [NonAllocNatConv.hasProof] using hArgsSize) hRn
                refine ⟨w, n, hArgs, hDW, ⟨d, rfl, hP0⟩, ?_⟩
                simp only [NonAllocNatConv.evalValue, physicalOfLane, lane, ConcreteValue.toLaneValue,
                  Word32.ofUInt8]
                apply congrArg Value.i32; apply UInt32.toNat_inj.mp
                simp [UInt32.toNat_ofNat', UInt8.toNat_toUInt32, UInt8.toNat_ofNat']; omega
              | uint8OfNat =>
                obtain ⟨x, n, b, rfl, hRn, hF, hG⟩ := hFn1Opt (β := UInt8) hTab
                have hSv : sv = .uint8 b := by cases hG; rfl
                subst hSv; cases hF
                obtain ⟨w, hArgs, hDW, hP0⟩ := hDecode1 rfl (by simpa [NonAllocNatConv.hasProof] using hArgsSize) hRn
                refine ⟨w, n, hArgs, hDW, ⟨d, rfl, hP0⟩, ?_⟩
                simp only [NonAllocNatConv.evalValue, physicalOfLane, lane, ConcreteValue.toLaneValue,
                  Word32.ofUInt8]
                apply congrArg Value.i32; apply UInt32.toNat_inj.mp
                simp [UInt32.toNat_ofNat', UInt8.toNat_toUInt32, UInt8.toNat_ofNat']; omega
              | uint8OfNatLT =>
                obtain ⟨x, y, n, g, b, rfl, hRn, hRg, hF, hG⟩ := hFn2Opt (β := UInt8) hTab
                have hSv : sv = .uint8 b := by cases hG; rfl
                subst hSv
                have hB : b = UInt8.ofNat n := by
                  unfold below at hF; split at hF
                  · cases hF; rfl
                  · cases hF
                subst hB
                obtain ⟨w, pw, hArgs, hDW, hP0⟩ := hDecode2 rfl (by simpa [NonAllocNatConv.hasProof] using hArgsSize) hRn hRg
                refine ⟨w, n, ⟨pw, hArgs⟩, hDW, ⟨d, rfl, hP0⟩, ?_⟩
                simp only [NonAllocNatConv.evalValue, physicalOfLane, lane, ConcreteValue.toLaneValue,
                  Word32.ofUInt8]
                apply congrArg Value.i32; apply UInt32.toNat_inj.mp
                simp [UInt32.toNat_ofNat', UInt8.toNat_toUInt32, UInt8.toNat_ofNat']; omega
              | uint16OfNat =>
                obtain ⟨x, n, b, rfl, hRn, hF, hG⟩ := hFn1Opt (β := UInt16) hTab
                have hSv : sv = .uint16 b := by cases hG; rfl
                subst hSv; cases hF
                obtain ⟨w, hArgs, hDW, hP0⟩ := hDecode1 rfl (by simpa [NonAllocNatConv.hasProof] using hArgsSize) hRn
                refine ⟨w, n, hArgs, hDW, ⟨d, rfl, hP0⟩, ?_⟩
                simp only [NonAllocNatConv.evalValue, physicalOfLane, lane, ConcreteValue.toLaneValue,
                  Word32.ofUInt16]
                apply congrArg Value.i32; apply UInt32.toNat_inj.mp
                simp [UInt32.toNat_ofNat', UInt16.toNat_toUInt32, UInt16.toNat_ofNat']; omega
              | uint32OfBitVec =>
                obtain ⟨x, n, b, rfl, hRn, hF, hG⟩ := hFn1Opt (β := UInt32) hTab
                have hSv : sv = .uint32 b := by cases hG; rfl
                subst hSv
                have hB : b = UInt32.ofNat n := by
                  split at hF
                  · cases hF; rfl
                  · cases hF
                subst hB
                obtain ⟨w, hArgs, hDW, hP0⟩ := hDecode1 rfl (by simpa [NonAllocNatConv.hasProof] using hArgsSize) hRn
                refine ⟨w, n, hArgs, hDW, ⟨d, rfl, hP0⟩, ?_⟩
                simp only [NonAllocNatConv.evalValue, physicalOfLane, lane, ConcreteValue.toLaneValue,
                  Word32.ofUInt32]
                apply congrArg Value.i32; apply UInt32.toNat_inj.mp
                simp [UInt32.toNat_ofNat']
              | uint32OfNat =>
                obtain ⟨x, n, b, rfl, hRn, hF, hG⟩ := hFn1Opt (β := UInt32) hTab
                have hSv : sv = .uint32 b := by cases hG; rfl
                subst hSv; cases hF
                obtain ⟨w, hArgs, hDW, hP0⟩ := hDecode1 rfl (by simpa [NonAllocNatConv.hasProof] using hArgsSize) hRn
                refine ⟨w, n, hArgs, hDW, ⟨d, rfl, hP0⟩, ?_⟩
                simp only [NonAllocNatConv.evalValue, physicalOfLane, lane, ConcreteValue.toLaneValue,
                  Word32.ofUInt32]
                apply congrArg Value.i32; apply UInt32.toNat_inj.mp
                simp [UInt32.toNat_ofNat']
              | uint32OfNatLT =>
                obtain ⟨x, y, n, g, b, rfl, hRn, hRg, hF, hG⟩ := hFn2Opt (β := UInt32) hTab
                have hSv : sv = .uint32 b := by cases hG; rfl
                subst hSv
                have hB : b = UInt32.ofNat n := by
                  unfold below at hF; split at hF
                  · cases hF; rfl
                  · cases hF
                subst hB
                obtain ⟨w, pw, hArgs, hDW, hP0⟩ := hDecode2 rfl (by simpa [NonAllocNatConv.hasProof] using hArgsSize) hRn hRg
                refine ⟨w, n, ⟨pw, hArgs⟩, hDW, ⟨d, rfl, hP0⟩, ?_⟩
                simp only [NonAllocNatConv.evalValue, physicalOfLane, lane, ConcreteValue.toLaneValue,
                  Word32.ofUInt32]
                apply congrArg Value.i32; apply UInt32.toNat_inj.mp
                simp [UInt32.toNat_ofNat']
              | uint64OfBitVec =>
                obtain ⟨x, n, b, rfl, hRn, hF, hG⟩ := hFn1Opt (β := UInt64) hTab
                have hSv : sv = .uint64 b := by cases hG; rfl
                subst hSv
                have hB : b = UInt64.ofNat n := by
                  split at hF
                  · cases hF; rfl
                  · cases hF
                subst hB
                obtain ⟨w, hArgs, hDW, hP0⟩ := hDecode1 rfl (by simpa [NonAllocNatConv.hasProof] using hArgsSize) hRn
                exact ⟨w, n, hArgs, hDW, ⟨d, rfl, hP0⟩, by
                  simp [NonAllocNatConv.evalValue, physicalOfLane, lane, ConcreteValue.toLaneValue]⟩
              | uint64OfNat =>
                obtain ⟨x, n, b, rfl, hRn, hF, hG⟩ := hFn1Opt (β := UInt64) hTab
                have hSv : sv = .uint64 b := by cases hG; rfl
                subst hSv; cases hF
                obtain ⟨w, hArgs, hDW, hP0⟩ := hDecode1 rfl (by simpa [NonAllocNatConv.hasProof] using hArgsSize) hRn
                exact ⟨w, n, hArgs, hDW, ⟨d, rfl, hP0⟩, by
                  simp [NonAllocNatConv.evalValue, physicalOfLane, lane, ConcreteValue.toLaneValue]⟩
              | uint64OfNatLT =>
                obtain ⟨x, y, n, g, b, rfl, hRn, hRg, hF, hG⟩ := hFn2Opt (β := UInt64) hTab
                have hSv : sv = .uint64 b := by cases hG; rfl
                subst hSv
                have hB : b = UInt64.ofNat n := by
                  unfold below at hF; split at hF
                  · cases hF; rfl
                  · cases hF
                subst hB
                obtain ⟨w, pw, hArgs, hDW, hP0⟩ := hDecode2 rfl (by simpa [NonAllocNatConv.hasProof] using hArgsSize) hRn hRg
                exact ⟨w, n, ⟨pw, hArgs⟩, hDW, ⟨d, rfl, hP0⟩, by
                  simp [NonAllocNatConv.evalValue, physicalOfLane, lane, ConcreteValue.toLaneValue]⟩
              | usizeOfNat =>
                obtain ⟨x, n, b, rfl, hRn, hF, hG⟩ := hFn1Opt (β := Word) hTab
                have hSv : sv = .usize b := by cases hG; rfl
                subst hSv; cases hF
                obtain ⟨w, hArgs, hDW, hP0⟩ := hDecode1 rfl (by simpa [NonAllocNatConv.hasProof] using hArgsSize) hRn
                refine ⟨w, n, hArgs, hDW, ⟨d, rfl, hP0⟩, ?_⟩
                simp only [NonAllocNatConv.evalValue, physicalOfLane, lane, ConcreteValue.toLaneValue,
                  Word32.ofUInt32]
                apply congrArg Value.i32; apply UInt32.toNat_inj.mp
                rw [UInt32.toNat_ofNat', UInt32.toNat_ofNat', Nat.mod_eq_of_lt (UInt32.toNat_lt _)]
                exact UInt32.toNat_ofNat'
              | usizeOfNatLT =>
                obtain ⟨x, y, n, g, b, rfl, hRn, hRg, hF, hG⟩ := hFn2Opt (β := Word) hTab
                have hSv : sv = .usize b := by cases hG; rfl
                subst hSv
                have hB : b = BitVec.ofNat 32 n := by
                  unfold below at hF; split at hF
                  · cases hF; rfl
                  · cases hF
                subst hB
                obtain ⟨w, pw, hArgs, hDW, hP0⟩ := hDecode2 rfl (by simpa [NonAllocNatConv.hasProof] using hArgsSize) hRn hRg
                refine ⟨w, n, ⟨pw, hArgs⟩, hDW, ⟨d, rfl, hP0⟩, ?_⟩
                simp only [NonAllocNatConv.evalValue, physicalOfLane, lane, ConcreteValue.toLaneValue,
                  Word32.ofUInt32]
                apply congrArg Value.i32; apply UInt32.toNat_inj.mp
                rw [UInt32.toNat_ofNat', UInt32.toNat_ofNat', Nat.mod_eq_of_lt (UInt32.toNat_lt _)]
                exact UInt32.toNat_ofNat'
            · simp at ok
      · simp at ok

private theorem walk_call_same_store {V : Type} {n : Wasm.Module} {view : Store Unit → V}
    {b : Store Unit} {s : Wasm.Locals} {vs' : List Wasm.Value} {i N : Nat}
    {rest : Wasm.Program} {frames : List StructuredWasmFrame}
    (closed : n.imports = []) (emitted : Emitted n)
    (hRun : Wasm.run N n i b s.values {} = .Success vs' b) :
    Walk n (Quiet view (Binary.Endless.callDepth frames) b)
      (Quiet view (Binary.Endless.callDepth frames) b)
      ⟨b, .running s (.call i :: rest), frames⟩
      ⟨b, .running { s with values := vs' } rest, frames⟩ := by
  obtain ⟨count, path⟩ := run_steps (s := s) (rest := []) (frames := []) emitted hRun
  generalize e :
    (⟨b, .running { s with values := vs' } [], []⟩ : StructuredWasmState Unit) = y at path
  have hStoreY : y.store = b := by rw [← e]
  cases path with
  | refl => exact absurd (congrArg StructuredWasmState.control e) (by simp)
  | cons first tailPath =>
    cases first with
    | atomic atom => exact atom.elim
    | importedCall imp' => rw [closed] at imp'; simp at imp'
    | enterCall none' found' =>
      have hLift := lift_path tailPath (by rw [← e]) rest frames
        (old := Quiet view (Binary.Endless.callDepth frames) b)
        (new := Quiet view (Binary.Endless.callDepth frames) b)
        (fun w hw => .inl hw) (fs := []) rfl
      rw [hStoreY] at hLift
      exact .before (.enterCall none' found') (.inl (by simp [Binary.Endless.callDepth])) hLift

/-- `Linking.Operation` for every `NonAllocNatConv` over ANY `ScalarStore`
against `canonicalNatTarget mod tables (scalarExternalTarget mod)` — covering
BOTH `HostedStoreRel` (resident) and `RoomStore` (headroom) simultaneously! -/
theorem NonAllocNatConv.operation_of_scalarStore
    {mod : Spec.Module} {tables : ClosureTables}
    {m n : Wasm.Module} {env : Wasm.HostEnv Host}
    {sm : Fir.Wasm.Module} {start g kIdx fnIdx : Nat}
    {R : Wasm.Store Host → Wasm.Store Unit → Prop} {ends : Wasm.Store Host → Prop}
    {V : Type} {view : Wasm.Store Unit → V} {full : Wasm.Store Unit → Prop} {z : Shape}
    {imp : Wasm.ImportDecl} {op : ExternalOperation} {resKind : AbiKind}
    {targetFn : Wasm.Function}
    (k : NonAllocNatConv)
    (H : BigNumericNatHelpers (host := Unit) sm n {})
    (store : ScalarStore (canonicalNatTarget mod tables (scalarExternalTarget mod))
      start g R ends)
    (closed : n.imports = [])
    (emitted : Emitted n)
    (imported : m.imports[kIdx]? = some imp)
    (hostAt : env.funcs[kIdx]? = some (externalFn op resKind))
    (opName : op.name = k.declName)
    (opParams : op.signature.params = if k.hasProof then #[.tobject, .erased] else #[.tobject])
    (impResults : imp.results.length = 1)
    (ordinary : op.isPanicCore = false)
    (adapted : FirTalos.function sm k.helperFn = .ok targetFn)
    (notImport : n.imports[fnIdx]? = none)
    (found : n.funcs[fnIdx - n.imports.length]? = some targetFn) :
    Operation m n env R view full ends z kIdx [.call fnIdx] where
  returns {a a' b s s' t fuel} rel more done := by
    obtain ⟨vs, invoked, rfl⟩ := execOne_host imported hostAt done
    have hPin := store.pinned rel
    have hClear := store.clear rel
    have hInv := invoked
    simp only [externalFn, externalStep] at hInv
    cases hDec : decodePhysicalLanes 0 op.signature.params.toList
        (s.values.take imp.params.length).reverse with
    | error e => simp [hDec, trap] at hInv
    | ok lanes =>
      rw [hDec] at hInv
      simp only [ConcreteExternalImpl.invoke] at hInv
      cases hCall : a.host.externals.call
          (concreteExternalRequest op resKind lanes.toArray) a.host.runtime with
      | error e => simp [hCall, trap] at hInv
      | ok resp =>
        rw [hCall] at hInv
        simp only [Bind.bind, Except.bind, pure, Except.pure] at hInv
        split at hInv
        · simp only [Wasm.HostResult.Return.injEq] at hInv
          obtain ⟨rfl, rfl⟩ := hInv
          have hLive := canonicalNatTarget_of_return hPin ordinary hDec invoked
          obtain ⟨q, h, am, hQName, hQWF, hLiveArgs, hMemRel, hCanon, hVals⟩ := hLive
          have hBaseCall := call_of_canonicalNat (by rwa [← hPin])
          have hTargetOk : ∃ v obs, v.toLaneValue = resp.value ∧
              scalarExternalTarget mod op.name
                (lanes.toArray.map ConcreteValue.ofLaneValue)
                a.host.runtime.heap a.host.runtime.world =
                .ok v resp.heap resp.world obs := by
            simp only [hostedServices, concreteExternalRequest, ordinary,
              Bool.false_eq_true, ↓reduceIte, ExternalOracleReply] at hBaseCall
            cases hT : scalarExternalTarget mod op.name
                (lanes.toArray.map ConcreteValue.ofLaneValue)
                a.host.runtime.heap a.host.runtime.world with
            | ok v hp wd obs =>
              rw [hT] at hBaseCall
              simp only [Except.ok.injEq] at hBaseCall
              rw [← hBaseCall]
              exact ⟨v, obs, rfl, rfl⟩
            | refuse _ | exhausted _ | panic _ => rw [hT] at hBaseCall; cases hBaseCall
          obtain ⟨resVal, obs, hResLane, hTargetOk⟩ := hTargetOk
          rw [opName] at hTargetOk
          have hLanesLen : (lanes.toArray.map ConcreteValue.ofLaneValue).size =
              if k.hasProof then 2 else 1 := by
            have hSz : lanes.length = op.signature.params.size := by
              have hAux : ∀ {idx : Nat} {ks : List AbiKind} {vs : List Wasm.Value} {ls : List LaneValue},
                  decodePhysicalLanes idx ks vs = .ok ls → ls.length = ks.length := by
                intro idx ks vs ls hD
                induction ks generalizing idx vs ls with
                | nil =>
                  cases vs with
                  | nil => simp [decodePhysicalLanes] at hD; subst hD; rfl
                  | cons _ _ => simp [decodePhysicalLanes] at hD
                | cons k0 ks ih =>
                  cases vs with
                  | nil => simp [decodePhysicalLanes] at hD
                  | cons v0 vs =>
                    simp only [decodePhysicalLanes, Bind.bind, Except.bind] at hD
                    cases h1 : decodePhysicalLane k0 v0 with
                    | error e1 =>
                      rw [h1] at hD
                      cases e1 <;> simp at hD
                    | ok l0 =>
                      simp only [h1] at hD
                      cases h2 : decodePhysicalLanes (idx + 1) ks vs with
                      | error _ => simp [h2] at hD
                      | ok ls' =>
                        simp only [h2, pure, Except.pure, Except.ok.injEq] at hD
                        subst hD
                        simp [ih h2]
              simpa using hAux hDec
            simp only [Array.size_map, List.size_toArray, hSz, opParams]
            cases hP : k.hasProof <;> simp
          obtain ⟨hHeapEq, hWorldEq, hObsNone, word, nVal, hArgsShape, hReadN, ⟨dDecl, hDeclFind, p0, hP0At, hP0Ns⟩, hPhysVal⟩ :=
            k.scalarTarget_ok hLanesLen hTargetOk
          rw [hResLane] at hPhysVal
          have h0Lt : 0 < (lanes.toArray.map ConcreteValue.ofLaneValue).size := by
            cases hP : k.hasProof
            · simp only [hP, Bool.false_eq_true, ↓reduceIte] at hArgsShape
              rw [hArgsShape]; simp
            · simp only [hP, ↓reduceIte] at hArgsShape
              obtain ⟨pw, hEq⟩ := hArgsShape; rw [hEq]; simp
          have hQ0Lt : 0 < q.args.size := hVals.1 ▸ h0Lt
          have hArg0Rel : SpecValueRel am (.word32 word) (q.args[0]'hQ0Lt) := by
            have hAt0 := hVals.2 0 h0Lt hQ0Lt
            have hEq0 : (lanes.toArray.map ConcreteValue.ofLaneValue)[0]'h0Lt = .word32 word := by
              cases hP : k.hasProof
              · simp only [hP, Bool.false_eq_true, ↓reduceIte] at hArgsShape
                simp [hArgsShape]
              · simp only [hP, ↓reduceIte] at hArgsShape
                obtain ⟨pw, hEq⟩ := hArgsShape; simp [hEq]
            rwa [hEq0] at hAt0
          have hArg0NotScalar : ∀ sv, (q.args[0]'hQ0Lt) ≠ .scalar sv := by
            obtain ⟨_, d', hFind', _, hParamsEq, _, _, _, env', hBound⟩ := hQWF
            rw [← hQName, opName] at hFind'
            cases hDeclFind.symm.trans hFind'
            have hP0Q : q.params[0]? = some p0 := by rw [hParamsEq]; exact hP0At
            have hMemPair : (p0, q.args[0]'hQ0Lt) ∈ q.params.toList.zip q.args.toList := by
              cases h1 : q.params.toList with
              | nil =>
                have : q.params.toList[0]? = some p0 := by rw [Array.getElem?_toList]; exact hP0Q
                simp [h1] at this
              | cons p0' ps' =>
                cases h2 : q.args.toList with
                | nil =>
                  have : q.args.toList.length = q.args.size := Array.length_toList
                  rw [h2] at this; simp at this; omega
                | cons a0' as' =>
                  have hp : p0' = p0 := by
                    have : q.params.toList[0]? = some p0 := by rw [Array.getElem?_toList]; exact hP0Q
                    simp [h1] at this; exact this
                  have ha : a0' = q.args[0]'hQ0Lt := by
                    have : q.args.toList[0]? = some (q.args[0]'hQ0Lt) := by
                      rw [Array.getElem?_toList, Array.getElem?_eq_getElem hQ0Lt]
                    rw [h2] at this; exact Option.some.inj this
                  subst hp ha; simp
            obtain ⟨t0, w0, hTy0, hChk0⟩ := (Spec.RC.bindParams_typed hBound).2 (p0, q.args[0]'hQ0Lt) hMemPair
            exact checked_word (fun u hu => hP0Ns u (hu ▸ hTy0)) hChk0
          have hLive0 : LiveValue h (q.args[0]'hQ0Lt) := LiveArgs.value hLiveArgs (Array.getElem_mem hQ0Lt)
          obtain ⟨tm, hResMem, hMir⟩ := store.mirror rel
          have hNatRel : NatWordRel tm (UInt32.ofNat word.value) nVal :=
            natWordRel_of_specValueRel_mirror hMir hMemRel hCanon hArg0Rel hArg0NotScalar hLive0 hReadN
          have hTakeDrop : s.values = s.values.take imp.params.length ++ s.values.drop imp.params.length :=
            (List.take_append_drop _ _).symm
          have hStackArgs : ∃ (proofArg : UInt32),
              s.values.take imp.params.length =
                if k.hasProof then [.i32 proofArg, .i32 (UInt32.ofNat word.value)]
                else [.i32 (UInt32.ofNat word.value)] := by
            cases hP : k.hasProof
            · simp only [hP, Bool.false_eq_true, ↓reduceIte] at opParams hArgsShape ⊢
              rw [opParams] at hDec
              cases hTake : s.values.take imp.params.length with
              | nil => simp [decodePhysicalLanes, hTake] at hDec
              | cons v1 vs1 =>
                cases vs1 with
                | cons v2 vs2 =>
                  rw [hTake] at hDec
                  simp only [List.reverse_cons, List.append_assoc, List.singleton_append] at hDec
                  have hRevLen : (vs2.reverse ++ [v2, v1]).length ≥ 2 := by simp
                  cases hR : vs2.reverse ++ [v2, v1] with
                  | nil => simp [hR] at hRevLen
                  | cons a as =>
                    cases as with
                    | nil => simp [hR] at hRevLen
                    | cons b bs =>
                      rw [hR] at hDec
                      simp only [decodePhysicalLanes, Bind.bind, Except.bind] at hDec
                      cases h1 : decodePhysicalLane .tobject a with
                      | error e1 => rw [h1] at hDec; cases e1 <;> simp at hDec
                      | ok _ => simp [h1] at hDec
                | nil =>
                  rw [hTake] at hDec
                  simp only [List.reverse_cons, List.reverse_nil, List.nil_append,
                    decodePhysicalLanes, Bind.bind, Except.bind] at hDec
                  cases v1 with
                  | i32 w32 =>
                    simp only [decodePhysicalLane, AbiKind.valueType, pure, Except.pure,
                      Except.ok.injEq] at hDec
                    subst hDec
                    simp only [List.map_toArray, List.map_cons, List.map_nil,
                      Array.mk.injEq, List.cons.injEq, and_true,
                      ConcreteValue.ofLaneValue, ConcreteValue.word32.injEq] at hArgsShape
                    have hW32 : w32 = UInt32.ofNat word.value := by
                      rw [← hArgsShape]; exact UInt32.ofNat_toNat.symm
                    exact ⟨0, by rw [hW32]⟩
                  | _ =>
                    simp only [decodePhysicalLane, AbiKind.valueType] at hDec
                    cases hDec
            · simp only [hP, ↓reduceIte] at opParams hArgsShape ⊢
              obtain ⟨pw, hArgsEq⟩ := hArgsShape
              rw [opParams] at hDec
              cases hTake : s.values.take imp.params.length with
              | nil => simp [decodePhysicalLanes, hTake] at hDec
              | cons v2 vs2 =>
                cases vs2 with
                | nil =>
                  rw [hTake] at hDec
                  simp only [List.reverse_cons, List.reverse_nil, List.nil_append,
                    decodePhysicalLanes, Bind.bind, Except.bind] at hDec
                  cases h1 : decodePhysicalLane .tobject v2 with
                  | error e1 => rw [h1] at hDec; cases e1 <;> simp at hDec
                  | ok _ => simp [h1] at hDec
                | cons v1 vs1 =>
                  cases vs1 with
                  | cons v3 vs3 =>
                    rw [hTake] at hDec
                    simp only [List.reverse_cons, List.append_assoc, List.cons_append,
                      List.nil_append] at hDec
                    have hRevLen : (vs3.reverse ++ [v3, v1, v2]).length ≥ 3 := by simp
                    cases hR : vs3.reverse ++ [v3, v1, v2] with
                    | nil => simp [hR] at hRevLen
                    | cons a as =>
                      cases as with
                      | nil => simp [hR] at hRevLen
                      | cons b bs =>
                        cases bs with
                        | nil => simp [hR] at hRevLen
                        | cons c cs =>
                          rw [hR] at hDec
                          simp only [decodePhysicalLanes, Bind.bind, Except.bind] at hDec
                          cases h1 : decodePhysicalLane .tobject a with
                          | error e1 => rw [h1] at hDec; cases e1 <;> simp at hDec
                          | ok _ =>
                            simp only [h1] at hDec
                            cases h2 : decodePhysicalLane .erased b with
                            | error e2 => rw [h2] at hDec; cases e2 <;> simp at hDec
                            | ok _ => simp [h2] at hDec
                  | nil =>
                    rw [hTake] at hDec
                    simp only [List.reverse_cons, List.reverse_nil, List.nil_append,
                      List.cons_append, decodePhysicalLanes, Bind.bind, Except.bind] at hDec
                    cases v1 with
                    | i32 w32 =>
                      cases v2 with
                      | i32 p32 =>
                        simp only [decodePhysicalLane, AbiKind.valueType, pure, Except.pure,
                          Except.ok.injEq] at hDec
                        subst hDec
                        simp only [List.map_toArray, List.map_cons, List.map_nil,
                          Array.mk.injEq, List.cons.injEq, and_true,
                          ConcreteValue.ofLaneValue, ConcreteValue.word32.injEq] at hArgsEq
                        have hW32 : w32 = UInt32.ofNat word.value := by
                          rw [← hArgsEq.1]; exact UInt32.ofNat_toNat.symm
                        exact ⟨p32, by rw [hW32]⟩
                      | _ =>
                        simp only [decodePhysicalLane, AbiKind.valueType] at hDec
                        cases hDec
                    | _ =>
                      simp only [decodePhysicalLane, AbiKind.valueType] at hDec
                      cases hDec
          obtain ⟨proofArg, hStack⟩ := hStackArgs
          set restStack := s.values.drop imp.params.length
          have hRun : Wasm.TerminatesWith {} n fnIdx b s.values
              (fun final values => final = b ∧
                values = k.evalValue nVal :: restStack) := by
            rw [hTakeDrop, hStack]
            cases k with
            | uint8OfBitVec =>
              simpa [NonAllocNatConv.hasProof, NonAllocNatConv.evalValue, u32_ofNat_and_mask8] using
                terminatesWith_ofNat32 (tail := restStack) H rfl adapted notImport found hResMem hNatRel
            | uint8OfNat =>
              simpa [NonAllocNatConv.hasProof, NonAllocNatConv.evalValue, u32_ofNat_and_mask8] using
                terminatesWith_ofNat32 (tail := restStack) H rfl adapted notImport found hResMem hNatRel
            | uint8OfNatLT =>
              simpa [NonAllocNatConv.hasProof, NonAllocNatConv.evalValue, u32_ofNat_and_mask8] using
                terminatesWith_ofNatLT32 (proofWord := proofArg) (tail := restStack) H rfl adapted notImport found hResMem hNatRel
            | uint16OfNat =>
              simpa [NonAllocNatConv.hasProof, NonAllocNatConv.evalValue, u32_ofNat_and_mask16] using
                terminatesWith_ofNat32 (tail := restStack) H rfl adapted notImport found hResMem hNatRel
            | uint32OfBitVec =>
              simpa [NonAllocNatConv.hasProof, NonAllocNatConv.evalValue, u32_ofNat_and_mask32] using
                terminatesWith_ofNat32 (tail := restStack) H rfl adapted notImport found hResMem hNatRel
            | uint32OfNat =>
              simpa [NonAllocNatConv.hasProof, NonAllocNatConv.evalValue, u32_ofNat_and_mask32] using
                terminatesWith_ofNat32 (tail := restStack) H rfl adapted notImport found hResMem hNatRel
            | uint32OfNatLT =>
              simpa [NonAllocNatConv.hasProof, NonAllocNatConv.evalValue, u32_ofNat_and_mask32] using
                terminatesWith_ofNatLT32 (proofWord := proofArg) (tail := restStack) H rfl adapted notImport found hResMem hNatRel
            | uint64OfBitVec =>
              simpa [NonAllocNatConv.hasProof, NonAllocNatConv.evalValue] using
                terminatesWith_uint64OfNatural (tail := restStack) H adapted notImport found hResMem hNatRel
            | uint64OfNat =>
              simpa [NonAllocNatConv.hasProof, NonAllocNatConv.evalValue] using
                terminatesWith_uint64OfNatural (tail := restStack) H adapted notImport found hResMem hNatRel
            | uint64OfNatLT =>
              simpa [NonAllocNatConv.hasProof, NonAllocNatConv.evalValue] using
                terminatesWith_uint64OfNatLT (proofWord := proofArg) (tail := restStack) H adapted notImport found hResMem hNatRel
            | usizeOfNat =>
              simpa [NonAllocNatConv.hasProof, NonAllocNatConv.evalValue,
                FirTalos.Concrete.ResidentUSize.callArguments] using
                terminatesWith_usizeOfNatKind (kind := .plain) (tail := restStack) H adapted notImport found hResMem hNatRel
            | usizeOfNatLT =>
              generalize hWordEq : UInt32.ofNat word.value = w32 at hNatRel ⊢
              cases hNatRel with
              | immediate _ hv =>
                have hNLt : nVal < UInt32.size := Nat.lt_of_le_of_lt hv (by decide)
                have hFits : (UInt32.ofNat nVal).toNat ≤ maxImmediatePayload := by
                  rw [UInt32.toNat_ofNat_of_lt' hNLt]; exact hv
                obtain ⟨pEq, _, rEq⟩ := FirTalos.Correctness.function_preserves_signature adapted
                have hVI : FirTalos.findFVar?
                    (ResidentUSize.ofNatLTFunction.params.toList ++ ResidentUSize.ofNatLTFunction.locals.toList)
                    ResidentUSize.ofNatLTFunction.params[0]!.1 = some 0 := by decide
                have hFB := FirTalos.Concrete.ResidentUSize.instructions_checkedSource (labels := [none]) hVI
                  H.validateNaturalCall H.naturalLowCall
                have hBd := FirTalos.Concrete.ResidentUSize.adaptedConversionFunction_body_of_shape
                  (kind := .withProof) adapted
                  (FirTalos.Concrete.ResidentUSize.conversionFunction_shape_exact .withProof) hFB
                apply FirTalos.Correctness.terminatesWith_of_wp_body_at notImport found
                rw [hBd]
                set args' := .i32 proofArg :: .i32 (UInt32.ofNat (Word32.encodeImmediate nVal hv).value) :: restStack
                set ent := targetFn.toLocals (args'.take targetFn.numParams).reverse
                have hL0 : ent.get 0 = some (.i32 (UInt32.ofNat (Word32.encodeImmediate nVal hv).value)) := by
                  simp [ent, args', Wasm.Function.toLocals, Wasm.Function.numParams, pEq,
                    NonAllocNatConv.helperFn, ResidentUSize.ofNatLTFunction]
                have hEnc : (Word32.encodeImmediate (UInt32.ofNat nVal).toNat hFits).value =
                    (Word32.encodeImmediate nVal hv).value := by
                  simp [Word32.encodeImmediate, UInt32.toNat_ofNat_of_lt' hNLt]
                have hRet : FirTalos.Correctness.FunctionBodyPost targetFn args'
                    (fun final values => final = b ∧ values = .i32 (UInt32.ofNat nVal) :: restStack)
                    (.Return b [.i32 (UInt32.ofNat nVal)]) := by
                  simp [FirTalos.Correctness.FunctionBodyPost, args', Wasm.Function.numParams, pEq, rEq,
                    NonAllocNatConv.helperFn, ResidentUSize.ofNatLTFunction]
                simpa [ent, args', Wasm.Function.toLocals,
                    NonAllocNatConv.hasProof, NonAllocNatConv.evalValue,
                    FirTalos.Concrete.ResidentUSize.conversionFunction] using
                  (FirTalos.Concrete.ResidentUSize.wp_conversionProgramImmediate
                    (module := n) (env := {}) (store := b) (locals := ent)
                    (fallback := FirTalos.Concrete.ResidentUSize.checkedProgram H.validateNaturalIdx H.naturalLowIdx 0)
                    (rest := FirTalos.functionTerminal sm ResidentUSize.ofNatLTFunction)
                    (tail := []) hFits (by rw [hEnc]; exact hL0) hRet)
              | heap addr _ hdr adm =>
                obtain ⟨low, _, hLowEq, _, hLowRun, _⟩ := H.limbZero hResMem (.heap addr nVal hdr adm)
                have hFacts := MemoryState.PrefixExtension.readLiveHeader_facts tm addr hdr adm.headerRead
                have hNotImm : (1 : UInt32) &&& UInt32.ofNat addr.value = 0 :=
                  FirTalos.Concrete.ResidentBigNumeric.heapWord_selected addr hFacts.1
                obtain ⟨pEq, _, rEq⟩ := FirTalos.Correctness.function_preserves_signature adapted
                have hVI : FirTalos.findFVar?
                    (ResidentUSize.ofNatLTFunction.params.toList ++ ResidentUSize.ofNatLTFunction.locals.toList)
                    ResidentUSize.ofNatLTFunction.params[0]!.1 = some 0 := by decide
                have hFB := FirTalos.Concrete.ResidentUSize.instructions_checkedSource (labels := [none]) hVI
                  H.validateNaturalCall H.naturalLowCall
                have hBd := FirTalos.Concrete.ResidentUSize.adaptedConversionFunction_body_of_shape
                  (kind := .withProof) adapted
                  (FirTalos.Concrete.ResidentUSize.conversionFunction_shape_exact .withProof) hFB
                apply FirTalos.Correctness.terminatesWith_of_wp_body_at notImport found
                rw [hBd]
                set args' := .i32 proofArg :: .i32 (UInt32.ofNat addr.value) :: restStack
                set ent := targetFn.toLocals (args'.take targetFn.numParams).reverse
                have hL0 : ent.get 0 = some (.i32 (UInt32.ofNat addr.value)) := by
                  simp [ent, args', Wasm.Function.toLocals, Wasm.Function.numParams, pEq,
                    NonAllocNatConv.helperFn, ResidentUSize.ofNatLTFunction]
                have hCalls : FirTalos.Concrete.ResidentUSize.CheckedNaturalCalls {} n
                    H.validateNaturalIdx H.naturalLowIdx b (UInt32.ofNat addr.value) nVal low := {
                  modulo := hLowEq
                  validate := fun tail => H.validateNatural (tail := tail) hResMem (.heap addr nVal hdr adm)
                  low := fun tail => hLowRun tail }
                have hRet : FirTalos.Correctness.FunctionBodyPost targetFn args'
                    (fun final values => final = b ∧ values = .i32 (UInt32.ofNat nVal) :: restStack)
                    (.Return b [.i32 (UInt32.ofNat nVal)]) := by
                  simp [FirTalos.Correctness.FunctionBodyPost, args', Wasm.Function.numParams, pEq, rEq,
                    NonAllocNatConv.helperFn, ResidentUSize.ofNatLTFunction]
                simpa [ent, args', Wasm.Function.toLocals,
                    NonAllocNatConv.hasProof, NonAllocNatConv.evalValue,
                    FirTalos.Concrete.ResidentUSize.conversionFunction] using
                  (FirTalos.Concrete.ResidentUSize.wp_conversionProgramChecked
                    (module := n) (env := {}) (store := b) (locals := ent)
                    (validateIndex := H.validateNaturalIdx) (lowIndex := H.naturalLowIdx)
                    (rest := FirTalos.functionTerminal sm ResidentUSize.ofNatLTFunction)
                    (tail := []) hCalls hNotImm hL0 hRet)
          obtain ⟨fuelN, hExec⟩ := hRun
          obtain ⟨rvs, rb, hRunOk, hRb, hRvs⟩ := hExec fuelN (Nat.le_refl _)
          rw [hRb, hRvs] at hRunOk
          refine .inl ⟨b, { t with values := k.evalValue nVal :: restStack }, ?_, ?_, ?_⟩
          · have hHidden : hostedServices.observe
                (canonicalNatTarget mod tables (scalarExternalTarget mod))
                ((concreteExternalRequest op resKind lanes.toArray).event
                  a.host.runtime.heap a.host.runtime.world resp.value resp.world) = none := by
              apply canonicalNat_observe_none
              simp only [hostedServices, concreteExternalRequest, ConcreteExternalRequest.event,
                ordinary, Bool.false_eq_true, ↓reduceIte, opName, hTargetOk, hObsNone]
            exact store.response rel hHeapEq hWorldEq hHidden
          · refine { more with values := ?_ }
            rw [impResults, List.take_one, List.head?_cons, Option.toList_some, hPhysVal]
            rfl
          · intro rest frames
            have hRunT : Wasm.run fuelN n fnIdx b t.values {} = .Success (k.evalValue nVal :: restStack) b := by
              rw [more.values]; exact hRunOk
            exact walk_call_same_store closed emitted hRunT
        · simp [trap] at hInv
  traps {a a' b s t fuel msg} rel _ done ends' := by
    have hExh : HostedExhausted a' := store.exhausted a' ends'
    have hTrap := execOne_host_trap imported hostAt done
    have hPin := store.pinned rel
    have hInv := hTrap
    simp only [externalFn, externalStep] at hInv
    cases hDec : decodePhysicalLanes 0 op.signature.params.toList
        (s.values.take imp.params.length).reverse with
    | error e =>
      simp only [hDec, trap, Wasm.HostResult.Trap.injEq] at hInv
      obtain ⟨rfl, _⟩ := hInv
      have hNotRuntime : ∀ {idx : Nat} {ks : List AbiKind} {vs : List Wasm.Value} {err : HostFailure},
          decodePhysicalLanes idx ks vs = .error err → ∀ t, err ≠ .runtime t := by
        intro idx ks vs err hD
        induction ks generalizing idx vs err with
        | nil =>
          cases vs with
          | nil => simp [decodePhysicalLanes] at hD
          | cons _ _ =>
            simp only [decodePhysicalLanes, Except.error.injEq] at hD
            subst hD; intro t h; cases h
        | cons k0 ks ih =>
          cases vs with
          | nil =>
            simp only [decodePhysicalLanes, Except.error.injEq] at hD
            subst hD; intro t h; cases h
          | cons v0 vs =>
            simp only [decodePhysicalLanes, Bind.bind, Except.bind] at hD
            cases h1 : decodePhysicalLane k0 v0 with
            | error e1 =>
              rw [h1] at hD
              cases e1 with
              | runtime t =>
                unfold decodePhysicalLane at h1
                split at h1 <;> cases h1
              | _ =>
                simp only [Except.error.injEq] at hD
                rw [← hD]; intro t h; cases h
            | ok l0 =>
              simp only [h1] at hD
              cases h2 : decodePhysicalLanes (idx + 1) ks vs with
              | error e2 =>
                simp only [h2, Except.error.injEq] at hD
                subst hD; exact ih h2
              | ok _ => simp [h2, pure, Except.pure] at hD
      simp only [HostedExhausted] at hExh
      rcases hExh with ⟨req, hEq⟩ | ⟨w, hEq⟩
      · exact (hNotRuntime hDec _ (Option.some.inj hEq)).elim
      · exact (hNotRuntime hDec _ (Option.some.inj hEq)).elim
    | ok lanes =>
      rw [hDec] at hInv
      simp only [ConcreteExternalImpl.invoke] at hInv
      cases hCall : a.host.externals.call
          (concreteExternalRequest op resKind lanes.toArray) a.host.runtime with
      | error e =>
        simp only [hCall, trap] at hInv
        obtain ⟨rfl, _⟩ := Wasm.HostResult.Trap.inj hInv
        rw [hPin] at hCall
        simp only [hostedServices, concreteExternalRequest, ordinary, Bool.false_eq_true,
          ↓reduceIte, ExternalOracleReply, canonicalNatTarget] at hCall
        by_cases hPass : CanonicalNatCall mod tables op.name
            (lanes.toArray.map ConcreteValue.ofLaneValue) a.host.runtime.heap
        · simp only [hPass, ↓reduceIte] at hCall
          cases hT : scalarExternalTarget mod op.name
              (lanes.toArray.map ConcreteValue.ofLaneValue)
              a.host.runtime.heap a.host.runtime.world with
          | ok _ _ _ _ => rw [hT] at hCall; cases hCall
          | refuse _ =>
            rw [hT] at hCall; cases hCall
            simp [HostedExhausted, ConcreteError.toTrap] at hExh
          | panic _ =>
            rw [hT] at hCall; cases hCall
            simp [HostedExhausted, ConcreteError.toTrap] at hExh
          | exhausted reason =>
            rw [opName] at hT
            unfold scalarExternalTarget withPublicHost at hT
            split at hT
            · simp at hT
            · unfold leafHost at hT
              cases hFind : mod.program.findDecl? k.declName with
              | none => simp [hFind] at hT
              | some d =>
                simp only [hFind] at hT
                split at hT
                · cases hXs : contentsAt a.host.runtime.heap d.params
                      (lanes.toArray.map ConcreteValue.ofLaneValue) with
                  | none =>
                    rw [hXs] at hT; simp at hT
                  | some xs =>
                    simp only [hXs, Option.bind_some] at hT
                    cases hTab : scalarTable k.declName xs with
                    | none => simp [hTab] at hT
                    | some c' =>
                      simp only [hTab] at hT
                      split at hT
                      · obtain ⟨_, rfl⟩ := k.returns_scalar xs c' hTab
                        simp [answer] at hT
                      · simp at hT
                · simp at hT
        · simp only [hPass, ↓reduceIte] at hCall
          cases hCall
          simp [HostedExhausted, ConcreteError.toTrap] at hExh
      | ok resp =>
        rw [hCall] at hInv
        simp only [Bind.bind, Except.bind, pure, Except.pure] at hInv
        split at hInv
        · simp at hInv
        · simp only [trap] at hInv
          obtain ⟨rfl, _⟩ := Wasm.HostResult.Trap.inj hInv
          simp [HostedExhausted] at hExh

/-! ## 4. Allocating `FixedWidth → Nat` (`UInt32.toNat`, `UInt64.toNat`, `USize.toNat`) -/

/-- Exact 40-byte memory transform of `ResidentNumeric.allocateOneLimbFunction`
for a counted 1-limb `Natural` (`kind = .natural`, `flags = liveFlag`, `rc = 1`,
`allocationBytes = 40`, `aux0 = bigNaturalMarker`, `aux1 = 1`, `aux2 = 0`,
`aux3 = 0`, limb0 = `(low, high)`). -/
def writeOneLimbNaturalBytes (mem : Wasm.Mem) (addr low high : UInt32) : Wasm.Mem :=
  let m0 := mem.write32 (addr + UInt32.ofNat headerKindOffset) ObjectKind.natural.code
  let m1 := m0.write32 (addr + UInt32.ofNat headerFlagsOffset) liveFlag
  let m2 := m1.write32 (addr + UInt32.ofNat headerRefCountOffset) 1
  let m3 := m2.write32 (addr + UInt32.ofNat headerAllocationBytesOffset)
    (UInt32.ofNat (headerBytes + naturalLimbBytes))
  let m4 := m3.write32 (addr + UInt32.ofNat headerAux0Offset) bigNaturalMarker
  let m5 := m4.write32 (addr + UInt32.ofNat headerAux1Offset) 1
  let m6 := m5.write32 (addr + UInt32.ofNat headerAux2Offset) 0
  let m7 := m6.write32 (addr + UInt32.ofNat headerAux3Offset) 0
  let m8 := m7.write32 (addr + UInt32.ofNat headerBytes) low
  m8.write32 (addr + UInt32.ofNat (headerBytes + 4)) high

@[simp] theorem writeOneLimbNaturalBytes_pages (mem : Wasm.Mem) (addr low high : UInt32) :
    (writeOneLimbNaturalBytes mem addr low high).pages = mem.pages := rfl

/-- Value denoted by a single `(low, high)` 64-bit limb pair. -/
def limbPairValue (low high : UInt32) : Nat :=
  low.toNat + UInt32.size * high.toNat

theorem limbPairValue_lt_uint64 (low high : UInt32) :
    limbPairValue low high < UInt64.size := by
  have h1 : low.toNat < 4294967296 := low.toNat_lt
  have h2 : high.toNat < 4294967296 := high.toNat_lt
  change low.toNat + 4294967296 * high.toNat < 18446744073709551616
  omega

theorem naturalLimbs_limbPairValue (low high : UInt32) :
    naturalLimbs (limbPairValue low high) = [UInt64.ofNat (limbPairValue low high)] := by
  rw [naturalLimbs]
  have hLt := limbPairValue_lt_uint64 low high
  simp [hLt]

/-- `writeOneLimbNaturalBytes` agrees byte-for-byte with `LinkerLiteral.writeNaturalBytes`
for every 1-limb natural `limbPairValue low high`! -/
theorem writeOneLimbNaturalBytes_eq_writeNaturalBytes (mem : Wasm.Mem) {addr low high : UInt32}
    (hFit : addr.toNat + 40 ≤ UInt32.size) :
    writeOneLimbNaturalBytes mem addr low high =
      writeNaturalBytes mem addr (limbPairValue low high) := by
  have hLimbs := naturalLimbs_limbPairValue low high
  have hU32 : UInt32.size = 4294967296 := rfl
  have hVal := limbPairValue_lt_uint64 low high
  have hLo : (UInt64.ofNat (limbPairValue low high)).toUInt32 = low := by
    apply UInt32.toNat_inj.mp
    rw [UInt64.toNat_toUInt32, UInt64.toNat_ofNat_of_lt' hVal]
    unfold limbPairValue
    rw [Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt low.toNat_lt]
  have hHi : (UInt64.ofNat (limbPairValue low high) >>> 32).toUInt32 = high := by
    apply UInt32.toNat_inj.mp
    rw [UInt64.toNat_toUInt32, UInt64.toNat_shiftRight, UInt64.toNat_ofNat_of_lt' hVal]
    change (limbPairValue low high >>> (32 % 64)) % 4294967296 = high.toNat
    rw [Nat.shiftRight_eq_div_pow]
    unfold limbPairValue
    have hLowLt := low.toNat_lt
    have hHighLt := high.toNat_lt
    rw [show (2 : Nat) ^ 32 = UInt32.size from rfl,
      Nat.add_mul_div_left _ _ (by decide), Nat.div_eq_of_lt hLowLt, Nat.zero_add,
      Nat.mod_eq_of_lt hHighLt]
  have addToNat : ∀ (off : Nat), off ≤ 36 →
      (addr + UInt32.ofNat off).toNat = addr.toNat + off := fun off hOff => by
    have hFit' : addr.toNat + 40 ≤ 4294967296 := hFit
    rw [UInt32.toNat_add, UInt32.toNat_ofNat_of_lt' (by change off < 4294967296; omega)]
    exact Nat.mod_eq_of_lt (by change addr.toNat + off < 4294967296; omega)
  have hWriteNat : writeNaturalBytes mem addr (limbPairValue low high) =
      ((writeHeader32 (zeroMemWords mem addr 10) addr ObjectKind.natural.code bigNaturalMarker 1 40).write32
        (addr + UInt32.ofNat headerBytes) low).write32
        (addr + UInt32.ofNat (headerBytes + 4)) high := by
    unfold writeNaturalBytes
    simp only [hLimbs, List.length_cons, List.length_nil]
    change writeLimbsWasm (writeHeader32 (zeroMemWords mem addr 10) addr ObjectKind.natural.code
      bigNaturalMarker 1 40) addr 0 [UInt64.ofNat (limbPairValue low high)] = _
    unfold writeLimbsWasm
    dsimp only
    have hOff0 : addr + UInt32.ofNat (headerBytes + naturalLimbBytes * 0) =
        addr + UInt32.ofNat headerBytes := by rfl
    have hOff4 : addr + UInt32.ofNat headerBytes + 4 =
        addr + UInt32.ofNat (headerBytes + 4) := by
      rw [UInt32.add_assoc]; rfl
    have hHighFit : (addr + UInt32.ofNat headerBytes + 4).toNat =
        (addr + UInt32.ofNat headerBytes).toNat + 4 := by
      rw [hOff4, addToNat (headerBytes + 4) (by decide), addToNat headerBytes (by decide)]
      omega
    rw [hOff0, ResidentMemoryRel.write64_eq_write32_pair _ _ _ _ hHighFit, hLo, hHi, hOff4]
    rfl
  have hPages : (writeOneLimbNaturalBytes mem addr low high).pages =
      (writeNaturalBytes mem addr (limbPairValue low high)).pages := by
    rw [writeOneLimbNaturalBytes_pages, writeNaturalBytes_pages]
  cases hM1 : writeOneLimbNaturalBytes mem addr low high with | mk p1 b1 =>
  cases hM2 : writeNaturalBytes mem addr (limbPairValue low high) with | mk p2 b2 =>
  have hp : p1 = p2 := by simpa [hM1, hM2] using hPages
  subst hp
  congr 1
  funext x
  have hB1 : b1 x = (writeOneLimbNaturalBytes mem addr low high).bytes x := by rw [hM1]
  have hB2 : b2 x = (writeNaturalBytes mem addr (limbPairValue low high)).bytes x := by rw [hM2]
  rw [hB1, hB2]
  by_cases hOut : x < addr.toNat ∨ addr.toNat + 40 ≤ x
  · have hLen1 : (naturalLimbs (limbPairValue low high)).length = 1 := by rw [hLimbs]; rfl
    have hR2 : (writeNaturalBytes mem addr (limbPairValue low high)).bytes x = mem.bytes x := by
      apply writeNaturalBytes_outside mem
      · rw [hLen1]; exact hFit
      · rw [hLen1]; exact hOut
    rw [hR2]
    unfold writeOneLimbNaturalBytes
    have hD : ∀ (m : Wasm.Mem) (off : Nat) (_ : off ≤ 36) (v : UInt32),
        (m.write32 (addr + UInt32.ofNat off) v).bytes x = m.bytes x := fun m off ho v =>
      mem_write32_byte_outside (by rw [addToNat off ho]; omega)
    rw [hD _ (headerBytes + 4) (by decide), hD _ headerBytes (by decide),
      hD _ headerAux3Offset (by decide), hD _ headerAux2Offset (by decide),
      hD _ headerAux1Offset (by decide), hD _ headerAux0Offset (by decide),
      hD _ headerAllocationBytesOffset (by decide), hD _ headerRefCountOffset (by decide),
      hD _ headerFlagsOffset (by decide), hD _ headerKindOffset (by decide)]
  · rw [hWriteNat]
    have hOff : x - addr.toNat < 40 := by omega
    have hSlot : (x - addr.toNat) / 4 < 10 := by omega
    have hRem : (x - addr.toNat) % 4 < 4 := Nat.mod_lt _ (by decide)
    set wIdx := (x - addr.toNat) / 4
    set r := (x - addr.toNat) % 4
    have hXEq : x = addr.toNat + 4 * wIdx + r := by omega
    have hHit (m : Wasm.Mem) (off : Nat) (ho : off ≤ 36) (v : UInt32) (heq : off = 4 * wIdx) :
        (m.write32 (addr + UInt32.ofNat off) v).bytes x = LinearMemory.byte32 v (8 * r) := by
      have hPos : x = (addr + UInt32.ofNat off).toNat + r := by rw [addToNat off ho]; omega
      rw [hPos]; exact mem_write32_byte_inside hRem
    have hMiss (m : Wasm.Mem) (off : Nat) (ho : off ≤ 36) (hm : off % 4 = 0) (v : UInt32) (hne : off ≠ 4 * wIdx) :
        (m.write32 (addr + UInt32.ofNat off) v).bytes x = m.bytes x := by
      apply mem_write32_byte_outside
      rw [addToNat off ho]; omega
    have hHit0 (m : Wasm.Mem) (v : UInt32) (heq : 0 = 4 * wIdx) :
        (m.write32 addr v).bytes x = LinearMemory.byte32 v (8 * r) := by
      simpa using hHit m 0 (by decide) v heq
    have hMiss0 (m : Wasm.Mem) (v : UInt32) (hne : 0 ≠ 4 * wIdx) :
        (m.write32 addr v).bytes x = m.bytes x := by
      simpa using hMiss m 0 (by decide) (by decide) v hne
    unfold writeOneLimbNaturalBytes writeHeader32
    simp only [headerKindOffset, headerFlagsOffset, headerRefCountOffset,
      headerAllocationBytesOffset, headerAux0Offset, headerAux1Offset,
      headerAux2Offset, headerAux3Offset, headerBytes, naturalLimbBytes,
      show (UInt32.ofNat 0 : UInt32) = 0 from rfl,
      show (UInt32.ofNat (32 + 8) : UInt32) = 40 from rfl, UInt32.add_zero]
    interval_cases wIdx
    all_goals
      repeat first
        | (rw [hHit _ _ (by decide) _ rfl])
        | (rw [hHit0 _ _ rfl])
        | (rw [hMiss _ _ (by decide) (by decide) _ (by decide)])

/-- `ObjectWriteSpec` for 1-limb heap `Natural` allocation (`40` bytes, matching
`allocateNatural · (limbPairValue low high)` whenever `maxImmediatePayload < limbPairValue low high`). -/
theorem oneLimbNatural_objectWriteSpec {low high : UInt32}
    (hLarge : maxImmediatePayload < limbPairValue low high) :
    ObjectWriteSpec 40
      (allocateNatural · (limbPairValue low high))
      (fun m a => writeOneLimbNaturalBytes m a low high) := by
  have hLimbs := naturalLimbs_limbPairValue low high
  have hLen : (naturalLimbs (limbPairValue low high)).length = 1 := by rw [hLimbs]; rfl
  have hSpec := bigNatural_objectWriteSpec hLarge
    (by rw [hLen]; decide) (by rw [hLen]; decide)
  have hSizeEq : align8 (headerBytes + naturalLimbBytes * (naturalLimbs (limbPairValue low high)).length) = 40 := by
    rw [hLen]; decide
  rw [hSizeEq] at hSpec
  exact {
    least := hSpec.least
    aligned := hSpec.aligned
    small := hSpec.small
    pages := fun mem addr => writeOneLimbNaturalBytes_pages mem addr low high
    outside := fun mem {_ _} hFit out => by
      rw [writeOneLimbNaturalBytes_eq_writeNaturalBytes mem hFit]
      exact hSpec.outside mem hFit out
    in_eq := fun m1 m2 {_ _ _} h1 h2 hLt => by
      rw [writeOneLimbNaturalBytes_eq_writeNaturalBytes m1 h1,
        writeOneLimbNaturalBytes_eq_writeNaturalBytes m2 h2]
      exact hSpec.in_eq m1 m2 h1 h2 hLt
    cursor := hSpec.cursor
    alloc_ok := fun s hF hBase hFit => by
      obtain ⟨t, h1, h2, h3, h4, h5, h6, h7⟩ := hSpec.alloc_ok s hF hBase hFit
      refine ⟨t, h1, h2, h3, h4, h5, h6, fun mem hRel => ?_⟩
      rw [writeOneLimbNaturalBytes_eq_writeNaturalBytes mem (by
        rw [UInt32.toNat_ofNat_of_lt' (by omega)]; exact hFit)]
      exact h7 mem hRel }

/-- Helper: running `ResidentNumeric.allocateOneLimbFunction` on any successful
40-byte `ResidentAllocator.allocateFunction` call initializes all 10 words with
`writeOneLimbNaturalBytes` and returns `addr`. -/
theorem terminatesWith_allocateOneLimb_of_alloc
    {sm : Fir.Wasm.Module} {n : Wasm.Module}
    {allocFnIdx fnIdx : Nat} {gFn : Wasm.Function}
    {b b1 : Store Unit} {addr low high : UInt32} {tail : List Wasm.Value}
    (adapted : FirTalos.function sm ResidentNumeric.allocateOneLimbFunction = .ok gFn)
    (allocCall : FirTalos.callIndex? sm (.declaration ResidentAllocator.allocateName) = some allocFnIdx)
    (notImport : n.imports[fnIdx]? = none)
    (found : n.funcs[fnIdx - n.imports.length]? = some gFn)
    (hAlloc : Wasm.TerminatesWith {} n allocFnIdx b [.i32 40]
      (fun st' vs => st' = b1 ∧ vs = [.i32 addr]))
    (hFit : addr.toNat + 40 ≤ b1.mem.pages * wasmPageBytes)
    (hU32 : addr.toNat + 40 ≤ UInt32.size) :
    Wasm.TerminatesWith {} n fnIdx b
      ([.i32 high, .i32 low, .i32 0, .i32 bigNaturalMarker, .i32 1,
        .i32 liveFlag, .i32 ObjectKind.natural.code] ++ tail)
      (fun st' vs =>
        st' = { b1 with mem := writeOneLimbNaturalBytes b1.mem addr low high } ∧
        vs = .i32 addr :: tail) := by
  obtain ⟨paramsEq, localsEq, resultsEq⟩ :=
    FirTalos.Correctness.function_preserves_signature adapted
  have hProg : FirTalos.instructions sm ResidentNumeric.allocateOneLimbFunction []
      ResidentNumeric.allocateOneLimbFunction.body =
      .ok [.const 40, .call allocFnIdx, .localSet 7,
        .localGet 7, .localGet 0, .store32 (UInt32.ofNat headerKindOffset),
        .localGet 7, .localGet 1, .store32 (UInt32.ofNat headerFlagsOffset),
        .localGet 7, .localGet 2, .store32 (UInt32.ofNat headerRefCountOffset),
        .localGet 7, .const 40, .store32 (UInt32.ofNat headerAllocationBytesOffset),
        .localGet 7, .localGet 3, .store32 (UInt32.ofNat headerAux0Offset),
        .localGet 7, .const 1, .store32 (UInt32.ofNat headerAux1Offset),
        .localGet 7, .localGet 4, .store32 (UInt32.ofNat headerAux2Offset),
        .localGet 7, .const 0, .store32 (UInt32.ofNat headerAux3Offset),
        .localGet 7, .localGet 5, .store32 (UInt32.ofNat headerBytes),
        .localGet 7, .localGet 6, .store32 (UInt32.ofNat (headerBytes + 4)),
        .localGet 7, .ret] := by
    simp [ResidentNumeric.allocateOneLimbFunction, FirTalos.instructions, FirTalos.instruction,
      allocCall, FirTalos.findFVar?, Bind.bind, Except.bind, pure, Except.pure]
    rfl
  have hBody := adapted_body_eq adapted hProg
  have hParamKind : gFn.params = [.i32, .i32, .i32, .i32, .i32, .i32, .i32] := by
    rw [paramsEq]; rfl
  have hLocalKind : gFn.locals = [.i32] := by rw [localsEq]; rfl
  have hRetKind : gFn.results = [.i32] := by rw [resultsEq]; rfl
  apply FirTalos.Correctness.terminatesWith_of_wp_body_at notImport found
  rw [hBody]
  set args := [.i32 high, .i32 low, .i32 0, .i32 bigNaturalMarker, .i32 1,
    .i32 liveFlag, .i32 ObjectKind.natural.code] ++ tail
  set entry := gFn.toLocals (args.take gFn.numParams).reverse
  have hVals0 : entry.values = [] := by simp [entry, Wasm.Function.toLocals]
  have hSet7Valid : 7 < entry.params.length + entry.locals.length := by
    simp [entry, args, Wasm.Function.toLocals, Wasm.Function.numParams, hParamKind, hLocalKind]
  obtain ⟨e1, hSet7⟩ := FirTalos.Correctness.locals_set?_exists
    (locals := { entry with values := [.i32 addr] }) (index := 7) (value := .i32 addr) hSet7Valid
  have hUp7 := FirTalos.Correctness.localUpdate_of_set? hSet7
  have hE0 (vs : List Wasm.Value) : ({ e1 with values := vs } : Wasm.Locals).get 0 = some (.i32 ObjectKind.natural.code) := by
    change e1.get 0 = _; rw [hUp7.2 (by decide)]; simp [entry, args, Wasm.Function.toLocals, Wasm.Function.numParams, hParamKind]
  have hE1 (vs : List Wasm.Value) : ({ e1 with values := vs } : Wasm.Locals).get 1 = some (.i32 liveFlag) := by
    change e1.get 1 = _; rw [hUp7.2 (by decide)]; simp [entry, args, Wasm.Function.toLocals, Wasm.Function.numParams, hParamKind]
  have hE2 (vs : List Wasm.Value) : ({ e1 with values := vs } : Wasm.Locals).get 2 = some (.i32 1) := by
    change e1.get 2 = _; rw [hUp7.2 (by decide)]; simp [entry, args, Wasm.Function.toLocals, Wasm.Function.numParams, hParamKind]
  have hE3 (vs : List Wasm.Value) : ({ e1 with values := vs } : Wasm.Locals).get 3 = some (.i32 bigNaturalMarker) := by
    change e1.get 3 = _; rw [hUp7.2 (by decide)]; simp [entry, args, Wasm.Function.toLocals, Wasm.Function.numParams, hParamKind]
  have hE4 (vs : List Wasm.Value) : ({ e1 with values := vs } : Wasm.Locals).get 4 = some (.i32 0) := by
    change e1.get 4 = _; rw [hUp7.2 (by decide)]; simp [entry, args, Wasm.Function.toLocals, Wasm.Function.numParams, hParamKind]
  have hE5 (vs : List Wasm.Value) : ({ e1 with values := vs } : Wasm.Locals).get 5 = some (.i32 low) := by
    change e1.get 5 = _; rw [hUp7.2 (by decide)]; simp [entry, args, Wasm.Function.toLocals, Wasm.Function.numParams, hParamKind]
  have hE6 (vs : List Wasm.Value) : ({ e1 with values := vs } : Wasm.Locals).get 6 = some (.i32 high) := by
    change e1.get 6 = _; rw [hUp7.2 (by decide)]; simp [entry, args, Wasm.Function.toLocals, Wasm.Function.numParams, hParamKind]
  have hE7 (vs : List Wasm.Value) : ({ e1 with values := vs } : Wasm.Locals).get 7 = some (.i32 addr) := hUp7.1
  have hInB : ∀ (off : Nat), off ≤ 36 → ¬ (addr.toNat + off + 4 > b1.mem.pages * 65536) := by
    intro off ho; unfold wasmPageBytes at hFit; omega
  have hNotGt (off : Nat) (ho : off ≤ 36) :
      ¬ (addr.toNat + (UInt32.ofNat off).toNat + 4 > b1.mem.pages * 65536) := by
    rw [UInt32.toNat_ofNat_of_lt' (by omega)]; exact hInB off ho
  have hW32Pages (m : Wasm.Mem) (a v : UInt32) : (m.write32 a v).pages = m.pages := rfl
  simp only [List.cons_append, List.nil_append, Wasm.wp_const_cons, hVals0]
  refine wp_terminatesWith_call hAlloc ?_
  simp only [Wasm.wp_localSet_cons, hSet7, Wasm.wp_localGet_cons, hE0, hE1, hE2, hE3, hE4,
    hE5, hE6, hE7, Wasm.wp_const_cons, Wasm.wp_store32_cons, hW32Pages,
    hNotGt headerKindOffset (by decide), hNotGt headerFlagsOffset (by decide),
    hNotGt headerRefCountOffset (by decide), hNotGt headerAllocationBytesOffset (by decide),
    hNotGt headerAux0Offset (by decide), hNotGt headerAux1Offset (by decide),
    hNotGt headerAux2Offset (by decide), hNotGt headerAux3Offset (by decide),
    hNotGt headerBytes (by decide), hNotGt (headerBytes + 4) (by decide),
    ↓reduceIte, Wasm.wp_ret_cons]
  simp only [FirTalos.Correctness.FunctionBodyPost, args, Wasm.Function.numParams,
    hParamKind, hRetKind, writeOneLimbNaturalBytes, List.length_cons, List.length_nil,
    List.take_succ_cons, List.take_zero, List.drop_succ_cons, List.drop_zero,
    List.cons_append, List.nil_append]
  exact ⟨rfl, trivial⟩

/-- OOM arm of `ResidentNumeric.allocateOneLimbFunction`: propagates the
allocator's `setFrontierStore b g oomFrontierMark` trap. -/
theorem allocateOneLimb_oom
    {sm : Fir.Wasm.Module} {n : Wasm.Module}
    {allocFnIdx fnIdx g : Nat} {gFn : Wasm.Function}
    {b : Store Unit} {low high : UInt32} {tail : List Wasm.Value}
    (adapted : FirTalos.function sm ResidentNumeric.allocateOneLimbFunction = .ok gFn)
    (allocCall : FirTalos.callIndex? sm (.declaration ResidentAllocator.allocateName) = some allocFnIdx)
    (notImport : n.imports[fnIdx]? = none)
    (found : n.funcs[fnIdx - n.imports.length]? = some gFn)
    (hOom : ∃ N, ∀ fuel ≥ N, Wasm.run fuel n allocFnIdx b [.i32 40] {} =
      .Trap (setFrontierStore b g oomFrontierMark) "unreachable") :
    ∃ N, ∀ fuel ≥ N,
      Wasm.run fuel n fnIdx b
        ([.i32 high, .i32 low, .i32 0, .i32 bigNaturalMarker, .i32 1,
          .i32 liveFlag, .i32 ObjectKind.natural.code] ++ tail) {} =
        .Trap (setFrontierStore b g oomFrontierMark) "unreachable" := by
  obtain ⟨paramsEq, localsEq, resultsEq⟩ :=
    FirTalos.Correctness.function_preserves_signature adapted
  have hProg : FirTalos.instructions sm ResidentNumeric.allocateOneLimbFunction []
      ResidentNumeric.allocateOneLimbFunction.body =
      .ok [.const 40, .call allocFnIdx, .localSet 7,
        .localGet 7, .localGet 0, .store32 (UInt32.ofNat headerKindOffset),
        .localGet 7, .localGet 1, .store32 (UInt32.ofNat headerFlagsOffset),
        .localGet 7, .localGet 2, .store32 (UInt32.ofNat headerRefCountOffset),
        .localGet 7, .const 40, .store32 (UInt32.ofNat headerAllocationBytesOffset),
        .localGet 7, .localGet 3, .store32 (UInt32.ofNat headerAux0Offset),
        .localGet 7, .const 1, .store32 (UInt32.ofNat headerAux1Offset),
        .localGet 7, .localGet 4, .store32 (UInt32.ofNat headerAux2Offset),
        .localGet 7, .const 0, .store32 (UInt32.ofNat headerAux3Offset),
        .localGet 7, .localGet 5, .store32 (UInt32.ofNat headerBytes),
        .localGet 7, .localGet 6, .store32 (UInt32.ofNat (headerBytes + 4)),
        .localGet 7, .ret] := by
    simp [ResidentNumeric.allocateOneLimbFunction, FirTalos.instructions, FirTalos.instruction,
      allocCall, FirTalos.findFVar?, Bind.bind, Except.bind, pure, Except.pure]
    rfl
  have hBody := adapted_body_eq adapted hProg
  have hParamKind : gFn.params = [.i32, .i32, .i32, .i32, .i32, .i32, .i32] := by
    rw [paramsEq]; rfl
  set args := [.i32 high, .i32 low, .i32 0, .i32 bigNaturalMarker, .i32 1,
    .i32 liveFlag, .i32 ObjectKind.natural.code] ++ tail
  set entry := gFn.toLocals (args.take gFn.numParams).reverse
  have hVals0 : entry.values = [] := by simp [entry, Wasm.Function.toLocals]
  refine traps_of_wp notImport found ?_
  rw [hBody]
  simp only [List.cons_append, List.nil_append, Wasm.wp_const_cons]
  exact wp_call_trap hOom rfl

/-- Complete 4-case `ResidentNumeric.makeNaturalFunction` theorem over `StoreView start g`:
1. Immediate (`high = 0 ∧ low < 2^31`): returns tagged immediate, zero allocation.
2. Reuse (`maxImmediatePayload < limbPairValue low high` ∧ `takeExact 40 = some (blk, rest)`):
   allocates in `blk`, matches `allocateIn (allocateNatural · v)`, preserves `StoreView start g`.
3. Bump (`maxImmediatePayload < limbPairValue low high` ∧ `takeExact 40 = none` ∧ fits):
   bumps frontier by 40, matches `allocateIn (allocateNatural · v)`, preserves `StoreView start g`.
4. OOM (`maxImmediatePayload < limbPairValue low high` ∧ `takeExact 40 = none` ∧ out of space):
   traps with `setFrontierStore b g oomFrontierMark` (`ReadableMarked`). -/
theorem makeNatural_immediate
    {sm : Fir.Wasm.Module} {n : Wasm.Module}
    {oneLimbIdx makeIdx : Nat} {gMake : Wasm.Function}
    {b : Store Unit} {low : UInt32} {tail : List Wasm.Value}
    (adapted : FirTalos.function sm ResidentNumeric.makeNaturalFunction = .ok gMake)
    (_oneLimbCall : FirTalos.callIndex? sm (.declaration ResidentNumeric.allocateOneLimbName) = some oneLimbIdx)
    (notImport : n.imports[makeIdx]? = none)
    (found : n.funcs[makeIdx - n.imports.length]? = some gMake)
    (hSmall : low.toNat < 2147483648) :
    Wasm.TerminatesWith {} n makeIdx b ([.i32 0, .i32 low] ++ tail)
      (fun st' vs =>
        st' = b ∧
        vs = .i32 (UInt32.ofNat (Word32.encodeImmediate low.toNat (by
          unfold maxImmediatePayload; omega)).value) :: tail) := by
  have hRun := FirTalos.Concrete.ResidentNat.terminatesWith_makeNaturalImmediate_of_adapted
    (env := {}) (store := b) (payload := low.toNat) (tail := tail)
    adapted (by unfold maxImmediatePayload; omega) notImport found
  simpa [UInt32.ofNat_toNat] using hRun

private theorem makeNatural_prog {sm : Fir.Wasm.Module} {oneLimbIdx : Nat}
    (oneLimbCall : FirTalos.callIndex? sm (.declaration ResidentNumeric.allocateOneLimbName) = some oneLimbIdx) :
    FirTalos.instructions sm ResidentNumeric.makeNaturalFunction []
      ResidentNumeric.makeNaturalFunction.body =
      .ok [.localGet 1, .const 0, .eq,
        .iff 0 0
          [.localGet 0, .const 2147483648, .ltU,
            .iff 0 0
              [.localGet 0, .localGet 0, .add, .const 1, .add, .ret]
              [.const ObjectKind.natural.code, .const liveFlag, .const 1,
                .const bigNaturalMarker, .const 0, .localGet 0, .localGet 1,
                .call oneLimbIdx, .ret]]
          [.const ObjectKind.natural.code, .const liveFlag, .const 1,
            .const bigNaturalMarker, .const 0, .localGet 0, .localGet 1,
            .call oneLimbIdx, .ret]] := by
  simp [ResidentNumeric.makeNaturalFunction, equalsConst, callAllocateOneLimb,
    FirTalos.instructions, FirTalos.instruction, oneLimbCall, FirTalos.findFVar?,
    Bind.bind, Except.bind, pure, Except.pure]
  rfl

theorem makeNatural_large_of_oneLimb
    {sm : Fir.Wasm.Module} {n : Wasm.Module}
    {oneLimbIdx makeIdx : Nat} {gMake : Wasm.Function}
    {b b' : Store Unit} {low high addr : UInt32} {tail : List Wasm.Value}
    (adapted : FirTalos.function sm ResidentNumeric.makeNaturalFunction = .ok gMake)
    (oneLimbCall : FirTalos.callIndex? sm (.declaration ResidentNumeric.allocateOneLimbName) = some oneLimbIdx)
    (notImport : n.imports[makeIdx]? = none)
    (found : n.funcs[makeIdx - n.imports.length]? = some gMake)
    (hLarge : maxImmediatePayload < limbPairValue low high)
    (hOneLimb : Wasm.TerminatesWith {} n oneLimbIdx b
      [.i32 high, .i32 low, .i32 0, .i32 bigNaturalMarker, .i32 1,
        .i32 liveFlag, .i32 ObjectKind.natural.code]
      (fun st' vs => st' = b' ∧ vs = [.i32 addr])) :
    Wasm.TerminatesWith {} n makeIdx b ([.i32 high, .i32 low] ++ tail)
      (fun st' vs => st' = b' ∧ vs = .i32 addr :: tail) := by
  obtain ⟨paramsEq, _, resultsEq⟩ :=
    FirTalos.Correctness.function_preserves_signature adapted
  have hBody := adapted_body_eq adapted (makeNatural_prog oneLimbCall)
  have hP : gMake.params = [.i32, .i32] := by rw [paramsEq]; rfl
  have hR : gMake.results = [.i32] := by rw [resultsEq]; rfl
  apply FirTalos.Correctness.terminatesWith_of_wp_body_at notImport found
  rw [hBody]
  set args := [.i32 high, .i32 low] ++ tail
  set entry := gMake.toLocals (args.take gMake.numParams).reverse
  have hVals0 : entry.values = [] := by simp [entry, Wasm.Function.toLocals]
  have hE0 : entry.get 0 = some (.i32 low) := by
    simp [entry, args, Wasm.Function.toLocals, Wasm.Function.numParams, hP]
  have hE1 : entry.get 1 = some (.i32 high) := by
    simp [entry, args, Wasm.Function.toLocals, Wasm.Function.numParams, hP]
  have hE0' (vs : List Wasm.Value) : ({ entry with values := vs } : Wasm.Locals).get 0 = some (.i32 low) := hE0
  have hE1' (vs : List Wasm.Value) : ({ entry with values := vs } : Wasm.Locals).get 1 = some (.i32 high) := hE1
  simp only [List.cons_append, List.nil_append, Wasm.wp_localGet_cons, hE1, hVals0,
    Wasm.wp_const_cons, Wasm.wp_eq_cons]
  by_cases hH : high = 0
  · subst hH
    have hGe : ¬ (low < 2147483648) := by
      rw [UInt32.lt_iff_toNat_lt]
      unfold limbPairValue maxImmediatePayload at hLarge
      simp only [UInt32.toNat_zero, Nat.mul_zero, Nat.add_zero] at hLarge
      change ¬ (low.toNat < 2147483648); omega
    simp only [↓reduceIte]
    apply Wasm.wp_iff_cons rfl
    rw [ite_eq_left (by decide : (1 : UInt32) ≠ 0)]
    simp only [Wasm.wp_localGet_cons, hE0', Wasm.wp_const_cons, Wasm.wp_ltU_cons,
      hGe, ↓reduceIte]
    apply Wasm.wp_iff_cons rfl
    simp only [ne_eq, not_true_eq_false, ↓reduceIte, Wasm.wp_const_cons, Wasm.wp_localGet_cons, hE0', hE1']
    refine wp_terminatesWith_call hOneLimb ?_
    simp only [Wasm.wp_ret_cons]
    simp [FirTalos.Correctness.FunctionBodyPost, args, Wasm.Function.numParams, hP, hR]
  · simp only [hH, ↓reduceIte]
    apply Wasm.wp_iff_cons rfl
    simp only [ne_eq, not_true_eq_false, ↓reduceIte, Wasm.wp_const_cons, Wasm.wp_localGet_cons, hE0', hE1']
    refine wp_terminatesWith_call hOneLimb ?_
    simp only [Wasm.wp_ret_cons]
    simp [FirTalos.Correctness.FunctionBodyPost, args, Wasm.Function.numParams, hP, hR]

theorem makeNatural_large_oom
    {sm : Fir.Wasm.Module} {n : Wasm.Module}
    {oneLimbIdx makeIdx g : Nat} {gMake : Wasm.Function}
    {b : Store Unit} {low high : UInt32} {tail : List Wasm.Value}
    (adapted : FirTalos.function sm ResidentNumeric.makeNaturalFunction = .ok gMake)
    (oneLimbCall : FirTalos.callIndex? sm (.declaration ResidentNumeric.allocateOneLimbName) = some oneLimbIdx)
    (notImport : n.imports[makeIdx]? = none)
    (found : n.funcs[makeIdx - n.imports.length]? = some gMake)
    (hLarge : maxImmediatePayload < limbPairValue low high)
    (hOom : ∃ N, ∀ fuel ≥ N,
      Wasm.run fuel n oneLimbIdx b
        [.i32 high, .i32 low, .i32 0, .i32 bigNaturalMarker, .i32 1,
          .i32 liveFlag, .i32 ObjectKind.natural.code] {} =
        .Trap (setFrontierStore b g oomFrontierMark) "unreachable") :
    ∃ N, ∀ fuel ≥ N,
      Wasm.run fuel n makeIdx b ([.i32 high, .i32 low] ++ tail) {} =
        .Trap (setFrontierStore b g oomFrontierMark) "unreachable" := by
  obtain ⟨paramsEq, _, _⟩ := FirTalos.Correctness.function_preserves_signature adapted
  have hBody := adapted_body_eq adapted (makeNatural_prog oneLimbCall)
  have hP : gMake.params = [.i32, .i32] := by rw [paramsEq]; rfl
  refine traps_of_wp notImport found ?_
  rw [hBody]
  set args := [.i32 high, .i32 low] ++ tail
  set entry := gMake.toLocals (args.take gMake.numParams).reverse
  have hVals0 : entry.values = [] := by simp [entry, Wasm.Function.toLocals]
  have hE0 : entry.get 0 = some (.i32 low) := by
    simp [entry, args, Wasm.Function.toLocals, Wasm.Function.numParams, hP]
  have hE1 : entry.get 1 = some (.i32 high) := by
    simp [entry, args, Wasm.Function.toLocals, Wasm.Function.numParams, hP]
  have hE0' (vs : List Wasm.Value) : ({ entry with values := vs } : Wasm.Locals).get 0 = some (.i32 low) := hE0
  have hE1' (vs : List Wasm.Value) : ({ entry with values := vs } : Wasm.Locals).get 1 = some (.i32 high) := hE1
  simp only [List.cons_append, List.nil_append, Wasm.wp_localGet_cons, hE1, hVals0,
    Wasm.wp_const_cons, Wasm.wp_eq_cons]
  by_cases hH : high = 0
  · subst hH
    have hGe : ¬ (low < 2147483648) := by
      rw [UInt32.lt_iff_toNat_lt]
      unfold limbPairValue maxImmediatePayload at hLarge
      simp only [UInt32.toNat_zero, Nat.mul_zero, Nat.add_zero] at hLarge
      change ¬ (low.toNat < 2147483648); omega
    simp only [↓reduceIte]
    apply Wasm.wp_iff_cons rfl
    rw [ite_eq_left (by decide : (1 : UInt32) ≠ 0)]
    simp only [Wasm.wp_localGet_cons, hE0', Wasm.wp_const_cons, Wasm.wp_ltU_cons,
      hGe, ↓reduceIte]
    apply Wasm.wp_iff_cons rfl
    simp only [ne_eq, not_true_eq_false, ↓reduceIte, Wasm.wp_const_cons, Wasm.wp_localGet_cons, hE0', hE1']
    exact wp_call_trap hOom rfl
  · simp only [hH, ↓reduceIte]
    apply Wasm.wp_iff_cons rfl
    simp only [ne_eq, not_true_eq_false, ↓reduceIte, Wasm.wp_const_cons, Wasm.wp_localGet_cons, hE0', hE1']
    exact wp_call_trap hOom rfl

/-- Reuse arm of `ResidentNumeric.makeNaturalFunction` over `StoreView start g`:
unlinks a 40-byte released block, writes the canonical 1-limb natural, matches
`allocateIn (allocateNatural · (limbPairValue low high))`, and preserves
`StoreView start g`. -/
theorem makeNatural_storeView_reuse
    {sm : Fir.Wasm.Module} {n : Wasm.Module}
    {start g allocIdx oneLimbIdx makeIdx : Nat}
    {gAlloc gOne gMake : Wasm.Function}
    {a : Store Host} {b : Store Unit} {low high : UInt32}
    {blk : ReleasedBlock} {rest : ReleasedBlockIndex} {tail : List Wasm.Value}
    (sv : StoreView start g a b)
    (hStartLe : heapBase ≤ start)
    (hBase : heapBase ≤ a.host.runtime.heap.heapCursor)
    (hAboveBlk : ∀ r ∈ a.host.runtime.heap.released, start ≤ r.address.value)
    (hSF : a.host.runtime.heap.FrontierInvariant)
    (hSPage : a.host.runtime.heap.memory.size % wasmPageBytes = 0)
    (hZero : ∀ x, b.mem.pages * wasmPageBytes ≤ x → b.mem.bytes x = 0)
    (allocAdapted : FirTalos.function sm (ResidentAllocator.allocateFunction g) = .ok gAlloc)
    (allocNotImport : n.imports[allocIdx]? = none)
    (allocFound : n.funcs[allocIdx - n.imports.length]? = some gAlloc)
    (oneAdapted : FirTalos.function sm ResidentNumeric.allocateOneLimbFunction = .ok gOne)
    (allocCall : FirTalos.callIndex? sm (.declaration ResidentAllocator.allocateName) = some allocIdx)
    (oneNotImport : n.imports[oneLimbIdx]? = none)
    (oneFound : n.funcs[oneLimbIdx - n.imports.length]? = some gOne)
    (makeAdapted : FirTalos.function sm ResidentNumeric.makeNaturalFunction = .ok gMake)
    (oneCall : FirTalos.callIndex? sm (.declaration ResidentNumeric.allocateOneLimbName) = some oneLimbIdx)
    (makeNotImport : n.imports[makeIdx]? = none)
    (makeFound : n.funcs[makeIdx - n.imports.length]? = some gMake)
    (hLarge : maxImmediatePayload < limbPairValue low high)
    (hTake : ReleasedBlockIndex.takeExact a.host.runtime.heap.released 40 = some (blk, rest)) :
    ∃ s' b',
      allocateIn (allocateNatural · (limbPairValue low high))
        a.host.runtime.heap.released a.host.runtime.heap = .ok (s', rest, blk.address) ∧
      StoreView start g (setHeap (clearFailure a) s' rest) b' ∧
      Wasm.TerminatesWith {} n makeIdx b ([.i32 high, .i32 low] ++ tail)
        (fun st' vs => st' = b' ∧ vs = .i32 (UInt32.ofNat blk.address.value) :: tail) := by
  obtain ⟨place, linkVal, hPlace, _, _, _, _, _, hLists1, hAllocRun⟩ :=
    allocBlock_storeView_reuse sv hBase allocAdapted allocNotImport allocFound hTake
  obtain ⟨s', hAllocIn, hSv', _⟩ :=
    storeView_alloc_reuse (oneLimbNatural_objectWriteSpec hLarge) sv hStartLe hAboveBlk
      hSF hSPage hZero hTake hPlace hLists1
  obtain ⟨_, _, _, _, _, hBlkBytes⟩ := takeExact_split hTake
  have hBlkMem : blk ∈ a.host.runtime.heap.released := by
    have hP := takeExact_perm (ReleasedBlockIndex.takeExact_sound hTake)
    exact hP.mem_iff.mpr (List.mem_cons_self ..)
  have hDead := sv.lists.dead blk hBlkMem
  have hLim := hDead.limit
  obtain ⟨tm, hRelTm, hMirTm⟩ := sv.memory
  have hCurLePages : a.host.runtime.heap.heapCursor ≤ b.mem.pages * wasmPageBytes := by
    rw [← hRelTm.size_eq, ← hMirTm.cursor]; exact hMirTm.frontier.cursorInBounds
  have hFit : (UInt32.ofNat blk.address.value).toNat + 40 ≤ b.mem.pages * wasmPageBytes := by
    rw [UInt32.toNat_ofNat_of_lt' (Nat.lt_of_le_of_lt (by omega) sv.lists.fits)]; omega
  have hU32 : (UInt32.ofNat blk.address.value).toNat + 40 ≤ UInt32.size := by
    rw [UInt32.toNat_ofNat_of_lt' (Nat.lt_of_le_of_lt (by omega) sv.lists.fits)]
    have := sv.lists.fits; omega
  have hOneRun := terminatesWith_allocateOneLimb_of_alloc (low := low) (high := high) (tail := [])
    oneAdapted allocCall oneNotImport oneFound hAllocRun (by simpa using hFit) hU32
  have hMakeRun := makeNatural_large_of_oneLimb (tail := tail) makeAdapted oneCall makeNotImport makeFound
    hLarge hOneRun
  exact ⟨s', _, hAllocIn, hSv', hMakeRun⟩

/-- Bump arm of `ResidentNumeric.makeNaturalFunction` over `StoreView start g`:
bumps the frontier by 40 bytes, writes the canonical 1-limb natural, matches
`allocateIn (allocateNatural · (limbPairValue low high))`, and preserves
`StoreView start g`. -/
theorem makeNatural_storeView_bump
    {sm : Fir.Wasm.Module} {n : Wasm.Module}
    {start g allocIdx oneLimbIdx makeIdx : Nat}
    {gAlloc gOne gMake : Wasm.Function}
    {a : Store Host} {b : Store Unit} {low high : UInt32} {tail : List Wasm.Value}
    (sv : StoreView start g a b)
    (hBase : heapBase ≤ a.host.runtime.heap.heapCursor)
    (hStartBase : heapBase ≤ start)
    (hStartLe : start ≤ a.host.runtime.heap.heapCursor)
    (hSF : a.host.runtime.heap.FrontierInvariant)
    (hSPage : a.host.runtime.heap.memory.size % wasmPageBytes = 0)
    (hZero : ZeroTail b)
    (hCap : b.mem.pages ≤ b.memoryCap n 0)
    (allocAdapted : FirTalos.function sm (ResidentAllocator.allocateFunction g) = .ok gAlloc)
    (allocNotImport : n.imports[allocIdx]? = none)
    (allocFound : n.funcs[allocIdx - n.imports.length]? = some gAlloc)
    (memory32 : n.memIs64 = false)
    (oneAdapted : FirTalos.function sm ResidentNumeric.allocateOneLimbFunction = .ok gOne)
    (allocCall : FirTalos.callIndex? sm (.declaration ResidentAllocator.allocateName) = some allocIdx)
    (oneNotImport : n.imports[oneLimbIdx]? = none)
    (oneFound : n.funcs[oneLimbIdx - n.imports.length]? = some gOne)
    (makeAdapted : FirTalos.function sm ResidentNumeric.makeNaturalFunction = .ok gMake)
    (oneCall : FirTalos.callIndex? sm (.declaration ResidentNumeric.allocateOneLimbName) = some oneLimbIdx)
    (makeNotImport : n.imports[makeIdx]? = none)
    (makeFound : n.funcs[makeIdx - n.imports.length]? = some gMake)
    (hLarge : maxImmediatePayload < limbPairValue low high)
    (hTake : ReleasedBlockIndex.takeExact a.host.runtime.heap.released 40 = none)
    (hFits : a.host.runtime.heap.heapCursor + 40 < UInt32.size)
    (hRoom : pagesFor (a.host.runtime.heap.heapCursor + 40) ≤ b.memoryCap n 0) :
    ∃ s' b',
      allocateIn (allocateNatural · (limbPairValue low high))
        a.host.runtime.heap.released a.host.runtime.heap =
        .ok (s', a.host.runtime.heap.released,
          ⟨a.host.runtime.heap.heapCursor, by
            have : wordModulus = UInt32.size := rfl; omega⟩) ∧
      StoreView start g (setHeap (clearFailure a) s' a.host.runtime.heap.released) b' ∧
      Wasm.TerminatesWith {} n makeIdx b ([.i32 high, .i32 low] ++ tail)
        (fun st' vs => st' = b' ∧ vs = .i32 (UInt32.ofNat a.host.runtime.heap.heapCursor) :: tail) := by
  obtain ⟨hAt1, hLists1, _, hAllocRun⟩ :=
    allocBlock_storeView_bump sv hBase hCap allocAdapted allocNotImport allocFound memory32
      hTake (by decide) (by decide) hFits hRoom
  obtain ⟨s', _, hAllocIn, hSv', _⟩ :=
    storeView_alloc_bump (oneLimbNatural_objectWriteSpec hLarge) sv hStartBase hStartLe
      hSF hSPage hZero hTake hFits
  have hB1Pages : a.host.runtime.heap.heapCursor + 40 ≤
      (bumped b g (a.host.runtime.heap.heapCursor + 40)).mem.pages * wasmPageBytes := by
    have hPf : a.host.runtime.heap.heapCursor + 40 ≤
        pagesFor (a.host.runtime.heap.heapCursor + 40) * wasmPageBytes := by
      unfold pagesFor wasmPageBytes; omega
    have hMax : pagesFor (a.host.runtime.heap.heapCursor + 40) ≤
        (bumped b g (a.host.runtime.heap.heapCursor + 40)).mem.pages := Nat.le_max_right ..
    exact Nat.le_trans hPf (Nat.mul_le_mul_right wasmPageBytes hMax)
  have hAddrNat : (UInt32.ofNat a.host.runtime.heap.heapCursor).toNat =
      a.host.runtime.heap.heapCursor := UInt32.toNat_ofNat_of_lt' (by omega)
  have hOneRun := terminatesWith_allocateOneLimb_of_alloc (low := low) (high := high) (tail := [])
    oneAdapted allocCall oneNotImport oneFound hAllocRun (by rw [hAddrNat]; exact hB1Pages) (by rw [hAddrNat]; omega)
  have hMakeRun := makeNatural_large_of_oneLimb (tail := tail) makeAdapted oneCall makeNotImport makeFound
    hLarge hOneRun
  exact ⟨s', _, hAllocIn, hSv', hMakeRun⟩

/-- `UInt32.toNat` (`ResidentFixedWidth.uint32ToNatFunction`) — immediate `< 2^31`
and allocating `≥ 2^31` (delegating to `makeNatural_storeView_reuse` / `_bump` / `_oom`). -/
theorem uint32ToNat_low
    {sm : Fir.Wasm.Module} {n : Wasm.Module}
    {makeIdx fnIdx : Nat} {gFn : Wasm.Function}
    {b : Store Unit} {val : UInt32} {tail : List Wasm.Value}
    (adapted : FirTalos.function sm ResidentFixedWidth.uint32ToNatFunction = .ok gFn)
    (makeCall : FirTalos.callIndex? sm (.declaration ResidentNumeric.makeNaturalName) = some makeIdx)
    (notImport : n.imports[fnIdx]? = none)
    (found : n.funcs[fnIdx - n.imports.length]? = some gFn)
    (hLow : val.toNat < 2147483648) :
    Wasm.TerminatesWith {} n fnIdx b (.i32 val :: tail)
      (fun st' vs =>
        st' = b ∧
        vs = .i32 (UInt32.ofNat (Word32.encodeImmediate val.toNat (by
          unfold maxImmediatePayload; omega)).value) :: tail) := by
  obtain ⟨N, hN⟩ := FirTalos.Concrete.ResidentFixedWidthNat.terminatesWith_uint32ToNatFunction_low
    (env := {}) (store := b) (witness := { descriptors := [] }) (tail := tail)
    hLow adapted makeCall notImport found
  refine ⟨N, fun fuel hFuel => ?_⟩
  obtain ⟨vs, st, hR, h1, h2, _⟩ := hN fuel hFuel
  exact ⟨vs, st, hR, h1, h2⟩

theorem uint32ToNat_high_of_makeNatural
    {sm : Fir.Wasm.Module} {n : Wasm.Module}
    {makeIdx fnIdx : Nat} {gFn : Wasm.Function}
    {b b' : Store Unit} {val resWord : UInt32} {tail : List Wasm.Value}
    (adapted : FirTalos.function sm ResidentFixedWidth.uint32ToNatFunction = .ok gFn)
    (makeCall : FirTalos.callIndex? sm (.declaration ResidentNumeric.makeNaturalName) = some makeIdx)
    (notImport : n.imports[fnIdx]? = none)
    (found : n.funcs[fnIdx - n.imports.length]? = some gFn)
    (hHigh : 2147483648 ≤ val.toNat)
    (hMake : Wasm.TerminatesWith {} n makeIdx b [.i32 0, .i32 val]
      (fun st' vs => st' = b' ∧ vs = [.i32 resWord])) :
    Wasm.TerminatesWith {} n fnIdx b (.i32 val :: tail)
      (fun st' vs => st' = b' ∧ vs = .i32 resWord :: tail) := by
  obtain ⟨paramsEq, localsEq, resultsEq⟩ :=
    FirTalos.Correctness.function_preserves_signature adapted
  obtain ⟨sp, sl, sr⟩ := FirTalos.Concrete.ResidentFixedWidthNat.uint32ToNatFunction_physicalSignature
  have hP : gFn.params = [.i32] := paramsEq.trans sp
  have hR : gFn.results = [.i32] := resultsEq.trans sr
  have hBody := FirTalos.Concrete.ResidentFixedWidthNat.adaptedUInt32ToNatFunction_body adapted makeCall
  apply FirTalos.Correctness.terminatesWith_of_wp_body_at notImport found
  rw [hBody]
  set args := .i32 val :: tail
  set entry := gFn.toLocals (args.take gFn.numParams).reverse
  have hVals0 : entry.values = [] := by simp [entry, Wasm.Function.toLocals]
  have hL0 : entry.get 0 = some (.i32 val) := by
    simp [entry, args, Wasm.Function.toLocals, Wasm.Function.numParams, hP]
  have hL0' (vs : List Wasm.Value) : ({ entry with values := vs } : Wasm.Locals).get 0 = some (.i32 val) := hL0
  have hRet : FirTalos.Correctness.FunctionBodyPost gFn args
      (fun st' vs => st' = b' ∧ vs = .i32 resWord :: tail) (.Return b' [.i32 resWord]) := by
    simp [FirTalos.Correctness.FunctionBodyPost, args, Wasm.Function.numParams, hP, hR]
  have hWrap : UInt32.ofNat ((UInt64.ofNat resWord.toNat).toNat % 2 ^ 32) = resWord := by
    apply UInt32.toNat_inj.mp
    rw [UInt32.toNat_ofNat', UInt64.toNat_ofNat_of_lt' (Nat.lt_trans resWord.toNat_lt (by decide))]
    have hLt := resWord.toNat_lt
    change (resWord.toNat % 4294967296) % 4294967296 = resWord.toNat
    omega
  unfold FirTalos.Concrete.ResidentFixedWidthNat.uint32ToNatProgram
  have hNotLt : ¬ (val < 2147483648) := by
    rw [UInt32.lt_iff_toNat_lt]; change ¬ (val.toNat < 2147483648); omega
  simp only [List.cons_append, List.nil_append, Wasm.wp_localGet_cons, hL0, hVals0,
    Wasm.wp_const_cons, Wasm.wp_ltU_cons, hNotLt, ↓reduceIte]
  apply Wasm.wp_iff_cons rfl
  simp only [ne_eq, not_true_eq_false, ↓reduceIte, Wasm.wp_localGet_cons, hL0', Wasm.wp_const_cons]
  refine wp_terminatesWith_call hMake ?_
  unfold FirTalos.Concrete.ResidentFixedWidthNat.typedReturnProgram
    FirTalos.Concrete.ResidentPrimitives.unsignedI32RoundTrip
  simp only [List.cons_append, List.nil_append, Wasm.wp_extendUI32_cons, Wasm.wp_wrapI64_cons,
    hWrap, Wasm.wp_ret_cons]
  exact hRet

/-- `USize.toNat` (`ResidentUSize.toNatFunction`) — immediate `< 2^31` and
allocating `≥ 2^31` (delegating to `makeNatural`). -/
theorem usizeToNat_low
    {sm : Fir.Wasm.Module} {n : Wasm.Module}
    {makeIdx fnIdx : Nat} {gFn : Wasm.Function}
    {b : Store Unit} {val : UInt32} {tail : List Wasm.Value}
    (adapted : FirTalos.function sm ResidentUSize.toNatFunction = .ok gFn)
    (makeCall : FirTalos.callIndex? sm (.declaration ResidentNumeric.makeNaturalName) = some makeIdx)
    (notImport : n.imports[fnIdx]? = none)
    (found : n.funcs[fnIdx - n.imports.length]? = some gFn)
    (hLow : val.toNat < 2147483648) :
    Wasm.TerminatesWith {} n fnIdx b (.i32 val :: tail)
      (fun st' vs =>
        st' = b ∧
        vs = .i32 (UInt32.ofNat (Word32.encodeImmediate val.toNat (by
          unfold maxImmediatePayload; omega)).value) :: tail) :=
  FirTalos.Concrete.ResidentUSizeToNat.terminatesWith_toNatFunctionImmediate_of_adapted
    hLow adapted makeCall notImport found

theorem usizeToNat_high_of_makeNatural
    {sm : Fir.Wasm.Module} {n : Wasm.Module}
    {makeIdx fnIdx : Nat} {gFn : Wasm.Function}
    {b b' : Store Unit} {val resWord : UInt32} {tail : List Wasm.Value}
    (adapted : FirTalos.function sm ResidentUSize.toNatFunction = .ok gFn)
    (makeCall : FirTalos.callIndex? sm (.declaration ResidentNumeric.makeNaturalName) = some makeIdx)
    (notImport : n.imports[fnIdx]? = none)
    (found : n.funcs[fnIdx - n.imports.length]? = some gFn)
    (hHigh : 2147483648 ≤ val.toNat)
    (hMake : Wasm.TerminatesWith {} n makeIdx b [.i32 0, .i32 val]
      (fun st' vs => st' = b' ∧ vs = [.i32 resWord])) :
    Wasm.TerminatesWith {} n fnIdx b (.i32 val :: tail)
      (fun st' vs => st' = b' ∧ vs = .i32 resWord :: tail) :=
  FirTalos.Concrete.ResidentUSizeToNat.terminatesWith_toNatFunctionChecked_of_adapted
    hHigh adapted makeCall notImport found hMake

/-- `UInt64.toNat` (`ResidentFloat.uint64ToNatFunction`) — splits `val : UInt64`
into `(val.toUInt32, (val >>> 32).toUInt32)`, calls `makeNatural`, and preserves
linear memory byte-for-byte across `retypeNatural` (scratch word `0`) whenever
`0 < b'.mem.pages`! -/
theorem uint64ToNat_of_makeNatural
    {sm : Fir.Wasm.Module} {n : Wasm.Module}
    {makeIdx fnIdx : Nat} {gFn : Wasm.Function}
    {b b' : Store Unit} {val : UInt64} {resWord : UInt32} {tail : List Wasm.Value}
    (adapted : FirTalos.function sm ResidentFloat.uint64ToNatFunction = .ok gFn)
    (makeCall : FirTalos.callIndex? sm (.declaration ResidentNumeric.makeNaturalName) = some makeIdx)
    (notImport : n.imports[fnIdx]? = none)
    (found : n.funcs[fnIdx - n.imports.length]? = some gFn)
    (hMake : Wasm.TerminatesWith {} n makeIdx b
      [.i32 (val >>> 32).toUInt32, .i32 val.toUInt32]
      (fun st' vs => st' = b' ∧ vs = [.i32 resWord]))
    (hPages : 0 < b'.mem.pages) :
    Wasm.TerminatesWith {} n fnIdx b (.i64 val :: tail)
      (fun st' vs => st' = b' ∧ vs = .i32 resWord :: tail) := by
  obtain ⟨paramsEq, localsEq, resultsEq⟩ :=
    FirTalos.Correctness.function_preserves_signature adapted
  have hProg : FirTalos.instructions sm ResidentFloat.uint64ToNatFunction []
      ResidentFloat.uint64ToNatFunction.body =
      .ok [.localGet 0, .wrapI64, .localSet 1,
        .localGet 0, .constI64 32, .shrUI64, .wrapI64, .localSet 2,
        .localGet 1, .localGet 2, .call makeIdx, .localSet 3,
        .const 0, .load32 0, .localSet 4,
        .const 0, .localGet 3, .store32 0,
        .const 0, .load32 0, .localSet 5,
        .const 0, .localGet 4, .store32 0,
        .localGet 5, .ret] := by
    simp [ResidentFloat.uint64ToNatFunction, retypeNatural, FirTalos.instructions,
      FirTalos.instruction, makeCall, FirTalos.findFVar?,
      Bind.bind, Except.bind, pure, Except.pure]
    rfl
  have hBody := adapted_body_eq adapted hProg
  have hP : gFn.params = [.i64] := by rw [paramsEq]; rfl
  have hL : gFn.locals = [.i32, .i32, .i32, .i32, .i32] := by rw [localsEq]; rfl
  have hR : gFn.results = [.i32] := by rw [resultsEq]; rfl
  apply FirTalos.Correctness.terminatesWith_of_wp_body_at notImport found
  rw [hBody]
  set args := .i64 val :: tail
  set entry := gFn.toLocals (args.take gFn.numParams).reverse
  have hVals0 : entry.values = [] := by simp [entry, Wasm.Function.toLocals]
  have hE0 : entry.get 0 = some (.i64 val) := by
    simp [entry, args, Wasm.Function.toLocals, Wasm.Function.numParams, hP]
  have hLen0 : entry.params.length + entry.locals.length = 6 := by
    simp [entry, args, Wasm.Function.toLocals, Wasm.Function.numParams, hP, hL]
  obtain ⟨e1, hSet1⟩ := FirTalos.Correctness.locals_set?_exists
    (locals := { entry with values := [.i32 val.toUInt32] }) (index := 1) (value := .i32 val.toUInt32)
    (by change 1 < entry.params.length + entry.locals.length; omega)
  have hUp1 := FirTalos.Correctness.localUpdate_of_set? hSet1
  have hLen1 := FirTalos.Correctness.locals_lengths_of_set? hSet1
  have hLen1' : e1.params.length + e1.locals.length = 6 := by
    have h1 := hLen1.1; have h2 := hLen1.2; dsimp only at h1 h2; omega
  have hE1_0 (vs : List Wasm.Value) : ({ e1 with values := vs } : Wasm.Locals).get 0 = some (.i64 val) := by
    change e1.get 0 = _; rw [hUp1.2 (by decide)]; exact hE0
  obtain ⟨e2, hSet2⟩ := FirTalos.Correctness.locals_set?_exists
    (locals := { e1 with values := [.i32 (val >>> 32).toUInt32] }) (index := 2)
    (value := .i32 (val >>> 32).toUInt32) (by change 2 < e1.params.length + e1.locals.length; omega)
  have hUp2 := FirTalos.Correctness.localUpdate_of_set? hSet2
  have hLen2 := FirTalos.Correctness.locals_lengths_of_set? hSet2
  have hLen2' : e2.params.length + e2.locals.length = 6 := by
    have h1 := hLen2.1; have h2 := hLen2.2; dsimp only at h1 h2; omega
  have hE2_1 (vs : List Wasm.Value) : ({ e2 with values := vs } : Wasm.Locals).get 1 = some (.i32 val.toUInt32) := by
    change e2.get 1 = _; rw [hUp2.2 (by decide)]; exact hUp1.1
  have hE2_2 (vs : List Wasm.Value) : ({ e2 with values := vs } : Wasm.Locals).get 2 = some (.i32 (val >>> 32).toUInt32) := hUp2.1
  obtain ⟨e3, hSet3⟩ := FirTalos.Correctness.locals_set?_exists
    (locals := { e2 with values := [.i32 resWord] }) (index := 3) (value := .i32 resWord)
    (by change 3 < e2.params.length + e2.locals.length; omega)
  have hUp3 := FirTalos.Correctness.localUpdate_of_set? hSet3
  have hLen3 := FirTalos.Correctness.locals_lengths_of_set? hSet3
  have hLen3' : e3.params.length + e3.locals.length = 6 := by
    have h1 := hLen3.1; have h2 := hLen3.2; dsimp only at h1 h2; omega
  set saved := b'.mem.read32 0
  obtain ⟨e4, hSet4⟩ := FirTalos.Correctness.locals_set?_exists
    (locals := { e3 with values := [.i32 saved] }) (index := 4) (value := .i32 saved)
    (by change 4 < e3.params.length + e3.locals.length; omega)
  have hUp4 := FirTalos.Correctness.localUpdate_of_set? hSet4
  have hLen4 := FirTalos.Correctness.locals_lengths_of_set? hSet4
  have hLen4' : e4.params.length + e4.locals.length = 6 := by
    have h1 := hLen4.1; have h2 := hLen4.2; dsimp only at h1 h2; omega
  have hE4_3 (vs : List Wasm.Value) : ({ e4 with values := vs } : Wasm.Locals).get 3 = some (.i32 resWord) := by
    change e4.get 3 = _; rw [hUp4.2 (by decide)]; exact hUp3.1
  have hReadAfter : (b'.mem.write32 0 resWord).read32 0 = resWord := by
    have hBV : ∀ (w : BitVec 32),
        (BitVec.setWidth 32 ((w &&& 255#32).setWidth 8)) |||
        ((BitVec.setWidth 32 (((w >>> 8) &&& 255#32).setWidth 8)) <<< 8) |||
        ((BitVec.setWidth 32 (((w >>> 16) &&& 255#32).setWidth 8)) <<< 16) |||
        ((BitVec.setWidth 32 (((w >>> 24) &&& 255#32).setWidth 8)) <<< 24) = w := by
      intro w
      apply BitVec.eq_of_getLsbD_eq
      intro i hi
      interval_cases i <;> simp
    apply UInt32.toBitVec_inj.mp
    simp only [Wasm.Mem.read32, Wasm.Mem.write32, UInt32.toNat_zero, ↓reduceIte,
      show (1 : Nat) ≠ 0 by decide, show (2 : Nat) ≠ 0 by decide, show (2 : Nat) ≠ 1 by decide,
      show (3 : Nat) ≠ 0 by decide, show (3 : Nat) ≠ 1 by decide, show (3 : Nat) ≠ 2 by decide,
      UInt32.toBitVec_or, UInt32.toBitVec_shiftLeft, UInt8.toBitVec_toUInt32,
      UInt32.toBitVec_toUInt8, UInt32.toBitVec_and, UInt32.toBitVec_shiftRight]
    exact hBV resWord.toBitVec
  obtain ⟨e5, hSet5⟩ := FirTalos.Correctness.locals_set?_exists
    (locals := { e4 with values := [.i32 resWord] }) (index := 5) (value := .i32 resWord)
    (by change 5 < e4.params.length + e4.locals.length; omega)
  have hUp5 := FirTalos.Correctness.localUpdate_of_set? hSet5
  have hE5_4 (vs : List Wasm.Value) : ({ e5 with values := vs } : Wasm.Locals).get 4 = some (.i32 saved) := by
    change e5.get 4 = _; rw [hUp5.2 (by decide)]; exact hUp4.1
  have hE5_5 (vs : List Wasm.Value) : ({ e5 with values := vs } : Wasm.Locals).get 5 = some (.i32 resWord) := hUp5.1
  have hRestore : (b'.mem.write32 0 resWord).write32 0 saved = b'.mem := by
    have hBV0 : ∀ (a0 a1 a2 a3 : BitVec 8),
        ((((BitVec.setWidth 32 a0) ||| ((BitVec.setWidth 32 a1) <<< 8) |||
         ((BitVec.setWidth 32 a2) <<< 16) ||| ((BitVec.setWidth 32 a3) <<< 24)) &&& 255#32).setWidth 8) = a0 := by
      intro a0 a1 a2 a3; apply BitVec.eq_of_getLsbD_eq; intro i hi
      interval_cases i <;> simp
    have hBV1 : ∀ (a0 a1 a2 a3 : BitVec 8),
        (((((BitVec.setWidth 32 a0) ||| ((BitVec.setWidth 32 a1) <<< 8) |||
          ((BitVec.setWidth 32 a2) <<< 16) ||| ((BitVec.setWidth 32 a3) <<< 24)) >>> 8) &&& 255#32).setWidth 8) = a1 := by
      intro a0 a1 a2 a3; apply BitVec.eq_of_getLsbD_eq; intro i hi
      interval_cases i <;> simp
    have hBV2 : ∀ (a0 a1 a2 a3 : BitVec 8),
        (((((BitVec.setWidth 32 a0) ||| ((BitVec.setWidth 32 a1) <<< 8) |||
          ((BitVec.setWidth 32 a2) <<< 16) ||| ((BitVec.setWidth 32 a3) <<< 24)) >>> 16) &&& 255#32).setWidth 8) = a2 := by
      intro a0 a1 a2 a3; apply BitVec.eq_of_getLsbD_eq; intro i hi
      interval_cases i <;> simp
    have hBV3 : ∀ (a0 a1 a2 a3 : BitVec 8),
        (((((BitVec.setWidth 32 a0) ||| ((BitVec.setWidth 32 a1) <<< 8) |||
          ((BitVec.setWidth 32 a2) <<< 16) ||| ((BitVec.setWidth 32 a3) <<< 24)) >>> 24) &&& 255#32).setWidth 8) = a3 := by
      intro a0 a1 a2 a3; apply BitVec.eq_of_getLsbD_eq; intro i hi
      interval_cases i <;> simp
    cases hMem : b'.mem with | mk pg bs =>
    simp only [Wasm.Mem.write32, Wasm.Mem.mk.injEq, true_and]
    funext idx
    by_cases h0 : idx = 0
    · subst h0
      simp only [UInt32.toNat_zero, ↓reduceIte, saved, hMem, Wasm.Mem.read32]
      apply UInt8.toBitVec_inj.mp
      simp only [UInt32.toBitVec_toUInt8, UInt32.toBitVec_and, UInt32.toBitVec_or,
        UInt32.toBitVec_shiftLeft, UInt8.toBitVec_toUInt32]
      exact hBV0 (bs 0).toBitVec (bs 1).toBitVec (bs 2).toBitVec (bs 3).toBitVec
    · by_cases h1 : idx = 1
      · subst h1
        simp only [UInt32.toNat_zero, show (1 : Nat) ≠ 0 by decide, ↓reduceIte, saved, hMem, Wasm.Mem.read32]
        apply UInt8.toBitVec_inj.mp
        simp only [UInt32.toBitVec_toUInt8, UInt32.toBitVec_and, UInt32.toBitVec_shiftRight,
          UInt32.toBitVec_or, UInt32.toBitVec_shiftLeft, UInt8.toBitVec_toUInt32]
        exact hBV1 (bs 0).toBitVec (bs 1).toBitVec (bs 2).toBitVec (bs 3).toBitVec
      · by_cases h2 : idx = 2
        · subst h2
          simp only [UInt32.toNat_zero, show (2 : Nat) ≠ 0 by decide, show (2 : Nat) ≠ 1 by decide,
            ↓reduceIte, saved, hMem, Wasm.Mem.read32]
          apply UInt8.toBitVec_inj.mp
          simp only [UInt32.toBitVec_toUInt8, UInt32.toBitVec_and, UInt32.toBitVec_shiftRight,
            UInt32.toBitVec_or, UInt32.toBitVec_shiftLeft, UInt8.toBitVec_toUInt32]
          exact hBV2 (bs 0).toBitVec (bs 1).toBitVec (bs 2).toBitVec (bs 3).toBitVec
        · by_cases h3 : idx = 3
          · subst h3
            simp only [UInt32.toNat_zero, show (3 : Nat) ≠ 0 by decide, show (3 : Nat) ≠ 1 by decide,
              show (3 : Nat) ≠ 2 by decide, ↓reduceIte, saved, hMem, Wasm.Mem.read32]
            apply UInt8.toBitVec_inj.mp
            simp only [UInt32.toBitVec_toUInt8, UInt32.toBitVec_and, UInt32.toBitVec_shiftRight,
              UInt32.toBitVec_or, UInt32.toBitVec_shiftLeft, UInt8.toBitVec_toUInt32]
            exact hBV3 (bs 0).toBitVec (bs 1).toBitVec (bs 2).toBitVec (bs 3).toBitVec
          · simp [h0, h1, h2, h3]
  have hZeroOk : ¬ ((0 : UInt32).toNat + (0 : UInt32).toNat + 4 > b'.mem.pages * 65536) := by
    simp; omega
  have hZeroOk2 : ¬ ((0 : UInt32).toNat + (0 : UInt32).toNat + 4 > (b'.mem.write32 0 resWord).pages * 65536) := by
    simp; omega
  have hSet4' : ({ e3 with values := [.i32 (b'.mem.read32 0)] } : Wasm.Locals).set? 4 (.i32 (b'.mem.read32 0)) = some e4 :=
    hSet4
  have hWrap64 (x : UInt64) : UInt32.ofNat (x.toNat % 2 ^ 32) = x.toUInt32 := by
    apply UInt32.toNat_inj.mp
    rw [UInt32.toNat_ofNat', UInt64.toNat_toUInt32]
    change (x.toNat % 4294967296) % 4294967296 = x.toNat % 4294967296; omega
  simp only [List.cons_append, List.nil_append, Wasm.wp_localGet_cons, hE0, hVals0,
    Wasm.wp_wrapI64_cons, hWrap64, Wasm.wp_localSet_cons, hSet1, hE1_0,
    Wasm.wp_constI64_cons, Wasm.wp_shrUI64_cons, show (32 % 64 : UInt64) = 32 by decide,
    hSet2, hE2_1, hE2_2]
  refine wp_terminatesWith_call hMake ?_
  simp only [Wasm.wp_localSet_cons, hSet3, Wasm.wp_const_cons, Wasm.wp_load32_cons,
    hZeroOk, ↓reduceIte, UInt32.add_zero, hSet4', Wasm.wp_localGet_cons, hE4_3,
    Wasm.wp_store32_cons, hZeroOk2, hReadAfter, hSet5, hE5_4, hE5_5, hRestore, Wasm.wp_ret_cons]
  have hStoreEq : ({ b' with mem := b'.mem } : Store Unit) = b' := rfl
  rw [hStoreEq]
  simp [FirTalos.Correctness.FunctionBodyPost, args, Wasm.Function.numParams, hP, hR]

/-! ## 5. Exact-size Wasm refinement for `USize.repr` (`ResidentString.usizeReprFunction`) -/

/-- Exact number of base-10 ASCII digits of `n : Nat` (`1` for `n < 10`,
`1 + decimalDigitCount (n / 10)` otherwise). -/
def decimalDigitCount (n : Nat) : Nat :=
  if n < 10 then 1 else 1 + decimalDigitCount (n / 10)
termination_by n

theorem decimalDigitCount_pos (n : Nat) : 1 ≤ decimalDigitCount n := by
  unfold decimalDigitCount; split <;> omega

theorem decimalDigitCount_lt_ten {n : Nat} (h : n < 10) : decimalDigitCount n = 1 := by
  unfold decimalDigitCount; simp [h]

theorem decimalDigitCount_ge_ten {n : Nat} (h : 10 ≤ n) :
    decimalDigitCount n = 1 + decimalDigitCount (n / 10) := by
  conv => lhs; unfold decimalDigitCount
  simp [show ¬ (n < 10) by omega]

theorem decimalDigitCount_le_pow {k n : Nat} (hk : 1 ≤ k) (hn : n < 10 ^ k) :
    decimalDigitCount n ≤ k := by
  induction k generalizing n with
  | zero => omega
  | succ k ih =>
    by_cases h10 : n < 10
    · rw [decimalDigitCount_lt_ten h10]; omega
    · rw [decimalDigitCount_ge_ten (by omega)]
      have hDiv : n / 10 < 10 ^ k := by rw [Nat.pow_succ] at hn; omega
      cases k with
      | zero => simp at hDiv; omega
      | succ k' =>
        have := ih (by omega) hDiv
        omega

theorem decimalDigitCount_le_10 {n : Nat} (h : n < UInt32.size) :
    decimalDigitCount n ≤ 10 :=
  decimalDigitCount_le_pow (k := 10) (by decide) (Nat.lt_trans h (by decide))

theorem decimalDigitCount_le_8_iff {n : Nat} :
    decimalDigitCount n ≤ 8 ↔ n < 100000000 := by
  constructor
  · intro h
    by_contra hGe
    have hGe' : 100000000 ≤ n := by omega
    have hStep : ∀ k m, 10 ^ k ≤ m → k + 1 ≤ decimalDigitCount m := by
      intro k
      induction k with
      | zero => intro m _; exact decimalDigitCount_pos m
      | succ k ih =>
        intro m hm
        have hm10 : 10 ≤ m := by
          have : 10 ≤ 10 ^ (k + 1) := by
            rw [Nat.pow_succ]; have := Nat.one_le_pow k 10 (by decide); omega
          omega
        rw [decimalDigitCount_ge_ten hm10]
        have hDiv : 10 ^ k ≤ m / 10 := by rw [Nat.pow_succ] at hm; omega
        have := ih (m / 10) hDiv
        omega
    have := hStep 8 n (by simpa using hGe')
    omega
  · intro h
    exact decimalDigitCount_le_pow (k := 8) (by decide) (by simpa using h)

/-- Canonical MSB-first ASCII decimal characters for `n : Nat`. -/
def decimalChars (n : Nat) : List Char :=
  if n < 10 then [Nat.digitChar n]
  else decimalChars (n / 10) ++ [Nat.digitChar (n % 10)]
termination_by n

/-- Canonical MSB-first ASCII decimal bytes for `n : Nat`. -/
def decimalBytes (n : Nat) : List UInt8 :=
  if n < 10 then [UInt8.ofNat (n + 48)]
  else decimalBytes (n / 10) ++ [UInt8.ofNat (n % 10 + 48)]
termination_by n

theorem decimalBytes_length (n : Nat) : (decimalBytes n).length = decimalDigitCount n := by
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    by_cases h10 : n < 10
    · unfold decimalBytes decimalDigitCount; simp [h10]
    · conv => lhs; unfold decimalBytes
      conv => rhs; unfold decimalDigitCount
      simp only [h10, ↓reduceIte, List.length_append, List.length_singleton]
      rw [ih (n / 10) (by omega), Nat.add_comm]

private theorem utf8EncodeChar_digitChar {d : Nat} (hd : d < 10) :
    String.utf8EncodeChar (Nat.digitChar d) = [UInt8.ofNat (d + 48)] := by
  interval_cases d <;> decide

private theorem toDigitsCore_eq_decimalChars (fuel m : Nat) (acc : List Char) (h : m < fuel) :
    Nat.toDigitsCore 10 fuel m acc = decimalChars m ++ acc := by
  induction fuel generalizing m acc with
  | zero => omega
  | succ f ih =>
    rw [Nat.toDigitsCore]
    dsimp only
    by_cases h10 : m < 10
    · have hDiv : m / 10 = 0 := by omega
      have hMod : m % 10 = m := Nat.mod_eq_of_lt h10
      simp only [hDiv, ↓reduceIte, hMod]
      conv => rhs; unfold decimalChars
      simp [h10]
    · have hDivNe : ¬ (m / 10 = 0) := by omega
      simp only [hDivNe, ↓reduceIte]
      rw [ih (m / 10) (Nat.digitChar (m % 10) :: acc) (by omega)]
      conv => rhs; unfold decimalChars
      simp [h10, List.append_assoc]

private theorem decimalChars_flatMap_utf8 (n : Nat) :
    (decimalChars n).flatMap String.utf8EncodeChar = decimalBytes n := by
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    by_cases h10 : n < 10
    · unfold decimalChars decimalBytes
      simp [h10, utf8EncodeChar_digitChar h10]
    · conv => lhs; unfold decimalChars
      conv => rhs; unfold decimalBytes
      simp only [h10, ↓reduceIte, List.flatMap_append, List.flatMap_cons, List.flatMap_nil,
        List.append_nil]
      rw [ih (n / 10) (by omega), utf8EncodeChar_digitChar (Nat.mod_lt n (by decide))]

theorem decimalBytes_eq_stringUtf8Bytes (n : Nat) :
    decimalBytes n = stringUtf8Bytes n.repr := by
  have hBytes : stringUtf8Bytes n.repr = (Nat.toDigits 10 n).flatMap String.utf8EncodeChar := by
    change (String.ofList (Nat.toDigits 10 n)).toUTF8.data.toList = _
    simp only [String.toUTF8, String.toByteArray_ofList, List.utf8Encode]
  have hDigits : Nat.toDigits 10 n = decimalChars n := by
    unfold Nat.toDigits
    have h := toDigitsCore_eq_decimalChars (n + 1) n [] (Nat.lt_succ_self n)
    simpa using h
  rw [hBytes, hDigits, decimalChars_flatMap_utf8]

theorem stringUtf8Bytes_natRepr_length (n : Nat) :
    (stringUtf8Bytes n.repr).length = decimalDigitCount n := by
  rw [← decimalBytes_eq_stringUtf8Bytes, decimalBytes_length]

/-- Exact allocation byte size for every 32-bit `USize` (`40` bytes for
`0..99999999`, `48` bytes for `100000000..4294967295`), matching `Concrete.allocateString`. -/
theorem usizeRepr_exact_allocation_bytes (x : BitVec 32) :
    align8 (headerBytes + (stringUtf8Bytes x.toNat.repr).length) =
      if x.toNat < 100000000 then 40 else 48 := by
  rw [stringUtf8Bytes_natRepr_length]
  have hPos := decimalDigitCount_pos x.toNat
  have hLe10 := decimalDigitCount_le_10 x.isLt
  by_cases h : x.toNat < 100000000
  · have hLe8 := decimalDigitCount_le_8_iff.mpr h
    simp only [h, ↓reduceIte, align8, headerBytes]
    omega
  · have hGt8 : ¬ (decimalDigitCount x.toNat ≤ 8) := fun hLe => h (decimalDigitCount_le_8_iff.mp hLe)
    simp only [h, ↓reduceIte, align8, headerBytes]
    omega

/-- Backward decimal write matching pass 2 of `ResidentString.usizeReprFunction`:
writes `k` least-significant base-10 digits of `r` at offsets `k - 1, ..., 0`. -/
def writeDecimalBack (mem : Wasm.Mem) (addr : UInt32) : Nat → Nat → Wasm.Mem
  | 0, _ => mem
  | k + 1, r =>
    let m1 := mem.write8 (addr + UInt32.ofNat k + UInt32.ofNat headerBytes)
      (UInt8.ofNat (r % 10 + 48))
    writeDecimalBack m1 addr k (r / 10)

@[simp] theorem writeDecimalBack_pages (mem : Wasm.Mem) (addr : UInt32) (k r : Nat) :
    (writeDecimalBack mem addr k r).pages = mem.pages := by
  induction k generalizing mem r with
  | zero => rfl
  | succ k ih => exact ih ..

private theorem u32_add_two_toNat {a : UInt32} {b c : Nat}
    (h : a.toNat + b + c < UInt32.size) :
    (a + UInt32.ofNat b + UInt32.ofNat c).toNat = a.toNat + b + c := by
  have hU : UInt32.size = 4294967296 := rfl
  have h1 : (a + UInt32.ofNat b).toNat = a.toNat + b := by
    rw [UInt32.toNat_add, UInt32.toNat_ofNat_of_lt' (by omega), Nat.mod_eq_of_lt (by omega)]
  rw [UInt32.toNat_add, h1, UInt32.toNat_ofNat_of_lt' (by omega), Nat.mod_eq_of_lt (by omega)]

private theorem writeBytesWasm_append (mem : Wasm.Mem) (addr : UInt32) (startIdx : Nat)
    (xs ys : List UInt8) :
    writeBytesWasm mem addr startIdx (xs ++ ys) =
      writeBytesWasm (writeBytesWasm mem addr startIdx xs)
        addr (startIdx + xs.length) ys := by
  induction xs generalizing mem startIdx with
  | nil => simp [writeBytesWasm]
  | cons b bs ih =>
    simp only [List.cons_append, writeBytesWasm, List.length_cons]
    rw [ih _ (startIdx + 1)]
    congr 1; omega

private theorem writeBytesWasm_comm_write8 (mem : Wasm.Mem) {addr : UInt32} {startIdx : Nat}
    {xs : List UInt8} {pos : UInt32} {byte : UInt8}
    (hFit : addr.toNat + headerBytes + startIdx + xs.length ≤ UInt32.size)
    (hDisj : pos.toNat < addr.toNat + headerBytes + startIdx ∨
      addr.toNat + headerBytes + startIdx + xs.length ≤ pos.toNat) :
    writeBytesWasm (mem.write8 pos byte) addr startIdx xs =
      (writeBytesWasm mem addr startIdx xs).write8 pos byte := by
  induction xs generalizing mem startIdx with
  | nil => rfl
  | cons b bs ih =>
    simp only [List.length_cons] at hFit hDisj
    simp only [writeBytesWasm]
    have hU : UInt32.size = 4294967296 := rfl
    have hOff : (addr + UInt32.ofNat (headerBytes + startIdx)).toNat =
        addr.toNat + headerBytes + startIdx := by
      rw [UInt32.toNat_add, UInt32.toNat_ofNat_of_lt' (by omega), Nat.mod_eq_of_lt (by omega)]
      omega
    have hSwap : (mem.write8 pos byte).write8 (addr + UInt32.ofNat (headerBytes + startIdx)) b =
        (mem.write8 (addr + UInt32.ofNat (headerBytes + startIdx)) b).write8 pos byte := by
      cases mem with
      | mk pages bytes =>
        simp only [Wasm.Mem.write8, Wasm.Mem.mk.injEq, true_and]
        funext x
        by_cases h1 : x = pos.toNat
        · subst h1
          have h2 : pos.toNat ≠ (addr + UInt32.ofNat (headerBytes + startIdx)).toNat := by omega
          simp only [ite_eq_right h2]
        · by_cases h2 : x = (addr + UInt32.ofNat (headerBytes + startIdx)).toNat
          · subst h2
            simp only [ite_eq_right h1]
          · simp only [ite_eq_right h1, ite_eq_right h2]
    rw [hSwap]
    exact ih _ (by omega) (by omega)

theorem writeDecimalBack_eq_writeBytesWasm (mem : Wasm.Mem) {addr : UInt32} {r : Nat}
    (hFit : addr.toNat + headerBytes + decimalDigitCount r ≤ UInt32.size) :
    writeDecimalBack mem addr (decimalDigitCount r) r =
      writeBytesWasm mem addr 0 (decimalBytes r) := by
  have hU : UInt32.size = 4294967296 := rfl
  induction r using Nat.strong_induction_on generalizing mem with
  | _ r ih =>
    by_cases h10 : r < 10
    · rw [decimalDigitCount_lt_ten h10]
      unfold writeDecimalBack decimalBytes
      simp only [h10, ↓reduceIte, Nat.mod_eq_of_lt h10, writeBytesWasm, writeDecimalBack]
      congr 1
      simp
    · have hGe10 : 10 ≤ r := by omega
      have hCount := decimalDigitCount_ge_ten hGe10
      rw [hCount] at hFit ⊢
      have hCountEq : 1 + decimalDigitCount (r / 10) = decimalDigitCount (r / 10) + 1 := by omega
      rw [hCountEq, writeDecimalBack]
      dsimp only
      have hPosEq : addr + UInt32.ofNat (decimalDigitCount (r / 10)) + UInt32.ofNat headerBytes =
          addr + UInt32.ofNat (headerBytes + decimalDigitCount (r / 10)) := by
        apply UInt32.toNat_inj.mp
        rw [u32_add_two_toNat (by omega), UInt32.toNat_add,
          UInt32.toNat_ofNat_of_lt' (by omega), Nat.mod_eq_of_lt (by omega)]
        omega
      rw [hPosEq]
      have hSub := ih (r / 10) (by omega)
        (mem.write8 (addr + UInt32.ofNat (headerBytes + decimalDigitCount (r / 10)))
          (UInt8.ofNat (r % 10 + 48))) (by omega)
      rw [hSub]
      conv => rhs; unfold decimalBytes
      simp only [h10, ↓reduceIte]
      rw [writeBytesWasm_append, Nat.zero_add, decimalBytes_length]
      simp only [writeBytesWasm]
      rw [writeBytesWasm_comm_write8 mem (by rw [decimalBytes_length]; omega)
        (Or.inr (by
          rw [decimalBytes_length, UInt32.toNat_add,
            UInt32.toNat_ofNat_of_lt' (by omega), Nat.mod_eq_of_lt (by omega)]
          omega))]

/-- Exact payload-zeroing + header + backward decimal write equality with
`LinkerLiteral.writeStringBytesWasm` for every 32-bit `USize`. -/
theorem usizeRepr_mem_eq_writeStringBytesWasm (mem : Wasm.Mem) {addr : UInt32} (x : UInt32)
    (hFit : addr.toNat + align8 (headerBytes + (stringUtf8Bytes x.toNat.repr).length) ≤ UInt32.size) :
    let len := decimalDigitCount x.toNat
    let allocBytes := align8 (headerBytes + len)
    let mHdr := writeHeader32 mem addr
      ObjectKind.string.code stringUtf8Marker (UInt32.ofNat len) (UInt32.ofNat allocBytes)
    let mZero0 := (mHdr.write32 (addr + UInt32.ofNat headerBytes) 0).write32
      (addr + UInt32.ofNat (headerBytes + 4)) 0
    let mZero := if 8 < len then
        (mZero0.write32 (addr + UInt32.ofNat (headerBytes + 8)) 0).write32
          (addr + UInt32.ofNat (headerBytes + 12)) 0
      else mZero0
    writeDecimalBack mZero addr len x.toNat =
      writeStringBytesWasm mem addr x.toNat.repr := by
  intro len allocBytes mHdr mZero0 mZero
  have hLenEq : (stringUtf8Bytes x.toNat.repr).length = len := stringUtf8Bytes_natRepr_length x.toNat
  have hPos : 1 ≤ len := decimalDigitCount_pos x.toNat
  have hLe10 : len ≤ 10 := decimalDigitCount_le_10 x.toBitVec.isLt
  have hB : headerBytes = 32 := rfl
  have hU : UInt32.size = 4294967296 := rfl
  have hAllocEq : allocBytes = if 8 < len then 48 else 40 := by
    simp only [allocBytes, align8, hB]
    split <;> omega
  have hFitA : addr.toNat + allocBytes ≤ UInt32.size := by
    show addr.toNat + align8 (headerBytes + len) ≤ UInt32.size
    rw [← hLenEq]; exact hFit
  have hFitLen : addr.toNat + headerBytes + len ≤ UInt32.size := by
    have : headerBytes + len ≤ allocBytes := by simp only [allocBytes, align8]; omega
    omega
  rw [writeDecimalBack_eq_writeBytesWasm mZero hFitLen, decimalBytes_eq_stringUtf8Bytes]
  unfold writeStringBytesWasm
  dsimp only
  suffices hZeroEq : mZero =
      writeHeader32
        (zeroMemWords mem addr
          (align8 (headerBytes + (stringUtf8Bytes x.toNat.repr).length) / 4))
        addr ObjectKind.string.code stringUtf8Marker
        (UInt32.ofNat (stringUtf8Bytes x.toNat.repr).length)
        (UInt32.ofNat (align8 (headerBytes + (stringUtf8Bytes x.toNat.repr).length))) by
    rw [hZeroEq]
  have hPagesL : mZero.pages = mem.pages := by
    dsimp only [mZero, mZero0, mHdr]
    split <;> simp [writeHeader32_pages, Wasm.Mem.write32]
  have hPagesR : (writeHeader32
      (zeroMemWords mem addr
        (align8 (headerBytes + (stringUtf8Bytes x.toNat.repr).length) / 4))
      addr ObjectKind.string.code stringUtf8Marker
      (UInt32.ofNat (stringUtf8Bytes x.toNat.repr).length)
      (UInt32.ofNat (align8 (headerBytes + (stringUtf8Bytes x.toNat.repr).length)))).pages = mem.pages := by
    simp [writeHeader32_pages, zeroMemWords_pages]
  have hDiv4 : 4 * (allocBytes / 4) = allocBytes := by
    rw [hAllocEq]; split <;> decide
  have hWrite32Zero : ∀ (m : Wasm.Mem) (p : UInt32) (y : Nat),
      p.toNat ≤ y → y < p.toNat + 4 → (m.write32 p 0).bytes y = 0 := by
    intro m p y hLo hHi
    have hD : y - p.toNat = 0 ∨ y - p.toNat = 1 ∨ y - p.toNat = 2 ∨ y - p.toNat = 3 := by omega
    rcases hD with hd | hd | hd | hd <;>
    · have hy : y = p.toNat + (y - p.toNat) := by omega
      rw [hy, hd]
      simp [Wasm.Mem.write32]
  have hWrite32Out : ∀ (m : Wasm.Mem) (p : UInt32) (v : UInt32) (y : Nat),
      (y < p.toNat ∨ p.toNat + 4 ≤ y) → (m.write32 p v).bytes y = m.bytes y :=
    fun _ _ _ _ h => mem_write32_byte_outside h
  have hAddrOff : ∀ off : Nat, off < allocBytes →
      (addr + UInt32.ofNat off).toNat = addr.toNat + off := fun off ho => by
    rw [UInt32.toNat_add, UInt32.toNat_ofNat_of_lt' (by omega), Nat.mod_eq_of_lt (by omega)]
  have hBytesEq : mZero.bytes =
      (writeHeader32
        (zeroMemWords mem addr
          (align8 (headerBytes + (stringUtf8Bytes x.toNat.repr).length) / 4))
        addr ObjectKind.string.code stringUtf8Marker
        (UInt32.ofNat (stringUtf8Bytes x.toNat.repr).length)
        (UInt32.ofNat (align8 (headerBytes + (stringUtf8Bytes x.toNat.repr).length)))).bytes := by
    funext y
    rw [hLenEq]
    change mZero.bytes y =
      (writeHeader32
        (zeroMemWords mem addr (allocBytes / 4))
        addr ObjectKind.string.code stringUtf8Marker
        (UInt32.ofNat len) (UInt32.ofNat allocBytes)).bytes y
    by_cases hOut : y < addr.toNat ∨ addr.toNat + allocBytes ≤ y
    · have hOutHdr : y < addr.toNat ∨ addr.toNat + headerBytes ≤ y := by
        rw [hAllocEq] at hOut; rw [hB]; split at hOut <;> omega
      have hR : (writeHeader32
          (zeroMemWords mem addr (allocBytes / 4))
          addr ObjectKind.string.code stringUtf8Marker
          (UInt32.ofNat len) (UInt32.ofNat allocBytes)).bytes y = mem.bytes y := by
        rw [writeHeader32_outside _ (by omega) hOutHdr,
          zeroMemWords_outside _ (by rw [hDiv4]; exact hFitA) (by rw [hDiv4]; exact hOut)]
      rw [hR]
      have hHdrOut : mHdr.bytes y = mem.bytes y :=
        writeHeader32_outside mem (by omega) hOutHdr
      dsimp only [mZero, mZero0]
      split
      · rename_i hGt8
        rw [hAllocEq, ite_eq_left hGt8] at hOut
        rw [hWrite32Out _ _ _ _ (by rw [hAddrOff (headerBytes + 12) (by rw [hAllocEq, ite_eq_left hGt8, hB]; decide)]; rw [hB]; omega),
            hWrite32Out _ _ _ _ (by rw [hAddrOff (headerBytes + 8) (by rw [hAllocEq, ite_eq_left hGt8, hB]; decide)]; rw [hB]; omega),
            hWrite32Out _ _ _ _ (by rw [hAddrOff (headerBytes + 4) (by rw [hAllocEq, ite_eq_left hGt8, hB]; decide)]; rw [hB]; omega),
            hWrite32Out _ _ _ _ (by rw [hAddrOff headerBytes (by rw [hAllocEq, ite_eq_left hGt8, hB]; decide)]; rw [hB]; omega),
            hHdrOut]
      · rename_i hLe8
        rw [hAllocEq, ite_eq_right hLe8] at hOut
        rw [hWrite32Out _ _ _ _ (by rw [hAddrOff (headerBytes + 4) (by rw [hAllocEq, ite_eq_right hLe8, hB]; decide)]; rw [hB]; omega),
            hWrite32Out _ _ _ _ (by rw [hAddrOff headerBytes (by rw [hAllocEq, ite_eq_right hLe8, hB]; decide)]; rw [hB]; omega),
            hHdrOut]
    · push Not at hOut
      by_cases hInHdr : y < addr.toNat + headerBytes
      · have hOff : y = addr.toNat + (y - addr.toNat) := by omega
        have hEqHdr : mHdr.bytes y =
            (writeHeader32
              (zeroMemWords mem addr (allocBytes / 4))
              addr ObjectKind.string.code stringUtf8Marker
              (UInt32.ofNat len) (UInt32.ofNat allocBytes)).bytes y := by
          rw [hOff]
          exact writeHeader32_rel_eq _ _ addr addr _ _ _ _
            (y - addr.toNat) (by omega) (by omega) (by omega)
        rw [← hEqHdr]
        dsimp only [mZero, mZero0]
        split
        · rename_i hGt8
          rw [hWrite32Out _ _ _ _ (by rw [hAddrOff (headerBytes + 12) (by rw [hAllocEq, ite_eq_left hGt8, hB]; decide)]; rw [hB] at hInHdr ⊢; omega),
              hWrite32Out _ _ _ _ (by rw [hAddrOff (headerBytes + 8) (by rw [hAllocEq, ite_eq_left hGt8, hB]; decide)]; rw [hB] at hInHdr ⊢; omega),
              hWrite32Out _ _ _ _ (by rw [hAddrOff (headerBytes + 4) (by rw [hAllocEq, ite_eq_left hGt8, hB]; decide)]; rw [hB] at hInHdr ⊢; omega),
              hWrite32Out _ _ _ _ (by rw [hAddrOff headerBytes (by rw [hAllocEq, ite_eq_left hGt8, hB]; decide)]; rw [hB] at hInHdr ⊢; omega)]
        · rename_i hLe8
          rw [hWrite32Out _ _ _ _ (by rw [hAddrOff (headerBytes + 4) (by rw [hAllocEq, ite_eq_right hLe8, hB]; decide)]; rw [hB] at hInHdr ⊢; omega),
              hWrite32Out _ _ _ _ (by rw [hAddrOff headerBytes (by rw [hAllocEq, ite_eq_right hLe8, hB]; decide)]; rw [hB] at hInHdr ⊢; omega)]
      · have hR : (writeHeader32
            (zeroMemWords mem addr (allocBytes / 4))
            addr ObjectKind.string.code stringUtf8Marker
            (UInt32.ofNat len) (UInt32.ofNat allocBytes)).bytes y = 0 := by
          rw [writeHeader32_outside _ (by omega) (Or.inr (by omega))]
          exact zeroMemWords_inside mem (by rw [hDiv4]; exact hFitA) hOut.1 (by rw [hDiv4]; exact hOut.2)
        rw [hR]
        dsimp only [mZero, mZero0]
        split
        · rename_i hGt8
          rw [hAllocEq, ite_eq_left hGt8] at hOut
          by_cases h12 : addr.toNat + (headerBytes + 12) ≤ y
          · exact hWrite32Zero _ _ y (by rw [hAddrOff (headerBytes + 12) (by rw [hAllocEq, ite_eq_left hGt8, hB]; decide)]; omega)
              (by rw [hAddrOff (headerBytes + 12) (by rw [hAllocEq, ite_eq_left hGt8, hB]; decide)]; rw [hB] at *; omega)
          · rw [hWrite32Out _ _ _ _ (Or.inl (by rw [hAddrOff (headerBytes + 12) (by rw [hAllocEq, ite_eq_left hGt8, hB]; decide)]; omega))]
            by_cases h8 : addr.toNat + (headerBytes + 8) ≤ y
            · exact hWrite32Zero _ _ y (by rw [hAddrOff (headerBytes + 8) (by rw [hAllocEq, ite_eq_left hGt8, hB]; decide)]; omega)
                (by rw [hAddrOff (headerBytes + 8) (by rw [hAllocEq, ite_eq_left hGt8, hB]; decide)]; omega)
            · rw [hWrite32Out _ _ _ _ (Or.inl (by rw [hAddrOff (headerBytes + 8) (by rw [hAllocEq, ite_eq_left hGt8, hB]; decide)]; omega))]
              by_cases h4 : addr.toNat + (headerBytes + 4) ≤ y
              · exact hWrite32Zero _ _ y (by rw [hAddrOff (headerBytes + 4) (by rw [hAllocEq, ite_eq_left hGt8, hB]; decide)]; omega)
                  (by rw [hAddrOff (headerBytes + 4) (by rw [hAllocEq, ite_eq_left hGt8, hB]; decide)]; omega)
              · rw [hWrite32Out _ _ _ _ (Or.inl (by rw [hAddrOff (headerBytes + 4) (by rw [hAllocEq, ite_eq_left hGt8, hB]; decide)]; omega))]
                exact hWrite32Zero _ _ y (by rw [hAddrOff headerBytes (by rw [hAllocEq, ite_eq_left hGt8, hB]; decide)]; omega)
                  (by rw [hAddrOff headerBytes (by rw [hAllocEq, ite_eq_left hGt8, hB]; decide)]; omega)
        · rename_i hLe8
          rw [hAllocEq, ite_eq_right hLe8] at hOut
          by_cases h4 : addr.toNat + (headerBytes + 4) ≤ y
          · exact hWrite32Zero _ _ y (by rw [hAddrOff (headerBytes + 4) (by rw [hAllocEq, ite_eq_right hLe8, hB]; decide)]; omega)
              (by rw [hAddrOff (headerBytes + 4) (by rw [hAllocEq, ite_eq_right hLe8, hB]; decide)]; rw [hB] at *; omega)
          · rw [hWrite32Out _ _ _ _ (Or.inl (by rw [hAddrOff (headerBytes + 4) (by rw [hAllocEq, ite_eq_right hLe8, hB]; decide)]; omega))]
            exact hWrite32Zero _ _ y (by rw [hAddrOff headerBytes (by rw [hAllocEq, ite_eq_right hLe8, hB]; decide)]; omega)
              (by rw [hAddrOff headerBytes (by rw [hAllocEq, ite_eq_right hLe8, hB]; decide)]; omega)
  cases hM1 : mZero with
  | mk p1 b1 =>
    cases hM2 : writeHeader32
        (zeroMemWords mem addr
          (align8 (headerBytes + (stringUtf8Bytes x.toNat.repr).length) / 4))
        addr ObjectKind.string.code stringUtf8Marker
        (UInt32.ofNat (stringUtf8Bytes x.toNat.repr).length)
        (UInt32.ofNat (align8 (headerBytes + (stringUtf8Bytes x.toNat.repr).length))) with
    | mk p2 b2 =>
      rw [hM1] at hPagesL hBytesEq
      rw [hM2] at hPagesR hBytesEq
      simp only [Wasm.Mem.mk.injEq]
      exact ⟨hPagesL.trans hPagesR.symm, hBytesEq⟩

private def usizeReprProg (capIdx retypeIdx : Nat) : Wasm.Program :=
  [ .localGet 0, .extendUI32, .wrapI64, .localSet 5,
    .localGet 5, .localSet 2,
    .const 1, .localSet 3,
    .loop 0 0 [
      .localGet 2, .const 10, .ltU,
      .iff 0 0 [] [
        .localGet 2, .const 10, .divU, .localSet 2,
        .localGet 3, .const 1, .add, .localSet 3,
        .br 1]],
    .localGet 3, .localGet 3, .call capIdx, .localSet 1,
    .localGet 1, .const 0, .store32 (UInt32.ofNat headerBytes),
    .localGet 1, .const 0, .store32 (UInt32.ofNat (headerBytes + 4)),
    .const 8, .localGet 3, .ltU,
    .iff 0 0 [
      .localGet 1, .const 0, .store32 (UInt32.ofNat (headerBytes + 8)),
      .localGet 1, .const 0, .store32 (UInt32.ofNat (headerBytes + 12))] [],
    .localGet 5, .localSet 2,
    .loop 0 0 [
      .localGet 3, .const 1, .sub, .localSet 3,
      .localGet 2, .const 10, .remU, .localSet 4,
      .localGet 1, .localGet 3, .add,
      .localGet 4, .const 48, .add,
      .store8 (UInt32.ofNat headerBytes),
      .localGet 2, .const 10, .divU, .localSet 2,
      .const 0, .localGet 3, .ltU,
      .iff 0 0 [.br 1] []],
    .localGet 1, .call retypeIdx, .ret ]

set_option maxRecDepth 1024 in
private theorem usizeRepr_adapted_body {sm : Fir.Wasm.Module} {capIdx retypeIdx : Nat}
    (hCap : FirTalos.callIndex? sm (.declaration ResidentString.allocateCapacityName) = some capIdx)
    (hRetype : FirTalos.callIndex? sm (.declaration ResidentString.retypeObjectName) = some retypeIdx) :
    FirTalos.instructions sm ResidentString.usizeReprFunction []
      ResidentString.usizeReprFunction.body = .ok (usizeReprProg capIdx retypeIdx) := by
  let f := ResidentString.usizeReprFunction
  let strLowLocal : FVarId := ⟨`lowValue⟩
  have hF0 : FirTalos.findFVar? (f.params.toList ++ f.locals.toList) usizeParam = some 0 := by decide
  have hF1 : FirTalos.findFVar? (f.params.toList ++ f.locals.toList) addressLocal = some 1 := by decide
  have hF2 : FirTalos.findFVar? (f.params.toList ++ f.locals.toList) decimalRemainderLocal = some 2 := by decide
  have hF3 : FirTalos.findFVar? (f.params.toList ++ f.locals.toList) decimalLengthLocal = some 3 := by decide
  have hF4 : FirTalos.findFVar? (f.params.toList ++ f.locals.toList) decimalDigitLocal = some 4 := by decide
  have hF5 : FirTalos.findFVar? (f.params.toList ++ f.locals.toList) strLowLocal = some 5 := by decide
  have hL1 : FirTalos.findLabel? [none, some decimalCountLoopLabel] decimalCountLoopLabel = some 1 := by decide
  have hL2 : FirTalos.findLabel? [none, some decimalWriteLoopLabel] decimalWriteLoopLabel = some 1 := by decide
  change FirTalos.instructions sm f [] f.body = .ok (usizeReprProg capIdx retypeIdx)
  have hBodyDef : f.body = [
    .localGet usizeParam,
    .i64ExtendI32U .uint64,
    .i32WrapI64 .uint32,
    .localSet strLowLocal,
    .localGet strLowLocal,
    .localSet decimalRemainderLocal,
    .i32Const .uint32 1,
    .localSet decimalLengthLocal,
    .loop decimalCountLoopLabel [
      .localGet decimalRemainderLocal,
      .i32Const .uint32 10,
      .i32LtU,
      .ifElse [] [
        .localGet decimalRemainderLocal,
        .i32Const .uint32 10,
        .i32DivU,
        .localSet decimalRemainderLocal,
        .localGet decimalLengthLocal,
        .i32Const .uint32 1,
        .i32Add,
        .localSet decimalLengthLocal,
        .br decimalCountLoopLabel]],
    .localGet decimalLengthLocal,
    .localGet decimalLengthLocal,
    .call (.declaration ResidentString.allocateCapacityName),
    .localSet addressLocal,
    .localGet addressLocal,
    .i32Const .uint32 0,
    .i32Store .uint32 (UInt32.ofNat headerBytes),
    .localGet addressLocal,
    .i32Const .uint32 0,
    .i32Store .uint32 (UInt32.ofNat (headerBytes + 4)),
    .i32Const .uint32 8,
    .localGet decimalLengthLocal,
    .i32LtU,
    .ifElse [
      .localGet addressLocal,
      .i32Const .uint32 0,
      .i32Store .uint32 (UInt32.ofNat (headerBytes + 8)),
      .localGet addressLocal,
      .i32Const .uint32 0,
      .i32Store .uint32 (UInt32.ofNat (headerBytes + 12))] [],
    .localGet strLowLocal,
    .localSet decimalRemainderLocal,
    .loop decimalWriteLoopLabel [
      .localGet decimalLengthLocal,
      .i32Const .uint32 1,
      .i32Sub,
      .localSet decimalLengthLocal,
      .localGet decimalRemainderLocal,
      .i32Const .uint32 10,
      .i32RemU,
      .localSet decimalDigitLocal,
      .localGet addressLocal,
      .localGet decimalLengthLocal,
      .i32Add,
      .localGet decimalDigitLocal,
      .i32Const .uint32 48,
      .i32Add,
      .i32Store8 .uint32 (UInt32.ofNat headerBytes),
      .localGet decimalRemainderLocal,
      .i32Const .uint32 10,
      .i32DivU,
      .localSet decimalRemainderLocal,
      .i32Const .uint32 0,
      .localGet decimalLengthLocal,
      .i32LtU,
      .ifElse [.br decimalWriteLoopLabel] []],
    .localGet addressLocal,
    .call (.declaration ResidentString.retypeObjectName),
    .ret] := rfl
  rw [hBodyDef]
  unfold usizeReprProg
  simp only [FirTalos.instructions, FirTalos.instruction, hF0, hF1, hF2, hF3, hF4, hF5,
    hL1, hL2, hCap, hRetype, Bind.bind, Except.bind, pure, Except.pure]

/-- Pass 1 of `ResidentString.usizeReprFunction`: counts the exact decimal digit
length `decimalDigitCount x.toNat` without modifying the store. -/
private theorem wp_usizeRepr_countLoop {nMod : Wasm.Module} {rest : Wasm.Program}
    {Q : Wasm.Assertion Unit} {b : Store Unit} {x : UInt32}
    (hAfter : Wasm.wp nMod rest Q b
      { params := [.i32 x],
        locals := [.i32 0, .i32 (UInt32.ofNat (x.toNat / 10 ^ (decimalDigitCount x.toNat - 1))),
          .i32 (UInt32.ofNat (decimalDigitCount x.toNat)), .i32 0, .i32 x],
        values := [] } {}) :
    Wasm.wp nMod
      (.loop 0 0 [
          .localGet 2, .const 10, .ltU,
          .iff 0 0 [] [
            .localGet 2, .const 10, .divU, .localSet 2,
            .localGet 3, .const 1, .add, .localSet 3,
            .br 1]] :: rest)
      Q b
      { params := [.i32 x], locals := [.i32 0, .i32 x, .i32 1, .i32 0, .i32 x], values := [] } {} := by
  let Inv : Wasm.AssertionF Unit := fun st s =>
    st = b ∧
    ∃ k : Nat, k < decimalDigitCount x.toNat ∧
      s = { params := [.i32 x],
            locals := [.i32 0, .i32 (UInt32.ofNat (x.toNat / 10 ^ k)),
              .i32 (UInt32.ofNat (k + 1)), .i32 0, .i32 x],
            values := [] }
  let μ : Store Unit → Wasm.Locals → Nat := fun _ s =>
    match s.locals[2]? with
    | some (Wasm.Value.i32 c) => decimalDigitCount x.toNat - c.toNat
    | _ => 0
  have hU : UInt32.size = 4294967296 := rfl
  have hLe10 : decimalDigitCount x.toNat ≤ 10 := decimalDigitCount_le_10 x.toBitVec.isLt
  have hPos : 1 ≤ decimalDigitCount x.toNat := decimalDigitCount_pos x.toNat
  have hPowDigit : ∀ k m, k < decimalDigitCount m →
      decimalDigitCount (m / 10 ^ k) = decimalDigitCount m - k := by
    intro k
    induction k with
    | zero => intro m _; simp
    | succ k ih =>
      intro m hk
      have hGe10 : 10 ≤ m := by
        by_contra hLt
        rw [decimalDigitCount_lt_ten (by omega)] at hk; omega
      rw [decimalDigitCount_ge_ten hGe10] at hk ⊢
      have hDivPow : m / 10 ^ (k + 1) = (m / 10) / 10 ^ k := by
        rw [Nat.pow_succ', Nat.div_div_eq_div_mul]
      rw [hDivPow, ih (m / 10) (by omega)]
      omega
  refine Wasm.wp_loop_cons Inv μ ⟨rfl, 0, hPos, by simp⟩ ?_
  rintro st s ⟨rfl, k, hk, rfl⟩
  have hDivFit : x.toNat / 10 ^ k < UInt32.size := Nat.lt_of_le_of_lt (Nat.div_le_self _ _) x.toBitVec.isLt
  have hDivToNat : (UInt32.ofNat (x.toNat / 10 ^ k)).toNat = x.toNat / 10 ^ k :=
    UInt32.toNat_ofNat_of_lt' hDivFit
  have hCntToNat : (UInt32.ofNat (k + 1)).toNat = k + 1 :=
    UInt32.toNat_ofNat_of_lt' (by omega)
  have hRemCnt := hPowDigit k x.toNat hk
  simp only [Wasm.wp_localGet_cons, Wasm.Locals.get, List.length_cons, List.length_nil,
    show ¬ (2 < 1) by decide, show 2 < 1 + 5 by decide, show 2 - 1 = 1 by decide,
    ↓reduceIte, List.getElem?_cons_succ, List.getElem?_cons_zero,
    Wasm.wp_const_cons, Wasm.wp_ltU_cons]
  by_cases hLast : k + 1 = decimalDigitCount x.toNat
  · have hLt10 : x.toNat / 10 ^ k < 10 := by
      by_contra hGe
      have := decimalDigitCount_ge_ten (show 10 ≤ x.toNat / 10 ^ k by omega)
      have := decimalDigitCount_pos ((x.toNat / 10 ^ k) / 10)
      omega
    have hCmp : UInt32.ofNat (x.toNat / 10 ^ k) < (10 : UInt32) := by
      rw [UInt32.lt_iff_toNat_lt, hDivToNat]; exact hLt10
    rw [ite_eq_left hCmp]
    apply Wasm.wp_iff_cons rfl
    rw [ite_eq_left (by decide), Wasm.wp_nil]
    dsimp only
    rw [Wasm.wp_nil]
    dsimp only
    simp only [List.take_zero, List.drop_zero, List.nil_append]
    have hK : k = decimalDigitCount x.toNat - 1 := by omega
    rw [hLast, hK]
    exact hAfter
  · have hGe10 : 10 ≤ x.toNat / 10 ^ k := by
      by_contra hLt
      have := decimalDigitCount_lt_ten (show x.toNat / 10 ^ k < 10 by omega)
      omega
    have hCmp : ¬ (UInt32.ofNat (x.toNat / 10 ^ k) < (10 : UInt32)) := by
      rw [UInt32.lt_iff_toNat_lt, hDivToNat]; show ¬ (x.toNat / 10 ^ k < 10); omega
    rw [ite_eq_right hCmp]
    apply Wasm.wp_iff_cons rfl
    rw [ite_eq_right (by decide)]
    have hDivStep : UInt32.ofNat (x.toNat / 10 ^ k) / (10 : UInt32) =
        UInt32.ofNat (x.toNat / 10 ^ (k + 1)) := by
      apply UInt32.toNat_inj.mp
      rw [UInt32.toNat_div, hDivToNat,
        UInt32.toNat_ofNat_of_lt' (Nat.lt_of_le_of_lt (Nat.div_le_self _ _) x.toNat_lt)]
      show (x.toNat / 10 ^ k) / 10 = x.toNat / 10 ^ (k + 1)
      rw [Nat.pow_succ, Nat.div_div_eq_div_mul]
    have hAddStep : (1 : UInt32) + UInt32.ofNat (k + 1) = UInt32.ofNat (k + 2) := by
      apply UInt32.toNat_inj.mp
      rw [UInt32.toNat_add, hCntToNat, UInt32.toNat_ofNat_of_lt' (by omega),
        show (1 : UInt32).toNat = 1 by decide, Nat.mod_eq_of_lt (by omega)]
      omega
    simp only [Wasm.wp_localGet_cons, Wasm.Locals.get, Wasm.wp_const_cons, Wasm.wp_divU_cons,
      show (10 : UInt32) ≠ 0 by decide, ↓reduceIte, hDivStep,
      Wasm.wp_localSet_cons, Wasm.Locals.set?, Wasm.wp_add_cons, hAddStep,
      Wasm.wp_br_cons, List.length_cons, List.length_nil,
      show ¬ (2 < 1) by decide, show 2 < 1 + 5 by decide, show 2 - 1 = 1 by decide,
      show ¬ (3 < 1) by decide, show 3 < 1 + 5 by decide, show 3 - 1 = 2 by decide,
      List.getElem?_cons_succ, List.getElem?_cons_zero,
      List.set_cons_succ, List.set_cons_zero,
      List.take_zero, List.drop_zero, List.nil_append]
    refine ⟨⟨rfl, k + 1, by omega, rfl⟩, ?_⟩
    simp only [μ, List.getElem?_cons_succ, List.getElem?_cons_zero,
      hCntToNat, UInt32.toNat_ofNat_of_lt' (show k + 2 < UInt32.size by omega)]
    omega

/-- Pass 2 of `ResidentString.usizeReprFunction`: writes all `decimalDigitCount x.toNat`
ASCII digits backward into `[addr + headerBytes, addr + headerBytes + len)`. -/
private theorem wp_usizeRepr_writeLoop {nMod : Wasm.Module} {rest : Wasm.Program}
    {Q : Wasm.Assertion Unit} {b : Store Unit} {x addr : UInt32}
    (hInMem : addr.toNat + headerBytes + decimalDigitCount x.toNat ≤ b.mem.pages * wasmPageBytes)
    (hFit : addr.toNat + headerBytes + decimalDigitCount x.toNat ≤ UInt32.size)
    (hAfter : ∀ remEnd digitEnd : UInt32, Wasm.wp nMod rest Q
      { b with mem := writeDecimalBack b.mem addr (decimalDigitCount x.toNat) x.toNat }
      { params := [.i32 x],
        locals := [.i32 addr, .i32 remEnd, .i32 0, .i32 digitEnd, .i32 x],
        values := [] } {}) :
    Wasm.wp nMod
      (.loop 0 0 [
          .localGet 3, .const 1, .sub, .localSet 3,
          .localGet 2, .const 10, .remU, .localSet 4,
          .localGet 1, .localGet 3, .add,
          .localGet 4, .const 48, .add,
          .store8 (UInt32.ofNat headerBytes),
          .localGet 2, .const 10, .divU, .localSet 2,
          .const 0, .localGet 3, .ltU,
          .iff 0 0 [.br 1] []] :: rest)
      Q b
      { params := [.i32 x],
        locals := [.i32 addr, .i32 x, .i32 (UInt32.ofNat (decimalDigitCount x.toNat)), .i32 0, .i32 x],
        values := [] } {} := by
  let len := decimalDigitCount x.toNat
  have hU : UInt32.size = 4294967296 := rfl
  have hPos : 1 ≤ len := decimalDigitCount_pos x.toNat
  have hLe10 : len ≤ 10 := decimalDigitCount_le_10 x.toBitVec.isLt
  let Inv : Wasm.AssertionF Unit := fun st s =>
    ∃ (k : Nat) (r : Nat) (d : UInt32),
      1 ≤ k ∧ k ≤ len ∧ r < UInt32.size ∧
      st.mem.pages = b.mem.pages ∧
      writeDecimalBack st.mem addr k r = writeDecimalBack b.mem addr len x.toNat ∧
      { st with mem := b.mem } = b ∧
      s = { params := [.i32 x],
            locals := [.i32 addr, .i32 (UInt32.ofNat r), .i32 (UInt32.ofNat k), .i32 d, .i32 x],
            values := [] }
  let μ : Store Unit → Wasm.Locals → Nat := fun _ s =>
    match s.locals[2]? with
    | some (Wasm.Value.i32 k) => k.toNat
    | _ => 0
  refine Wasm.wp_loop_cons Inv μ
    ⟨len, x.toNat, 0, hPos, le_rfl, x.toNat_lt, rfl, rfl, rfl,
      by rw [UInt32.ofNat_toNat]⟩ ?_
  rintro st s ⟨k, r, d, hkPos, hkLe, hrFit, hPages, hEqBack, hBase, rfl⟩
  obtain ⟨k', rfl⟩ : ∃ k', k = k' + 1 := ⟨k - 1, by omega⟩
  have hkToNat : (UInt32.ofNat (k' + 1)).toNat = k' + 1 := UInt32.toNat_ofNat_of_lt' (by omega)
  have hk'ToNat : (UInt32.ofNat k').toNat = k' := UInt32.toNat_ofNat_of_lt' (by omega)
  have hrToNat : (UInt32.ofNat r).toNat = r := UInt32.toNat_ofNat_of_lt' hrFit
  have hSub : UInt32.ofNat (k' + 1) - (1 : UInt32) = UInt32.ofNat k' := by
    apply UInt32.toNat_inj.mp
    rw [UInt32.toNat_sub_of_le (UInt32.ofNat (k' + 1)) (1 : UInt32)
        (show (1 : UInt32) ≤ UInt32.ofNat (k' + 1) by
          rw [UInt32.le_iff_toNat_le, hkToNat]; show 1 ≤ k' + 1; omega),
      hkToNat, hk'ToNat]
    rfl
  have hRem : UInt32.ofNat r % (10 : UInt32) = UInt32.ofNat (r % 10) := by
    apply UInt32.toNat_inj.mp
    rw [UInt32.toNat_mod, hrToNat, UInt32.toNat_ofNat_of_lt' (by omega)]
    rfl
  have hDiv : UInt32.ofNat r / (10 : UInt32) = UInt32.ofNat (r / 10) := by
    apply UInt32.toNat_inj.mp
    rw [UInt32.toNat_div, hrToNat, UInt32.toNat_ofNat_of_lt' (Nat.lt_of_le_of_lt (Nat.div_le_self _ _) hrFit)]
    rfl
  have hAdd48 : (48 : UInt32) + UInt32.ofNat (r % 10) = UInt32.ofNat (r % 10 + 48) := by
    apply UInt32.toNat_inj.mp
    rw [UInt32.toNat_add, UInt32.toNat_ofNat_of_lt' (by omega),
      show (48 : UInt32).toNat = 48 by decide, UInt32.toNat_ofNat_of_lt' (by omega),
      Nat.mod_eq_of_lt (by omega)]
    omega
  have hAddrComm : UInt32.ofNat k' + addr = addr + UInt32.ofNat k' := UInt32.add_comm ..
  have hByteEq : (UInt32.ofNat (r % 10 + 48)).toUInt8 = UInt8.ofNat (r % 10 + 48) := by
    have hU8 : UInt8.size = 256 := rfl
    apply UInt8.toNat_inj.mp
    rw [UInt32.toNat_toUInt8, UInt32.toNat_ofNat_of_lt' (by omega),
      UInt8.toNat_ofNat_of_lt' (by omega)]
    exact Nat.mod_eq_of_lt (by omega)
  have hNoTrap : ¬ ((addr + UInt32.ofNat k').toNat + (UInt32.ofNat headerBytes).toNat + 1 >
      st.mem.pages * 65536) := by
    have h1 : (addr + UInt32.ofNat k').toNat = addr.toNat + k' := by
      rw [UInt32.toNat_add, hk'ToNat, Nat.mod_eq_of_lt (by omega)]
    have h2 : (UInt32.ofNat headerBytes).toNat = headerBytes := by decide
    rw [h1, h2, hPages]
    unfold wasmPageBytes at hInMem; omega
  simp only [Wasm.wp_localGet_cons, Wasm.Locals.get, Wasm.wp_const_cons, Wasm.wp_sub_cons,
    Wasm.wp_localSet_cons, Wasm.Locals.set?, Wasm.wp_remU_cons, Wasm.wp_add_cons,
    Wasm.wp_store8_cons, Wasm.wp_divU_cons, Wasm.wp_ltU_cons,
    show (10 : UInt32) ≠ 0 by decide, ↓reduceIte, hSub, hRem, hAdd48, hAddrComm, hByteEq, hDiv,
    ite_eq_right hNoTrap,
    List.length_cons, List.length_nil,
    show ¬ (1 < 1) by decide, show 1 < 1 + 5 by decide, show 1 - 1 = 0 by decide,
    show ¬ (2 < 1) by decide, show 2 < 1 + 5 by decide, show 2 - 1 = 1 by decide,
    show ¬ (3 < 1) by decide, show 3 < 1 + 5 by decide, show 3 - 1 = 2 by decide,
    show ¬ (4 < 1) by decide, show 4 < 1 + 5 by decide, show 4 - 1 = 3 by decide,
    List.getElem?_cons_succ, List.getElem?_cons_zero,
    List.set_cons_succ, List.set_cons_zero]
  set mNext := st.mem.write8 (addr + UInt32.ofNat k' + UInt32.ofNat headerBytes)
    (UInt8.ofNat (r % 10 + 48))
  have hBackStep : writeDecimalBack mNext addr k' (r / 10) =
      writeDecimalBack b.mem addr len x.toNat := hEqBack
  cases k' with
  | zero =>
    rw [ite_eq_right (by decide)]
    apply Wasm.wp_iff_cons rfl
    rw [ite_eq_right (by decide), Wasm.wp_nil]
    dsimp only
    rw [Wasm.wp_nil]
    dsimp only
    simp only [List.take_zero, List.drop_zero, List.nil_append]
    have hStEq : { st with mem := mNext } =
        { b with mem := writeDecimalBack b.mem addr len x.toNat } := by
      have hM : mNext = writeDecimalBack b.mem addr len x.toNat := by
        simpa [writeDecimalBack] using hBackStep
      cases st; cases b; cases hBase; simp [hM]
    rw [hStEq]
    exact hAfter (UInt32.ofNat (r / 10)) (UInt32.ofNat (r % 10))
  | succ k'' =>
    have hGt0 : (0 : UInt32) < UInt32.ofNat (k'' + 1) := by
      rw [UInt32.lt_iff_toNat_lt, UInt32.toNat_ofNat_of_lt' (by omega)]; show 0 < k'' + 1; omega
    rw [ite_eq_left hGt0]
    apply Wasm.wp_iff_cons rfl
    rw [ite_eq_left (by decide), Wasm.wp_br_cons]
    simp only [List.take_zero, List.drop_zero, List.nil_append]
    refine ⟨⟨k'' + 1, r / 10, UInt32.ofNat (r % 10), by omega, by omega,
      Nat.lt_of_le_of_lt (Nat.div_le_self _ _) hrFit, hPages, hBackStep, hBase, rfl⟩, ?_⟩
    simp only [μ, List.getElem?_cons_succ, List.getElem?_cons_zero,
      UInt32.toNat_ofNat_of_lt' (show k'' + 1 < UInt32.size by omega),
      UInt32.toNat_ofNat_of_lt' (show k'' + 2 < UInt32.size by omega)]
    omega

/-- Complete exact-size Wasm refinement of `ResidentString.usizeReprFunction`:
returns `.i32 addr` with store memory propositionally equal to
`writeStringBytesWasm b1.mem addr x.toNat.repr` (matching `Concrete.allocateString`). -/
theorem usizeRepr_runs {sm : Fir.Wasm.Module} {nMod : Wasm.Module}
    {fnIdx capIdx retypeIdx : Nat} {adapted : Wasm.Function}
    {b b1 : Store Unit} {x addr : UInt32} {tail : List Wasm.Value}
    (hCapCall : FirTalos.callIndex? sm (.declaration ResidentString.allocateCapacityName) = some capIdx)
    (hRetypeCall : FirTalos.callIndex? sm (.declaration ResidentString.retypeObjectName) = some retypeIdx)
    (hAdapt : FirTalos.function sm ResidentString.usizeReprFunction = .ok adapted)
    (notImport : nMod.imports[fnIdx]? = none)
    (found : nMod.funcs[fnIdx - nMod.imports.length]? = some adapted)
    (hCapRun : Wasm.TerminatesWith {} nMod capIdx b
      [.i32 (UInt32.ofNat (decimalDigitCount x.toNat)),
       .i32 (UInt32.ofNat (decimalDigitCount x.toNat))]
      (fun st' vs =>
        st' = { b1 with mem := (writeHeader32 b1.mem addr
          ObjectKind.string.code stringUtf8Marker
          (UInt32.ofNat (decimalDigitCount x.toNat))
          (UInt32.ofNat (align8 (headerBytes + decimalDigitCount x.toNat)))) } ∧
        vs = [.i32 addr]))
    (hAddrIn : addr.toNat + align8 (headerBytes + (stringUtf8Bytes x.toNat.repr).length) ≤
      b1.mem.pages * wasmPageBytes)
    (hAddrFit : addr.toNat + align8 (headerBytes + (stringUtf8Bytes x.toNat.repr).length) ≤
      UInt32.size)
    (hRetypeRun : ∀ bFinal : Store Unit, bFinal.mem.pages = b1.mem.pages →
      Wasm.TerminatesWith {} nMod retypeIdx bFinal [.i32 addr]
        (fun st' vs => st' = bFinal ∧ vs = [.i32 addr])) :
    Wasm.TerminatesWith {} nMod fnIdx b (.i32 x :: tail)
      (fun final values =>
        final = { b1 with mem := writeStringBytesWasm b1.mem addr x.toNat.repr } ∧
        values = .i32 addr :: tail) := by
  have hProg := usizeRepr_adapted_body hCapCall hRetypeCall
  have hBody := adapted_body_eq hAdapt hProg
  have hSig := FirTalos.Correctness.function_preserves_signature hAdapt
  have hNP : adapted.numParams = 1 := by simp [Wasm.Function.numParams, hSig.1, ResidentString.usizeReprFunction]
  have hNR : adapted.results.length = 1 := by simp [hSig.2.2, ResidentString.usizeReprFunction]
  have hLoc : adapted.locals = [.i32, .i32, .i32, .i32, .i32] := by
    simp [hSig.2.1, ResidentString.usizeReprFunction, FirTalos.abiKind, FirTalos.valueType, AbiKind.valueType]
  have hLenEq : (stringUtf8Bytes x.toNat.repr).length = decimalDigitCount x.toNat :=
    stringUtf8Bytes_natRepr_length x.toNat
  set len := decimalDigitCount x.toNat
  have hU : UInt32.size = 4294967296 := rfl
  have hPos : 1 ≤ len := decimalDigitCount_pos x.toNat
  have hLe10 : len ≤ 10 := decimalDigitCount_le_10 x.toBitVec.isLt
  have hAllocEq : align8 (headerBytes + len) = if 8 < len then 48 else 40 := by
    simp only [align8, headerBytes]; split <;> omega
  have hWrap : UInt32.ofNat ((UInt64.ofNat x.toNat).toNat % 2 ^ 32) = x := by
    apply UInt32.toNat_inj.mp
    have hxLt := x.toNat_lt
    have hU64 : UInt64.size = 18446744073709551616 := rfl
    rw [UInt32.toNat_ofNat', UInt64.toNat_ofNat_of_lt' (by omega)]
    change (x.toNat % 4294967296) % 4294967296 = x.toNat
    omega
  apply FirTalos.Correctness.terminatesWith_of_wp_body_at notImport found
  rw [hBody]
  have hInit : adapted.toLocals ((.i32 x :: tail).take adapted.numParams).reverse =
      { params := [.i32 x], locals := [.i32 0, .i32 0, .i32 0, .i32 0, .i32 0], values := [] } := by
    simp [Wasm.Function.toLocals, hNP, hLoc, Wasm.ValueType.zero]
  rw [hInit]
  unfold usizeReprProg
  simp only [List.cons_append, Wasm.wp_localGet_cons, Wasm.Locals.get,
    Wasm.wp_extendUI32_cons, Wasm.wp_wrapI64_cons, hWrap,
    Wasm.wp_localSet_cons, Wasm.Locals.set?, Wasm.wp_const_cons,
    List.length_cons, List.length_nil,
    show 0 < 1 by decide,
    show ¬ (2 < 1) by decide, show 2 < 1 + 5 by decide, show 2 - 1 = 1 by decide,
    show ¬ (3 < 1) by decide, show 3 < 1 + 5 by decide, show 3 - 1 = 2 by decide,
    show ¬ (5 < 1) by decide, show 5 < 1 + 5 by decide, show 5 - 1 = 4 by decide,
    ↓reduceIte, List.getElem?_cons_zero, List.getElem?_cons_succ,
    List.set_cons_zero, List.set_cons_succ]
  refine wp_usizeRepr_countLoop ?_
  simp only [Wasm.wp_localGet_cons, Wasm.Locals.get, List.length_cons, List.length_nil,
    show ¬ (3 < 1) by decide, show 3 < 1 + 5 by decide, show 3 - 1 = 2 by decide,
    ↓reduceIte, List.getElem?_cons_succ, List.getElem?_cons_zero]
  refine wp_terminatesWith_call hCapRun ?_
  have hIn32 : ∀ off : Nat, off + 4 ≤ align8 (headerBytes + len) →
      ¬ (addr.toNat + (UInt32.ofNat off).toNat + 4 > b1.mem.pages * 65536) := fun off ho => by
    rw [UInt32.toNat_ofNat_of_lt' (by rw [hAllocEq] at ho; split at ho <;> omega)]
    rw [hLenEq] at hAddrIn; unfold wasmPageBytes at hAddrIn; omega
  have hIn0 := hIn32 headerBytes (by rw [hAllocEq]; unfold headerBytes; split <;> omega)
  have hIn4 := hIn32 (headerBytes + 4) (by rw [hAllocEq]; unfold headerBytes; split <;> omega)
  have hPagesHdr : (writeHeader32 b1.mem addr
      ObjectKind.string.code stringUtf8Marker (UInt32.ofNat len)
      (UInt32.ofNat (align8 (headerBytes + len)))).pages = b1.mem.pages := rfl
  have hPagesW32 : ∀ (m : Wasm.Mem) (p v : UInt32), (m.write32 p v).pages = m.pages := fun _ _ _ => rfl
  simp only [Wasm.wp_localSet_cons, Wasm.Locals.set?, Wasm.wp_localGet_cons, Wasm.Locals.get,
    Wasm.wp_const_cons, Wasm.wp_store32_cons, Wasm.wp_ltU_cons,
    List.length_cons, List.length_nil,
    show ¬ (1 < 1) by decide, show 1 < 1 + 5 by decide, show 1 - 1 = 0 by decide,
    show ¬ (3 < 1) by decide, show 3 < 1 + 5 by decide, show 3 - 1 = 2 by decide,
    ↓reduceIte, List.getElem?_cons_succ, List.getElem?_cons_zero,
    List.set_cons_zero,
    hPagesHdr, hPagesW32, ite_eq_right hIn0, ite_eq_right hIn4]
  set mHdr := writeHeader32 b1.mem addr
    ObjectKind.string.code stringUtf8Marker (UInt32.ofNat len)
    (UInt32.ofNat (align8 (headerBytes + len)))
  set mZero0 := (mHdr.write32 (addr + UInt32.ofNat headerBytes) 0).write32
    (addr + UInt32.ofNat (headerBytes + 4)) 0
  set mZero := if 8 < len then
      (mZero0.write32 (addr + UInt32.ofNat (headerBytes + 8)) 0).write32
        (addr + UInt32.ofNat (headerBytes + 12)) 0
    else mZero0
  have hPagesZero0 : mZero0.pages = b1.mem.pages := rfl
  have hZeroPages : mZero.pages = b1.mem.pages := by
    dsimp only [mZero, mZero0, mHdr]
    split <;> rfl
  have hAfterZero : Wasm.wp nMod
      (.localGet 5 :: .localSet 2 ::
        .loop 0 0 [
          .localGet 3, .const 1, .sub, .localSet 3,
          .localGet 2, .const 10, .remU, .localSet 4,
          .localGet 1, .localGet 3, .add,
          .localGet 4, .const 48, .add,
          .store8 (UInt32.ofNat headerBytes),
          .localGet 2, .const 10, .divU, .localSet 2,
          .const 0, .localGet 3, .ltU,
          .iff 0 0 [.br 1] []] ::
        .localGet 1 :: .call retypeIdx :: .ret ::
        FirTalos.functionTerminal sm ResidentString.usizeReprFunction)
      (FunctionBodyPost adapted (.i32 x :: tail)
        (fun final values =>
          final = { b1 with mem := writeStringBytesWasm b1.mem addr x.toNat.repr } ∧
          values = .i32 addr :: tail))
      { b1 with mem := mZero }
      { params := [.i32 x],
        locals := [.i32 addr, .i32 (UInt32.ofNat (x.toNat / 10 ^ (len - 1))),
          .i32 (UInt32.ofNat len), .i32 0, .i32 x],
        values := [] } {} := by
    simp only [Wasm.wp_localGet_cons, Wasm.Locals.get, Wasm.wp_localSet_cons, Wasm.Locals.set?,
      List.length_cons, List.length_nil,
      show ¬ (2 < 1) by decide, show 2 < 1 + 5 by decide, show 2 - 1 = 1 by decide,
      show ¬ (5 < 1) by decide, show 5 < 1 + 5 by decide, show 5 - 1 = 4 by decide,
      ↓reduceIte, List.getElem?_cons_succ, List.getElem?_cons_zero,
      List.set_cons_succ, List.set_cons_zero]
    refine wp_usizeRepr_writeLoop
      (by
        rw [hZeroPages]; rw [hLenEq] at hAddrIn
        have hLe : headerBytes + len ≤ align8 (headerBytes + len) := by unfold align8; omega
        omega)
      (by
        rw [hLenEq] at hAddrFit
        have hLe : headerBytes + len ≤ align8 (headerBytes + len) := by unfold align8; omega
        omega)
      ?_
    intro remEnd digitEnd
    have hMemEq : writeDecimalBack mZero addr len x.toNat =
        writeStringBytesWasm b1.mem addr x.toNat.repr :=
      usizeRepr_mem_eq_writeStringBytesWasm b1.mem x hAddrFit
    rw [hMemEq]
    simp only [Wasm.wp_localGet_cons, Wasm.Locals.get, List.length_cons, List.length_nil,
      show ¬ (1 < 1) by decide, show 1 < 1 + 5 by decide, show 1 - 1 = 0 by decide,
      ↓reduceIte, List.getElem?_cons_zero]
    refine wp_terminatesWith_call
      (hRetypeRun { b1 with mem := writeStringBytesWasm b1.mem addr x.toNat.repr }
        (writeStringBytesWasm_pages ..)) ?_
    simp only [Wasm.wp_ret_cons, FunctionBodyPost, hNP, hNR,
      List.drop_succ_cons, List.drop_zero, List.take_succ_cons, List.take_zero,
      List.cons_append, List.nil_append]
    exact ⟨trivial, trivial⟩
  by_cases hGt8 : 8 < len
  · have hCmp8 : (8 : UInt32) < UInt32.ofNat len := by
      rw [UInt32.lt_iff_toNat_lt, UInt32.toNat_ofNat_of_lt' (by omega)]; exact hGt8
    have hIn8 := hIn32 (headerBytes + 8) (by rw [hAllocEq, ite_eq_left hGt8]; unfold headerBytes; omega)
    have hIn12 := hIn32 (headerBytes + 12) (by rw [hAllocEq, ite_eq_left hGt8]; unfold headerBytes; omega)
    rw [ite_eq_left hCmp8]
    apply Wasm.wp_iff_cons rfl
    rw [ite_eq_left (by decide)]
    simp only [Wasm.wp_localGet_cons, Wasm.Locals.get, Wasm.wp_const_cons, Wasm.wp_store32_cons,
      List.length_cons, List.length_nil,
      show ¬ (1 < 1) by decide, show 1 < 1 + 5 by decide, show 1 - 1 = 0 by decide,
      ↓reduceIte, List.getElem?_cons_zero, hPagesZero0, hPagesW32,
      ite_eq_right hIn8, ite_eq_right hIn12]
    rw [Wasm.wp_nil]
    dsimp only
    simp only [List.take_zero, List.drop_zero, List.nil_append]
    have hZ : mZero = (mZero0.write32 (addr + UInt32.ofNat (headerBytes + 8)) 0).write32
        (addr + UInt32.ofNat (headerBytes + 12)) 0 := ite_eq_left hGt8
    rw [← hZ]
    simpa only [Wasm.wp_localGet_cons, Wasm.Locals.get] using hAfterZero
  · have hCmp8 : ¬ ((8 : UInt32) < UInt32.ofNat len) := by
      rw [UInt32.lt_iff_toNat_lt, UInt32.toNat_ofNat_of_lt' (by omega)]; exact hGt8
    rw [ite_eq_right hCmp8]
    apply Wasm.wp_iff_cons rfl
    rw [ite_eq_right (by decide), Wasm.wp_nil]
    dsimp only
    simp only [List.take_zero, List.drop_zero, List.nil_append]
    have hZ : mZero = mZero0 := ite_eq_right hGt8
    rw [← hZ]
    exact hAfterZero

/-- OOM trap propagation through `ResidentString.usizeReprFunction`: pass 1
modifies only locals and calls `allocateCapacityName(len, len)`, so any OOM
trap in `allocateCapacityName` propagates directly with unchanged trap store. -/
theorem usizeRepr_oom_runs {sm : Fir.Wasm.Module} {nMod : Wasm.Module}
    {fnIdx capIdx retypeIdx : Nat} {adapted : Wasm.Function}
    {b bOom : Store Unit} {x : UInt32} {tail : List Wasm.Value}
    (hClosed : nMod.imports = [])
    (hCapCall : FirTalos.callIndex? sm (.declaration ResidentString.allocateCapacityName) = some capIdx)
    (hRetypeCall : FirTalos.callIndex? sm (.declaration ResidentString.retypeObjectName) = some retypeIdx)
    (hAdapt : FirTalos.function sm ResidentString.usizeReprFunction = .ok adapted)
    (found : nMod.funcs[fnIdx]? = some adapted)
    (hCapOom : ∃ N, ∀ fuel ≥ N,
      Wasm.run fuel nMod capIdx b
        [.i32 (UInt32.ofNat (decimalDigitCount x.toNat)),
         .i32 (UInt32.ofNat (decimalDigitCount x.toNat))] {} =
        .Trap bOom "unreachable") :
    ∃ N, ∀ fuel ≥ N,
      Wasm.run fuel nMod fnIdx b (.i32 x :: tail) {} = .Trap bOom "unreachable" := by
  have hProg := usizeRepr_adapted_body hCapCall hRetypeCall
  have hBody := adapted_body_eq hAdapt hProg
  have hSig := FirTalos.Correctness.function_preserves_signature hAdapt
  have hNP : adapted.numParams = 1 := by simp [Wasm.Function.numParams, hSig.1, ResidentString.usizeReprFunction]
  have hLoc : adapted.locals = [.i32, .i32, .i32, .i32, .i32] := by
    simp [hSig.2.1, ResidentString.usizeReprFunction, FirTalos.abiKind, FirTalos.valueType, AbiKind.valueType]
  have hU : UInt32.size = 4294967296 := rfl
  have hWrap : UInt32.ofNat ((UInt64.ofNat x.toNat).toNat % 2 ^ 32) = x := by
    apply UInt32.toNat_inj.mp
    have hxLt := x.toNat_lt
    have hU64 : UInt64.size = 18446744073709551616 := rfl
    rw [UInt32.toNat_ofNat', UInt64.toNat_ofNat_of_lt' (by omega)]
    change (x.toNat % 4294967296) % 4294967296 = x.toNat
    omega
  have hWp : Wasm.wp nMod adapted.body (fun c => c = .Trap bOom "unreachable") b
      (adapted.toLocals ((.i32 x :: tail).take adapted.numParams).reverse) {} := by
    rw [hBody]
    have hInit : adapted.toLocals ((.i32 x :: tail).take adapted.numParams).reverse =
        { params := [.i32 x], locals := [.i32 0, .i32 0, .i32 0, .i32 0, .i32 0], values := [] } := by
      simp [Wasm.Function.toLocals, hNP, hLoc, Wasm.ValueType.zero]
    rw [hInit]
    unfold usizeReprProg
    simp only [List.cons_append, Wasm.wp_localGet_cons, Wasm.Locals.get,
      Wasm.wp_extendUI32_cons, Wasm.wp_wrapI64_cons, hWrap,
      Wasm.wp_localSet_cons, Wasm.Locals.set?, Wasm.wp_const_cons,
      List.length_cons, List.length_nil,
      show 0 < 1 by decide,
      show ¬ (2 < 1) by decide, show 2 < 1 + 5 by decide, show 2 - 1 = 1 by decide,
      show ¬ (3 < 1) by decide, show 3 < 1 + 5 by decide, show 3 - 1 = 2 by decide,
      show ¬ (5 < 1) by decide, show 5 < 1 + 5 by decide, show 5 - 1 = 4 by decide,
      ↓reduceIte, List.getElem?_cons_zero, List.getElem?_cons_succ,
      List.set_cons_zero, List.set_cons_succ]
    refine wp_usizeRepr_countLoop ?_
    simp only [Wasm.wp_localGet_cons, Wasm.Locals.get, List.length_cons, List.length_nil,
      show ¬ (3 < 1) by decide, show 3 < 1 + 5 by decide, show 3 - 1 = 2 by decide,
      ↓reduceIte, List.getElem?_cons_succ, List.getElem?_cons_zero]
    unfold Wasm.wp
    obtain ⟨N, hN⟩ := hCapOom
    refine ⟨N + 1, fun fuel hle => ?_⟩
    obtain ⟨f, rfl⟩ : ∃ f, fuel = f + 1 := ⟨fuel - 1, by omega⟩
    rw [Wasm.exec_call_cons, hN f (by omega)]
  unfold Wasm.wp at hWp
  obtain ⟨N, hN⟩ := hWp
  refine ⟨N + 1, fun fuel hle => ?_⟩
  obtain ⟨f, rfl⟩ : ∃ f, fuel = f + 1 := ⟨fuel - 1, by omega⟩
  have hImpNone : nMod.imports[fnIdx]? = none := by rw [hClosed]; rfl
  have hAt : nMod.funcs[fnIdx - nMod.imports.length]? = some adapted := by
    rw [hClosed, List.length_nil, Nat.sub_zero]; exact found
  have hExec := hN (f + 1) (by omega)
  simp only [Wasm.run, hImpNone, hAt, hExec]

end FirTalos.Linking.FixedWidthNat
