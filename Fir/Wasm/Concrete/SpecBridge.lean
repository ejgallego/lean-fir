import Fir.LeanIR.Spec.HeapWF
import Fir.Wasm.Concrete.ConstructorAllocationCorrectness

/-!
# Track B5: Spec-to-Concrete Pure Wasm32 Bridge (`bits32-vertical-slice`)

Direct, zero-`PromotedTag` refinement bridge connecting `Fir.LeanIR.Spec` at
`arch = .bits32` to Pure Wasm32 `Fir.Wasm.Concrete` (`MemoryState`, `Word32`,
`Header`, `Runtime`, `objectSlotBytes = 4`, `usizeLane = .i32`, sticky RC at
`2^31 - 1`).

Covers the complete `bits32-vertical-slice` operation set:
1. Direct 1-to-1 `bits32` value relation (`SpecValueRel`, `SpecObjectRel`) —
   no `PromotedTag` indirection; every `bits32` tagged immediate fits in a
   31-bit immediate `Word32`.
2. Exact constructor & sticky-RC heap relation (`SpecHeapRel`, `SpecCtorCellRel`,
   `SpecRcRel`) with disjoint 8-byte-aligned live blocks in `[0, heapCursor)`.
3. Proved operation refinement theorems:
   - Constructor allocation (`spec_allocCtor_refines`, `spec_allocCtor_eq_ok_of_capacity`)
   - Bounded heap-capacity exhaustion (`spec_allocCtor_exhausted_validCut`,
     `spec_allocCtor_dichotomy`) producing concrete `Fir.Compiler.ExhaustionWitness`
     for `.heapMemory`
   - Constructor projections (`spec_oproj_refines`, `spec_uproj_refines`, `spec_sproj_refines`)
   - Tag / discriminator inspection (`spec_readTag_refines`, `spec_discriminator_refines`)
   - Sticky reference counting & sharing (`spec_isShared_refines`, `spec_inc_refines`,
     `spec_dec_refines`, including bulk saturation past `2^31 - 1` into sticky frozen)
   - Exclusive in-place constructor mutation & shallow delete
     (`spec_setTag_refines`, `spec_oset_refines`, `spec_uset_refines`,
     `spec_sset_refines`, `spec_del_refines`)
-/

namespace Fir.Wasm.Concrete

open Lean.Compiler
open Fir.LeanIR
open Fir.Compiler

/-! ## Pure Wasm32 Architecture Alignment -/

@[simp] theorem bits32_maxTaggedPayload_eq :
    WordSize.bits32.maxTaggedPayload = maxImmediatePayload := rfl

@[simp] theorem bits32_maxExactRC_eq :
    Spec.maxExactRC = stickyRefCountThreshold := rfl

@[simp] theorem bits32_wordBytes_eq :
    WordSize.bits32.wordBytes = target.semanticSlotBytes := rfl

@[simp] theorem classify_encodeImmediate_bits32 (payload : Nat)
    (bound : payload ≤ WordSize.bits32.maxTaggedPayload) :
    (Word32.encodeImmediate payload bound).classify = .immediate :=
  Word32.classify_encodeImmediate payload bound

@[simp] theorem decode_encodeImmediate_bits32 (payload : Nat)
    (bound : payload ≤ WordSize.bits32.maxTaggedPayload) :
    (Word32.encodeImmediate payload bound).decodeImmediate? = some payload :=
  Word32.decode_encodeImmediate payload bound

/-- Pure Wasm32 value lanes at the `Fir.LeanIR.Spec` (`.bits32`) boundary.
Floating-point lanes carry exact IEEE-754 bit patterns. -/
inductive ConcreteValue where
  | word32 (value : Word32)
  | word64 (value : UInt64)
  | float32 (bits : UInt32)
  | float64 (bits : UInt64)
  deriving BEq, Repr

/-- Convert `ConcreteValue` to `LaneValue`. -/
def ConcreteValue.toLaneValue : ConcreteValue → LaneValue
  | .word32 w => .word32 w
  | .word64 v => .word64 v
  | .float32 b => .float32Bits b
  | .float64 b => .float64Bits b

/-- Convert `LaneValue` to `ConcreteValue`. -/
def ConcreteValue.ofLaneValue : LaneValue → ConcreteValue
  | .word32 w => .word32 w
  | .word64 v => .word64 v
  | .float32Bits b => .float32 b
  | .float64Bits b => .float64 b

@[simp] theorem ConcreteValue.ofLaneValue_toLaneValue (v : ConcreteValue) :
    ConcreteValue.ofLaneValue v.toLaneValue = v := by
  cases v <;> rfl

/-! ## Address Maps and Direct 1-to-1 `bits32` Value Relation -/

/-- Partial mapping from `Spec.Location` to concrete linear-memory addresses. -/
abbrev AddrMap := Spec.Location → Option Word32

/-- Empty address map for the initial heap. -/
def AddrMap.empty : AddrMap := fun _ => none

/-- Extend an address map at a fresh location `loc`. -/
def AddrMap.extend (addrMap : AddrMap) (loc : Spec.Location) (addr : Word32) : AddrMap :=
  fun l => if l = loc then some addr else addrMap l

/-- Monotone extension of address maps. -/
def AddrMap.Extends (m₁ m₂ : AddrMap) : Prop :=
  ∀ l addr, m₁ l = some addr → m₂ l = some addr

theorem AddrMap.Extends.refl (m : AddrMap) : m.Extends m :=
  fun _ _ h => h

theorem AddrMap.Extends.trans {m₁ m₂ m₃ : AddrMap}
    (h₁ : m₁.Extends m₂) (h₂ : m₂.Extends m₃) : m₁.Extends m₃ :=
  fun l a h => h₂ l a (h₁ l a h)

@[simp] theorem AddrMap.extend_self (m : AddrMap) (loc : Spec.Location) (addr : Word32) :
    (m.extend loc addr) loc = some addr := by
  simp [AddrMap.extend]

theorem AddrMap.extend_other (m : AddrMap) {loc l : Spec.Location} (addr : Word32)
    (hne : l ≠ loc) :
    (m.extend loc addr) l = m l := by
  simp [AddrMap.extend, hne]

theorem AddrMap.extend_extends (m : AddrMap) (loc : Spec.Location) (addr : Word32)
    (hFresh : m loc = none) :
    m.Extends (m.extend loc addr) := by
  intro l a hm
  have hne : l ≠ loc := by
    intro heq
    subst heq
    rw [hFresh] at hm
    contradiction
  rw [AddrMap.extend_other m addr hne]
  exact hm

/-- Direct 1-to-1 Pure Wasm32 relation for object-like words (`tagged`, `heap`,
`erased`). Zero `PromotedTag` indirection: every `bits32` tagged immediate maps
directly to an odd `Word32`, every heap location maps via `addrMap` to an
8-byte-aligned heap address, and `erased` maps to `Word32.zero`. -/
inductive SpecObjectRel (addrMap : AddrMap) : Word32 → Spec.Value .bits32 → Prop where
  | tagged (payload : Nat) (bound : payload ≤ WordSize.bits32.maxTaggedPayload) :
      SpecObjectRel addrMap
        (Word32.encodeImmediate payload bound)
        (.object (.tagged payload bound))
  | heap (loc : Spec.Location) (addr : Word32)
      (mapped : addrMap loc = some addr)
      (isHeap : addr.classify = .heap) :
      SpecObjectRel addrMap addr (.object (.heap loc))
  | erased :
      SpecObjectRel addrMap Word32.zero .erased

/-- Direct 1-to-1 Pure Wasm32 value relation for all `Spec.Value .bits32` values
(zero `PromotedTag`). -/
inductive SpecValueRel (addrMap : AddrMap) :
    ConcreteValue → Spec.Value .bits32 → Prop where
  | tagged (payload : Nat) (bound : payload ≤ WordSize.bits32.maxTaggedPayload) :
      SpecValueRel addrMap
        (.word32 (Word32.encodeImmediate payload bound))
        (.object (.tagged payload bound))
  | heap (loc : Spec.Location) (addr : Word32)
      (mapped : addrMap loc = some addr)
      (isHeap : addr.classify = .heap) :
      SpecValueRel addrMap (.word32 addr) (.object (.heap loc))
  | erased :
      SpecValueRel addrMap (.word32 Word32.zero) .erased
  | uint8 (v : UInt8) :
      SpecValueRel addrMap (.word32 (Word32.ofUInt8 v)) (.scalar (.uint8 v))
  | uint16 (v : UInt16) :
      SpecValueRel addrMap (.word32 (Word32.ofUInt16 v)) (.scalar (.uint16 v))
  | uint32 (v : UInt32) :
      SpecValueRel addrMap (.word32 (Word32.ofUInt32 v)) (.scalar (.uint32 v))
  | usize (v : Spec.USizeVal .bits32) :
      SpecValueRel addrMap (.word32 (Word32.ofUInt32 (UInt32.ofBitVec v))) (.scalar (.usize v))
  | uint64 (v : UInt64) :
      SpecValueRel addrMap (.word64 v) (.scalar (.uint64 v))
  | float32 (bits : UInt32) :
      SpecValueRel addrMap (.float32 bits) (.scalar (.float32 bits))
  | float (bits : UInt64) :
      SpecValueRel addrMap (.float64 bits) (.scalar (.float bits))

theorem SpecObjectRel.toValueRel {addrMap : AddrMap} {w : Word32} {v : Spec.Value .bits32}
    (h : SpecObjectRel addrMap w v) : SpecValueRel addrMap (.word32 w) v := by
  cases h with
  | tagged p b => exact .tagged p b
  | heap l _ hm hh => exact .heap l w hm hh
  | erased => exact .erased

theorem SpecObjectRel.mono {m₁ m₂ : AddrMap} {w : Word32} {v : Spec.Value .bits32}
    (hExt : m₁.Extends m₂) (h : SpecObjectRel m₁ w v) : SpecObjectRel m₂ w v := by
  cases h with
  | tagged p b => exact .tagged p b
  | heap l _ hm hh => exact .heap l w (hExt l w hm) hh
  | erased => exact .erased

theorem SpecValueRel.mono {m₁ m₂ : AddrMap} {cv : ConcreteValue} {v : Spec.Value .bits32}
    (hExt : m₁.Extends m₂) (h : SpecValueRel m₁ cv v) : SpecValueRel m₂ cv v := by
  cases h with
  | tagged p b => exact .tagged p b
  | heap l addr hm hh => exact .heap l addr (hExt l addr hm) hh
  | erased => exact .erased
  | uint8 v => exact .uint8 v
  | uint16 v => exact .uint16 v
  | uint32 v => exact .uint32 v
  | usize v => exact .usize v
  | uint64 v => exact .uint64 v
  | float32 b => exact .float32 b
  | float b => exact .float b

theorem SpecValueRel.toObjectRel {addrMap : AddrMap} {w : Word32} {v : Spec.Value .bits32}
    (h : SpecValueRel addrMap (.word32 w) v) (hNotScalar : ∀ s, v ≠ .scalar s) :
    SpecObjectRel addrMap w v := by
  cases h with
  | tagged p b => exact .tagged p b
  | heap l _ hm hh => exact .heap l w hm hh
  | erased => exact .erased
  | uint8 v => exact absurd rfl (hNotScalar _)
  | uint16 v => exact absurd rfl (hNotScalar _)
  | uint32 v => exact absurd rfl (hNotScalar _)
  | usize v => exact absurd rfl (hNotScalar _)

@[simp] theorem Word32.classify_zero : Word32.zero.classify = .sentinel := by
  decide

/-! ## Sticky-RC, Constructor Cell, and Heap Relations -/

/-- Exact Pure Wasm32 constructor allocation size for a `Spec.Constructor .bits32`.
Agrees identically with `(ConstructorLayout.ofInfo info).allocationBytes`. -/
def specCtorAllocationBytes (c : Spec.Constructor .bits32) : Nat :=
  align8 (headerBytes +
    target.semanticSlotBytes * (c.objectFields.size + c.usizeFields.size) +
    c.scalarBytes.size)

theorem specCtorAllocationBytes_ge_header (c : Spec.Constructor .bits32) :
    headerBytes ≤ specCtorAllocationBytes c := by
  unfold specCtorAllocationBytes
  have h := align8_ge (headerBytes +
    target.semanticSlotBytes * (c.objectFields.size + c.usizeFields.size) +
    c.scalarBytes.size)
  omega

theorem specCtorAllocationBytes_ge_raw (c : Spec.Constructor .bits32) :
    headerBytes + target.semanticSlotBytes * (c.objectFields.size + c.usizeFields.size) +
      c.scalarBytes.size ≤ specCtorAllocationBytes c :=
  align8_ge _

/-- Exact Pure Wasm32 sticky reference-count agreement between a live
`Concrete.Header` and a live `Spec.HeapCell .bits32`. -/
def SpecRcRel (header : Header) (cell : Spec.HeapCell .bits32) : Prop :=
  header.persistent = cell.persistent ∧
  header.isFrozen = cell.frozen ∧
  ((cell.persistent = true ∧ cell.frozen = false ∧ cell.rc = 0) ∨
   (cell.persistent = false ∧ cell.frozen = true) ∨
   (cell.persistent = false ∧ cell.frozen = false ∧
     1 ≤ cell.rc ∧ cell.rc ≤ stickyRefCountThreshold ∧ header.refCount.toNat = cell.rc))

theorem SpecRcRel.fresh (header : Header) (cell : Spec.HeapCell .bits32)
    (hP : header.persistent = false) (hRC : header.refCount = 1)
    (hCellP : cell.persistent = false) (hCellF : cell.frozen = false) (hCellRC : cell.rc = 1) :
    SpecRcRel header cell := by
  have hNotFrozen : header.isFrozen = false := by
    rw [Header.isFrozen_eq_false_iff, hRC, stickyRefCountThreshold_eq]
    decide
  refine ⟨by rw [hP, hCellP], by rw [hNotFrozen, hCellF], Or.inr (Or.inr ?_)⟩
  refine ⟨hCellP, hCellF, by omega, by rw [stickyRefCountThreshold_eq]; omega, ?_⟩
  rw [hRC, hCellRC]
  rfl

/-- Exact relation between one live `Spec.Constructor .bits32` cell and its Pure
Wasm32 linear-memory representation at `addr`. -/
structure SpecCtorCellRel (state : MemoryState) (addrMap : AddrMap)
    (addr : Word32) (cell : Spec.HeapCell .bits32) (c : Spec.Constructor .bits32) : Prop where
  header : ∃ hdr,
    state.readLiveHeader addr = .ok hdr ∧
    hdr.kind = .constructor ∧
    specCtorAllocationBytes c ≤ hdr.allocationBytes.toNat ∧
    addr.value + hdr.allocationBytes.toNat ≤ state.heapCursor ∧
    hdr.aux0.toNat = c.tag ∧
    hdr.aux1.toNat = c.objectFields.size ∧
    hdr.aux2.toNat = c.usizeFields.size ∧
    hdr.aux3.toNat = c.scalarBytes.size ∧
    SpecRcRel hdr cell
  objectFields : ∀ (i : Nat) (v : Spec.Value .bits32),
    c.objectFields[i]? = some v →
    ∃ w : Word32,
      readObjectField state addr i = .ok w ∧
      SpecObjectRel addrMap w v
  usizeFields : ∀ (i : Nat) (u : Spec.USizeVal .bits32),
    c.usizeFields[i]? = some (some u) →
    readUSizeField state addr i = .ok (UInt32.ofBitVec u)
  scalarBytes : ∀ (off : Nat) (b : UInt8),
    c.scalarBytes[off]? = some (some b) →
    state.memory.readByte
      (addr.value + headerBytes +
        target.semanticSlotBytes * (c.objectFields.size + c.usizeFields.size) + off) = .ok b

/-- Vertical-slice heap relation connecting `Spec.Heap .bits32` to Pure Wasm32
`Concrete.MemoryState` via `addrMap`. Every live cell is a constructor with an
8-byte-aligned disjoint block inside `[0, state.heapCursor)`. -/
structure SpecHeapRel (h : Spec.Heap .bits32) (state : MemoryState)
    (addrMap : AddrMap) : Prop where
  frontier : state.FrontierInvariant
  cursorPos : 0 < state.heapCursor
  domainBound : ∀ l addr, addrMap l = some addr → l < h.size
  liveMapped : ∀ (l : Spec.Location) (cell : Spec.HeapCell .bits32),
    h[l]? = some cell → cell.live = true →
    ∃ addr, addrMap l = some addr ∧ addr.classify = .heap ∧
      match cell.object with
      | .ctor c => SpecCtorCellRel state addrMap addr cell c
      | _ => False
  disjoint : ∀ l₁ l₂ c₁ c₂ a₁ a₂ h₁ h₂,
    l₁ ≠ l₂ →
    h[l₁]? = some c₁ → c₁.live = true →
    h[l₂]? = some c₂ → c₂.live = true →
    addrMap l₁ = some a₁ → addrMap l₂ = some a₂ →
    state.readLiveHeader a₁ = .ok h₁ →
    state.readLiveHeader a₂ = .ok h₂ →
    a₁.value + h₁.allocationBytes.toNat ≤ a₂.value ∨
      a₂.value + h₂.allocationBytes.toNat ≤ a₁.value

/-- `SpecHeapRel` holds for the empty spec heap and initial concrete memory. -/
theorem SpecHeapRel.initial :
    SpecHeapRel #[] MemoryState.initial AddrMap.empty := by
  refine {
    frontier := MemoryState.initial_frontierInvariant
    cursorPos := by decide
    domainBound := fun _ _ h => by simp [AddrMap.empty] at h
    liveMapped := fun _ _ h => by simp at h
    disjoint := fun _ _ _ _ _ _ _ _ _ h => by simp at h }

/-- `addrMap` is injective on all live locations in `SpecHeapRel`. -/
theorem SpecHeapRel.injective_on_live {h : Spec.Heap .bits32} {state : MemoryState}
    {addrMap : AddrMap} (hRel : SpecHeapRel h state addrMap)
    {l₁ l₂ : Spec.Location} {c₁ c₂ : Spec.HeapCell .bits32} {a : Word32}
    (h₁ : h[l₁]? = some c₁) (hLive₁ : c₁.live = true)
    (h₂ : h[l₂]? = some c₂) (hLive₂ : c₂.live = true)
    (hMap₁ : addrMap l₁ = some a) (hMap₂ : addrMap l₂ = some a) :
    l₁ = l₂ := by
  by_cases hEq : l₁ = l₂
  · exact hEq
  · exfalso
    obtain ⟨a₁, hm₁, _, hObj₁⟩ := hRel.liveMapped l₁ c₁ h₁ hLive₁
    obtain ⟨a₂, hm₂, _, hObj₂⟩ := hRel.liveMapped l₂ c₂ h₂ hLive₂
    rw [hMap₁] at hm₁; cases hm₁
    rw [hMap₂] at hm₂; cases hm₂
    cases hObjEq₁ : c₁.object <;> simp [hObjEq₁] at hObj₁
    cases hObjEq₂ : c₂.object <;> simp [hObjEq₂] at hObj₂
    obtain ⟨hdr₁, hRead₁, _⟩ := hObj₁.header
    obtain ⟨hdr₂, hRead₂, _⟩ := hObj₂.header
    have hFacts₁ := MemoryState.PrefixExtension.readLiveHeader_facts state a hdr₁ hRead₁
    have hFacts₂ := MemoryState.PrefixExtension.readLiveHeader_facts state a hdr₂ hRead₂
    have hDisj := hRel.disjoint l₁ l₂ c₁ c₂ a a hdr₁ hdr₂ hEq h₁ hLive₁ h₂ hLive₂
      hMap₁ hMap₂ hRead₁ hRead₂
    have hHdrPos : 0 < headerBytes := by decide
    omega

/-- Extract constructor cell relation from `SpecHeapRel` and `Spec.live`. -/
theorem SpecHeapRel.liveCtor {h : Spec.Heap .bits32} {state : MemoryState}
    {addrMap : AddrMap} (hRel : SpecHeapRel h state addrMap)
    {l : Spec.Location} {cell : Spec.HeapCell .bits32} {addr : Word32}
    (hAt : h[l]? = some cell) (hLive : cell.live = true)
    (hMap : addrMap l = some addr) :
    ∃ c, cell.object = .ctor c ∧ SpecCtorCellRel state addrMap addr cell c := by
  obtain ⟨a', hm', _, hObj⟩ := hRel.liveMapped l cell hAt hLive
  rw [hMap] at hm'
  cases hm'
  cases hEq : cell.object <;> simp [hEq] at hObj
  exact ⟨_, rfl, hObj⟩

/-! ## Generic Byte-Level Preservation Helpers -/

private theorem readUInt32_of_bytes_eq {m₁ m₂ : LinearMemory} {off : Nat}
    (hBytes : ∀ k, k < 4 → m₂.readByte (off + k) = m₁.readByte (off + k)) :
    m₂.readUInt32 off = m₁.readUInt32 off := by
  unfold LinearMemory.readUInt32
  have h0 : m₂.readByte off = m₁.readByte off := by simpa using hBytes 0 (by decide)
  rw [h0, hBytes 1 (by decide), hBytes 2 (by decide), hBytes 3 (by decide)]

theorem readWord32_of_bytes_eq {m₁ m₂ : LinearMemory} {off : Nat}
    (hBytes : ∀ k, k < 4 → m₂.readByte (off + k) = m₁.readByte (off + k)) :
    m₂.readWord32 off = m₁.readWord32 off := by
  unfold LinearMemory.readWord32
  rw [readUInt32_of_bytes_eq hBytes]

private theorem headerRead_of_bytes_eq {m₁ m₂ : LinearMemory} {addr : Word32}
    (hBytes : ∀ off, addr.value ≤ off → off < addr.value + headerBytes →
      m₂.readByte off = m₁.readByte off) :
    Header.read m₂ addr = Header.read m₁ addr := by
  have hWord : ∀ d, d + 4 ≤ headerBytes →
      m₂.readUInt32 (addr.value + d) = m₁.readUInt32 (addr.value + d) := by
    intro d hd
    apply readUInt32_of_bytes_eq
    intro k hk
    exact hBytes (addr.value + d + k) (by omega) (by omega)
  unfold Header.read
  dsimp only
  rw [hWord headerKindOffset (by decide),
      hWord headerFlagsOffset (by decide),
      hWord headerRefCountOffset (by decide),
      hWord headerAllocationBytesOffset (by decide),
      hWord headerAux0Offset (by decide),
      hWord headerAux1Offset (by decide),
      hWord headerAux2Offset (by decide),
      hWord headerAux3Offset (by decide)]

theorem readLiveHeader_of_bytes_eq {s₁ s₂ : MemoryState} {addr : Word32} {hdr : Header}
    (hSize : s₁.memory.size ≤ s₂.memory.size)
    (hRead : s₁.readLiveHeader addr = .ok hdr)
    (hBytes : ∀ off, addr.value ≤ off → off < addr.value + headerBytes →
      s₂.memory.readByte off = s₁.memory.readByte off) :
    s₂.readLiveHeader addr = .ok hdr := by
  obtain ⟨hHeap, hHdrRead, hLive, hMin, hAlign, hInBounds⟩ :=
    MemoryState.PrefixExtension.readLiveHeader_facts s₁ addr hdr hRead
  have hHdrRead₂ : Header.read s₂.memory addr = .ok hdr := by
    rw [headerRead_of_bytes_eq hBytes]
    exact hHdrRead
  have hInBounds₂ : addr.value + hdr.allocationBytes.toNat ≤ s₂.memory.size :=
    Nat.le_trans hInBounds hSize
  simp [MemoryState.readLiveHeader, hHeap, hHdrRead₂, Bind.bind, Except.bind,
    hLive, hMin, hAlign, hInBounds₂]
  rfl

/-- Updating ownership metadata leaves all reads of a constructor payload
unchanged. Location maps may grow while the object stays at the same address. -/
theorem SpecCtorCellRel.of_payload_eq
    {s₁ s₂ : MemoryState} {m₁ m₂ : AddrMap} {addr : Word32}
    {cell next : Spec.HeapCell .bits32} {c : Spec.Constructor .bits32}
    {hdr : Header} {p : Bool} {rc : UInt32}
    (hRel : SpecCtorCellRel s₁ m₁ addr cell c)
    (hExt : m₁.Extends m₂)
    (hCursor : s₁.heapCursor ≤ s₂.heapCursor)
    (hRead : s₁.readLiveHeader addr = .ok hdr)
    (hRead₂ : s₂.readLiveHeader addr = .ok {hdr with persistent := p, refCount := rc})
    (hRc : SpecRcRel {hdr with persistent := p, refCount := rc} next)
    (hBytes : ∀ off, addr.value + headerBytes ≤ off →
      off < addr.value + hdr.allocationBytes.toNat →
      s₂.memory.readByte off = s₁.memory.readByte off) :
    SpecCtorCellRel s₂ m₂ addr next c := by
  obtain ⟨old, get, hKind, hAllocGe, hExtent, hAux0, hAux1, hAux2, hAux3, _⟩ := hRel.header
  rw [hRead] at get
  cases get
  have hCtorHdr₁ := readConstructorHeader_eq_ok_of_readLiveHeader s₁ addr hdr hRead hKind
  have hCtorHdr₂ := readConstructorHeader_eq_ok_of_readLiveHeader s₂ addr _ hRead₂ hKind
  have hRawLe : headerBytes + target.semanticSlotBytes *
      (c.objectFields.size + c.usizeFields.size) + c.scalarBytes.size ≤
      hdr.allocationBytes.toNat :=
    Nat.le_trans (specCtorAllocationBytes_ge_raw c) hAllocGe
  refine {
    header := ⟨_, hRead₂, hKind, hAllocGe, Nat.le_trans hExtent hCursor,
      hAux0, hAux1, hAux2, hAux3, hRc⟩
    objectFields := ?_
    usizeFields := ?_
    scalarBytes := ?_ }
  · intro i v hv
    obtain ⟨w, hFieldRead, hObjRel⟩ := hRel.objectFields i v hv
    have hi : i < c.objectFields.size := (Array.getElem?_eq_some_iff.mp hv).1
    refine ⟨w, ?_, hObjRel.mono hExt⟩
    have hEq : readObjectField s₂ addr i = readObjectField s₁ addr i := by
      unfold readObjectField
      rw [hCtorHdr₂, hCtorHdr₁]
      simp only [Bind.bind, Except.bind, hAux1, hi, ↓reduceIte]
      change liftMemory (s₂.memory.readWord32 _) = liftMemory (s₁.memory.readWord32 _)
      rw [readWord32_of_bytes_eq (fun k hk =>
        hBytes _ (by simp [target]; omega) (by simp [target] at hRawLe ⊢; omega))]
    rw [hEq]
    exact hFieldRead
  · intro i u hu
    have hi : i < c.usizeFields.size := (Array.getElem?_eq_some_iff.mp hu).1
    have hEq : readUSizeField s₂ addr i = readUSizeField s₁ addr i := by
      unfold readUSizeField
      rw [hCtorHdr₂, hCtorHdr₁]
      simp only [Bind.bind, Except.bind, hAux1, hAux2, hi, ↓reduceIte]
      change liftMemory (s₂.memory.readUInt32 _) = liftMemory (s₁.memory.readUInt32 _)
      rw [readUInt32_of_bytes_eq (fun k hk =>
        hBytes _ (by simp [target]; omega) (by simp [target] at hRawLe ⊢; omega))]
    rw [hEq]
    exact hRel.usizeFields i u hu
  · intro off b hb
    have hoff : off < c.scalarBytes.size := (Array.getElem?_eq_some_iff.mp hb).1
    rw [hBytes _ (by simp [target]; omega) (by simp [target] at hRawLe ⊢; omega)]
    exact hRel.scalarBytes off b hb

/-- Any memory transition that preserves all bytes inside a live constructor's
extent (and does not shrink `heapCursor` or `memory.size`) preserves
`SpecCtorCellRel` verbatim. -/
theorem SpecCtorCellRel.of_bytes_eq
    {s₁ s₂ : MemoryState} {m₁ m₂ : AddrMap} {addr : Word32}
    {cell : Spec.HeapCell .bits32} {c : Spec.Constructor .bits32}
    (hRel : SpecCtorCellRel s₁ m₁ addr cell c)
    (hExt : m₁.Extends m₂)
    (hCursor : s₁.heapCursor ≤ s₂.heapCursor)
    (hSize : s₁.memory.size ≤ s₂.memory.size)
    (hBytes : ∀ hdr, s₁.readLiveHeader addr = .ok hdr →
      ∀ off, addr.value ≤ off → off < addr.value + hdr.allocationBytes.toNat →
        s₂.memory.readByte off = s₁.memory.readByte off) :
    SpecCtorCellRel s₂ m₂ addr cell c := by
  obtain ⟨hdr, hRead, _, _, _, _, _, _, _, hRc⟩ := hRel.header
  have hMin : headerBytes ≤ hdr.allocationBytes.toNat :=
    (MemoryState.PrefixExtension.readLiveHeader_facts s₁ addr hdr hRead).2.2.2.1
  have hRead₂ : s₂.readLiveHeader addr = .ok hdr :=
    readLiveHeader_of_bytes_eq hSize hRead (fun off hLo hHi =>
      hBytes hdr hRead off hLo (by omega))
  exact hRel.of_payload_eq (p := hdr.persistent) (rc := hdr.refCount) hExt hCursor hRead
    hRead₂ hRc (fun off lo hi => hBytes hdr hRead off (by omega) hi)

/-! ## Helper Lemmas for `Spec` Unfolding -/

theorem array_getElem?_setIfInBounds_same {α : Type} (arr : Array α) {i : Nat} (v : α)
    (hi : i < arr.size) :
    (arr.setIfInBounds i v)[i]? = some v := by
  simp [Array.setIfInBounds, hi]

theorem array_getElem?_setIfInBounds_other {α : Type} (arr : Array α) {i j : Nat} (v : α)
    (hne : j ≠ i) :
    (arr.setIfInBounds i v)[j]? = arr[j]? := by
  by_cases hi : i < arr.size
  · simp [Array.setIfInBounds, hi, Ne.symm hne]
  · simp [Array.setIfInBounds, hi]

@[simp] theorem array_size_setIfInBounds {α : Type} (arr : Array α) (i : Nat) (v : α) :
    (arr.setIfInBounds i v).size = arr.size := by
  unfold Array.setIfInBounds
  split <;> simp

theorem spec_live_iff {a : WordSize} {h : Spec.Heap a} {l : Spec.Location}
    {c : Spec.HeapCell a} :
    Spec.live h l = .ok c ↔ h[l]? = some c ∧ c.live = true := by
  unfold Spec.live Spec.need Spec.ensure
  cases hAt : h[l]? with
  | none =>
    simp [Bind.bind, Except.bind]
  | some cell =>
    cases hLive : cell.live with
    | false =>
      constructor
      · intro hOk; simp [hLive, Bind.bind, Except.bind] at hOk
      · rintro ⟨hEq, hCL⟩; cases hEq; rw [hLive] at hCL; contradiction
    | true =>
      constructor
      · intro hOk
        simp only [hLive, ↓reduceIte, Bind.bind, Except.bind, pure, Except.pure, Except.ok.injEq] at hOk
        subst hOk; exact ⟨rfl, hLive⟩
      · rintro ⟨hEq, _⟩
        cases hEq
        simp [hLive, Bind.bind, Except.bind, pure, Except.pure]

theorem spec_ctorAt_iff {a : WordSize} {h : Spec.Heap a} {v : Spec.Value a}
    {c : Spec.Constructor a} :
    Spec.ctorAt h v = .ok c ↔
      ∃ l cell, v = .object (.heap l) ∧ h[l]? = some cell ∧ cell.live = true ∧
        cell.object = .ctor c := by
  constructor
  · intro hCtor
    unfold Spec.ctorAt Spec.need at hCtor
    cases v with
    | scalar _ => simp [Spec.Value.loc?, Bind.bind, Except.bind] at hCtor
    | erased => simp [Spec.Value.loc?, Bind.bind, Except.bind] at hCtor
    | object ref =>
      cases ref with
      | tagged _ _ => simp [Spec.Value.loc?, Bind.bind, Except.bind] at hCtor
      | heap l =>
        simp only [Spec.Value.loc?, Bind.bind, Except.bind] at hCtor
        cases hLv : Spec.live h l with
        | error e => rw [hLv] at hCtor; contradiction
        | ok cell =>
          rw [hLv] at hCtor
          dsimp only at hCtor
          obtain ⟨hAt, hLive⟩ := spec_live_iff.mp hLv
          cases hObj : cell.object with
          | ctor c' =>
            rw [hObj] at hCtor
            simp only [pure, Except.pure, Except.ok.injEq] at hCtor
            subst hCtor
            exact ⟨l, cell, rfl, hAt, hLive, hObj⟩
          | _ => rw [hObj] at hCtor; contradiction
  · rintro ⟨l, cell, rfl, hAt, hLive, hObj⟩
    unfold Spec.ctorAt Spec.need
    simp only [Spec.Value.loc?, Bind.bind, Except.bind]
    rw [spec_live_iff.mpr ⟨hAt, hLive⟩]
    dsimp only
    rw [hObj]
    rfl

theorem header_not_promotedTag_of_constructor {hdr : Header}
    (hKind : hdr.kind = .constructor) :
    hdr.isPromotedTag = false := by
  unfold Header.isPromotedTag
  rw [hKind]
  have hNe : (ObjectKind.constructor == ObjectKind.natural) = false := by decide
  simp [hNe]

/-! ## 1. Constructor Allocation & Bounded Heap Exhaustion Bridge -/

/-- Bounds implied by `Spec.layoutFits .bits32 .leanC info = true` when `info.isRef = true`. -/
theorem layoutFits_bits32_ref_bounds {info : LCNF.CtorInfo}
    (hFits : Spec.layoutFits .bits32 .leanC info = true)
    (hRef : info.isRef = true) :
    ¬ ((info.size = 0 ∧ info.usize = 0) ∧ info.ssize = 0) ∧
    info.cidx < UInt32.size ∧
    info.size < UInt32.size ∧
    info.usize < UInt32.size ∧
    info.ssize < UInt32.size := by
  unfold Spec.layoutFits at hFits
  rw [ite_eq_left_iff.mpr (fun hn => absurd hRef hn)] at hFits
  simp only [Bool.and_eq_true, ObjectLayoutLimits.leanC, WordSize.wordBytes] at hFits
  have hTag : info.cidx ≤ 243 := of_decide_eq_true hFits.1.1
  have hSize : info.size ≤ 255 := of_decide_eq_true hFits.1.2
  have hScalar : info.usize * 4 + info.ssize ≤ 1023 := of_decide_eq_true hFits.2
  have hNonEmpty : ¬ ((info.size = 0 ∧ info.usize = 0) ∧ info.ssize = 0) := by
    intro ⟨⟨h1, h2⟩, h3⟩
    unfold LCNF.CtorInfo.isRef at hRef
    simp [h1, h2, h3] at hRef
  have hU32 : UInt32.size = 4294967296 := rfl
  refine ⟨hNonEmpty, by omega, by omega, by omega, by omega⟩

/-- Exact allocation refinement for `Spec.alloc` / `Spec.tag` against
`Concrete.allocateConstructor`. Handles both immediate tagged nullary
constructors (`info.isRef = false`, zero `PromotedTag`) and heap-allocated
constructors (`info.isRef = true`). -/
theorem spec_allocCtor_refines
    {h : Spec.Heap .bits32} {state : MemoryState} {addrMap : AddrMap}
    (hRel : SpecHeapRel h state addrMap)
    (info : LCNF.CtorInfo)
    (fields : Array Word32) (specFields : Array (Spec.Value .bits32))
    (hFits : Spec.layoutFits .bits32 .leanC info = true)
    (hArity : fields.size = info.size)
    (hSpecArity : specFields.size = info.size)
    (hFieldRel : ∀ (i : Nat) (v : Spec.Value .bits32),
      specFields[i]? = some v →
      ∃ w, fields[i]? = some w ∧ SpecObjectRel addrMap w v)
    {state' : MemoryState} {resWord : Word32}
    (hAlloc : allocateConstructor state info fields = .ok (state', resWord)) :
    if info.isRef then
      let ctor : Spec.Constructor .bits32 :=
        ⟨info.cidx, specFields, Array.replicate info.usize none, Array.replicate info.ssize none⟩
      let (h', specVal) := Spec.alloc h (.ctor ctor)
      let addrMap' := addrMap.extend h.size resWord
      addrMap.Extends addrMap' ∧
      SpecHeapRel h' state' addrMap' ∧
      SpecValueRel addrMap' (.word32 resWord) specVal
    else
      ∃ b : info.cidx ≤ WordSize.bits32.maxTaggedPayload,
        state' = state ∧
        resWord = Word32.encodeImmediate info.cidx b ∧
        SpecHeapRel h state' addrMap ∧
        SpecValueRel addrMap (.word32 resWord) (.object (.tagged info.cidx b)) := by
  by_cases hRef : info.isRef = true
  · simp only [hRef, ↓reduceIte]
    obtain ⟨hNonEmpty, hTagLt, hSizeLt, hUSizeLt, hScalarLt⟩ :=
      layoutFits_bits32_ref_bounds hFits hRef
    let layout := ConstructorLayout.ofInfo info
    have hLayoutMin : headerBytes ≤ layout.allocationBytes := by
      dsimp only [layout, ConstructorLayout.ofInfo]
      exact Nat.le_trans (by omega) (align8_ge _)
    have hLayoutAligned : align8 layout.allocationBytes = layout.allocationBytes :=
      align8_eq_of_mod_eq_zero _ (by simpa [target, layout] using
        ConstructorLayout.ofInfo_allocation_aligned info)
    have hAllocEq :
        align8 (headerBytes + (layout.allocationBytes - headerBytes)) = layout.allocationBytes := by
      rw [Nat.add_sub_of_le hLayoutMin, hLayoutAligned]
    obtain ⟨middle, hObjAlloc, hFieldWrite, hCursorEq⟩ :=
      allocateConstructor_nonempty_decompose state state' info fields resWord
        hArity hNonEmpty hTagLt hSizeLt hUSizeLt hScalarLt hAlloc
    have hPrefix : state.PrefixExtension state' :=
      allocateConstructor_nonempty_prefixExtension state state' info fields resWord
        hRel.frontier hArity hNonEmpty hTagLt hSizeLt hUSizeLt hScalarLt hAlloc
    have hFieldsEnd : objectFieldAddress resWord.value fields.toList.length ≤
        resWord.value + align8 (headerBytes + (layout.allocationBytes - headerBytes)) := by
      rw [hAllocEq]
      simp [objectFieldAddress, target, layout, ConstructorLayout.ofInfo, hArity]
      have hAl := align8_ge (headerBytes + target.semanticSlotBytes * (info.size + info.usize) + info.ssize)
      simp [target] at hAl
      omega
    obtain ⟨hFinalValid, hFreshHdr, hFieldPost, _⟩ :=
      hRel.frontier.allocateObject_writeObjectFields hObjAlloc hFieldsEnd hFieldWrite
    have hListEq : state'.released = middle.released :=
      (Keeps.allocateConstructor _ hAlloc).trans (Keeps.allocateObject _ hObjAlloc).symm
    have hStateEq : ({ middle with memory := state'.memory } : MemoryState) = state' := by
      cases middle; cases state'; simp_all
    have hFrontier' : state'.FrontierInvariant := by simpa [hStateEq] using hFinalValid
    have hFreshAddr : resWord.value = state.heapCursor :=
      hRel.frontier.allocateObject_address hObjAlloc
    have hFreshExtent : state'.heapCursor = resWord.value + layout.allocationBytes := by
      rw [hCursorEq, MemoryState.allocateObject_extent hObjAlloc, hAllocEq]
    have hFreshRead : state'.readLiveHeader resWord = .ok
        (Header.forAllocation .constructor layout.allocationBytes false
          (UInt32.ofNat info.cidx) (UInt32.ofNat info.size)
          (UInt32.ofNat info.usize) (UInt32.ofNat info.ssize)) := by
      rw [← hStateEq]
      simpa [layout, hAllocEq] using hFreshHdr
    have hFreshFacts :=
      MemoryState.PrefixExtension.readLiveHeader_facts state' resWord _ hFreshRead
    have hFreshHeap : resWord.classify = .heap := hFreshFacts.1
    obtain ⟨rawMid, hRawAlloc, _, _, _⟩ :=
      MemoryState.allocateObject_header state middle .constructor
        (layout.allocationBytes - headerBytes) false
        (UInt32.ofNat info.cidx) (UInt32.ofNat info.size)
        (UInt32.ofNat info.usize) (UInt32.ofNat info.ssize) resWord hObjAlloc
    have hRawPost := MemoryState.allocate_spec state rawMid
      (align8 (headerBytes + (layout.allocationBytes - headerBytes))) resWord hRawAlloc
    have hLayoutLt : layout.allocationBytes < UInt32.size := by
      have hEnd := hRawPost.endWithinAddressSpace
      rw [align8_align8, hAllocEq] at hEnd
      have hPos : 0 < resWord.value := by rw [hFreshAddr]; exact hRel.cursorPos
      change layout.allocationBytes < 4294967296
      have hEnd' : resWord.value + layout.allocationBytes ≤ 4294967296 := hEnd
      omega
    have hAllocBytesToNat :
        (UInt32.ofNat layout.allocationBytes).toNat = layout.allocationBytes :=
      UInt32.toNat_ofNat_of_lt' hLayoutLt
    let ctor : Spec.Constructor .bits32 :=
      ⟨info.cidx, specFields, Array.replicate info.usize none, Array.replicate info.ssize none⟩
    let addrMap' : AddrMap := addrMap.extend h.size resWord
    have hFreshLoc : addrMap h.size = none := by
      cases hm : addrMap h.size with
      | none => rfl
      | some a =>
        exact absurd (hRel.domainBound h.size a hm) (Nat.lt_irrefl _)
    have hExt : addrMap.Extends addrMap' := addrMap.extend_extends h.size resWord hFreshLoc
    have hCtorBytes : specCtorAllocationBytes ctor = layout.allocationBytes := by
      simp [specCtorAllocationBytes, ctor, layout, ConstructorLayout.ofInfo, hSpecArity]
    have hFreshCtorHdr :=
      readConstructorHeader_eq_ok_of_readLiveHeader state' resWord _ hFreshRead rfl
    have hFreshCellRel : SpecCtorCellRel state' addrMap' resWord { object := .ctor ctor } ctor := by
      refine {
        header := ⟨Header.forAllocation .constructor layout.allocationBytes false
            (UInt32.ofNat info.cidx) (UInt32.ofNat info.size)
            (UInt32.ofNat info.usize) (UInt32.ofNat info.ssize),
          hFreshRead, rfl,
          by simp [Header.forAllocation, hAllocBytesToNat, hCtorBytes],
          by simp [Header.forAllocation, hAllocBytesToNat, hFreshExtent],
          by simp [Header.forAllocation, ctor, UInt32.toNat_ofNat_of_lt' hTagLt],
          by simp [Header.forAllocation, ctor, hSpecArity, UInt32.toNat_ofNat_of_lt' hSizeLt],
          by simp [Header.forAllocation, ctor, UInt32.toNat_ofNat_of_lt' hUSizeLt],
          by simp [Header.forAllocation, ctor, UInt32.toNat_ofNat_of_lt' hScalarLt],
          SpecRcRel.fresh _ _ rfl rfl rfl rfl rfl⟩
        objectFields := ?_
        usizeFields := ?_
        scalarBytes := ?_ }
      · intro i v hv
        obtain ⟨w, hw, hObjRel⟩ := hFieldRel i v hv
        have hi : i < info.size := by
          have := (Array.getElem?_eq_some_iff.mp hv).1
          simpa [ctor, hSpecArity] using this
        have hListAt : fields.toList[i]? = some w := by simpa using hw
        have hReadW : state'.memory.readWord32 (objectFieldAddress resWord.value i) = .ok w := by
          simpa [Nat.zero_add] using hFieldPost.fieldAt i w hListAt
        refine ⟨w, ?_, hObjRel.mono hExt⟩
        unfold readObjectField
        rw [hFreshCtorHdr]
        simp only [Bind.bind, Except.bind, Header.forAllocation,
          UInt32.toNat_ofNat_of_lt' hSizeLt, hi, ↓reduceIte]
        simpa [objectFieldAddress, liftMemory] using congrArg liftMemory hReadW
      · intro i u hu
        simp [ctor, Array.getElem?_replicate] at hu
      · intro off b hb
        simp [ctor, Array.getElem?_replicate] at hb
    change addrMap.Extends addrMap' ∧
      SpecHeapRel (h.push { object := .ctor ctor }) state' addrMap' ∧
      SpecValueRel addrMap' (.word32 resWord) (.object (.heap h.size))
    refine ⟨hExt, ?_, SpecValueRel.heap h.size resWord (by simp [addrMap']) hFreshHeap⟩
    refine {
      frontier := hFrontier'
      cursorPos := Nat.lt_of_lt_of_le hRel.cursorPos hPrefix.cursor
      domainBound := ?_
      liveMapped := ?_
      disjoint := ?_ }
    · intro l a hm
      by_cases heq : l = h.size
      · simp [heq]
      · dsimp only [addrMap'] at hm
        rw [AddrMap.extend_other addrMap resWord heq] at hm
        have hBound : l < h.size := hRel.domainBound l a hm
        rw [Array.size_push]
        exact Nat.lt_succ_of_lt hBound
    · intro l cell hAt hLive
      by_cases heq : l = h.size
      · subst heq
        simp only [Array.getElem?_push, ↓reduceIte, Option.some.injEq] at hAt
        subst hAt
        exact ⟨resWord, by simp [addrMap'], hFreshHeap, hFreshCellRel⟩
      · have hLt : l < h.size := by
          have hBound : l < h.size + 1 := by
            simpa [Array.size_push] using (Array.getElem?_eq_some_iff.mp hAt).1
          exact Nat.lt_of_le_of_ne (Nat.lt_succ_iff.mp hBound) heq
        have hAtOld : h[l]? = some cell := by
          rw [Array.getElem?_push_lt hLt] at hAt
          rw [Array.getElem?_eq_getElem hLt]
          exact hAt
        obtain ⟨a, hm, hHeapA, hObj⟩ := hRel.liveMapped l cell hAtOld hLive
        refine ⟨a, by dsimp only [addrMap']; rw [AddrMap.extend_other addrMap resWord heq]; exact hm, hHeapA, ?_⟩
        cases hObjEq : cell.object <;> simp [hObjEq] at hObj ⊢
        exact hObj.of_bytes_eq hExt hPrefix.cursor hPrefix.memorySize (fun hdrOld hReadOld off hLo hHi => by
          obtain ⟨hdr0, hRead0, _, _, hExt0, _⟩ := hObj.header
          rw [hReadOld] at hRead0; cases hRead0
          exact hPrefix.readByte off (by omega))
    · intro l₁ l₂ c₁ c₂ a₁ a₂ hdr₁ hdr₂ hNe h₁ hLive₁ h₂ hLive₂ hm₁ hm₂ hRead₁ hRead₂
      have hOldCell : ∀ l cell a hdr, l ≠ h.size →
          (h.push { object := .ctor ctor })[l]? = some cell → cell.live = true →
          addrMap' l = some a → state'.readLiveHeader a = .ok hdr →
          h[l]? = some cell ∧ addrMap l = some a ∧ state.readLiveHeader a = .ok hdr ∧
          a.value + hdr.allocationBytes.toNat ≤ state.heapCursor := by
        intro l cell a hdr hNeSize hAt hLive hm hRead
        have hLt : l < h.size := by
          have hBound : l < h.size + 1 := by
            simpa [Array.size_push] using (Array.getElem?_eq_some_iff.mp hAt).1
          exact Nat.lt_of_le_of_ne (Nat.lt_succ_iff.mp hBound) hNeSize
        have hAtOld : h[l]? = some cell := by
          rw [Array.getElem?_push_lt hLt] at hAt
          rw [Array.getElem?_eq_getElem hLt]
          exact hAt
        dsimp only [addrMap'] at hm
        rw [AddrMap.extend_other addrMap resWord hNeSize] at hm
        obtain ⟨a', hm', _, hObj⟩ := hRel.liveMapped l cell hAtOld hLive
        rw [hm] at hm'; cases hm'
        cases hObjEq : cell.object <;> simp [hObjEq] at hObj
        obtain ⟨hdr0, hRead0, _, _, hExt0, _⟩ := hObj.header
        have hMin0 : headerBytes ≤ hdr0.allocationBytes.toNat :=
          (MemoryState.PrefixExtension.readLiveHeader_facts state a hdr0 hRead0).2.2.2.1
        have hRead0' := hPrefix.readLiveHeader_eq_ok a hdr0 (by omega) hRead0
        rw [hRead] at hRead0'; cases hRead0'
        exact ⟨hAtOld, hm, hRead0, hExt0⟩
      by_cases h1Eq : l₁ = h.size
      · subst h1Eq
        have h2Ne : l₂ ≠ h.size := Ne.symm hNe
        obtain ⟨_, _, _, hExt₂⟩ := hOldCell l₂ c₂ a₂ hdr₂ h2Ne h₂ hLive₂ hm₂ hRead₂
        simp [addrMap'] at hm₁; subst hm₁
        right; omega
      · by_cases h2Eq : l₂ = h.size
        · subst h2Eq
          obtain ⟨_, _, _, hExt₁⟩ := hOldCell l₁ c₁ a₁ hdr₁ h1Eq h₁ hLive₁ hm₁ hRead₁
          simp [addrMap'] at hm₂; subst hm₂
          left; omega
        · obtain ⟨hAt₁, hm₁', hRead₁', _⟩ := hOldCell l₁ c₁ a₁ hdr₁ h1Eq h₁ hLive₁ hm₁ hRead₁
          obtain ⟨hAt₂, hm₂', hRead₂', _⟩ := hOldCell l₂ c₂ a₂ hdr₂ h2Eq h₂ hLive₂ hm₂ hRead₂
          exact hRel.disjoint l₁ l₂ c₁ c₂ a₁ a₂ hdr₁ hdr₂ hNe hAt₁ hLive₁ hAt₂ hLive₂
            hm₁' hm₂' hRead₁' hRead₂'
  · have hNotRef : info.isRef = false := Bool.eq_false_iff.mpr hRef
    simp only [hNotRef, Bool.false_eq_true, ↓reduceIte]
    unfold Spec.layoutFits at hFits
    rw [hNotRef] at hFits
    simp only [Bool.false_eq_true, ↓reduceIte, decide_eq_true_eq] at hFits
    have hEmpty : info.size = 0 ∧ info.usize = 0 ∧ info.ssize = 0 := by
      unfold LCNF.CtorInfo.isRef at hNotRef
      simp only [Bool.or_eq_false_iff, decide_eq_false_iff_not] at hNotRef
      omega
    have hTagLt : info.cidx < UInt32.size := by
      have : WordSize.bits32.maxTaggedPayload = 2147483647 := rfl
      have : UInt32.size = 4294967296 := rfl
      omega
    have hTagToNat : (UInt32.ofNat info.cidx).toNat = info.cidx :=
      UInt32.toNat_ofNat_of_lt' hTagLt
    have hU64ToNat : (UInt64.ofNat info.cidx).toNat = info.cidx := by
      have : WordSize.bits32.maxTaggedPayload = 2147483647 := rfl
      have : UInt64.size = 18446744073709551616 := rfl
      exact UInt64.toNat_ofNat_of_lt' (by omega)
    have hFitsImm : info.cidx ≤ maxImmediatePayload := by simpa using hFits
    have hLayoutFits : Spec.layoutFits WordSize.bits32 ObjectLayoutLimits.leanC info = true := by
      unfold Spec.layoutFits
      rw [hNotRef]
      simpa only [Bool.false_eq_true, ↓reduceIte, decide_eq_true_eq] using hFits
    have hAllocEq : allocateConstructor state info fields =
        .ok (state, Word32.encodeImmediate info.cidx hFitsImm) := by
      unfold allocateConstructor
      rw [ite_eq_left_iff.mpr (fun hn => absurd hArity hn)]
      rw [uint32Field_eq_ok "constructor tag" info.cidx hTagLt]
      simp only [Bind.bind, Except.bind, hEmpty.1, hEmpty.2.1, hEmpty.2.2,
        decide_true, Bool.and_self, ↓reduceIte, hTagToNat]
      rw [if_pos hLayoutFits]
      unfold encodeTagged
      have hFitsU64 : (UInt64.ofNat info.cidx).toNat ≤ maxImmediatePayload := by
        simpa [hU64ToNat] using hFitsImm
      simp only [hFitsU64, ↓reduceDIte]
      congr 1
      have hWordEq : Word32.encodeImmediate (UInt64.ofNat info.cidx).toNat hFitsU64 =
          Word32.encodeImmediate info.cidx hFitsImm := by
        simp [Word32.encodeImmediate, hU64ToNat]
      rw [hWordEq]
    rw [hAllocEq] at hAlloc
    have hPair := Except.ok.inj hAlloc
    have hSt : state' = state := (congrArg Prod.fst hPair).symm
    have hW : resWord = Word32.encodeImmediate info.cidx hFits := (congrArg Prod.snd hPair).symm
    refine ⟨hFits, hSt, hW, ?_, ?_⟩
    · rw [hSt]; exact hRel
    · exact hW ▸ SpecValueRel.tagged info.cidx hFits

/-- Constructive success of `allocateConstructor` whenever remaining 32-bit
address-space headroom covers `(ConstructorLayout.ofInfo info).allocationBytes`. -/
theorem spec_allocCtor_eq_ok_of_capacity
    {h : Spec.Heap .bits32} {state : MemoryState} {addrMap : AddrMap}
    (hRel : SpecHeapRel h state addrMap)
    (info : LCNF.CtorInfo) (fields : Array Word32)
    (hFits : Spec.layoutFits .bits32 .leanC info = true)
    (hRef : info.isRef = true)
    (hArity : fields.size = info.size)
    (hRoom : state.heapCursor + (ConstructorLayout.ofInfo info).allocationBytes ≤ wordModulus) :
    ∃ state' addr, allocateConstructor state info fields = .ok (state', addr) := by
  obtain ⟨hNonEmpty, hTagLt, hSizeLt, hUSizeLt, hScalarLt⟩ :=
    layoutFits_bits32_ref_bounds hFits hRef
  have hLayoutAligned :
      align8 (ConstructorLayout.ofInfo info).allocationBytes =
        (ConstructorLayout.ofInfo info).allocationBytes :=
    align8_eq_of_mod_eq_zero _ (by simpa [target] using
      ConstructorLayout.ofInfo_allocation_aligned info)
  exact hRel.frontier.allocateConstructor_nonempty_eq_ok_of_capacity info fields hArity
    hNonEmpty hTagLt hSizeLt hUSizeLt hScalarLt
    { cursorPositive := hRel.cursorPos
      endWithinAddressSpace := by simpa [hLayoutAligned] using hRoom }

/-- Exact exhaustion characterization: when remaining 32-bit linear-memory
headroom is smaller than `(ConstructorLayout.ofInfo info).allocationBytes`,
`allocateConstructor` fails cleanly with `.target (.addressSpaceExhausted requestedEnd)`. -/
theorem spec_allocCtor_eq_exhausted_of_no_capacity
    {h : Spec.Heap .bits32} {state : MemoryState} {addrMap : AddrMap}
    (hRel : SpecHeapRel h state addrMap)
    (info : LCNF.CtorInfo) (fields : Array Word32)
    (hFits : Spec.layoutFits .bits32 .leanC info = true)
    (hRef : info.isRef = true)
    (hArity : fields.size = info.size)
    (hNoRoom : wordModulus < state.heapCursor + (ConstructorLayout.ofInfo info).allocationBytes) :
    allocateConstructor state info fields =
      .error (.target (.addressSpaceExhausted
        (state.heapCursor + (ConstructorLayout.ofInfo info).allocationBytes))) := by
  obtain ⟨hNonEmpty, hTagLt, hSizeLt, hUSizeLt, hScalarLt⟩ :=
    layoutFits_bits32_ref_bounds hFits hRef
  let layout := ConstructorLayout.ofInfo info
  have hLayoutMin : headerBytes ≤ layout.allocationBytes := by
    dsimp only [layout, ConstructorLayout.ofInfo]
    exact Nat.le_trans (by omega) (align8_ge _)
  have hLayoutAligned : align8 layout.allocationBytes = layout.allocationBytes :=
    align8_eq_of_mod_eq_zero _ (by simpa [target, layout] using
      ConstructorLayout.ofInfo_allocation_aligned info)
  have hCursorAligned : align8 state.heapCursor = state.heapCursor :=
    align8_eq_of_mod_eq_zero _ (by simpa [target] using hRel.frontier.cursorAligned)
  have hAllocEq :
      align8 (headerBytes + (layout.allocationBytes - headerBytes)) = layout.allocationBytes := by
    rw [Nat.add_sub_of_le hLayoutMin, hLayoutAligned]
  have hAllocErr :
      state.allocateObject .constructor (layout.allocationBytes - headerBytes) false
        (UInt32.ofNat info.cidx) (UInt32.ofNat info.size)
        (UInt32.ofNat info.usize) (UInt32.ofNat info.ssize) =
        .error (.addressSpaceExhausted (state.heapCursor + layout.allocationBytes)) := by
    unfold MemoryState.allocateObject MemoryState.allocate
    dsimp only
    rw [hAllocEq, hLayoutAligned, hCursorAligned]
    rw [ite_eq_right_iff.mpr (fun hLt => absurd hLt (Nat.not_lt.mpr hLayoutMin))]
    rw [ite_eq_left_iff.mpr (fun hn => absurd hNoRoom hn)]
    rfl
  unfold allocateConstructor
  rw [ite_eq_left_iff.mpr (fun hn => absurd hArity hn)]
  rw [uint32Field_eq_ok "constructor tag" info.cidx hTagLt]
  simp only [Bind.bind, Except.bind]
  have hNotAllZero : ¬ ((info.size = 0 ∧ info.usize = 0) ∧ info.ssize = 0) := hNonEmpty
  rw [ite_eq_right_iff.mpr (fun hAll => by
    simp only [Bool.and_eq_true, decide_eq_true_eq] at hAll
    exact absurd hAll hNotAllZero)]
  rw [uint32Field_eq_ok "object-field count" info.size hSizeLt,
      uint32Field_eq_ok "usize-field count" info.usize hUSizeLt,
      uint32Field_eq_ok "scalar byte count" info.ssize hScalarLt]
  change (do
    let (state, address) ← liftMemory <|
      state.allocateObject .constructor (layout.allocationBytes - headerBytes) false
        (UInt32.ofNat info.cidx) (UInt32.ofNat info.size)
        (UInt32.ofNat info.usize) (UInt32.ofNat info.ssize)
    let memory ← liftMemory <| writeObjectFields state.memory address.value 0 fields.toList
    return ({ state with memory }, address)) = _
  rw [hAllocErr]
  rfl

/-- Target `ValidCut` witness for a reached concrete heap-memory exhaustion at
`(state, trace, world, stepIndex)`: asserts that `ev` is a genuine `.heapMemory`
exhaustion witness matching an actually failing `allocateConstructor` at `state`. -/
def SpecAllocExhaustedCut (state : MemoryState) (info : LCNF.CtorInfo)
    (fields : Array Word32) (preTrace : Array (Spec.Event .bits32))
    (preWorld stepIndex : Nat)
    (trace : Array (Spec.Event .bits32)) (world : Nat)
    (ev : ExhaustionWitness) : Prop :=
  trace = preTrace ∧
  world = preWorld ∧
  ev.kind = .heapMemory ∧
  ev.stepIndex = stepIndex ∧
  ev.requested = (ConstructorLayout.ofInfo info).allocationBytes ∧
  ev.available = wordModulus - state.heapCursor ∧
  ∃ requestedEnd,
    allocateConstructor state info fields =
      .error (.target (.addressSpaceExhausted requestedEnd))

/-- Whenever `Concrete.allocateConstructor` fails with
`.target (.addressSpaceExhausted requestedEnd)` from a valid `SpecHeapRel` state,
constructs a concrete `Fir.Compiler.ExhaustionWitness` for `.heapMemory` at the
exact pre-allocation `(trace, world)`, satisfying `SpecAllocExhaustedCut` and
`Fir.Compiler.Behavior.Refines` against any source outcome extending `(trace, world)`. -/
theorem spec_allocCtor_exhausted_validCut
    {h : Spec.Heap .bits32} {state : MemoryState} {addrMap : AddrMap}
    (hRel : SpecHeapRel h state addrMap)
    (info : LCNF.CtorInfo) (fields : Array Word32)
    (hFits : Spec.layoutFits .bits32 .leanC info = true)
    (hRef : info.isRef = true)
    (hArity : fields.size = info.size)
    {requestedEnd : Nat}
    (hExhausted : allocateConstructor state info fields =
      .error (.target (.addressSpaceExhausted requestedEnd)))
    (preTrace : Array (Spec.Event .bits32)) (preWorld stepIndex : Nat) :
    ∃ ev : ExhaustionWitness,
      ev.kind = .heapMemory ∧
      ev.requested = (ConstructorLayout.ofInfo info).allocationBytes ∧
      ev.available = wordModulus - state.heapCursor ∧
      SpecAllocExhaustedCut state info fields preTrace preWorld stepIndex
        preTrace preWorld ev ∧
      ∀ (sBeh : Spec.Outcome .bits32),
        (match sBeh with
         | .terminates sTrace sWorld _
         | .definedFail sTrace sWorld _
         | .silentDiverges sTrace sWorld =>
             TracePrefixRel Eq preTrace sTrace ∧
             (preTrace.size = sTrace.size → preWorld = sWorld)
         | .reacts sStream => StreamPrefixRel Eq preTrace sStream
         | .goesWrong sTrace => TracePrefixRel Eq preTrace sTrace
         | .exhausted _ _ e => Empty.elim e) →
        Behavior.Refines Eq Eq
          (SpecAllocExhaustedCut state info fields preTrace preWorld stepIndex)
          (.exhausted preTrace preWorld ev) sBeh := by
  have hNoRoom :
      wordModulus < state.heapCursor + (ConstructorLayout.ofInfo info).allocationBytes := by
    by_cases hLe : state.heapCursor + (ConstructorLayout.ofInfo info).allocationBytes ≤ wordModulus
    · exfalso
      obtain ⟨state', addr, hOk⟩ :=
        spec_allocCtor_eq_ok_of_capacity hRel info fields hFits hRef hArity hLe
      rw [hOk] at hExhausted
      contradiction
    · omega
  have hPosReq : 0 < (ConstructorLayout.ofInfo info).allocationBytes := by
    have hMin : headerBytes ≤ (ConstructorLayout.ofInfo info).allocationBytes := by
      simp only [ConstructorLayout.ofInfo]
      exact Nat.le_trans (by omega) (align8_ge _)
    have : 0 < headerBytes := by decide
    omega
  have hExceeded : wordModulus - state.heapCursor <
      (ConstructorLayout.ofInfo info).allocationBytes := by
    omega
  let ev : ExhaustionWitness := {
    kind := .heapMemory
    operation := "allocateConstructor"
    stepIndex := stepIndex
    requested := (ConstructorLayout.ofInfo info).allocationBytes
    available := wordModulus - state.heapCursor
    exceeded := hExceeded }
  have hCut : SpecAllocExhaustedCut state info fields preTrace preWorld stepIndex
      preTrace preWorld ev :=
    ⟨rfl, rfl, rfl, rfl, rfl, rfl, requestedEnd, hExhausted⟩
  refine ⟨ev, rfl, rfl, rfl, hCut, ?_⟩
  intro sBeh hPre
  cases sBeh with
  | terminates sTrace sWorld sRes =>
    exact ⟨hCut, hPre.1, hPre.2⟩
  | definedFail sTrace sWorld sFail =>
    exact ⟨hCut, hPre.1, hPre.2⟩
  | silentDiverges sTrace sWorld =>
    exact ⟨hCut, hPre.1, hPre.2⟩
  | reacts sStream =>
    exact ⟨hCut, hPre⟩
  | goesWrong sTrace =>
    exact ⟨hCut, Or.inl hPre⟩
  | exhausted _ _ e =>
    exact Empty.elim e

/-- Complete dichotomy for heap constructor allocation: either succeeds and
refines `Spec.alloc`, or hits `.addressSpaceExhausted` and yields a concrete
`.heapMemory` `ExhaustionWitness`. -/
theorem spec_allocCtor_dichotomy
    {h : Spec.Heap .bits32} {state : MemoryState} {addrMap : AddrMap}
    (hRel : SpecHeapRel h state addrMap)
    (info : LCNF.CtorInfo) (fields : Array Word32) (specFields : Array (Spec.Value .bits32))
    (hFits : Spec.layoutFits .bits32 .leanC info = true)
    (hRef : info.isRef = true)
    (hArity : fields.size = info.size)
    (hSpecArity : specFields.size = info.size)
    (hFieldRel : ∀ (i : Nat) (v : Spec.Value .bits32),
      specFields[i]? = some v →
      ∃ w, fields[i]? = some w ∧ SpecObjectRel addrMap w v)
    (preTrace : Array (Spec.Event .bits32)) (preWorld stepIndex : Nat) :
    (∃ state' addr,
      allocateConstructor state info fields = .ok (state', addr) ∧
      let ctor : Spec.Constructor .bits32 :=
        ⟨info.cidx, specFields, Array.replicate info.usize none, Array.replicate info.ssize none⟩
      let (h', specVal) := Spec.alloc h (.ctor ctor)
      let addrMap' := addrMap.extend h.size addr
      addrMap.Extends addrMap' ∧
      SpecHeapRel h' state' addrMap' ∧
      SpecValueRel addrMap' (.word32 addr) specVal) ∨
    (∃ requestedEnd ev,
      allocateConstructor state info fields =
        .error (.target (.addressSpaceExhausted requestedEnd)) ∧
      ev.kind = .heapMemory ∧
      SpecAllocExhaustedCut state info fields preTrace preWorld stepIndex
        preTrace preWorld ev) := by
  by_cases hRoom :
      state.heapCursor + (ConstructorLayout.ofInfo info).allocationBytes ≤ wordModulus
  · left
    obtain ⟨state', addr, hOk⟩ :=
      spec_allocCtor_eq_ok_of_capacity hRel info fields hFits hRef hArity hRoom
    have hStep := spec_allocCtor_refines hRel info fields specFields hFits hArity hSpecArity
      hFieldRel hOk
    simp only [hRef, ↓reduceIte] at hStep
    exact ⟨state', addr, hOk, hStep⟩
  · right
    have hNoRoom :
        wordModulus < state.heapCursor + (ConstructorLayout.ofInfo info).allocationBytes := by
      omega
    have hErr := spec_allocCtor_eq_exhausted_of_no_capacity hRel info fields hFits hRef hArity hNoRoom
    obtain ⟨ev, hKind, _, _, hCut, _⟩ :=
      spec_allocCtor_exhausted_validCut hRel info fields hFits hRef hArity hErr
        preTrace preWorld stepIndex
    exact ⟨_, ev, hErr, hKind, hCut⟩

/-! ## 2. Constructor Projections (`oproj`, `uproj`, `sproj`) -/

/-- `oproj`: reading an object field from a related heap constructor returns a
related `SpecValueRel` / `SpecObjectRel` word. -/
theorem spec_oproj_refines
    {h : Spec.Heap .bits32} {state : MemoryState} {addrMap : AddrMap}
    (hRel : SpecHeapRel h state addrMap)
    {objWord : Word32} {objVal : Spec.Value .bits32}
    (hValRel : SpecValueRel addrMap (.word32 objWord) objVal)
    {c : Spec.Constructor .bits32} (hCtor : Spec.ctorAt h objVal = .ok c)
    {i : Nat} {fieldVal : Spec.Value .bits32}
    (hAt : c.objectFields[i]? = some fieldVal) :
    ∃ fieldWord : Word32,
      readObjectField state objWord i = .ok fieldWord ∧
      SpecObjectRel addrMap fieldWord fieldVal ∧
      SpecValueRel addrMap (.word32 fieldWord) fieldVal := by
  obtain ⟨l, cell, hObjEq, hCellAt, hLive, hObjCtor⟩ := spec_ctorAt_iff.mp hCtor
  subst hObjEq
  cases hValRel with
  | heap _ _ hMap _ =>
    obtain ⟨c', hCtorEq, hCellRel⟩ := hRel.liveCtor hCellAt hLive hMap
    rw [hObjCtor] at hCtorEq; cases hCtorEq
    obtain ⟨w, hRead, hObjRel⟩ := hCellRel.objectFields i fieldVal hAt
    exact ⟨w, hRead, hObjRel, hObjRel.toValueRel⟩

/-- `uproj`: reading an initialized `USize` field from a related heap constructor
via `Concrete.readUSizeSlot` returns the exact related Pure Wasm32 `word32`. -/
theorem spec_uproj_refines
    {h : Spec.Heap .bits32} {state : MemoryState} {addrMap : AddrMap}
    (hRel : SpecHeapRel h state addrMap)
    {objWord : Word32} {objVal : Spec.Value .bits32}
    (hValRel : SpecValueRel addrMap (.word32 objWord) objVal)
    {c : Spec.Constructor .bits32} (hCtor : Spec.ctorAt h objVal = .ok c)
    {slot idx : Nat} (hIdx : c.usizeIndex slot = .ok idx)
    {u : Spec.USizeVal .bits32} (hAt : c.usizeFields[idx]? = some (some u)) :
    readUSizeSlot state objWord slot = .ok (UInt32.ofBitVec u) ∧
    SpecValueRel addrMap (.word32 (Word32.ofUInt32 (UInt32.ofBitVec u))) (.scalar (.usize u)) := by
  obtain ⟨l, cell, hObjEq, hCellAt, hLive, hObjCtor⟩ := spec_ctorAt_iff.mp hCtor
  subst hObjEq
  cases hValRel with
  | heap _ _ hMap _ =>
    obtain ⟨c', hCtorEq, hCellRel⟩ := hRel.liveCtor hCellAt hLive hMap
    rw [hObjCtor] at hCtorEq; cases hCtorEq
    obtain ⟨hdr, hHdrRead, hKind, _, _, _, hAux1, hAux2, _, _⟩ := hCellRel.header
    have hCtorHdr := readConstructorHeader_eq_ok_of_readLiveHeader state objWord hdr hHdrRead hKind
    unfold Spec.Constructor.usizeIndex Spec.ensure at hIdx
    split at hIdx
    · rename_i hCond
      simp only [Bool.and_eq_true, decide_eq_true_eq] at hCond
      simp only [Bind.bind, Except.bind, pure, Except.pure, Except.ok.injEq] at hIdx
      subst hIdx
      have hReadField := hCellRel.usizeFields (slot - c.objectFields.size) u hAt
      refine ⟨?_, SpecValueRel.usize u⟩
      unfold readUSizeSlot
      rw [hCtorHdr]
      simp only [Bind.bind, Except.bind, hAux1, hAux2, hCond.1, hCond.2, decide_true,
        Bool.and_self, ↓reduceIte]
      exact hReadField
    · contradiction

/-- Checked Pure Wasm32 scalar projection dispatcher over `ScalarType`. -/
def readScalarField (state : MemoryState) (obj : Word32) (slot off : Nat) :
    ScalarType → Except ConcreteError ConcreteValue
  | .uint8 => (readScalarUInt8Field state obj slot off).map (fun v => .word32 (Word32.ofUInt8 v))
  | .uint16 => (readScalarUInt16Field state obj slot off).map (fun v => .word32 (Word32.ofUInt16 v))
  | .uint32 => (readScalarUInt32Field state obj slot off).map (fun v => .word32 (Word32.ofUInt32 v))
  | .uint64 => (readScalarUInt64Field state obj slot off).map ConcreteValue.word64
  | .float32 => (readScalarUInt32Field state obj slot off).map ConcreteValue.float32
  | .float => (readScalarUInt64Field state obj slot off).map ConcreteValue.float64
  | .usize => .error (.source (.scalarFieldMissing slot off))

/-- Checked Pure Wasm32 scalar write dispatcher over `ScalarType`. -/
def writeScalarField (state : MemoryState) (obj : Word32) (slot off : Nat)
    (cv : ConcreteValue) (ty : ScalarType) : Except ConcreteError MemoryState :=
  match cv, ty with
  | .word32 w, .uint8 => writeScalarUInt8Field state obj slot off (UInt8.ofNat w.value)
  | .word32 w, .uint16 => writeScalarUInt16Field state obj slot off (UInt16.ofNat w.value)
  | .word32 w, .uint32 => writeScalarUInt32Field state obj slot off (UInt32.ofNat w.value)
  | .word64 v, .uint64 => writeScalarUInt64Field state obj slot off v
  | .float32 bits, .float32 => writeScalarUInt32Field state obj slot off bits
  | .float64 bits, .float => writeScalarUInt64Field state obj slot off bits
  | _, _ => .error (.source (.scalarFieldMissing slot off))

/-! ### Little-Endian Byte-Assembly Bridges for `sproj` and `sset` -/

private def yieldRangeLoop {α : Type} (body : Nat → α → Spec.Exec α) :
    Nat → Nat → α → Spec.Exec α
  | 0, _, a => .ok a
  | k + 1, i, a => do
      let a' ← body i a
      yieldRangeLoop body k (i + 1) a'

private theorem forIn_range'_yield {α : Type} (body : Nat → α → Spec.Exec α) :
    ∀ (k s : Nat) (acc : α),
      forIn (List.range' s k) acc (fun i a => do let a' ← body i a; pure (ForInStep.yield a')) =
        yieldRangeLoop body k s acc := by
  intro k
  induction k with
  | zero => intro s acc; rfl
  | succ k ih =>
    intro s acc
    simp only [List.range'_succ, List.forIn_cons, Bind.bind, Except.bind, yieldRangeLoop]
    cases hStep : body s acc with
    | error e => rfl
    | ok a' => exact ih (s + 1) a'

private theorem spec_ctor_width_decompose {c : Spec.Constructor .bits32}
    {slot off n : Nat} {ty : ScalarType}
    (hWidth : c.width slot off ty = .ok n) :
    n = ty.byteWidth .bits32 ∧
    ty ≠ .usize ∧
    slot = c.objectFields.size + c.usizeFields.size ∧
    off + n ≤ c.scalarBytes.size := by
  unfold Spec.Constructor.width Spec.ensure at hWidth
  dsimp only at hWidth
  split at hWidth
  · rename_i hCond
    simp only [Bool.and_eq_true, beq_iff_eq, decide_eq_true_eq] at hCond
    have hNotU : ty ≠ .usize := by
      intro heq; subst heq; exact Bool.noConfusion hCond.1.1
    simp only [Bind.bind, Except.bind, pure, Except.pure, Except.ok.injEq] at hWidth
    exact ⟨hWidth.symm, hNotU, hCond.1.2, hWidth ▸ hCond.2⟩
  · simp [Bind.bind, Except.bind] at hWidth

private theorem specRead_loop_decompose {c : Spec.Constructor .bits32}
    {slot off : Nat} {ty : ScalarType} {sv : Spec.ScalarValue .bits32}
    (hRead : c.read slot off ty = .ok sv) :
    let n := ty.byteWidth .bits32
    ty ≠ .usize ∧
    slot = c.objectFields.size + c.usizeFields.size ∧
    off + n ≤ c.scalarBytes.size ∧
    ∃ bits,
      yieldRangeLoop (fun i acc => do
        let b ← Spec.need (← Spec.need c.scalarBytes[off + i]?)
        pure (acc + b.toNat * 256 ^ i)) n 0 0 = .ok bits ∧
      sv = .ofBits bits ty := by
  unfold Spec.Constructor.read at hRead
  cases hW : c.width slot off ty with
  | error e => rw [hW] at hRead; contradiction
  | ok n =>
    rw [hW] at hRead
    obtain ⟨hNEq, hNotU, hSlot, hFit⟩ := spec_ctor_width_decompose hW
    subst hNEq
    simp only [Bind.bind, Except.bind] at hRead
    let body : Nat → Nat → Spec.Exec Nat := fun i acc => do
      let b ← Spec.need (← Spec.need c.scalarBytes[off + i]?)
      pure (acc + b.toNat * 256 ^ i)
    have hBodyEq : (fun i (__s : Nat) => do
        let __do_lift ← Spec.need c.scalarBytes[off + i]?
        let b ← Spec.need __do_lift
        pure (ForInStep.yield (__s + b.toNat * 256 ^ i))) =
        (fun i acc => do let a' ← body i acc; pure (ForInStep.yield a')) := by
      funext i acc
      dsimp only [body, Bind.bind, Except.bind, pure, Except.pure]
      cases h1 : Spec.need c.scalarBytes[off + i]? with
      | error _ => simp
      | ok ob => cases h2 : Spec.need ob <;> simp [h2]
    have hRangeEq :
        forIn [:ty.byteWidth .bits32] 0 (fun i __s => do
          let __do_lift ← Spec.need c.scalarBytes[off + i]?
          let b ← Spec.need __do_lift
          pure (ForInStep.yield (__s + b.toNat * 256 ^ i))) =
        yieldRangeLoop body (ty.byteWidth .bits32) 0 0 := by
      rw [hBodyEq]
      simpa using forIn_range'_yield body (ty.byteWidth .bits32) 0 0
    change (do
      let __s ← forIn [:ty.byteWidth .bits32] 0 (fun i __s => do
        let __do_lift ← Spec.need c.scalarBytes[off + i]?
        let b ← Spec.need __do_lift
        pure (ForInStep.yield (__s + b.toNat * 256 ^ i)))
      pure (Spec.ScalarValue.ofBits __s ty)) = .ok sv at hRead
    rw [hRangeEq] at hRead
    cases hLoop : yieldRangeLoop body (ty.byteWidth .bits32) 0 0 with
    | error e => rw [hLoop] at hRead; contradiction
    | ok bits =>
      rw [hLoop] at hRead
      simp only [Bind.bind, Except.bind, pure, Except.pure, Except.ok.injEq] at hRead
      exact ⟨hNotU, hSlot, hFit, bits, hLoop, hRead.symm⟩

private theorem specRead_bytes_1 {c : Spec.Constructor .bits32} {slot off : Nat} {ty : ScalarType}
    {sv : Spec.ScalarValue .bits32}
    (hW : ty.byteWidth .bits32 = 1)
    (hRead : c.read slot off ty = .ok sv) :
    ty ≠ .usize ∧ slot = c.objectFields.size + c.usizeFields.size ∧ off + 1 ≤ c.scalarBytes.size ∧
    ∃ b0, c.scalarBytes[off]? = some (some b0) ∧ sv = .ofBits b0.toNat ty := by
  obtain ⟨hNotU, hSlot, hFit, bits, hLoop, hSv⟩ := specRead_loop_decompose hRead
  rw [hW] at hFit hLoop
  simp only [yieldRangeLoop, Bind.bind, Except.bind, pure, Except.pure, Nat.add_zero] at hLoop
  cases h0 : c.scalarBytes[off]? with
  | none => simp [Spec.need, h0] at hLoop
  | some ob0 => cases ob0 with
    | none => simp [Spec.need, h0] at hLoop
    | some b0 =>
      simp [Spec.need, h0] at hLoop
      subst hLoop
      exact ⟨hNotU, hSlot, hFit, b0, rfl, hSv⟩

private theorem specRead_bytes_2 {c : Spec.Constructor .bits32} {slot off : Nat} {ty : ScalarType}
    {sv : Spec.ScalarValue .bits32}
    (hW : ty.byteWidth .bits32 = 2)
    (hRead : c.read slot off ty = .ok sv) :
    ty ≠ .usize ∧ slot = c.objectFields.size + c.usizeFields.size ∧ off + 2 ≤ c.scalarBytes.size ∧
    ∃ b0 b1,
      c.scalarBytes[off]? = some (some b0) ∧
      c.scalarBytes[off + 1]? = some (some b1) ∧
      sv = .ofBits (b0.toNat + b1.toNat * 256) ty := by
  obtain ⟨hNotU, hSlot, hFit, bits, hLoop, hSv⟩ := specRead_loop_decompose hRead
  rw [hW] at hFit hLoop
  simp only [yieldRangeLoop, Bind.bind, Except.bind, pure, Except.pure, Nat.add_zero] at hLoop
  cases h0 : c.scalarBytes[off]? with
  | none => simp [Spec.need, h0] at hLoop
  | some ob0 => cases ob0 with
    | none => simp [Spec.need, h0] at hLoop
    | some b0 =>
      simp only [Spec.need, h0, Nat.pow_zero, Nat.mul_one, Nat.zero_add] at hLoop
      cases h1 : c.scalarBytes[off + 1]? with
      | none => simp [h1] at hLoop
      | some ob1 => cases ob1 with
        | none => simp [h1] at hLoop
        | some b1 =>
          simp [h1] at hLoop
          subst hLoop
          exact ⟨hNotU, hSlot, hFit, b0, b1, rfl, rfl, hSv⟩

private theorem specRead_bytes_4 {c : Spec.Constructor .bits32} {slot off : Nat} {ty : ScalarType}
    {sv : Spec.ScalarValue .bits32}
    (hW : ty.byteWidth .bits32 = 4)
    (hRead : c.read slot off ty = .ok sv) :
    ty ≠ .usize ∧ slot = c.objectFields.size + c.usizeFields.size ∧ off + 4 ≤ c.scalarBytes.size ∧
    ∃ b0 b1 b2 b3,
      c.scalarBytes[off]? = some (some b0) ∧
      c.scalarBytes[off + 1]? = some (some b1) ∧
      c.scalarBytes[off + 2]? = some (some b2) ∧
      c.scalarBytes[off + 3]? = some (some b3) ∧
      sv = .ofBits (b0.toNat + b1.toNat * 256 + b2.toNat * 65536 + b3.toNat * 16777216) ty := by
  obtain ⟨hNotU, hSlot, hFit, bits, hLoop, hSv⟩ := specRead_loop_decompose hRead
  rw [hW] at hFit hLoop
  simp only [yieldRangeLoop, Bind.bind, Except.bind, pure, Except.pure, Nat.add_zero] at hLoop
  cases h0 : c.scalarBytes[off]? with
  | none => simp [Spec.need, h0] at hLoop
  | some ob0 => cases ob0 with
    | none => simp [Spec.need, h0] at hLoop
    | some b0 =>
      simp only [Spec.need, h0, Nat.pow_zero, Nat.mul_one, Nat.zero_add] at hLoop
      cases h1 : c.scalarBytes[off + 1]? with
      | none => simp [h1] at hLoop
      | some ob1 => cases ob1 with
        | none => simp [h1] at hLoop
        | some b1 =>
          simp only [h1, Nat.pow_one] at hLoop
          cases h2 : c.scalarBytes[off + 2]? with
          | none => simp [h2] at hLoop
          | some ob2 => cases ob2 with
            | none => simp [h2] at hLoop
            | some b2 =>
              simp only [h2] at hLoop
              cases h3 : c.scalarBytes[off + 3]? with
              | none => simp [h3] at hLoop
              | some ob3 => cases ob3 with
                | none => simp [h3] at hLoop
                | some b3 =>
                  simp [h3] at hLoop
                  subst hLoop
                  exact ⟨hNotU, hSlot, hFit, b0, b1, b2, b3, rfl, rfl, rfl, rfl, hSv⟩

private theorem specRead_bytes_8 {c : Spec.Constructor .bits32} {slot off : Nat} {ty : ScalarType}
    {sv : Spec.ScalarValue .bits32}
    (hW : ty.byteWidth .bits32 = 8)
    (hRead : c.read slot off ty = .ok sv) :
    ty ≠ .usize ∧ slot = c.objectFields.size + c.usizeFields.size ∧ off + 8 ≤ c.scalarBytes.size ∧
    ∃ b0 b1 b2 b3 b4 b5 b6 b7,
      c.scalarBytes[off]? = some (some b0) ∧
      c.scalarBytes[off + 1]? = some (some b1) ∧
      c.scalarBytes[off + 2]? = some (some b2) ∧
      c.scalarBytes[off + 3]? = some (some b3) ∧
      c.scalarBytes[off + 4]? = some (some b4) ∧
      c.scalarBytes[off + 5]? = some (some b5) ∧
      c.scalarBytes[off + 6]? = some (some b6) ∧
      c.scalarBytes[off + 7]? = some (some b7) ∧
      sv = .ofBits (b0.toNat + b1.toNat * 256 + b2.toNat * 65536 + b3.toNat * 16777216 +
        (b4.toNat + b5.toNat * 256 + b6.toNat * 65536 + b7.toNat * 16777216) * 4294967296) ty := by
  obtain ⟨hNotU, hSlot, hFit, bits, hLoop, hSv⟩ := specRead_loop_decompose hRead
  rw [hW] at hFit hLoop
  simp only [yieldRangeLoop, Bind.bind, Except.bind, pure, Except.pure, Nat.add_zero] at hLoop
  cases h0 : c.scalarBytes[off]? with
  | none => simp [Spec.need, h0] at hLoop
  | some ob0 => cases ob0 with
    | none => simp [Spec.need, h0] at hLoop
    | some b0 =>
      simp only [Spec.need, h0, Nat.pow_zero, Nat.mul_one, Nat.zero_add] at hLoop
      cases h1 : c.scalarBytes[off + 1]? with
      | none => simp [h1] at hLoop
      | some ob1 => cases ob1 with
        | none => simp [h1] at hLoop
        | some b1 =>
          simp only [h1, Nat.pow_one] at hLoop
          cases h2 : c.scalarBytes[off + 2]? with
          | none => simp [h2] at hLoop
          | some ob2 => cases ob2 with
            | none => simp [h2] at hLoop
            | some b2 =>
              simp only [h2] at hLoop
              cases h3 : c.scalarBytes[off + 3]? with
              | none => simp [h3] at hLoop
              | some ob3 => cases ob3 with
                | none => simp [h3] at hLoop
                | some b3 =>
                  simp only [h3] at hLoop
                  cases h4 : c.scalarBytes[off + 4]? with
                  | none => simp [h4] at hLoop
                  | some ob4 => cases ob4 with
                    | none => simp [h4] at hLoop
                    | some b4 =>
                      simp only [h4] at hLoop
                      cases h5 : c.scalarBytes[off + 5]? with
                      | none => simp [h5] at hLoop
                      | some ob5 => cases ob5 with
                        | none => simp [h5] at hLoop
                        | some b5 =>
                          simp only [h5] at hLoop
                          cases h6 : c.scalarBytes[off + 6]? with
                          | none => simp [h6] at hLoop
                          | some ob6 => cases ob6 with
                            | none => simp [h6] at hLoop
                            | some b6 =>
                              simp only [h6] at hLoop
                              cases h7 : c.scalarBytes[off + 7]? with
                              | none => simp [h7] at hLoop
                              | some ob7 => cases ob7 with
                                | none => simp [h7] at hLoop
                                | some b7 =>
                                  simp only [h7, Except.ok.injEq] at hLoop
                                  refine ⟨hNotU, hSlot, hFit,
                                    b0, b1, b2, b3, b4, b5, b6, b7,
                                    rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, ?_⟩
                                  rw [hSv, ← hLoop]
                                  congr 1
                                  omega

private theorem uint16_of_bytes_eq (b0 b1 : UInt8) :
    b0.toUInt16 + b1.toUInt16 * 256 = (b0.toNat + b1.toNat * 256).toUInt16 := by
  apply UInt16.toNat_inj.mp
  have h0 := b0.toNat_lt
  have h1 := b1.toNat_lt
  simp only [UInt16.toNat_add, UInt16.toNat_mul, UInt8.toNat_toUInt16,
    UInt16.toNat_ofNat', UInt16.reduceToNat, Nat.toUInt16]
  omega

private theorem uint32_of_bytes_eq (b0 b1 b2 b3 : UInt8) :
    b0.toUInt32 + b1.toUInt32 * 256 + b2.toUInt32 * 65536 + b3.toUInt32 * 16777216 =
      (b0.toNat + b1.toNat * 256 + b2.toNat * 65536 + b3.toNat * 16777216).toUInt32 := by
  apply UInt32.toNat_inj.mp
  have h0 := b0.toNat_lt
  have h1 := b1.toNat_lt
  have h2 := b2.toNat_lt
  have h3 := b3.toNat_lt
  simp only [UInt32.toNat_add, UInt32.toNat_mul, UInt8.toNat_toUInt32,
    UInt32.toNat_ofNat', UInt32.reduceToNat, Nat.toUInt32]
  omega

private theorem uint64_of_bytes_eq (b0 b1 b2 b3 b4 b5 b6 b7 : UInt8) :
    let lo := b0.toUInt32 + b1.toUInt32 * 256 + b2.toUInt32 * 65536 + b3.toUInt32 * 16777216
    let hi := b4.toUInt32 + b5.toUInt32 * 256 + b6.toUInt32 * 65536 + b7.toUInt32 * 16777216
    lo.toUInt64 + hi.toUInt64 * 4294967296 =
      (b0.toNat + b1.toNat * 256 + b2.toNat * 65536 + b3.toNat * 16777216 +
        (b4.toNat + b5.toNat * 256 + b6.toNat * 65536 + b7.toNat * 16777216) * 4294967296).toUInt64 := by
  apply UInt64.toNat_inj.mp
  have h0 := b0.toNat_lt; have h1 := b1.toNat_lt; have h2 := b2.toNat_lt; have h3 := b3.toNat_lt
  have h4 := b4.toNat_lt; have h5 := b5.toNat_lt; have h6 := b6.toNat_lt; have h7 := b7.toNat_lt
  simp only [UInt64.toNat_add, UInt64.toNat_mul, UInt32.toNat_toUInt64,
    UInt32.toNat_add, UInt32.toNat_mul, UInt8.toNat_toUInt32,
    UInt64.toNat_ofNat', UInt32.reduceToNat, UInt64.reduceToNat,
    Nat.toUInt64]
  omega

/-- `sproj`: reading any initialized scalar field (`uint8`, `uint16`, `uint32`,
`uint64`, `float32`, `float`) from a related heap constructor returns the exact
related `ConcreteValue`. -/
theorem spec_sproj_refines
    {h : Spec.Heap .bits32} {state : MemoryState} {addrMap : AddrMap}
    (hRel : SpecHeapRel h state addrMap)
    {objWord : Word32} {objVal : Spec.Value .bits32}
    (hValRel : SpecValueRel addrMap (.word32 objWord) objVal)
    {c : Spec.Constructor .bits32} (hCtor : Spec.ctorAt h objVal = .ok c)
    {slot off : Nat} {ty : ScalarType} {sv : Spec.ScalarValue .bits32}
    (hRead : c.read slot off ty = .ok sv) :
    ∃ cv : ConcreteValue,
      readScalarField state objWord slot off ty = .ok cv ∧
      SpecValueRel addrMap cv (.scalar sv) := by
  obtain ⟨l, cell, hObjEq, hCellAt, hLive, hObjCtor⟩ := spec_ctorAt_iff.mp hCtor
  subst hObjEq
  cases hValRel with
  | heap _ _ hMap _ =>
    obtain ⟨c', hCtorEq, hCellRel⟩ := hRel.liveCtor hCellAt hLive hMap
    rw [hObjCtor] at hCtorEq; cases hCtorEq
    obtain ⟨hdr, hHdrRead, hKind, _, _, _, hAux1, hAux2, hAux3, _⟩ := hCellRel.header
    have hCtorHdr := readConstructorHeader_eq_ok_of_readLiveHeader state objWord hdr hHdrRead hKind
    cases ty with
    | usize =>
      obtain ⟨hNotU, _⟩ := specRead_loop_decompose hRead
      exact absurd rfl hNotU
    | uint8 =>
      obtain ⟨_, hSlot, hFit, b0, hb0, hSv⟩ := specRead_bytes_1 rfl hRead
      have hScalarAddr : scalarFieldAddress objWord hdr slot off 1 =
          .ok (objWord.value + headerBytes + target.semanticSlotBytes * slot + off) := by
        unfold scalarFieldAddress
        simp [hSlot, hAux1, hAux2, hAux3, hFit]; rfl
      have hByte0 := hCellRel.scalarBytes off b0 hb0
      have hRead8 : readScalarUInt8Field state objWord slot off = .ok b0 := by
        unfold readScalarUInt8Field
        rw [hCtorHdr]
        simp only [Bind.bind, Except.bind]
        rw [hScalarAddr]
        simp only [liftMemory]
        rw [hSlot, hByte0]
      have hSvEq : sv = .uint8 b0 := by
        rw [hSv]; simp [Spec.ScalarValue.ofBits]
      refine ⟨.word32 (Word32.ofUInt8 b0), ?_, hSvEq ▸ SpecValueRel.uint8 b0⟩
      simp [readScalarField, hRead8, Except.map]
    | uint16 =>
      obtain ⟨_, hSlot, hFit, b0, b1, hb0, hb1, hSv⟩ := specRead_bytes_2 rfl hRead
      have hScalarAddr : scalarFieldAddress objWord hdr slot off 2 =
          .ok (objWord.value + headerBytes + target.semanticSlotBytes * slot + off) := by
        unfold scalarFieldAddress
        simp [hSlot, hAux1, hAux2, hAux3, hFit]; rfl
      have hByte0 := hCellRel.scalarBytes off b0 hb0
      have hByte1 : state.memory.readByte
          (objWord.value + headerBytes +
            target.semanticSlotBytes * (c.objectFields.size + c.usizeFields.size) + off + 1) =
          .ok b1 := by
        simpa [Nat.add_assoc] using hCellRel.scalarBytes (off + 1) b1 hb1
      let v16 := b0.toUInt16 + b1.toUInt16 * 256
      have hRead16 : readScalarUInt16Field state objWord slot off = .ok v16 := by
        unfold readScalarUInt16Field
        rw [hCtorHdr]
        simp only [Bind.bind, Except.bind]
        rw [hScalarAddr]
        simp only [Bind.bind, Except.bind, liftMemory, LinearMemory.readUInt16]
        rw [hSlot, hByte0, hByte1]; rfl
      have hSvEq : sv = .uint16 v16 := by
        rw [hSv]; simp only [Spec.ScalarValue.ofBits, v16, uint16_of_bytes_eq]
      refine ⟨.word32 (Word32.ofUInt16 v16), ?_, hSvEq ▸ SpecValueRel.uint16 v16⟩
      simp [readScalarField, hRead16, Except.map]
    | uint32 =>
      obtain ⟨_, hSlot, hFit, b0, b1, b2, b3, hb0, hb1, hb2, hb3, hSv⟩ := specRead_bytes_4 rfl hRead
      have hScalarAddr : scalarFieldAddress objWord hdr slot off 4 =
          .ok (objWord.value + headerBytes + target.semanticSlotBytes * slot + off) := by
        unfold scalarFieldAddress
        simp [hSlot, hAux1, hAux2, hAux3, hFit]; rfl
      let v32 := b0.toUInt32 + b1.toUInt32 * 256 + b2.toUInt32 * 65536 + b3.toUInt32 * 16777216
      have hB0 := hCellRel.scalarBytes off b0 hb0
      have hB1 : state.memory.readByte (objWord.value + headerBytes +
          target.semanticSlotBytes * (c.objectFields.size + c.usizeFields.size) + off + 1) = .ok b1 := by
        simpa [Nat.add_assoc] using hCellRel.scalarBytes (off + 1) b1 hb1
      have hB2 : state.memory.readByte (objWord.value + headerBytes +
          target.semanticSlotBytes * (c.objectFields.size + c.usizeFields.size) + off + 2) = .ok b2 := by
        simpa [Nat.add_assoc] using hCellRel.scalarBytes (off + 2) b2 hb2
      have hB3 : state.memory.readByte (objWord.value + headerBytes +
          target.semanticSlotBytes * (c.objectFields.size + c.usizeFields.size) + off + 3) = .ok b3 := by
        simpa [Nat.add_assoc] using hCellRel.scalarBytes (off + 3) b3 hb3
      have hRead32 : readScalarUInt32Field state objWord slot off = .ok v32 := by
        unfold readScalarUInt32Field
        rw [hCtorHdr]
        simp only [Bind.bind, Except.bind]
        rw [hScalarAddr]
        simp only [Bind.bind, Except.bind, liftMemory, LinearMemory.readUInt32]
        rw [hSlot, hB0, hB1, hB2, hB3]; rfl
      have hSvEq : sv = .uint32 v32 := by
        rw [hSv]; simp only [Spec.ScalarValue.ofBits, v32, uint32_of_bytes_eq]
      refine ⟨.word32 (Word32.ofUInt32 v32), ?_, hSvEq ▸ SpecValueRel.uint32 v32⟩
      simp [readScalarField, hRead32, Except.map]
    | float32 =>
      obtain ⟨_, hSlot, hFit, b0, b1, b2, b3, hb0, hb1, hb2, hb3, hSv⟩ := specRead_bytes_4 rfl hRead
      have hScalarAddr : scalarFieldAddress objWord hdr slot off 4 =
          .ok (objWord.value + headerBytes + target.semanticSlotBytes * slot + off) := by
        unfold scalarFieldAddress
        simp [hSlot, hAux1, hAux2, hAux3, hFit]; rfl
      let v32 := b0.toUInt32 + b1.toUInt32 * 256 + b2.toUInt32 * 65536 + b3.toUInt32 * 16777216
      have hB0 := hCellRel.scalarBytes off b0 hb0
      have hB1 : state.memory.readByte (objWord.value + headerBytes +
          target.semanticSlotBytes * (c.objectFields.size + c.usizeFields.size) + off + 1) = .ok b1 := by
        simpa [Nat.add_assoc] using hCellRel.scalarBytes (off + 1) b1 hb1
      have hB2 : state.memory.readByte (objWord.value + headerBytes +
          target.semanticSlotBytes * (c.objectFields.size + c.usizeFields.size) + off + 2) = .ok b2 := by
        simpa [Nat.add_assoc] using hCellRel.scalarBytes (off + 2) b2 hb2
      have hB3 : state.memory.readByte (objWord.value + headerBytes +
          target.semanticSlotBytes * (c.objectFields.size + c.usizeFields.size) + off + 3) = .ok b3 := by
        simpa [Nat.add_assoc] using hCellRel.scalarBytes (off + 3) b3 hb3
      have hRead32 : readScalarUInt32Field state objWord slot off = .ok v32 := by
        unfold readScalarUInt32Field
        rw [hCtorHdr]
        simp only [Bind.bind, Except.bind]
        rw [hScalarAddr]
        simp only [Bind.bind, Except.bind, liftMemory, LinearMemory.readUInt32]
        rw [hSlot, hB0, hB1, hB2, hB3]; rfl
      have hSvEq : sv = .float32 v32 := by
        rw [hSv]; simp only [Spec.ScalarValue.ofBits, v32, uint32_of_bytes_eq]
      refine ⟨.float32 v32, ?_, hSvEq ▸ SpecValueRel.float32 v32⟩
      simp [readScalarField, hRead32, Except.map]
    | uint64 =>
      obtain ⟨_, hSlot, hFit, b0, b1, b2, b3, b4, b5, b6, b7,
        hb0, hb1, hb2, hb3, hb4, hb5, hb6, hb7, hSv⟩ := specRead_bytes_8 rfl hRead
      have hScalarAddr : scalarFieldAddress objWord hdr slot off 8 =
          .ok (objWord.value + headerBytes + target.semanticSlotBytes * slot + off) := by
        unfold scalarFieldAddress
        simp [hSlot, hAux1, hAux2, hAux3, hFit]; rfl
      let lo := b0.toUInt32 + b1.toUInt32 * 256 + b2.toUInt32 * 65536 + b3.toUInt32 * 16777216
      let hi := b4.toUInt32 + b5.toUInt32 * 256 + b6.toUInt32 * 65536 + b7.toUInt32 * 16777216
      let v64 := lo.toUInt64 + hi.toUInt64 * 4294967296
      have hB : ∀ k (bk : UInt8), c.scalarBytes[off + k]? = some (some bk) →
          state.memory.readByte (objWord.value + headerBytes +
            target.semanticSlotBytes * (c.objectFields.size + c.usizeFields.size) + off + k) = .ok bk := by
        intro k bk hbk
        simpa [Nat.add_assoc] using hCellRel.scalarBytes (off + k) bk hbk
      have hReadLo : state.memory.readUInt32 (objWord.value + headerBytes +
          target.semanticSlotBytes * (c.objectFields.size + c.usizeFields.size) + off) = .ok lo := by
        unfold LinearMemory.readUInt32
        rw [hCellRel.scalarBytes off b0 hb0, hB 1 b1 hb1, hB 2 b2 hb2, hB 3 b3 hb3]; rfl
      have hReadHi : state.memory.readUInt32 (objWord.value + headerBytes +
          target.semanticSlotBytes * (c.objectFields.size + c.usizeFields.size) + off + 4) = .ok hi := by
        unfold LinearMemory.readUInt32
        have h4 := hB 4 b4 hb4
        have h5 : state.memory.readByte (objWord.value + headerBytes +
            target.semanticSlotBytes * (c.objectFields.size + c.usizeFields.size) + off + 4 + 1) = .ok b5 := by
          simpa [Nat.add_assoc] using hB 5 b5 hb5
        have h6 : state.memory.readByte (objWord.value + headerBytes +
            target.semanticSlotBytes * (c.objectFields.size + c.usizeFields.size) + off + 4 + 2) = .ok b6 := by
          simpa [Nat.add_assoc] using hB 6 b6 hb6
        have h7 : state.memory.readByte (objWord.value + headerBytes +
            target.semanticSlotBytes * (c.objectFields.size + c.usizeFields.size) + off + 4 + 3) = .ok b7 := by
          simpa [Nat.add_assoc] using hB 7 b7 hb7
        rw [h4, h5, h6, h7]; rfl
      have hRead64 : readScalarUInt64Field state objWord slot off = .ok v64 := by
        unfold readScalarUInt64Field
        rw [hCtorHdr]
        simp only [Bind.bind, Except.bind]
        rw [hScalarAddr]
        simp only [Bind.bind, Except.bind, liftMemory, LinearMemory.readUInt64]
        rw [hSlot, hReadLo, hReadHi]; rfl
      have hSvEq : sv = .uint64 v64 := by
        rw [hSv]; simp only [Spec.ScalarValue.ofBits, v64, lo, hi, uint64_of_bytes_eq]
      refine ⟨.word64 v64, ?_, hSvEq ▸ SpecValueRel.uint64 v64⟩
      simp [readScalarField, hRead64, Except.map]
    | float =>
      obtain ⟨_, hSlot, hFit, b0, b1, b2, b3, b4, b5, b6, b7,
        hb0, hb1, hb2, hb3, hb4, hb5, hb6, hb7, hSv⟩ := specRead_bytes_8 rfl hRead
      have hScalarAddr : scalarFieldAddress objWord hdr slot off 8 =
          .ok (objWord.value + headerBytes + target.semanticSlotBytes * slot + off) := by
        unfold scalarFieldAddress
        simp [hSlot, hAux1, hAux2, hAux3, hFit]; rfl
      let lo := b0.toUInt32 + b1.toUInt32 * 256 + b2.toUInt32 * 65536 + b3.toUInt32 * 16777216
      let hi := b4.toUInt32 + b5.toUInt32 * 256 + b6.toUInt32 * 65536 + b7.toUInt32 * 16777216
      let v64 := lo.toUInt64 + hi.toUInt64 * 4294967296
      have hB : ∀ k (bk : UInt8), c.scalarBytes[off + k]? = some (some bk) →
          state.memory.readByte (objWord.value + headerBytes +
            target.semanticSlotBytes * (c.objectFields.size + c.usizeFields.size) + off + k) = .ok bk := by
        intro k bk hbk
        simpa [Nat.add_assoc] using hCellRel.scalarBytes (off + k) bk hbk
      have hReadLo : state.memory.readUInt32 (objWord.value + headerBytes +
          target.semanticSlotBytes * (c.objectFields.size + c.usizeFields.size) + off) = .ok lo := by
        unfold LinearMemory.readUInt32
        rw [hCellRel.scalarBytes off b0 hb0, hB 1 b1 hb1, hB 2 b2 hb2, hB 3 b3 hb3]; rfl
      have hReadHi : state.memory.readUInt32 (objWord.value + headerBytes +
          target.semanticSlotBytes * (c.objectFields.size + c.usizeFields.size) + off + 4) = .ok hi := by
        unfold LinearMemory.readUInt32
        have h4 := hB 4 b4 hb4
        have h5 : state.memory.readByte (objWord.value + headerBytes +
            target.semanticSlotBytes * (c.objectFields.size + c.usizeFields.size) + off + 4 + 1) = .ok b5 := by
          simpa [Nat.add_assoc] using hB 5 b5 hb5
        have h6 : state.memory.readByte (objWord.value + headerBytes +
            target.semanticSlotBytes * (c.objectFields.size + c.usizeFields.size) + off + 4 + 2) = .ok b6 := by
          simpa [Nat.add_assoc] using hB 6 b6 hb6
        have h7 : state.memory.readByte (objWord.value + headerBytes +
            target.semanticSlotBytes * (c.objectFields.size + c.usizeFields.size) + off + 4 + 3) = .ok b7 := by
          simpa [Nat.add_assoc] using hB 7 b7 hb7
        rw [h4, h5, h6, h7]; rfl
      have hRead64 : readScalarUInt64Field state objWord slot off = .ok v64 := by
        unfold readScalarUInt64Field
        rw [hCtorHdr]
        simp only [Bind.bind, Except.bind]
        rw [hScalarAddr]
        simp only [Bind.bind, Except.bind, liftMemory, LinearMemory.readUInt64]
        rw [hSlot, hReadLo, hReadHi]; rfl
      have hSvEq : sv = .float v64 := by
        rw [hSv]; simp only [Spec.ScalarValue.ofBits, v64, lo, hi, uint64_of_bytes_eq]
      refine ⟨.float64 v64, ?_, hSvEq ▸ SpecValueRel.float v64⟩
      simp [readScalarField, hRead64, Except.map]

/-! ## 3. Tag Inspection & Discriminator Refinement -/

/-- `readTag` on any related object value (tagged immediate or heap constructor)
returns the exact `Spec.discriminator` tag. -/
theorem spec_readTag_refines
    {h : Spec.Heap .bits32} {state : MemoryState} {addrMap : AddrMap}
    (hRel : SpecHeapRel h state addrMap)
    {objWord : Word32} {ref : Spec.ObjectRef .bits32}
    (hValRel : SpecValueRel addrMap (.word32 objWord) (.object ref))
    {tag : Nat} (hDiscr : Spec.discriminator h (.object ref) = .ok tag) :
    readTag state objWord = .ok (UInt64.ofNat tag) ∧ (UInt64.ofNat tag).toNat = tag := by
  cases hValRel with
  | tagged payload bound =>
    simp [Spec.discriminator] at hDiscr
    subst hDiscr
    have hLt : payload < UInt64.size := by
      have : WordSize.bits32.maxTaggedPayload = 2147483647 := rfl
      have : UInt64.size = 18446744073709551616 := rfl
      omega
    refine ⟨?_, UInt64.toNat_ofNat_of_lt' hLt⟩
    unfold readTag
    rw [classify_encodeImmediate_bits32, decode_encodeImmediate_bits32]
    rfl
  | heap loc _ hMap hHeap =>
    unfold Spec.discriminator at hDiscr
    cases hCtor : Spec.ctorAt h (.object (.heap loc)) with
    | error e => simp [hCtor, Bind.bind, Except.bind] at hDiscr
    | ok c =>
      simp [hCtor, Bind.bind, Except.bind, pure, Except.pure] at hDiscr
      subst hDiscr
      obtain ⟨l', cell, hObjEq, hCellAt, hLive, hObjCtor⟩ := spec_ctorAt_iff.mp hCtor
      cases hObjEq
      obtain ⟨c', hCtorEq, hCellRel⟩ := hRel.liveCtor hCellAt hLive hMap
      rw [hObjCtor] at hCtorEq; cases hCtorEq
      obtain ⟨hdr, hHdrRead, hKind, _, _, hAux0, _, _, _, _⟩ := hCellRel.header
      have hLt : c.tag < UInt64.size := by
        rw [← hAux0]
        have := hdr.aux0.toNat_lt
        have : UInt32.size = 4294967296 := rfl
        have : UInt64.size = 18446744073709551616 := rfl
        omega
      refine ⟨?_, UInt64.toNat_ofNat_of_lt' hLt⟩
      unfold readTag
      rw [hHeap]
      simp only [Bind.bind, Except.bind, liftMemory, hHdrRead, hKind]
      have hEqKind : (ObjectKind.constructor == ObjectKind.constructor) = true := by decide
      simp [hEqKind, hAux0, pure, Except.pure]

/-- Concrete discriminator read: uses `Concrete.readTag` for object lanes and
direct `Word32.value` for narrow scalar lanes (`uint8`, `uint16`, `uint32`). -/
def readDiscriminator (state : MemoryState) (isScalar : Bool)
    (word : Word32) : Except ConcreteError Nat :=
  if isScalar then .ok word.value
  else (readTag state word).map UInt64.toNat

/-- Unified `Spec.discriminator` refinement across all five legal discriminator
forms: tagged immediates, heap constructors, `uint8`, `uint16`, and `uint32`. -/
theorem spec_discriminator_refines
    {h : Spec.Heap .bits32} {state : MemoryState} {addrMap : AddrMap}
    (hRel : SpecHeapRel h state addrMap)
    {word : Word32} {v : Spec.Value .bits32}
    (hValRel : SpecValueRel addrMap (.word32 word) v)
    {tag : Nat} (hDiscr : Spec.discriminator h v = .ok tag) :
    readDiscriminator state (match v with | .scalar _ => true | _ => false) word = .ok tag := by
  cases hValRel with
  | tagged p b =>
    obtain ⟨hTag, hToNat⟩ := spec_readTag_refines hRel (.tagged p b) hDiscr
    simp [readDiscriminator, hTag, Except.map, hToNat]
  | heap l _ hMap hHeap =>
    obtain ⟨hTag, hToNat⟩ := spec_readTag_refines hRel (.heap l word hMap hHeap) hDiscr
    simp [readDiscriminator, hTag, Except.map, hToNat]
  | erased => simp [Spec.discriminator] at hDiscr
  | uint8 n =>
    simp [Spec.discriminator] at hDiscr
    subst hDiscr; simp [readDiscriminator]
  | uint16 n =>
    simp [Spec.discriminator] at hDiscr
    subst hDiscr; simp [readDiscriminator]
  | uint32 n =>
    simp [Spec.discriminator] at hDiscr
    subst hDiscr; simp [readDiscriminator]
  | usize _ => simp [Spec.discriminator] at hDiscr

/-! ## 4. Sticky Reference Counting & Sharing (`isShared`, `inc`, `dec`) -/

/-- A live header and its sticky RC agreement suffice for sharing queries. -/
theorem SpecRcRel.readIsShared_eq
    {state : MemoryState} {objWord : Word32} {cell : Spec.HeapCell .bits32}
    {hdr : Header} (hRc : SpecRcRel hdr cell)
    (hHdrRead : state.readLiveHeader objWord = .ok hdr)
    (hCellLive : cell.live = true) :
    readIsShared state objWord =
      .ok (if (Spec.stickyRcPolicy .bits32).choose cell then 0 else 1) := by
  have hHeap := (MemoryState.PrefixExtension.readLiveHeader_facts state objWord hdr hHdrRead).1
  unfold readIsShared
  rw [hHeap]
  simp only [Bind.bind, Except.bind, liftMemory, hHdrRead, pure, Except.pure, Except.ok.injEq]
  obtain ⟨hPers, hFroz, hCases⟩ := hRc
  rcases hCases with ⟨hCP, hCF, _⟩ | ⟨hCP, hCF⟩ | ⟨hCP, hCF, hPos, _, hRcEq⟩
  · simp [Spec.stickyRcPolicy, Spec.HeapCell.exclusive, hCellLive, hCP, hPers]
  · have hFrozen : hdr.isFrozen = true := by rw [hFroz, hCF]
    have hNe1 : hdr.refCount ≠ 1 := Header.refCount_ne_one_of_isFrozen hFrozen
    simp [Spec.stickyRcPolicy, Spec.HeapCell.exclusive, hCellLive, hCP, hCF, hPers, hNe1]
  · have hPersF : hdr.persistent = false := by rw [hPers, hCP]
    by_cases h1 : cell.rc = 1
    · have hRc1 : hdr.refCount = 1 := by
        apply UInt32.toNat_inj.mp; rw [hRcEq, h1]; rfl
      simp [Spec.stickyRcPolicy, Spec.HeapCell.exclusive, hCellLive, hCP, hCF, h1, hPersF, hRc1]
    · have hNe1 : hdr.refCount ≠ 1 := by
        intro heq
        have : hdr.refCount.toNat = 1 := by rw [heq]; rfl
        omega
      simp [Spec.stickyRcPolicy, Spec.HeapCell.exclusive, hCellLive, hCP, hCF, h1, hPersF, hNe1]

/-- `isShared`: `Concrete.readIsShared` agrees identically with
`Spec.stickyRcPolicy` (`0` iff `!persistent && !frozen && rc == 1`, else `1`),
including sticky-frozen cells (`header.isFrozen = true` → `1`). -/
theorem spec_isShared_refines
    {h : Spec.Heap .bits32} {state : MemoryState} {addrMap : AddrMap}
    (hRel : SpecHeapRel h state addrMap)
    {objWord : Word32} {l : Spec.Location}
    (hValRel : SpecValueRel addrMap (.word32 objWord) (.object (.heap l)))
    {cell : Spec.HeapCell .bits32} (hLive : Spec.live h l = .ok cell) :
    readIsShared state objWord =
      .ok (if (Spec.stickyRcPolicy .bits32).choose cell then 0 else 1) := by
  cases hValRel with
  | heap _ _ hMap hHeap =>
    obtain ⟨hAt, hCellLive⟩ := spec_live_iff.mp hLive
    obtain ⟨c, _, hCellRel⟩ := hRel.liveCtor hAt hCellLive hMap
    obtain ⟨hdr, hHdrRead, _, _, _, _, _, _, _, hRc⟩ := hCellRel.header
    exact hRc.readIsShared_eq hHdrRead hCellLive

/-- Common header-update framing helper for `SpecHeapRel`: replacing the header
of one live cell `l` at `addr` (keeping the same `allocationBytes`) preserves
`FrontierInvariant`, `heapCursor`, and `SpecCtorCellRel` of every other live
cell `l' ≠ l`. -/
private theorem specHeapRel_writeHeader_other
    {h : Spec.Heap .bits32} {state : MemoryState} {addrMap : AddrMap}
    (hRel : SpecHeapRel h state addrMap)
    {l : Spec.Location} {cell : Spec.HeapCell .bits32} {addr : Word32} {hdr newHdr : Header}
    (hAt : h[l]? = some cell) (hLive : cell.live = true)
    (hMap : addrMap l = some addr)
    (hRead : state.readLiveHeader addr = .ok hdr)
    (hExtent : addr.value + hdr.allocationBytes.toNat ≤ state.heapCursor)
    {mem' : LinearMemory}
    (hWrite : newHdr.write state.memory addr = .ok mem') :
    let state' : MemoryState := { state with memory := mem' }
    state'.FrontierInvariant ∧
    mem'.size = state.memory.size ∧
    Header.read mem' addr = .ok newHdr ∧
    (∀ l' cell' a' c',
      l' ≠ l → h[l']? = some cell' → cell'.live = true →
      addrMap l' = some a' → cell'.object = .ctor c' →
      SpecCtorCellRel state' addrMap a' cell' c' ∧
      (∀ hdr', state.readLiveHeader a' = .ok hdr' → state'.readLiveHeader a' = .ok hdr')) := by
  have hFacts := MemoryState.PrefixExtension.readLiveHeader_facts state addr hdr hRead
  have hHdrBefore : addr.value + headerBytes ≤ state.heapCursor := by omega
  have hHdrInBounds : addr.value + headerBytes ≤ state.memory.size :=
    Nat.le_trans hHdrBefore hRel.frontier.cursorInBounds
  have hFrontier' := hRel.frontier.writeHeader hHdrBefore hWrite
  have hSizeEq := Header.write_preserves_size state.memory mem' addr newHdr hHdrInBounds hWrite
  have hNewRead := Header.read_of_write_eq_ok state.memory mem' addr newHdr hHdrInBounds hWrite
  let state' : MemoryState := { state with memory := mem' }
  have hStateMemSize : state.memory.size ≤ state'.memory.size := by
    change state.memory.size ≤ mem'.size; omega
  refine ⟨hFrontier', hSizeEq, hNewRead, ?_⟩
  intro l' cell' a' c' hNe hAt' hLive' hMap' hObj'
  obtain ⟨c'', hEqC, hCellRel'⟩ := hRel.liveCtor hAt' hLive' hMap'
  rw [hObj'] at hEqC; cases hEqC
  have hByteFrame : ∀ hdr', state.readLiveHeader a' = .ok hdr' →
      ∀ off, a'.value ≤ off → off < a'.value + hdr'.allocationBytes.toNat →
        mem'.readByte off = state.memory.readByte off := by
    intro hdr' hRead' off hLo hHi
    have hDisj := hRel.disjoint l' l cell' cell a' addr hdr' hdr hNe hAt' hLive' hAt hLive
      hMap' hMap hRead' hRead
    exact Header.readByte_of_write_eq_ok_other state.memory mem' addr newHdr off hHdrInBounds hWrite
      (by rcases hDisj with hLeft | hRight
          · left; omega
          · right; omega)
  refine ⟨hCellRel'.of_bytes_eq (AddrMap.Extends.refl _) (Nat.le_refl _) hStateMemSize hByteFrame, ?_⟩
  intro hdr' hRead'
  have hMin' := (MemoryState.PrefixExtension.readLiveHeader_facts state a' hdr' hRead').2.2.2.1
  exact readLiveHeader_of_bytes_eq hStateMemSize hRead' (fun off hLo hHi =>
    hByteFrame hdr' hRead' off hLo (by omega))

/-- `inc` / `Spec.retains`: concrete `incrementReference` refines `Spec.retains`
for all object values (`tagged` and `heap`), including persistent/frozen no-ops
and bulk increments saturating past `2^31 - 1` into sticky-frozen state with
ZERO overflow trap. -/
theorem spec_inc_refines
    {h : Spec.Heap .bits32} {state : MemoryState} {addrMap : AddrMap}
    (hRel : SpecHeapRel h state addrMap)
    {objWord : Word32} {ref : Spec.ObjectRef .bits32}
    (hObjRel : SpecObjectRel addrMap objWord (.object ref))
    {n : Nat} {check : Bool} {h' : Spec.Heap .bits32}
    (hRetain : Spec.retains h (.object ref) n check = .ok h') :
    ∃ state' : MemoryState,
      incrementReference state objWord n check = .ok state' ∧
      state'.heapCursor = state.heapCursor ∧
      SpecHeapRel h' state' addrMap := by
  unfold Spec.retains Spec.ensure at hRetain
  split at hRetain
  · rename_i hNPos
    simp only [Bind.bind, Except.bind] at hRetain
    cases hObjRel with
    | tagged payload bound =>
      cases check with
      | false => simp at hRetain
      | true =>
        simp only [↓reduceIte, pure, Except.pure, Except.ok.injEq] at hRetain
        subst hRetain
        refine ⟨state, ?_, rfl, hRel⟩
        unfold incrementReference
        rw [classify_encodeImmediate_bits32]
        rfl
    | heap l _ hMap hHeap =>
      cases hLive : Spec.live h l with
      | error e => simp [hLive] at hRetain
      | ok cell =>
        simp only [hLive, pure, Except.pure, Except.ok.injEq] at hRetain
        subst hRetain
        obtain ⟨hAt, hCellLive⟩ := spec_live_iff.mp hLive
        have hLt : l < h.size := (Array.getElem?_eq_some_iff.mp hAt).1
        obtain ⟨c, hObjCtor, hCellRel⟩ := hRel.liveCtor hAt hCellLive hMap
        obtain ⟨hdr, hHdrRead, hKind, hAllocGe, hExtent, hAux0, hAux1, hAux2, hAux3, hRc⟩ :=
          hCellRel.header
        have hNotPromoted : hdr.isPromotedTag = false := header_not_promotedTag_of_constructor hKind
        obtain ⟨hPers, hFroz, hRcCases⟩ := hRc
        rcases hRcCases with ⟨hCP, hCF, _⟩ | ⟨hCP, hCF⟩ | ⟨hCP, hCF, hPos, hLe, hRcEq⟩
        · -- Persistent cell: no-op on both sides
          have hRetCell : cell.retain n = cell := by
            simp [Spec.HeapCell.retain, hCellLive, hCP]
          have hHeapEq : h.setIfInBounds l (cell.retain n) = h := by
            rw [hRetCell]
            apply Array.ext
            · simp
            · intro i hi1 hi2
              by_cases hieq : i = l
              · subst hieq
                have hSame := array_getElem?_setIfInBounds_same h cell hLt
                rw [Array.getElem?_eq_getElem hi1] at hSame
                have hGet2 := Array.getElem?_eq_getElem hi2
                rw [hAt] at hGet2
                exact (Option.some.inj hSame).trans (Option.some.inj hGet2)
              · have hOther := array_getElem?_setIfInBounds_other h cell hieq
                rw [Array.getElem?_eq_getElem hi1, Array.getElem?_eq_getElem hi2] at hOther
                exact Option.some.inj hOther
          have hPersT : hdr.persistent = true := by rw [hPers, hCP]
          refine ⟨state, ?_, rfl, by rw [hHeapEq]; exact hRel⟩
          unfold incrementReference
          rw [hHeap]
          change (do
            let header ← liftMemory (state.readLiveHeader objWord)
            if header.isPromotedTag = true then
              if check = true then pure state else throw (ConcreteError.source .expectedHeapReference)
            else if header.persistent || header.isFrozen then pure state
            else if header.refCount.toNat + n ≤ stickyRefCountThreshold then
              writeLiveHeader state objWord { header with refCount := UInt32.ofNat (header.refCount.toNat + n) }
            else writeLiveHeader state objWord { header with refCount := frozenRefCount }) = .ok state
          rw [hHdrRead]
          simp [liftMemory, Bind.bind, Except.bind, hNotPromoted, hPersT, pure, Except.pure]
        · -- Already frozen cell: no-op on both sides
          have hRetCell : cell.retain n = cell := by
            simp [Spec.HeapCell.retain, hCellLive, hCF]
          have hHeapEq : h.setIfInBounds l (cell.retain n) = h := by
            rw [hRetCell]
            apply Array.ext
            · simp
            · intro i hi1 hi2
              by_cases hieq : i = l
              · subst hieq
                have hSame := array_getElem?_setIfInBounds_same h cell hLt
                rw [Array.getElem?_eq_getElem hi1] at hSame
                have hGet2 := Array.getElem?_eq_getElem hi2
                rw [hAt] at hGet2
                exact (Option.some.inj hSame).trans (Option.some.inj hGet2)
              · have hOther := array_getElem?_setIfInBounds_other h cell hieq
                rw [Array.getElem?_eq_getElem hi1, Array.getElem?_eq_getElem hi2] at hOther
                exact Option.some.inj hOther
          have hFrozT : hdr.isFrozen = true := by rw [hFroz, hCF]
          refine ⟨state, ?_, rfl, by rw [hHeapEq]; exact hRel⟩
          unfold incrementReference
          rw [hHeap]
          change (do
            let header ← liftMemory (state.readLiveHeader objWord)
            if header.isPromotedTag = true then
              if check = true then pure state else throw (ConcreteError.source .expectedHeapReference)
            else if header.persistent || header.isFrozen then pure state
            else if header.refCount.toNat + n ≤ stickyRefCountThreshold then
              writeLiveHeader state objWord { header with refCount := UInt32.ofNat (header.refCount.toNat + n) }
            else writeLiveHeader state objWord { header with refCount := frozenRefCount }) = .ok state
          rw [hHdrRead]
          simp [liftMemory, Bind.bind, Except.bind, hNotPromoted, hFrozT, pure, Except.pure]
        · -- Finite live cell: exact increment or sticky-freeze saturation
          have hPersF : hdr.persistent = false := by rw [hPers, hCP]
          have hFrozF : hdr.isFrozen = false := by rw [hFroz, hCF]
          have hFacts := MemoryState.PrefixExtension.readLiveHeader_facts state objWord hdr hHdrRead
          have hHdrInBounds : objWord.value + headerBytes ≤ state.memory.size := by omega
          let newRefCount : UInt32 :=
            if hdr.refCount.toNat + n ≤ stickyRefCountThreshold then
              UInt32.ofNat (hdr.refCount.toNat + n)
            else
              frozenRefCount
          let newHdr : Header := { hdr with refCount := newRefCount }
          obtain ⟨mem', hWrite, _⟩ := Header.write_spec state.memory objWord newHdr hHdrInBounds
          let state' : MemoryState := { state with memory := mem' }
          obtain ⟨hFrontier', hSizeEq, hNewHdrRead, hOther⟩ :=
            specHeapRel_writeHeader_other hRel hAt hCellLive hMap hHdrRead hExtent hWrite
          have hNewLiveRead : state'.readLiveHeader objWord = .ok newHdr := by
            unfold MemoryState.readLiveHeader
            simp [state', hHeap, hNewHdrRead, Bind.bind, Except.bind, newHdr,
              hFacts.2.2.1, hFacts.2.2.2.1, hFacts.2.2.2.2.1, hSizeEq, hFacts.2.2.2.2.2]
            rfl
          have hIncOk : incrementReference state objWord n check = .ok state' := by
            unfold incrementReference
            rw [hHeap]
            change (do
              let header ← liftMemory (state.readLiveHeader objWord)
              if header.isPromotedTag = true then
                if check = true then pure state else throw (ConcreteError.source .expectedHeapReference)
              else if header.persistent || header.isFrozen then pure state
              else if header.refCount.toNat + n ≤ stickyRefCountThreshold then
                writeLiveHeader state objWord { header with refCount := UInt32.ofNat (header.refCount.toNat + n) }
              else writeLiveHeader state objWord { header with refCount := frozenRefCount }) = .ok state'
            rw [hHdrRead]
            simp only [liftMemory, Bind.bind, Except.bind, hNotPromoted, hPersF, hFrozF,
              Bool.false_eq_true, Bool.or_self, ↓reduceIte]
            by_cases hFitsRC : hdr.refCount.toNat + n ≤ stickyRefCountThreshold
            · simp only [hFitsRC, ↓reduceIte]
              unfold writeLiveHeader
              have hEqHdr : { hdr with persistent := false, refCount := UInt32.ofNat (hdr.refCount.toNat + n) } = newHdr := by
                simp only [newHdr, newRefCount, hFitsRC, ↓reduceIte, hPersF]
              rw [hEqHdr, hWrite]; rfl
            · simp only [hFitsRC, ↓reduceIte]
              unfold writeLiveHeader
              have hEqHdr : { hdr with persistent := false, refCount := frozenRefCount } = newHdr := by
                simp only [newHdr, newRefCount, hFitsRC, ↓reduceIte, hPersF]
              rw [hEqHdr, hWrite]; rfl
          have hNewRcRel : SpecRcRel newHdr (cell.retain n) := by
            unfold Spec.HeapCell.retain
            have hGuard : (!cell.live || cell.frozen || cell.persistent) = false := by
              simp [hCellLive, hCF, hCP]
            rw [hGuard]
            simp only [Bool.false_eq_true, ↓reduceIte]
            by_cases hFitsRC : hdr.refCount.toNat + n ≤ stickyRefCountThreshold
            · have hNotGt : ¬ (cell.rc + n > Spec.maxExactRC) := by
                rw [bits32_maxExactRC_eq]; omega
              simp only [hNotGt, ↓reduceIte]
              have hLtU32 : hdr.refCount.toNat + n < UInt32.size := by
                have := stickyRefCountThreshold_lt_uint32_size; omega
              have hToNat : newHdr.refCount.toNat = cell.rc + n := by
                have hRC1 : newRefCount = UInt32.ofNat (hdr.refCount.toNat + n) := by
                  simp only [newRefCount, hFitsRC, ↓reduceIte]
                change newRefCount.toNat = cell.rc + n
                rw [hRC1, UInt32.toNat_ofNat_of_lt' hLtU32, hRcEq]
              have hNotFroz : newHdr.isFrozen = false := by
                rw [Header.isFrozen_eq_false_iff, hToNat]; omega
              refine ⟨by simp [newHdr, hPersF, hCP], by simp [hNotFroz, hCF],
                Or.inr (Or.inr ⟨hCP, hCF,
                  by change 1 ≤ cell.rc + n; omega,
                  by change cell.rc + n ≤ stickyRefCountThreshold; omega,
                  hToNat⟩)⟩
            · have hGt : cell.rc + n > Spec.maxExactRC := by
                rw [bits32_maxExactRC_eq]; omega
              simp only [hGt, ↓reduceIte]
              have hIsFroz : newHdr.isFrozen = true := by
                have hRC1 : newRefCount = frozenRefCount := by
                  simp only [newRefCount, hFitsRC, ↓reduceIte]
                have hEqH : newHdr = { hdr with refCount := frozenRefCount } := by
                  simp [newHdr, hRC1]
                rw [hEqH]
                exact Header.isFrozen_frozenRefCount hdr
              exact ⟨by simp [newHdr, hPersF, hCP], by simp [hIsFroz], Or.inr (Or.inl ⟨hCP, rfl⟩)⟩
          have hSelfCtorHdr := readConstructorHeader_eq_ok_of_readLiveHeader state objWord hdr hHdrRead hKind
          have hSelfCtorHdr' := readConstructorHeader_eq_ok_of_readLiveHeader state' objWord newHdr hNewLiveRead
            (by simpa [newHdr] using hKind)
          have hByteAfterHdr : ∀ off, objWord.value + headerBytes ≤ off →
              mem'.readByte off = state.memory.readByte off := fun off hOff =>
            Header.readByte_of_write_eq_ok_other state.memory mem' objWord newHdr off hHdrInBounds hWrite (.inr hOff)
          have hSelfCellRel : SpecCtorCellRel state' addrMap objWord (cell.retain n) c := by
            refine {
              header := ⟨newHdr, hNewLiveRead, by simpa [newHdr] using hKind,
                by simpa [newHdr] using hAllocGe, by simpa [newHdr] using hExtent,
                by simpa [newHdr] using hAux0, by simpa [newHdr] using hAux1,
                by simpa [newHdr] using hAux2, by simpa [newHdr] using hAux3, hNewRcRel⟩
              objectFields := ?_
              usizeFields := ?_
              scalarBytes := ?_ }
            · intro i v hv
              obtain ⟨w, hFieldRead, hFieldObj⟩ := hCellRel.objectFields i v hv
              have hi : i < c.objectFields.size := (Array.getElem?_eq_some_iff.mp hv).1
              refine ⟨w, ?_, hFieldObj⟩
              have hEq : readObjectField state' objWord i = readObjectField state objWord i := by
                unfold readObjectField
                rw [hSelfCtorHdr', hSelfCtorHdr]
                simp only [Bind.bind, Except.bind, newHdr, hAux1, hi, ↓reduceIte]
                change liftMemory (mem'.readWord32 _) = liftMemory (state.memory.readWord32 _)
                rw [readWord32_of_bytes_eq (fun k _ => hByteAfterHdr _ (by omega))]
              rw [hEq]; exact hFieldRead
            · intro i u hu
              have hi : i < c.usizeFields.size := (Array.getElem?_eq_some_iff.mp hu).1
              have hEq : readUSizeField state' objWord i = readUSizeField state objWord i := by
                unfold readUSizeField
                rw [hSelfCtorHdr', hSelfCtorHdr]
                simp only [Bind.bind, Except.bind, newHdr, hAux1, hAux2, hi, ↓reduceIte]
                change liftMemory (mem'.readUInt32 _) = liftMemory (state.memory.readUInt32 _)
                rw [readUInt32_of_bytes_eq (fun k _ => hByteAfterHdr _ (by omega))]
              rw [hEq]; exact hCellRel.usizeFields i u hu
            · intro off b hb
              rw [hByteAfterHdr _ (by omega)]
              exact hCellRel.scalarBytes off b hb
          have hRetObj : (cell.retain n).object = .ctor c := by
            unfold Spec.HeapCell.retain
            split
            · exact hObjCtor
            · split <;> exact hObjCtor
          refine ⟨state', hIncOk, rfl, ?_⟩
          refine {
            frontier := hFrontier'
            cursorPos := hRel.cursorPos
            domainBound := fun loc a hm => by simp [hRel.domainBound loc a hm]
            liveMapped := ?_
            disjoint := ?_ }
          · intro loc cell' hAt' hLive'
            by_cases hEq : loc = l
            · subst hEq
              rw [array_getElem?_setIfInBounds_same h _ hLt] at hAt'
              cases hAt'
              exact ⟨objWord, hMap, hHeap, by rw [hRetObj]; exact hSelfCellRel⟩
            · rw [array_getElem?_setIfInBounds_other h _ hEq] at hAt'
              obtain ⟨a', hm', hHeap', hObj'⟩ := hRel.liveMapped loc cell' hAt' hLive'
              cases hObjEq' : cell'.object <;> simp [hObjEq'] at hObj' ⊢
              exact ⟨a', hm', hHeap', (hOther loc cell' a' _ hEq hAt' hLive' hm' hObjEq').1⟩
          · intro l₁ l₂ c₁ c₂ a₁ a₂ hdr₁ hdr₂ hNe h₁ hLive₁ h₂ hLive₂ hm₁ hm₂ hRead₁ hRead₂
            have hToOld : ∀ loc cell' a' hdr',
                (h.setIfInBounds l (cell.retain n))[loc]? = some cell' → cell'.live = true →
                addrMap loc = some a' → state'.readLiveHeader a' = .ok hdr' →
                ∃ cellOld hdrOld,
                  h[loc]? = some cellOld ∧ cellOld.live = true ∧
                  state.readLiveHeader a' = .ok hdrOld ∧
                  hdr'.allocationBytes = hdrOld.allocationBytes := by
              intro loc cell' a' hdr' hAt' hLive' hm' hRead'
              by_cases hEq : loc = l
              · subst hEq
                rw [hMap] at hm'; cases hm'
                rw [hNewLiveRead] at hRead'; cases hRead'
                exact ⟨cell, hdr, hAt, hCellLive, hHdrRead, rfl⟩
              · rw [array_getElem?_setIfInBounds_other h _ hEq] at hAt'
                obtain ⟨c'', hObj'', hRel''⟩ := hRel.liveCtor hAt' hLive' hm'
                obtain ⟨hdrOld, hReadOld, _⟩ := hRel''.header
                have hSame := (hOther loc cell' a' c'' hEq hAt' hLive' hm' hObj'').2 hdrOld hReadOld
                rw [hSame] at hRead'; cases hRead'
                exact ⟨cell', hdr', hAt', hLive', hReadOld, rfl⟩
            obtain ⟨co₁, ho₁, hAt₁, hL₁, hR₁, hAB₁⟩ := hToOld l₁ c₁ a₁ hdr₁ h₁ hLive₁ hm₁ hRead₁
            obtain ⟨co₂, ho₂, hAt₂, hL₂, hR₂, hAB₂⟩ := hToOld l₂ c₂ a₂ hdr₂ h₂ hLive₂ hm₂ hRead₂
            rw [hAB₁, hAB₂]
            exact hRel.disjoint l₁ l₂ co₁ co₂ a₁ a₂ ho₁ ho₂ hNe hAt₁ hL₁ hAt₂ hL₂ hm₁ hm₂ hR₁ hR₂
  · simp [Bind.bind, Except.bind] at hRetain

/-! ### Live-Cell Count Bound & Recursive `dec` (`Spec.release`) Refinement -/

/-- Number of live cells in a `Spec.Heap`. -/
def liveCount (h : Spec.Heap .bits32) : Nat :=
  (List.range h.size).countP (fun l => match h[l]? with | some c => c.live | none => false)

theorem liveCount_markDead {h : Spec.Heap .bits32} {l : Spec.Location}
    {cell : Spec.HeapCell .bits32} (hAt : h[l]? = some cell) (hLive : cell.live = true) :
    liveCount (h.setIfInBounds l { cell with live := false, rc := 0 }) + 1 = liveCount h := by
  have hLt : l < h.size := (Array.getElem?_eq_some_iff.mp hAt).1
  unfold liveCount
  simp only [array_size_setIfInBounds]
  have hAux : ∀ (xs : List Nat), xs.Nodup →
      xs.countP (fun i => match (h.setIfInBounds l { cell with live := false, rc := 0 })[i]? with
        | some c => c.live | none => false) + (if l ∈ xs then 1 else 0) =
      xs.countP (fun i => match h[i]? with | some c => c.live | none => false) := by
    intro xs
    induction xs with
    | nil => intro _; simp
    | cons x rest ih =>
      intro hNodup
      rw [List.nodup_cons] at hNodup
      obtain ⟨hNotMem, hRestNodup⟩ := hNodup
      have hRest := ih hRestNodup
      simp only [List.countP_cons, List.mem_cons]
      by_cases hEq : x = l
      · subst hEq
        simp only [hNotMem, ↓reduceIte, true_or, array_getElem?_setIfInBounds_same h _ hLt,
          hAt, hLive] at hRest ⊢
        simp at hRest ⊢
        omega
      · rw [array_getElem?_setIfInBounds_other h _ hEq]
        have hMemIff : (l = x ∨ l ∈ rest) ↔ l ∈ rest := by simp [Ne.symm hEq]
        simp only [hMemIff]
        omega
  have hRes := hAux (List.range h.size) List.nodup_range
  have hMem : l ∈ List.range h.size := List.mem_range.mpr hLt
  simpa [hMem] using hRes

theorem liveCount_update_live {h : Spec.Heap .bits32} {l : Spec.Location}
    {cell newCell : Spec.HeapCell .bits32} (hAt : h[l]? = some cell)
    (hLive : cell.live = newCell.live) :
    liveCount (h.setIfInBounds l newCell) = liveCount h := by
  have hLt : l < h.size := (Array.getElem?_eq_some_iff.mp hAt).1
  unfold liveCount
  simp only [array_size_setIfInBounds]
  apply List.countP_congr
  intro i _
  by_cases hEq : i = l
  · subst hEq
    rw [array_getElem?_setIfInBounds_same h _ hLt, hAt]
    simp [hLive]
  · rw [array_getElem?_setIfInBounds_other h _ hEq]

/-- Pairwise disjoint blocks of length `≥ headerBytes` inside `[0, bound)` can
have count at most `bound / headerBytes`. -/
private theorem disjoint_intervals_count_bound :
    ∀ (n : Nat) (bound : Nat) (ps : List (Nat × Nat)),
      ps.length = n →
      (∀ p ∈ ps, headerBytes ≤ p.2 ∧ p.1 + p.2 ≤ bound) →
      ps.Pairwise (fun p q => p.1 + p.2 ≤ q.1 ∨ q.1 + q.2 ≤ p.1) →
      n * headerBytes ≤ bound := by
  intro n
  induction n with
  | zero => intro _ _ _ _ _; simp
  | succ n ih =>
    intro bound ps hLen hBounds hPair
    have hMax : ∀ (l : List (Nat × Nat)), l ≠ [] →
        ∃ pre m suf, l = pre ++ m :: suf ∧ ∀ p ∈ l, p.1 ≤ m.1 := by
      intro l
      induction l with
      | nil => intro h; exact absurd rfl h
      | cons hd tl ihL =>
        intro _
        cases tl with
        | nil => exact ⟨[], hd, [], rfl, fun p hp => by simp at hp; subst hp; exact Nat.le_refl _⟩
        | cons hd2 tl2 =>
          obtain ⟨pre, m, suf, hEq, hAll⟩ := ihL (List.cons_ne_nil _ _)
          by_cases hGe : m.1 ≤ hd.1
          · refine ⟨[], hd, hd2 :: tl2, rfl, fun p hp => ?_⟩
            rcases List.mem_cons.mp hp with rfl | hIn
            · exact Nat.le_refl _
            · exact Nat.le_trans (hAll p hIn) hGe
          · refine ⟨hd :: pre, m, suf, by simp [hEq], fun p hp => ?_⟩
            rcases List.mem_cons.mp hp with rfl | hIn
            · omega
            · exact hAll p hIn
    have hNe : ps ≠ [] := by intro h; simp [h] at hLen
    obtain ⟨pre, m, suf, hEq, hAllMax⟩ := hMax ps hNe
    subst hEq
    have hMemM : m ∈ pre ++ m :: suf := by simp
    have ⟨hMinM, hEndM⟩ := hBounds m hMemM
    let rest := pre ++ suf
    have hRestLen : rest.length = n := by
      simp [rest] at hLen ⊢; omega
    have hPairRest : rest.Pairwise (fun p q => p.1 + p.2 ≤ q.1 ∨ q.1 + q.2 ≤ p.1) := by
      rw [List.pairwise_append] at hPair ⊢
      obtain ⟨hPre, hCons, hCross⟩ := hPair
      rw [List.pairwise_cons] at hCons
      refine ⟨hPre, hCons.2, fun a ha b hb => hCross a ha b (by simp [hb])⟩
    have hBoundsRest : ∀ p ∈ rest, headerBytes ≤ p.2 ∧ p.1 + p.2 ≤ m.1 := by
      intro p hp
      have hMemP : p ∈ pre ++ m :: suf := by
        rcases List.mem_append.mp hp with h1 | h2
        · exact List.mem_append.mpr (Or.inl h1)
        · exact List.mem_append.mpr (Or.inr (List.mem_cons_of_mem _ h2))
      have ⟨hMinP, _⟩ := hBounds p hMemP
      have hPMax : p.1 ≤ m.1 := hAllMax p hMemP
      have hDisjPM : p.1 + p.2 ≤ m.1 ∨ m.1 + m.2 ≤ p.1 := by
        rw [List.pairwise_append] at hPair
        obtain ⟨_, hCons, hCross⟩ := hPair
        rw [List.pairwise_cons] at hCons
        rcases List.mem_append.mp hp with hInPre | hInSuf
        · exact hCross p hInPre m (by simp)
        · rcases hCons.1 p hInSuf with hL | hR
          · exact Or.inr hL
          · exact Or.inl hR
      have hHdrPos : 0 < headerBytes := by decide
      refine ⟨hMinP, ?_⟩
      omega
    have hIH := ih m.1 rest hRestLen hBoundsRest hPairRest
    have : (n + 1) * headerBytes = n * headerBytes + headerBytes := Nat.succ_mul n headerBytes
    omega

/-- Every disjoint family of live blocks below the heap cursor has enough
header space to bound the recursion depth of concrete release. -/
theorem liveCount_bound_of_disjoint
    {h : Spec.Heap .bits32} {state : MemoryState} {addrMap : AddrMap}
    (live : ∀ l c, h[l]? = some c → c.live = true →
      ∃ a hdr, addrMap l = some a ∧ state.readLiveHeader a = .ok hdr ∧
        a.value + hdr.allocationBytes.toNat ≤ state.heapCursor)
    (disjoint : ∀ l₁ l₂ c₁ c₂ a₁ a₂ h₁ h₂,
      l₁ ≠ l₂ →
      h[l₁]? = some c₁ → c₁.live = true →
      h[l₂]? = some c₂ → c₂.live = true →
      addrMap l₁ = some a₁ → addrMap l₂ = some a₂ →
      state.readLiveHeader a₁ = .ok h₁ →
      state.readLiveHeader a₂ = .ok h₂ →
      a₁.value + h₁.allocationBytes.toNat ≤ a₂.value ∨
        a₂.value + h₂.allocationBytes.toNat ≤ a₁.value) :
    liveCount h * headerBytes ≤ state.heapCursor := by
  let liveLocs := (List.range h.size).filter
    (fun l => match h[l]? with | some c => c.live | none => false)
  have hCountEq : liveCount h = liveLocs.length := by
    unfold liveCount liveLocs
    rw [List.countP_eq_length_filter]
  have hExtract : ∀ l ∈ liveLocs,
      ∃ (c : Spec.HeapCell .bits32) (a : Word32) (hdr : Header),
        h[l]? = some c ∧ c.live = true ∧ addrMap l = some a ∧
        state.readLiveHeader a = .ok hdr ∧
        headerBytes ≤ hdr.allocationBytes.toNat ∧
        a.value + hdr.allocationBytes.toNat ≤ state.heapCursor := by
    intro l hl
    simp only [liveLocs, List.mem_filter, List.mem_range] at hl
    cases hAt : h[l]? with
    | none => simp [hAt] at hl
    | some c =>
      have hCellLive : c.live = true := by simpa [hAt] using hl.2
      obtain ⟨a, hdr, hm, hRead, hExt⟩ := live l c hAt hCellLive
      have hMin := (MemoryState.PrefixExtension.readLiveHeader_facts state a hdr hRead).2.2.2.1
      exact ⟨c, a, hdr, rfl, hCellLive, hm, hRead, hMin, hExt⟩
  have hBuild : ∀ (ls : List Nat), ls.Nodup → (∀ l ∈ ls, l ∈ liveLocs) →
      ∃ ps : List (Nat × Nat),
        ps.length = ls.length ∧
        (∀ p ∈ ps, headerBytes ≤ p.2 ∧ p.1 + p.2 ≤ state.heapCursor) ∧
        ps.Pairwise (fun p q => p.1 + p.2 ≤ q.1 ∨ q.1 + q.2 ≤ p.1) ∧
        (∀ p ∈ ps, ∃ l ∈ ls, ∃ c a hdr,
          h[l]? = some c ∧ c.live = true ∧ addrMap l = some a ∧
          state.readLiveHeader a = .ok hdr ∧ p = (a.value, hdr.allocationBytes.toNat)) := by
    intro ls
    induction ls with
    | nil => intro _ _; exact ⟨[], rfl, by simp, .nil, by simp⟩
    | cons hd tl ih =>
      intro hNodup hSub
      rw [List.nodup_cons] at hNodup
      obtain ⟨hNotIn, hTlNodup⟩ := hNodup
      obtain ⟨ps, hLen, hBnds, hPair, hOrig⟩ := ih hTlNodup (fun x hx => hSub x (by simp [hx]))
      obtain ⟨c, a, hdr, hAt, hLive, hMap, hRead, hMin, hExt⟩ := hExtract hd (hSub hd (by simp))
      refine ⟨(a.value, hdr.allocationBytes.toNat) :: ps, by simp [hLen], ?_, ?_, ?_⟩
      · intro p hp
        rcases List.mem_cons.mp hp with rfl | hIn
        · exact ⟨hMin, hExt⟩
        · exact hBnds p hIn
      · rw [List.pairwise_cons]
        refine ⟨?_, hPair⟩
        intro q hq
        obtain ⟨l', hl', c', a', hdr', hAt', hLive', hMap', hRead', hEqQ⟩ := hOrig q hq
        have hNe : hd ≠ l' := fun heq => hNotIn (heq ▸ hl')
        rw [hEqQ]
        exact disjoint hd l' c c' a a' hdr hdr' hNe hAt hLive hAt' hLive'
          hMap hMap' hRead hRead'
      · intro p hp
        rcases List.mem_cons.mp hp with rfl | hIn
        · exact ⟨hd, by simp, c, a, hdr, hAt, hLive, hMap, hRead, rfl⟩
        · obtain ⟨l', hl', rest⟩ := hOrig p hIn
          exact ⟨l', by simp [hl'], rest⟩
  have hNodupLive : liveLocs.Nodup := List.Pairwise.filter _ List.nodup_range
  obtain ⟨ps, hLen, hBnds, hPair, _⟩ := hBuild liveLocs hNodupLive (fun _ hx => hx)
  rw [hCountEq, ← hLen]
  exact disjoint_intervals_count_bound ps.length state.heapCursor ps rfl hBnds hPair

theorem SpecHeapRel.liveCount_mul_headerBytes_le
    {h : Spec.Heap .bits32} {state : MemoryState} {addrMap : AddrMap}
    (hRel : SpecHeapRel h state addrMap) :
    liveCount h * headerBytes ≤ state.heapCursor := by
  apply liveCount_bound_of_disjoint _ hRel.disjoint
  intro l c hAt hCellLive
  obtain ⟨a, hm, _, hObj⟩ := hRel.liveMapped l c hAt hCellLive
  cases hObjEq : c.object <;> simp [hObjEq] at hObj
  obtain ⟨hdr, hRead, _, _, hExt, _⟩ := hObj.header
  exact ⟨a, hdr, hm, hRead, hExt⟩

theorem SpecHeapRel.liveCount_le_fuel
    {h : Spec.Heap .bits32} {state : MemoryState} {addrMap : AddrMap}
    (hRel : SpecHeapRel h state addrMap) :
    liveCount h ≤ state.heapCursor / headerBytes := by
  have hMul := hRel.liveCount_mul_headerBytes_le
  have hPos : 0 < headerBytes := by decide
  exact (Nat.le_div_iff_mul_le hPos).mpr hMul

/-- Reading a fixed sequence of object fields preserves order and the
correspondence at every index. Used for both constructors and arrays. -/
theorem specObjectFields_ofFnM {addrMap : AddrMap}
    (xs : Array (Spec.Value .bits32)) (read : Fin xs.size → Except ConcreteError Word32)
    (each : ∀ i : Fin xs.size, ∃ w, read i = .ok w ∧ SpecObjectRel addrMap w xs[i]) :
    ∃ words : List Word32,
      List.ofFnM read = .ok words ∧
      words.length = xs.size ∧
      ∀ (i : Nat) (w : Word32) (v : Spec.Value .bits32),
        words[i]? = some w → xs[i]? = some v → SpecObjectRel addrMap w v := by
  have hBuild : ∀ (n : Nat) (f : Fin n → Except ConcreteError Word32)
      (vs : Fin n → Spec.Value .bits32),
      (∀ i : Fin n, ∃ w, f i = .ok w ∧ SpecObjectRel addrMap w (vs i)) →
      ∃ words : List Word32,
        List.ofFnM f = .ok words ∧
        words.length = n ∧
        ∀ (i : Fin n) (w : Word32), words[i.val]? = some w →
          SpecObjectRel addrMap w (vs i) := by
    intro n
    induction n with
    | zero =>
      intro f vs _
      exact ⟨[], by rw [List.ofFnM_zero]; rfl, rfl, fun i => Fin.elim0 i⟩
    | succ n ih =>
      intro f vs hEach
      obtain ⟨w0, hf0, hr0⟩ := hEach 0
      obtain ⟨ws, hws, hLen, hRest⟩ := ih (fun i => f i.succ) (fun i => vs i.succ) (fun i => hEach i.succ)
      refine ⟨w0 :: ws, ?_, by simp [hLen], ?_⟩
      · rw [List.ofFnM_succ, hf0, hws]; rfl
      · intro i w hw
        refine Fin.cases ?_ ?_ i hw
        · intro hw0; simp at hw0; subst hw0; exact hr0
        · intro j hwj; exact hRest j w hwj
  obtain ⟨words, hOfFn, hLen, hAll⟩ := hBuild xs.size read (fun i => xs[i]) each
  refine ⟨words, hOfFn, hLen, ?_⟩
  intro i w v hw hv
  have hi : i < xs.size := (Array.getElem?_eq_some_iff.mp hv).1
  have hVEq : xs[i] = v := by
    rw [Array.getElem?_eq_getElem hi] at hv; exact Option.some.inj hv
  rw [← hVEq]
  exact hAll ⟨i, hi⟩ w hw

/-- Extract ordered concrete child words from `readOwnedReferences` for a live
constructor in `SpecCtorCellRel`. -/
private theorem specCtorCellRel_readOwnedReferences
    {state : MemoryState} {addrMap : AddrMap} {addr : Word32}
    {cell : Spec.HeapCell .bits32} {c : Spec.Constructor .bits32} {hdr : Header}
    (hCellRel : SpecCtorCellRel state addrMap addr cell c)
    (hHdrRead : state.readLiveHeader addr = .ok hdr) :
    ∃ words : List Word32,
      readOwnedReferences state addr hdr = .ok words ∧
      words.length = c.objectFields.size ∧
      ∀ (i : Nat) (w : Word32) (v : Spec.Value .bits32),
        words[i]? = some w → c.objectFields[i]? = some v →
        SpecObjectRel addrMap w v := by
  obtain ⟨hdr0, hRead0, hKind, _, _, _, hAux1, _, _, _⟩ := hCellRel.header
  rw [hHdrRead] at hRead0; cases hRead0
  unfold readOwnedReferences
  rw [hKind, hAux1]
  exact specObjectFields_ofFnM c.objectFields (fun i => readObjectField state addr i.val)
    (fun i => hCellRel.objectFields i.val c.objectFields[i.val] (Array.getElem?_eq_getElem i.isLt))

/-- Thread the same location map and remaining depth through successive
children. A child can decrease the live count without consuming sibling depth. -/
theorem release_children {addrMap : AddrMap} {depth fuel : Nat}
    (descriptors : ClosureDescriptorTable) (R : Spec.Heap .bits32 → MemoryState → Prop)
    (step : ∀ {h h' state w v}, R h state → SpecObjectRel addrMap w v →
      liveCount h ≤ fuel → Spec.releaseAt depth h v = .ok h' →
      ∃ t, decrementReferenceOnceFuel fuel state w true descriptors = .ok t ∧
        t.heapCursor = state.heapCursor ∧ liveCount h' ≤ liveCount h ∧ R h' t) :
  ∀ (ws : List Word32) (vs : List (Spec.Value .bits32))
      (hCur hEnd : Spec.Heap .bits32) (stCur : MemoryState),
      ws.length = vs.length →
      (∀ (i : Nat) w v', ws[i]? = some w → vs[i]? = some v' → SpecObjectRel addrMap w v') →
      R hCur stCur →
      liveCount hCur ≤ fuel →
      vs.foldlM (Spec.releaseAt depth) hCur = .ok hEnd →
      ∃ stEnd : MemoryState,
        ws.foldlM (init := stCur) (fun st child =>
          decrementReferenceOnceFuel fuel st child true descriptors) = .ok stEnd ∧
        stEnd.heapCursor = stCur.heapCursor ∧
        liveCount hEnd ≤ liveCount hCur ∧
        R hEnd stEnd := by
    intro ws
    induction ws with
    | nil =>
      intro vs hCur hEnd stCur hLen _ hRelCur _ hFold
      cases vs with
      | nil =>
        simp [pure, Except.pure] at hFold; subst hFold
        exact ⟨stCur, rfl, rfl, Nat.le_refl _, hRelCur⟩
      | cons _ _ => simp at hLen
    | cons w ws' ihW =>
      intro vs hCur hEnd stCur hLen hPair hRelCur hFuelCur hFold
      cases vs with
      | nil => simp at hLen
      | cons v' vs' =>
        simp only [List.foldlM_cons, Bind.bind, Except.bind] at hFold ⊢
        cases hStep : Spec.releaseAt depth hCur v' with
        | error e => rw [hStep] at hFold; contradiction
        | ok hMid =>
          rw [hStep] at hFold
          have hHeadRel : SpecObjectRel addrMap w v' := hPair 0 w v' rfl rfl
          obtain ⟨stMid, hDecMid, hCurMid, hLiveMid, hRelMid⟩ :=
            step hRelCur hHeadRel hFuelCur hStep
          rw [hDecMid]
          obtain ⟨stEnd, hDecEnd, hCurEnd, hLiveEnd, hRelEnd⟩ :=
            ihW vs' hMid hEnd stMid (by simp at hLen; exact hLen)
              (fun i w0 v0 hw0 hv0 => hPair (i + 1) w0 v0 hw0 hv0)
              hRelMid (Nat.le_trans hLiveMid hFuelCur) hFold
          exact ⟨stEnd, hDecEnd, hCurEnd.trans hCurMid,
            Nat.le_trans hLiveEnd hLiveMid, hRelEnd⟩

/-- Fold-level release refinement helper: `Spec.releaseAt` refines
`Concrete.decrementReferenceOnceFuel` for any `fuel ≥ liveCount h`. -/
private theorem spec_releaseAt_refines_fuel :
    ∀ (depth : Nat) {fuel : Nat} {h h' : Spec.Heap .bits32} {state : MemoryState}
      {addrMap : AddrMap} {objWord : Word32} {v : Spec.Value .bits32} {check : Bool},
      SpecHeapRel h state addrMap →
      SpecObjectRel addrMap objWord v →
      liveCount h ≤ fuel →
      (v = .erased ∨ (∃ p b, v = .object (.tagged p b)) → check = true) →
      Spec.releaseAt depth h v = .ok h' →
      ∃ state' : MemoryState,
        decrementReferenceOnceFuel fuel state objWord check = .ok state' ∧
        state'.heapCursor = state.heapCursor ∧
        liveCount h' ≤ liveCount h ∧
        SpecHeapRel h' state' addrMap := by
  intro depth
  induction depth with
  | zero =>
    intro fuel h h' state addrMap objWord v check hRel hObjRel _ hCheck hSpec
    cases hObjRel with
    | tagged p b =>
      have hChk : check = true := hCheck (Or.inr ⟨p, b, rfl⟩)
      simp [Spec.releaseAt] at hSpec; subst hSpec
      refine ⟨state, ?_, rfl, Nat.le_refl _, hRel⟩
      cases fuel <;>
        (unfold decrementReferenceOnceFuel; rw [classify_encodeImmediate_bits32, hChk]; rfl)
    | erased =>
      have hChk : check = true := hCheck (Or.inl rfl)
      simp [Spec.releaseAt] at hSpec; subst hSpec
      refine ⟨state, ?_, rfl, Nat.le_refl _, hRel⟩
      cases fuel <;>
        (unfold decrementReferenceOnceFuel; rw [Word32.classify_zero, hChk]; rfl)
    | heap l _ _ _ =>
      simp [Spec.releaseAt] at hSpec
  | succ depth ih =>
    intro fuel h h' state addrMap objWord v check hRel hObjRel hFuel hCheck hSpec
    cases hObjRel with
    | tagged p b =>
      have hChk : check = true := hCheck (Or.inr ⟨p, b, rfl⟩)
      simp [Spec.releaseAt] at hSpec; subst hSpec
      refine ⟨state, ?_, rfl, Nat.le_refl _, hRel⟩
      cases fuel <;>
        (unfold decrementReferenceOnceFuel; rw [classify_encodeImmediate_bits32, hChk]; rfl)
    | erased =>
      have hChk : check = true := hCheck (Or.inl rfl)
      simp [Spec.releaseAt] at hSpec; subst hSpec
      refine ⟨state, ?_, rfl, Nat.le_refl _, hRel⟩
      cases fuel <;>
        (unfold decrementReferenceOnceFuel; rw [Word32.classify_zero, hChk]; rfl)
    | heap l _ hMap hHeap =>
      unfold Spec.releaseAt at hSpec
      cases hLive : Spec.live h l with
      | error e => simp [hLive, Bind.bind, Except.bind] at hSpec
      | ok cell =>
        simp only [hLive, Bind.bind, Except.bind] at hSpec
        obtain ⟨hAt, hCellLive⟩ := spec_live_iff.mp hLive
        have hLt : l < h.size := (Array.getElem?_eq_some_iff.mp hAt).1
        have hLivePos : 1 ≤ liveCount h := by
          have hDec := liveCount_markDead hAt hCellLive
          omega
        cases fuel with
        | zero => omega
        | succ fuel' =>
          obtain ⟨c, hObjCtor, hCellRel⟩ := hRel.liveCtor hAt hCellLive hMap
          obtain ⟨hdr, hHdrRead, hKind, hAllocGe, hExtent, hAux0, hAux1, hAux2, hAux3, hRc⟩ :=
            hCellRel.header
          have hNotPromoted : hdr.isPromotedTag = false := header_not_promotedTag_of_constructor hKind
          obtain ⟨hPers, hFroz, hRcCases⟩ := hRc
          rcases hRcCases with ⟨hCP, hCF, _⟩ | ⟨hCP, hCF⟩ | ⟨hCP, hCF, hPos, hLe, hRcEq⟩
          · -- Persistent cell: no-op
            simp only [hCP, Bool.true_or, ↓reduceIte, pure, Except.pure, Except.ok.injEq] at hSpec
            subst hSpec
            have hPersT : hdr.persistent = true := by rw [hPers, hCP]
            refine ⟨state, ?_, rfl, Nat.le_refl _, hRel⟩
            unfold decrementReferenceOnceFuel
            rw [hHeap]
            change (do
              let header ← liftMemory (state.readLiveHeader objWord)
              if header.isPromotedTag = true then
                if check = true then pure state else throw (ConcreteError.source .expectedHeapReference)
              else if header.persistent || header.isFrozen then pure state
              else if header.refCount == 0 then throw (ConcreteError.sourceAddress (.referenceCountUnderflow objWord))
              else if 1 < header.refCount.toNat then
                writeLiveHeader state objWord { header with refCount := UInt32.ofNat (header.refCount.toNat - 1) }
              else do
                let owned ← readOwnedReferences state objWord header
                let state ← writeLiveHeader state objWord header.forRelease
                owned.foldlM (init := state) fun state child =>
                  decrementReferenceOnceFuel fuel' state child true) = .ok state
            rw [hHdrRead]
            simp [liftMemory, Bind.bind, Except.bind, hNotPromoted, hPersT, pure, Except.pure]
          · -- Frozen cell: no-op
            simp only [hCF, Bool.or_true, ↓reduceIte, pure, Except.pure, Except.ok.injEq] at hSpec
            subst hSpec
            have hFrozT : hdr.isFrozen = true := by rw [hFroz, hCF]
            refine ⟨state, ?_, rfl, Nat.le_refl _, hRel⟩
            unfold decrementReferenceOnceFuel
            rw [hHeap]
            change (do
              let header ← liftMemory (state.readLiveHeader objWord)
              if header.isPromotedTag = true then
                if check = true then pure state else throw (ConcreteError.source .expectedHeapReference)
              else if header.persistent || header.isFrozen then pure state
              else if header.refCount == 0 then throw (ConcreteError.sourceAddress (.referenceCountUnderflow objWord))
              else if 1 < header.refCount.toNat then
                writeLiveHeader state objWord { header with refCount := UInt32.ofNat (header.refCount.toNat - 1) }
              else do
                let owned ← readOwnedReferences state objWord header
                let state ← writeLiveHeader state objWord header.forRelease
                owned.foldlM (init := state) fun state child =>
                  decrementReferenceOnceFuel fuel' state child true) = .ok state
            rw [hHdrRead]
            simp [liftMemory, Bind.bind, Except.bind, hNotPromoted, hFrozT, pure, Except.pure]
          · -- Finite live cell: `rc > 1` decrement OR `rc == 1` release + recursive children
            have hPersF : hdr.persistent = false := by rw [hPers, hCP]
            have hFrozF : hdr.isFrozen = false := by rw [hFroz, hCF]
            have hRcNeZero : (hdr.refCount == 0) = false := by
              simp only [beq_eq_false_iff_ne]
              intro hz; rw [hz] at hRcEq; simp at hRcEq; omega
            have hFacts := MemoryState.PrefixExtension.readLiveHeader_facts state objWord hdr hHdrRead
            have hHdrInBounds : objWord.value + headerBytes ≤ state.memory.size := by omega
            have hNotPF : (cell.persistent || cell.frozen) = false := by simp [hCP, hCF]
            have hPosB : decide (cell.rc > 0) = true := by simp [show cell.rc > 0 by omega]
            rw [hNotPF] at hSpec
            simp only [Bool.false_eq_true, ↓reduceIte, Spec.ensure, hPosB] at hSpec
            by_cases hGt1 : 1 < cell.rc
            · -- Decrement by 1
              simp only [hGt1, ↓reduceIte, pure, Except.pure, Except.ok.injEq] at hSpec
              subst hSpec
              let newHdr : Header := { hdr with refCount := UInt32.ofNat (hdr.refCount.toNat - 1) }
              obtain ⟨mem', hWrite, _⟩ := Header.write_spec state.memory objWord newHdr hHdrInBounds
              let state' : MemoryState := { state with memory := mem' }
              obtain ⟨hFrontier', hSizeEq, hNewHdrRead, hOther⟩ :=
                specHeapRel_writeHeader_other hRel hAt hCellLive hMap hHdrRead hExtent hWrite
              have hNewLiveRead : state'.readLiveHeader objWord = .ok newHdr := by
                unfold MemoryState.readLiveHeader
                simp [state', hHeap, hNewHdrRead, Bind.bind, Except.bind, newHdr,
                  hFacts.2.2.1, hFacts.2.2.2.1, hFacts.2.2.2.2.1, hSizeEq, hFacts.2.2.2.2.2]
                rfl
              have hDecOk : decrementReferenceOnceFuel (fuel' + 1) state objWord check = .ok state' := by
                unfold decrementReferenceOnceFuel
                rw [hHeap]
                change (do
                  let header ← liftMemory (state.readLiveHeader objWord)
                  if header.isPromotedTag = true then
                    if check = true then pure state else throw (ConcreteError.source .expectedHeapReference)
                  else if header.persistent || header.isFrozen then pure state
                  else if header.refCount == 0 then throw (ConcreteError.sourceAddress (.referenceCountUnderflow objWord))
                  else if 1 < header.refCount.toNat then
                    writeLiveHeader state objWord { header with refCount := UInt32.ofNat (header.refCount.toNat - 1) }
                  else do
                    let owned ← readOwnedReferences state objWord header
                    let state ← writeLiveHeader state objWord header.forRelease
                    owned.foldlM (init := state) fun state child =>
                      decrementReferenceOnceFuel fuel' state child true) = .ok state'
                rw [hHdrRead]
                simp only [liftMemory, Bind.bind, Except.bind, hNotPromoted, hPersF, hFrozF,
                  hRcNeZero, Bool.or_self, Bool.false_eq_true, ↓reduceIte,
                  show 1 < hdr.refCount.toNat by omega]
                unfold writeLiveHeader
                have hEqHdr : { hdr with persistent := false, refCount := UInt32.ofNat (hdr.refCount.toNat - 1) } = newHdr := by
                  simp only [newHdr, hPersF]
                rw [hEqHdr, hWrite]; rfl
              have hNewRcLt : hdr.refCount.toNat - 1 < UInt32.size := by
                have := stickyRefCountThreshold_lt_uint32_size; omega
              have hNewRcToNat : newHdr.refCount.toNat = cell.rc - 1 := by
                change (UInt32.ofNat (hdr.refCount.toNat - 1)).toNat = cell.rc - 1
                rw [UInt32.toNat_ofNat_of_lt' hNewRcLt, hRcEq]
              have hNewNotFroz : newHdr.isFrozen = false := by
                rw [Header.isFrozen_eq_false_iff, hNewRcToNat]; omega
              have hNewRcRel : SpecRcRel newHdr { cell with rc := cell.rc - 1 } :=
                ⟨by simp [newHdr, hPersF, hCP], by simp [hNewNotFroz, hCF],
                  Or.inr (Or.inr ⟨hCP, hCF,
                    by change 1 ≤ cell.rc - 1; omega,
                    by change cell.rc - 1 ≤ stickyRefCountThreshold; omega,
                    hNewRcToNat⟩)⟩
              have hSelfCtorHdr := readConstructorHeader_eq_ok_of_readLiveHeader state objWord hdr hHdrRead hKind
              have hSelfCtorHdr' := readConstructorHeader_eq_ok_of_readLiveHeader state' objWord newHdr hNewLiveRead
                (by simpa [newHdr] using hKind)
              have hByteAfterHdr : ∀ off, objWord.value + headerBytes ≤ off →
                  mem'.readByte off = state.memory.readByte off := fun off hOff =>
                Header.readByte_of_write_eq_ok_other state.memory mem' objWord newHdr off hHdrInBounds hWrite (.inr hOff)
              have hSelfCellRel : SpecCtorCellRel state' addrMap objWord { cell with rc := cell.rc - 1 } c := by
                refine {
                  header := ⟨newHdr, hNewLiveRead, by simpa [newHdr] using hKind,
                    by simpa [newHdr] using hAllocGe, by simpa [newHdr] using hExtent,
                    by simpa [newHdr] using hAux0, by simpa [newHdr] using hAux1,
                    by simpa [newHdr] using hAux2, by simpa [newHdr] using hAux3, hNewRcRel⟩
                  objectFields := ?_
                  usizeFields := ?_
                  scalarBytes := ?_ }
                · intro i v' hv'
                  obtain ⟨w, hFieldRead, hFieldObj⟩ := hCellRel.objectFields i v' hv'
                  have hi : i < c.objectFields.size := (Array.getElem?_eq_some_iff.mp hv').1
                  refine ⟨w, ?_, hFieldObj⟩
                  have hEq : readObjectField state' objWord i = readObjectField state objWord i := by
                    unfold readObjectField
                    rw [hSelfCtorHdr', hSelfCtorHdr]
                    simp only [Bind.bind, Except.bind, newHdr, hAux1, hi, ↓reduceIte]
                    change liftMemory (mem'.readWord32 _) = liftMemory (state.memory.readWord32 _)
                    rw [readWord32_of_bytes_eq (fun k _ => hByteAfterHdr _ (by omega))]
                  rw [hEq]; exact hFieldRead
                · intro i u hu
                  have hi : i < c.usizeFields.size := (Array.getElem?_eq_some_iff.mp hu).1
                  have hEq : readUSizeField state' objWord i = readUSizeField state objWord i := by
                    unfold readUSizeField
                    rw [hSelfCtorHdr', hSelfCtorHdr]
                    simp only [Bind.bind, Except.bind, newHdr, hAux1, hAux2, hi, ↓reduceIte]
                    change liftMemory (mem'.readUInt32 _) = liftMemory (state.memory.readUInt32 _)
                    rw [readUInt32_of_bytes_eq (fun k _ => hByteAfterHdr _ (by omega))]
                  rw [hEq]; exact hCellRel.usizeFields i u hu
                · intro off b hb
                  rw [hByteAfterHdr _ (by omega)]
                  exact hCellRel.scalarBytes off b hb
              refine ⟨state', hDecOk, rfl,
                Nat.le_of_eq (liveCount_update_live hAt (by simp [hCellLive])), ?_⟩
              refine {
                frontier := hFrontier'
                cursorPos := hRel.cursorPos
                domainBound := fun loc a hm => by simp [hRel.domainBound loc a hm]
                liveMapped := ?_
                disjoint := ?_ }
              · intro loc cell' hAt' hLive'
                by_cases hEq : loc = l
                · subst hEq
                  rw [array_getElem?_setIfInBounds_same h _ hLt] at hAt'
                  cases hAt'
                  refine ⟨objWord, hMap, hHeap, ?_⟩
                  let cellNext : Spec.HeapCell .bits32 := { cell with rc := cell.rc - 1 }
                  change match cellNext.object with
                    | .ctor c' => SpecCtorCellRel state' addrMap objWord cellNext c'
                    | _ => False
                  have hObjNext : cellNext.object = .ctor c := hObjCtor
                  rw [hObjNext]
                  exact hSelfCellRel
                · rw [array_getElem?_setIfInBounds_other h _ hEq] at hAt'
                  obtain ⟨a', hm', hHeap', hObj'⟩ := hRel.liveMapped loc cell' hAt' hLive'
                  cases hObjEq' : cell'.object <;> simp [hObjEq'] at hObj' ⊢
                  exact ⟨a', hm', hHeap', (hOther loc cell' a' _ hEq hAt' hLive' hm' hObjEq').1⟩
              · intro l₁ l₂ c₁ c₂ a₁ a₂ hdr₁ hdr₂ hNe h₁ hLive₁ h₂ hLive₂ hm₁ hm₂ hRead₁ hRead₂
                have hToOld : ∀ loc cell' a' hdr',
                    (h.setIfInBounds l { cell with rc := cell.rc - 1 })[loc]? = some cell' →
                    cell'.live = true → addrMap loc = some a' → state'.readLiveHeader a' = .ok hdr' →
                    ∃ cellOld hdrOld,
                      h[loc]? = some cellOld ∧ cellOld.live = true ∧
                      state.readLiveHeader a' = .ok hdrOld ∧
                      hdr'.allocationBytes = hdrOld.allocationBytes := by
                  intro loc cell' a' hdr' hAt' hLive' hm' hRead'
                  by_cases hEq : loc = l
                  · subst hEq
                    rw [hMap] at hm'; cases hm'
                    rw [hNewLiveRead] at hRead'; cases hRead'
                    exact ⟨cell, hdr, hAt, hCellLive, hHdrRead, rfl⟩
                  · rw [array_getElem?_setIfInBounds_other h _ hEq] at hAt'
                    obtain ⟨c'', hObj'', hRel''⟩ := hRel.liveCtor hAt' hLive' hm'
                    obtain ⟨hdrOld, hReadOld, _⟩ := hRel''.header
                    have hSame := (hOther loc cell' a' c'' hEq hAt' hLive' hm' hObj'').2 hdrOld hReadOld
                    rw [hSame] at hRead'; cases hRead'
                    exact ⟨cell', hdr', hAt', hLive', hReadOld, rfl⟩
                obtain ⟨co₁, ho₁, hAt₁, hL₁, hR₁, hAB₁⟩ := hToOld l₁ c₁ a₁ hdr₁ h₁ hLive₁ hm₁ hRead₁
                obtain ⟨co₂, ho₂, hAt₂, hL₂, hR₂, hAB₂⟩ := hToOld l₂ c₂ a₂ hdr₂ h₂ hLive₂ hm₂ hRead₂
                rw [hAB₁, hAB₂]
                exact hRel.disjoint l₁ l₂ co₁ co₂ a₁ a₂ ho₁ ho₂ hNe hAt₁ hL₁ hAt₂ hL₂ hm₁ hm₂ hR₁ hR₂
            · -- `rc == 1`: mark dead and recursively release all object fields
              simp only [hGt1, ↓reduceIte] at hSpec
              obtain ⟨words, hOwnedRead, hWordsLen, hWordsRel⟩ :=
                specCtorCellRel_readOwnedReferences hCellRel hHdrRead
              obtain ⟨mem₁, hWriteDead, _⟩ :=
                Header.write_spec state.memory objWord hdr.forRelease hHdrInBounds
              let state₁ : MemoryState := { state with memory := mem₁ }
              let h₁ : Spec.Heap .bits32 := h.setIfInBounds l { cell with live := false, rc := 0 }
              obtain ⟨hFrontier₁, _, _, hOther₁⟩ :=
                specHeapRel_writeHeader_other hRel hAt hCellLive hMap hHdrRead hExtent hWriteDead
              have hRel₁ : SpecHeapRel h₁ state₁ addrMap := by
                refine {
                  frontier := hFrontier₁
                  cursorPos := hRel.cursorPos
                  domainBound := fun loc a hm => by simp [h₁, hRel.domainBound loc a hm]
                  liveMapped := ?_
                  disjoint := ?_ }
                · intro loc cell' hAt' hLive'
                  by_cases hEq : loc = l
                  · subst hEq
                    rw [array_getElem?_setIfInBounds_same h _ hLt] at hAt'
                    cases hAt'; simp at hLive'
                  · rw [array_getElem?_setIfInBounds_other h _ hEq] at hAt'
                    obtain ⟨a', hm', hHeap', hObj'⟩ := hRel.liveMapped loc cell' hAt' hLive'
                    cases hObjEq' : cell'.object <;> simp [hObjEq'] at hObj' ⊢
                    exact ⟨a', hm', hHeap', (hOther₁ loc cell' a' _ hEq hAt' hLive' hm' hObjEq').1⟩
                · intro l₁ l₂ c₁ c₂ a₁ a₂ hdr₁ hdr₂ hNe hAt₁ hLive₁ hAt₂ hLive₂ hm₁ hm₂ hRead₁ hRead₂
                  have hNeL : ∀ loc cell', h₁[loc]? = some cell' → cell'.live = true → loc ≠ l := by
                    intro loc cell' hAt' hLive' hEq
                    subst hEq
                    rw [array_getElem?_setIfInBounds_same h _ hLt] at hAt'
                    cases hAt'; simp at hLive'
                  have h1Ne : l₁ ≠ l := hNeL l₁ c₁ hAt₁ hLive₁
                  have h2Ne : l₂ ≠ l := hNeL l₂ c₂ hAt₂ hLive₂
                  rw [array_getElem?_setIfInBounds_other h _ h1Ne] at hAt₁
                  rw [array_getElem?_setIfInBounds_other h _ h2Ne] at hAt₂
                  obtain ⟨co₁, hObj₁, hR₁⟩ := hRel.liveCtor hAt₁ hLive₁ hm₁
                  obtain ⟨co₂, hObj₂, hR₂⟩ := hRel.liveCtor hAt₂ hLive₂ hm₂
                  obtain ⟨ho₁, hRO₁, _⟩ := hR₁.header
                  obtain ⟨ho₂, hRO₂, _⟩ := hR₂.header
                  have hS₁ := (hOther₁ l₁ c₁ a₁ co₁ h1Ne hAt₁ hLive₁ hm₁ hObj₁).2 ho₁ hRO₁
                  have hS₂ := (hOther₁ l₂ c₂ a₂ co₂ h2Ne hAt₂ hLive₂ hm₂ hObj₂).2 ho₂ hRO₂
                  rw [hS₁] at hRead₁; cases hRead₁
                  rw [hS₂] at hRead₂; cases hRead₂
                  exact hRel.disjoint l₁ l₂ c₁ c₂ a₁ a₂ hdr₁ hdr₂ hNe hAt₁ hLive₁ hAt₂ hLive₂
                    hm₁ hm₂ hRO₁ hRO₂
              have hLiveDrop : liveCount h₁ + 1 = liveCount h := liveCount_markDead hAt hCellLive
              have hFuel' : liveCount h₁ ≤ fuel' := by omega
              have hFoldRel := release_children (addrMap := addrMap) (depth := depth)
                (fuel := fuel') #[] (fun h s => SpecHeapRel h s addrMap)
                (fun rel obj count ok => ih rel obj count (fun _ => rfl) ok)
              have hSpecFold : c.objectFields.toList.foldlM (Spec.releaseAt depth) h₁ = .ok h' := by
                have hFieldsEq : cell.object.fields = c.objectFields := by
                  simp [hObjCtor, Spec.HeapObject.fields]
                rw [hFieldsEq] at hSpec
                simpa [h₁, Array.foldlM_toList] using hSpec
              obtain ⟨state', hFoldOk, hCurEnd, hLiveEnd, hRelEnd⟩ :=
                hFoldRel words c.objectFields.toList h₁ h' state₁
                  (by simpa using hWordsLen)
                  (fun i w v' hw hv => hWordsRel i w v' hw (by simpa using hv))
                  hRel₁ hFuel' hSpecFold
              have hNotGt1 : ¬ (1 < hdr.refCount.toNat) := by omega
              refine ⟨state', ?_, hCurEnd, by omega, hRelEnd⟩
              unfold decrementReferenceOnceFuel
              rw [hHeap]
              change (do
                let header ← liftMemory (state.readLiveHeader objWord)
                if header.isPromotedTag = true then
                  if check = true then pure state else throw (ConcreteError.source .expectedHeapReference)
                else if header.persistent || header.isFrozen then pure state
                else if header.refCount == 0 then throw (ConcreteError.sourceAddress (.referenceCountUnderflow objWord))
                else if 1 < header.refCount.toNat then
                  writeLiveHeader state objWord { header with refCount := UInt32.ofNat (header.refCount.toNat - 1) }
                else do
                  let owned ← readOwnedReferences state objWord header
                  let state ← writeLiveHeader state objWord header.forRelease
                  owned.foldlM (init := state) fun state child =>
                    decrementReferenceOnceFuel fuel' state child true) = .ok state'
              rw [hHdrRead]
              simp only [liftMemory, Bind.bind, Except.bind, hNotPromoted, hPersF, hFrozF,
                hRcNeZero, hNotGt1, Bool.or_self, Bool.false_eq_true, ↓reduceIte]
              rw [hOwnedRead]
              have hWLH : writeLiveHeader state objWord hdr.forRelease = .ok state₁ := by
                unfold writeLiveHeader; rw [hWriteDead]; rfl
              rw [hWLH]
              exact hFoldOk

/-- Expose the two facts supplied by the source release guards. -/
theorem spec_release_decompose {h h' : Spec.Heap .bits32} {v : Spec.Value .bits32}
    {check : Bool} {known : Option Nat} (hRelease : Spec.release h v check known = .ok h') :
    ((v = .erased ∨ (∃ p b, v = .object (.tagged p b))) → check = true) ∧
    Spec.releaseAt h.size h v = .ok h' := by
  have hCheckOk : (v = .erased ∨ (∃ p b, v = .object (.tagged p b))) → check = true := by
    intro hNonHeap
    cases known with
    | some n =>
      unfold Spec.release Spec.need at hRelease
      rcases hNonHeap with rfl | ⟨p, b, rfl⟩ <;>
        simp [Spec.Value.loc?, Bind.bind, Except.bind] at hRelease
    | none =>
      cases check with
      | true => rfl
      | false =>
        unfold Spec.release Spec.ensure at hRelease
        rcases hNonHeap with rfl | ⟨p, b, rfl⟩ <;>
          simp [Spec.Value.loc?, Bind.bind, Except.bind] at hRelease
  have hReleaseAt : Spec.releaseAt h.size h v = .ok h' := by
    unfold Spec.release at hRelease
    cases known with
    | some n =>
      simp only [Bind.bind, Except.bind] at hRelease
      cases hLoc : Spec.need v.loc? with
      | error e => rw [hLoc] at hRelease; contradiction
      | ok l =>
        rw [hLoc] at hRelease; dsimp only at hRelease
        cases hLv : Spec.live h l with
        | error e => rw [hLv] at hRelease; contradiction
        | ok cell =>
          rw [hLv] at hRelease; dsimp only at hRelease
          cases hObj : cell.object with
          | ctor c =>
            rw [hObj] at hRelease; dsimp only at hRelease
            simp only [Spec.ensure] at hRelease
            by_cases hCnt : (n == c.objectFields.size) = true
            · simpa [hCnt] using hRelease
            · simp [hCnt] at hRelease
          | _ => rw [hObj] at hRelease; contradiction
    | none =>
      cases check with
      | true => simpa using hRelease
      | false =>
        simp only [Bool.not_false, ↓reduceIte, Spec.ensure, Bind.bind, Except.bind] at hRelease
        by_cases hSome : v.loc?.isSome = true
        · simpa [hSome] using hRelease
        · simp [hSome] at hRelease
  exact ⟨hCheckOk, hReleaseAt⟩

/-- `dec` / `Spec.release`: concrete `decrementReferenceOnce` refines
`Spec.release` (handling erased/tagged no-ops, persistent/frozen no-ops,
`rc > 1` decrement, and recursive `rc == 1` release) with automatic fuel
sufficiency from `SpecHeapRel`. -/
theorem spec_dec_refines
    {h : Spec.Heap .bits32} {state : MemoryState} {addrMap : AddrMap}
    (hRel : SpecHeapRel h state addrMap)
    {objWord : Word32} {v : Spec.Value .bits32}
    (hObjRel : SpecObjectRel addrMap objWord v)
    {check : Bool} {known : Option Nat} {h' : Spec.Heap .bits32}
    (hRelease : Spec.release h v check known = .ok h') :
    ∃ state' : MemoryState,
      decrementReferenceOnce state objWord check = .ok state' ∧
      state'.heapCursor = state.heapCursor ∧
      SpecHeapRel h' state' addrMap := by
  obtain ⟨hCheckOk, hReleaseAt⟩ := spec_release_decompose hRelease
  have hFuel : liveCount h ≤ state.heapCursor / headerBytes + 1 :=
    Nat.le_trans hRel.liveCount_le_fuel (Nat.le_succ _)
  obtain ⟨state', hDec, hCur, _, hRel'⟩ :=
    spec_releaseAt_refines_fuel h.size hRel hObjRel hFuel hCheckOk hReleaseAt
  exact ⟨state', hDec, hCur, hRel'⟩

/-! ## 5. Exclusive In-Place Constructor Mutations & Shallow `del` -/

/-- Helper unpacking `Spec.modifyCtor`. -/
theorem spec_modifyCtor_decompose
    {h h' : Spec.Heap .bits32} {v : Spec.Value .bits32}
    {f : Spec.Constructor .bits32 → Spec.Exec (Spec.Constructor .bits32)}
    (hMod : Spec.modifyCtor h v f = .ok h') :
    ∃ l cell c c',
      v = .object (.heap l) ∧
      h[l]? = some cell ∧ cell.live = true ∧ cell.exclusive = true ∧
      cell.object = .ctor c ∧ f c = .ok c' ∧
      h' = h.setIfInBounds l { cell with object := .ctor c' } := by
  unfold Spec.modifyCtor Spec.need Spec.ensure at hMod
  cases v with
  | scalar _ => simp [Spec.Value.loc?, Bind.bind, Except.bind] at hMod
  | erased => simp [Spec.Value.loc?, Bind.bind, Except.bind] at hMod
  | object ref =>
    cases ref with
    | tagged _ _ => simp [Spec.Value.loc?, Bind.bind, Except.bind] at hMod
    | heap l =>
      simp only [Spec.Value.loc?, Bind.bind, Except.bind] at hMod
      cases hLv : Spec.live h l with
      | error e => rw [hLv] at hMod; contradiction
      | ok cell =>
        rw [hLv] at hMod
        obtain ⟨hAt, hCellLive⟩ := spec_live_iff.mp hLv
        cases hExcl : cell.exclusive with
        | false => simp [hExcl] at hMod
        | true =>
          simp only [hExcl, ↓reduceIte] at hMod
          cases hObj : cell.object with
          | ctor c =>
            rw [hObj] at hMod; dsimp only at hMod
            cases hF : f c with
            | error e => rw [hF] at hMod; contradiction
            | ok c' =>
              rw [hF] at hMod; dsimp only at hMod
              simp only [pure, Except.pure, Except.ok.injEq] at hMod
              exact ⟨l, cell, c, c', rfl, hAt, hCellLive, hExcl, hObj, hF, hMod.symm⟩
          | _ => rw [hObj] at hMod; contradiction

/-- `setTag`: exclusive constructor tag update refines `Concrete.writeTag`. -/
theorem spec_setTag_refines
    {h h' : Spec.Heap .bits32} {state : MemoryState} {addrMap : AddrMap}
    (hRel : SpecHeapRel h state addrMap)
    {objWord : Word32} {objVal : Spec.Value .bits32}
    (hValRel : SpecValueRel addrMap (.word32 objWord) objVal)
    {tag : Nat} (hTagFit : tag < UInt32.size)
    (hMod : Spec.modifyCtor h objVal (fun c => .ok { c with tag := tag }) = .ok h') :
    ∃ state' : MemoryState,
      writeTag state objWord tag = .ok state' ∧
      state'.heapCursor = state.heapCursor ∧
      SpecHeapRel h' state' addrMap := by
  obtain ⟨l, cell, c, c', hObjEq, hAt, hCellLive, _, hObjCtor, hF, hHeapEq⟩ :=
    spec_modifyCtor_decompose hMod
  cases hF; subst hObjEq; subst hHeapEq
  cases hValRel with
  | heap _ _ hMap hHeap =>
    have hLt : l < h.size := (Array.getElem?_eq_some_iff.mp hAt).1
    obtain ⟨c0, hEqC, hCellRel⟩ := hRel.liveCtor hAt hCellLive hMap
    rw [hObjCtor] at hEqC; cases hEqC
    obtain ⟨hdr, hHdrRead, hKind, hAllocGe, hExtent, _, hAux1, hAux2, hAux3, hRc⟩ :=
      hCellRel.header
    have hFacts := MemoryState.PrefixExtension.readLiveHeader_facts state objWord hdr hHdrRead
    have hHdrInBounds : objWord.value + headerBytes ≤ state.memory.size := by omega
    let newHdr : Header := { hdr with aux0 := UInt32.ofNat tag }
    obtain ⟨mem', hWrite, _⟩ := Header.write_spec state.memory objWord newHdr hHdrInBounds
    let state' : MemoryState := { state with memory := mem' }
    obtain ⟨hFrontier', hSizeEq, hNewHdrRead, hOther⟩ :=
      specHeapRel_writeHeader_other hRel hAt hCellLive hMap hHdrRead hExtent hWrite
    have hCtorHdr := readConstructorHeader_eq_ok_of_readLiveHeader state objWord hdr hHdrRead hKind
    have hWriteTagOk : writeTag state objWord tag = .ok state' := by
      unfold writeTag
      rw [hCtorHdr]
      simp only [Bind.bind, Except.bind, uint32Field_eq_ok "constructor tag" tag hTagFit]
      change (do
        let mem ← liftMemory (newHdr.write state.memory objWord)
        return ({ state with memory := mem } : MemoryState)) = .ok state'
      rw [hWrite]; rfl
    have hNewLiveRead : state'.readLiveHeader objWord = .ok newHdr := by
      unfold MemoryState.readLiveHeader
      simp [state', hHeap, hNewHdrRead, Bind.bind, Except.bind, newHdr,
        hFacts.2.2.1, hFacts.2.2.2.1, hFacts.2.2.2.2.1, hSizeEq, hFacts.2.2.2.2.2]
      rfl
    have hCtorHdr' := readConstructorHeader_eq_ok_of_readLiveHeader state' objWord newHdr hNewLiveRead
      (by simpa [newHdr] using hKind)
    have hByteAfterHdr : ∀ off, objWord.value + headerBytes ≤ off →
        mem'.readByte off = state.memory.readByte off := fun off hOff =>
      Header.readByte_of_write_eq_ok_other state.memory mem' objWord newHdr off hHdrInBounds hWrite (.inr hOff)
    have hSelfRel : SpecCtorCellRel state' addrMap objWord
        { cell with object := .ctor { c with tag := tag } } { c with tag := tag } := by
      refine {
        header := ⟨newHdr, hNewLiveRead, by simpa [newHdr] using hKind,
          by simpa [newHdr, specCtorAllocationBytes] using hAllocGe,
          by simpa [newHdr] using hExtent,
          by simp [newHdr, UInt32.toNat_ofNat_of_lt' hTagFit],
          by simpa [newHdr] using hAux1, by simpa [newHdr] using hAux2,
          by simpa [newHdr] using hAux3,
          by simpa [SpecRcRel, newHdr, Header.isFrozen] using hRc⟩
        objectFields := ?_
        usizeFields := ?_
        scalarBytes := ?_ }
      · intro i v hv
        obtain ⟨w, hFieldRead, hFieldObj⟩ := hCellRel.objectFields i v hv
        have hi : i < c.objectFields.size := (Array.getElem?_eq_some_iff.mp hv).1
        refine ⟨w, ?_, hFieldObj⟩
        have hEq : readObjectField state' objWord i = readObjectField state objWord i := by
          unfold readObjectField
          rw [hCtorHdr', hCtorHdr]
          simp only [Bind.bind, Except.bind, newHdr, hAux1, hi, ↓reduceIte]
          change liftMemory (mem'.readWord32 _) = liftMemory (state.memory.readWord32 _)
          rw [readWord32_of_bytes_eq (fun k _ => hByteAfterHdr _ (by omega))]
        rw [hEq]; exact hFieldRead
      · intro i u hu
        have hi : i < c.usizeFields.size := (Array.getElem?_eq_some_iff.mp hu).1
        have hEq : readUSizeField state' objWord i = readUSizeField state objWord i := by
          unfold readUSizeField
          rw [hCtorHdr', hCtorHdr]
          simp only [Bind.bind, Except.bind, newHdr, hAux1, hAux2, hi, ↓reduceIte]
          change liftMemory (mem'.readUInt32 _) = liftMemory (state.memory.readUInt32 _)
          rw [readUInt32_of_bytes_eq (fun k _ => hByteAfterHdr _ (by omega))]
        rw [hEq]; exact hCellRel.usizeFields i u hu
      · intro off b hb
        rw [hByteAfterHdr _ (by omega)]
        exact hCellRel.scalarBytes off b hb
    refine ⟨state', hWriteTagOk, rfl, ?_⟩
    refine {
      frontier := hFrontier'
      cursorPos := hRel.cursorPos
      domainBound := fun loc a hm => by simp [hRel.domainBound loc a hm]
      liveMapped := ?_
      disjoint := ?_ }
    · intro loc cell' hAt' hLive'
      by_cases hEq : loc = l
      · subst hEq
        rw [array_getElem?_setIfInBounds_same h _ hLt] at hAt'
        cases hAt'
        exact ⟨objWord, hMap, hHeap, hSelfRel⟩
      · rw [array_getElem?_setIfInBounds_other h _ hEq] at hAt'
        obtain ⟨a', hm', hHeap', hObj'⟩ := hRel.liveMapped loc cell' hAt' hLive'
        cases hObjEq' : cell'.object <;> simp [hObjEq'] at hObj' ⊢
        exact ⟨a', hm', hHeap', (hOther loc cell' a' _ hEq hAt' hLive' hm' hObjEq').1⟩
    · intro l₁ l₂ c₁ c₂ a₁ a₂ hdr₁ hdr₂ hNe h₁ hLive₁ h₂ hLive₂ hm₁ hm₂ hRead₁ hRead₂
      have hToOld : ∀ loc cell' a' hdr',
          (h.setIfInBounds l { cell with object := .ctor { c with tag := tag } })[loc]? = some cell' →
          cell'.live = true → addrMap loc = some a' → state'.readLiveHeader a' = .ok hdr' →
          ∃ cellOld hdrOld,
            h[loc]? = some cellOld ∧ cellOld.live = true ∧
            state.readLiveHeader a' = .ok hdrOld ∧
            hdr'.allocationBytes = hdrOld.allocationBytes := by
        intro loc cell' a' hdr' hAt' hLive' hm' hRead'
        by_cases hEq : loc = l
        · subst hEq
          rw [hMap] at hm'; cases hm'
          rw [hNewLiveRead] at hRead'; cases hRead'
          exact ⟨cell, hdr, hAt, hCellLive, hHdrRead, rfl⟩
        · rw [array_getElem?_setIfInBounds_other h _ hEq] at hAt'
          obtain ⟨c'', hObj'', hRel''⟩ := hRel.liveCtor hAt' hLive' hm'
          obtain ⟨hdrOld, hReadOld, _⟩ := hRel''.header
          have hSame := (hOther loc cell' a' c'' hEq hAt' hLive' hm' hObj'').2 hdrOld hReadOld
          rw [hSame] at hRead'; cases hRead'
          exact ⟨cell', hdr', hAt', hLive', hReadOld, rfl⟩
      obtain ⟨co₁, ho₁, hAt₁, hL₁, hR₁, hAB₁⟩ := hToOld l₁ c₁ a₁ hdr₁ h₁ hLive₁ hm₁ hRead₁
      obtain ⟨co₂, ho₂, hAt₂, hL₂, hR₂, hAB₂⟩ := hToOld l₂ c₂ a₂ hdr₂ h₂ hLive₂ hm₂ hRead₂
      rw [hAB₁, hAB₂]
      exact hRel.disjoint l₁ l₂ co₁ co₂ a₁ a₂ ho₁ ho₂ hNe hAt₁ hL₁ hAt₂ hL₂ hm₁ hm₂ hR₁ hR₂

/-- Shared payload-region write framing helper: any write modifying only bytes
inside `[wLo, wHi) ⊆ [addr.value + headerBytes, addr.value + hdr.allocationBytes.toNat)`
preserves `FrontierInvariant`, the live header of `addr`, and `SpecCtorCellRel`
of every other live cell `l' ≠ l`. -/
private theorem specHeapRel_payloadWrite_frame
    {h : Spec.Heap .bits32} {state : MemoryState} {addrMap : AddrMap}
    (hRel : SpecHeapRel h state addrMap)
    {l : Spec.Location} {cell : Spec.HeapCell .bits32} {addr : Word32} {hdr : Header}
    (hAt : h[l]? = some cell) (hLive : cell.live = true)
    (hMap : addrMap l = some addr)
    (hRead : state.readLiveHeader addr = .ok hdr)
    (hExtent : addr.value + hdr.allocationBytes.toNat ≤ state.heapCursor)
    {mem' : LinearMemory} {wLo wHi : Nat}
    (hSize : mem'.size = state.memory.size)
    (hAfterHdr : addr.value + headerBytes ≤ wLo)
    (hWithin : wHi ≤ addr.value + hdr.allocationBytes.toNat)
    (hByteFrame : ∀ off, off < wLo ∨ wHi ≤ off →
      mem'.readByte off = state.memory.readByte off) :
    let state' : MemoryState := { state with memory := mem' }
    state'.FrontierInvariant ∧
    state'.readLiveHeader addr = .ok hdr ∧
    (∀ l' cell' a' c',
      l' ≠ l → h[l']? = some cell' → cell'.live = true →
      addrMap l' = some a' → cell'.object = .ctor c' →
      SpecCtorCellRel state' addrMap a' cell' c' ∧
      (∀ hdr', state.readLiveHeader a' = .ok hdr' → state'.readLiveHeader a' = .ok hdr')) := by
  let state' : MemoryState := { state with memory := mem' }
  have hStateMemSize : state.memory.size ≤ state'.memory.size := by
    change state.memory.size ≤ mem'.size; omega
  have hFrontier' : state'.FrontierInvariant := by
    refine {
      cursorAligned := hRel.frontier.cursorAligned
      cursorInBounds := by simpa [state', hSize] using hRel.frontier.cursorInBounds
      unusedZero := ?_ }
    intro byte hGe hLt
    have hGe0 : state.heapCursor ≤ byte := hGe
    have hOldLt : byte < state.memory.size := by
      have hLtMem : byte < mem'.size := hLt
      omega
    have hOldZero := hRel.frontier.unusedZero byte hGe0 hOldLt
    have hFr := hByteFrame byte (Or.inr (by omega))
    cases hNew : mem'[byte]? with
    | none => simp [LinearMemory.readByte, hNew, hOldZero] at hFr
    | some b =>
      simp [LinearMemory.readByte, hNew, hOldZero] at hFr
      subst b; rfl
  have hSelfRead : state'.readLiveHeader addr = .ok hdr :=
    readLiveHeader_of_bytes_eq hStateMemSize hRead (fun off _ hHi =>
      hByteFrame off (Or.inl (by omega)))
  refine ⟨hFrontier', hSelfRead, ?_⟩
  intro l' cell' a' c' hNe hAt' hLive' hMap' hObj'
  obtain ⟨c'', hEqC, hCellRel'⟩ := hRel.liveCtor hAt' hLive' hMap'
  rw [hObj'] at hEqC; cases hEqC
  have hOtherBytes : ∀ hdr', state.readLiveHeader a' = .ok hdr' →
      ∀ off, a'.value ≤ off → off < a'.value + hdr'.allocationBytes.toNat →
        mem'.readByte off = state.memory.readByte off := by
    intro hdr' hRead' off hLo hHi
    have hDisj := hRel.disjoint l' l cell' cell a' addr hdr' hdr hNe hAt' hLive' hAt hLive
      hMap' hMap hRead' hRead
    exact hByteFrame off (by rcases hDisj with hL | hR
                             · left; omega
                             · right; omega)
  refine ⟨hCellRel'.of_bytes_eq (AddrMap.Extends.refl _) (Nat.le_refl _) hStateMemSize hOtherBytes, ?_⟩
  intro hdr' hRead'
  have hMin' := (MemoryState.PrefixExtension.readLiveHeader_facts state a' hdr' hRead').2.2.2.1
  exact readLiveHeader_of_bytes_eq hStateMemSize hRead' (fun off hLo hHi =>
    hOtherBytes hdr' hRead' off hLo (by omega))

/-- Lift a single-cell payload mutation into full `SpecHeapRel`. -/
private theorem specHeapRel_of_self_ctor_update
    {h : Spec.Heap .bits32} {state state' : MemoryState} {addrMap : AddrMap}
    (hRel : SpecHeapRel h state addrMap)
    {l : Spec.Location} {cell : Spec.HeapCell .bits32} {addr : Word32} {hdr : Header}
    {c' : Spec.Constructor .bits32}
    (hAt : h[l]? = some cell) (hLive : cell.live = true)
    (hMap : addrMap l = some addr) (hHeap : addr.classify = .heap)
    (hRead : state.readLiveHeader addr = .ok hdr)
    (hRead' : state'.readLiveHeader addr = .ok hdr)
    (hCur : state'.heapCursor = state.heapCursor)
    (hFrontier' : state'.FrontierInvariant)
    (hSelf : SpecCtorCellRel state' addrMap addr { cell with object := .ctor c' } c')
    (hOther : ∀ l' cell' a' c0,
      l' ≠ l → h[l']? = some cell' → cell'.live = true →
      addrMap l' = some a' → cell'.object = .ctor c0 →
      SpecCtorCellRel state' addrMap a' cell' c0 ∧
      (∀ hdr', state.readLiveHeader a' = .ok hdr' → state'.readLiveHeader a' = .ok hdr')) :
    SpecHeapRel (h.setIfInBounds l { cell with object := .ctor c' }) state' addrMap := by
  have hLt : l < h.size := (Array.getElem?_eq_some_iff.mp hAt).1
  refine {
    frontier := hFrontier'
    cursorPos := by rw [hCur]; exact hRel.cursorPos
    domainBound := fun loc a hm => by simp [hRel.domainBound loc a hm]
    liveMapped := ?_
    disjoint := ?_ }
  · intro loc cell' hAt' hLive'
    by_cases hEq : loc = l
    · subst hEq
      rw [array_getElem?_setIfInBounds_same h _ hLt] at hAt'
      cases hAt'
      exact ⟨addr, hMap, hHeap, hSelf⟩
    · rw [array_getElem?_setIfInBounds_other h _ hEq] at hAt'
      obtain ⟨a', hm', hHeap', hObj'⟩ := hRel.liveMapped loc cell' hAt' hLive'
      cases hObjEq' : cell'.object <;> simp [hObjEq'] at hObj' ⊢
      exact ⟨a', hm', hHeap', (hOther loc cell' a' _ hEq hAt' hLive' hm' hObjEq').1⟩
  · intro l₁ l₂ c₁ c₂ a₁ a₂ hdr₁ hdr₂ hNe h₁ hLive₁ h₂ hLive₂ hm₁ hm₂ hRead₁ hRead₂
    have hToOld : ∀ loc cell' a' hdr',
        (h.setIfInBounds l { cell with object := .ctor c' })[loc]? = some cell' →
        cell'.live = true → addrMap loc = some a' → state'.readLiveHeader a' = .ok hdr' →
        ∃ cellOld, h[loc]? = some cellOld ∧ cellOld.live = true ∧
          state.readLiveHeader a' = .ok hdr' := by
      intro loc cell' a' hdr' hAt' hLive' hm' hRead''
      by_cases hEq : loc = l
      · subst hEq
        rw [hMap] at hm'; cases hm'
        rw [hRead'] at hRead''; cases hRead''
        exact ⟨cell, hAt, hLive, hRead⟩
      · rw [array_getElem?_setIfInBounds_other h _ hEq] at hAt'
        obtain ⟨c0, hObj0, hRel0⟩ := hRel.liveCtor hAt' hLive' hm'
        obtain ⟨hdrOld, hReadOld, _⟩ := hRel0.header
        have hSame := (hOther loc cell' a' c0 hEq hAt' hLive' hm' hObj0).2 hdrOld hReadOld
        rw [hSame] at hRead''; cases hRead''
        exact ⟨cell', hAt', hLive', hReadOld⟩
    obtain ⟨co₁, hAt₁, hL₁, hR₁⟩ := hToOld l₁ c₁ a₁ hdr₁ h₁ hLive₁ hm₁ hRead₁
    obtain ⟨co₂, hAt₂, hL₂, hR₂⟩ := hToOld l₂ c₂ a₂ hdr₂ h₂ hLive₂ hm₂ hRead₂
    exact hRel.disjoint l₁ l₂ co₁ co₂ a₁ a₂ hdr₁ hdr₂ hNe hAt₁ hL₁ hAt₂ hL₂ hm₁ hm₂ hR₁ hR₂

/-- `oset`: exclusive object-field update refines `Concrete.writeObjectField`. -/
theorem spec_oset_refines
    {h h' : Spec.Heap .bits32} {state : MemoryState} {addrMap : AddrMap}
    (hRel : SpecHeapRel h state addrMap)
    {objWord : Word32} {objVal : Spec.Value .bits32}
    (hValRel : SpecValueRel addrMap (.word32 objWord) objVal)
    {i : Nat} {fieldWord : Word32} {fieldVal : Spec.Value .bits32}
    (hFieldObj : SpecObjectRel addrMap fieldWord fieldVal)
    (hMod : Spec.modifyCtor h objVal (fun c => do
      Spec.ensure .cUB (i < c.objectFields.size)
      return { c with objectFields := c.objectFields.setIfInBounds i fieldVal }) = .ok h') :
    ∃ state' : MemoryState,
      writeObjectField state objWord i fieldWord = .ok state' ∧
      state'.heapCursor = state.heapCursor ∧
      SpecHeapRel h' state' addrMap := by
  obtain ⟨l, cell, c, c', hObjEq, hAt, hCellLive, _, hObjCtor, hF, hHeapEq⟩ :=
    spec_modifyCtor_decompose hMod
  subst hObjEq; subst hHeapEq
  unfold Spec.ensure at hF
  split at hF
  · rename_i hi
    simp only [decide_eq_true_eq] at hi
    simp only [Bind.bind, Except.bind, pure, Except.pure, Except.ok.injEq] at hF
    subst hF
    cases hValRel with
    | heap _ _ hMap hHeap =>
      obtain ⟨c0, hEqC, hCellRel⟩ := hRel.liveCtor hAt hCellLive hMap
      rw [hObjCtor] at hEqC; cases hEqC
      obtain ⟨hdr, hHdrRead, hKind, hAllocGe, hExtent, hAux0, hAux1, hAux2, hAux3, hRc⟩ :=
        hCellRel.header
      have hRawLe : headerBytes + target.semanticSlotBytes *
          (c.objectFields.size + c.usizeFields.size) + c.scalarBytes.size ≤
          hdr.allocationBytes.toNat :=
        Nat.le_trans (specCtorAllocationBytes_ge_raw c) hAllocGe
      let slotOff := objectFieldAddress objWord.value i
      have hWithin : slotOff + 4 ≤ objWord.value + hdr.allocationBytes.toNat := by
        simp [slotOff, objectFieldAddress, target] at hRawLe ⊢; omega
      have hInMem : slotOff + 3 < state.memory.size := by
        have hCur := hRel.frontier.cursorInBounds; omega
      obtain ⟨mem', hWriteU32, hSizeEq, _, _, _, _, hByteFrame0⟩ :=
        LinearMemory.writeUInt32_spec state.memory slotOff (UInt32.ofNat fieldWord.value) hInMem
      let state' : MemoryState := { state with memory := mem' }
      have hOldFieldRead : ∃ oldW, readObjectField state objWord i = .ok oldW := by
        obtain ⟨oldW, hRd, _⟩ := hCellRel.objectFields i c.objectFields[i] (Array.getElem?_eq_getElem hi)
        exact ⟨oldW, hRd⟩
      obtain ⟨oldW, hOldRd⟩ := hOldFieldRead
      have hWriteOk : writeObjectField state objWord i fieldWord = .ok state' := by
        unfold writeObjectField
        rw [hOldRd]
        simp only [Bind.bind, Except.bind]
        change (do
          let mem ← liftMemory (state.memory.writeUInt32 slotOff (UInt32.ofNat fieldWord.value))
          return ({ state with memory := mem } : MemoryState)) = .ok state'
        rw [hWriteU32]; rfl
      have hByteFrame : ∀ off, off < slotOff ∨ slotOff + 4 ≤ off →
          mem'.readByte off = state.memory.readByte off := fun off hDisj =>
        hByteFrame0 off (by omega) (by omega) (by omega) (by omega)
      obtain ⟨hFrontier', hSelfHdr', hOther⟩ :=
        specHeapRel_payloadWrite_frame hRel hAt hCellLive hMap hHdrRead hExtent
          hSizeEq (by simp [slotOff, objectFieldAddress]) hWithin hByteFrame
      have hCtorHdr := readConstructorHeader_eq_ok_of_readLiveHeader state objWord hdr hHdrRead hKind
      have hCtorHdr' := readConstructorHeader_eq_ok_of_readLiveHeader state' objWord hdr hSelfHdr' hKind
      let cNew : Spec.Constructor .bits32 :=
        { c with objectFields := c.objectFields.setIfInBounds i fieldVal }
      have hSelfRel : SpecCtorCellRel state' addrMap objWord { cell with object := .ctor cNew } cNew := by
        refine {
          header := ⟨hdr, hSelfHdr', hKind,
            by simpa [specCtorAllocationBytes, cNew] using hAllocGe, hExtent,
            hAux0, by simpa [cNew] using hAux1, hAux2, hAux3, hRc⟩
          objectFields := ?_
          usizeFields := ?_
          scalarBytes := ?_ }
        · intro j v hv
          by_cases hj : j = i
          · subst hj
            rw [array_getElem?_setIfInBounds_same _ _ hi] at hv; cases hv
            refine ⟨fieldWord, ?_, hFieldObj⟩
            unfold readObjectField
            rw [hCtorHdr']
            simp only [Bind.bind, Except.bind, hAux1, hi, ↓reduceIte]
            have hRdBack : mem'.readWord32 slotOff = .ok fieldWord :=
              LinearMemory.readWord32_of_writeWord32_eq_ok state.memory mem' slotOff fieldWord hInMem hWriteU32
            simpa [slotOff, objectFieldAddress, liftMemory] using congrArg liftMemory hRdBack
          · rw [array_getElem?_setIfInBounds_other _ _ hj] at hv
            obtain ⟨w, hRdOld, hObjOld⟩ := hCellRel.objectFields j v hv
            have hjLt : j < c.objectFields.size := (Array.getElem?_eq_some_iff.mp hv).1
            refine ⟨w, ?_, hObjOld⟩
            have hEq : readObjectField state' objWord j = readObjectField state objWord j := by
              unfold readObjectField
              rw [hCtorHdr', hCtorHdr]
              simp only [Bind.bind, Except.bind, hAux1, hjLt, ↓reduceIte]
              change liftMemory (mem'.readWord32 _) = liftMemory (state.memory.readWord32 _)
              rw [readWord32_of_bytes_eq (fun k hk =>
                hByteFrame _ (by simp [slotOff, objectFieldAddress, target]; omega))]
            rw [hEq]; exact hRdOld
        · intro j u hu
          have hjLt : j < c.usizeFields.size := (Array.getElem?_eq_some_iff.mp hu).1
          have hEq : readUSizeField state' objWord j = readUSizeField state objWord j := by
            unfold readUSizeField
            rw [hCtorHdr', hCtorHdr]
            simp only [Bind.bind, Except.bind, hAux1, hAux2, hjLt, ↓reduceIte]
            change liftMemory (mem'.readUInt32 _) = liftMemory (state.memory.readUInt32 _)
            rw [readUInt32_of_bytes_eq (fun k hk =>
              hByteFrame _ (by simp [slotOff, objectFieldAddress, target]; omega))]
          rw [hEq]; exact hCellRel.usizeFields j u hu
        · intro off b hb
          rw [hByteFrame _ (Or.inr (by simp [slotOff, objectFieldAddress, target, cNew]; omega))]
          simpa [cNew] using hCellRel.scalarBytes off b hb
      exact ⟨state', hWriteOk, rfl,
        specHeapRel_of_self_ctor_update hRel hAt hCellLive hMap hHeap hHdrRead hSelfHdr'
          rfl hFrontier' hSelfRel hOther⟩
  · simp [Bind.bind, Except.bind] at hF

/-- `uset`: exclusive `USize` slot update refines `Concrete.writeUSizeSlot`. -/
theorem spec_uset_refines
    {h h' : Spec.Heap .bits32} {state : MemoryState} {addrMap : AddrMap}
    (hRel : SpecHeapRel h state addrMap)
    {objWord : Word32} {objVal : Spec.Value .bits32}
    (hValRel : SpecValueRel addrMap (.word32 objWord) objVal)
    {slot : Nat} (u : Spec.USizeVal .bits32)
    (hMod : Spec.modifyCtor h objVal (fun c => do
      let idx ← c.usizeIndex slot
      return { c with usizeFields := c.usizeFields.setIfInBounds idx (some u) }) = .ok h') :
    ∃ state' : MemoryState,
      writeUSizeSlot state objWord slot (UInt32.ofBitVec u) = .ok state' ∧
      state'.heapCursor = state.heapCursor ∧
      SpecHeapRel h' state' addrMap := by
  obtain ⟨l, cell, c, c', hObjEq, hAt, hCellLive, _, hObjCtor, hF, hHeapEq⟩ :=
    spec_modifyCtor_decompose hMod
  subst hObjEq; subst hHeapEq
  unfold Spec.Constructor.usizeIndex Spec.ensure at hF
  split at hF
  · rename_i hCond
    simp only [Bool.and_eq_true, decide_eq_true_eq] at hCond
    simp only [Bind.bind, Except.bind, pure, Except.pure, Except.ok.injEq] at hF
    subst hF
    let idx := slot - c.objectFields.size
    have hIdxLt : idx < c.usizeFields.size := by omega
    cases hValRel with
    | heap _ _ hMap hHeap =>
      obtain ⟨c0, hEqC, hCellRel⟩ := hRel.liveCtor hAt hCellLive hMap
      rw [hObjCtor] at hEqC; cases hEqC
      obtain ⟨hdr, hHdrRead, hKind, hAllocGe, hExtent, hAux0, hAux1, hAux2, hAux3, hRc⟩ :=
        hCellRel.header
      have hRawLe : headerBytes + target.semanticSlotBytes *
          (c.objectFields.size + c.usizeFields.size) + c.scalarBytes.size ≤
          hdr.allocationBytes.toNat :=
        Nat.le_trans (specCtorAllocationBytes_ge_raw c) hAllocGe
      let slotOff := objWord.value + headerBytes +
        target.semanticSlotBytes * (c.objectFields.size + idx)
      have hWithin : slotOff + 4 ≤ objWord.value + hdr.allocationBytes.toNat := by
        simp [slotOff, target] at hRawLe ⊢; omega
      have hInMem : slotOff + 3 < state.memory.size := by
        have hCur := hRel.frontier.cursorInBounds; omega
      obtain ⟨mem', hWriteU32, hSizeEq, _, _, _, _, hByteFrame0⟩ :=
        LinearMemory.writeUInt32_spec state.memory slotOff (UInt32.ofBitVec u) hInMem
      let state' : MemoryState := { state with memory := mem' }
      have hCtorHdr := readConstructorHeader_eq_ok_of_readLiveHeader state objWord hdr hHdrRead hKind
      have hWriteFieldOk : writeUSizeField state objWord idx (UInt32.ofBitVec u) = .ok state' := by
        unfold writeUSizeField
        rw [hCtorHdr]
        simp only [Bind.bind, Except.bind, hAux1, hAux2, hIdxLt, ↓reduceIte]
        change (do
          let mem ← liftMemory (state.memory.writeUInt32 slotOff (UInt32.ofBitVec u))
          return ({ state with memory := mem } : MemoryState)) = .ok state'
        rw [hWriteU32]; rfl
      have hWriteSlotOk : writeUSizeSlot state objWord slot (UInt32.ofBitVec u) = .ok state' := by
        unfold writeUSizeSlot
        rw [hCtorHdr]
        simp only [Bind.bind, Except.bind, hAux1, hAux2, hCond.1, hCond.2, decide_true,
          Bool.and_self, ↓reduceIte]
        exact hWriteFieldOk
      have hByteFrame : ∀ off, off < slotOff ∨ slotOff + 4 ≤ off →
          mem'.readByte off = state.memory.readByte off := fun off hDisj =>
        hByteFrame0 off (by omega) (by omega) (by omega) (by omega)
      obtain ⟨hFrontier', hSelfHdr', hOther⟩ :=
        specHeapRel_payloadWrite_frame hRel hAt hCellLive hMap hHdrRead hExtent
          hSizeEq (by simp [slotOff]) hWithin hByteFrame
      have hCtorHdr' := readConstructorHeader_eq_ok_of_readLiveHeader state' objWord hdr hSelfHdr' hKind
      let cNew : Spec.Constructor .bits32 :=
        { c with usizeFields := c.usizeFields.setIfInBounds idx (some u) }
      have hSelfRel : SpecCtorCellRel state' addrMap objWord { cell with object := .ctor cNew } cNew := by
        refine {
          header := ⟨hdr, hSelfHdr', hKind,
            by simpa [specCtorAllocationBytes, cNew] using hAllocGe, hExtent,
            hAux0, hAux1, by simpa [cNew] using hAux2, hAux3, hRc⟩
          objectFields := ?_
          usizeFields := ?_
          scalarBytes := ?_ }
        · intro j v hv
          obtain ⟨w, hRdOld, hObjOld⟩ := hCellRel.objectFields j v hv
          have hjLt : j < c.objectFields.size := (Array.getElem?_eq_some_iff.mp hv).1
          refine ⟨w, ?_, hObjOld⟩
          have hEq : readObjectField state' objWord j = readObjectField state objWord j := by
            unfold readObjectField
            rw [hCtorHdr', hCtorHdr]
            simp only [Bind.bind, Except.bind, hAux1, hjLt, ↓reduceIte]
            change liftMemory (mem'.readWord32 _) = liftMemory (state.memory.readWord32 _)
            rw [readWord32_of_bytes_eq (fun k hk =>
              hByteFrame _ (Or.inl (by simp [slotOff, target]; omega)))]
          rw [hEq]; exact hRdOld
        · intro j u' hu'
          by_cases hj : j = idx
          · subst hj
            rw [array_getElem?_setIfInBounds_same _ _ hIdxLt] at hu'
            cases hu'
            unfold readUSizeField
            rw [hCtorHdr']
            simp only [Bind.bind, Except.bind, hAux1, hAux2, hIdxLt, ↓reduceIte]
            have hRdBack := LinearMemory.readUInt32_of_writeUInt32_eq_ok state.memory mem'
              slotOff (UInt32.ofBitVec u) hInMem hWriteU32
            simpa [slotOff, liftMemory] using congrArg liftMemory hRdBack
          · rw [array_getElem?_setIfInBounds_other _ _ hj] at hu'
            have hjLt : j < c.usizeFields.size := (Array.getElem?_eq_some_iff.mp hu').1
            have hEq : readUSizeField state' objWord j = readUSizeField state objWord j := by
              unfold readUSizeField
              rw [hCtorHdr', hCtorHdr]
              simp only [Bind.bind, Except.bind, hAux1, hAux2, hjLt, ↓reduceIte]
              change liftMemory (mem'.readUInt32 _) = liftMemory (state.memory.readUInt32 _)
              rw [readUInt32_of_bytes_eq (fun k hk =>
                hByteFrame _ (by simp [slotOff, target]; omega))]
            rw [hEq]; exact hCellRel.usizeFields j u' hu'
        · intro off b hb
          rw [hByteFrame _ (Or.inr (by simp [slotOff, target, cNew]; omega))]
          simpa [cNew] using hCellRel.scalarBytes off b hb
      exact ⟨state', hWriteSlotOk, rfl,
        specHeapRel_of_self_ctor_update hRel hAt hCellLive hMap hHeap hHdrRead hSelfHdr'
          rfl hFrontier' hSelfRel hOther⟩
  · simp [Bind.bind, Except.bind] at hF

/-! ### Little-Endian Byte-Decomposition Bridges for `sset` -/

private theorem specWrite_bytes_eq {c c' : Spec.Constructor .bits32} {slot off : Nat}
    {sv : Spec.ScalarValue .bits32}
    (hWrite : c.write slot off sv = .ok c') :
    let n := sv.type.byteWidth .bits32
    sv.type ≠ .usize ∧ slot = c.objectFields.size + c.usizeFields.size ∧
    off + n ≤ c.scalarBytes.size ∧
    c'.tag = c.tag ∧
    c'.objectFields = c.objectFields ∧
    c'.usizeFields = c.usizeFields ∧
    c'.scalarBytes.size = c.scalarBytes.size ∧
    (∀ k < n, c'.scalarBytes[off + k]? = some (some (sv.bits / 256 ^ k).toUInt8)) ∧
    (∀ j, (j < off ∨ off + n ≤ j) → c'.scalarBytes[j]? = c.scalarBytes[j]?) := by
  unfold Spec.Constructor.write at hWrite
  cases hW : c.width slot off sv.type with
  | error e => rw [hW] at hWrite; contradiction
  | ok n =>
    rw [hW] at hWrite
    obtain ⟨hNEq, hNotU, hSlot, hFit⟩ := spec_ctor_width_decompose hW
    subst hNEq
    let n := sv.type.byteWidth .bits32
    let body : Nat → Array (Option UInt8) → Spec.Exec (Array (Option UInt8)) :=
      fun i bytes => Except.ok (bytes.setIfInBounds (off + i) (some (sv.bits / 256 ^ i).toUInt8))
    have hRangeEq :
        forIn [:n] c.scalarBytes (fun i __s =>
          pure (ForInStep.yield (__s.setIfInBounds (off + i) (some (sv.bits / 256 ^ i).toUInt8)))) =
        yieldRangeLoop body n 0 c.scalarBytes := by
      simpa [body, Bind.bind, Except.bind, pure, Except.pure] using
        forIn_range'_yield body n 0 c.scalarBytes
    change (do
      let __s ← forIn [:n] c.scalarBytes (fun i __s =>
        pure (ForInStep.yield (__s.setIfInBounds (off + i) (some (sv.bits / 256 ^ i).toUInt8))))
      pure { c with scalarBytes := __s }) = Except.ok c' at hWrite
    rw [hRangeEq] at hWrite
    have hLoop : ∀ (k s : Nat) (arr : Array (Option UInt8)),
        off + s + k ≤ arr.size →
        ∃ arr',
          yieldRangeLoop body k s arr = Except.ok arr' ∧
          arr'.size = arr.size ∧
          (∀ m, s ≤ m → m < s + k → arr'[off + m]? = some (some (sv.bits / 256 ^ m).toUInt8)) ∧
          (∀ j, (j < off + s ∨ off + s + k ≤ j) → arr'[j]? = arr[j]?) := by
      intro k
      induction k with
      | zero =>
        intro s arr _
        exact ⟨arr, rfl, rfl, fun _ h1 h2 => by omega, fun _ _ => rfl⟩
      | succ k ih =>
        intro s arr hFitK
        let mid := arr.setIfInBounds (off + s) (some (sv.bits / 256 ^ s).toUInt8)
        have hMidSize : mid.size = arr.size := array_size_setIfInBounds _ _ _
        obtain ⟨arr', hGo, hSize', hIn, hOut⟩ := ih (s + 1) mid (by omega)
        refine ⟨arr', ?_, hSize'.trans hMidSize, ?_, ?_⟩
        · simpa [yieldRangeLoop, body, Bind.bind, Except.bind, mid] using hGo
        · intro m hLo hHi
          by_cases hm : m = s
          · subst hm
            rw [hOut (off + m) (Or.inl (by omega))]
            exact array_getElem?_setIfInBounds_same arr _ (by omega)
          · exact hIn m (by omega) (by omega)
        · intro j hj
          rw [hOut j (by omega)]
          exact array_getElem?_setIfInBounds_other arr _ (by omega)
    obtain ⟨arr', hGo, hSize', hIn, hOut⟩ := hLoop n 0 c.scalarBytes (by simpa using hFit)
    rw [hGo] at hWrite
    simp only [Bind.bind, Except.bind, pure, Except.pure, Except.ok.injEq] at hWrite
    subst hWrite
    refine ⟨hNotU, hSlot, hFit, rfl, rfl, rfl, hSize',
      fun k hk => hIn k (Nat.zero_le k) (by omega),
      fun j hj => hOut j (by simpa using hj)⟩

private theorem nat_div_toUInt8_of_uint16 (v : UInt16) :
    (v.toNat / 256 ^ 0).toUInt8 = (v >>> UInt16.ofNat 0).toUInt8 ∧
    (v.toNat / 256 ^ 1).toUInt8 = (v >>> UInt16.ofNat 8).toUInt8 := by
  constructor <;> (
    apply UInt8.toNat_inj.mp
    simp only [Nat.toUInt8, UInt8.toNat_ofNat', UInt16.toNat_toUInt8,
      UInt16.toNat_shiftRight, UInt16.toNat_ofNat',
      Nat.reducePow, Nat.reduceMod, Nat.shiftRight_eq_div_pow, Nat.div_one])

private theorem nat_div_toUInt8_of_uint32 (v : UInt32) :
    (v.toNat / 256 ^ 0).toUInt8 = LinearMemory.byte32 v 0 ∧
    (v.toNat / 256 ^ 1).toUInt8 = LinearMemory.byte32 v 8 ∧
    (v.toNat / 256 ^ 2).toUInt8 = LinearMemory.byte32 v 16 ∧
    (v.toNat / 256 ^ 3).toUInt8 = LinearMemory.byte32 v 24 := by
  refine ⟨?_, ?_, ?_, ?_⟩ <;> (
    apply UInt8.toNat_inj.mp
    simp only [LinearMemory.byte32, Nat.toUInt8, UInt8.toNat_ofNat', UInt32.toNat_toUInt8,
      UInt32.toNat_shiftRight, UInt32.toNat_ofNat',
      Nat.reducePow, Nat.reduceMod, Nat.shiftRight_eq_div_pow, Nat.div_one])

private theorem nat_div_toUInt8_of_uint64 (v : UInt64) :
    (v.toNat / 256 ^ 0).toUInt8 = LinearMemory.byte32 v.toUInt32 0 ∧
    (v.toNat / 256 ^ 1).toUInt8 = LinearMemory.byte32 v.toUInt32 8 ∧
    (v.toNat / 256 ^ 2).toUInt8 = LinearMemory.byte32 v.toUInt32 16 ∧
    (v.toNat / 256 ^ 3).toUInt8 = LinearMemory.byte32 v.toUInt32 24 ∧
    (v.toNat / 256 ^ 4).toUInt8 = LinearMemory.byte32 (v >>> (32 : UInt64)).toUInt32 0 ∧
    (v.toNat / 256 ^ 5).toUInt8 = LinearMemory.byte32 (v >>> (32 : UInt64)).toUInt32 8 ∧
    (v.toNat / 256 ^ 6).toUInt8 = LinearMemory.byte32 (v >>> (32 : UInt64)).toUInt32 16 ∧
    (v.toNat / 256 ^ 7).toUInt8 = LinearMemory.byte32 (v >>> (32 : UInt64)).toUInt32 24 := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;> (
    apply UInt8.toNat_inj.mp
    simp only [LinearMemory.byte32, Nat.toUInt8, UInt8.toNat_ofNat', UInt32.toNat_toUInt8,
      UInt32.toNat_shiftRight, UInt32.toNat_ofNat', UInt64.toNat_toUInt32,
      UInt64.toNat_shiftRight, UInt64.reduceToNat,
      Nat.reducePow, Nat.reduceMod, Nat.shiftRight_eq_div_pow, Nat.div_one]
    have := v.toNat_lt; omega)

/-- Build `SpecCtorCellRel` after writing a contiguous `width`-byte scalar slice
into the scalar area of constructor `c` at `off`. -/
private theorem specCtorCellRel_after_scalar_write
    {h : Spec.Heap .bits32} {state : MemoryState} {addrMap : AddrMap}
    (hRel : SpecHeapRel h state addrMap)
    {l : Spec.Location} {cell : Spec.HeapCell .bits32} {addr : Word32}
    {c c' : Spec.Constructor .bits32} {hdr : Header}
    (hAt : h[l]? = some cell) (hCellLive : cell.live = true)
    (hMap : addrMap l = some addr) (hHeap : addr.classify = .heap)
    (hCellRel : SpecCtorCellRel state addrMap addr cell c)
    (hHdrRead : state.readLiveHeader addr = .ok hdr)
    (hKind : hdr.kind = .constructor)
    (hAllocGe : specCtorAllocationBytes c ≤ hdr.allocationBytes.toNat)
    (hExtent : addr.value + hdr.allocationBytes.toNat ≤ state.heapCursor)
    (hAux0 : hdr.aux0.toNat = c.tag)
    (hAux1 : hdr.aux1.toNat = c.objectFields.size)
    (hAux2 : hdr.aux2.toNat = c.usizeFields.size)
    (hAux3 : hdr.aux3.toNat = c.scalarBytes.size)
    (hRc : SpecRcRel hdr cell)
    {off width : Nat} {sv : Spec.ScalarValue .bits32}
    (hFit : off + width ≤ c.scalarBytes.size)
    (hTagEq : c'.tag = c.tag)
    (hObjsEq : c'.objectFields = c.objectFields)
    (hUSizesEq : c'.usizeFields = c.usizeFields)
    (hScalarSize : c'.scalarBytes.size = c.scalarBytes.size)
    (hSpecIn : ∀ k < width, c'.scalarBytes[off + k]? = some (some (sv.bits / 256 ^ k).toUInt8))
    (hSpecOut : ∀ j, (j < off ∨ off + width ≤ j) → c'.scalarBytes[j]? = c.scalarBytes[j]?)
    {mem' : LinearMemory}
    (hSize : mem'.size = state.memory.size)
    (hMemIn : ∀ k < width,
      mem'.readByte (addr.value + headerBytes +
        target.semanticSlotBytes * (c.objectFields.size + c.usizeFields.size) + off + k) =
      .ok (sv.bits / 256 ^ k).toUInt8)
    (hMemOut : ∀ other,
      other < addr.value + headerBytes +
        target.semanticSlotBytes * (c.objectFields.size + c.usizeFields.size) + off ∨
      addr.value + headerBytes +
        target.semanticSlotBytes * (c.objectFields.size + c.usizeFields.size) + off + width ≤ other →
      mem'.readByte other = state.memory.readByte other) :
    SpecHeapRel (h.setIfInBounds l { cell with object := .ctor c' }) { state with memory := mem' } addrMap := by
  let wLo := addr.value + headerBytes +
    target.semanticSlotBytes * (c.objectFields.size + c.usizeFields.size) + off
  have hRawLe : headerBytes + target.semanticSlotBytes *
      (c.objectFields.size + c.usizeFields.size) + c.scalarBytes.size ≤
      hdr.allocationBytes.toNat :=
    Nat.le_trans (specCtorAllocationBytes_ge_raw c) hAllocGe
  have hWithin : wLo + width ≤ addr.value + hdr.allocationBytes.toNat := by
    simp [wLo, target] at hRawLe ⊢; omega
  obtain ⟨hFrontier', hSelfHdr', hOther⟩ :=
    specHeapRel_payloadWrite_frame hRel hAt hCellLive hMap hHdrRead hExtent
      hSize (by change addr.value + headerBytes ≤ _; omega) hWithin hMemOut
  let state' : MemoryState := { state with memory := mem' }
  have hCtorHdr := readConstructorHeader_eq_ok_of_readLiveHeader state addr hdr hHdrRead hKind
  have hCtorHdr' := readConstructorHeader_eq_ok_of_readLiveHeader state' addr hdr hSelfHdr' hKind
  have hCtorBytesEq : specCtorAllocationBytes c' = specCtorAllocationBytes c := by
    simp [specCtorAllocationBytes, hObjsEq, hUSizesEq, hScalarSize]
  have hSelfRel : SpecCtorCellRel state' addrMap addr { cell with object := .ctor c' } c' := by
    refine {
      header := ⟨hdr, hSelfHdr', hKind,
        hCtorBytesEq ▸ hAllocGe, hExtent,
        hTagEq ▸ hAux0, hObjsEq ▸ hAux1, hUSizesEq ▸ hAux2, hScalarSize ▸ hAux3, hRc⟩
      objectFields := ?_
      usizeFields := ?_
      scalarBytes := ?_ }
    · intro i v hv
      rw [hObjsEq] at hv
      obtain ⟨w, hRdOld, hObjOld⟩ := hCellRel.objectFields i v hv
      have hi : i < c.objectFields.size := (Array.getElem?_eq_some_iff.mp hv).1
      refine ⟨w, ?_, hObjOld⟩
      have hEq : readObjectField state' addr i = readObjectField state addr i := by
        unfold readObjectField
        rw [hCtorHdr', hCtorHdr]
        simp only [Bind.bind, Except.bind, hAux1, hi, ↓reduceIte]
        change liftMemory (mem'.readWord32 _) = liftMemory (state.memory.readWord32 _)
        rw [readWord32_of_bytes_eq (fun k hk =>
          hMemOut _ (Or.inl (by simp [target]; omega)))]
      rw [hEq]; exact hRdOld
    · intro i u hu
      rw [hUSizesEq] at hu
      have hi : i < c.usizeFields.size := (Array.getElem?_eq_some_iff.mp hu).1
      have hEq : readUSizeField state' addr i = readUSizeField state addr i := by
        unfold readUSizeField
        rw [hCtorHdr', hCtorHdr]
        simp only [Bind.bind, Except.bind, hAux1, hAux2, hi, ↓reduceIte]
        change liftMemory (mem'.readUInt32 _) = liftMemory (state.memory.readUInt32 _)
        rw [readUInt32_of_bytes_eq (fun k hk =>
          hMemOut _ (Or.inl (by simp [target]; omega)))]
      rw [hEq]; exact hCellRel.usizeFields i u hu
    · intro j b hb
      rw [hObjsEq, hUSizesEq]
      by_cases hIn : off ≤ j ∧ j < off + width
      · let k := j - off
        have hk : k < width := by omega
        have hjEq : j = off + k := by omega
        rw [hjEq] at hb ⊢
        have hEqB := hSpecIn k hk
        rw [hEqB] at hb; cases hb
        simpa [Nat.add_assoc] using hMemIn k hk
      · have hOut : j < off ∨ off + width ≤ j := by omega
        rw [hSpecOut j hOut] at hb
        rw [hMemOut _ (by
          rcases hOut with hL | hR
          · left; omega
          · right; omega)]
        exact hCellRel.scalarBytes j b hb
  exact specHeapRel_of_self_ctor_update hRel hAt hCellLive hMap hHeap hHdrRead hSelfHdr'
    rfl hFrontier' hSelfRel hOther

/-- `sset`: exclusive packed scalar write (`uint8`, `uint16`, `uint32`,
`uint64`, `float32`, `float`) refines `writeScalarField` (dispatching directly
to `Concrete.writeScalarUInt8/16/32/64Field`). -/
theorem spec_sset_refines
    {h h' : Spec.Heap .bits32} {state : MemoryState} {addrMap : AddrMap}
    (hRel : SpecHeapRel h state addrMap)
    {objWord : Word32} {objVal : Spec.Value .bits32}
    (hValRel : SpecValueRel addrMap (.word32 objWord) objVal)
    {cv : ConcreteValue} {sv : Spec.ScalarValue .bits32}
    (hScalarRel : SpecValueRel addrMap cv (.scalar sv))
    {slot off : Nat}
    (hMod : Spec.modifyCtor h objVal (·.write slot off sv) = .ok h') :
    ∃ state' : MemoryState,
      writeScalarField state objWord slot off cv sv.type = .ok state' ∧
      state'.heapCursor = state.heapCursor ∧
      SpecHeapRel h' state' addrMap := by
  obtain ⟨l, cell, c, c', hObjEq, hAt, hCellLive, _, hObjCtor, hF, hHeapEq⟩ :=
    spec_modifyCtor_decompose hMod
  subst hObjEq; subst hHeapEq
  obtain ⟨hNotUSize, hSlot, hFit, hTagEq, hObjsEq, hUSizesEq, hScalarSize, hSpecIn, hSpecOut⟩ :=
    specWrite_bytes_eq hF
  cases hValRel with
  | heap _ _ hMap hHeap =>
    obtain ⟨c0, hEqC, hCellRel⟩ := hRel.liveCtor hAt hCellLive hMap
    rw [hObjCtor] at hEqC; cases hEqC
    obtain ⟨hdr, hHdrRead, hKind, hAllocGe, hExtent, hAux0, hAux1, hAux2, hAux3, hRc⟩ :=
      hCellRel.header
    have hCtorHdr := readConstructorHeader_eq_ok_of_readLiveHeader state objWord hdr hHdrRead hKind
    have hRawLe : headerBytes + target.semanticSlotBytes *
        (c.objectFields.size + c.usizeFields.size) + c.scalarBytes.size ≤
        hdr.allocationBytes.toNat :=
      Nat.le_trans (specCtorAllocationBytes_ge_raw c) hAllocGe
    let baseOff := objWord.value + headerBytes +
      target.semanticSlotBytes * (c.objectFields.size + c.usizeFields.size) + off
    have hBaseInMem : baseOff + sv.type.byteWidth .bits32 ≤ state.memory.size := by
      have hCur := hRel.frontier.cursorInBounds
      simp [baseOff, target] at hRawLe ⊢; omega
    cases hScalarRel with
    | usize _ => exact absurd rfl hNotUSize
    | uint8 v =>
      have hFit1 : off + 1 ≤ c.scalarBytes.size := by simpa [Spec.ScalarValue.type, ScalarType.byteWidth] using hFit
      have hAddr1 : scalarFieldAddress objWord hdr slot off 1 = .ok baseOff := by
        unfold scalarFieldAddress; simp [hSlot, hAux1, hAux2, hAux3, hFit1, baseOff]; rfl
      have hIn1 : baseOff < state.memory.size := by
        simp [Spec.ScalarValue.type, ScalarType.byteWidth] at hBaseInMem; omega
      let mem' := state.memory.set baseOff v hIn1
      let state' : MemoryState := { state with memory := mem' }
      have hToU8 : UInt8.ofNat (Word32.ofUInt8 v).value = v := by simp
      have hWriteOk : writeScalarField state objWord slot off (.word32 (Word32.ofUInt8 v)) .uint8 = .ok state' := by
        simp only [writeScalarField, hToU8, writeScalarUInt8Field]
        rw [hCtorHdr]
        simp only [Bind.bind, Except.bind]
        rw [hAddr1]
        simp [liftMemory, LinearMemory.writeByte, hIn1, mem', state', pure, Except.pure]
      refine ⟨state', hWriteOk, rfl,
        specCtorCellRel_after_scalar_write hRel hAt hCellLive hMap hHeap hCellRel
          hHdrRead hKind hAllocGe hExtent hAux0 hAux1 hAux2 hAux3 hRc hFit1
          hTagEq hObjsEq hUSizesEq hScalarSize hSpecIn hSpecOut (by simp [mem']) ?_ ?_⟩
      · intro k hk
        have hk0 : k = 0 := by omega
        subst hk0
        have hV : (Spec.ScalarValue.uint8 (a := .bits32) v).bits / 256 ^ 0 = v.toNat := by
          simp [Spec.ScalarValue.bits]
        rw [hV, show v.toNat.toUInt8 = v by simp]
        simp [baseOff, mem']
      · intro other hOut
        exact LinearMemory.readByte_set_other state.memory baseOff other v hIn1 (by omega)
    | uint16 v =>
      have hFit2 : off + 2 ≤ c.scalarBytes.size := by simpa [Spec.ScalarValue.type, ScalarType.byteWidth] using hFit
      have hAddr2 : scalarFieldAddress objWord hdr slot off 2 = .ok baseOff := by
        unfold scalarFieldAddress; simp [hSlot, hAux1, hAux2, hAux3, hFit2, baseOff]; rfl
      have hIn2 : baseOff + 1 < state.memory.size := by
        simp [Spec.ScalarValue.type, ScalarType.byteWidth] at hBaseInMem; omega
      obtain ⟨mem', hW16, hSize', hB0, hB1, hFr16⟩ := LinearMemory.writeUInt16_spec state.memory baseOff v hIn2
      have hRd16 := LinearMemory.readUInt16_of_writeUInt16_eq_ok state.memory mem' baseOff v hIn2 hW16
      unfold LinearMemory.readUInt16 at hRd16
      rw [hB0, hB1] at hRd16
      simp only [Bind.bind, Except.bind, pure, Except.pure, Except.ok.injEq] at hRd16
      have hB0Eq : ∀ b0 b1 : UInt8, b0.toUInt16 + b1.toUInt16 * 256 = v →
          b0 = (v.toNat / 256 ^ 0).toUInt8 ∧ b1 = (v.toNat / 256 ^ 1).toUInt8 := by
        intro b0 b1 hSum
        have hNat := congrArg UInt16.toNat hSum
        simp only [UInt16.toNat_add, UInt16.toNat_mul, UInt8.toNat_toUInt16,
          UInt16.reduceToNat] at hNat
        have hb0 := b0.toNat_lt; have hb1 := b1.toNat_lt
        constructor <;> (
          apply UInt8.toNat_inj.mp
          simp only [Nat.toUInt8, UInt8.toNat_ofNat', Nat.reducePow, Nat.div_one]
          omega)
      obtain ⟨hByte0Val, hByte1Val⟩ := hB0Eq _ _ hRd16
      let state' : MemoryState := { state with memory := mem' }
      have hToU16 : UInt16.ofNat (Word32.ofUInt16 v).value = v := by simp
      have hWriteOk : writeScalarField state objWord slot off (.word32 (Word32.ofUInt16 v)) .uint16 = .ok state' := by
        simp only [writeScalarField, hToU16, writeScalarUInt16Field]
        rw [hCtorHdr]; simp only [Bind.bind, Except.bind]
        rw [hAddr2]; simp only [liftMemory]
        rw [hW16]; rfl
      refine ⟨state', hWriteOk, rfl,
        specCtorCellRel_after_scalar_write hRel hAt hCellLive hMap hHeap hCellRel
          hHdrRead hKind hAllocGe hExtent hAux0 hAux1 hAux2 hAux3 hRc hFit2
          hTagEq hObjsEq hUSizesEq hScalarSize hSpecIn hSpecOut hSize' ?_ ?_⟩
      · intro k hk
        match k with
        | 0 =>
          change mem'.readByte (baseOff + 0) = .ok (v.toNat / 256 ^ 0).toUInt8
          rw [Nat.add_zero, hB0, hByte0Val]
        | 1 =>
          change mem'.readByte (baseOff + 1) = .ok (v.toNat / 256 ^ 1).toUInt8
          rw [hB1, hByte1Val]
        | k + 2 => omega
      · intro other hOut
        exact hFr16 other (by omega) (by omega)
    | uint32 v =>
      have hFit4 : off + 4 ≤ c.scalarBytes.size := by simpa [Spec.ScalarValue.type, ScalarType.byteWidth] using hFit
      have hAddr4 : scalarFieldAddress objWord hdr slot off 4 = .ok baseOff := by
        unfold scalarFieldAddress; simp [hSlot, hAux1, hAux2, hAux3, hFit4, baseOff]; rfl
      have hIn4 : baseOff + 3 < state.memory.size := by
        simp [Spec.ScalarValue.type, ScalarType.byteWidth] at hBaseInMem; omega
      obtain ⟨mem', hW32, hSize', hB0, hB1, hB2, hB3, hFr32⟩ := LinearMemory.writeUInt32_spec state.memory baseOff v hIn4
      let state' : MemoryState := { state with memory := mem' }
      have hToU32 : UInt32.ofNat (Word32.ofUInt32 v).value = v := by simp
      have hWriteOk : writeScalarField state objWord slot off (.word32 (Word32.ofUInt32 v)) .uint32 = .ok state' := by
        simp only [writeScalarField, hToU32, writeScalarUInt32Field]
        rw [hCtorHdr]; simp only [Bind.bind, Except.bind]
        rw [hAddr4]; simp only [liftMemory]
        rw [hW32]; rfl
      obtain ⟨hD0, hD1, hD2, hD3⟩ := nat_div_toUInt8_of_uint32 v
      refine ⟨state', hWriteOk, rfl,
        specCtorCellRel_after_scalar_write hRel hAt hCellLive hMap hHeap hCellRel
          hHdrRead hKind hAllocGe hExtent hAux0 hAux1 hAux2 hAux3 hRc hFit4
          hTagEq hObjsEq hUSizesEq hScalarSize hSpecIn hSpecOut hSize' ?_ ?_⟩
      · intro k hk
        match k with
        | 0 => change mem'.readByte (baseOff + 0) = .ok (v.toNat / 256 ^ 0).toUInt8; rw [Nat.add_zero, hD0, hB0]
        | 1 => change mem'.readByte (baseOff + 1) = .ok (v.toNat / 256 ^ 1).toUInt8; rw [hD1, hB1]
        | 2 => change mem'.readByte (baseOff + 2) = .ok (v.toNat / 256 ^ 2).toUInt8; rw [hD2, hB2]
        | 3 => change mem'.readByte (baseOff + 3) = .ok (v.toNat / 256 ^ 3).toUInt8; rw [hD3, hB3]
        | k + 4 => omega
      · intro other hOut
        exact hFr32 other (by omega) (by omega) (by omega) (by omega)
    | float32 bits =>
      have hFit4 : off + 4 ≤ c.scalarBytes.size := by simpa [Spec.ScalarValue.type, ScalarType.byteWidth] using hFit
      have hAddr4 : scalarFieldAddress objWord hdr slot off 4 = .ok baseOff := by
        unfold scalarFieldAddress; simp [hSlot, hAux1, hAux2, hAux3, hFit4, baseOff]; rfl
      have hIn4 : baseOff + 3 < state.memory.size := by
        simp [Spec.ScalarValue.type, ScalarType.byteWidth] at hBaseInMem; omega
      obtain ⟨mem', hW32, hSize', hB0, hB1, hB2, hB3, hFr32⟩ := LinearMemory.writeUInt32_spec state.memory baseOff bits hIn4
      let state' : MemoryState := { state with memory := mem' }
      have hWriteOk : writeScalarField state objWord slot off (.float32 bits) .float32 = .ok state' := by
        simp only [writeScalarField, writeScalarUInt32Field]
        rw [hCtorHdr]; simp only [Bind.bind, Except.bind]
        rw [hAddr4]; simp only [liftMemory]
        rw [hW32]; rfl
      obtain ⟨hD0, hD1, hD2, hD3⟩ := nat_div_toUInt8_of_uint32 bits
      refine ⟨state', hWriteOk, rfl,
        specCtorCellRel_after_scalar_write hRel hAt hCellLive hMap hHeap hCellRel
          hHdrRead hKind hAllocGe hExtent hAux0 hAux1 hAux2 hAux3 hRc hFit4
          hTagEq hObjsEq hUSizesEq hScalarSize hSpecIn hSpecOut hSize' ?_ ?_⟩
      · intro k hk
        match k with
        | 0 => change mem'.readByte (baseOff + 0) = .ok (bits.toNat / 256 ^ 0).toUInt8; rw [Nat.add_zero, hD0, hB0]
        | 1 => change mem'.readByte (baseOff + 1) = .ok (bits.toNat / 256 ^ 1).toUInt8; rw [hD1, hB1]
        | 2 => change mem'.readByte (baseOff + 2) = .ok (bits.toNat / 256 ^ 2).toUInt8; rw [hD2, hB2]
        | 3 => change mem'.readByte (baseOff + 3) = .ok (bits.toNat / 256 ^ 3).toUInt8; rw [hD3, hB3]
        | k + 4 => omega
      · intro other hOut
        exact hFr32 other (by omega) (by omega) (by omega) (by omega)
    | uint64 v =>
      have hFit8 : off + 8 ≤ c.scalarBytes.size := by simpa [Spec.ScalarValue.type, ScalarType.byteWidth] using hFit
      have hAddr8 : scalarFieldAddress objWord hdr slot off 8 = .ok baseOff := by
        unfold scalarFieldAddress; simp [hSlot, hAux1, hAux2, hAux3, hFit8, baseOff]; rfl
      have hIn8 : baseOff + 7 < state.memory.size := by
        simp [Spec.ScalarValue.type, ScalarType.byteWidth] at hBaseInMem; omega
      obtain ⟨mid, hLo, hMidSize, hB0, hB1, hB2, hB3, hFrLo⟩ :=
        LinearMemory.writeUInt32_spec state.memory baseOff v.toUInt32 (by omega)
      obtain ⟨mem', hHi, hSize', hB4, hB5, hB6, hB7, hFrHi⟩ :=
        LinearMemory.writeUInt32_spec mid (baseOff + 4) (v >>> (32 : UInt64)).toUInt32 (by omega)
      have hW64 : state.memory.writeUInt64 baseOff v = .ok mem' := by
        unfold LinearMemory.writeUInt64; rw [hLo]; exact hHi
      let state' : MemoryState := { state with memory := mem' }
      have hWriteOk : writeScalarField state objWord slot off (.word64 v) .uint64 = .ok state' := by
        simp only [writeScalarField, writeScalarUInt64Field]
        rw [hCtorHdr]; simp only [Bind.bind, Except.bind]
        rw [hAddr8]; simp only [liftMemory]
        rw [hW64]; rfl
      obtain ⟨hD0, hD1, hD2, hD3, hD4, hD5, hD6, hD7⟩ := nat_div_toUInt8_of_uint64 v
      refine ⟨state', hWriteOk, rfl,
        specCtorCellRel_after_scalar_write hRel hAt hCellLive hMap hHeap hCellRel
          hHdrRead hKind hAllocGe hExtent hAux0 hAux1 hAux2 hAux3 hRc hFit8
          hTagEq hObjsEq hUSizesEq hScalarSize hSpecIn hSpecOut (hSize'.trans hMidSize) ?_ ?_⟩
      · intro k hk
        match k with
        | 0 =>
          change mem'.readByte (baseOff + 0) = .ok (v.toNat / 256 ^ 0).toUInt8
          rw [hFrHi (baseOff + 0) (by omega) (by omega) (by omega) (by omega), Nat.add_zero, hD0, hB0]
        | 1 =>
          change mem'.readByte (baseOff + 1) = .ok (v.toNat / 256 ^ 1).toUInt8
          rw [hFrHi (baseOff + 1) (by omega) (by omega) (by omega) (by omega), hD1, hB1]
        | 2 =>
          change mem'.readByte (baseOff + 2) = .ok (v.toNat / 256 ^ 2).toUInt8
          rw [hFrHi (baseOff + 2) (by omega) (by omega) (by omega) (by omega), hD2, hB2]
        | 3 =>
          change mem'.readByte (baseOff + 3) = .ok (v.toNat / 256 ^ 3).toUInt8
          rw [hFrHi (baseOff + 3) (by omega) (by omega) (by omega) (by omega), hD3, hB3]
        | 4 => change mem'.readByte (baseOff + 4) = .ok (v.toNat / 256 ^ 4).toUInt8; rw [hD4, hB4]
        | 5 => change mem'.readByte (baseOff + 5) = .ok (v.toNat / 256 ^ 5).toUInt8; rw [hD5]; simpa [Nat.add_assoc] using hB5
        | 6 => change mem'.readByte (baseOff + 6) = .ok (v.toNat / 256 ^ 6).toUInt8; rw [hD6]; simpa [Nat.add_assoc] using hB6
        | 7 => change mem'.readByte (baseOff + 7) = .ok (v.toNat / 256 ^ 7).toUInt8; rw [hD7]; simpa [Nat.add_assoc] using hB7
        | k + 8 => omega
      · intro other hOut
        exact LinearMemory.readByte_of_writeUInt64_eq_ok_other state.memory mem' baseOff v hIn8 hW64
          other (by omega)
    | float bits =>
      have hFit8 : off + 8 ≤ c.scalarBytes.size := by simpa [Spec.ScalarValue.type, ScalarType.byteWidth] using hFit
      have hAddr8 : scalarFieldAddress objWord hdr slot off 8 = .ok baseOff := by
        unfold scalarFieldAddress; simp [hSlot, hAux1, hAux2, hAux3, hFit8, baseOff]; rfl
      have hIn8 : baseOff + 7 < state.memory.size := by
        simp [Spec.ScalarValue.type, ScalarType.byteWidth] at hBaseInMem; omega
      obtain ⟨mid, hLo, hMidSize, hB0, hB1, hB2, hB3, hFrLo⟩ :=
        LinearMemory.writeUInt32_spec state.memory baseOff bits.toUInt32 (by omega)
      obtain ⟨mem', hHi, hSize', hB4, hB5, hB6, hB7, hFrHi⟩ :=
        LinearMemory.writeUInt32_spec mid (baseOff + 4) (bits >>> (32 : UInt64)).toUInt32 (by omega)
      have hW64 : state.memory.writeUInt64 baseOff bits = .ok mem' := by
        unfold LinearMemory.writeUInt64; rw [hLo]; exact hHi
      let state' : MemoryState := { state with memory := mem' }
      have hWriteOk : writeScalarField state objWord slot off (.float64 bits) .float = .ok state' := by
        simp only [writeScalarField, writeScalarUInt64Field]
        rw [hCtorHdr]; simp only [Bind.bind, Except.bind]
        rw [hAddr8]; simp only [liftMemory]
        rw [hW64]; rfl
      obtain ⟨hD0, hD1, hD2, hD3, hD4, hD5, hD6, hD7⟩ := nat_div_toUInt8_of_uint64 bits
      refine ⟨state', hWriteOk, rfl,
        specCtorCellRel_after_scalar_write hRel hAt hCellLive hMap hHeap hCellRel
          hHdrRead hKind hAllocGe hExtent hAux0 hAux1 hAux2 hAux3 hRc hFit8
          hTagEq hObjsEq hUSizesEq hScalarSize hSpecIn hSpecOut (hSize'.trans hMidSize) ?_ ?_⟩
      · intro k hk
        match k with
        | 0 =>
          change mem'.readByte (baseOff + 0) = .ok (bits.toNat / 256 ^ 0).toUInt8
          rw [hFrHi (baseOff + 0) (by omega) (by omega) (by omega) (by omega), Nat.add_zero, hD0, hB0]
        | 1 =>
          change mem'.readByte (baseOff + 1) = .ok (bits.toNat / 256 ^ 1).toUInt8
          rw [hFrHi (baseOff + 1) (by omega) (by omega) (by omega) (by omega), hD1, hB1]
        | 2 =>
          change mem'.readByte (baseOff + 2) = .ok (bits.toNat / 256 ^ 2).toUInt8
          rw [hFrHi (baseOff + 2) (by omega) (by omega) (by omega) (by omega), hD2, hB2]
        | 3 =>
          change mem'.readByte (baseOff + 3) = .ok (bits.toNat / 256 ^ 3).toUInt8
          rw [hFrHi (baseOff + 3) (by omega) (by omega) (by omega) (by omega), hD3, hB3]
        | 4 => change mem'.readByte (baseOff + 4) = .ok (bits.toNat / 256 ^ 4).toUInt8; rw [hD4, hB4]
        | 5 => change mem'.readByte (baseOff + 5) = .ok (bits.toNat / 256 ^ 5).toUInt8; rw [hD5]; simpa [Nat.add_assoc] using hB5
        | 6 => change mem'.readByte (baseOff + 6) = .ok (bits.toNat / 256 ^ 6).toUInt8; rw [hD6]; simpa [Nat.add_assoc] using hB6
        | 7 => change mem'.readByte (baseOff + 7) = .ok (bits.toNat / 256 ^ 7).toUInt8; rw [hD7]; simpa [Nat.add_assoc] using hB7
        | k + 8 => omega
      · intro other hOut
        exact LinearMemory.readByte_of_writeUInt64_eq_ok_other state.memory mem' baseOff bits hIn8 hW64
          other (by omega)

/-- Standalone transition matching `Spec.runCode`'s `.del` arm: erased is a
no-op; an exclusive live constructor is marked dead without releasing children. -/
def specDel (h : Spec.Heap .bits32) (v : Spec.Value .bits32) : Spec.Exec (Spec.Heap .bits32) := do
  if let .erased := v then return h
  let l ← Spec.need v.loc?
  let c ← Spec.live h l
  let .ctor _ := c.object | throw .invalid
  Spec.ensure .fir c.exclusive
  return h.setIfInBounds l { c with rc := 0, live := false }

/-- `del`: shallow delete on erased or an exclusive heap constructor refines
`Concrete.deleteObject`, preserving `SpecHeapRel` for all remaining live cells
(including any open slots that still point to the now-dead location). -/
theorem spec_del_refines
    {h h' : Spec.Heap .bits32} {state : MemoryState} {addrMap : AddrMap}
    (hRel : SpecHeapRel h state addrMap)
    {objWord : Word32} {v : Spec.Value .bits32}
    (hObjRel : SpecObjectRel addrMap objWord v)
    (hDel : specDel h v = .ok h') :
    ∃ state' : MemoryState,
      deleteObject state objWord = .ok state' ∧
      state'.heapCursor = state.heapCursor ∧
      SpecHeapRel h' state' addrMap := by
  cases hObjRel with
  | erased =>
    simp [specDel, pure, Except.pure] at hDel
    subst hDel
    exact ⟨state, deleteObject_zero state, rfl, hRel⟩
  | tagged _ _ =>
    simp [specDel, Spec.need, Spec.Value.loc?, Bind.bind, Except.bind] at hDel
  | heap l _ hMap hHeap =>
    unfold specDel Spec.need Spec.ensure at hDel
    simp only [Spec.Value.loc?, Bind.bind, Except.bind] at hDel
    cases hLv : Spec.live h l with
    | error e => rw [hLv] at hDel; contradiction
    | ok cell =>
      rw [hLv] at hDel; dsimp only at hDel
      obtain ⟨hAt, hCellLive⟩ := spec_live_iff.mp hLv
      have hLt : l < h.size := (Array.getElem?_eq_some_iff.mp hAt).1
      cases hObj : cell.object with
      | ctor c =>
        rw [hObj] at hDel; dsimp only at hDel
        cases hExcl : cell.exclusive with
        | false => simp [hExcl] at hDel
        | true =>
          simp only [hExcl, ↓reduceIte, pure, Except.pure, Except.ok.injEq] at hDel
          subst hDel
          obtain ⟨c0, hEqC, hCellRel⟩ := hRel.liveCtor hAt hCellLive hMap
          rw [hObj] at hEqC; cases hEqC
          obtain ⟨hdr, hHdrRead, hKind, _, hExtent, _, _, _, _, _⟩ := hCellRel.header
          have hFacts := MemoryState.PrefixExtension.readLiveHeader_facts state objWord hdr hHdrRead
          have hHdrInBounds : objWord.value + headerBytes ≤ state.memory.size := by omega
          obtain ⟨mem', hWriteDead, _⟩ :=
            Header.write_spec state.memory objWord hdr.forRelease hHdrInBounds
          let state' : MemoryState := { state with memory := mem' }
          obtain ⟨hFrontier', _, _, hOther⟩ :=
            specHeapRel_writeHeader_other hRel hAt hCellLive hMap hHdrRead hExtent hWriteDead
          have hAddrNeZero : (objWord == Word32.zero) = false := by
            have hNz : objWord.value ≠ 0 := by
              intro hz; simp [Word32.classify, hz] at hHeap
            change (objWord.value == 0) = false
            simp [hNz]
          have hNotPromoted : hdr.isPromotedTag = false := header_not_promotedTag_of_constructor hKind
          have hDelOk : deleteObject state objWord = .ok state' := by
            unfold deleteObject
            simp only [hAddrNeZero, Bool.false_eq_true, ↓reduceIte, hHeap, Bind.bind, Except.bind,
              liftMemory, hHdrRead, hNotPromoted]
            unfold writeLiveHeader
            rw [hWriteDead]; rfl
          refine ⟨state', hDelOk, rfl, ?_⟩
          refine {
            frontier := hFrontier'
            cursorPos := hRel.cursorPos
            domainBound := fun loc a hm => by simp [hRel.domainBound loc a hm]
            liveMapped := ?_
            disjoint := ?_ }
          · intro loc cell' hAt' hLive'
            by_cases hEq : loc = l
            · subst hEq
              rw [array_getElem?_setIfInBounds_same h _ hLt] at hAt'
              cases hAt'; simp at hLive'
            · rw [array_getElem?_setIfInBounds_other h _ hEq] at hAt'
              obtain ⟨a', hm', hHeap', hObj'⟩ := hRel.liveMapped loc cell' hAt' hLive'
              cases hObjEq' : cell'.object <;> simp [hObjEq'] at hObj' ⊢
              exact ⟨a', hm', hHeap', (hOther loc cell' a' _ hEq hAt' hLive' hm' hObjEq').1⟩
          · intro l₁ l₂ c₁ c₂ a₁ a₂ hdr₁ hdr₂ hNe hAt₁ hLive₁ hAt₂ hLive₂ hm₁ hm₂ hRead₁ hRead₂
            have hNeL : ∀ loc cell',
                (h.setIfInBounds l { cell with object := .ctor c, rc := 0, live := false })[loc]? = some cell' →
                cell'.live = true → loc ≠ l := by
              intro loc cell' hAt' hLive' hEq
              subst hEq
              rw [array_getElem?_setIfInBounds_same h _ hLt] at hAt'
              cases hAt'; simp at hLive'
            have h1Ne : l₁ ≠ l := hNeL l₁ c₁ hAt₁ hLive₁
            have h2Ne : l₂ ≠ l := hNeL l₂ c₂ hAt₂ hLive₂
            rw [array_getElem?_setIfInBounds_other h _ h1Ne] at hAt₁
            rw [array_getElem?_setIfInBounds_other h _ h2Ne] at hAt₂
            obtain ⟨co₁, hObj₁, hR₁⟩ := hRel.liveCtor hAt₁ hLive₁ hm₁
            obtain ⟨co₂, hObj₂, hR₂⟩ := hRel.liveCtor hAt₂ hLive₂ hm₂
            obtain ⟨ho₁, hRO₁, _⟩ := hR₁.header
            obtain ⟨ho₂, hRO₂, _⟩ := hR₂.header
            have hS₁ := (hOther l₁ c₁ a₁ co₁ h1Ne hAt₁ hLive₁ hm₁ hObj₁).2 ho₁ hRO₁
            have hS₂ := (hOther l₂ c₂ a₂ co₂ h2Ne hAt₂ hLive₂ hm₂ hObj₂).2 ho₂ hRO₂
            rw [hS₁] at hRead₁; cases hRead₁
            rw [hS₂] at hRead₂; cases hRead₂
            exact hRel.disjoint l₁ l₂ c₁ c₂ a₁ a₂ hdr₁ hdr₂ hNe hAt₁ hLive₁ hAt₂ hLive₂
              hm₁ hm₂ hRO₁ hRO₂
      | _ => rw [hObj] at hDel; contradiction

end Fir.Wasm.Concrete
