module

public import Batteries.Tactic.OpenPrivate
public import Fir.Wasm.Emit.ResidentMutation
public import FirTalos.Binary.LinkerSameMemory
public import FirTalos.ConcreteResidentRelease
public import FirTalos.ResidentArrayReads
public import FirTalos.ResidentIncrement
import all Fir.Wasm.Emit.ResidentMutation
import all Fir.Wasm.Concrete.Memory

/-!
# In-place constructor mutations (`setTag`, `objectSet`, `scalarSet`) for the linking theorem

Proves `*_runs` (matching `ResidentIncrement.increment_runs` for `HostedView.lean`)
and `Linking.Operation` wrappers for EVERY non-allocating mutation helper emitted
by `Fir.Wasm.Emit.ResidentMutation`:

1. **`.setTag tag`** (`setTag_runs`, `operation_setTag`):
   - Requires `hdr.ExactWords s.memory o` ONLY for the single mutated operand `o`
     (never globally!), because `Concrete.writeTag` rewrites all 8 header words
     via `Header.write` while `tagSetterFunction` updates only `aux0` (`+16`).
2. **`.objectSet index field`** (`objectSet_runs`, `operation_objectSet`):
   - Requires **NO `Header.ExactWords`** at all — `writeObjectField` updates only
     the 4-byte object slot. Covers all 4 object-field kinds
     (`.object`, `.tagged`, `.tobject`, `.erased`).
3. **`.scalarSet width byteOffset field`** (`scalarSet_runs`, `operation_scalarSet`):
   - Requires **NO `Header.ExactWords`** at all — covers all 6 packed scalar kinds
     (`.uint8`, `.uint16`, `.uint32`, `.uint64`, `.float32`, `.float`).
4. **`.usizeSet index`** (`usizeSet_runs`, `operation_usizeSet`):
   - Updates one constructor USize slot after checking its absolute fixed-slot
     index against the object and USize prefixes; requires no `Header.ExactWords`.
-/

@[expose] public section

set_option autoImplicit false

namespace FirTalos.Linking

open Wasm Fir.Wasm Fir.Wasm.Concrete FirTalos.Concrete FirTalos.Correctness
  FirTalos.ExecSteps FirTalos.ResidentArrayReads
open FirTalos.ResidentIncrement (SameTail)
open Fir.Wasm.Emit.ResidentMutation
open private objectParam valueParam addressLocal savedScratchLocal u32 checkedOffset equalsConst
  rawAddressPrefix requireLiveConstructor scalarBytes scalarStore
  from Fir.Wasm.Emit.ResidentMutation
open Fir.Wasm.Emit.ResidentMutation (objectSetFunction usizeSetFunction scalarSetFunction)
open FirTalos.Concrete.ResidentRelease (writeUInt32sMemoryRel residentHeaderWord)
open Fir.Wasm.Concrete.LinearMemory (byte16)

/-! ## 1. Shared low-level memory & header helpers -/

private theorem liveHeaderBound_of_readLiveHeader
    {s : MemoryState} {o : Word32} {hdr : Header}
    (hRead : s.readLiveHeader o = .ok hdr) :
    o.value + headerBytes ≤ s.memory.size := by
  obtain ⟨_, _, _, hMin, _, hInside⟩ := MemoryState.PrefixExtension.readLiveHeader_facts s o hdr hRead
  omega

private theorem liveHeaderAux_of_readLiveHeader
    {s : MemoryState} {mem : Wasm.Mem} {o : Word32} {hdr : Header}
    (memRel : ResidentMemoryRel s mem)
    (hRead : s.readLiveHeader o = .ok hdr) :
    mem.read32 (UInt32.ofNat o.value + UInt32.ofNat headerAux1Offset) = hdr.aux1 ∧
    mem.read32 (UInt32.ofNat o.value + UInt32.ofNat headerAux2Offset) = hdr.aux2 ∧
    mem.read32 (UInt32.ofNat o.value + UInt32.ofNat headerAux3Offset) = hdr.aux3 := by
  have hBound := liveHeaderBound_of_readLiveHeader hRead
  have hHdrRead : Header.read s.memory o = .ok hdr := by
    unfold MemoryState.readLiveHeader at hRead
    split at hRead
    · cases hR : Header.read s.memory o with
      | error e => rw [hR] at hRead; cases hRead
      | ok hdr0 =>
          rw [hR] at hRead
          simp only [Bind.bind, Except.bind] at hRead
          split at hRead
          · split at hRead
            · simp only [pure, Except.pure] at hRead
              exact hRead
            · simp [throw, throwThe, MonadExceptOf.throw] at hRead
          · simp [throw, throwThe, MonadExceptOf.throw] at hRead
    · cases hRead
  have hBindOk : ∀ {α β ε : Type} {a : Except ε α} {k : α → Except ε β} {b : β},
      (a >>= k) = .ok b → ∃ x, a = .ok x ∧ k x = .ok b := by
    intro _ _ _ a k b h
    cases a with
    | error _ => cases h
    | ok x => exact ⟨x, rfl, h⟩
  unfold Header.read at hHdrRead
  obtain ⟨kindW, _, h1⟩ := hBindOk hHdrRead
  cases hKindCode : ObjectKind.ofCode? kindW with
  | none => simp [hKindCode, throw, throwThe, MonadExceptOf.throw] at h1
  | some k =>
      simp only [hKindCode] at h1
      obtain ⟨_, _, h2⟩ := hBindOk h1
      obtain ⟨_, _, h3⟩ := hBindOk h2
      obtain ⟨_, _, h4⟩ := hBindOk h3
      obtain ⟨_, _, h5⟩ := hBindOk h4
      obtain ⟨aux1W, hAux1, h6⟩ := hBindOk h5
      obtain ⟨aux2W, hAux2, h7⟩ := hBindOk h6
      obtain ⟨aux3W, hAux3, h8⟩ := hBindOk h7
      simp only [pure, Except.pure, Except.ok.injEq] at h8
      have hA1Eq : hdr.aux1 = aux1W := by rw [← h8]
      have hA2Eq : hdr.aux2 = aux2W := by rw [← h8]
      have hA3Eq : hdr.aux3 = aux3W := by rw [← h8]
      rw [memRel.readUInt32_eq_read32 (by unfold headerBytes headerAux1Offset at *; omega)] at hAux1
      rw [memRel.readUInt32_eq_read32 (by unfold headerBytes headerAux2Offset at *; omega)] at hAux2
      rw [memRel.readUInt32_eq_read32 (by unfold headerBytes headerAux3Offset at *; omega)] at hAux3
      refine ⟨?_, ?_, ?_⟩
      · rw [← UInt32.ofNat_add, Except.ok.inj hAux1, hA1Eq]
      · rw [← UInt32.ofNat_add, Except.ok.inj hAux2, hA2Eq]
      · rw [← UInt32.ofNat_add, Except.ok.inj hAux3, hA3Eq]

/-- An address inside the memory does not wrap around. -/
private theorem inside_add {s : MemoryState} {mem : Wasm.Mem} (rel : ResidentMemoryRel s mem) {p o : UInt32} {n k : Nat} (off : o.toNat = n)
    (bound : p.toNat + n + k ≤ mem.pages * wasmPageBytes) (pos : 0 < k) : (p + o).toNat + k ≤ mem.pages * wasmPageBytes := by
  have one := rel.size_le; have two := rel.size_eq
  rw [UInt32.toNat_add, off, Nat.mod_eq_of_lt (by unfold UInt32.size at one; omega)]
  exact bound

theorem tail_write8 {mem : Wasm.Mem} {p : UInt32} {v : UInt8} (inside : p.toNat + 1 ≤ mem.pages * wasmPageBytes) :
    SameTail mem (mem.write8 p v) := ⟨rfl, fun x out => by
  have : x ≠ p.toNat := by omega
  simp [Wasm.Mem.write8, this]⟩

theorem tail_write16 {mem : Wasm.Mem} {p v : UInt32} (inside : p.toNat + 2 ≤ mem.pages * wasmPageBytes) :
    SameTail mem (mem.write16 p v) := ⟨rfl, fun x out => by
  have h0 : x ≠ p.toNat := by omega
  have h1 : x ≠ p.toNat + 1 := by omega
  simp [Wasm.Mem.write16, h0, h1]⟩

theorem tail_write64 {mem : Wasm.Mem} {p : UInt32} {v : UInt64} (inside : p.toNat + 8 ≤ mem.pages * wasmPageBytes) :
    SameTail mem (mem.write64 p v) := ⟨rfl, fun x out => by
  have h0 : x ≠ p.toNat := by omega
  have h1 : x ≠ p.toNat + 1 := by omega
  have h2 : x ≠ p.toNat + 2 := by omega
  have h3 : x ≠ p.toNat + 3 := by omega
  have h4 : x ≠ p.toNat + 4 := by omega
  have h5 : x ≠ p.toNat + 5 := by omega
  have h6 : x ≠ p.toNat + 6 := by omega
  have h7 : x ≠ p.toNat + 7 := by omega
  simp [Wasm.Mem.write64, h0, h1, h2, h3, h4, h5, h6, h7]⟩

private theorem writeByte_memRel
    {s : MemoryState} {mem : Wasm.Mem} {addr : Nat} {val : UInt8} {res : LinearMemory}
    (memRel : ResidentMemoryRel s mem)
    (hIn : addr < s.memory.size)
    (hWr : s.memory.writeByte addr val = .ok res) :
    ResidentMemoryRel { s with memory := res } (mem.write8 (UInt32.ofNat addr) val) := by
  unfold LinearMemory.writeByte at hWr
  simp only [hIn, ↓reduceDIte, Except.ok.injEq] at hWr
  subst res
  have hRt : (UInt32.ofNat addr).toNat = addr :=
    memRel.address_roundtrip (bytes := 0) (by omega)
  refine ⟨by simpa [Wasm.Mem.write8] using memRel.size_eq,
    by simpa using memRel.size_le, ?_⟩
  intro other hOther
  simp only [Wasm.Mem.write8, hRt]
  by_cases hEq : other = addr
  · subst other; simp
  · simp only [hEq, ↓reduceIte]
    have hLt : other < s.memory.size := by simpa using hOther
    simp [Array.getElem_set, Ne.symm hEq]
    exact memRel.byte_eq other hLt

private theorem writeUInt16_memRel
    {s : MemoryState} {mem : Wasm.Mem} {addr : Nat} {v : UInt32} {res : LinearMemory}
    (memRel : ResidentMemoryRel s mem)
    (hIn : addr + 1 < s.memory.size)
    (hWr : s.memory.writeUInt16 addr (UInt16.ofNat v.toNat) = .ok res) :
    ResidentMemoryRel { s with memory := res } (mem.write16 (UInt32.ofNat addr) v) := by
  obtain ⟨actual, hActual, hSz, hB0, hB1, hFrame⟩ :=
    LinearMemory.writeUInt16_spec s.memory addr (UInt16.ofNat v.toNat) hIn
  rw [hActual] at hWr
  cases hWr
  have hRt : (UInt32.ofNat addr).toNat = addr := memRel.address_roundtrip hIn
  have h0 : addr < res.size := by simpa [hSz] using (by omega : addr < s.memory.size)
  have h1 : addr + 1 < res.size := by simpa [hSz] using hIn
  have hAt0 : res[addr] = (v &&& 0xFF).toUInt8 := by
    simp [LinearMemory.readByte, h0] at hB0
    rw [hB0]
    apply UInt8.toNat_inj.mp
    unfold byte16
    have hL : (v.toUInt16 >>> UInt16.ofNat 0).toUInt8.toNat = v.toNat % 256 := by
      rw [UInt16.toNat_toUInt8, UInt16.toNat_shiftRight, UInt32.toNat_toUInt16]
      have hS : (UInt16.ofNat 0).toNat % 16 = 0 := rfl
      rw [hS, Nat.shiftRight_zero]; omega
    have hR : (v &&& 0xFF).toUInt8.toNat = v.toNat % 256 := by
      rw [UInt32.toNat_toUInt8, UInt32.toNat_and]
      have hAnd : v.toNat &&& (0xFF : UInt32).toNat = v.toNat % 256 :=
        Nat.and_two_pow_sub_one_eq_mod _ 8
      rw [hAnd]; omega
    rw [hL, hR]
  have hAt1 : res[addr + 1] = ((v >>> 8) &&& 0xFF).toUInt8 := by
    simp [LinearMemory.readByte, h1] at hB1
    rw [hB1]
    apply UInt8.toNat_inj.mp
    unfold byte16
    have hL : (v.toUInt16 >>> UInt16.ofNat 8).toUInt8.toNat = (v.toNat / 256) % 256 := by
      rw [UInt16.toNat_toUInt8, UInt16.toNat_shiftRight, UInt32.toNat_toUInt16]
      have hS : (UInt16.ofNat 8).toNat % 16 = 8 := rfl
      rw [hS, Nat.shiftRight_eq_div_pow]; omega
    have hR : ((v >>> 8) &&& 0xFF).toUInt8.toNat = (v.toNat / 256) % 256 := by
      rw [UInt32.toNat_toUInt8, UInt32.toNat_and, UInt32.toNat_shiftRight]
      have hS : (8 : UInt32).toNat % 32 = 8 := rfl
      rw [hS, Nat.shiftRight_eq_div_pow]
      have hAnd : (v.toNat / 256) &&& (0xFF : UInt32).toNat = (v.toNat / 256) % 256 :=
        Nat.and_two_pow_sub_one_eq_mod _ 8
      rw [hAnd]; omega
    rw [hL, hR]
  refine ⟨by simpa [Wasm.Mem.write16, hSz] using memRel.size_eq,
    by simpa [hSz] using memRel.size_le, ?_⟩
  intro other hOther
  simp only [Wasm.Mem.write16, hRt]
  by_cases hEq0 : other = addr
  · subst other; simp [hAt0]
  · by_cases hEq1 : other = addr + 1
    · subst other; simp [hAt1]
    · simp only [hEq0, hEq1, ↓reduceIte]
      have hOrig : other < s.memory.size := by simpa [hSz] using hOther
      have hUnch := hFrame other (Ne.symm hEq0) (Ne.symm hEq1)
      simp [LinearMemory.readByte, hOther, hOrig] at hUnch
      rw [hUnch]
      exact memRel.byte_eq other hOrig

/-- Transport `Header.write` when only `aux0` changes (used by `setTag_runs` under
the per-operand `hdr.ExactWords` hypothesis — never globally). -/
private theorem writeHeaderAux0_memRel
    {heap : MemoryState} {memory : Wasm.Mem}
    (related : ResidentMemoryRel heap memory)
    {address : Word32} {header : Header} {nextTag : UInt32} {result : LinearMemory}
    (exact : Header.ExactWords heap.memory address header)
    (headerInBounds : address.value + headerBytes ≤ heap.memory.size)
    (written : ({ header with aux0 := nextTag } : Header).write
      heap.memory address = .ok result) :
    ResidentMemoryRel { heap with memory := result }
      (memory.write32
        (UInt32.ofNat address.value + UInt32.ofNat headerAux0Offset)
        nextTag) := by
  have full := writeUInt32sMemoryRel related
    (values := ({ header with aux0 := nextTag } : Header).words)
    (by simpa [Header.words, headerBytes] using headerInBounds)
    written
  have kind := residentHeaderWord related exact headerInBounds
    (index := 0) (word := header.kind.code) (by simp [Header.words])
  have flags := residentHeaderWord related exact headerInBounds
    (index := 1) (word := header.flags) (by simp [Header.words])
  have refCount := residentHeaderWord related exact headerInBounds
    (index := 2) (word := header.refCount) (by simp [Header.words])
  have allocation := residentHeaderWord related exact headerInBounds
    (index := 3) (word := header.allocationBytes) (by simp [Header.words])
  have aux1 := residentHeaderWord related exact headerInBounds
    (index := 5) (word := header.aux1) (by simp [Header.words])
  have aux2 := residentHeaderWord related exact headerInBounds
    (index := 6) (word := header.aux2) (by simp [Header.words])
  have aux3 := residentHeaderWord related exact headerInBounds
    (index := 7) (word := header.aux3) (by simp [Header.words])
  have headerFits : address.value + headerBytes ≤ UInt32.size :=
    Nat.le_trans headerInBounds related.size_le
  have addressOffsetToNat (offset : Nat)
      (fits : address.value + offset < UInt32.size) :
      (UInt32.ofNat address.value + UInt32.ofNat offset).toNat =
        address.value + offset := by
    rw [← UInt32.ofNat_add, UInt32.toNat_ofNat_of_lt' fits]
  have readAfterAux0 (offset : Nat) (word : UInt32)
      (offsetMin : 20 ≤ offset) (offsetBound : offset + 4 ≤ headerBytes)
      (read : memory.read32
        (UInt32.ofNat address.value + UInt32.ofNat offset) = word) :
      (memory.write32
        (UInt32.ofNat address.value + UInt32.ofNat 16) nextTag).read32
          (UInt32.ofNat address.value + UInt32.ofNat offset) = word := by
    rw [ResidentMemoryRel.read32_write32_disjoint]
    · exact read
    · left
      rw [addressOffsetToNat 16 (by omega), addressOffsetToNat offset (by omega)]
      omega
  have memoryEq :
      ResidentMemoryRel.writeUInt32sMemory memory
          (UInt32.ofNat address.value)
          ({ header with aux0 := nextTag } : Header).words =
        memory.write32
          (UInt32.ofNat address.value + UInt32.ofNat headerAux0Offset)
          nextTag := by
    have kindRead : memory.read32 (UInt32.ofNat address.value) = header.kind.code := by
      simpa using kind.2
    have flagsRead : memory.read32 (UInt32.ofNat address.value + 4) = header.flags := by
      simpa using flags.2
    have rcRead : memory.read32 (UInt32.ofNat address.value + 4 + 4) = header.refCount := by
      have h8 : UInt32.ofNat address.value + 4 + 4 = UInt32.ofNat address.value + UInt32.ofNat 8 := by
        rw [UInt32.add_assoc]; rfl
      rw [h8]; simpa using refCount.2
    have allocRead :
        memory.read32 (UInt32.ofNat address.value + 4 + 4 + 4) = header.allocationBytes := by
      have h12 : UInt32.ofNat address.value + 4 + 4 + 4 =
          UInt32.ofNat address.value + UInt32.ofNat 12 := by
        rw [UInt32.add_assoc, UInt32.add_assoc]; rfl
      rw [h12]; simpa using allocation.2
    have h16 : UInt32.ofNat address.value + 4 + 4 + 4 + 4 =
        UInt32.ofNat address.value + UInt32.ofNat 16 := by
      rw [UInt32.add_assoc, UInt32.add_assoc, UInt32.add_assoc]; rfl
    have h20 : UInt32.ofNat address.value + UInt32.ofNat 16 + 4 =
        UInt32.ofNat address.value + UInt32.ofNat 20 := by
      rw [UInt32.add_assoc]; rfl
    have h24 : UInt32.ofNat address.value + UInt32.ofNat 20 + 4 =
        UInt32.ofNat address.value + UInt32.ofNat 24 := by
      rw [UInt32.add_assoc]; rfl
    have h28 : UInt32.ofNat address.value + UInt32.ofNat 24 + 4 =
        UInt32.ofNat address.value + UInt32.ofNat 28 := by
      rw [UInt32.add_assoc]; rfl
    have aux1After := readAfterAux0 20 header.aux1 (by omega) (by unfold headerBytes; omega)
      (by simpa using aux1.2)
    have aux2After := readAfterAux0 24 header.aux2 (by omega) (by unfold headerBytes; omega)
      (by simpa using aux2.2)
    have aux3After := readAfterAux0 28 header.aux3 (by omega) (by unfold headerBytes; omega)
      (by simpa using aux3.2)
    simp only [Header.words, ResidentMemoryRel.writeUInt32sMemory, headerAux0Offset]
    rw [← kindRead, ResidentMemoryRel.write32_read32_self]
    rw [show ({ header with aux0 := nextTag } : Header).flags = header.flags by rfl]
    rw [← flagsRead, ResidentMemoryRel.write32_read32_self]
    rw [← rcRead, ResidentMemoryRel.write32_read32_self]
    rw [← allocRead, ResidentMemoryRel.write32_read32_self]
    rw [h16, h20, ← aux1After, ResidentMemoryRel.write32_read32_self]
    rw [h24, ← aux2After, ResidentMemoryRel.write32_read32_self]
    rw [h28, ← aux3After, ResidentMemoryRel.write32_read32_self]
  simpa [memoryEq] using full

/-! ## 2. Shared WP helpers for `rawAddressPrefix` and `requireLiveConstructor` -/

private def rawAddressProgram (addrIdx scratchIdx : Nat) : Wasm.Program := [
  .const 0, .load32 0, .localSet scratchIdx,
  .const 0, .localGet 0, .store32 0,
  .const 0, .load32 0, .localSet addrIdx,
  .const 0, .localGet scratchIdx, .store32 0]

private def requireLiveCtorProgram (addrIdx : Nat) (success : Wasm.Program) : Wasm.Program := [
  .localGet addrIdx, .const 0, .eq,
  .iff 0 0
    [.unreachable]
    [.localGet addrIdx, .const (UInt32.ofNat (target.heapAlignment - 1)), .and, .const 0, .eq,
      .iff 0 0
        [.localGet addrIdx, .load32 (UInt32.ofNat headerFlagsOffset),
          .const liveFlag, .and, .const liveFlag, .eq,
          .iff 0 0
            [.localGet addrIdx, .load32 (UInt32.ofNat headerKindOffset),
              .const ObjectKind.constructor.code, .eq,
              .iff 0 0 success [.unreachable]]
            [.unreachable]]
        [.unreachable]]]

private theorem wp_rawAddressProgram_1 {n : Wasm.Module} {b : Store Unit} {bits : UInt32}
    {rest : Wasm.Program} {Q : Wasm.Assertion Unit}
    (hPage : 4 ≤ b.mem.pages * wasmPageBytes)
    (hCont : Wasm.wp n rest Q b ⟨[.i32 bits], [.i32 bits, .i32 (b.mem.read32 0)], []⟩ {}) :
    Wasm.wp n (rawAddressProgram 1 2 ++ rest) Q b ⟨[.i32 bits], [.i32 0, .i32 0], []⟩ {} := by
  have hNotGt : ¬ (0 + 0 + 4 > b.mem.pages * 65536) := by unfold wasmPageBytes at hPage; omega
  have hNotGt' : ¬ (0 + 0 + 4 > (b.mem.write32 0 bits).pages * 65536) := hNotGt
  simp only [rawAddressProgram, List.cons_append, List.nil_append,
    Wasm.wp_const_cons, Wasm.wp_load32_cons, Wasm.wp_localSet_cons, Wasm.wp_localGet_cons,
    Wasm.wp_store32_cons, Wasm.Locals.set?, Wasm.Locals.get,
    List.length_cons, List.length_nil, Nat.zero_add, Nat.reduceAdd, Nat.reduceLT, Nat.reduceSub,
    UInt32.toNat_zero, UInt32.add_zero, hNotGt, hNotGt', ↓reduceIte,
    List.set_cons_succ, List.set_cons_zero, List.getElem?_cons_zero, List.getElem?_cons_succ,
    ResidentMemoryRel.read32_write32_self]
  have hRestore : { b with mem := (b.mem.write32 0 bits).write32 0 (b.mem.read32 0) } = b := by
    cases b; simp [ResidentMemoryRel.write32_restore]
  rw [hRestore]
  exact hCont

private theorem wp_rawAddressProgram_2 {n : Wasm.Module} {b : Store Unit} {bits : UInt32}
    {val : Wasm.Value} {rest : Wasm.Program} {Q : Wasm.Assertion Unit}
    (hPage : 4 ≤ b.mem.pages * wasmPageBytes)
    (hCont : Wasm.wp n rest Q b ⟨[.i32 bits, val], [.i32 bits, .i32 (b.mem.read32 0)], []⟩ {}) :
    Wasm.wp n (rawAddressProgram 2 3 ++ rest) Q b ⟨[.i32 bits, val], [.i32 0, .i32 0], []⟩ {} := by
  have hNotGt : ¬ (0 + 0 + 4 > b.mem.pages * 65536) := by unfold wasmPageBytes at hPage; omega
  have hNotGt' : ¬ (0 + 0 + 4 > (b.mem.write32 0 bits).pages * 65536) := hNotGt
  simp only [rawAddressProgram, List.cons_append, List.nil_append,
    Wasm.wp_const_cons, Wasm.wp_load32_cons, Wasm.wp_localSet_cons, Wasm.wp_localGet_cons,
    Wasm.wp_store32_cons, Wasm.Locals.set?, Wasm.Locals.get,
    List.length_cons, List.length_nil, Nat.zero_add, Nat.reduceAdd, Nat.reduceLT, Nat.reduceSub,
    UInt32.toNat_zero, UInt32.add_zero, hNotGt, hNotGt', ↓reduceIte,
    List.set_cons_succ, List.set_cons_zero, List.getElem?_cons_zero, List.getElem?_cons_succ,
    ResidentMemoryRel.read32_write32_self]
  have hRestore : { b with mem := (b.mem.write32 0 bits).write32 0 (b.mem.read32 0) } = b := by
    cases b; simp [ResidentMemoryRel.write32_restore]
  rw [hRestore]
  exact hCont

private theorem wp_requireLiveCtorProgram {n : Wasm.Module} {s : MemoryState} {b : Store Unit}
    {bits : UInt32} {hdr : Header} {addrIdx : Nat} {ls : Wasm.Locals}
    {success rest : Wasm.Program} {Q : Wasm.Assertion Unit}
    (memRel : ResidentMemoryRel s b.mem)
    (hCtor : readConstructorHeader s (Word32.ofUInt32 bits) = .ok hdr)
    (hAddr : ls.get addrIdx = some (.i32 bits))
    (hEmpty : ls.values = [])
    (hDone : ∀ (R : Wasm.Assertion Unit),
      (∀ st' out, Q (.Return st' out) → R (.Return st' out)) →
      Wasm.wp n success R b ls {}) :
    Wasm.wp n (requireLiveCtorProgram addrIdx success ++ rest) Q b ls {} := by
  unfold readConstructorHeader at hCtor
  cases hCls : (Word32.ofUInt32 bits).classify with
  | immediate | sentinel | invalid =>
      simp [hCls, Bind.bind, Except.bind, throw, throwThe, MonadExceptOf.throw] at hCtor
  | heap =>
      simp only [hCls, ↓reduceIte, Bind.bind, Except.bind] at hCtor
      cases hHdr : s.readLiveHeader (Word32.ofUInt32 bits) with
      | error e => rw [hHdr] at hCtor; cases hCtor
      | ok hdr0 =>
          rw [hHdr] at hCtor
          simp only [liftMemory] at hCtor
          have hKind : hdr0.kind = .constructor := by
            cases hK : hdr0.kind with
            | constructor => rfl
            | closure | boxed | string | natural | integer | byteArray | «opaque» | freed =>
                have hNe : (hdr0.kind == ObjectKind.constructor) = false := by rw [hK]; rfl
                simp [hNe, throw, throwThe, MonadExceptOf.throw] at hCtor
          have hChecks := heapWord_checks hCls
          have hLiveMem := liveHeaderMem_of_readLiveHeader memRel hHdr
          have hWordEq : UInt32.ofNat (Word32.ofUInt32 bits).value = bits := by
            simp [Word32.ofUInt32]
          rw [hWordEq] at hLiveMem
          obtain ⟨fl, hFlRead, hFlLive, _⟩ := hLiveMem.flags
          have hBnd := hLiveMem.bound
          have hFlOff : (UInt32.ofNat headerFlagsOffset).toNat = 4 := rfl
          have hKdOff : (UInt32.ofNat headerKindOffset).toNat = 0 := rfl
          have hGet (vs : List Value) : ({ ls with values := vs } : Locals).get addrIdx =
              some (.i32 bits) := by simpa [Locals.get] using hAddr
          have hLsEq : { ls with values := [] } = ls := by cases ls; simp_all
          simp only [requireLiveCtorProgram, List.cons_append, List.nil_append,
            Wasm.wp_localGet_cons, hAddr, hEmpty, Wasm.wp_const_cons, Wasm.wp_eq_cons]
          apply Wasm.wp_iff_cons rfl
          rw [ite_eq_right hChecks.2.1, ite_eq_right (by decide)]
          simp only [Wasm.wp_localGet_cons, hGet, Wasm.wp_const_cons, Wasm.wp_and_cons,
            Wasm.wp_eq_cons]
          apply Wasm.wp_iff_cons rfl
          rw [UInt32.and_comm, hChecks.2.2, ite_eq_left rfl, ite_eq_left (by decide)]
          simp only [Wasm.wp_localGet_cons, hGet, Wasm.wp_load32_cons]
          rw [ite_eq_right (by rw [hFlOff]; unfold headerBytes wasmPageBytes at hBnd; omega),
            hFlRead]
          simp only [Wasm.wp_const_cons, Wasm.wp_and_cons, Wasm.wp_eq_cons]
          apply Wasm.wp_iff_cons rfl
          rw [UInt32.and_comm, hFlLive, ite_eq_left rfl, ite_eq_left (by decide)]
          simp only [Wasm.wp_localGet_cons, hGet, Wasm.wp_load32_cons]
          rw [ite_eq_right (by rw [hKdOff]; unfold headerBytes wasmPageBytes at hBnd; omega),
            hLiveMem.kind, hKind]
          simp only [Wasm.wp_const_cons, Wasm.wp_eq_cons]
          apply Wasm.wp_iff_cons rfl
          rw [ite_eq_left trivial, ite_eq_left (by decide), hLsEq]
          exact hDone _ (fun _ _ h => h)

private theorem readConstructorHeader_facts
    {s : MemoryState} {o : Word32} {hdr : Header}
    (hCtor : readConstructorHeader s o = .ok hdr) :
    o.classify = .heap ∧ s.readLiveHeader o = .ok hdr ∧ hdr.kind = .constructor := by
  unfold readConstructorHeader at hCtor
  cases hCls : o.classify with
  | immediate | sentinel | invalid =>
      simp [hCls, Bind.bind, Except.bind, throw, throwThe, MonadExceptOf.throw] at hCtor
  | heap =>
      simp only [hCls, ↓reduceIte, Bind.bind, Except.bind] at hCtor
      cases hHdr : s.readLiveHeader o with
      | error e => rw [hHdr] at hCtor; cases hCtor
      | ok hdr0 =>
          rw [hHdr] at hCtor
          simp only [liftMemory] at hCtor
          cases hK : hdr0.kind with
          | constructor =>
              have hEq : (ObjectKind.constructor == ObjectKind.constructor) = true := rfl
              simp only [hK, hEq, ↓reduceIte, pure, Except.pure, Except.ok.injEq] at hCtor
              subst hdr0
              exact ⟨rfl, rfl, hK⟩
          | closure | boxed | string | natural | integer | byteArray | «opaque» | freed =>
              have hNe : (hdr0.kind == ObjectKind.constructor) = false := by rw [hK]; rfl
              simp [hNe, throw, throwThe, MonadExceptOf.throw] at hCtor

private theorem page_ge_four_of_readLiveHeader
    {s : MemoryState} {mem : Wasm.Mem} {o : Word32} {hdr : Header}
    (memRel : ResidentMemoryRel s mem)
    (hRead : s.readLiveHeader o = .ok hdr) :
    4 ≤ mem.pages * wasmPageBytes := by
  have hBnd := liveHeaderBound_of_readLiveHeader hRead
  rw [memRel.size_eq] at hBnd
  unfold headerBytes at hBnd
  omega

/-! ## 3. Op 1 — `.setTag tag` (`setTag_runs` & `operation_setTag`) -/

private def setTagProgram (tag : Nat) : Wasm.Program :=
  rawAddressProgram 1 2 ++
    requireLiveCtorProgram 1
      [.localGet 1, .const (UInt32.ofNat tag), .store32 (UInt32.ofNat headerAux0Offset), .ret]

private theorem tagSetterFunction_fields {ordinal tag : Nat} {f : Fir.Wasm.Function}
    (emitted : tagSetterFunction ordinal (.setTag tag) = .ok f) :
    tag < UInt32.size ∧
    f.params = #[(objectParam, .object)] ∧
    f.results = #[] ∧
    f.locals = #[(addressLocal, .uint32), (savedScratchLocal, .uint32)] ∧
    f.body = rawAddressPrefix ++ requireLiveConstructor
      [.localGet addressLocal, .i32Const .uint32 (u32 tag),
        .i32Store .uint32 (u32 headerAux0Offset), .ret] := by
  unfold tagSetterFunction at emitted
  have hWf : (RuntimeOp.setTag tag).abiWellFormed = true := rfl
  simp only [hWf, ↓reduceIte] at emitted
  split at emitted
  · simp [throw, throwThe, MonadExceptOf.throw] at emitted
  · next hGe =>
      simp only [pure, Except.pure, Except.ok.injEq] at emitted
      subst f
      exact ⟨Nat.lt_of_not_ge hGe, rfl, rfl, rfl, rfl⟩

set_option maxRecDepth 8000 in
private theorem tagSetterFunction_body_adapted {sm : Fir.Wasm.Module}
    {ordinal tag : Nat} {f : Fir.Wasm.Function}
    (emitted : tagSetterFunction ordinal (.setTag tag) = .ok f) :
    FirTalos.instructions sm f [] f.body = .ok (setTagProgram tag) := by
  obtain ⟨_, hP, _, hL, hB⟩ := tagSetterFunction_fields emitted
  have hObj : FirTalos.findFVar? [(objectParam, AbiKind.object), (addressLocal, .uint32),
      (savedScratchLocal, .uint32)] objectParam = some 0 := by simp [FirTalos.findFVar?]
  have hAddr : FirTalos.findFVar? [(objectParam, AbiKind.object), (addressLocal, .uint32),
      (savedScratchLocal, .uint32)] addressLocal = some 1 := by simp [FirTalos.findFVar?, objectParam, addressLocal]
  have hScr : FirTalos.findFVar? [(objectParam, AbiKind.object), (addressLocal, .uint32),
      (savedScratchLocal, .uint32)] savedScratchLocal = some 2 := by simp [FirTalos.findFVar?, objectParam, addressLocal, savedScratchLocal]
  rw [hB]
  simp [setTagProgram, rawAddressProgram, requireLiveCtorProgram,
    rawAddressPrefix, requireLiveConstructor, equalsConst, u32, hP, hL,
    FirTalos.instructions, FirTalos.instruction, hObj, hAddr, hScr,
    List.cons_append, List.nil_append, Bind.bind, Except.bind, pure, Except.pure]

/-- Running the emitted `tagSetterFunction ordinal (.setTag tag)` updates `aux0`
in linear memory to match `Concrete.writeTag`. Requires `hdr.ExactWords` ONLY
for the single mutated operand `Word32.ofUInt32 bits` (never globally). -/
theorem setTag_runs {sm : Fir.Wasm.Module} {n : Wasm.Module}
    {ordinal tag i : Nat} {f : Fir.Wasm.Function} {g : Wasm.Function}
    {s t : MemoryState} {b : Store Unit} {bits : UInt32} {tail : List Value}
    (emitted : tagSetterFunction ordinal (.setTag tag) = .ok f)
    (adapted : FirTalos.function sm f = .ok g)
    (notImport : n.imports[i]? = none)
    (found : n.funcs[i - n.imports.length]? = some g)
    (memRel : ResidentMemoryRel s b.mem)
    (canonical : ∀ hdr, s.readLiveHeader (Word32.ofUInt32 bits) = .ok hdr →
      hdr.ExactWords s.memory (Word32.ofUInt32 bits))
    (hWrite : writeTag s (Word32.ofUInt32 bits) tag = .ok t) :
    TerminatesWith {} n i b (.i32 bits :: tail)
      (fun final values => values = tail ∧
        ∃ mem, final = { b with mem := mem } ∧ ResidentMemoryRel t mem ∧ SameTail b.mem mem) := by
  obtain ⟨hTagLt, hP, hR, hL, _⟩ := tagSetterFunction_fields emitted
  obtain ⟨paramsEq, localsEq, resultsEq⟩ := FirTalos.Correctness.function_preserves_signature adapted
  have hBody : g.body = setTagProgram tag ++ FirTalos.functionTerminal sm f :=
    ResidentPrimitives.adaptedFunction_body_of_exact adapted (tagSetterFunction_body_adapted emitted)
  apply FirTalos.Correctness.terminatesWith_of_wp_body_at notImport found
  have hParams : g.params.length = 1 := by rw [paramsEq, hP]; rfl
  have hLocals : g.locals.map Wasm.ValueType.zero = [.i32 0, .i32 0] := by rw [localsEq, hL]; rfl
  have hResults : g.results.length = 0 := by rw [resultsEq, hR]; rfl
  unfold writeTag at hWrite
  cases hCtor : readConstructorHeader s (Word32.ofUInt32 bits) with
  | error e => rw [hCtor] at hWrite; cases hWrite
  | ok hdr =>
      rw [hCtor] at hWrite
      simp only [Bind.bind, Except.bind] at hWrite
      have hEnc : uint32Field "constructor tag" tag = .ok (UInt32.ofNat tag) := by
        unfold uint32Field; simp [hTagLt]
      rw [hEnc] at hWrite
      cases hHdrWr : ({ hdr with aux0 := UInt32.ofNat tag } : Header).write
          s.memory (Word32.ofUInt32 bits) with
      | error e => simp [hHdrWr, liftMemory] at hWrite
      | ok resMem =>
          simp only [hHdrWr, liftMemory, pure, Except.pure, Except.ok.injEq] at hWrite
          subst t
          obtain ⟨_, hLive, _⟩ := readConstructorHeader_facts hCtor
          have hBnd := liveHeaderBound_of_readLiveHeader hLive
          have hPage := page_ge_four_of_readLiveHeader memRel hLive
          have hMemAfter := writeHeaderAux0_memRel memRel (canonical hdr hLive) hBnd hHdrWr
          have hWordEq : UInt32.ofNat (Word32.ofUInt32 bits).value = bits := by
            simp [Word32.ofUInt32]
          rw [hWordEq] at hMemAfter
          let mem' := b.mem.write32 (bits + UInt32.ofNat headerAux0Offset) (UInt32.ofNat tag)
          have hFinish : FirTalos.Correctness.FunctionBodyPost g (.i32 bits :: tail)
              (fun final values => values = tail ∧
                ∃ mem, final = { b with mem := mem } ∧
                  ResidentMemoryRel { s with memory := resMem } mem ∧ SameTail b.mem mem)
              (.Return { b with mem := mem' } []) := by
            simp only [FirTalos.Correctness.FunctionBodyPost, hResults, Wasm.Function.numParams,
              hParams, List.take_zero, List.nil_append, List.drop_succ_cons, List.drop_zero]
            exact ⟨trivial, mem', rfl, hMemAfter, SameTail.write32 (inside_add memRel (n := 16) rfl (by
              rw [← memRel.size_eq]
              have : headerBytes = 32 := rfl
              have : (Word32.ofUInt32 bits).value = bits.toNat := rfl
              omega) (by decide))⟩
          rw [hBody]
          simp only [Wasm.Function.numParams, hParams, Wasm.Function.toLocals, hLocals,
            List.take_succ_cons, List.take_zero, List.reverse_cons, List.reverse_nil,
            List.nil_append, setTagProgram, List.append_assoc]
          refine wp_rawAddressProgram_1 hPage ?_
          refine wp_requireLiveCtorProgram memRel hCtor (by rfl) rfl fun R hRet => ?_
          have hA0Off : (UInt32.ofNat headerAux0Offset).toNat = 16 := rfl
          have hBitsBnd : bits.toNat + headerBytes ≤ b.mem.pages * wasmPageBytes := by
            rw [← memRel.size_eq]; simpa [Word32.ofUInt32] using hBnd
          simp only [Wasm.wp_localGet_cons, Wasm.Locals.get,
            List.length_cons, List.length_nil, Nat.zero_add, Nat.reduceAdd, Nat.reduceLT,
            Nat.sub_self, ↓reduceIte, List.getElem?_cons_zero, Wasm.wp_const_cons,
            Wasm.wp_store32_cons]
          rw [ite_eq_right (by rw [hA0Off]; unfold headerBytes wasmPageBytes at hBitsBnd; omega),
            Wasm.wp_ret_cons]
          exact hRet _ _ hFinish

/-- `Linking.Operation` wrapper for `.setTag tag` (`ResidentMutation.tagSetterFunction`).
Requires `ExactWords` ONLY on the mutated call operand `o`. -/
theorem operation_setTag {V : Type} {m n : Wasm.Module} {env : HostEnv Host}
    {R : Store Host → Store Unit → Prop}
    {view : Store Unit → V} {full : Store Unit → Prop} {ends : Store Host → Prop}
    {z : Shape} {k i ordinal tag : Nat} {imp : ImportDecl}
    {sm : Fir.Wasm.Module} {f : Fir.Wasm.Function} {g : Wasm.Function}
    (memory : ∀ {a b}, R a b → ResidentMemoryRel a.host.runtime.heap b.mem)
    (canonical : ∀ {a b o t hdr}, R a b → writeTag a.host.runtime.heap o tag = .ok t →
      a.host.runtime.heap.readLiveHeader o = .ok hdr →
      hdr.ExactWords a.host.runtime.heap.memory o)
    (keep : ∀ {a b o t mem}, R a b → writeTag a.host.runtime.heap o tag = .ok t →
      ResidentMemoryRel t mem → SameTail b.mem mem → R (replaceHeap a t) { b with mem := mem })
    (fault : ReadFault R ends (setTagFn tag))
    (closed : n.imports = []) (emitted : Emitted n)
    (function : tagSetterFunction ordinal (.setTag tag) = .ok f)
    (adapted : FirTalos.function sm f = .ok g)
    (found : n.funcs[i]? = some g)
    (imported : m.imports[k]? = some imp)
    (host : env.funcs[k]? = some (setTagFn tag)) :
    Operation m n env R view full ends z k [.call i] := by
  refine operation_helper closed emitted found imported host ?_
    (fun rel trap ended => absurd ended (fault rel trap))
  intro a a' b args vs tail rel ran
  refine .inl ?_
  change setTagStep tag a args = _ at ran
  unfold setTagStep at ran
  dsimp only at ran
  split at ran
  · next bits =>
      simp only [clearFailure] at ran
      split at ran
      · next t hWr =>
          cases ran
          have hRuns := setTag_runs (n := n) (f := f) (g := g) (i := i) (tail := tail)
            function adapted (by rw [closed]; rfl) (by rw [closed]; exact found)
            (memory rel) (fun hdr hR => canonical rel hWr hR) hWr
          obtain ⟨N, hRuns⟩ := hRuns
          refine ⟨N, fun fuel hle => ?_⟩
          obtain ⟨out, st, hRun, hOut, mem', rfl, hRel', hTail⟩ := hRuns fuel hle
          refine ⟨out, _, hRun, ?_, ?_⟩
          · simp [hOut]
          · simpa [replaceHeap, clearFailure] using keep rel hWr hRel' hTail
      · cases ran
  all_goals cases ran

/-! ## 4. Op 2 — `.objectSet index field` (`objectSet_runs` & `operation_objectSet`) -/

private def objectSetProgram (indexWord fieldOffset : UInt32) : Wasm.Program :=
  rawAddressProgram 2 3 ++
    requireLiveCtorProgram 2
      [.const indexWord, .localGet 2, .load32 (UInt32.ofNat headerAux1Offset), .ltU,
        .iff 0 0 [.localGet 2, .localGet 1, .store32 fieldOffset] [.unreachable],
        .ret]

private theorem objectSetFunction_fields {ordinal index : Nat} {field : AbiKind}
    {f : Fir.Wasm.Function}
    (emitted : setterFunction ordinal (.objectSet index field) = .ok f) :
    headerBytes + objectSlotBytes * index < UInt32.size ∧
    index < UInt32.size ∧
    (field = .object ∨ field = .tagged ∨ field = .tobject ∨ field = .erased) ∧
    f.params = #[(objectParam, .object), (valueParam, field)] ∧
    f.results = #[] ∧
    f.locals = #[(addressLocal, .uint32), (savedScratchLocal, .uint32)] ∧
    f.body = rawAddressPrefix ++ requireLiveConstructor
      [.i32Const .uint32 (u32 index), .localGet addressLocal,
        .i32Load .uint32 (u32 headerAux1Offset), .i32LtU,
        .ifElse
          [.localGet addressLocal, .localGet valueParam,
            .i32Store field (u32 (headerBytes + objectSlotBytes * index))]
          [.unreachable],
        .ret] := by
  unfold setterFunction at emitted
  cases hWf : (RuntimeOp.objectSet index field).abiWellFormed with
  | false => simp [hWf, throw, throwThe, MonadExceptOf.throw, Bind.bind, Except.bind] at emitted
  | true =>
      have hField : field = .object ∨ field = .tagged ∨ field = .tobject ∨ field = .erased := by
        cases field <;> simp [RuntimeOp.abiWellFormed, AbiKind.isObjectField] at hWf <;> simp
      simp only [hWf, RuntimeOp.constructorAccess, ↓reduceIte] at emitted
      unfold objectSetFunction checkedOffset Fir.Wasm.ConstructorField.slotOffset at emitted
      by_cases hOffLt : headerBytes + objectSlotBytes * index < UInt32.size
      · rw [if_pos hOffLt] at emitted
        simp only [Bind.bind, Except.bind, pure, Except.pure] at emitted
        by_cases hIdxLt : index < UInt32.size
        · rw [if_pos hIdxLt] at emitted
          simp only [Except.ok.injEq] at emitted
          subst f
          exact ⟨hOffLt, hIdxLt, hField, rfl, rfl, rfl, rfl⟩
        · rw [if_neg hIdxLt] at emitted
          simp [throw, throwThe, MonadExceptOf.throw] at emitted
      · rw [if_neg hOffLt] at emitted
        simp [throw, throwThe, MonadExceptOf.throw, Bind.bind, Except.bind] at emitted

set_option maxRecDepth 8000 in
private theorem objectSetFunction_body_adapted {sm : Fir.Wasm.Module}
    {ordinal index : Nat} {field : AbiKind} {f : Fir.Wasm.Function}
    (emitted : setterFunction ordinal (.objectSet index field) = .ok f) :
    FirTalos.instructions sm f [] f.body =
      .ok (objectSetProgram (UInt32.ofNat index)
        (UInt32.ofNat (headerBytes + objectSlotBytes * index))) := by
  obtain ⟨_, _, hField, hP, _, hL, hB⟩ := objectSetFunction_fields emitted
  have hObj : FirTalos.findFVar? [(objectParam, AbiKind.object), (valueParam, field),
      (addressLocal, .uint32), (savedScratchLocal, .uint32)] objectParam = some 0 := by
    rcases hField with rfl | rfl | rfl | rfl <;> simp [FirTalos.findFVar?]
  have hVal : FirTalos.findFVar? [(objectParam, AbiKind.object), (valueParam, field),
      (addressLocal, .uint32), (savedScratchLocal, .uint32)] valueParam = some 1 := by
    rcases hField with rfl | rfl | rfl | rfl <;> simp [FirTalos.findFVar?, objectParam, valueParam]
  have hAddr : FirTalos.findFVar? [(objectParam, AbiKind.object), (valueParam, field),
      (addressLocal, .uint32), (savedScratchLocal, .uint32)] addressLocal = some 2 := by
    rcases hField with rfl | rfl | rfl | rfl <;> simp [FirTalos.findFVar?, objectParam, valueParam, addressLocal]
  have hScr : FirTalos.findFVar? [(objectParam, AbiKind.object), (valueParam, field),
      (addressLocal, .uint32), (savedScratchLocal, .uint32)] savedScratchLocal = some 3 := by
    rcases hField with rfl | rfl | rfl | rfl <;> simp [FirTalos.findFVar?, objectParam, valueParam, addressLocal, savedScratchLocal]
  rw [hB]
  simp [objectSetProgram, rawAddressProgram, requireLiveCtorProgram,
    rawAddressPrefix, requireLiveConstructor, equalsConst, u32, hP, hL,
    FirTalos.instructions, FirTalos.instruction, hObj, hVal, hAddr, hScr,
    List.cons_append, List.nil_append, Bind.bind, Except.bind, pure, Except.pure]

/-- Running the emitted `setterFunction ordinal (.objectSet index field)` updates
the constructor object slot in linear memory to match `Concrete.writeObjectField`
(ZERO `Header.ExactWords` required!). -/
theorem objectSet_runs {sm : Fir.Wasm.Module} {n : Wasm.Module}
    {ordinal index i : Nat} {field : AbiKind} {f : Fir.Wasm.Function} {g : Wasm.Function}
    {s t : MemoryState} {b : Store Unit} {objBits valBits : UInt32} {tail : List Value}
    (emitted : setterFunction ordinal (.objectSet index field) = .ok f)
    (adapted : FirTalos.function sm f = .ok g)
    (notImport : n.imports[i]? = none)
    (found : n.funcs[i - n.imports.length]? = some g)
    (memRel : ResidentMemoryRel s b.mem)
    (hWrite : writeObjectField s (Word32.ofUInt32 objBits) index
      (Word32.ofUInt32 valBits) = .ok t) :
    TerminatesWith {} n i b (.i32 valBits :: .i32 objBits :: tail)
      (fun final values => values = tail ∧
        ∃ mem, final = { b with mem := mem } ∧ ResidentMemoryRel t mem ∧ SameTail b.mem mem) := by
  obtain ⟨hOffLt, hIdxLt, hField, hP, hR, hL, _⟩ := objectSetFunction_fields emitted
  obtain ⟨paramsEq, localsEq, resultsEq⟩ := FirTalos.Correctness.function_preserves_signature adapted
  have hBody : g.body =
      objectSetProgram (UInt32.ofNat index)
        (UInt32.ofNat (headerBytes + objectSlotBytes * index)) ++
        FirTalos.functionTerminal sm f :=
    ResidentPrimitives.adaptedFunction_body_of_exact adapted (objectSetFunction_body_adapted emitted)
  apply FirTalos.Correctness.terminatesWith_of_wp_body_at notImport found
  have hParams : g.params.length = 2 := by rw [paramsEq, hP]; rfl
  have hLocals : g.locals.map Wasm.ValueType.zero = [.i32 0, .i32 0] := by rw [localsEq, hL]; rfl
  have hResults : g.results.length = 0 := by rw [resultsEq, hR]; rfl
  unfold writeObjectField at hWrite
  cases hOld : readObjectField s (Word32.ofUInt32 objBits) index with
  | error e => rw [hOld] at hWrite; cases hWrite
  | ok oldVal =>
      rw [hOld] at hWrite
      simp only [Bind.bind, Except.bind] at hWrite
      cases hMemWr : s.memory.writeWord32
          (objectFieldAddress (Word32.ofUInt32 objBits).value index)
          (Word32.ofUInt32 valBits) with
      | error e =>
          rw [hMemWr] at hWrite
          simp [liftMemory] at hWrite
      | ok resMem =>
          simp only [hMemWr, liftMemory, pure, Except.pure, Except.ok.injEq] at hWrite
          subst t
          unfold readObjectField at hOld
          cases hCtor : readConstructorHeader s (Word32.ofUInt32 objBits) with
          | error e => rw [hCtor] at hOld; cases hOld
          | ok hdr =>
              rw [hCtor] at hOld
              simp only [Bind.bind, Except.bind] at hOld
              by_cases hIdxIn : index < hdr.aux1.toNat
              · simp only [hIdxIn, ↓reduceIte] at hOld
                obtain ⟨_, hLive, _⟩ := readConstructorHeader_facts hCtor
                have hPage := page_ge_four_of_readLiveHeader memRel hLive
                have hAux := liveHeaderAux_of_readLiveHeader memRel hLive
                have hBnd := liveHeaderBound_of_readLiveHeader hLive
                have hWordEq : UInt32.ofNat (Word32.ofUInt32 objBits).value = objBits := by
                  simp [Word32.ofUInt32]
                rw [hWordEq] at hAux
                have hAddrEq : objectFieldAddress (Word32.ofUInt32 objBits).value index =
                    objBits.toNat + (headerBytes + objectSlotBytes * index) := by
                  unfold objectFieldAddress Word32.ofUInt32 objectSlotBytes target
                  simp [Nat.add_assoc]
                have hWrU32 : s.memory.writeUInt32
                    (objBits.toNat + (headerBytes + objectSlotBytes * index)) valBits = .ok resMem := by
                  unfold LinearMemory.writeWord32 at hMemWr
                  rw [hAddrEq] at hMemWr
                  simpa [Word32.ofUInt32] using hMemWr
                have hFieldIn : objBits.toNat + (headerBytes + objectSlotBytes * index) + 3 <
                    s.memory.size := by
                  cases hRd : s.memory.readWord32
                      ((Word32.ofUInt32 objBits).value + headerBytes + target.semanticSlotBytes * index) with
                  | error e =>
                      rw [hRd] at hOld
                      simp [liftMemory] at hOld
                  | ok _ =>
                      have hRd' : s.memory.readWord32
                          ((Word32.ofUInt32 objBits).value + headerBytes + objectSlotBytes * index) =
                          .ok _ := hRd
                      have hFM := objectField_read32 memRel hRd'
                      rw [hWordEq, ← memRel.size_eq] at hFM
                      have hFM1 := hFM.1
                      omega
                have hMemAfter := memRel.writeUInt32 hFieldIn hWrU32
                rw [UInt32.ofNat_add, UInt32.ofNat_toNat] at hMemAfter
                let mem' := b.mem.write32
                  (objBits + UInt32.ofNat (headerBytes + objectSlotBytes * index)) valBits
                have hFinish : FirTalos.Correctness.FunctionBodyPost g
                    (.i32 valBits :: .i32 objBits :: tail)
                    (fun final values => values = tail ∧
                      ∃ mem, final = { b with mem := mem } ∧
                        ResidentMemoryRel { s with memory := resMem } mem ∧ SameTail b.mem mem)
                    (.Return { b with mem := mem' } []) := by
                  simp only [FirTalos.Correctness.FunctionBodyPost, hResults, Wasm.Function.numParams,
                    hParams, List.take_zero, List.nil_append, List.drop_succ_cons, List.drop_zero]
                  exact ⟨trivial, mem', rfl, hMemAfter, SameTail.write32 (inside_add memRel (UInt32.toNat_ofNat_of_lt' hOffLt)
                    (by rw [← memRel.size_eq]; omega) (by decide))⟩
                rw [hBody]
                simp only [Wasm.Function.numParams, hParams, Wasm.Function.toLocals, hLocals,
                  List.take_succ_cons, List.take_zero, List.reverse_cons, List.reverse_nil,
                  List.nil_append, List.cons_append, objectSetProgram, List.append_assoc]
                refine wp_rawAddressProgram_2 hPage ?_
                refine wp_requireLiveCtorProgram memRel hCtor (by rfl) rfl fun R hRet => ?_
                have hA1Off : (UInt32.ofNat headerAux1Offset).toNat = 20 := rfl
                have hOffNat : (UInt32.ofNat (headerBytes + objectSlotBytes * index)).toNat =
                    headerBytes + objectSlotBytes * index := UInt32.toNat_ofNat_of_lt' hOffLt
                have hBitsBnd : objBits.toNat + headerBytes ≤ b.mem.pages * wasmPageBytes := by
                  rw [← memRel.size_eq]; simpa [Word32.ofUInt32] using hBnd
                have hFieldBnd : objBits.toNat + (headerBytes + objectSlotBytes * index) + 4 ≤
                    b.mem.pages * wasmPageBytes := by
                  rw [← memRel.size_eq]; omega
                simp only [Wasm.wp_const_cons, Wasm.wp_localGet_cons, Wasm.Locals.get,
                  List.length_cons, List.length_nil, Nat.zero_add, Nat.reduceAdd, Nat.reduceLT,
                  Nat.sub_self, ↓reduceIte, List.getElem?_cons_zero, Wasm.wp_load32_cons]
                rw [ite_eq_right (by rw [hA1Off]; unfold headerBytes wasmPageBytes at hBitsBnd; omega),
                  hAux.1]
                simp only [Wasm.wp_ltU_cons]
                have hLtU : UInt32.ofNat index < hdr.aux1 := by
                  rw [UInt32.lt_iff_toNat_lt, UInt32.toNat_ofNat_of_lt' hIdxLt]
                  exact hIdxIn
                apply Wasm.wp_iff_cons rfl
                rw [ite_eq_left hLtU, ite_eq_left (by decide)]
                simp only [Wasm.wp_localGet_cons, Wasm.Locals.get, List.length_cons,
                  List.length_nil, Nat.zero_add, Nat.reduceAdd, Nat.reduceLT,
                  Nat.sub_self, ↓reduceIte, List.getElem?_cons_zero, List.getElem?_cons_succ,
                  Wasm.wp_store32_cons]
                rw [ite_eq_right (by rw [hOffNat]; unfold wasmPageBytes at hFieldBnd; omega),
                  Wasm.wp_nil]
                dsimp only
                rw [Wasm.wp_ret_cons]
                exact hRet _ _ hFinish
              · simp [hIdxIn, throw, throwThe, MonadExceptOf.throw] at hOld

/-- `Linking.Operation` wrapper for `.objectSet index field` (`ResidentMutation.setterFunction`),
requiring ZERO `Header.ExactWords`. -/
theorem operation_objectSet {V : Type} {m n : Wasm.Module} {env : HostEnv Host}
    {R : Store Host → Store Unit → Prop}
    {view : Store Unit → V} {full : Store Unit → Prop} {ends : Store Host → Prop}
    {z : Shape} {k i ordinal index : Nat} {field : AbiKind} {imp : ImportDecl}
    {sm : Fir.Wasm.Module} {f : Fir.Wasm.Function} {g : Wasm.Function}
    (memory : ∀ {a b}, R a b → ResidentMemoryRel a.host.runtime.heap b.mem)
    (keep : ∀ {a b o v t mem}, R a b → writeObjectField a.host.runtime.heap o index v = .ok t →
      ResidentMemoryRel t mem → SameTail b.mem mem → R (replaceHeap a t) { b with mem := mem })
    (fault : ReadFault R ends (objectSetFn index field))
    (closed : n.imports = []) (emitted : Emitted n)
    (function : setterFunction ordinal (.objectSet index field) = .ok f)
    (adapted : FirTalos.function sm f = .ok g)
    (found : n.funcs[i]? = some g)
    (imported : m.imports[k]? = some imp)
    (host : env.funcs[k]? = some (objectSetFn index field)) :
    Operation m n env R view full ends z k [.call i] := by
  refine operation_helper closed emitted found imported host ?_
    (fun rel trap ended => absurd ended (fault rel trap))
  intro a a' b args vs tail rel ran
  refine .inl ?_
  change objectSetStep index field a args = _ at ran
  unfold objectSetStep at ran
  dsimp only at ran
  split at ran
  · next objBits valBits =>
      simp only [clearFailure] at ran
      split at ran
      · next t hWr =>
          cases ran
          have hRuns := objectSet_runs (n := n) (f := f) (g := g) (i := i) (tail := tail)
            function adapted (by rw [closed]; rfl) (by rw [closed]; exact found)
            (memory rel) hWr
          obtain ⟨N, hRuns⟩ := hRuns
          refine ⟨N, fun fuel hle => ?_⟩
          obtain ⟨out, st, hRun, hOut, mem', rfl, hRel', hTail⟩ := hRuns fuel hle
          refine ⟨out, _, hRun, ?_, ?_⟩
          · simp [hOut]
          · simpa [replaceHeap, clearFailure] using keep rel hWr hRel' hTail
      · cases ran
  all_goals cases ran

/-! ## 5. Op 3 — `.scalarSet width byteOffset field` (`scalarSet_runs` & `operation_scalarSet`) -/

/-- Exact concrete memory update corresponding to `scalarSetStep width byteOffset field`. -/
def scalarSetMemory (width byteOffset : Nat) (field : AbiKind)
    (s : MemoryState) (obj : Word32) (val : Wasm.Value) : Option MemoryState :=
  match field, val with
  | .uint8, .i32 fieldBits =>
      (writeScalarUInt8Field s obj width byteOffset fieldBits.toUInt8).toOption
  | .uint16, .i32 fieldBits =>
      (writeScalarUInt16Field s obj width byteOffset fieldBits.toUInt16).toOption
  | .uint32, .i32 fieldBits =>
      (writeScalarUInt32Field s obj width byteOffset fieldBits).toOption
  | .uint64, .i64 fieldVal =>
      (writeScalarUInt64Field s obj width byteOffset fieldVal).toOption
  | .float32, .f32 bits =>
      (writeScalarUInt32Field s obj width byteOffset bits).toOption
  | .float, .f64 bits =>
      (writeScalarUInt64Field s obj width byteOffset bits).toOption
  | _, _ => none

private def scalarStoreProgram (field : AbiKind) (fieldOffset : UInt32) : Wasm.Program :=
  match field with
  | .uint8 => [.localGet 2, .localGet 1, .store8 fieldOffset]
  | .uint16 => [.localGet 2, .localGet 1, .store16 fieldOffset]
  | .uint32 => [.localGet 2, .localGet 1, .store32 fieldOffset]
  | .uint64 => [.localGet 2, .localGet 1, .store64 fieldOffset]
  | .float32 => [.localGet 2, .localGet 1, .i32ReinterpretF32, .store32 fieldOffset]
  | .float => [.localGet 2, .localGet 1, .i64ReinterpretF64, .store64 fieldOffset]
  | _ => []

private def scalarSetProgram (widthWord requiredWord fieldOffset : UInt32)
    (field : AbiKind) : Wasm.Program :=
  rawAddressProgram 2 3 ++
    requireLiveCtorProgram 2
      [.localGet 2, .load32 (UInt32.ofNat headerAux1Offset),
        .localGet 2, .load32 (UInt32.ofNat headerAux2Offset), .add,
        .const widthWord, .eq,
        .iff 0 0
          [.localGet 2, .load32 (UInt32.ofNat headerAux3Offset),
            .const requiredWord, .ltU,
            .iff 0 0 [.unreachable] (scalarStoreProgram field fieldOffset)]
          [.unreachable],
        .ret]

private theorem scalarSetFunction_fields {ordinal width byteOffset : Nat} {field : AbiKind}
    {f : Fir.Wasm.Function}
    (emitted : setterFunction ordinal (.scalarSet width byteOffset field) = .ok f) :
    ∃ bytes storeInsts,
      scalarBytes field = some bytes ∧
      (field = .uint8 ∨ field = .uint16 ∨ field = .uint32 ∨ field = .uint64 ∨
        field = .float32 ∨ field = .float) ∧
      headerBytes + objectSlotBytes * width + byteOffset < UInt32.size ∧
      width < UInt32.size ∧
      byteOffset + bytes < UInt32.size ∧
      scalarStore field (u32 (headerBytes + objectSlotBytes * width + byteOffset)) = .ok storeInsts ∧
      f.params = #[(objectParam, .object), (valueParam, field)] ∧
      f.results = #[] ∧
      f.locals = #[(addressLocal, .uint32), (savedScratchLocal, .uint32)] ∧
      f.body = rawAddressPrefix ++ requireLiveConstructor (
        [.localGet addressLocal, .i32Load .uint32 (u32 headerAux1Offset),
          .localGet addressLocal, .i32Load .uint32 (u32 headerAux2Offset), .i32Add] ++
        equalsConst .uint32 (u32 width) ++
        [.ifElse
          ([.localGet addressLocal, .i32Load .uint32 (u32 headerAux3Offset),
            .i32Const .uint32 (u32 (byteOffset + bytes)), .i32LtU,
            .ifElse [.unreachable] storeInsts])
          [.unreachable],
          .ret]) := by
  unfold setterFunction at emitted
  cases hWf : (RuntimeOp.scalarSet width byteOffset field).abiWellFormed with
  | false => simp [hWf, throw, throwThe, MonadExceptOf.throw, Bind.bind, Except.bind] at emitted
  | true =>
      simp only [hWf, RuntimeOp.constructorAccess, ↓reduceIte] at emitted
      unfold scalarSetFunction at emitted
      cases hBytes : scalarBytes field with
      | none => simp [hBytes, throw, throwThe, MonadExceptOf.throw] at emitted
      | some bytes =>
          simp only [hBytes] at emitted
          have hField : field = .uint8 ∨ field = .uint16 ∨ field = .uint32 ∨ field = .uint64 ∨
              field = .float32 ∨ field = .float := by
            cases field <;> simp [scalarBytes] at hBytes <;> simp
          unfold checkedOffset Fir.Wasm.ConstructorField.scalarOffset
            Fir.Wasm.ConstructorField.slotOffset at emitted
          by_cases hOffLt : headerBytes + objectSlotBytes * width + byteOffset < UInt32.size
          · rw [if_pos hOffLt] at emitted
            simp only [Bind.bind, Except.bind, pure, Except.pure] at emitted
            by_cases hWidthLt : width < UInt32.size
            · rw [if_pos hWidthLt] at emitted
              simp only [Bind.bind, Except.bind, pure, Except.pure] at emitted
              by_cases hReqLt : byteOffset + bytes < UInt32.size
              · rw [if_pos hReqLt] at emitted
                simp only [Bind.bind, Except.bind, pure, Except.pure] at emitted
                cases hStore : scalarStore field
                    (u32 (headerBytes + objectSlotBytes * width + byteOffset)) with
                | error e =>
                    rw [hStore] at emitted
                    cases emitted
                | ok storeInsts =>
                    rw [hStore] at emitted
                    simp only [Except.ok.injEq] at emitted
                    subst f
                    exact ⟨bytes, storeInsts, rfl, hField, hOffLt, hWidthLt, hReqLt,
                      rfl, rfl, rfl, rfl, rfl⟩
              · rw [if_neg hReqLt] at emitted
                simp [throw, throwThe, MonadExceptOf.throw] at emitted
            · rw [if_neg hWidthLt] at emitted
              simp [throw, throwThe, MonadExceptOf.throw] at emitted
          · rw [if_neg hOffLt] at emitted
            simp [throw, throwThe, MonadExceptOf.throw, Bind.bind, Except.bind] at emitted

set_option maxRecDepth 12000 in
private theorem scalarSetFunction_body_adapted {sm : Fir.Wasm.Module}
    {ordinal width byteOffset : Nat} {field : AbiKind} {f : Fir.Wasm.Function}
    (emitted : setterFunction ordinal (.scalarSet width byteOffset field) = .ok f) :
    ∃ bytes, scalarBytes field = some bytes ∧
      FirTalos.instructions sm f [] f.body =
        .ok (scalarSetProgram (UInt32.ofNat width) (UInt32.ofNat (byteOffset + bytes))
          (UInt32.ofNat (headerBytes + objectSlotBytes * width + byteOffset)) field) := by
  obtain ⟨bytes, storeInsts, hBytes, hField, _, _, _, hStore, hP, _, hL, hB⟩ :=
    scalarSetFunction_fields emitted
  refine ⟨bytes, hBytes, ?_⟩
  have hObj : FirTalos.findFVar? [(objectParam, AbiKind.object), (valueParam, field),
      (addressLocal, .uint32), (savedScratchLocal, .uint32)] objectParam = some 0 := by
    rcases hField with rfl | rfl | rfl | rfl | rfl | rfl <;> simp [FirTalos.findFVar?]
  have hVal : FirTalos.findFVar? [(objectParam, AbiKind.object), (valueParam, field),
      (addressLocal, .uint32), (savedScratchLocal, .uint32)] valueParam = some 1 := by
    rcases hField with rfl | rfl | rfl | rfl | rfl | rfl <;> simp [FirTalos.findFVar?, objectParam, valueParam]
  have hAddr : FirTalos.findFVar? [(objectParam, AbiKind.object), (valueParam, field),
      (addressLocal, .uint32), (savedScratchLocal, .uint32)] addressLocal = some 2 := by
    rcases hField with rfl | rfl | rfl | rfl | rfl | rfl <;> simp [FirTalos.findFVar?, objectParam, valueParam, addressLocal]
  have hScr : FirTalos.findFVar? [(objectParam, AbiKind.object), (valueParam, field),
      (addressLocal, .uint32), (savedScratchLocal, .uint32)] savedScratchLocal = some 3 := by
    rcases hField with rfl | rfl | rfl | rfl | rfl | rfl <;> simp [FirTalos.findFVar?, objectParam, valueParam, addressLocal, savedScratchLocal]
  rw [hB]
  rcases hField with rfl | rfl | rfl | rfl | rfl | rfl
  all_goals
    simp only [scalarStore, pure, Except.pure, Except.ok.injEq] at hStore
    subst storeInsts
    simp [scalarSetProgram, scalarStoreProgram, rawAddressProgram, requireLiveCtorProgram,
      rawAddressPrefix, requireLiveConstructor, equalsConst, u32, hP, hL,
      FirTalos.instructions, FirTalos.instruction, hObj, hVal, hAddr, hScr,
      List.cons_append, List.nil_append, Bind.bind, Except.bind, pure, Except.pure]

private theorem scalarFieldAddress_inv {o : Word32} {hdr : Header}
    {width byteOffset bytes addr : Nat}
    (hAddr : scalarFieldAddress o hdr width byteOffset bytes = .ok addr) :
    width = hdr.aux1.toNat + hdr.aux2.toNat ∧
    byteOffset + bytes ≤ hdr.aux3.toNat ∧
    addr = o.value + (headerBytes + objectSlotBytes * width + byteOffset) := by
  unfold scalarFieldAddress at hAddr
  by_cases hW : width = hdr.aux1.toNat + hdr.aux2.toNat
  · simp only [hW, ↓reduceIte, Bind.bind, Except.bind] at hAddr
    by_cases hB : byteOffset + bytes ≤ hdr.aux3.toNat
    · simp only [hB, ↓reduceIte, pure, Except.pure, Except.ok.injEq] at hAddr
      refine ⟨hW, hB, ?_⟩
      rw [← hAddr, hW]; unfold objectSlotBytes target; omega
    · simp [hB, throw, throwThe, MonadExceptOf.throw] at hAddr
  · simp [hW, throw, throwThe, MonadExceptOf.throw, Bind.bind, Except.bind] at hAddr

private theorem writeByte_inBounds {m m' : LinearMemory} {a : Nat} {v : UInt8}
    (h : m.writeByte a v = .ok m') : a < m.size := by
  unfold LinearMemory.writeByte at h
  split at h
  · assumption
  · cases h

private theorem writeUInt16_inBounds {m m' : LinearMemory} {a : Nat} {v : UInt16}
    (h : m.writeUInt16 a v = .ok m') : a + 1 < m.size := by
  unfold LinearMemory.writeUInt16 at h
  cases h0 : m.writeByte a (byte16 v 0) with
  | error e => simp [h0, Bind.bind, Except.bind] at h
  | ok m1 =>
      simp only [h0, Bind.bind, Except.bind] at h
      have hSz : m1.size = m.size := by
        unfold LinearMemory.writeByte at h0; split at h0
        · cases h0; simp
        · cases h0
      have h1 := writeByte_inBounds h
      omega

private theorem writeUInt32_inBounds {m m' : LinearMemory} {a : Nat} {v : UInt32}
    (h : m.writeUInt32 a v = .ok m') : a + 3 < m.size := by
  unfold LinearMemory.writeUInt32 at h
  cases h0 : m.writeByte a (LinearMemory.byte32 v 0) with
  | error e => simp [h0, Bind.bind, Except.bind] at h
  | ok m1 =>
      simp only [h0, Bind.bind, Except.bind] at h
      cases h1 : m1.writeByte (a + 1) (LinearMemory.byte32 v 8) with
      | error e => simp [h1] at h
      | ok m2 =>
          simp only [h1] at h
          cases h2 : m2.writeByte (a + 2) (LinearMemory.byte32 v 16) with
          | error e => simp [h2] at h
          | ok m3 =>
              simp only [h2] at h
              have hSz1 : m1.size = m.size := by
                unfold LinearMemory.writeByte at h0; split at h0
                · cases h0; simp
                · cases h0
              have hSz2 : m2.size = m1.size := by
                unfold LinearMemory.writeByte at h1; split at h1
                · cases h1; simp
                · cases h1
              have hSz3 : m3.size = m2.size := by
                unfold LinearMemory.writeByte at h2; split at h2
                · cases h2; simp
                · cases h2
              have h3 := writeByte_inBounds h
              omega

private theorem writeUInt64_inBounds {m m' : LinearMemory} {a : Nat} {v : UInt64}
    (h : m.writeUInt64 a v = .ok m') : a + 7 < m.size := by
  unfold LinearMemory.writeUInt64 at h
  cases hLo : m.writeUInt32 a v.toUInt32 with
  | error e => simp [hLo, Bind.bind, Except.bind] at h
  | ok m1 =>
      simp only [hLo, Bind.bind, Except.bind] at h
      have hLoIn := writeUInt32_inBounds hLo
      obtain ⟨_, hWrEq, hSz, _, _, _, _, _⟩ := LinearMemory.writeUInt32_spec m a v.toUInt32 hLoIn
      rw [hWrEq] at hLo; cases hLo
      have hHiIn := writeUInt32_inBounds h
      omega

private theorem toOption_eq_some_iff {ε α : Type} {e : Except ε α} {a : α} :
    e.toOption = some a ↔ e = .ok a := by
  cases e <;> simp [Except.toOption]

/-- Running the emitted `setterFunction ordinal (.scalarSet width byteOffset field)`
updates the packed scalar field in linear memory to match `scalarSetMemory`
for ALL 6 packed scalar kinds (`.uint8`, `.uint16`, `.uint32`, `.uint64`,
`.float32`, `.float`) — ZERO `Header.ExactWords` required! -/
theorem scalarSet_runs {sm : Fir.Wasm.Module} {n : Wasm.Module}
    {ordinal width byteOffset i : Nat} {field : AbiKind}
    {f : Fir.Wasm.Function} {g : Wasm.Function}
    {s t : MemoryState} {b : Store Unit} {objBits : UInt32} {val : Wasm.Value}
    {tail : List Value}
    (emitted : setterFunction ordinal (.scalarSet width byteOffset field) = .ok f)
    (adapted : FirTalos.function sm f = .ok g)
    (notImport : n.imports[i]? = none)
    (found : n.funcs[i - n.imports.length]? = some g)
    (memRel : ResidentMemoryRel s b.mem)
    (hWrite : scalarSetMemory width byteOffset field s (Word32.ofUInt32 objBits) val = some t) :
    TerminatesWith {} n i b (val :: .i32 objBits :: tail)
      (fun final values => values = tail ∧
        ∃ mem, final = { b with mem := mem } ∧ ResidentMemoryRel t mem ∧ SameTail b.mem mem) := by
  obtain ⟨bytes, storeInsts, hBytes, hField, hOffLt, hWidthLt, hReqLt, _, hP, hR, hL, _⟩ :=
    scalarSetFunction_fields emitted
  obtain ⟨bytes', hBytes', hBodyAdap⟩ := scalarSetFunction_body_adapted (sm := sm) emitted
  have hBytesEq : bytes' = bytes := Option.some.inj (hBytes'.symm.trans hBytes)
  subst bytes'
  obtain ⟨paramsEq, localsEq, resultsEq⟩ := FirTalos.Correctness.function_preserves_signature adapted
  have hBody : g.body =
      scalarSetProgram (UInt32.ofNat width) (UInt32.ofNat (byteOffset + bytes))
        (UInt32.ofNat (headerBytes + objectSlotBytes * width + byteOffset)) field ++
        FirTalos.functionTerminal sm f :=
    ResidentPrimitives.adaptedFunction_body_of_exact adapted hBodyAdap
  apply FirTalos.Correctness.terminatesWith_of_wp_body_at notImport found
  have hParams : g.params.length = 2 := by rw [paramsEq, hP]; rfl
  have hLocals : g.locals.map Wasm.ValueType.zero = [.i32 0, .i32 0] := by rw [localsEq, hL]; rfl
  have hResults : g.results.length = 0 := by rw [resultsEq, hR]; rfl
  have hOffNat : (UInt32.ofNat (headerBytes + objectSlotBytes * width + byteOffset)).toNat =
      headerBytes + objectSlotBytes * width + byteOffset := UInt32.toNat_ofNat_of_lt' hOffLt
  have hRunBody : ∀ {hdr : Header} {addr : Nat},
      readConstructorHeader s (Word32.ofUInt32 objBits) = .ok hdr →
      scalarFieldAddress (Word32.ofUInt32 objBits) hdr width byteOffset bytes = .ok addr →
      (∀ (R : Wasm.Assertion Unit),
        (∀ st' out,
          FirTalos.Correctness.FunctionBodyPost g (val :: .i32 objBits :: tail)
            (fun final values => values = tail ∧
              ∃ mem, final = { b with mem := mem } ∧ ResidentMemoryRel t mem ∧ SameTail b.mem mem)
            (.Return st' out) →
          R (.Return st' out)) →
        ∀ (Q : Wasm.Assertion Unit),
          (∀ st' ls', ls'.values = [] → Wasm.wp n [.ret] R st' ls' {} → Q (.Fallthrough st' ls')) →
        Wasm.wp n (scalarStoreProgram field
          (UInt32.ofNat (headerBytes + objectSlotBytes * width + byteOffset)))
          Q b ⟨[.i32 objBits, val], [.i32 objBits, .i32 (b.mem.read32 0)], []⟩ {}) →
      Wasm.wp n g.body
        (FirTalos.Correctness.FunctionBodyPost g (val :: .i32 objBits :: tail)
          (fun final values => values = tail ∧
            ∃ mem, final = { b with mem := mem } ∧ ResidentMemoryRel t mem ∧ SameTail b.mem mem))
        b (g.toLocals ((val :: .i32 objBits :: tail).take g.numParams).reverse) {} := by
    intro hdr addr hCtor hAddr hStoreWp
    obtain ⟨_, hLive, _⟩ := readConstructorHeader_facts hCtor
    obtain ⟨hWidthEq, hBytesLe, _⟩ := scalarFieldAddress_inv hAddr
    have hPage := page_ge_four_of_readLiveHeader memRel hLive
    have hAux := liveHeaderAux_of_readLiveHeader memRel hLive
    have hBnd := liveHeaderBound_of_readLiveHeader hLive
    have hWordEq : UInt32.ofNat (Word32.ofUInt32 objBits).value = objBits := by
      simp [Word32.ofUInt32]
    rw [hWordEq] at hAux
    have hBitsBnd : objBits.toNat + headerBytes ≤ b.mem.pages * wasmPageBytes := by
      rw [← memRel.size_eq]; simpa [Word32.ofUInt32] using hBnd
    have hA1Off : (UInt32.ofNat headerAux1Offset).toNat = 20 := rfl
    have hA2Off : (UInt32.ofNat headerAux2Offset).toNat = 24 := rfl
    have hA3Off : (UInt32.ofNat headerAux3Offset).toNat = 28 := rfl
    have hSumEq : hdr.aux1 + hdr.aux2 = UInt32.ofNat width := by
      apply UInt32.toNat_inj.mp
      rw [UInt32.toNat_add, UInt32.toNat_ofNat_of_lt' hWidthLt, ← hWidthEq,
        Nat.mod_eq_of_lt hWidthLt]
    have hNotLt : ¬ (hdr.aux3 < UInt32.ofNat (byteOffset + bytes)) := by
      rw [UInt32.lt_iff_toNat_lt, UInt32.toNat_ofNat_of_lt' hReqLt]
      omega
    rw [hBody]
    simp only [Wasm.Function.numParams, hParams, Wasm.Function.toLocals, hLocals,
      List.take_succ_cons, List.take_zero, List.reverse_cons, List.reverse_nil,
      List.nil_append, List.cons_append, scalarSetProgram, List.append_assoc]
    refine wp_rawAddressProgram_2 hPage ?_
    refine wp_requireLiveCtorProgram memRel hCtor (by rfl) rfl fun R hRet => ?_
    simp only [Wasm.wp_localGet_cons, Wasm.Locals.get, List.length_cons, List.length_nil,
      Nat.zero_add, Nat.reduceAdd, Nat.reduceLT, Nat.sub_self, ↓reduceIte,
      List.getElem?_cons_zero, Wasm.wp_load32_cons]
    rw [ite_eq_right (by rw [hA1Off]; unfold headerBytes wasmPageBytes at hBitsBnd; omega),
      hAux.1]
    rw [ite_eq_right (by rw [hA2Off]; unfold headerBytes wasmPageBytes at hBitsBnd; omega),
      hAux.2.1]
    simp only [Wasm.wp_add_cons, Wasm.wp_const_cons, Wasm.wp_eq_cons]
    apply Wasm.wp_iff_cons rfl
    rw [UInt32.add_comm, hSumEq, ite_eq_left rfl, ite_eq_left (by decide)]
    simp only [Wasm.wp_localGet_cons, Wasm.Locals.get, List.length_cons, List.length_nil,
      Nat.zero_add, Nat.reduceAdd, Nat.reduceLT, Nat.sub_self, ↓reduceIte,
      List.getElem?_cons_zero, Wasm.wp_load32_cons]
    rw [ite_eq_right (by rw [hA3Off]; unfold headerBytes wasmPageBytes at hBitsBnd; omega),
      hAux.2.2]
    simp only [Wasm.wp_const_cons, Wasm.wp_ltU_cons]
    apply Wasm.wp_iff_cons rfl
    rw [ite_eq_right hNotLt, ite_eq_right (by decide)]
    refine hStoreWp R hRet _ fun st' ls' hVals hWpRet => ?_
    simp only [Wasm.wp_nil, List.take_zero, List.drop_zero, List.nil_append]
    cases ls'
    simp only at hVals
    subst hVals
    exact hWpRet
  have hFinishFor : ∀ (mem' : Wasm.Mem), ResidentMemoryRel t mem' → SameTail b.mem mem' →
      FirTalos.Correctness.FunctionBodyPost g (val :: .i32 objBits :: tail)
        (fun final values => values = tail ∧
          ∃ mem, final = { b with mem := mem } ∧ ResidentMemoryRel t mem ∧ SameTail b.mem mem)
        (.Return { b with mem := mem' } []) := by
    intro mem' hRel' hTail
    simp only [FirTalos.Correctness.FunctionBodyPost, hResults, Wasm.Function.numParams,
      hParams, List.take_zero, List.nil_append, List.drop_succ_cons, List.drop_zero]
    exact ⟨trivial, mem', rfl, hRel', hTail⟩
  rcases hField with rfl | rfl | rfl | rfl | rfl | rfl
  · -- `.uint8`
    have hB : bytes = 1 := Option.some.inj hBytes.symm; subst bytes
    cases val with
    | i32 fieldBits =>
        simp only [scalarSetMemory, toOption_eq_some_iff] at hWrite
        unfold writeScalarUInt8Field at hWrite
        cases hCtor : readConstructorHeader s (Word32.ofUInt32 objBits) with
        | error e => rw [hCtor] at hWrite; cases hWrite
        | ok hdr =>
            rw [hCtor] at hWrite; simp only [Bind.bind, Except.bind] at hWrite
            cases hAddr : scalarFieldAddress (Word32.ofUInt32 objBits) hdr width byteOffset 1 with
            | error e => rw [hAddr] at hWrite; cases hWrite
            | ok addr =>
                rw [hAddr] at hWrite; dsimp only at hWrite
                cases hWr : s.memory.writeByte addr fieldBits.toUInt8 with
                | error e => rw [hWr] at hWrite; simp [liftMemory] at hWrite
                | ok resMem =>
                    rw [hWr] at hWrite
                    simp only [liftMemory, pure, Except.pure, Except.ok.injEq] at hWrite
                    subst t
                    have hIn := writeByte_inBounds hWr
                    have hAddrEq : addr = objBits.toNat + (headerBytes + objectSlotBytes * width + byteOffset) :=
                      (scalarFieldAddress_inv hAddr).2.2
                    have hMemAfter := writeByte_memRel memRel hIn hWr
                    rw [hAddrEq, UInt32.ofNat_add, UInt32.ofNat_toNat] at hMemAfter
                    refine hRunBody hCtor hAddr fun R hRet Q hQ => ?_
                    simp only [scalarStoreProgram, Wasm.wp_localGet_cons, Wasm.Locals.get,
                      List.length_cons, List.length_nil, Nat.zero_add, Nat.reduceAdd, Nat.reduceLT,
                      Nat.sub_self, ↓reduceIte, List.getElem?_cons_zero, List.getElem?_cons_succ,
                      Wasm.wp_store8_cons]
                    have hBnd8 : objBits.toNat + (headerBytes + objectSlotBytes * width + byteOffset) + 1 ≤
                        b.mem.pages * wasmPageBytes := by
                      rw [← memRel.size_eq]; rw [hAddrEq] at hIn; omega
                    rw [ite_eq_right (by rw [hOffNat]; unfold wasmPageBytes at hBnd8; omega),
                      Wasm.wp_nil]
                    exact hQ _ _ rfl (by rw [Wasm.wp_ret_cons]; exact hRet _ _ (hFinishFor _ hMemAfter (tail_write8 (inside_add memRel hOffNat hBnd8 (by decide)))))
    | _ => simp [scalarSetMemory] at hWrite
  · -- `.uint16`
    have hB : bytes = 2 := Option.some.inj hBytes.symm; subst bytes
    cases val with
    | i32 fieldBits =>
        simp only [scalarSetMemory, toOption_eq_some_iff] at hWrite
        unfold writeScalarUInt16Field at hWrite
        cases hCtor : readConstructorHeader s (Word32.ofUInt32 objBits) with
        | error e => rw [hCtor] at hWrite; cases hWrite
        | ok hdr =>
            rw [hCtor] at hWrite; simp only [Bind.bind, Except.bind] at hWrite
            cases hAddr : scalarFieldAddress (Word32.ofUInt32 objBits) hdr width byteOffset 2 with
            | error e => rw [hAddr] at hWrite; cases hWrite
            | ok addr =>
                rw [hAddr] at hWrite; dsimp only at hWrite
                cases hWr : s.memory.writeUInt16 addr fieldBits.toUInt16 with
                | error e => rw [hWr] at hWrite; simp [liftMemory] at hWrite
                | ok resMem =>
                    rw [hWr] at hWrite
                    simp only [liftMemory, pure, Except.pure, Except.ok.injEq] at hWrite
                    subst t
                    have hIn := writeUInt16_inBounds hWr
                    have hAddrEq : addr = objBits.toNat + (headerBytes + objectSlotBytes * width + byteOffset) :=
                      (scalarFieldAddress_inv hAddr).2.2
                    have hWr' : s.memory.writeUInt16 addr (UInt16.ofNat fieldBits.toNat) = .ok resMem := hWr
                    have hMemAfter := writeUInt16_memRel memRel hIn hWr'
                    rw [hAddrEq, UInt32.ofNat_add, UInt32.ofNat_toNat] at hMemAfter
                    refine hRunBody hCtor hAddr fun R hRet Q hQ => ?_
                    simp only [scalarStoreProgram, Wasm.wp_localGet_cons, Wasm.Locals.get,
                      List.length_cons, List.length_nil, Nat.zero_add, Nat.reduceAdd, Nat.reduceLT,
                      Nat.sub_self, ↓reduceIte, List.getElem?_cons_zero, List.getElem?_cons_succ,
                      Wasm.wp_store16_cons]
                    have hBnd16 : objBits.toNat + (headerBytes + objectSlotBytes * width + byteOffset) + 2 ≤
                        b.mem.pages * wasmPageBytes := by
                      rw [← memRel.size_eq]; rw [hAddrEq] at hIn; omega
                    rw [ite_eq_right (by rw [hOffNat]; unfold wasmPageBytes at hBnd16; omega),
                      Wasm.wp_nil]
                    exact hQ _ _ rfl (by rw [Wasm.wp_ret_cons]; exact hRet _ _ (hFinishFor _ hMemAfter (tail_write16 (inside_add memRel hOffNat hBnd16 (by decide)))))
    | _ => simp [scalarSetMemory] at hWrite
  · -- `.uint32`
    have hB : bytes = 4 := Option.some.inj hBytes.symm; subst bytes
    cases val with
    | i32 fieldBits =>
        simp only [scalarSetMemory, toOption_eq_some_iff] at hWrite
        unfold writeScalarUInt32Field at hWrite
        cases hCtor : readConstructorHeader s (Word32.ofUInt32 objBits) with
        | error e => rw [hCtor] at hWrite; cases hWrite
        | ok hdr =>
            rw [hCtor] at hWrite; simp only [Bind.bind, Except.bind] at hWrite
            cases hAddr : scalarFieldAddress (Word32.ofUInt32 objBits) hdr width byteOffset 4 with
            | error e => rw [hAddr] at hWrite; cases hWrite
            | ok addr =>
                rw [hAddr] at hWrite; dsimp only at hWrite
                cases hWr : s.memory.writeUInt32 addr fieldBits with
                | error e => rw [hWr] at hWrite; simp [liftMemory] at hWrite
                | ok resMem =>
                    rw [hWr] at hWrite
                    simp only [liftMemory, pure, Except.pure, Except.ok.injEq] at hWrite
                    subst t
                    have hIn := writeUInt32_inBounds hWr
                    have hAddrEq : addr = objBits.toNat + (headerBytes + objectSlotBytes * width + byteOffset) :=
                      (scalarFieldAddress_inv hAddr).2.2
                    have hMemAfter := memRel.writeUInt32 hIn hWr
                    rw [hAddrEq, UInt32.ofNat_add, UInt32.ofNat_toNat] at hMemAfter
                    refine hRunBody hCtor hAddr fun R hRet Q hQ => ?_
                    simp only [scalarStoreProgram, Wasm.wp_localGet_cons, Wasm.Locals.get,
                      List.length_cons, List.length_nil, Nat.zero_add, Nat.reduceAdd, Nat.reduceLT,
                      Nat.sub_self, ↓reduceIte, List.getElem?_cons_zero, List.getElem?_cons_succ,
                      Wasm.wp_store32_cons]
                    have hBnd32 : objBits.toNat + (headerBytes + objectSlotBytes * width + byteOffset) + 4 ≤
                        b.mem.pages * wasmPageBytes := by
                      rw [← memRel.size_eq]; rw [hAddrEq] at hIn; omega
                    rw [ite_eq_right (by rw [hOffNat]; unfold wasmPageBytes at hBnd32; omega),
                      Wasm.wp_nil]
                    exact hQ _ _ rfl (by rw [Wasm.wp_ret_cons]; exact hRet _ _ (hFinishFor _ hMemAfter (.write32 (inside_add memRel hOffNat hBnd32 (by decide)))))
    | _ => simp [scalarSetMemory] at hWrite
  · -- `.uint64`
    have hB : bytes = 8 := Option.some.inj hBytes.symm; subst bytes
    cases val with
    | i64 fieldVal =>
        simp only [scalarSetMemory, toOption_eq_some_iff] at hWrite
        unfold writeScalarUInt64Field at hWrite
        cases hCtor : readConstructorHeader s (Word32.ofUInt32 objBits) with
        | error e => rw [hCtor] at hWrite; cases hWrite
        | ok hdr =>
            rw [hCtor] at hWrite; simp only [Bind.bind, Except.bind] at hWrite
            cases hAddr : scalarFieldAddress (Word32.ofUInt32 objBits) hdr width byteOffset 8 with
            | error e => rw [hAddr] at hWrite; cases hWrite
            | ok addr =>
                rw [hAddr] at hWrite; dsimp only at hWrite
                cases hWr : s.memory.writeUInt64 addr fieldVal with
                | error e => rw [hWr] at hWrite; simp [liftMemory] at hWrite
                | ok resMem =>
                    rw [hWr] at hWrite
                    simp only [liftMemory, pure, Except.pure, Except.ok.injEq] at hWrite
                    subst t
                    have hIn := writeUInt64_inBounds hWr
                    have hAddrEq : addr = objBits.toNat + (headerBytes + objectSlotBytes * width + byteOffset) :=
                      (scalarFieldAddress_inv hAddr).2.2
                    have hMemAfter := memRel.writeUInt64 hIn hWr
                    rw [hAddrEq, UInt32.ofNat_add, UInt32.ofNat_toNat] at hMemAfter
                    refine hRunBody hCtor hAddr fun R hRet Q hQ => ?_
                    simp only [scalarStoreProgram, Wasm.wp_localGet_cons, Wasm.Locals.get,
                      List.length_cons, List.length_nil, Nat.zero_add, Nat.reduceAdd, Nat.reduceLT,
                      Nat.sub_self, ↓reduceIte, List.getElem?_cons_zero, List.getElem?_cons_succ,
                      Wasm.wp_store64_cons]
                    have hBnd64 : objBits.toNat + (headerBytes + objectSlotBytes * width + byteOffset) + 8 ≤
                        b.mem.pages * wasmPageBytes := by
                      rw [← memRel.size_eq]; rw [hAddrEq] at hIn; omega
                    rw [ite_eq_right (by rw [hOffNat]; unfold wasmPageBytes at hBnd64; omega),
                      Wasm.wp_nil]
                    exact hQ _ _ rfl (by rw [Wasm.wp_ret_cons]; exact hRet _ _ (hFinishFor _ hMemAfter (tail_write64 (inside_add memRel hOffNat hBnd64 (by decide)))))
    | _ => simp [scalarSetMemory] at hWrite
  · -- `.float32`
    have hB : bytes = 4 := Option.some.inj hBytes.symm; subst bytes
    cases val with
    | f32 fieldBits =>
        simp only [scalarSetMemory, toOption_eq_some_iff] at hWrite
        unfold writeScalarUInt32Field at hWrite
        cases hCtor : readConstructorHeader s (Word32.ofUInt32 objBits) with
        | error e => rw [hCtor] at hWrite; cases hWrite
        | ok hdr =>
            rw [hCtor] at hWrite; simp only [Bind.bind, Except.bind] at hWrite
            cases hAddr : scalarFieldAddress (Word32.ofUInt32 objBits) hdr width byteOffset 4 with
            | error e => rw [hAddr] at hWrite; cases hWrite
            | ok addr =>
                rw [hAddr] at hWrite; dsimp only at hWrite
                cases hWr : s.memory.writeUInt32 addr fieldBits with
                | error e => rw [hWr] at hWrite; simp [liftMemory] at hWrite
                | ok resMem =>
                    rw [hWr] at hWrite
                    simp only [liftMemory, pure, Except.pure, Except.ok.injEq] at hWrite
                    subst t
                    have hIn := writeUInt32_inBounds hWr
                    have hAddrEq : addr = objBits.toNat + (headerBytes + objectSlotBytes * width + byteOffset) :=
                      (scalarFieldAddress_inv hAddr).2.2
                    have hMemAfter := memRel.writeUInt32 hIn hWr
                    rw [hAddrEq, UInt32.ofNat_add, UInt32.ofNat_toNat] at hMemAfter
                    refine hRunBody hCtor hAddr fun R hRet Q hQ => ?_
                    simp only [scalarStoreProgram, Wasm.wp_localGet_cons, Wasm.Locals.get,
                      List.length_cons, List.length_nil, Nat.zero_add, Nat.reduceAdd, Nat.reduceLT,
                      Nat.sub_self, ↓reduceIte, List.getElem?_cons_zero, List.getElem?_cons_succ,
                      Wasm.wp_i32ReinterpretF32_cons, Wasm.wp_store32_cons]
                    have hBnd32 : objBits.toNat + (headerBytes + objectSlotBytes * width + byteOffset) + 4 ≤
                        b.mem.pages * wasmPageBytes := by
                      rw [← memRel.size_eq]; rw [hAddrEq] at hIn; omega
                    rw [ite_eq_right (by rw [hOffNat]; unfold wasmPageBytes at hBnd32; omega),
                      Wasm.wp_nil]
                    exact hQ _ _ rfl (by rw [Wasm.wp_ret_cons]; exact hRet _ _ (hFinishFor _ hMemAfter (.write32 (inside_add memRel hOffNat hBnd32 (by decide)))))
    | _ => simp [scalarSetMemory] at hWrite
  · -- `.float`
    have hB : bytes = 8 := Option.some.inj hBytes.symm; subst bytes
    cases val with
    | f64 fieldBits =>
        simp only [scalarSetMemory, toOption_eq_some_iff] at hWrite
        unfold writeScalarUInt64Field at hWrite
        cases hCtor : readConstructorHeader s (Word32.ofUInt32 objBits) with
        | error e => rw [hCtor] at hWrite; cases hWrite
        | ok hdr =>
            rw [hCtor] at hWrite; simp only [Bind.bind, Except.bind] at hWrite
            cases hAddr : scalarFieldAddress (Word32.ofUInt32 objBits) hdr width byteOffset 8 with
            | error e => rw [hAddr] at hWrite; cases hWrite
            | ok addr =>
                rw [hAddr] at hWrite; dsimp only at hWrite
                cases hWr : s.memory.writeUInt64 addr fieldBits with
                | error e => rw [hWr] at hWrite; simp [liftMemory] at hWrite
                | ok resMem =>
                    rw [hWr] at hWrite
                    simp only [liftMemory, pure, Except.pure, Except.ok.injEq] at hWrite
                    subst t
                    have hIn := writeUInt64_inBounds hWr
                    have hAddrEq : addr = objBits.toNat + (headerBytes + objectSlotBytes * width + byteOffset) :=
                      (scalarFieldAddress_inv hAddr).2.2
                    have hMemAfter := memRel.writeUInt64 hIn hWr
                    rw [hAddrEq, UInt32.ofNat_add, UInt32.ofNat_toNat] at hMemAfter
                    refine hRunBody hCtor hAddr fun R hRet Q hQ => ?_
                    simp only [scalarStoreProgram, Wasm.wp_localGet_cons, Wasm.Locals.get,
                      List.length_cons, List.length_nil, Nat.zero_add, Nat.reduceAdd, Nat.reduceLT,
                      Nat.sub_self, ↓reduceIte, List.getElem?_cons_zero, List.getElem?_cons_succ,
                      Wasm.wp_i64ReinterpretF64_cons, Wasm.wp_store64_cons]
                    have hBnd64 : objBits.toNat + (headerBytes + objectSlotBytes * width + byteOffset) + 8 ≤
                        b.mem.pages * wasmPageBytes := by
                      rw [← memRel.size_eq]; rw [hAddrEq] at hIn; omega
                    rw [ite_eq_right (by rw [hOffNat]; unfold wasmPageBytes at hBnd64; omega),
                      Wasm.wp_nil]
                    exact hQ _ _ rfl (by rw [Wasm.wp_ret_cons]; exact hRet _ _ (hFinishFor _ hMemAfter (tail_write64 (inside_add memRel hOffNat hBnd64 (by decide)))))
    | _ => simp [scalarSetMemory] at hWrite

/-- `Linking.Operation` wrapper for `.scalarSet width byteOffset field`
(`ResidentMutation.setterFunction`), covering all 6 packed scalar kinds with
ZERO `Header.ExactWords` required. -/
theorem operation_scalarSet {V : Type} {m n : Wasm.Module} {env : HostEnv Host}
    {R : Store Host → Store Unit → Prop}
    {view : Store Unit → V} {full : Store Unit → Prop} {ends : Store Host → Prop}
    {z : Shape} {k i ordinal width byteOffset : Nat} {field : AbiKind} {imp : ImportDecl}
    {sm : Fir.Wasm.Module} {f : Fir.Wasm.Function} {g : Wasm.Function}
    (memory : ∀ {a b}, R a b → ResidentMemoryRel a.host.runtime.heap b.mem)
    (keep : ∀ {a b o v t mem}, R a b →
      scalarSetMemory width byteOffset field a.host.runtime.heap o v = some t →
      ResidentMemoryRel t mem → SameTail b.mem mem → R (replaceHeap a t) { b with mem := mem })
    (fault : ReadFault R ends (scalarSetFn width byteOffset field))
    (closed : n.imports = []) (emitted : Emitted n)
    (function : setterFunction ordinal (.scalarSet width byteOffset field) = .ok f)
    (adapted : FirTalos.function sm f = .ok g)
    (found : n.funcs[i]? = some g)
    (imported : m.imports[k]? = some imp)
    (host : env.funcs[k]? = some (scalarSetFn width byteOffset field)) :
    Operation m n env R view full ends z k [.call i] := by
  refine operation_helper closed emitted found imported host ?_
    (fun rel trap ended => absurd ended (fault rel trap))
  intro a a' b args vs tail rel ran
  refine .inl ?_
  change scalarSetStep width byteOffset field a args = _ at ran
  unfold scalarSetStep at ran
  dsimp only at ran
  split at ran
  · next objBits phys =>
      simp only [clearFailure] at ran
      have hStepOk : ∃ t, scalarSetMemory width byteOffset field a.host.runtime.heap
          (Word32.ofUInt32 objBits) phys = some t ∧ vs = [] ∧ a' = replaceHeap a t := by
        cases field <;> cases phys <;> simp only [scalarSetMemory] at ran ⊢
        all_goals
          first
          | (simp [trap] at ran; done)
          | (split at ran
             · next t hWr =>
                 cases ran
                 exact ⟨t, toOption_eq_some_iff.mpr (by simpa [Word32.ofUInt32] using hWr),
                   rfl, by simp [replaceHeap, clearFailure]⟩
             · simp [trap] at ran)
      obtain ⟨t, hWr, rfl, rfl⟩ := hStepOk
      have hRuns := scalarSet_runs (n := n) (f := f) (g := g) (i := i) (tail := tail)
        function adapted (by rw [closed]; rfl) (by rw [closed]; exact found)
        (memory rel) hWr
      obtain ⟨N, hRuns⟩ := hRuns
      refine ⟨N, fun fuel hle => ?_⟩
      obtain ⟨out, st, hRun, hOut, mem', rfl, hRel', hTail⟩ := hRuns fuel hle
      refine ⟨out, _, hRun, ?_, keep rel hWr hRel' hTail⟩
      simp [hOut]
  all_goals simp [trap] at ran

/-! ## 6. Op 4 — `.usizeSet index` (`usizeSet_runs` & `operation_usizeSet`) -/

private def usizeSetProgram (indexWord fieldOffset : UInt32) : Wasm.Program :=
  rawAddressProgram 2 3 ++
    requireLiveCtorProgram 2
      [.localGet 2, .load32 (UInt32.ofNat headerAux1Offset),
        .const indexWord, .leU,
        .iff 0 0
          [.const indexWord,
            .localGet 2, .load32 (UInt32.ofNat headerAux1Offset), .sub,
            .localGet 2, .load32 (UInt32.ofNat headerAux2Offset), .ltU,
            .iff 0 0 [.localGet 2, .localGet 1, .store32 fieldOffset] [.unreachable]]
          [.unreachable],
        .ret]

private theorem usizeSetFunction_fields {ordinal index : Nat} {f : Fir.Wasm.Function}
    (emitted : setterFunction ordinal (.usizeSet index) = .ok f) :
    headerBytes + objectSlotBytes * index < UInt32.size ∧
    index < UInt32.size ∧
    f.params = #[(objectParam, .object), (valueParam, .usize)] ∧
    f.results = #[] ∧
    f.locals = #[(addressLocal, .uint32), (savedScratchLocal, .uint32)] ∧
    f.body = rawAddressPrefix ++ requireLiveConstructor
      [.localGet addressLocal,
        .i32Load .uint32 (u32 headerAux1Offset),
        .i32Const .uint32 (u32 index),
        .i32LeU,
        .ifElse
          [.i32Const .uint32 (u32 index),
            .localGet addressLocal,
            .i32Load .uint32 (u32 headerAux1Offset),
            .i32Sub,
            .localGet addressLocal,
            .i32Load .uint32 (u32 headerAux2Offset),
            .i32LtU,
            .ifElse
              [.localGet addressLocal, .localGet valueParam,
                .i32Store .usize (u32 (headerBytes + objectSlotBytes * index))]
              [.unreachable]]
          [.unreachable],
        .ret] := by
  unfold setterFunction at emitted
  simp only [RuntimeOp.abiWellFormed, RuntimeOp.constructorAccess, ↓reduceIte] at emitted
  unfold usizeSetFunction checkedOffset Fir.Wasm.ConstructorField.slotOffset at emitted
  by_cases hOffLt : headerBytes + objectSlotBytes * index < UInt32.size
  · rw [if_pos hOffLt] at emitted
    simp only [Bind.bind, Except.bind, pure, Except.pure] at emitted
    by_cases hIdxLt : index < UInt32.size
    · rw [if_pos hIdxLt] at emitted
      simp only [Except.ok.injEq] at emitted
      subst f
      exact ⟨hOffLt, hIdxLt, rfl, rfl, rfl, rfl⟩
    · rw [if_neg hIdxLt] at emitted
      simp [throw, throwThe, MonadExceptOf.throw] at emitted
  · rw [if_neg hOffLt] at emitted
    simp [throw, throwThe, MonadExceptOf.throw, Bind.bind, Except.bind] at emitted

set_option maxRecDepth 8000 in
private theorem usizeSetFunction_body_adapted {sm : Fir.Wasm.Module}
    {ordinal index : Nat} {f : Fir.Wasm.Function}
    (emitted : setterFunction ordinal (.usizeSet index) = .ok f) :
    FirTalos.instructions sm f [] f.body =
      .ok (usizeSetProgram (UInt32.ofNat index)
        (UInt32.ofNat (headerBytes + objectSlotBytes * index))) := by
  obtain ⟨_, _, hP, _, hL, hB⟩ := usizeSetFunction_fields emitted
  have hObj : FirTalos.findFVar? [(objectParam, AbiKind.object), (valueParam, AbiKind.usize),
      (addressLocal, AbiKind.uint32), (savedScratchLocal, AbiKind.uint32)]
      objectParam = some 0 := by simp [FirTalos.findFVar?]
  have hVal : FirTalos.findFVar? [(objectParam, AbiKind.object), (valueParam, AbiKind.usize),
      (addressLocal, AbiKind.uint32), (savedScratchLocal, AbiKind.uint32)]
      valueParam = some 1 := by simp [FirTalos.findFVar?, objectParam, valueParam]
  have hAddr : FirTalos.findFVar? [(objectParam, AbiKind.object), (valueParam, AbiKind.usize),
      (addressLocal, AbiKind.uint32), (savedScratchLocal, AbiKind.uint32)]
      addressLocal = some 2 := by simp [FirTalos.findFVar?, objectParam, valueParam, addressLocal]
  have hScr : FirTalos.findFVar? [(objectParam, AbiKind.object), (valueParam, AbiKind.usize),
      (addressLocal, AbiKind.uint32), (savedScratchLocal, AbiKind.uint32)]
      savedScratchLocal = some 3 := by simp [FirTalos.findFVar?, objectParam, valueParam, addressLocal, savedScratchLocal]
  rw [hB]
  simp [usizeSetProgram, rawAddressProgram, requireLiveCtorProgram,
    rawAddressPrefix, requireLiveConstructor, equalsConst, u32, hP, hL,
    FirTalos.instructions, FirTalos.instruction, hObj, hVal, hAddr, hScr,
    List.cons_append, List.nil_append, Bind.bind, Except.bind, pure, Except.pure]

/-- Running the emitted `setterFunction ordinal (.usizeSet index)` updates
the constructor USize slot in linear memory to match `Concrete.writeUSizeSlot`
(ZERO `Header.ExactWords` required!). -/
theorem usizeSet_runs {sm : Fir.Wasm.Module} {n : Wasm.Module}
    {ordinal index i : Nat} {f : Fir.Wasm.Function} {g : Wasm.Function}
    {s t : MemoryState} {b : Store Unit} {objBits valBits : UInt32} {tail : List Value}
    (emitted : setterFunction ordinal (.usizeSet index) = .ok f)
    (adapted : FirTalos.function sm f = .ok g)
    (notImport : n.imports[i]? = none)
    (found : n.funcs[i - n.imports.length]? = some g)
    (memRel : ResidentMemoryRel s b.mem)
    (hWrite : writeUSizeSlot s (Word32.ofUInt32 objBits) index valBits = .ok t) :
    TerminatesWith {} n i b (.i32 valBits :: .i32 objBits :: tail)
      (fun final values => values = tail ∧
        ∃ mem, final = { b with mem := mem } ∧ ResidentMemoryRel t mem ∧ SameTail b.mem mem) := by
  obtain ⟨hOffLt, hIdxLt, hP, hR, hL, _⟩ := usizeSetFunction_fields emitted
  obtain ⟨paramsEq, localsEq, resultsEq⟩ := FirTalos.Correctness.function_preserves_signature adapted
  have hBody : g.body =
      usizeSetProgram (UInt32.ofNat index)
        (UInt32.ofNat (headerBytes + objectSlotBytes * index)) ++
        FirTalos.functionTerminal sm f :=
    ResidentPrimitives.adaptedFunction_body_of_exact adapted (usizeSetFunction_body_adapted emitted)
  apply FirTalos.Correctness.terminatesWith_of_wp_body_at notImport found
  have hParams : g.params.length = 2 := by rw [paramsEq, hP]; rfl
  have hLocals : g.locals.map Wasm.ValueType.zero = [.i32 0, .i32 0] := by rw [localsEq, hL]; rfl
  have hResults : g.results.length = 0 := by rw [resultsEq, hR]; rfl
  unfold writeUSizeSlot writeUSizeField at hWrite
  cases hCtor : readConstructorHeader s (Word32.ofUInt32 objBits) with
  | error e => rw [hCtor] at hWrite; cases hWrite
  | ok hdr =>
      rw [hCtor] at hWrite
      simp only [Bind.bind, Except.bind] at hWrite
      by_cases hSlot : hdr.aux1.toNat ≤ index ∧ index < hdr.aux1.toNat + hdr.aux2.toNat
      · have hSub : index - hdr.aux1.toNat < hdr.aux2.toNat := by omega
        have hAddSub : hdr.aux1.toNat + (index - hdr.aux1.toNat) = index := by omega
        simp only [hSlot.1, hSlot.2, hSub, decide_true, Bool.and_self, ↓reduceIte,
          hAddSub] at hWrite
        cases hMemWr : s.memory.writeUInt32
            ((Word32.ofUInt32 objBits).value + headerBytes + target.semanticSlotBytes * index)
            valBits with
        | error e => rw [hMemWr] at hWrite; simp [liftMemory] at hWrite
        | ok resMem =>
            simp only [hMemWr, liftMemory, pure, Except.pure, Except.ok.injEq] at hWrite
            subst t
            obtain ⟨_, hLive, _⟩ := readConstructorHeader_facts hCtor
            have hPage := page_ge_four_of_readLiveHeader memRel hLive
            have hAux := liveHeaderAux_of_readLiveHeader memRel hLive
            have hBnd := liveHeaderBound_of_readLiveHeader hLive
            have hWordEq : UInt32.ofNat (Word32.ofUInt32 objBits).value = objBits := by
              simp [Word32.ofUInt32]
            rw [hWordEq] at hAux
            have hAddrEq : (Word32.ofUInt32 objBits).value + headerBytes +
                target.semanticSlotBytes * index =
                objBits.toNat + (headerBytes + objectSlotBytes * index) := by
              unfold Word32.ofUInt32 objectSlotBytes target
              simp [Nat.add_assoc]
            have hWrU32 : s.memory.writeUInt32
                (objBits.toNat + (headerBytes + objectSlotBytes * index)) valBits = .ok resMem := by
              rwa [hAddrEq] at hMemWr
            have hFieldIn : objBits.toNat + (headerBytes + objectSlotBytes * index) + 3 <
                s.memory.size := writeUInt32_inBounds hWrU32
            have hMemAfter := memRel.writeUInt32 hFieldIn hWrU32
            rw [UInt32.ofNat_add, UInt32.ofNat_toNat] at hMemAfter
            let mem' := b.mem.write32
              (objBits + UInt32.ofNat (headerBytes + objectSlotBytes * index)) valBits
            have hFinish : FirTalos.Correctness.FunctionBodyPost g
                (.i32 valBits :: .i32 objBits :: tail)
                (fun final values => values = tail ∧
                  ∃ mem, final = { b with mem := mem } ∧
                    ResidentMemoryRel { s with memory := resMem } mem ∧ SameTail b.mem mem)
                (.Return { b with mem := mem' } []) := by
              simp only [FirTalos.Correctness.FunctionBodyPost, hResults, Wasm.Function.numParams,
                hParams, List.take_zero, List.nil_append, List.drop_succ_cons, List.drop_zero]
              exact ⟨trivial, mem', rfl, hMemAfter, SameTail.write32 (inside_add memRel (UInt32.toNat_ofNat_of_lt' hOffLt)
                (by rw [← memRel.size_eq]; omega) (by decide))⟩
            rw [hBody]
            simp only [Wasm.Function.numParams, hParams, Wasm.Function.toLocals, hLocals,
              List.take_succ_cons, List.take_zero, List.reverse_cons, List.reverse_nil,
              List.nil_append, List.cons_append, usizeSetProgram, List.append_assoc]
            refine wp_rawAddressProgram_2 hPage ?_
            refine wp_requireLiveCtorProgram memRel hCtor (by rfl) rfl fun R hRet => ?_
            have hA1Off : (UInt32.ofNat headerAux1Offset).toNat = 20 := rfl
            have hA2Off : (UInt32.ofNat headerAux2Offset).toNat = 24 := rfl
            have hOffNat : (UInt32.ofNat (headerBytes + objectSlotBytes * index)).toNat =
                headerBytes + objectSlotBytes * index := UInt32.toNat_ofNat_of_lt' hOffLt
            have hBitsBnd : objBits.toNat + headerBytes ≤ b.mem.pages * wasmPageBytes := by
              rw [← memRel.size_eq]; simpa [Word32.ofUInt32] using hBnd
            have hFieldBnd : objBits.toNat + (headerBytes + objectSlotBytes * index) + 4 ≤
                b.mem.pages * wasmPageBytes := by
              rw [← memRel.size_eq]; omega
            simp only [Wasm.wp_localGet_cons, Wasm.Locals.get,
              List.length_cons, List.length_nil, Nat.zero_add, Nat.reduceAdd, Nat.reduceLT,
              Nat.sub_self, ↓reduceIte, List.getElem?_cons_zero, Wasm.wp_load32_cons]
            rw [ite_eq_right (by rw [hA1Off]; unfold headerBytes wasmPageBytes at hBitsBnd; omega),
              hAux.1]
            simp only [Wasm.wp_const_cons, Wasm.wp_leU_cons]
            have hLeU : hdr.aux1 ≤ UInt32.ofNat index := by
              rw [UInt32.le_iff_toNat_le, UInt32.toNat_ofNat_of_lt' hIdxLt]
              exact hSlot.1
            apply Wasm.wp_iff_cons rfl
            rw [ite_eq_left hLeU, ite_eq_left (by decide)]
            simp only [Wasm.wp_const_cons, Wasm.wp_localGet_cons, Wasm.Locals.get,
              List.length_cons, List.length_nil, Nat.zero_add, Nat.reduceAdd, Nat.reduceLT,
              Nat.sub_self, ↓reduceIte, List.getElem?_cons_zero, Wasm.wp_load32_cons]
            rw [ite_eq_right (by rw [hA1Off]; unfold headerBytes wasmPageBytes at hBitsBnd; omega),
              hAux.1]
            simp only [Wasm.wp_sub_cons, Wasm.wp_localGet_cons, Wasm.Locals.get,
              List.length_cons, List.length_nil, Nat.zero_add, Nat.reduceAdd, Nat.reduceLT,
              Nat.sub_self, ↓reduceIte, List.getElem?_cons_zero, Wasm.wp_load32_cons]
            rw [ite_eq_right (by rw [hA2Off]; unfold headerBytes wasmPageBytes at hBitsBnd; omega),
              hAux.2.1]
            simp only [Wasm.wp_ltU_cons]
            have hDiffLt : UInt32.ofNat index - hdr.aux1 < hdr.aux2 := by
              rw [UInt32.lt_iff_toNat_lt, UInt32.toNat_sub_of_le _ _ hLeU,
                UInt32.toNat_ofNat_of_lt' hIdxLt]
              exact hSub
            apply Wasm.wp_iff_cons rfl
            rw [ite_eq_left hDiffLt, ite_eq_left (by decide)]
            simp only [Wasm.wp_localGet_cons, Wasm.Locals.get, List.length_cons,
              List.length_nil, Nat.zero_add, Nat.reduceAdd, Nat.reduceLT,
              Nat.sub_self, ↓reduceIte, List.getElem?_cons_zero, List.getElem?_cons_succ,
              Wasm.wp_store32_cons]
            rw [ite_eq_right (by rw [hOffNat]; unfold wasmPageBytes at hFieldBnd; omega),
              Wasm.wp_nil]
            simp only [Wasm.wp_nil, List.take_zero, List.drop_zero, List.nil_append]
            rw [Wasm.wp_ret_cons]
            exact hRet _ _ hFinish
      · have hF : (decide (hdr.aux1.toNat ≤ index) && decide (index < hdr.aux1.toNat + hdr.aux2.toNat)) = false := by
          by_cases h1 : hdr.aux1.toNat ≤ index
          · by_cases h2 : index < hdr.aux1.toNat + hdr.aux2.toNat
            · exact False.elim (hSlot ⟨h1, h2⟩)
            · simp [h1, h2]
          · simp [h1]
        simp [hF, throw, throwThe, MonadExceptOf.throw] at hWrite

/-- `Linking.Operation` wrapper for `.usizeSet index` (`ResidentMutation.setterFunction`),
requiring ZERO `Header.ExactWords`. -/
theorem operation_usizeSet {V : Type} {m n : Wasm.Module} {env : HostEnv Host}
    {R : Store Host → Store Unit → Prop}
    {view : Store Unit → V} {full : Store Unit → Prop} {ends : Store Host → Prop}
    {z : Shape} {k i ordinal index : Nat} {imp : ImportDecl}
    {sm : Fir.Wasm.Module} {f : Fir.Wasm.Function} {g : Wasm.Function}
    (memory : ∀ {a b}, R a b → ResidentMemoryRel a.host.runtime.heap b.mem)
    (keep : ∀ {a b o v t mem}, R a b → writeUSizeSlot a.host.runtime.heap o index v = .ok t →
      ResidentMemoryRel t mem → SameTail b.mem mem → R (replaceHeap a t) { b with mem := mem })
    (fault : ReadFault R ends (usizeSetFn index))
    (closed : n.imports = []) (emitted : Emitted n)
    (function : setterFunction ordinal (.usizeSet index) = .ok f)
    (adapted : FirTalos.function sm f = .ok g)
    (found : n.funcs[i]? = some g)
    (imported : m.imports[k]? = some imp)
    (host : env.funcs[k]? = some (usizeSetFn index)) :
    Operation m n env R view full ends z k [.call i] := by
  refine operation_helper closed emitted found imported host ?_
    (fun rel trap ended => absurd ended (fault rel trap))
  intro a a' b args vs tail rel ran
  refine .inl ?_
  change usizeSetStep index a args = _ at ran
  unfold usizeSetStep at ran
  dsimp only at ran
  split at ran
  · next objBits valBits =>
      simp only [clearFailure] at ran
      split at ran
      · next t hWr =>
          cases ran
          have hRuns := usizeSet_runs (n := n) (f := f) (g := g) (i := i) (tail := tail)
            function adapted (by rw [closed]; rfl) (by rw [closed]; exact found)
            (memory rel) hWr
          obtain ⟨N, hRuns⟩ := hRuns
          refine ⟨N, fun fuel hle => ?_⟩
          obtain ⟨out, st, hRun, hOut, mem', rfl, hRel', hTail⟩ := hRuns fuel hle
          refine ⟨out, _, hRun, ?_, ?_⟩
          · simp [hOut]
          · simpa [replaceHeap, clearFailure] using keep rel hWr hRel' hTail
      · cases ran
  all_goals cases ran

end FirTalos.Linking
