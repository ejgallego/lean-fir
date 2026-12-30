import Fir.Compiler.ArrayWrites
import Fir.Compiler.ReleasedHost
import Fir.Wasm.Concrete.SpecHeapArray
import Fir.Wasm.Concrete.ArrayMutationCorrectness

set_option autoImplicit false

/-!
# The released-block-aware Wasm32 host for array writes and allocations

This module defines `arrayWriteHostIn` (all 7 clean `Array` write/alloc
primitives: `Array.mkEmpty`, `Array.emptyWithCapacity`, `Array.push`,
`Array.pop`, `Array.uset`, `Array.set`, `Array.swap`) and `arrayAllocHostIn` /
`arrayAllocHost` (the two all-lent allocation primitives), using `allocateIn`
over `s.released` and matching `ResidentArray`'s exact allocation bytes,
capacity-doubling growth (`2 * (size + 1)` on `push`), shared-array copy
semantics (including shared empty `pop` and shared same-index `swap`), and
marked OOM on overflow or heap exhaustion.

Main results (all unconditional — zero extra premises beyond `OracleRel` /
`Frugal` / `Serves`):
- `arrayWriteHostIn_related`: exact agreement with `arrayWriteMeaning` on
  `MemRel true`, with `am.Extends am'`, cursor monotonicity, and exact
  exhaustion / allocation cost bounds matching `requestBytes h q`.
- `arrayWriteHostIn_oracleRel`: `OracleRel m (MemRel true tables) arrayWriteMeaning (arrayWriteHostIn tables.descriptors m)`.
- `arrayWriteHostIn_frugal`: `Frugal m (MemRel true tables) arrayWriteMeaning (arrayWriteHostIn tables.descriptors m)`.
- `arrayAllocHostIn_related`, `arrayAllocHostIn_oracleRel`,
  `arrayAllocHostIn_frugal`, and `arrayAlloc_serves : Serves arrayAllocPrimitives arrayAllocHost`.
- `exclusiveSet_write_release_comm`: proves that on acyclic heaps (`l` not
  reachable from the displaced element `xs[idx]`), releasing `xs[idx]` before
  writing `val` (the emitted Wasm order in `ResidentArray`) yields the exact
  same `MemoryState` and `ReleasedBlockIndex` as writing first then releasing.
-/

namespace Fir.Compiler.Primitives

open Lean Fir.LeanIR Fir.LeanIR.Spec Fir.Compiler Fir.Compiler.Contract
open Fir.Wasm.Concrete hiding ObjectKind
open Fir.Wasm.Concrete.SpecHeap

variable {tables : ClosureTables} {s t : MemoryState} {am am' : AddrMap} {h h' : Heap .bits32}
  {a : Word32} {blocks rest : ReleasedBlockIndex}

/-! ## 1. Reading array headers and slots in memory -/

/-- Read `(logicalSize, isExclusive)` from a live resident array header. -/
def arrayWriteInfo (s : MemoryState) (a : Word32) : Option (Nat × Bool) :=
  match s.readLiveHeader a with
  | .error _ => none
  | .ok hdr =>
    match hdr.kind with
    | .opaque => some (hdr.aux1.toNat, !hdr.persistent && !hdr.isFrozen && hdr.refCount == 1)
    | _ => none

/-- Read `(logicalSize, physicalCapacity)` from a live resident array header. -/
def arrayHeaderSizes (s : MemoryState) (a : Word32) : Option (Nat × Nat) :=
  match s.readLiveHeader a with
  | .error _ => none
  | .ok hdr =>
    match hdr.kind with
    | .opaque => some (hdr.aux1.toNat, hdr.aux2.toNat)
    | _ => none

/-- Read the `n` initialized element words `[0, n)` of a resident array. -/
def readArrayWordsAux (s : MemoryState) (a : Word32) : Nat → Nat → Array Word32 → Option (Array Word32)
  | 0, _, acc => some acc
  | k + 1, i, acc =>
    match (s.memory.readWord32 (a.value + headerBytes + Fir.Wasm.Concrete.target.semanticSlotBytes * i)).toOption with
    | none => none
    | some w => readArrayWordsAux s a k (i + 1) (acc.push w)

def readArrayWords (s : MemoryState) (a : Word32) (n : Nat) : Option (Array Word32) :=
  readArrayWordsAux s a n 0 #[]

private theorem readArrayWordsAux_spec (s : MemoryState) (a : Word32) :
    ∀ (k i : Nat) (acc : Array Word32) (f : Nat → Word32),
      (∀ j, j < k → s.memory.readWord32
          (a.value + headerBytes + Fir.Wasm.Concrete.target.semanticSlotBytes * (i + j)) = .ok (f j)) →
      ∃ out, readArrayWordsAux s a k i acc = some out ∧
        out.size = acc.size + k ∧
        (∀ j, j < acc.size → out[j]? = acc[j]?) ∧
        (∀ j, j < k → out[acc.size + j]? = some (f j))
  | 0, _, acc, _, _ => ⟨acc, rfl, by simp, fun _ _ => rfl, fun _ h => by cases h⟩
  | k + 1, i, acc, f, reads => by
    have r0 := reads 0 (Nat.zero_lt_succ k)
    simp only [Nat.add_zero] at r0
    obtain ⟨out, hRec, hSz, hOld, hNew⟩ := readArrayWordsAux_spec s a k (i + 1) (acc.push (f 0))
      (fun j => f (j + 1)) (fun j hj => by
        have := reads (j + 1) (Nat.succ_lt_succ hj)
        simpa [Nat.add_assoc, Nat.add_comm 1 j] using this)
    refine ⟨out, ?_, by simp only [hSz, Array.size_push]; omega, fun j hj => ?_, fun j hj => ?_⟩
    · simp only [readArrayWordsAux, r0, Except.toOption]
      exact hRec
    · rw [hOld j (by simp; omega), Array.getElem?_push_lt hj, Array.getElem?_eq_getElem hj]
    · cases j with
      | zero =>
        rw [Nat.add_zero, hOld acc.size (by simp), Array.getElem?_push_size]
      | succ j =>
        have hEq : acc.size + (j + 1) = (acc.push (f 0)).size + j := by simp; omega
        rw [hEq]
        exact hNew j (Nat.lt_of_succ_lt_succ hj)

/-- `hostWriteReader` mirrors `sourceWriteReader` on concrete memory values. -/
def hostWriteReader (s : MemoryState) : WriteReader ConcreteValue where
  noHeap p c := match paramType p, c with
    | .scalar _, _ => true
    | _, .word32 a => a.classify != .heap
    | _, _ => true
  array p c := match paramType p, c with
    | .scalar _, _ => none
    | _, .word32 a => arrayWriteInfo s a
    | _, _ => none
  nat p c := (decode s (paramType p) c).bind natContent
  usize p c := (decode s (paramType p) c).bind usizeContent
  isWord p _ := match paramType p with
    | .scalar _ => false
    | _ => true

theorem arrayWriteInfo_eq (rel : HeapRel tables h s am) {l : Location} {a : Word32}
    {c : HeapCell .bits32} (map : am l = some a) (cell : h[l]? = some c) (live : c.live = true) :
    arrayWriteInfo s a = (arrayCellAt h (.object (.heap l))).map fun (_, c, xs) => (xs.size, c.exclusive) := by
  obtain ⟨hdr, read, _, ⟨pers, froz, rc⟩, obj⟩ := rel.at_live cell live map
  unfold arrayWriteInfo arrayCellAt
  rw [read, cell]
  simp only [live]
  cases ho : c.object with
  | array xs =>
    simp only [ObjectRel, ho] at obj
    obtain ⟨kind, _, size, _, _, _, _⟩ := obj
    simp only [kind, size, Option.map_some, Option.some.injEq, Prod.mk.injEq, true_and]
    simp only [HeapCell.exclusive, live, Bool.true_and, ← pers, ← froz]
    by_cases hp : hdr.persistent = true
    · simp [hp]
    · by_cases hf : hdr.isFrozen = true
      · simp [hf]
      · have hpF : hdr.persistent = false := Bool.eq_false_iff.mpr hp
        have hfF : hdr.isFrozen = false := Bool.eq_false_iff.mpr hf
        have cpF : c.persistent = false := pers.symm.trans hpF
        have cfF : c.frozen = false := froz.symm.trans hfF
        simp only [hpF, hfF, Bool.not_false, Bool.true_and]
        rcases rc with ⟨p, _⟩ | ⟨_, f⟩ | ⟨_, _, _, _, eq⟩
        · rw [cpF] at p; cases p
        · rw [cfF] at f; cases f
        · apply Bool.eq_iff_iff.mpr
          simp only [beq_iff_eq]
          constructor
          · intro h1; rw [← eq, h1]; rfl
          · intro h1
            have : hdr.refCount.toNat = 1 := eq.trans h1
            exact UInt32.toNat_inj.mp (by simpa using this)
  | ctor x =>
    simp only [ObjectRel, ho] at obj
    obtain ⟨hdr', read', kind, _⟩ := obj.header
    cases read.symm.trans read'
    simp [kind]
  | «opaque» =>
    simp only [ObjectRel, ho] at obj
  | _ =>
    simp only [ObjectRel, ho] at obj
    simp [obj.1]

theorem hostWrite_agree (rel : HeapRel tables h s am) :
    WriteAgree (Typed h am) (LiveRel h am) (hostWriteReader s) (sourceWriteReader h) where
  noHeap {p c v} typed := by
    obtain ⟨val, _, w, ok⟩ := typed
    simp only [hostWriteReader, sourceWriteReader]
    generalize paramType p = t at ok
    cases t with
    | scalar _ =>
      obtain ⟨x, rfl, _⟩ := checked_scalar ok
      rfl
    | _ =>
      have word := checked_word (by intro u e; cases e) ok
      cases val with
      | erased => simp [Word32.classify_zero, Value.loc?]; rfl
      | tagged n fit => simp [classify_encodeImmediate_bits32, Value.loc?]; rfl
      | heap l a _ heap => simp [heap, Value.loc?]; rfl
      | _ => exact absurd rfl (word _)
  array {p c v} typed := by
    obtain ⟨val, alive, w, ok⟩ := typed
    simp only [hostWriteReader, sourceWriteReader]
    generalize paramType p = t at ok
    cases t with
    | scalar _ =>
      obtain ⟨x, rfl, _⟩ := checked_scalar ok
      rfl
    | _ =>
      have word := checked_word (by intro u e; cases e) ok
      cases val with
      | heap l a map _ =>
        have root : Reachable h #[.object (.heap l)] l := .root (Array.mem_singleton.mpr rfl) rfl
        obtain ⟨d, cell, live⟩ := alive l root
        exact arrayWriteInfo_eq rel map cell live
      | tagged n fit =>
        simp [arrayWriteInfo, arrayCellAt, MemoryState.readLiveHeader,
          classify_encodeImmediate_bits32, Bind.bind, Except.bind, throw, throwThe, MonadExceptOf.throw]
      | erased =>
        simp [arrayWriteInfo, arrayCellAt, MemoryState.readLiveHeader,
          Word32.classify_zero, Bind.bind, Except.bind, throw, throwThe, MonadExceptOf.throw]
      | _ => exact absurd rfl (word _)
  nat {p c v} typed := by
    obtain ⟨val, alive, w, ok⟩ := typed
    simp only [hostWriteReader, sourceWriteReader,
      (decode_eq rel (LiveArgs.value alive (Array.mem_singleton.mpr rfl)) val ok).1]
  usize {p c v} typed := by
    obtain ⟨val, alive, w, ok⟩ := typed
    simp only [hostWriteReader, sourceWriteReader,
      (decode_eq rel (LiveArgs.value alive (Array.mem_singleton.mpr rfl)) val ok).1]
  isWord {p c v} typed := by
    obtain ⟨val, _, w, ok⟩ := typed
    simp only [hostWriteReader, sourceWriteReader]
    generalize paramType p = t at ok
    cases t with
    | scalar _ => obtain ⟨x, rfl, _⟩ := checked_scalar ok; rfl
    | _ =>
      have word := checked_word (by intro u e; cases e) ok
      cases v with
      | scalar x => exact absurd rfl (word x)
      | erased => rfl
      | object r => cases r <;> rfl
  same typed := ⟨typed.1, LiveArgs.value typed.2.1 (Array.mem_singleton.mpr rfl)⟩

theorem readArrayWords_of_rel (rel : HeapRel tables h s am) {l : Location} {c : HeapCell .bits32}
    {xs : Array (Value .bits32)} (cell : h[l]? = some c) (live : c.live = true)
    (obj : c.object = .array xs) (map : am l = some a) :
    ∃ words hdr, s.readLiveHeader a = .ok hdr ∧
      hdr.kind = .opaque ∧ hdr.aux0 = residentArrayMarker ∧ hdr.aux3 = 0 ∧
      hdr.aux1.toNat = xs.size ∧ xs.size ≤ hdr.aux2.toNat ∧
      hdr.allocationBytes.toNat = residentArrayAllocationBytes hdr.aux2.toNat ∧
      a.value + hdr.allocationBytes.toNat ≤ s.heapCursor ∧
      readArrayWords s a xs.size = some words ∧
      words.size = xs.size ∧
      (∀ (i : Nat) (x : Value .bits32), xs[i]? = some x →
        ∃ w, words[i]? = some w ∧ SpecObjectRel am w x) ∧
      (∀ (i : Nat) (x : Value .bits32), xs[i]? = some x →
        ∃ w, s.memory.readWord32 (a.value + headerBytes + Fir.Wasm.Concrete.target.semanticSlotBytes * i) = .ok w ∧
          SpecObjectRel am w x) := by
  obtain ⟨hdr, read, limit, _, body⟩ := rel.at_live cell live map
  simp only [ObjectRel, obj] at body
  obtain ⟨kind, marker, sz, capLe, res0, allocB, elems⟩ := body
  let f : Nat → Word32 := fun i =>
    if hlt : i < xs.size then
      (elems i xs[i] (Array.getElem?_eq_getElem hlt)).choose
    else Word32.zero
  have reads : ∀ j, j < xs.size →
      s.memory.readWord32 (a.value + headerBytes + Fir.Wasm.Concrete.target.semanticSlotBytes * (0 + j)) = .ok (f j) := by
    intro j hj
    simp only [Nat.zero_add, f, hj, ↓reduceDIte]
    exact (elems j xs[j] (Array.getElem?_eq_getElem hj)).choose_spec.1
  obtain ⟨words, hRd, hSz, _, hAt⟩ := readArrayWordsAux_spec s a xs.size 0 #[] f reads
  refine ⟨words, hdr, read, kind, marker, res0, sz, capLe, allocB, limit, hRd, by simpa using hSz, ?_, elems⟩
  intro i x hx
  have hlt := (Array.getElem?_eq_some_iff.mp hx).1
  rw [Array.getElem?_eq_getElem hlt] at hx
  cases hx
  refine ⟨f i, by simpa using hAt i hlt, ?_⟩
  simp only [f, hlt, ↓reduceDIte]
  exact (elems i xs[i] (Array.getElem?_eq_getElem hlt)).choose_spec.2

private theorem readResidentArrayHeader_of_facts {hdr : Header}
    (hc : a.classify = .heap) (read : s.readLiveHeader a = .ok hdr)
    (kind : hdr.kind = .opaque) (mark : hdr.aux0 = residentArrayMarker)
    (res0 : hdr.aux3 = 0) (capLe : hdr.aux1.toNat ≤ hdr.aux2.toNat)
    (allocB : hdr.allocationBytes.toNat = residentArrayAllocationBytes hdr.aux2.toNat) :
    readResidentArrayHeader s a = .ok hdr := by
  unfold readResidentArrayHeader
  simp [hc, read, kind, mark, res0, capLe, allocB, liftMemory, Bind.bind, Except.bind, pure, Except.pure]
  rfl

private theorem specObjectRel_unique {w₁ w₂ : Word32} {u : Value .bits32}
    (h1 : SpecObjectRel am w₁ u) (h2 : SpecObjectRel am w₂ u) : w₁ = w₂ := by
  cases h1 with
  | erased => cases h2; rfl
  | tagged => cases h2; rfl
  | heap l a m1 _ =>
    cases h2 with
    | heap _ _ m2 _ => exact Option.some.inj (m1.symm.trans m2)

private theorem readByte_of_writeUInt32s_eq :
    ∀ (vs : List UInt32) (mem1 mem2 res1 res2 : LinearMemory) (addr p : Nat),
      addr + 4 * vs.length ≤ mem1.size → addr + 4 * vs.length ≤ mem2.size →
      LinearMemory.writeUInt32s mem1 addr vs = .ok res1 →
      LinearMemory.writeUInt32s mem2 addr vs = .ok res2 →
      addr ≤ p → p < addr + 4 * vs.length →
      res1.readByte p = res2.readByte p
  | [], _, _, _, _, addr, p, _, _, _, _, lo, hi => by simp at hi; omega
  | v :: rest, mem1, mem2, res1, res2, addr, p, b1, b2, w1, w2, lo, hi => by
    simp only [List.length_cons] at b1 b2 hi
    have hIn1 : addr + 3 < mem1.size := by omega
    have hIn2 : addr + 3 < mem2.size := by omega
    obtain ⟨m1, wm1, sz1, r10, r11, r12, r13, _⟩ := LinearMemory.writeUInt32_spec mem1 addr v hIn1
    obtain ⟨m2, wm2, sz2, r20, r21, r22, r23, _⟩ := LinearMemory.writeUInt32_spec mem2 addr v hIn2
    unfold LinearMemory.writeUInt32s at w1 w2
    rw [wm1] at w1; rw [wm2] at w2
    have w1' : LinearMemory.writeUInt32s m1 (addr + 4) rest = .ok res1 := w1
    have w2' : LinearMemory.writeUInt32s m2 (addr + 4) rest = .ok res2 := w2
    by_cases h4 : p < addr + 4
    · obtain ⟨r1', wr1', post1⟩ := LinearMemory.writeUInt32s_spec m1 (addr + 4) rest (by omega)
      obtain ⟨r2', wr2', post2⟩ := LinearMemory.writeUInt32s_spec m2 (addr + 4) rest (by omega)
      cases wr1'.symm.trans w1'; cases wr2'.symm.trans w2'
      rw [post1.byteFrame p (.inl h4), post2.byteFrame p (.inl h4)]
      have hCase : p = addr ∨ p = addr + 1 ∨ p = addr + 2 ∨ p = addr + 3 := by omega
      rcases hCase with rfl | rfl | rfl | rfl
      · exact r10.trans r20.symm
      · exact r11.trans r21.symm
      · exact r12.trans r22.symm
      · exact r13.trans r23.symm
    · exact readByte_of_writeUInt32s_eq rest m1 m2 res1 res2 (addr + 4) p (by omega) (by omega) w1' w2'
        (by omega) (by omega)

private theorem Header.readByte_of_write_eq_both (mem1 mem2 res1 res2 : LinearMemory)
    (addr : Word32) (hdr : Header) (p : Nat)
    (b1 : addr.value + headerBytes ≤ mem1.size) (b2 : addr.value + headerBytes ≤ mem2.size)
    (w1 : hdr.write mem1 addr = .ok res1) (w2 : hdr.write mem2 addr = .ok res2)
    (lo : addr.value ≤ p) (hi : p < addr.value + headerBytes) :
    res1.readByte p = res2.readByte p :=
  readByte_of_writeUInt32s_eq hdr.words mem1 mem2 res1 res2 addr.value p
    (by simpa [Header.words, headerBytes] using b1)
    (by simpa [Header.words, headerBytes] using b2)
    w1 w2 lo (by simpa [Header.words, headerBytes] using hi)

private theorem array_toList_setIfInBounds {α : Type _} (xs : Array α) (i : Nat) (v : α) (hi : i < xs.size) :
    (xs.setIfInBounds i v).toList = xs.toList.set i v := by
  apply List.ext_getElem?
  intro j
  simp only [Array.getElem?_toList]
  by_cases eq : i = j
  · subst eq
    rw [List.getElem?_set_self (by simpa using hi)]
    simp [hi]
  · rw [Array.getElem?_setIfInBounds_ne (h := eq), List.getElem?_set_ne eq, Array.getElem?_toList]

/-! ## 2. `Fresh` for `allocateResidentArray`, `incrementMany`, `consumeSharedHost` -/

theorem allocateResidentArray_enough (rel : HeapRel tables h s am) {words : Array Word32} {capacity : Nat}
    (fits : words.size ≤ capacity)
    (room : residentArrayAllocationBytes capacity ≤ wordModulus - s.heapCursor) :
    ∃ t a, allocateResidentArray s words capacity = .ok (t, a) := by
  have cost : residentArrayAllocationBytes capacity =
      align8 (headerBytes + Fir.Wasm.Concrete.target.semanticSlotBytes * capacity) := rfl
  have ge := align8_ge (headerBytes + Fir.Wasm.Concrete.target.semanticSlotBytes * capacity)
  have hPos := rel.cursorPos
  have hMod : wordModulus = 4294967296 := rfl
  have hU32 : UInt32.size = 4294967296 := rfl
  have hGe32 : 32 + 4 * capacity ≤ residentArrayAllocationBytes capacity := by
    rw [cost]; simpa [headerBytes, Fir.Wasm.Concrete.target] using ge
  have capLt : capacity < UInt32.size := by omega
  have szLt : words.size < UInt32.size := Nat.lt_of_le_of_lt fits capLt
  have budget : s.AddressSpaceBudget (residentArrayAllocationBytes capacity) := ⟨hPos, by omega⟩
  obtain ⟨mid, a, alloc⟩ := s.allocateObject_eq_ok_of_capacity .opaque
    (Fir.Wasm.Concrete.target.semanticSlotBytes * capacity) false residentArrayMarker
    (UInt32.ofNat words.size) (UInt32.ofNat capacity) 0 rel.frontier.cursorAligned
    (budget.allocationCapacity (by rw [cost, align8_align8]; exact Nat.le_refl _))
  have extent := MemoryState.allocateObject_extent alloc
  have inside := (rel.frontier.allocateObject alloc).cursorInBounds
  have endLe : objectFieldAddress a.value words.toList.length ≤ mid.memory.size := by
    simp only [objectFieldAddress, Array.length_toList, Fir.Wasm.Concrete.target] at ge extent ⊢
    omega
  obtain ⟨memory, write, _⟩ := writeObjectFields_spec mid.memory a.value 0 words.toList (by simpa using endLe)
  refine ⟨{ mid with memory }, a, ?_⟩
  unfold allocateResidentArray uint32Field
  simp only [fits, szLt, capLt, ↓reduceIte, alloc, liftMemory, Bind.bind, Except.bind,
    pure, Except.pure, write]

/-- `Fresh` for allocating any resident array of given capacity via `allocateResidentArray`. -/
theorem array_fresh (tables : ClosureTables) (am : AddrMap) (size : Nat)
    {words : Array Word32} {xs : Array (Value .bits32)} {capacity : Nat}
    (count : words.size = xs.size) (fits : xs.size ≤ capacity)
    (each : ∀ (i : Nat) (x : Value .bits32), xs[i]? = some x →
      ∃ w, words[i]? = some w ∧ SpecObjectRel am w x) :
    Fresh tables am size (residentArrayAllocationBytes capacity) (.array xs)
      (allocateResidentArray · words capacity) where
  known v mem := by
    obtain ⟨i, at_⟩ := Array.getElem?_of_mem mem
    obtain ⟨w, _, val⟩ := each i v at_
    exact ⟨w, val⟩
  made {h₀ s₀ t₀ a₀} rel at_ ok := by
    obtain ⟨_, next, _⟩ := rel.alloc_array count each ok
    obtain ⟨fitsW, small, large⟩ := allocateResidentArray_bounds ok
    obtain ⟨mid, alloc, write, _⟩ := allocateResidentArray_decompose s₀ t₀ words capacity a₀ fitsW small large ok
    have growth := allocateResidentArray_prefixExtension s₀ t₀ words capacity a₀ rel.frontier fitsW small large ok
    have fresh := rel.frontier.allocateObject_address alloc
    have spent := rel.array_spent ok
    have allocs : Allocates tables s₀ t₀ (am.extend size a₀) a₀ (residentArrayAllocationBytes capacity) (.array xs) := by
      rw [← at_]
      exact .of_rel next growth (Nat.le_of_eq fresh.symm) spent
    refine ⟨allocs, fun hdr read => ?_⟩
    have dead : HeapRel tables (allDead h₀) s₀ am := {
      frontier := rel.frontier
      cursorPos := rel.cursorPos
      domainBound := fun l w map => by simpa [allDead] using rel.domainBound l w map
      live := fun l c cell live => by
        simp only [allDead, Array.getElem?_map, Option.map_eq_some_iff] at cell
        obtain ⟨_, _, rfl⟩ := cell
        cases live
      disjoint := fun l₁ l₂ c₁ c₂ _ _ _ _ _ cell live => by
        simp only [allDead, Array.getElem?_map, Option.map_eq_some_iff] at cell
        obtain ⟨_, _, rfl⟩ := cell
        cases live }
    have start : CanonicalFrom 0 (allDead h₀) s₀ am := ⟨Nat.zero_le _, fun l c a hdr cell live => by
      simp only [allDead, Array.getElem?_map, Option.map_eq_some_iff] at cell
      obtain ⟨_, _, rfl⟩ := cell
      cases live⟩
    have ⟨ext', _, val'⟩ := dead.alloc_array count each ok
    have canon := start.alloc_array dead ok ext' val'
    have here := canon.header (allDead h₀).size { object := .array xs } a₀ hdr (by simp [Spec.alloc]) rfl
      (am.extend_self _ _) read
    exact ⟨here.2.1, here.2.2, trivial⟩
  enough rel room := by
    obtain ⟨t, a, ok⟩ := allocateResidentArray_enough rel (by rw [count]; exact fits) room
    exact ⟨_, ok⟩

/-- Increment the refcount of each word in a list (checked, `amount = 1`). -/
def incrementMany (s : MemoryState) : List Word32 → Except ConcreteError MemoryState
  | [] => .ok s
  | w :: ws => do
    let s₁ ← incrementReference s w 1 true
    incrementMany s₁ ws

theorem memRel_incrementMany (rel : MemRel true tables h s am) :
    ∀ {ws : List Word32} {vs : List (Value .bits32)} {h' : Heap .bits32},
      ws.length = vs.length →
      (∀ (i : Nat) w v, ws[i]? = some w → vs[i]? = some v → SpecObjectRel am w v) →
      retainsList h vs = .ok h' →
      ∃ t, incrementMany s ws = .ok t ∧ t.heapCursor = s.heapCursor ∧ t.released = s.released ∧
        MemRel true tables h' t am ∧ heapBytes h' = heapBytes h := by
  intro ws
  induction ws generalizing h s with
  | nil =>
    intro vs h' len _ run
    cases vs with
    | nil => cases run; exact ⟨s, rfl, rfl, rfl, rel, rfl⟩
    | cons => simp at len
  | cons w ws ih =>
    intro vs h' len each run
    cases vs with
    | nil => simp at len
    | cons v vs =>
      simp only [retainsList, bind, Except.bind] at run
      cases step : retains h v with
      | error => rw [step] at run; cases run
      | ok h₁ =>
        rw [step] at run
        obtain ⟨s₁, inc, cur1, next1, free1⟩ :=
          rel.1.inc_value_with (Free.stable (blocks := s.released)) rel.2 (each 0 w v rfl rfl) step
        have relEq1 : s₁.released = s.released := Keeps.incrementReference _ inc
        have mem1 : MemRel true tables h₁ s₁ am := ⟨next1, relEq1 ▸ free1⟩
        obtain ⟨t, rest, cur2, relEq2, mem2, bytes2⟩ :=
          ih mem1 (Nat.succ.inj len) (fun i u x hu hx => each (i + 1) u x hu hx) run
        refine ⟨t, by simp [incrementMany, inc, rest, Bind.bind, Except.bind], cur2.trans cur1, relEq2.trans relEq1, mem2, ?_⟩
        rw [bytes2]
        exact heapBytes_objects (retains_size step) fun i c hc => by
          obtain ⟨d, hd, _, hobj, _⟩ := retainsPreserveCell step hc
          exact ⟨d, hd, hobj⟩

/-- Decrement a live shared object header in place without releasing children.
Matches `consumeSharedCell` in `ArrayWrites.lean`. -/
def consumeSharedHost (s : MemoryState) (a : Word32) : MemoryState :=
  match s.readLiveHeader a with
  | .error _ => s
  | .ok hdr =>
    if hdr.persistent || hdr.isFrozen || hdr.refCount.toNat ≤ 1 then s
    else
      match writeLiveHeader s a { hdr with refCount := UInt32.ofNat (hdr.refCount.toNat - 1) } with
      | .ok t => t
      | .error _ => s

theorem memRel_consumeSharedHost (rel : MemRel true tables h s am)
    {l : Location} {c : HeapCell .bits32} (cell : h[l]? = some c) (live : c.live = true)
    (map : am l = some a) (shared : c.exclusive = false) :
    let t := consumeSharedHost s a
    let h' := consumeSharedCell h l
    t.heapCursor = s.heapCursor ∧ t.released = s.released ∧
      MemRel true tables h' t am ∧ heapBytes h' = heapBytes h := by
  intro t h'
  obtain ⟨hdr, read, _, ⟨pers, froz, rc⟩, _⟩ := rel.1.at_live cell live map
  have hShared : c.persistent = true ∨ c.frozen = true ∨ 1 < c.rc := by
    simp only [HeapCell.exclusive, live, Bool.true_and, Bool.and_eq_false_iff, Bool.not_eq_false',
      beq_eq_false_iff_ne] at shared
    rcases rc with ⟨p, _⟩ | ⟨_, f⟩ | ⟨_, _, pos, _, _⟩
    · exact .inl p
    · exact .inr (.inl f)
    · rcases shared with (p | f) | ne1
      · exact .inl p
      · exact .inr (.inl f)
      · exact .inr (.inr (by omega))
  by_cases pf : c.persistent || c.frozen
  · have hpfH : hdr.persistent || hdr.isFrozen := by rw [pers, froz]; exact pf
    have ht : t = s := by simp [t, consumeSharedHost, read, hpfH]
    have hh : h' = h := by
      rcases Bool.or_eq_true_iff.mp pf with p | f
      · simp [h', consumeSharedCell, cell, p]
      · simp [h', consumeSharedCell, cell, f]
    rw [ht, hh]
    exact ⟨rfl, rfl, rel, rfl⟩
  · have hpfC := Bool.or_eq_false_iff.mp (Bool.eq_false_iff.mpr pf)
    have hpH : hdr.persistent = false := pers.trans hpfC.1
    have hfH : hdr.isFrozen = false := froz.trans hpfC.2
    have hBig : 1 < c.rc := by
      rcases hShared with p | f | b
      · rw [hpfC.1] at p; cases p
      · rw [hpfC.2] at f; cases f
      · exact b
    rcases rc with ⟨p, _⟩ | ⟨_, f⟩ | ⟨_, _, pos, fits, eqRc⟩
    · rw [hpfC.1] at p; cases p
    · rw [hpfC.2] at f; cases f
    · have notLe : ¬ hdr.refCount.toNat ≤ 1 := by omega
      have decPos : 1 ≤ c.rc - 1 := by omega
      have decFit : c.rc - 1 ≤ stickyRefCountThreshold := by omega
      have decExact : (UInt32.ofNat (hdr.refCount.toNat - 1)).toNat = c.rc - 1 := by
        rw [eqRc]
        exact UInt32.toNat_ofNat_of_lt' (Nat.lt_of_le_of_lt decFit stickyRefCountThreshold_lt_uint32_size)
      have newRcRel : SpecRcRel { hdr with refCount := UInt32.ofNat (hdr.refCount.toNat - 1) } { c with rc := c.rc - 1 } := by
        refine ⟨pers, ?_, .inr (.inr ⟨hpfC.1, hpfC.2, decPos, decFit, decExact⟩)⟩
        change Header.isFrozen _ = c.frozen
        rw [hpfC.2, Header.isFrozen_eq_false_iff]
        change (UInt32.ofNat (hdr.refCount.toNat - 1)).toNat ≤ stickyRefCountThreshold
        rw [decExact]; exact decFit
      obtain ⟨t', write, cur, next, free'⟩ := rel.1.update_with (Free.stable (blocks := s.released)) rel.2
        cell live map read (next := { c with rc := c.rc - 1 })
        (new := { hdr with refCount := UInt32.ofNat (hdr.refCount.toNat - 1) })
        (fun _ => ⟨rfl, rfl, newRcRel⟩) (fun _ p => Bool.noConfusion (hpH.symm.trans p))
      have ht : t = t' := by
        change consumeSharedHost s a = t'
        unfold consumeSharedHost
        rw [read]; dsimp only
        have hCond : (hdr.persistent || hdr.isFrozen || decide (hdr.refCount.toNat ≤ 1)) = false := by
          simp [hpH, hfH, notLe]
        rw [hCond]; simp only [Bool.false_eq_true, ↓reduceIte, write]
      have hh : h' = h.setIfInBounds l { c with rc := c.rc - 1 } := by
        have notLeC : ¬ c.rc ≤ 1 := by omega
        simp [h', consumeSharedCell, cell, live, hpfC.1, hpfC.2, notLeC]
      have relEq : t'.released = s.released := Keeps.writeLiveHeader _ write
      rw [ht, hh]
      refine ⟨cur, relEq, ⟨next, relEq ▸ free'⟩, ?_⟩
      exact heapBytes_objects Array.size_setIfInBounds fun i ci hci => by
        by_cases eq : l = i
        · subst eq; rw [hci] at cell; cases cell
          have lt := (Array.getElem?_eq_some_iff.mp hci).1
          exact ⟨{ c with rc := c.rc - 1 }, by simp [lt], rfl⟩
        · exact ⟨ci, by rwa [Array.getElem?_setIfInBounds_ne (h := eq)], rfl⟩

/-! ## 3. Commutativity lemmas for exact Wasm allocation-first order -/

private theorem retains_push_comm {h h₁ : Heap .bits32} {v : Value .bits32} {obj : HeapObject .bits32}
    (step : retains h v = .ok h₁) :
    retains (h.push { object := obj }) v = .ok (h₁.push { object := obj }) := by
  cases v with
  | erased => cases step; rfl
  | scalar => cases step
  | object r =>
    cases r with
    | tagged => cases step; rfl
    | heap i =>
      rw [retains_cell] at step ⊢
      cases hi : h[i]? with
      | none => rw [hi] at step; cases step
      | some c =>
        rw [hi] at step
        have lt := (Array.getElem?_eq_some_iff.mp hi).1
        rw [Array.getElem?_push_lt lt, ← Array.getElem?_eq_getElem lt, hi]
        dsimp only at step ⊢
        cases hl : c.live with
        | false => rw [hl] at step; cases step
        | true =>
          simp only [hl, ↓reduceIte, Except.ok.injEq] at step ⊢
          subst step
          apply Array.ext_getElem?
          intro j
          by_cases eq : j = h.size
          · subst eq
            have hSz : (h.setIfInBounds i (c.retain 1)).size = h.size := Array.size_setIfInBounds
            rw [Array.getElem?_setIfInBounds_ne (h := Nat.ne_of_lt lt), Array.getElem?_push_size,
              ← hSz, Array.getElem?_push_size]
          · by_cases ltJ : j < h.size
            · have ltS : j < (h.setIfInBounds i (c.retain 1)).size := by simpa using ltJ
              rw [Array.getElem?_push_lt ltS, ← Array.getElem?_eq_getElem ltS]
              by_cases eqI : i = j
              · subst eqI
                rw [array_getElem?_setIfInBounds_same _ _ lt,
                  array_getElem?_setIfInBounds_same _ _ (by simp only [Array.size_push]; omega)]
              · rw [Array.getElem?_setIfInBounds_ne (h := eqI), Array.getElem?_setIfInBounds_ne (h := eqI),
                  Array.getElem?_push_lt ltJ, ← Array.getElem?_eq_getElem ltJ]
            · have ge : h.size + 1 ≤ j := by omega
              rw [Array.getElem?_eq_none (by simp; omega), Array.getElem?_eq_none (by simp; omega)]

private theorem retainsList_push_comm {h h₁ : Heap .bits32} {vs : List (Value .bits32)} {obj : HeapObject .bits32}
    (run : retainsList h vs = .ok h₁) :
    retainsList (h.push { object := obj }) vs = .ok (h₁.push { object := obj }) := by
  induction vs generalizing h with
  | nil => cases run; rfl
  | cons v vs ih =>
    simp only [retainsList, bind, Except.bind] at run ⊢
    cases step : retains h v with
    | error => rw [step] at run; cases run
    | ok mid =>
      rw [step] at run
      rw [retains_push_comm step]
      exact ih run

private theorem consumeSharedCell_push_comm {h : Heap .bits32} {l : Location} {obj : HeapObject .bits32}
    (lt : l < h.size) :
    consumeSharedCell (h.push { object := obj }) l = (consumeSharedCell h l).push { object := obj } := by
  unfold consumeSharedCell
  rw [Array.getElem?_push_lt lt, ← Array.getElem?_eq_getElem lt]
  cases hl : h[l]? with
  | none => rfl
  | some c =>
    dsimp only
    split
    · rfl
    · apply Array.ext_getElem?
      intro j
      by_cases eq : j = h.size
      · subst eq
        have hSz : (h.setIfInBounds l { c with rc := c.rc - 1 }).size = h.size := Array.size_setIfInBounds
        rw [Array.getElem?_setIfInBounds_ne (h := Nat.ne_of_lt lt), Array.getElem?_push_size,
          ← hSz, Array.getElem?_push_size]
      · by_cases ltJ : j < h.size
        · have ltS : j < (h.setIfInBounds l { c with rc := c.rc - 1 }).size := by simpa using ltJ
          rw [Array.getElem?_push_lt ltS, ← Array.getElem?_eq_getElem ltS]
          by_cases eqL : l = j
          · subst eqL
            rw [array_getElem?_setIfInBounds_same _ _ lt,
              array_getElem?_setIfInBounds_same _ _ (by simp only [Array.size_push]; omega)]
          · rw [Array.getElem?_setIfInBounds_ne (h := eqL), Array.getElem?_setIfInBounds_ne (h := eqL),
              Array.getElem?_push_lt ltJ, ← Array.getElem?_eq_getElem ltJ]
        · rw [Array.getElem?_eq_none (by simp; omega), Array.getElem?_eq_none (by simp; omega)]

private theorem setIfInBounds_push_comm {h : Heap .bits32} {l : Location} {c' : HeapCell .bits32}
    {obj : HeapObject .bits32} (lt : l < h.size) :
    (h.setIfInBounds l c').push { object := obj } = (h.push { object := obj }).setIfInBounds l c' := by
  apply Array.ext_getElem?
  intro j
  by_cases eq : j = h.size
  · subst eq
    have hSz : (h.setIfInBounds l c').size = h.size := Array.size_setIfInBounds
    rw [Array.getElem?_setIfInBounds_ne (h := Nat.ne_of_lt lt), Array.getElem?_push_size,
      ← hSz, Array.getElem?_push_size]
  · by_cases ltJ : j < h.size
    · have ltS : j < (h.setIfInBounds l c').size := by simpa using ltJ
      rw [Array.getElem?_push_lt ltS, ← Array.getElem?_eq_getElem ltS]
      by_cases eqL : l = j
      · subst eqL
        rw [array_getElem?_setIfInBounds_same _ _ lt,
          array_getElem?_setIfInBounds_same _ _ (by simp only [Array.size_push]; omega)]
      · rw [Array.getElem?_setIfInBounds_ne (h := eqL), Array.getElem?_setIfInBounds_ne (h := eqL),
          Array.getElem?_push_lt ltJ, ← Array.getElem?_eq_getElem ltJ]
    · rw [Array.getElem?_eq_none (by simp; omega), Array.getElem?_eq_none (by simp; omega)]

/-- On any `LiveArgs` heap, `retainsList h vs` succeeds whenever every value in
`vs` is an element of a live array in `q.args` (and fits in `tobject`). -/
private theorem retainsList_ok_of_live (rel : HeapRel tables h s am) {vs : List (Value .bits32)}
    (live : ∀ v ∈ vs, ∃ w, SpecObjectRel am w v ∧ ∀ l, pointsTo v l → LiveAt h l) :
    ∃ h', retainsList h vs = .ok h' := by
  induction vs generalizing h s with
  | nil => exact ⟨h, rfl⟩
  | cons v vs ih =>
    obtain ⟨w, obj, lv⟩ := live v (List.mem_cons_self ..)
    have step : ∃ mid, retains h v = .ok mid := by
      cases obj with
      | erased | tagged => exact ⟨h, rfl⟩
      | heap l _ _ _ =>
        obtain ⟨c, hc, hlc⟩ := lv l rfl
        rw [retains_cell, hc]; simp [hlc]
    obtain ⟨mid, hStep⟩ := step
    obtain ⟨t₁, _, _, rel₁⟩ := rel.inc_value obj hStep
    obtain ⟨h', hRest⟩ := ih rel₁ (fun u hu => by
      obtain ⟨wu, obju, lvu⟩ := live u (List.mem_cons_of_mem _ hu)
      refine ⟨wu, obju, fun l pt => ?_⟩
      obtain ⟨c, hc, hlc⟩ := lvu l pt
      obtain ⟨d, hd, hld, _⟩ := retainsPreserveCell hStep hc
      exact ⟨d, hd, hld.trans hlc⟩)
    exact ⟨h', by simp [retainsList, hStep, hRest, Bind.bind, Except.bind]⟩

/-- Shared-array allocation-first helper: allocates the new array in `allocateIn`
FIRST, then retains the copied element words via `incrementMany`, then decrements
the old shared array header via `consumeSharedHost`. Exact match with
`ResidentArray`'s execution order! -/
def placeSharedArray (what : String) (oldAddr : Word32) (newWords : Array Word32) (newCap : Nat)
    (copiedWords : List Word32) (s : MemoryState) (w : Nat) : TargetReply :=
  match allocateIn (allocateResidentArray · newWords newCap) s.released s with
  | .ok (t₁, rest, dst) =>
    match incrementMany { t₁ with released := rest } copiedWords with
    | .ok t₂ => .ok (.word32 dst) (consumeSharedHost t₂ oldAddr) w none
    | .error _ => .refuse "unsupported array write"
  | .error _ =>
    if lack : wordModulus - s.heapCursor < residentArrayAllocationBytes newCap then
      .exhausted ⟨.heapMemory, what, 0, _, _, lack⟩
    else .refuse "allocation failed"

theorem placeSharedArray_related (rel : MemRel true tables h s am)
    {l : Location} {c : HeapCell .bits32} {xs xs' : Array (Value .bits32)}
    {newWords : Array Word32} {copiedWords : List Word32} {copied : List (Value .bits32)}
    {newCap : Nat} {what : String}
    (cell : h[l]? = some c) (live : c.live = true) (_obj : c.object = .array xs)
    (map : am l = some a) (shared : c.exclusive = false)
    (count : newWords.size = xs'.size) (fits : xs'.size ≤ newCap)
    (eachNew : ∀ (i : Nat) (x : Value .bits32), xs'[i]? = some x →
      ∃ w, newWords[i]? = some w ∧ SpecObjectRel am w x)
    (lenCop : copiedWords.length = copied.length)
    (eachCop : ∀ (i : Nat) w v, copiedWords[i]? = some w → copied[i]? = some v → SpecObjectRel am w v)
    (charge : residentArrayAllocationBytes newCap ≤ objectBytes (.array xs'))
    {h₁ : Heap .bits32} (hRet : retainsList h copied = .ok h₁) (w : Nat) :
    let h' := (consumeSharedCell h₁ l).push { object := .array xs' }
    (∃ e, placeSharedArray what a newWords newCap copiedWords s w = .exhausted e ∧
      wordModulus + heapBytes h < s.heapCursor + heapBytes h') ∨
    ∃ t dst, placeSharedArray what a newWords newCap copiedWords s w = .ok (.word32 dst) t w none ∧
      am.Extends (am.extend h.size dst) ∧
      MemRel true tables h' t (am.extend h.size dst) ∧
      SpecValueRel (am.extend h.size dst) (.word32 dst) (.object (.heap (consumeSharedCell h₁ l).size)) ∧
      s.heapCursor ≤ t.heapCursor ∧
      t.heapCursor + heapBytes h ≤ s.heapCursor + heapBytes h' := by
  intro h'
  have ltL := (Array.getElem?_eq_some_iff.mp cell).1
  have hSz1 : h₁.size = h.size := retainsList_size hRet
  have hSzCon : (consumeSharedCell h₁ l).size = h.size := (consumeSharedCell_size h₁ l).trans hSz1
  have hBytesH1 : heapBytes h₁ = heapBytes h :=
    heapBytes_objects hSz1 fun i ci hci => by
      obtain ⟨d, hd, _, hobj, _⟩ := retainsList_preserveCell hRet hci
      exact ⟨d, hd, hobj⟩
  have hBytesCon : heapBytes (consumeSharedCell h₁ l) = heapBytes h := by
    rw [← hBytesH1]
    exact heapBytes_objects (consumeSharedCell_size h₁ l) fun i ci hci => by
      unfold consumeSharedCell
      cases hl : h₁[l]? with
      | none => exact ⟨ci, hci, rfl⟩
      | some cl =>
        dsimp only
        split
        · exact ⟨ci, hci, rfl⟩
        · by_cases eq : l = i
          · subst eq; rw [hci] at hl; cases hl
            have lt := (Array.getElem?_eq_some_iff.mp hci).1
            exact ⟨{ ci with rc := ci.rc - 1 }, by simp [lt], rfl⟩
          · exact ⟨ci, by rwa [Array.getElem?_setIfInBounds_ne (h := eq)], rfl⟩
  have hBytesFinal : heapBytes h' = heapBytes h + objectBytes (.array xs') := by
    have := heapBytes_alloc (h := consumeSharedCell h₁ l) (.array xs')
    simpa [h', Spec.alloc, hBytesCon] using this
  have hFresh := array_fresh tables am h.size count fits eachNew
  rcases hFresh.place (extra := 0) (what := what) rel (by omega) w with
    ⟨e, hEx, hShort⟩ | ⟨t₁, dst, hPl, ext, mem1, val1, grow1, cost1⟩
  · left
    unfold Primitives.place at hEx
    unfold placeSharedArray
    cases ran : allocateIn (allocateResidentArray · newWords newCap) s.released s with
    | ok r => rw [ran] at hEx; cases hEx
    | error err =>
      rw [ran] at hEx; dsimp only at hEx ⊢
      refine ⟨e, hEx, ?_⟩
      have hB : heapBytes (Spec.alloc h (.array xs')).1 = heapBytes h' := by
        rw [heapBytes_alloc, hBytesFinal]
      omega
  · right
    unfold Primitives.place at hPl
    unfold placeSharedArray
    cases ran : allocateIn (allocateResidentArray · newWords newCap) s.released s with
    | error err =>
      rw [ran] at hPl; dsimp only at hPl
      by_cases lack : wordModulus - s.heapCursor < residentArrayAllocationBytes newCap <;>
        simp [lack] at hPl
    | ok r =>
      obtain ⟨tRaw, rest, dst'⟩ := r
      rw [ran] at hPl; dsimp only at hPl ⊢
      cases hPl
      have hRetPush : retainsList (Spec.alloc h (.array xs')).1 copied = .ok (h₁.push { object := .array xs' }) :=
        retainsList_push_comm hRet
      obtain ⟨t₂, hInc, cur2, _, mem2, _⟩ :=
        memRel_incrementMany mem1 lenCop (fun i u x hu hx => (eachCop i u x hu hx).mono ext) hRetPush
      rw [hInc]
      obtain ⟨c₁, hCell1, hLive1, _, hPers1, hFroz1, hRc1⟩ := retainsList_preserveCell hRet cell
      have hCell1P : (h₁.push { object := .array xs' })[l]? = some c₁ := by
        have lt1 : l < h₁.size := by rw [hSz1]; exact ltL
        rw [Array.getElem?_push_lt lt1, ← Array.getElem?_eq_getElem lt1, hCell1]
      have hShared1 : c₁.exclusive = false := by
        obtain ⟨_, _, _, hCoh, _⟩ := rel.1.at_live cell live map
        simp only [HeapCell.exclusive, live, Bool.true_and, Bool.and_eq_false_iff, Bool.not_eq_false',
          beq_eq_false_iff_ne] at shared
        simp only [HeapCell.exclusive, hLive1.trans live, Bool.true_and, Bool.and_eq_false_iff,
          Bool.not_eq_false', beq_eq_false_iff_ne]
        rcases hCoh.2.2 with ⟨p, _⟩ | ⟨_, f⟩ | ⟨_, _, pos, _, _⟩
        · exact .inl (.inl (hPers1 p))
        · exact .inl (.inr (hFroz1 f))
        · rcases shared with (p | f) | ne1
          · exact .inl (.inl (hPers1 p))
          · exact .inl (.inr (hFroz1 f))
          · rcases hRc1 (by omega) with p | f | big
            · exact .inl (.inl p)
            · exact .inl (.inr f)
            · exact .inr (by omega)
      have hMapExt : (am.extend h.size dst) l = some a := ext l a map
      have hCon := memRel_consumeSharedHost mem2 hCell1P (hLive1.trans live) hMapExt hShared1
      have hEqH' : consumeSharedCell (h₁.push { object := .array xs' }) l = h' :=
        consumeSharedCell_push_comm (by rw [hSz1]; exact ltL)
      rw [hEqH'] at hCon
      have hValRes : SpecValueRel (am.extend h.size dst) (.word32 dst)
          (.object (.heap (consumeSharedCell h₁ l).size)) := by
        rw [hSzCon]; exact val1
      have hB : heapBytes (Spec.alloc h (.array xs')).1 = heapBytes h' := by
        rw [heapBytes_alloc, hBytesFinal]
      refine ⟨consumeSharedHost t₂ a, dst, rfl, ext, hCon.2.2.1, hValRes,
        by rw [hCon.1, cur2]; exact grow1, ?_⟩
      have hCost : t₂.heapCursor + heapBytes h ≤ s.heapCursor + heapBytes h' := by
        rw [cur2, ← hB]; omega
      rw [hCon.1]; exact hCost

/-! ## 4. Generic in-place array mutation preservation of `MemRel true` -/

private theorem frontier_of_writesOnly {lo hi : Nat} (valid : s.FrontierInvariant)
    (writes : WritesOnly s t lo hi) (within : hi ≤ s.heapCursor) : t.FrontierInvariant where
  cursorAligned := by rw [writes.cursor]; exact valid.cursorAligned
  cursorInBounds := by rw [writes.cursor, writes.size]; exact valid.cursorInBounds
  unusedZero off ge lt := by
    rw [writes.cursor] at ge
    rw [writes.size] at lt
    have hRd := writes.frame off (.inr (by omega))
    have hOld := valid.unusedZero off ge lt
    unfold LinearMemory.readByte at hRd
    rw [hOld] at hRd
    cases hAt : t.memory[off]? with
    | none => rw [hAt] at hRd; cases hRd
    | some b => rw [hAt] at hRd; cases hRd; rfl

/-- In-place mutation of an exclusive array's payload slots (bytes in
`[a.value + headerBytes, a.value + hdr.allocationBytes.toNat)`), preserving
location `l`, address `a`, header `hdr`, and address map `am`. Covers exclusive
`Array.uset`, `Array.set`, and `Array.swap`. -/
theorem memRel_array_inPlace_same (rel : MemRel true tables h s am)
    {l : Location} {c : HeapCell .bits32} {xs xs' : Array (Value .bits32)} {hdr : Header}
    (cell : h[l]? = some c) (live : c.live = true) (obj : c.object = .array xs)
    (map : am l = some a) (read : s.readLiveHeader a = .ok hdr)
    (writes : WritesOnly s t (a.value + headerBytes) (a.value + hdr.allocationBytes.toNat))
    (relList : t.released = s.released)
    (szEq : xs'.size = xs.size)
    (elems : ∀ (i : Nat) (x : Value .bits32), xs'[i]? = some x →
      ∃ w, t.memory.readWord32 (a.value + headerBytes + Fir.Wasm.Concrete.target.semanticSlotBytes * i) = .ok w ∧
        SpecObjectRel am w x) :
    MemRel true tables (h.setIfInBounds l { c with object := .array xs' }) t am := by
  have ltL := (Array.getElem?_eq_some_iff.mp cell).1
  obtain ⟨hdr', read', limit, rcRel, body⟩ := rel.1.at_live cell live map
  cases read.symm.trans read'
  simp only [ObjectRel, obj] at body
  obtain ⟨kind, marker, sz, capLe, res0, allocB, _⟩ := body
  have writesFull : WritesOnly s t a.value (a.value + hdr.allocationBytes.toNat) :=
    ⟨writes.cursor, writes.size, fun off out => writes.frame off (by omega)⟩
  have hdrBytes : ∀ off, a.value ≤ off → off < a.value + headerBytes →
      t.memory.readByte off = s.memory.readByte off := fun off _ hi => writes.frame off (.inl hi)
  have readT : t.readLiveHeader a = .ok hdr :=
    readLiveHeader_of_bytes_eq (Nat.le_of_eq writes.size.symm) read hdrBytes
  have other {i d w} (ne : i ≠ l) (atD : h[i]? = some d) (liveD : d.live = true) (mapped : am i = some w) :
      CellRel tables t am w d ∧ ∀ r, s.readLiveHeader w = .ok r → t.readLiveHeader w = .ok r := by
    have frame : ∀ r, s.readLiveHeader w = .ok r →
        ∀ off, w.value ≤ off → off < w.value + r.allocationBytes.toNat →
          t.memory.readByte off = s.memory.readByte off := by
      intro r get off low high
      have disj := rel.1.disjoint _ _ _ _ _ _ _ _ ne atD liveD cell live mapped map get read
      exact writesFull.frame off (by omega)
    refine ⟨(rel.1.at_live atD liveD mapped).of_bytes_eq (.refl _) (Nat.le_of_eq writes.cursor.symm)
      (Nat.le_of_eq writes.size.symm) frame, fun r get => ?_⟩
    have small := (MemoryState.PrefixExtension.readLiveHeader_facts s w r get).2.2.2.1
    exact readLiveHeader_of_bytes_eq (Nat.le_of_eq writes.size.symm) get fun off low high =>
      frame r get off low (by omega)
  have heapNext : HeapRel tables (h.setIfInBounds l { c with object := .array xs' }) t am := by
    refine ⟨frontier_of_writesOnly rel.1.frontier writesFull limit,
      by rw [writes.cursor]; exact rel.1.cursorPos,
      fun i w mp => by rw [Array.size_setIfInBounds]; exact rel.1.domainBound i w mp, ?_, ?_⟩
    · intro i d atD liveD
      by_cases eq : i = l
      · subst eq
        rw [array_getElem?_setIfInBounds_same h _ ltL] at atD
        cases atD
        have heapClass := (MemoryState.PrefixExtension.readLiveHeader_facts s a hdr read).1
        refine ⟨a, map, heapClass, hdr, readT, by rw [writes.cursor]; exact limit, rcRel, ?_⟩
        exact ⟨kind, marker, by rw [szEq]; exact sz, by rw [szEq]; exact capLe, res0, allocB, elems⟩
      · rw [array_getElem?_setIfInBounds_other h _ eq] at atD
        obtain ⟨w, mapped, heapClass, _⟩ := rel.1.live i d atD liveD
        exact ⟨w, mapped, heapClass, (other eq atD liveD mapped).1⟩
    · intro i j d e w x r q ne atD liveD atE liveE mapD mapE readD readE
      have prev {i d w r} (atD : (h.setIfInBounds l { c with object := .array xs' })[i]? = some d)
          (liveD : d.live = true) (mapped : am i = some w) (get : t.readLiveHeader w = .ok r) :
          ∃ cell' head, h[i]? = some cell' ∧ cell'.live = true ∧
            s.readLiveHeader w = .ok head ∧ r.allocationBytes = head.allocationBytes := by
        by_cases eq : i = l
        · subst eq; cases map.symm.trans mapped; cases readT.symm.trans get
          exact ⟨c, hdr, cell, live, read, rfl⟩
        · rw [array_getElem?_setIfInBounds_other h _ eq] at atD
          obtain ⟨head, old, _⟩ := rel.1.at_live atD liveD mapped
          cases ((other eq atD liveD mapped).2 head old).symm.trans get
          exact ⟨d, r, atD, liveD, old, rfl⟩
      obtain ⟨_, _, atI, liveI, getI, sizeI⟩ := prev atD liveD mapD readD
      obtain ⟨_, _, atJ, liveJ, getJ, sizeJ⟩ := prev atE liveE mapE readE
      rw [sizeI, sizeJ]
      exact rel.1.disjoint _ _ _ _ _ _ _ _ ne atI liveI atJ liveJ mapD mapE getI getJ
  have blocksNext : Blocks t.released (h.setIfInBounds l { c with object := .array xs' }) t am := by
    rw [relList]
    exact rel.2.blocks.replace rel.1 cell live map read writesFull fun r get => by
      cases readT.symm.trans get; rfl
  have headersNext : CanonicalFrom 0 (h.setIfInBounds l { c with object := .array xs' }) t am :=
    rel.2.headers.replace rel.1 cell live map read writesFull fun r get => by
      cases readT.symm.trans get
      obtain ⟨_, exact, zero⟩ := rel.2.headers.header l c a hdr cell live map read
      exact ⟨exactWords_of_bytes_eq exact hdrBytes, zero⟩
  have numbersNext : Numbers (h.setIfInBounds l { c with object := .array xs' }) t am := by
    intro i d w r atD liveD mapped get
    by_cases eq : i = l
    · subst eq
      rw [array_getElem?_setIfInBounds_same h _ ltL] at atD
      cases atD
      trivial
    · rw [array_getElem?_setIfInBounds_other h _ eq] at atD
      obtain ⟨old, oldRead, _⟩ := rel.1.at_live atD liveD mapped
      cases ((other eq atD liveD mapped).2 old oldRead).symm.trans get
      exact rel.2.numbers i d w r atD liveD mapped oldRead
  exact ⟨heapNext, blocksNext, headersNext, numbersNext⟩

/-- In-place logical-size update of an array cell at the same location `l` and
address `a` (used for Step 1 of exclusive nonempty `Array.pop`, matching
`writeResidentArrayLogicalSizeRaw` before releasing the popped element). -/
private theorem memRel_array_shrink_same (rel : MemRel true tables h s am)
    {l : Location} {c : HeapCell .bits32} {xs xs' : Array (Value .bits32)} {hdr hdr' : Header}
    (cell : h[l]? = some c) (live : c.live = true) (obj : c.object = .array xs)
    (map : am l = some a) (read : s.readLiveHeader a = .ok hdr)
    (writes : WritesOnly s t a.value (a.value + hdr.allocationBytes.toNat))
    (relList : t.released = s.released)
    (readT : t.readLiveHeader a = .ok hdr')
    (exactT : hdr'.ExactWords t.memory a)
    (hdrEq : hdr' = { hdr with aux1 := UInt32.ofNat xs'.size })
    (szFit : xs'.size ≤ hdr.aux2.toNat) (szU32 : xs'.size < UInt32.size)
    (elems : ∀ (i : Nat) (x : Value .bits32), xs'[i]? = some x →
      ∃ w, t.memory.readWord32 (a.value + headerBytes + Fir.Wasm.Concrete.target.semanticSlotBytes * i) = .ok w ∧
        SpecObjectRel am w x) :
    MemRel true tables (h.setIfInBounds l { c with object := .array xs' }) t am := by
  have ltL := (Array.getElem?_eq_some_iff.mp cell).1
  obtain ⟨hdr0, read0, limit, rcRel, body⟩ := rel.1.at_live cell live map
  cases read.symm.trans read0
  simp only [ObjectRel, obj] at body
  obtain ⟨kind, marker, _, _, res0, allocB, _⟩ := body
  have hAllocEq : hdr'.allocationBytes = hdr.allocationBytes := by rw [hdrEq]
  have hRcRel' : SpecRcRel hdr' { c with object := .array xs' } := by
    rw [hdrEq]; exact rcRel
  have other {i d w} (ne : i ≠ l) (atD : h[i]? = some d) (liveD : d.live = true) (mapped : am i = some w) :
      CellRel tables t am w d ∧ ∀ r, s.readLiveHeader w = .ok r → t.readLiveHeader w = .ok r := by
    have frame : ∀ r, s.readLiveHeader w = .ok r →
        ∀ off, w.value ≤ off → off < w.value + r.allocationBytes.toNat →
          t.memory.readByte off = s.memory.readByte off := by
      intro r get off low high
      have disj := rel.1.disjoint _ _ _ _ _ _ _ _ ne atD liveD cell live mapped map get read
      exact writes.frame off (by omega)
    refine ⟨(rel.1.at_live atD liveD mapped).of_bytes_eq (.refl _) (Nat.le_of_eq writes.cursor.symm)
      (Nat.le_of_eq writes.size.symm) frame, fun r get => ?_⟩
    have small := (MemoryState.PrefixExtension.readLiveHeader_facts s w r get).2.2.2.1
    exact readLiveHeader_of_bytes_eq (Nat.le_of_eq writes.size.symm) get fun off low high =>
      frame r get off low (by omega)
  have heapNext : HeapRel tables (h.setIfInBounds l { c with object := .array xs' }) t am := by
    refine ⟨frontier_of_writesOnly rel.1.frontier writes limit,
      by rw [writes.cursor]; exact rel.1.cursorPos,
      fun i w mp => by rw [Array.size_setIfInBounds]; exact rel.1.domainBound i w mp, ?_, ?_⟩
    · intro i d atD liveD
      by_cases eq : i = l
      · subst eq
        rw [array_getElem?_setIfInBounds_same h _ ltL] at atD
        cases atD
        have heapClass := (MemoryState.PrefixExtension.readLiveHeader_facts s a hdr read).1
        refine ⟨a, map, heapClass, hdr', readT, by rw [hAllocEq, writes.cursor]; exact limit, hRcRel', ?_⟩
        exact ⟨by rw [hdrEq]; exact kind, by rw [hdrEq]; exact marker,
          by rw [hdrEq]; exact UInt32.toNat_ofNat_of_lt' szU32,
          by rw [hdrEq]; exact szFit, by rw [hdrEq]; exact res0, by rw [hdrEq]; exact allocB, elems⟩
      · rw [array_getElem?_setIfInBounds_other h _ eq] at atD
        obtain ⟨w, mapped, heapClass, _⟩ := rel.1.live i d atD liveD
        exact ⟨w, mapped, heapClass, (other eq atD liveD mapped).1⟩
    · intro i j d e w x r q ne atD liveD atE liveE mapD mapE readD readE
      have prev {i d w r} (atD : (h.setIfInBounds l { c with object := .array xs' })[i]? = some d)
          (liveD : d.live = true) (mapped : am i = some w) (get : t.readLiveHeader w = .ok r) :
          ∃ cell' head, h[i]? = some cell' ∧ cell'.live = true ∧
            s.readLiveHeader w = .ok head ∧ r.allocationBytes = head.allocationBytes := by
        by_cases eq : i = l
        · subst eq; cases map.symm.trans mapped; cases readT.symm.trans get
          exact ⟨c, hdr, cell, live, read, hAllocEq⟩
        · rw [array_getElem?_setIfInBounds_other h _ eq] at atD
          obtain ⟨head, old, _⟩ := rel.1.at_live atD liveD mapped
          cases ((other eq atD liveD mapped).2 head old).symm.trans get
          exact ⟨d, r, atD, liveD, old, rfl⟩
      obtain ⟨_, _, atI, liveI, getI, sizeI⟩ := prev atD liveD mapD readD
      obtain ⟨_, _, atJ, liveJ, getJ, sizeJ⟩ := prev atE liveE mapE readE
      rw [sizeI, sizeJ]
      exact rel.1.disjoint _ _ _ _ _ _ _ _ ne atI liveI atJ liveJ mapD mapE getI getJ
  have blocksNext : Blocks t.released (h.setIfInBounds l { c with object := .array xs' }) t am := by
    rw [relList]
    exact rel.2.blocks.replace rel.1 cell live map read writes fun r get => by
      cases readT.symm.trans get; exact hAllocEq
  have headersNext : CanonicalFrom 0 (h.setIfInBounds l { c with object := .array xs' }) t am :=
    rel.2.headers.replace rel.1 cell live map read writes fun r get => by
      cases readT.symm.trans get
      obtain ⟨_, _, zero⟩ := rel.2.headers.header l c a hdr cell live map read
      exact ⟨exactT, fun p => by rw [hdrEq]; exact zero (by rw [hdrEq] at p; exact p)⟩
  have numbersNext : Numbers (h.setIfInBounds l { c with object := .array xs' }) t am := by
    intro i d w r atD liveD mapped get
    by_cases eq : i = l
    · subst eq
      rw [array_getElem?_setIfInBounds_same h _ ltL] at atD
      cases atD
      trivial
    · rw [array_getElem?_setIfInBounds_other h _ eq] at atD
      obtain ⟨old, oldRead, _⟩ := rel.1.at_live atD liveD mapped
      cases ((other eq atD liveD mapped).2 old oldRead).symm.trans get
      exact rel.2.numbers i d w r atD liveD mapped oldRead
  exact ⟨heapNext, blocksNext, headersNext, numbersNext⟩

/-- In-place mutation of an exclusive array whose logical size changes
(`pushResidentArrayElementInPlaceRaw` when `size < cap`, or
`writeResidentArrayLogicalSizeRaw` on exclusive nonempty `pop`). In `Spec`,
location `l` is detached and `h.size` is allocated with `.array xs'`; on the
target, `am' = am.extend h.size a` maps `h.size` directly to the reused block
`a`! -/
theorem memRel_array_inPlace_move (rel : MemRel true tables h s am)
    {l : Location} {c : HeapCell .bits32} {xs xs' : Array (Value .bits32)} {hdr hdr' : Header}
    (cell : h[l]? = some c) (excl : c.exclusive = true) (obj : c.object = .array xs)
    (map : am l = some a) (read : s.readLiveHeader a = .ok hdr)
    (writes : WritesOnly s t a.value (a.value + hdr.allocationBytes.toNat))
    (relList : t.released = s.released)
    (readT : t.readLiveHeader a = .ok hdr')
    (exactT : hdr'.ExactWords t.memory a)
    (hdrEq : hdr' = { hdr with aux1 := UInt32.ofNat xs'.size })
    (szFit : xs'.size ≤ hdr.aux2.toNat) (szU32 : xs'.size < UInt32.size)
    (elems : ∀ (i : Nat) (x : Value .bits32), xs'[i]? = some x →
      ∃ w, t.memory.readWord32 (a.value + headerBytes + Fir.Wasm.Concrete.target.semanticSlotBytes * i) = .ok w ∧
        SpecObjectRel am w x) :
    let h' := (h.setIfInBounds l { c with live := false, rc := 0 }).push { object := .array xs' }
    let am' := am.extend h.size a
    am.Extends am' ∧ MemRel true tables h' t am' ∧
      SpecValueRel am' (.word32 a) (.object (.heap (h.setIfInBounds l { c with live := false, rc := 0 }).size)) := by
  intro h' am'
  have ltL := (Array.getElem?_eq_some_iff.mp cell).1
  simp only [HeapCell.exclusive, Bool.and_eq_true, Bool.not_eq_true', beq_iff_eq] at excl
  obtain ⟨⟨⟨live, np⟩, nf⟩, rc1⟩ := excl
  obtain ⟨hdr0, read0, limit, ⟨pers, froz, rcRel⟩, body⟩ := rel.1.at_live cell live map
  cases read.symm.trans read0
  simp only [ObjectRel, obj] at body
  obtain ⟨kind, marker, _, _, res0, allocB, _⟩ := body
  have ext : am.Extends am' := am.extend_extends h.size a rel.1.fresh
  have heapClass := (MemoryState.PrefixExtension.readLiveHeader_facts s a hdr read).1
  have hPers : hdr'.persistent = false := by rw [hdrEq]; exact pers.trans np
  have hFroz : hdr'.isFrozen = false := by rw [hdrEq]; exact froz.trans nf
  have hRc : hdr'.refCount.toNat = 1 := by
    rw [hdrEq]
    rcases rcRel with ⟨p, _⟩ | ⟨_, f⟩ | ⟨_, _, _, _, eq⟩
    · rw [np] at p; cases p
    · rw [nf] at f; cases f
    · exact eq.trans rc1
  have hRcRelNew : SpecRcRel hdr' { object := .array xs' } :=
    ⟨hPers, hFroz, .inr (.inr ⟨rfl, rfl, Nat.le_refl 1, by show 1 ≤ stickyRefCountThreshold; decide, hRc⟩)⟩
  have hAllocEq : hdr'.allocationBytes = hdr.allocationBytes := by rw [hdrEq]
  have other {i d w} (ne : i ≠ l) (atD : h[i]? = some d) (liveD : d.live = true) (mapped : am i = some w) :
      CellRel tables t am' w d ∧ ∀ r, s.readLiveHeader w = .ok r → t.readLiveHeader w = .ok r := by
    have frame : ∀ r, s.readLiveHeader w = .ok r →
        ∀ off, w.value ≤ off → off < w.value + r.allocationBytes.toNat →
          t.memory.readByte off = s.memory.readByte off := by
      intro r get off low high
      have disj := rel.1.disjoint _ _ _ _ _ _ _ _ ne atD liveD cell live mapped map get read
      exact writes.frame off (by omega)
    refine ⟨(rel.1.at_live atD liveD mapped).of_bytes_eq ext (Nat.le_of_eq writes.cursor.symm)
      (Nat.le_of_eq writes.size.symm) frame, fun r get => ?_⟩
    have small := (MemoryState.PrefixExtension.readLiveHeader_facts s w r get).2.2.2.1
    exact readLiveHeader_of_bytes_eq (Nat.le_of_eq writes.size.symm) get fun off low high =>
      frame r get off low (by omega)
  have hCellAt {i d} (atD : h'[i]? = some d) (liveD : d.live = true) :
      (i = h.size ∧ d = { object := .array xs' }) ∨ (i < h.size ∧ i ≠ l ∧ h[i]? = some d) := by
    have hSzSet : (h.setIfInBounds l { c with live := false, rc := 0 }).size = h.size := Array.size_setIfInBounds
    by_cases eqNew : i = h.size
    · subst eqNew
      left
      simp only [h', ← hSzSet, Array.getElem?_push_size] at atD
      cases atD; exact ⟨rfl, rfl⟩
    · right
      have ltI : i < h.size := by
        have := (Array.getElem?_eq_some_iff.mp atD).1
        simp only [h', Array.size_push, hSzSet] at this; omega
      have ltS : i < (h.setIfInBounds l { c with live := false, rc := 0 }).size := by omega
      simp only [h', Array.getElem?_push_lt ltS, ← Array.getElem?_eq_getElem ltS] at atD
      by_cases eqL : i = l
      · subst eqL
        rw [array_getElem?_setIfInBounds_same h _ ltL] at atD
        cases atD; cases liveD
      · rw [array_getElem?_setIfInBounds_other h _ eqL] at atD
        exact ⟨ltI, eqL, atD⟩
  have heapNext : HeapRel tables h' t am' := by
    refine ⟨frontier_of_writesOnly rel.1.frontier writes limit,
      by rw [writes.cursor]; exact rel.1.cursorPos, ?_, ?_, ?_⟩
    · intro i w mp
      simp only [h', Array.size_push, Array.size_setIfInBounds]
      by_cases eq : i = h.size
      · subst eq; exact Nat.lt_succ_self _
      · dsimp only [am'] at mp
        rw [AddrMap.extend_other am _ eq] at mp
        exact Nat.lt_succ_of_lt (rel.1.domainBound i w mp)
    · intro i d atD liveD
      rcases hCellAt atD liveD with ⟨rfl, rfl⟩ | ⟨ltI, neL, oldD⟩
      · refine ⟨a, am.extend_self h.size a, heapClass, hdr', readT,
          by rw [hAllocEq, writes.cursor]; exact limit, hRcRelNew, ?_⟩
        refine ⟨by rw [hdrEq]; exact kind, by rw [hdrEq]; exact marker,
          by rw [hdrEq]; exact UInt32.toNat_ofNat_of_lt' szU32,
          by rw [hdrEq]; exact szFit, by rw [hdrEq]; exact res0,
          by rw [hdrEq]; exact allocB, fun i x hx => ?_⟩
        obtain ⟨w, hw, hobj⟩ := elems i x hx
        exact ⟨w, hw, hobj.mono ext⟩
      · obtain ⟨w, mapped, hc, _⟩ := rel.1.live i d oldD liveD
        exact ⟨w, ext i w mapped, hc, (other neL oldD liveD mapped).1⟩
    · intro i j d e w x r q ne atD liveD atE liveE mapD mapE readD readE
      have prev {i d w r} (atD : h'[i]? = some d) (liveD : d.live = true)
          (mapped : am' i = some w) (get : t.readLiveHeader w = .ok r) :
          ∃ k cell' head, (if i = h.size then k = l else k = i) ∧
            h[k]? = some cell' ∧ cell'.live = true ∧ am k = some w ∧
            s.readLiveHeader w = .ok head ∧ r.allocationBytes = head.allocationBytes := by
        rcases hCellAt atD liveD with ⟨rfl, rfl⟩ | ⟨ltI, neL, oldD⟩
        · dsimp only [am'] at mapped; rw [AddrMap.extend_self] at mapped; cases mapped
          cases readT.symm.trans get
          exact ⟨l, c, hdr, by simp, cell, live, map, read, hAllocEq⟩
        · have neSz : i ≠ h.size := Nat.ne_of_lt ltI
          dsimp only [am'] at mapped; rw [AddrMap.extend_other am _ neSz] at mapped
          obtain ⟨head, old, _⟩ := rel.1.at_live oldD liveD mapped
          cases ((other neL oldD liveD mapped).2 head old).symm.trans get
          exact ⟨i, d, r, by simp [neSz], oldD, liveD, mapped, old, rfl⟩
      obtain ⟨ki, ci, hi, hki, atI, liveI, mapI, getI, sizeI⟩ := prev atD liveD mapD readD
      obtain ⟨kj, cj, hj, hkj, atJ, liveJ, mapJ, getJ, sizeJ⟩ := prev atE liveE mapE readE
      have kNe : ki ≠ kj := by
        rcases hCellAt atD liveD with ⟨rfl, _⟩ | ⟨ltI, neL, _⟩ <;>
        rcases hCellAt atE liveE with ⟨rfl, _⟩ | ⟨ltJ, neLJ, _⟩
        · exact absurd rfl ne
        · simp only [↓reduceIte, Nat.ne_of_lt ltJ] at hki hkj; subst hki; subst hkj; exact neLJ.symm
        · simp only [↓reduceIte, Nat.ne_of_lt ltI] at hki hkj; subst hki; subst hkj; exact neL
        · simp only [Nat.ne_of_lt ltI, Nat.ne_of_lt ltJ, ↓reduceIte] at hki hkj; subst hki; subst hkj; exact ne
      rw [sizeI, sizeJ]
      exact rel.1.disjoint _ _ _ _ _ _ _ _ kNe atI liveI atJ liveJ mapI mapJ getI getJ
  have blocksNext : Blocks t.released h' t am' := by
    rw [relList]
    refine ⟨fun b mem => writes.cursor ▸ rel.2.blocks.fits b mem, rel.2.blocks.apart,
      fun b mem i d w r atD liveD mapped get => ?_⟩
    rcases hCellAt atD liveD with ⟨rfl, rfl⟩ | ⟨ltI, neL, oldD⟩
    · dsimp only [am'] at mapped; rw [AddrMap.extend_self] at mapped; cases mapped
      cases readT.symm.trans get
      rw [hAllocEq]
      exact rel.2.blocks.live b mem l c a hdr cell live map read
    · dsimp only [am'] at mapped; rw [AddrMap.extend_other am _ (Nat.ne_of_lt ltI)] at mapped
      obtain ⟨old, oldRead, _⟩ := rel.1.at_live oldD liveD mapped
      cases ((other neL oldD liveD mapped).2 old oldRead).symm.trans get
      exact rel.2.blocks.live b mem i d w r oldD liveD mapped oldRead
  have headersNext : CanonicalFrom 0 h' t am' := by
    refine ⟨Nat.zero_le _, fun i d w r atD liveD mapped get => ⟨Nat.zero_le _, ?_⟩⟩
    rcases hCellAt atD liveD with ⟨rfl, rfl⟩ | ⟨ltI, neL, oldD⟩
    · dsimp only [am'] at mapped; rw [AddrMap.extend_self] at mapped; cases mapped
      cases readT.symm.trans get
      exact ⟨exactT, fun p => by rw [hPers] at p; cases p⟩
    · dsimp only [am'] at mapped; rw [AddrMap.extend_other am _ (Nat.ne_of_lt ltI)] at mapped
      obtain ⟨old, oldRead, _⟩ := rel.1.at_live oldD liveD mapped
      have disj := rel.1.disjoint _ _ _ _ _ _ _ _ neL oldD liveD cell live mapped map oldRead read
      have small := (MemoryState.PrefixExtension.readLiveHeader_facts s w old oldRead).2.2.2.1
      have bytes : ∀ off, w.value ≤ off → off < w.value + headerBytes →
          t.memory.readByte off = s.memory.readByte off := fun off low high => writes.frame off (by omega)
      cases ((other neL oldD liveD mapped).2 old oldRead).symm.trans get
      obtain ⟨_, exact, zero⟩ := rel.2.headers.header i d w r oldD liveD mapped oldRead
      exact ⟨exactWords_of_bytes_eq exact bytes, zero⟩
  have numbersNext : Numbers h' t am' := by
    intro i d w r atD liveD mapped get
    rcases hCellAt atD liveD with ⟨rfl, rfl⟩ | ⟨ltI, neL, oldD⟩
    · trivial
    · dsimp only [am'] at mapped; rw [AddrMap.extend_other am _ (Nat.ne_of_lt ltI)] at mapped
      obtain ⟨old, oldRead, _⟩ := rel.1.at_live oldD liveD mapped
      cases ((other neL oldD liveD mapped).2 old oldRead).symm.trans get
      exact rel.2.numbers i d w r oldD liveD mapped oldRead
  have valRes : SpecValueRel am' (.word32 a)
      (.object (.heap (h.setIfInBounds l { c with live := false, rc := 0 }).size)) := by
    rw [Array.size_setIfInBounds]
    exact .heap h.size a (am.extend_self h.size a) heapClass
  exact ⟨ext, ⟨heapNext, blocksNext, headersNext, numbersNext⟩, valRes⟩

/-! ## 5. Full `releaseOnce` agreement (both `.ok` and `.error`) + Wasm write/release commutativity -/

/-- Tracks cells detached during the current primitive step so that both
`Spec.release` and `releaseOnce` fail identically whenever a release revisits a
newly detached cell (e.g. on cyclic or under-counted heaps in `OracleRel`). -/
private structure DeadClean (h₀ h : Heap .bits32) (s : MemoryState) (am : AddrMap)
    (roots : Array (Value .bits32)) : Prop where
  sameSize : h.size = h₀.size
  sub : ∀ (x : Location) (cx : HeapCell .bits32), h[x]? = some cx → cx.live = true →
    ∃ c₀ : HeapCell .bits32, h₀[x]? = some c₀ ∧ c₀.live = true ∧ cx.object = c₀.object
  deadAt : ∀ x, Reachable h₀ roots x →
    LiveAt h x ∨
    (∀ c : HeapCell .bits32, h[x]? = some c → c.live = false) ∧
    ∀ w, am x = some w →
      (∀ hdr, s.readLiveHeader w ≠ .ok hdr) ∧
      ∀ (y : Location) (cy : HeapCell .bits32) wy ry,
        h[y]? = some cy → cy.live = true → am y = some wy → s.readLiveHeader wy = .ok ry →
        w.value + headerBytes ≤ wy.value ∨ wy.value + ry.allocationBytes.toNat ≤ w.value

private theorem deadClean_init {roots : Array (Value .bits32)} (live : LiveArgs h roots) :
    DeadClean h h s am roots where
  sameSize := rfl
  sub _ cx hc hlv := ⟨cx, hc, hlv, rfl⟩
  deadAt x rx := .inl (live x rx)

private theorem deadClean_update_live {h₀ : Heap .bits32} {l : Location} {c : HeapCell .bits32}
    {hdr new : Header} {next : HeapCell .bits32} {roots : Array (Value .bits32)}
    (dc : DeadClean h₀ h s am roots) (rel : HeapRel tables h s am)
    (cell : h[l]? = some c) (live : c.live = true) (map : am l = some a)
    (read : s.readLiveHeader a = .ok hdr) (liveNext : next.live = true) (objEq : next.object = c.object)
    (allocEq : new.allocationBytes = hdr.allocationBytes)
    (write : writeLiveHeader s a new = .ok t) :
    DeadClean h₀ (h.setIfInBounds l next) t am roots := by
  have ltL := (Array.getElem?_eq_some_iff.mp cell).1
  obtain ⟨hdr0, read0, limit, _⟩ := rel.at_live cell live map
  cases read.symm.trans read0
  have bound : a.value + headerBytes ≤ s.memory.size := by
    have := rel.frontier.cursorInBounds; have := (MemoryState.PrefixExtension.readLiveHeader_facts s a hdr read).2.2.2.1; omega
  obtain ⟨mem, wMem, _⟩ := Header.write_spec s.memory a new bound
  unfold writeLiveHeader at write; rw [wMem] at write; cases write
  have sizeEq := Header.write_preserves_size _ _ _ _ bound wMem
  refine ⟨by rw [Array.size_setIfInBounds, dc.sameSize], fun x cx hx hlv => ?_, fun x rx => ?_⟩
  · by_cases eq : x = l
    · subst x; rw [array_getElem?_setIfInBounds_same h _ ltL] at hx; cases hx
      obtain ⟨c₀, hc₀, hl₀, ho₀⟩ := dc.sub l c cell live
      exact ⟨c₀, hc₀, hl₀, objEq.trans ho₀⟩
    · rw [array_getElem?_setIfInBounds_other h _ eq] at hx
      exact dc.sub x cx hx hlv
  · rcases dc.deadAt x rx with ⟨cx, hcx, hlvx⟩ | ⟨hDead, hAddr⟩
    · left
      by_cases eq : x = l
      · subst x; exact ⟨next, array_getElem?_setIfInBounds_same h _ ltL, liveNext⟩
      · exact ⟨cx, by rw [array_getElem?_setIfInBounds_other h _ eq]; exact hcx, hlvx⟩
    · right
      have neL : x ≠ l := fun e => by rw [e] at hDead; rw [hDead c cell] at live; cases live
      refine ⟨fun cx hcx => ?_, fun w mw => ?_⟩
      · rw [array_getElem?_setIfInBounds_other h _ neL] at hcx; exact hDead cx hcx
      · obtain ⟨noRead, disj⟩ := hAddr w mw
        have disjA := disj l c a hdr cell live map read
        have sameW : ∀ off, w.value ≤ off → off < w.value + headerBytes →
            mem.readByte off = s.memory.readByte off := fun off lo hi =>
          Header.readByte_of_write_eq_ok_other s.memory mem a new off bound wMem (by
            have := (MemoryState.PrefixExtension.readLiveHeader_facts s a hdr read).2.2.2.1; omega)
        refine ⟨fun r get => noRead r (readLiveHeader_of_bytes_eq (s₂ := s) (Nat.le_of_eq sizeEq) get
          fun off lo hi => (sameW off lo hi).symm), fun y cy wy ry atY liveY mapY readY => ?_⟩
        by_cases eqY : y = l
        · subst y
          cases map.symm.trans mapY
          have raw := (MemoryState.PrefixExtension.readLiveHeader_facts _ _ _ readY).2.1
          cases raw.symm.trans (Header.read_of_write_eq_ok _ _ _ _ bound wMem)
          rw [allocEq]; exact disjA
        · rw [array_getElem?_setIfInBounds_other h _ eqY] at atY
          obtain ⟨old, oldRead, _⟩ := rel.at_live atY liveY mapY
          have disjY := rel.disjoint _ _ _ _ _ _ _ _ eqY atY liveY cell live mapY map oldRead read
          have small := (MemoryState.PrefixExtension.readLiveHeader_facts s wy old oldRead).2.2.2.1
          have smallA := (MemoryState.PrefixExtension.readLiveHeader_facts s a hdr read).2.2.2.1
          have sameY : ∀ off, wy.value ≤ off → off < wy.value + headerBytes →
              mem.readByte off = s.memory.readByte off := fun off lo hi =>
            Header.readByte_of_write_eq_ok_other s.memory mem a new off bound wMem (by omega)
          have eqR := readLiveHeader_of_bytes_eq (s₂ := { s with memory := mem })
            (Nat.le_of_eq sizeEq.symm) oldRead sameY
          cases eqR.symm.trans readY
          exact disj y cy wy ry atY liveY mapY oldRead

private theorem deadClean_detach {h₀ : Heap .bits32} {l : Location} {c : HeapCell .bits32}
    {hdr : Header} {roots : Array (Value .bits32)}
    (dc : DeadClean h₀ h s am roots) (rel : HeapRel tables h s am)
    (cell : h[l]? = some c) (live : c.live = true) (map : am l = some a)
    (read : s.readLiveHeader a = .ok hdr)
    (write : writeLiveHeader s a hdr.forRelease = .ok t) :
    DeadClean h₀ (h.setIfInBounds l { c with live := false, rc := 0 }) t am roots := by
  have ltL := (Array.getElem?_eq_some_iff.mp cell).1
  obtain ⟨hdr0, read0, limit, _⟩ := rel.at_live cell live map
  cases read.symm.trans read0
  have bound : a.value + headerBytes ≤ s.memory.size := by
    have := rel.frontier.cursorInBounds
    have := (MemoryState.PrefixExtension.readLiveHeader_facts s a hdr read).2.2.2.1; omega
  obtain ⟨mem, wMem, _⟩ := Header.write_spec s.memory a hdr.forRelease bound
  unfold writeLiveHeader at write; rw [wMem] at write; cases write
  have sizeEq := Header.write_preserves_size _ _ _ _ bound wMem
  have readOther {y cy wy ry} (neY : y ≠ l) (atY : h[y]? = some cy) (liveY : cy.live = true)
      (mapY : am y = some wy) (readY : ({ s with memory := mem } : MemoryState).readLiveHeader wy = .ok ry) :
      s.readLiveHeader wy = .ok ry := by
    obtain ⟨old, oldRead, _⟩ := rel.at_live atY liveY mapY
    have disjY := rel.disjoint _ _ _ _ _ _ _ _ neY atY liveY cell live mapY map oldRead read
    have small := (MemoryState.PrefixExtension.readLiveHeader_facts s wy old oldRead).2.2.2.1
    have smallA := (MemoryState.PrefixExtension.readLiveHeader_facts s a hdr read).2.2.2.1
    have sameY : ∀ off, wy.value ≤ off → off < wy.value + headerBytes →
        mem.readByte off = s.memory.readByte off := fun off lo hi =>
      Header.readByte_of_write_eq_ok_other s.memory mem a hdr.forRelease off bound wMem (by omega)
    have eqR := readLiveHeader_of_bytes_eq (s₂ := { s with memory := mem })
      (Nat.le_of_eq sizeEq.symm) oldRead sameY
    cases eqR.symm.trans readY
    exact oldRead
  refine ⟨by rw [Array.size_setIfInBounds, dc.sameSize], fun x cx hx hlv => ?_, fun x rx => ?_⟩
  · by_cases eq : x = l
    · subst x; rw [array_getElem?_setIfInBounds_same h _ ltL] at hx; cases hx; cases hlv
    · rw [array_getElem?_setIfInBounds_other h _ eq] at hx; exact dc.sub x cx hx hlv
  · by_cases eq : x = l
    · subst x
      right
      refine ⟨fun cx hcx => by rw [array_getElem?_setIfInBounds_same h _ ltL] at hcx; cases hcx; rfl,
        fun w mw => ?_⟩
      cases map.symm.trans mw
      refine ⟨fun r get => ?_, fun y cy wy ry atY liveY mapY readY => ?_⟩
      · have raw := (MemoryState.PrefixExtension.readLiveHeader_facts _ _ _ get).2.1
        have hLiveR := (MemoryState.PrefixExtension.readLiveHeader_facts _ _ _ get).2.2.1
        cases raw.symm.trans (Header.read_of_write_eq_ok _ _ _ _ bound wMem)
        simp [Header.forRelease] at hLiveR
      · have neY : y ≠ l := fun e => by
          subst e; rw [array_getElem?_setIfInBounds_same h _ ltL] at atY; cases atY; cases liveY
        rw [array_getElem?_setIfInBounds_other h _ neY] at atY
        have oldY := readOther neY atY liveY mapY readY
        have disj := rel.disjoint _ _ _ _ _ _ _ _ neY atY liveY cell live mapY map oldY read
        have small := (MemoryState.PrefixExtension.readLiveHeader_facts s a hdr read).2.2.2.1
        omega
    · rcases dc.deadAt x rx with ⟨cx, hcx, hlvx⟩ | ⟨hDead, hAddr⟩
      · exact .inl ⟨cx, by rw [array_getElem?_setIfInBounds_other h _ eq]; exact hcx, hlvx⟩
      · right
        refine ⟨fun cx hcx => by rw [array_getElem?_setIfInBounds_other h _ eq] at hcx; exact hDead cx hcx,
          fun w mw => ?_⟩
        obtain ⟨noRead, disj⟩ := hAddr w mw
        have disjA := disj l c a hdr cell live map read
        have sameW : ∀ off, w.value ≤ off → off < w.value + headerBytes →
            mem.readByte off = s.memory.readByte off := fun off lo hi =>
          Header.readByte_of_write_eq_ok_other s.memory mem a hdr.forRelease off bound wMem (by
            have := (MemoryState.PrefixExtension.readLiveHeader_facts s a hdr read).2.2.2.1; omega)
        refine ⟨fun r get => noRead r (readLiveHeader_of_bytes_eq (s₂ := s) (Nat.le_of_eq sizeEq) get
          fun off lo hi => (sameW off lo hi).symm), fun y cy wy ry atY liveY mapY readY => ?_⟩
        have neY : y ≠ l := fun e => by
          subst e; rw [array_getElem?_setIfInBounds_same h _ ltL] at atY; cases atY; cases liveY
        rw [array_getElem?_setIfInBounds_other h _ neY] at atY
        exact disj y cy wy ry atY liveY mapY (readOther neY atY liveY mapY readY)

private theorem liveCount_lt_of_detach {h : Heap .bits32} {l : Location} {c : HeapCell .bits32}
    (cell : h[l]? = some c) (live : c.live = true) :
    liveCount (h.setIfInBounds l { c with live := false, rc := 0 }) < liveCount h := by
  have := liveCount_markDead cell live; omega

/-- Every live heap cell in `h` stores only non-scalar values in its owned `fields`
(holds for every `Spec.ObjectWF` / `Spec.Ownership` heap). -/
def NoScalarFields (h : Heap .bits32) : Prop :=
  ∀ (l : Location) (c : HeapCell .bits32), h[l]? = some c → c.live = true →
    ∀ v ∈ c.object.fields, ∀ sv, v ≠ Value.scalar sv

private theorem noScalarFields_set_dead {h : Heap .bits32} {l : Location} {c : HeapCell .bits32}
    (ns : NoScalarFields h) :
    NoScalarFields (h.setIfInBounds l { c with live := false, rc := 0 }) := by
  intro i ci hci hlv
  by_cases eq : l = i
  · subst eq
    have lt : l < h.size := by simpa [Array.size_setIfInBounds] using (Array.getElem?_eq_some_iff.mp hci).1
    rw [array_getElem?_setIfInBounds_same h _ lt] at hci; cases hci; cases hlv
  · rw [Array.getElem?_setIfInBounds_ne (h := eq)] at hci
    exact ns i ci hci hlv

private theorem noScalarFields_set_rc {h : Heap .bits32} {l : Location} {c : HeapCell .bits32}
    {rc' : Nat} (ns : NoScalarFields h) (hAt : h[l]? = some c) (hlv : c.live = true) :
    NoScalarFields (h.setIfInBounds l { c with rc := rc' }) := by
  intro i ci hci hlv'
  by_cases eq : l = i
  · subst eq
    rw [array_getElem?_setIfInBounds_same h _ (Array.getElem?_eq_some_iff.mp hAt).1] at hci
    cases hci; exact ns l c hAt hlv
  · rw [Array.getElem?_setIfInBounds_ne (h := eq)] at hci
    exact ns i ci hci hlv'

private theorem noScalarFields_releaseAt {d : Nat} :
    ∀ {h h' : Heap .bits32} {v : Value .bits32},
      NoScalarFields h → Spec.releaseAt d h v = .ok h' → NoScalarFields h' := by
  induction d with
  | zero =>
    intro h h' v ns hr
    cases v with
    | erased => cases hr; exact ns
    | scalar _ => cases hr
    | object r => cases r with | tagged _ _ => cases hr; exact ns | heap _ => cases hr
  | succ d ih =>
    intro h h' v ns hr
    cases v with
    | erased => cases hr; exact ns
    | scalar _ => cases hr
    | object r =>
      cases r with
      | tagged _ _ => cases hr; exact ns
      | heap l =>
        simp only [Spec.releaseAt, Spec.live, Spec.need, Bind.bind, Except.bind] at hr
        cases hAt : h[l]? with
        | none => rw [hAt] at hr; cases hr
        | some c =>
          rw [hAt] at hr; dsimp only at hr
          cases hLv : c.live with
          | false => simp [hLv, Spec.ensure] at hr
          | true =>
            simp only [hLv, Spec.ensure, ↓reduceIte, pure, Except.pure] at hr
            split at hr
            · cases hr; exact ns
            · cases hPos : decide (c.rc > 0) with
              | false => simp [hPos] at hr
              | true =>
                simp only [hPos, ↓reduceIte] at hr
                split at hr
                · cases hr
                  have hCEq : ({ c with rc := c.rc - 1 } : HeapCell .bits32) =
                      { object := c.object, rc := c.rc - 1, persistent := c.persistent, frozen := c.frozen } := by
                    cases c; simp only [HeapCell.mk.injEq, true_and]; exact hLv
                  rw [← hCEq]; exact noScalarFields_set_rc ns hAt hLv
                · have ns1 := noScalarFields_set_dead (c := c) (l := l) ns
                  rw [← Array.foldlM_toList] at hr
                  have go : ∀ (xs : List (Value .bits32)) (hA hB : Heap .bits32),
                      NoScalarFields hA → xs.foldlM (Spec.releaseAt d) hA = .ok hB → NoScalarFields hB := by
                    intro xs; induction xs with
                    | nil => intro hA hB nsA hEq; cases hEq; exact nsA
                    | cons u us ihL =>
                      intro hA hB nsA hF
                      simp only [List.foldlM_cons, bind, Except.bind] at hF
                      cases h1 : Spec.releaseAt d hA u with
                      | error _ => rw [h1] at hF; cases hF
                      | ok hM => rw [h1] at hF; exact ihL hM hB (ih nsA h1) hF
                  exact go c.object.fields.toList _ h' ns1 hr

private theorem foldlM_releaseAt_of_standsAll {d : Nat} :
    ∀ {stored fields : List (Value .bits32)} {h : Heap .bits32},
      StandsAll stored fields →
      (∀ v ∈ fields, ∀ sv, v ≠ .scalar sv) →
      stored.foldlM (Spec.releaseAt d) h = fields.foldlM (Spec.releaseAt d) h
  | [], [], _, .nil, _ => rfl
  | x :: xs, v :: vs, h, .cons hOne hRest, hNoSc => by
    simp only [List.foldlM_cons, bind, Except.bind]
    have hEq : Spec.releaseAt d h x = Spec.releaseAt d h v := by
      rcases hOne with rfl | ⟨rfl, hNone⟩
      · rfl
      · cases v with
        | erased => rfl
        | scalar sv => exact absurd rfl (hNoSc (.scalar sv) (List.mem_cons_self ..) sv)
        | object r => cases r with | tagged _ _ => cases d <;> simp [Spec.releaseAt] | heap _ => simp [Spec.Value.loc?] at hNone
    rw [hEq]
    cases Spec.releaseAt d h v with
    | error _ => rfl
    | ok h' => exact foldlM_releaseAt_of_standsAll hRest (fun u hu => hNoSc u (List.mem_cons_of_mem _ hu))

private theorem readUInt32_of_bytes_eq {m1 m2 : LinearMemory} {addr : Nat}
    (bytes : ∀ p, addr ≤ p → p < addr + 4 → m1.readByte p = m2.readByte p) :
    m1.readUInt32 addr = m2.readUInt32 addr := by
  unfold LinearMemory.readUInt32
  rw [bytes addr (by omega) (by omega),
    bytes (addr + 1) (by omega) (by omega),
    bytes (addr + 2) (by omega) (by omega),
    bytes (addr + 3) (by omega) (by omega)]

private theorem readClosureOwnedReferences_of_bytes_eq {s1 s2 : MemoryState} {w : Word32} :
    ∀ (start : Nat) (kinds : List Fir.Wasm.AbiKind),
      (∀ p, closureCaptureAddress w.value start ≤ p →
        p < closureCaptureAddress w.value (start + kinds.length) →
        s1.memory.readByte p = s2.memory.readByte p) →
      readClosureOwnedReferences s1 w start kinds = readClosureOwnedReferences s2 w start kinds
  | _, [], _ => rfl
  | start, k :: rest, bytes => by
    unfold readClosureOwnedReferences
    split
    · next hObj =>
      have hTy : k.valueType = Fir.Wasm.ValueType.i32 := by
        cases k <;> simp [Fir.Wasm.AbiKind.isObjectField] at hObj <;> rfl
      have hCap : s1.memory.readClosureCapture (closureCaptureAddress w.value start) k =
          s2.memory.readClosureCapture (closureCaptureAddress w.value start) k := by
        unfold LinearMemory.readClosureCapture
        rw [hTy]
        have hW : s1.memory.readWord32 (closureCaptureAddress w.value start) =
            s2.memory.readWord32 (closureCaptureAddress w.value start) := by
          unfold LinearMemory.readWord32
          rw [readUInt32_of_bytes_eq (fun p lo hi =>
            bytes p lo (by simp [closureCaptureAddress, captureSlotBytes] at hi ⊢; omega))]
        have hP : s1.memory.readUInt32 (closureCaptureAddress w.value start + 4) =
            s2.memory.readUInt32 (closureCaptureAddress w.value start + 4) :=
          readUInt32_of_bytes_eq (fun p lo hi =>
            bytes p (by omega) (by simp [closureCaptureAddress, captureSlotBytes] at hi ⊢; omega))
        rw [hW, hP]
      rw [hCap]
      cases liftMemory (s2.memory.readClosureCapture (closureCaptureAddress w.value start) k) with
      | error _ => rfl
      | ok lane =>
        cases lane with
        | word32 word =>
          simp only [bind, Except.bind]
          rw [readClosureOwnedReferences_of_bytes_eq (start + 1) rest (fun p lo hi =>
            bytes p (by simp [closureCaptureAddress, captureSlotBytes] at lo ⊢; omega)
              (by simp [closureCaptureAddress, captureSlotBytes] at hi ⊢; omega))]
        | _ => rfl
    · exact readClosureOwnedReferences_of_bytes_eq (start + 1) rest (fun p lo hi =>
        bytes p (by simp [closureCaptureAddress, captureSlotBytes] at lo ⊢; omega)
          (by simp [closureCaptureAddress, captureSlotBytes] at hi ⊢; omega))

private theorem pointsTo_mem_fields_of_standsAll {stored fields : List (Value .bits32)}
    (st : StandsAll stored fields) :
    ∀ u ∈ stored, ∀ x, pointsTo u x → u ∈ fields := by
  induction st with
  | nil => intro u hu; cases hu
  | cons hOne hRest ih =>
    intro u hu x pt
    rcases List.mem_cons.mp hu with rfl | hu'
    · rcases hOne with rfl | ⟨rfl, _⟩
      · exact List.mem_cons_self ..
      · cases pt
    · exact List.mem_cons_of_mem _ (ih u hu' x pt)

/-- Bidirectional agreement between `Spec.releaseAt` and `releaseFuel` on any
`HeapRel` + `CanonicalFrom 0` + `Numbers` + `Blocks (held ++ blocks)` +
`DeadClean` state: either BOTH fail with `.error`, or BOTH succeed with
preserved cursor, preserved `heapBytes`, and all invariants maintained. -/
private theorem releaseFuel_agrees {h₀ : Heap .bits32} {roots : Array (Value .bits32)} :
    ∀ (n : Nat) {held blocks : ReleasedBlockIndex} {depth fuel : Nat}
      {h : Heap .bits32} {s : MemoryState} {am : AddrMap}
      {v : Value .bits32} {a : Word32},
      (NoScalarFields h ∨ ∃ h', Spec.releaseAt depth h v = .ok h') →
      liveCount h ≤ n → liveCount h ≤ depth → liveCount h < fuel →
      HeapRel tables h s am → CanonicalFrom 0 h s am → Numbers h s am →
      Blocks (held ++ blocks) h s am → DeadClean h₀ h s am roots →
      SpecObjectRel am a v → (∀ x, pointsTo v x → Reachable h₀ roots x) →
      (∃ e₁ e₂, Spec.releaseAt depth h v = .error e₁ ∧
        releaseFuel tables.descriptors fuel (s, blocks) a true = .error e₂) ∨
      ∃ h' t rest, Spec.releaseAt depth h v = .ok h' ∧
        releaseFuel tables.descriptors fuel (s, blocks) a true = .ok (t, rest) ∧
        t.heapCursor = s.heapCursor ∧ liveCount h' ≤ liveCount h ∧
        HeapRel tables h' t am ∧ CanonicalFrom 0 h' t am ∧ Numbers h' t am ∧
        Blocks (held ++ rest) h' t am ∧ DeadClean h₀ h' t am roots ∧
        heapBytes h' = heapBytes h := by
  intro n
  induction n with
  | zero =>
    intro held blocks depth fuel h s am v a _ hN _ hFuel rel canon nums blk dc obj reachV
    cases obj with
    | erased =>
      refine .inr ⟨h, s, blocks, ?_, ?_, rfl, Nat.le_refl _, rel, canon, nums, blk, dc, rfl⟩
      · cases depth <;> rfl
      · cases fuel with
        | zero => omega
        | succ f => simp [releaseFuel, decrementReferenceOnceFuel, Word32.classify_zero, Except.map, pure, Except.pure]
    | tagged m fit =>
      refine .inr ⟨h, s, blocks, ?_, ?_, rfl, Nat.le_refl _, rel, canon, nums, blk, dc, rfl⟩
      · cases depth <;> rfl
      · cases fuel with
        | zero => omega
        | succ f => simp [releaseFuel, decrementReferenceOnceFuel, classify_encodeImmediate_bits32, Except.map, pure, Except.pure]
    | heap l a map heapClass =>
      have hDead : (∀ c, h[l]? = some c → c.live = false) ∧ (∀ hdr, s.readLiveHeader a ≠ .ok hdr) := by
        rcases dc.deadAt l (reachV l rfl) with ⟨c, hc, hlv⟩ | ⟨hd, ha⟩
        · have pos : 0 < liveCount h := by
            have := liveCount_markDead hc hlv; omega
          omega
        · exact ⟨hd, (ha a map).1⟩
      left
      have hSrc : ∃ e₁, Spec.releaseAt depth h (.object (.heap l)) = .error e₁ := by
        cases depth with
        | zero => exact ⟨_, rfl⟩
        | succ d =>
          cases hl : h[l]? with
          | none => exact ⟨.invalid, by simp [Spec.releaseAt, Spec.live, Spec.need, hl, Bind.bind, Except.bind]⟩
          | some c =>
            exact ⟨.invalid, by simp [Spec.releaseAt, Spec.live, Spec.need, Spec.ensure, hl, hDead.1 c hl, Bind.bind, Except.bind]⟩
      have hTgt : ∃ e₂, releaseFuel tables.descriptors fuel (s, blocks) a true = .error e₂ := by
        cases fuel with
        | zero => omega
        | succ f =>
          cases hr : s.readLiveHeader a with
          | ok hdr => exact absurd hr (hDead.2 hdr)
          | error err =>
            exact ⟨.ofMemory err, by simp [releaseFuel, decrementReferenceOnceFuel, heapClass, hr, liftMemory,
              Bind.bind, Except.bind, Except.map]⟩
      exact ⟨hSrc.choose, hTgt.choose, hSrc.choose_spec, hTgt.choose_spec⟩
  | succ n ih =>
    intro held blocks depth fuel h s am v a hMode hN hDepth hFuel rel canon nums blk dc obj reachV
    cases obj with
    | erased =>
      refine .inr ⟨h, s, blocks, ?_, ?_, rfl, Nat.le_refl _, rel, canon, nums, blk, dc, rfl⟩
      · cases depth <;> rfl
      · cases fuel with
        | zero => omega
        | succ f => simp [releaseFuel, decrementReferenceOnceFuel, Word32.classify_zero, Except.map, pure, Except.pure]
    | tagged m fit =>
      refine .inr ⟨h, s, blocks, ?_, ?_, rfl, Nat.le_refl _, rel, canon, nums, blk, dc, rfl⟩
      · cases depth <;> rfl
      · cases fuel with
        | zero => omega
        | succ f => simp [releaseFuel, decrementReferenceOnceFuel, classify_encodeImmediate_bits32, Except.map, pure, Except.pure]
    | heap l a map heapClass =>
      rcases dc.deadAt l (reachV l rfl) with ⟨c, cell, live⟩ | ⟨hDead, hAddr⟩
      · have pos : 0 < liveCount h := by
          have := liveCount_markDead cell live; omega
        cases depth with
        | zero => omega
        | succ d =>
          cases fuel with
          | zero => omega
          | succ f =>
            obtain ⟨hdr, read, _, ⟨pers, froz, rc⟩, body⟩ := rel.at_live cell live map
            have notProm := body.not_promoted read
            by_cases pf : c.persistent || c.frozen
            · have hpfH : hdr.persistent || hdr.isFrozen := by rw [pers, froz]; exact pf
              refine .inr ⟨h, s, blocks, ?_, ?_, rfl, Nat.le_refl _, rel, canon, nums, blk, dc, rfl⟩
              · simp [Spec.releaseAt, Spec.live, Spec.need, Spec.ensure, cell, live,
                  Bool.or_eq_true_iff.mp pf, Bind.bind, Except.bind, pure, Except.pure]
              · simp [releaseFuel, decrementReferenceOnceFuel, heapClass, read, notProm, hpfH, liftMemory,
                  Bind.bind, Except.bind, pure, Except.pure, Except.map]
            · have hpfC := Bool.or_eq_false_iff.mp (Bool.eq_false_iff.mpr pf)
              have hpH : hdr.persistent = false := pers.trans hpfC.1
              have hfH : hdr.isFrozen = false := froz.trans hpfC.2
              rcases rc with ⟨p, _⟩ | ⟨_, fr⟩ | ⟨_, _, posRc, fitsRc, eqRc⟩
              · rw [hpfC.1] at p; cases p
              · rw [hpfC.2] at fr; cases fr
              · by_cases big : c.rc > 1
                · have ne1 : (hdr.refCount != 1) = true := by
                    simp only [bne_iff_ne, ne_eq]
                    intro h1; have := congrArg UInt32.toNat h1; rw [eqRc] at this; simp at this; omega
                  have decPos : 1 ≤ c.rc - 1 := by omega
                  have decFit : c.rc - 1 ≤ stickyRefCountThreshold := by omega
                  have decExact : (UInt32.ofNat (hdr.refCount.toNat - 1)).toNat = c.rc - 1 := by
                    rw [eqRc]
                    exact UInt32.toNat_ofNat_of_lt' (Nat.lt_of_le_of_lt decFit stickyRefCountThreshold_lt_uint32_size)
                  have newRcRel : SpecRcRel { hdr with refCount := UInt32.ofNat (hdr.refCount.toNat - 1) }
                      { c with rc := c.rc - 1 } := by
                    refine ⟨pers, ?_, .inr (.inr ⟨hpfC.1, hpfC.2, decPos, decFit, decExact⟩)⟩
                    change Header.isFrozen _ = c.frozen
                    rw [hpfC.2, Header.isFrozen_eq_false_iff]
                    change (UInt32.ofNat (hdr.refCount.toNat - 1)).toNat ≤ stickyRefCountThreshold
                    rw [decExact]; exact decFit
                  obtain ⟨t₁, write, cur1, next1, free1⟩ :=
                    rel.update_with (Free.stable (blocks := held ++ blocks)) ⟨blk, canon, nums⟩
                      cell live map read (next := { c with rc := c.rc - 1 })
                      (new := { hdr with refCount := UInt32.ofNat (hdr.refCount.toNat - 1) })
                      (fun _ => ⟨rfl, rfl, newRcRel⟩) (fun _ p => Bool.noConfusion (hpH.symm.trans p))
                  have hDc1 := deadClean_update_live (next := { c with rc := c.rc - 1 })
                    (new := { hdr with refCount := UInt32.ofNat (hdr.refCount.toNat - 1) })
                    dc rel cell live map read live rfl rfl write
                  have hLiveEq : liveCount (h.setIfInBounds l { c with rc := c.rc - 1 }) = liveCount h :=
                    liveCount_update_live cell rfl
                  refine .inr ⟨h.setIfInBounds l { c with rc := c.rc - 1 }, t₁, blocks, ?_, ?_, cur1,
                    by omega, next1, free1.headers, free1.numbers, free1.blocks, hDc1, ?_⟩
                  · have hPosC : 0 < c.rc := by omega
                    simp [Spec.releaseAt, Spec.live, Spec.need, cell, Spec.ensure, live, hpfC.1, hpfC.2, hPosC, big,
                      Bind.bind, Except.bind, pure, Except.pure]
                  · have hNe0 : (hdr.refCount == 0) = false := by
                      simp only [beq_eq_false_iff_ne]
                      intro h0; have := congrArg UInt32.toNat h0; rw [eqRc] at this; simp at this; omega
                    have hGt1 : 1 < hdr.refCount.toNat := by omega
                    have write' : writeLiveHeader s a
                        { hdr with persistent := false, refCount := UInt32.ofNat (hdr.refCount.toNat - 1) } = .ok t₁ := by
                      rw [← hpH]; exact write
                    simp only [releaseFuel, decrementReferenceOnceFuel, heapClass, read, notProm, hpH, hfH,
                      ne1, hNe0, hGt1, Bool.or_false, Bool.false_or, Bool.false_eq_true, ↓reduceIte, liftMemory,
                      Bind.bind, Except.bind, Except.map, write']
                  · exact heapBytes_objects Array.size_setIfInBounds fun i ci hci => by
                      by_cases eq : l = i
                      · subst eq; rw [hci] at cell; cases cell
                        have lt := (Array.getElem?_eq_some_iff.mp hci).1
                        exact ⟨{ c with rc := c.rc - 1 }, by simp [lt], rfl⟩
                      · exact ⟨ci, by rwa [Array.getElem?_setIfInBounds_ne (h := eq)], rfl⟩
                · -- `c.rc = 1`: detach `l` and recursively release `c.object.fields` ↔ `words`
                  have hRc1 : c.rc = 1 := by omega
                  have hHdrRc1 : hdr.refCount = 1 := UInt32.toNat_inj.mp (by simpa using eqRc.trans hRc1)
                  obtain ⟨words, stored, owned, lenW, children, stands, _⟩ := body.owned read
                  let h₁ := h.setIfInBounds l { c with live := false, rc := 0 }
                  obtain ⟨s₁, marked, cur1, next1, free1⟩ :=
                    rel.update_with (Free.stable (blocks := held ++ blocks)) ⟨blk, canon, nums⟩
                      cell live map read (next := { c with live := false, rc := 0 }) (new := hdr.forRelease)
                      (fun imp => by cases imp) (fun imp => by cases imp)
                  have hDc1 := deadClean_detach dc rel cell live map read marked
                  have hCountLt : liveCount h₁ < liveCount h := liveCount_lt_of_detach cell live
                  let held' : ReleasedBlockIndex := held ++ [⟨a, hdr.allocationBytes.toNat⟩]
                  have hBlk1 : Blocks (held' ++ blocks) h₁ s₁ am :=
                    (blk.dead rel cell live map read rfl marked).perm (by simpa [held'] using List.perm_middle.symm)
                  have hChildReach : ∀ u ∈ c.object.fields.toList, ∀ x, pointsTo u x → Reachable h₀ roots x := by
                    intro u hu x pt
                    obtain ⟨c₀, hc₀, hl₀, ho₀⟩ := dc.sub l c cell live
                    exact .field (reachV l rfl) hc₀ hl₀ (by rw [← ho₀]; exact Array.mem_toList_iff.mp hu) pt
                  have foldGo : ∀ (us : List (Value .bits32)) (ws : List Word32)
                      (hA : Heap .bits32) (sA : MemoryState) (bA : ReleasedBlockIndex),
                      (NoScalarFields hA ∨ ∃ hEnd, us.foldlM (Spec.releaseAt d) hA = .ok hEnd) →
                      us.length = ws.length →
                      (∀ (i : Nat) w u, ws[i]? = some w → us[i]? = some u → SpecObjectRel am w u) →
                      (∀ u ∈ us, ∀ x, pointsTo u x → Reachable h₀ roots x) →
                      liveCount hA ≤ n → liveCount hA ≤ d → liveCount hA < f →
                      HeapRel tables hA sA am → CanonicalFrom 0 hA sA am → Numbers hA sA am →
                      Blocks (held' ++ bA) hA sA am → DeadClean h₀ hA sA am roots →
                      (∃ e₁ e₂, us.foldlM (Spec.releaseAt d) hA = .error e₁ ∧
                        ws.foldlM (fun r child => releaseFuel tables.descriptors f r child true) (sA, bA) = .error e₂) ∨
                      ∃ hB tB bB, us.foldlM (Spec.releaseAt d) hA = .ok hB ∧
                        ws.foldlM (fun r child => releaseFuel tables.descriptors f r child true) (sA, bA) = .ok (tB, bB) ∧
                        tB.heapCursor = sA.heapCursor ∧ liveCount hB ≤ liveCount hA ∧
                        HeapRel tables hB tB am ∧ CanonicalFrom 0 hB tB am ∧ Numbers hB tB am ∧
                        Blocks (held' ++ bB) hB tB am ∧ DeadClean h₀ hB tB am roots ∧
                        heapBytes hB = heapBytes hA := by
                    intro us
                    induction us with
                    | nil =>
                      intro ws hA sA bA _ len _ _ _ _ _ rA cA nA blkA dcA
                      cases ws with
                      | nil => exact .inr ⟨hA, sA, bA, rfl, rfl, rfl, Nat.le_refl _, rA, cA, nA, blkA, dcA, rfl⟩
                      | cons => simp at len
                    | cons u us ihL =>
                      intro ws hA sA bA hModeU len each reachU lcN lcD lcF rA cA nA blkA dcA
                      cases ws with
                      | nil => simp at len
                      | cons w ws =>
                        simp only [List.foldlM_cons, bind, Except.bind]
                        have hModeHead : NoScalarFields hA ∨ ∃ hM, Spec.releaseAt d hA u = .ok hM := by
                          rcases hModeU with nsA | ⟨hEnd, hEndOk⟩
                          · exact .inl nsA
                          · simp only [List.foldlM_cons, bind, Except.bind] at hEndOk
                            cases h1 : Spec.releaseAt d hA u with
                            | error _ => rw [h1] at hEndOk; cases hEndOk
                            | ok hM => exact .inr ⟨hM, rfl⟩
                        rcases ih (held := held') (blocks := bA) (depth := d) (fuel := f)
                            hModeHead lcN lcD lcF rA cA nA blkA dcA (each 0 w u rfl rfl)
                            (reachU u (List.mem_cons_self ..)) with
                          ⟨e1, e2, h1, h2⟩ | ⟨hM, tM, bM, h1, h2, curM, lcM, rM, cM, nM, blkM, dcM, bytesM⟩
                        · rw [h1, h2]; exact .inl ⟨e1, e2, rfl, rfl⟩
                        · rw [h1, h2]
                          have hModeTail : NoScalarFields hM ∨ ∃ hEnd, us.foldlM (Spec.releaseAt d) hM = .ok hEnd := by
                            rcases hModeU with nsA | ⟨hEnd, hEndOk⟩
                            · exact .inl (noScalarFields_releaseAt nsA h1)
                            · simp only [List.foldlM_cons, bind, Except.bind, h1] at hEndOk
                              exact .inr ⟨hEnd, hEndOk⟩
                          rcases ihL ws hM tM bM hModeTail (Nat.succ.inj len)
                              (fun i x y hx hy => each (i + 1) x y hx hy)
                              (fun u' hu' => reachU u' (List.mem_cons_of_mem _ hu'))
                              (Nat.le_trans lcM lcN) (Nat.le_trans lcM lcD) (Nat.lt_of_le_of_lt lcM lcF)
                              rM cM nM blkM dcM with
                            ⟨e1, e2, k1, k2⟩ | ⟨hB, tB, bB, k1, k2, curB, lcB, rB, cB, nB, blkB, dcB, bytesB⟩
                          · exact .inl ⟨e1, e2, k1, k2⟩
                          · exact .inr ⟨hB, tB, bB, k1, k2, curB.trans curM, Nat.le_trans lcB lcM,
                              rB, cB, nB, blkB, dcB, bytesB.trans bytesM⟩
                  have hChildReachStored : ∀ u ∈ stored, ∀ x, pointsTo u x → Reachable h₀ roots x :=
                    fun u hu x pt => hChildReach u (pointsTo_mem_fields_of_standsAll stands u hu x pt) x pt
                  have posB : decide (c.rc > 0) = true := decide_eq_true (by omega)
                  have notBig : ¬ c.rc > 1 := by omega
                  have hModeStored : NoScalarFields h₁ ∨ ∃ hEnd, stored.foldlM (Spec.releaseAt d) h₁ = .ok hEnd := by
                    rcases hMode with ns | ⟨hEnd, hEndOk⟩
                    · exact .inl (noScalarFields_set_dead ns)
                    · simp only [Spec.releaseAt, Spec.live, Spec.need, cell, Spec.ensure, live, pf, posB, notBig,
                        Bool.false_eq_true, ↓reduceIte, bind, Except.bind, pure, Except.pure, ← Array.foldlM_toList] at hEndOk
                      exact .inr ⟨hEnd, foldlM_stored (releaseAt_idle d) stands hEndOk⟩
                  rcases foldGo stored words h₁ s₁ blocks hModeStored (stands.length_eq.trans (by simpa using lenW.symm))
                      children hChildReachStored
                      (by omega) (by omega) (by omega)
                      next1 free1.headers free1.numbers hBlk1 hDc1 with
                    ⟨e1, e2, hE1, hE2⟩ | ⟨hB, tB, bB, hB1, hB2, curB, lcB, rB, cB, nB, blkB, dcB, bytesB⟩
                  · left
                    have hFoldEq : stored.foldlM (Spec.releaseAt d) h₁ =
                        c.object.fields.toList.foldlM (Spec.releaseAt d) h₁ := by
                      rcases hMode with ns | ⟨hEnd, hEndOk⟩
                      · exact foldlM_releaseAt_of_standsAll stands fun u hu => ns l c cell live u (Array.mem_toList_iff.mp hu)
                      · simp only [Spec.releaseAt, Spec.live, Spec.need, cell, Spec.ensure, live, pf, posB, notBig,
                          Bool.false_eq_true, ↓reduceIte, bind, Except.bind, pure, Except.pure, ← Array.foldlM_toList] at hEndOk
                        have hOkS := foldlM_stored (releaseAt_idle d) stands hEndOk
                        rw [hOkS] at hE1; cases hE1
                    have hSrcE : Spec.releaseAt (d + 1) h (.object (.heap l)) = .error e1 := by
                      simp only [Spec.releaseAt, Spec.live, Spec.need, cell, Spec.ensure, live, pf, posB, notBig,
                        Bool.false_eq_true, ↓reduceIte, bind, Except.bind, pure, Except.pure, ← Array.foldlM_toList]
                      exact hFoldEq.symm.trans hE1
                    have hTgtE : releaseFuel tables.descriptors (f + 1) (s, blocks) a true = .error e2 := by
                      have notNe1 : (hdr.refCount != 1) = false := by simp [hHdrRc1]
                      simp only [releaseFuel, heapClass, read, notProm, hpH, hfH, notNe1, Bool.or_false,
                        Bool.false_eq_true, ↓reduceIte, owned, marked, bind, Except.bind, hE2]
                    exact ⟨e1, e2, hSrcE, hTgtE⟩
                  · right
                    have hSrcOk : Spec.releaseAt (d + 1) h (.object (.heap l)) = .ok hB := by
                      rcases hMode with ns | ⟨hEnd, hEndOk⟩
                      · have hFoldEq := foldlM_releaseAt_of_standsAll (d := d) (h := h₁) stands
                          fun u hu => ns l c cell live u (Array.mem_toList_iff.mp hu)
                        simp only [Spec.releaseAt, Spec.live, Spec.need, cell, Spec.ensure, live, pf, posB, notBig,
                          Bool.false_eq_true, ↓reduceIte, bind, Except.bind, pure, Except.pure, ← Array.foldlM_toList]
                        exact hFoldEq.symm.trans hB1
                      · have hEndOk' := hEndOk
                        simp only [Spec.releaseAt, Spec.live, Spec.need, cell, Spec.ensure, live, pf, posB, notBig,
                          Bool.false_eq_true, ↓reduceIte, bind, Except.bind, pure, Except.pure, ← Array.foldlM_toList] at hEndOk'
                        have hOkS := foldlM_stored (releaseAt_idle d) stands hEndOk'
                        rw [hOkS] at hB1; cases hB1
                        exact hEndOk
                    have hTgtOk : releaseFuel tables.descriptors (f + 1) (s, blocks) a true = .ok (tB, bB.free a hdr) := by
                      have notNe1 : (hdr.refCount != 1) = false := by simp [hHdrRc1]
                      simp only [releaseFuel, heapClass, read, notProm, hpH, hfH, notNe1, Bool.or_false,
                        Bool.false_eq_true, ↓reduceIte, owned, marked, bind, Except.bind, pure, Except.pure, hB2]
                    have hBlkFinal : Blocks (held ++ bB.free a hdr) hB tB am := by
                      unfold ReleasedBlockIndex.free
                      split
                      · exact blkB.perm (by simp [held', List.append_assoc])
                      · exact blkB.sub (by simp [held'])
                    have hBytes1 : heapBytes h₁ = heapBytes h :=
                      heapBytes_objects Array.size_setIfInBounds fun i ci hci => by
                        by_cases eq : l = i
                        · subst eq; rw [hci] at cell; cases cell
                          have lt := (Array.getElem?_eq_some_iff.mp hci).1
                          exact ⟨{ c with live := false, rc := 0 }, array_getElem?_setIfInBounds_same h _ lt, rfl⟩
                        · exact ⟨ci, by rwa [Array.getElem?_setIfInBounds_ne (h := eq)], rfl⟩
                    exact ⟨hB, tB, bB.free a hdr, hSrcOk, hTgtOk, curB.trans cur1, by omega,
                      rB, cB, nB, hBlkFinal, dcB, bytesB.trans hBytes1⟩
      · left
        have hSrc : ∃ e₁, Spec.releaseAt depth h (.object (.heap l)) = .error e₁ := by
          cases depth with
          | zero => exact ⟨_, rfl⟩
          | succ d =>
            cases hl : h[l]? with
            | none => exact ⟨.invalid, by simp [Spec.releaseAt, Spec.live, Spec.need, hl, Bind.bind, Except.bind]⟩
            | some c =>
              exact ⟨.invalid, by simp [Spec.releaseAt, Spec.live, Spec.need, Spec.ensure, hl, hDead c hl, Bind.bind, Except.bind]⟩
        have hTgt : ∃ e₂, releaseFuel tables.descriptors fuel (s, blocks) a true = .error e₂ := by
          cases fuel with
          | zero => omega
          | succ f =>
            cases hr : s.readLiveHeader a with
            | ok hdr => exact absurd hr ((hAddr a map).1 hdr)
            | error err =>
              exact ⟨.ofMemory err, by simp [releaseFuel, decrementReferenceOnceFuel, heapClass, hr, liftMemory,
                Bind.bind, Except.bind, Except.map]⟩
        exact ⟨hSrc.choose, hTgt.choose, hSrc.choose_spec, hTgt.choose_spec⟩

private theorem liveCount_le_size (h : Heap .bits32) : liveCount h ≤ h.size := by
  unfold liveCount
  exact Nat.le_trans List.countP_le_length (by simp)

private theorem releaseAt_size :
    ∀ (d : Nat) {h h' : Heap .bits32} {v : Value .bits32},
      Spec.releaseAt d h v = .ok h' → h'.size = h.size := by
  intro d; induction d with
  | zero =>
    intro h h' v act
    cases v with
    | erased => cases act; rfl
    | scalar => cases act
    | object r => cases r with | tagged => cases act; rfl | heap => cases act
  | succ d ih =>
    intro h h' v act
    cases v with
    | erased => cases act; rfl
    | scalar => cases act
    | object r =>
      cases r with
      | tagged => cases act; rfl
      | heap j =>
        simp only [Spec.releaseAt, Spec.live, Spec.need, Spec.ensure, bind, Except.bind, pure, Except.pure] at act
        cases hj : h[j]? with
        | none => rw [hj] at act; cases act
        | some cj =>
          rw [hj] at act; dsimp only at act
          cases hlvj : cj.live with
          | false => simp [hlvj] at act
          | true =>
            simp only [hlvj, ↓reduceIte] at act
            by_cases pfj : cj.persistent || cj.frozen
            · simp only [pfj, ↓reduceIte, Except.ok.injEq] at act; subst act; rfl
            · simp only [pfj, Bool.false_eq_true, ↓reduceIte] at act
              by_cases posj : cj.rc > 0
              · simp only [posj, decide_true, ↓reduceIte] at act
                by_cases bigj : cj.rc > 1
                · simp only [bigj, ↓reduceIte, Except.ok.injEq] at act; subst act; exact Array.size_setIfInBounds
                · simp only [bigj, ↓reduceIte, ← Array.foldlM_toList] at act
                  have fl : ∀ (ws : List (Value .bits32)) (h1 h2 : Heap .bits32),
                      ws.foldlM (Spec.releaseAt d) h1 = .ok h2 → h2.size = h1.size := by
                    intro ws; induction ws with
                    | nil => intro _ _ e; cases e; rfl
                    | cons w ws ihW =>
                      intro h1 h2 e; simp only [List.foldlM_cons, bind, Except.bind] at e
                      cases st : Spec.releaseAt d h1 w with
                      | error => rw [st] at e; cases e
                      | ok mid => rw [st] at e; exact (ihW mid h2 e).trans (ih st)
                  exact (fl cj.object.fields.toList _ h' act).trans Array.size_setIfInBounds
              · simp [posj] at act

private theorem releaseAt_dead_stays_dead :
    ∀ (d : Nat) {h h' : Heap .bits32} {v : Value .bits32} {l : Location} {c c' : HeapCell .bits32},
      Spec.releaseAt d h v = .ok h' → h[l]? = some c → c.live = false →
      h'[l]? = some c' → c'.live = false := by
  intro d
  induction d with
  | zero =>
    intro h h' v l c c' hRel hC hDead hC'
    cases v with
    | erased => cases hRel; rw [hC] at hC'; cases Option.some.inj hC'; exact hDead
    | scalar => cases hRel
    | object r => cases r with
      | tagged => cases hRel; rw [hC] at hC'; cases Option.some.inj hC'; exact hDead
      | heap => simp [Spec.releaseAt] at hRel
  | succ d ih =>
    intro h h' v l c c' hRel hC hDead hC'
    cases v with
    | erased => cases hRel; rw [hC] at hC'; cases Option.some.inj hC'; exact hDead
    | scalar => cases hRel
    | object r =>
      cases r with
      | tagged => cases hRel; rw [hC] at hC'; cases Option.some.inj hC'; exact hDead
      | heap k =>
        simp only [Spec.releaseAt, Spec.live, Spec.need, Spec.ensure, bind, Except.bind, pure, Except.pure] at hRel
        cases hk : h[k]? with
        | none => rw [hk] at hRel; cases hRel
        | some ck =>
          rw [hk] at hRel; dsimp only at hRel
          cases hlv : ck.live with
          | false => simp [hlv] at hRel
          | true =>
            have kNeL : k ≠ l := by rintro rfl; rw [hC] at hk; cases hk; rw [hDead] at hlv; cases hlv
            simp only [hlv, ↓reduceIte] at hRel
            by_cases pf : ck.persistent || ck.frozen
            · simp only [pf, ↓reduceIte, Except.ok.injEq] at hRel
              subst hRel; rw [hC] at hC'; cases Option.some.inj hC'; exact hDead
            · simp only [pf, Bool.false_eq_true, ↓reduceIte] at hRel
              by_cases pos : ck.rc > 0
              · simp only [pos, decide_true, ↓reduceIte] at hRel
                by_cases big : ck.rc > 1
                · simp only [big, ↓reduceIte, Except.ok.injEq] at hRel
                  subst hRel; rw [Array.getElem?_setIfInBounds_ne (h := kNeL), hC] at hC'
                  cases Option.some.inj hC'; exact hDead
                · simp only [big, ↓reduceIte, ← Array.foldlM_toList] at hRel
                  have hC1 : (h.setIfInBounds k { ck with live := false, rc := 0 })[l]? = some c := by
                    rwa [Array.getElem?_setIfInBounds_ne (h := kNeL)]
                  have go : ∀ (us : List (Value .bits32)) (hA hB : Heap .bits32) (cA : HeapCell .bits32),
                      us.foldlM (Spec.releaseAt d) hA = .ok hB →
                      hA[l]? = some cA → cA.live = false → hB[l]? = some c' → c'.live = false := by
                    intro us; induction us with
                    | nil => intro hA hB cA hr ha hd hb; cases hr; rw [ha] at hb; cases Option.some.inj hb; exact hd
                    | cons u us ihL =>
                      intro hA hB cA hr ha hd hb
                      simp only [List.foldlM_cons, bind, Except.bind] at hr
                      cases hm : Spec.releaseAt d hA u with
                      | error => rw [hm] at hr; cases hr
                      | ok hM =>
                        rw [hm] at hr
                        cases hMl : hM[l]? with
                        | none =>
                          have hlt : l < hM.size := by
                            rw [releaseAt_size d hm]; exact (Array.getElem?_eq_some_iff.mp ha).1
                          exact absurd (Array.getElem?_eq_none_iff.mp hMl) (Nat.not_le_of_lt hlt)
                        | some cm => exact ihL hM hB cm hr hMl (ih hm ha hd hMl) hb
                  exact go ck.object.fields.toList _ h' c hRel hC1 hDead hC'
              · simp [pos] at hRel

private theorem releaseAt_exclusive_preserved :
    ∀ (d : Nat) {h h' : Heap .bits32} {v : Value .bits32} {l : Location} {c c' : HeapCell .bits32},
      Spec.releaseAt d h v = .ok h' → h[l]? = some c → c.exclusive = true →
      h'[l]? = some c' → c'.live = true → c' = c := by
  intro d
  induction d with
  | zero =>
    intro h h' v l c c' hRel hC _ hC' _
    cases v with
    | erased => cases hRel; rw [hC] at hC'; exact Option.some.inj hC'.symm
    | scalar => cases hRel
    | object r => cases r with
      | tagged => cases hRel; rw [hC] at hC'; exact Option.some.inj hC'.symm
      | heap => simp [Spec.releaseAt] at hRel
  | succ d ih =>
    intro h h' v l c c' hRel hC hEx hC' hLv'
    cases v with
    | erased => cases hRel; rw [hC] at hC'; exact Option.some.inj hC'.symm
    | scalar => cases hRel
    | object r =>
      cases r with
      | tagged => cases hRel; rw [hC] at hC'; exact Option.some.inj hC'.symm
      | heap k =>
        simp only [Spec.releaseAt, Spec.live, Spec.need, Spec.ensure, bind, Except.bind, pure, Except.pure] at hRel
        cases hk : h[k]? with
        | none => rw [hk] at hRel; cases hRel
        | some ck =>
          rw [hk] at hRel; dsimp only at hRel
          cases hlv : ck.live with
          | false => simp [hlv] at hRel
          | true =>
            simp only [hlv, ↓reduceIte] at hRel
            by_cases pf : ck.persistent || ck.frozen
            · simp only [pf, ↓reduceIte, Except.ok.injEq] at hRel
              subst hRel; rw [hC] at hC'; exact Option.some.inj hC'.symm
            · simp only [pf, Bool.false_eq_true, ↓reduceIte] at hRel
              by_cases pos : ck.rc > 0
              · simp only [pos, decide_true, ↓reduceIte] at hRel
                by_cases big : ck.rc > 1
                · simp only [big, ↓reduceIte, Except.ok.injEq] at hRel
                  subst hRel
                  by_cases eq : k = l
                  · subst eq; rw [hC] at hk; cases hk
                    simp only [HeapCell.exclusive, Bool.and_eq_true, beq_iff_eq] at hEx; omega
                  · rw [Array.getElem?_setIfInBounds_ne (h := eq), hC] at hC'; exact Option.some.inj hC'.symm
                · simp only [big, ↓reduceIte, ← Array.foldlM_toList] at hRel
                  have foldDead : ∀ (us : List (Value .bits32)) (hA hB : Heap .bits32) (cA : HeapCell .bits32),
                      us.foldlM (Spec.releaseAt d) hA = .ok hB →
                      hA[l]? = some cA → cA.live = false → hB[l]? = some c' → c'.live = false := by
                    intro us; induction us with
                    | nil => intro hA hB cA hr ha hd hb; cases hr; rw [ha] at hb; cases Option.some.inj hb; exact hd
                    | cons u us ihL =>
                      intro hA hB cA hr ha hd hb
                      simp only [List.foldlM_cons, bind, Except.bind] at hr
                      cases hm : Spec.releaseAt d hA u with
                      | error => rw [hm] at hr; cases hr
                      | ok hM =>
                        rw [hm] at hr
                        cases hMl : hM[l]? with
                        | none =>
                          have hlt : l < hM.size := by
                            rw [releaseAt_size d hm]; exact (Array.getElem?_eq_some_iff.mp ha).1
                          exact absurd (Array.getElem?_eq_none_iff.mp hMl) (Nat.not_le_of_lt hlt)
                        | some cm => exact ihL hM hB cm hr hMl (releaseAt_dead_stays_dead d hm ha hd hMl) hb
                  by_cases eq : k = l
                  · subst eq
                    have hDead1 : (h.setIfInBounds k { ck with live := false, rc := 0 })[k]? =
                        some { ck with live := false, rc := 0 } :=
                      array_getElem?_setIfInBounds_same h _ (Array.getElem?_eq_some_iff.mp hk).1
                    have := foldDead ck.object.fields.toList _ h' _ hRel hDead1 rfl hC'
                    rw [hLv'] at this; cases this
                  · have hC1 : (h.setIfInBounds k { ck with live := false, rc := 0 })[l]? = some c := by
                      rwa [Array.getElem?_setIfInBounds_ne (h := eq)]
                    have go : ∀ (us : List (Value .bits32)) (hA hB : Heap .bits32),
                        us.foldlM (Spec.releaseAt d) hA = .ok hB →
                        hA[l]? = some c → hB[l]? = some c' → c' = c := by
                      intro us; induction us with
                      | nil => intro hA hB hr ha hb; cases hr; rw [ha] at hb; exact Option.some.inj hb.symm
                      | cons u us ihL =>
                        intro hA hB hr ha hb
                        simp only [List.foldlM_cons, bind, Except.bind] at hr
                        cases hm : Spec.releaseAt d hA u with
                        | error => rw [hm] at hr; cases hr
                        | ok hM =>
                          rw [hm] at hr
                          cases hMl : hM[l]? with
                          | none =>
                            have hlt : l < hM.size := by
                              rw [releaseAt_size d hm]; exact (Array.getElem?_eq_some_iff.mp ha).1
                            exact absurd (Array.getElem?_eq_none_iff.mp hMl) (Nat.not_le_of_lt hlt)
                          | some cm =>
                            cases hlvm : cm.live with
                            | false =>
                              have := foldDead us hM hB cm hr hMl hlvm hb
                              rw [hLv'] at this; cases this
                            | true =>
                              have eqM := ih hm ha hEx hMl hlvm
                              subst eqM
                              exact ihL hM hB hr hMl hb
                    exact go ck.object.fields.toList _ h' hRel hC1 hC'
              · simp [pos] at hRel

/-- Full agreement between `Spec.release h v true none` and
`releaseOnce (s, s.released) a true tables.descriptors`. -/
private theorem releaseOnce_agrees {h₀ : Heap .bits32} {roots : Array (Value .bits32)}
    {v : Value .bits32}
    (hMode : NoScalarFields h ∨ ∃ h', Spec.release h v true none = .ok h')
    (rel : MemRel true tables h s am) (dc : DeadClean h₀ h s am roots)
    (obj : SpecObjectRel am a v)
    (reachV : ∀ x, pointsTo v x → Reachable h₀ roots x) :
    (∃ e₁ e₂, Spec.release h v true none = .error e₁ ∧
      releaseOnce (s, s.released) a true tables.descriptors = .error e₂) ∨
    ∃ h' t rest, Spec.release h v true none = .ok h' ∧
      releaseOnce (s, s.released) a true tables.descriptors = .ok (t, rest) ∧
      t.heapCursor = s.heapCursor ∧
      MemRel true tables h' { t with released := rest } am ∧
      DeadClean h₀ h' t am roots ∧
      heapBytes h' = heapBytes h := by
  have hFuel : liveCount h < s.heapCursor / headerBytes + 1 := Nat.lt_succ_of_le rel.1.liveCount_le_fuel
  have hModeAt : NoScalarFields h ∨ ∃ h', Spec.releaseAt h.size h v = .ok h' :=
    hMode.imp id fun ⟨h', ok⟩ => ⟨h', by simpa [Spec.release] using ok⟩
  rcases releaseFuel_agrees (held := []) (blocks := s.released) (liveCount h) hModeAt (Nat.le_refl _)
      (liveCount_le_size h) hFuel rel.1 rel.2.headers rel.2.numbers rel.2.blocks dc obj reachV with
    ⟨e1, e2, h1, h2⟩ | ⟨h', t, rest, h1, h2, cur, _, r', c', n', blk', dc', bytes⟩
  · exact .inl ⟨e1, e2, by simpa [Spec.release] using h1, h2⟩
  · exact .inr ⟨h', t, rest, by simpa [Spec.release] using h1, h2, cur,
      ⟨r'.withReleased rest, blk'.withReleased rest, c'.withReleased rest, n'⟩, dc', bytes⟩

/-- **Write/release commutativity for exclusive `Array.uset` / `Array.set`:**
When the displaced element `old` does not reach the mutated array `l` (always
true under `Ownership` / `Forest`), releasing `old` BEFORE overwriting slot
`idx` (the emitted Wasm order in `ResidentArray`) produces the exact same
`MemoryState` and `ReleasedBlockIndex` as overwriting slot `idx` first and then
releasing `old`. -/
theorem exclusiveSet_write_release_comm {h : Heap .bits32} {s : MemoryState} {am : AddrMap}
    {l : Location} {c : HeapCell .bits32} {xs : Array (Value .bits32)} {idx : Nat}
    {val : Value .bits32} {valWord oldWord : Word32}
    (rel : MemRel true tables h s am) (hLt : idx < xs.size)
    (cell : h[l]? = some c) (live : c.live = true) (obj : c.object = .array xs)
    (map : am l = some a)
    (oldRead : s.memory.readWord32 (a.value + headerBytes + Fir.Wasm.Concrete.target.semanticSlotBytes * idx) = .ok oldWord)
    (oldRel : SpecObjectRel am oldWord xs[idx])
    (valRel : SpecObjectRel am valWord val)
    (noReach : ¬ Reachable h #[xs[idx]] l)
    {h₁ h₂ : Heap .bits32}
    (hRelPre : Spec.release h xs[idx] true none = .ok h₁)
    (hRelPost : Spec.release (h.setIfInBounds l { c with object := .array (xs.set idx val hLt) }) xs[idx] true none = .ok h₂) :
    ∃ sW sR sWR sRW blocks1 blocks2,
      writeResidentArrayElementRaw s a idx valWord = .ok sW ∧
      releaseOnce (sW, s.released) oldWord true tables.descriptors = .ok (sWR, blocks1) ∧
      releaseOnce (s, s.released) oldWord true tables.descriptors = .ok (sR, blocks2) ∧
      writeResidentArrayElementRaw sR a idx valWord = .ok sRW ∧
      sWR.memory = sRW.memory ∧ sWR.heapCursor = sRW.heapCursor ∧ blocks1 = blocks2 := by
  -- Both `releaseOnce` runs touch only cells reachable from `xs[idx]` (all disjoint from `a`),
  -- while `writeResidentArrayElementRaw` touches only the 4 bytes of slot `idx` inside `a`!
  obtain ⟨hdr, read, limit, _, body⟩ := rel.1.at_live cell live map
  simp only [ObjectRel, obj] at body
  obtain ⟨kind, marker, szEq, capLe, res0, allocB, elems⟩ := body
  let off := a.value + headerBytes + Fir.Wasm.Concrete.target.semanticSlotBytes * idx
  have offInBounds : off + 3 < s.memory.size := by
    have aligned := align8_ge (headerBytes + Fir.Wasm.Concrete.target.semanticSlotBytes * hdr.aux2.toNat)
    have top := rel.1.frontier.cursorInBounds
    simp only [off, residentArrayAllocationBytes, Fir.Wasm.Concrete.target] at allocB aligned ⊢
    omega
  obtain ⟨memW, wMem, wSz, rW0, rW1, rW2, rW3, wFrame⟩ :=
    LinearMemory.writeUInt32_spec s.memory off (UInt32.ofNat valWord.value) offInBounds
  let sW : MemoryState := { s with memory := memW }
  have hWrite1 : writeResidentArrayElementRaw s a idx valWord = .ok sW := by
    have hcA := (MemoryState.PrefixExtension.readLiveHeader_facts s a hdr read).1
    have hArrHdr := readResidentArrayHeader_of_facts hcA read kind marker res0 (by rw [szEq]; exact capLe) allocB
    unfold writeResidentArrayElementRaw LinearMemory.writeWord32
    rw [hArrHdr]
    simp only [szEq, hLt, ↓reduceIte, liftMemory, Bind.bind, Except.bind, pure, Except.pure,
      show a.value + headerBytes + Fir.Wasm.Concrete.target.semanticSlotBytes * idx = off from rfl, wMem]
    rfl
  have hWrites : WritesOnly s sW (a.value + headerBytes) (a.value + hdr.allocationBytes.toNat) := by
    have aligned := align8_ge (headerBytes + Fir.Wasm.Concrete.target.semanticSlotBytes * hdr.aux2.toNat)
    have inside : off + 4 ≤ a.value + hdr.allocationBytes.toNat := by
      simp only [off, residentArrayAllocationBytes, Fir.Wasm.Concrete.target] at allocB aligned ⊢; omega
    exact ⟨rfl, wSz, fun x out => wFrame x (by omega) (by omega) (by omega) (by omega)⟩
  have hMemW : MemRel true tables (h.setIfInBounds l { c with object := .array (xs.set idx val hLt) }) sW am := by
    refine memRel_array_inPlace_same rel cell live obj map read hWrites rfl (Array.size_set ..) fun i x hx => ?_
    have ltI : i < xs.size := by have := (Array.getElem?_eq_some_iff.mp hx).1; simpa using this
    by_cases eq : i = idx
    · subst eq
      rw [Array.getElem?_set_self hLt] at hx; cases hx
      exact ⟨valWord, LinearMemory.readWord32_of_writeWord32_eq_ok s.memory memW off valWord offInBounds wMem, valRel⟩
    · rw [Array.getElem?_set_ne hLt (Ne.symm eq)] at hx
      obtain ⟨w, hw, hobj⟩ := elems i x hx
      refine ⟨w, ?_, hobj⟩
      unfold LinearMemory.readWord32 at hw ⊢
      rw [LinearMemory.readUInt32_of_writeUInt32_eq_ok_other s.memory memW off _ _ offInBounds wMem (by
        simp only [off, Fir.Wasm.Concrete.target]; omega)]
      exact hw
  obtain ⟨sWR, blocks1, hRelWR, curWR, _, _, _⟩ :=
    hMemW.1.dec_blocks (Free.stable (blocks := s.released)) hMemW.2 hMemW.2.blocks oldRel hRelPost
  obtain ⟨sR, blocks2, hRelR, curR, relR, _, _⟩ :=
    rel.1.dec_blocks (Free.stable (blocks := s.released)) rel.2 rel.2.blocks oldRel hRelPre
  have hCellKeep : h₁[l]? = some c := by
    have := release_frame hRelPre noReach
    rw [this, cell]
  obtain ⟨hdrR, readR, limitR, _, bodyR⟩ := relR.at_live hCellKeep live map
  simp only [ObjectRel, obj] at bodyR
  obtain ⟨kindR, markerR, szEqR, capLeR, res0R, allocBR, _⟩ := bodyR
  have offInBoundsR : off + 3 < sR.memory.size := by
    have aligned := align8_ge (headerBytes + Fir.Wasm.Concrete.target.semanticSlotBytes * hdrR.aux2.toNat)
    have top := relR.frontier.cursorInBounds
    simp only [off, residentArrayAllocationBytes, Fir.Wasm.Concrete.target] at allocBR aligned ⊢
    omega
  obtain ⟨memRW, wMemR, wSzR, rRW0, rRW1, rRW2, rRW3, wFrameR⟩ :=
    LinearMemory.writeUInt32_spec sR.memory off (UInt32.ofNat valWord.value) offInBoundsR
  let sRW : MemoryState := { sR with memory := memRW }
  have hWrite2 : writeResidentArrayElementRaw sR a idx valWord = .ok sRW := by
    have hcA := (MemoryState.PrefixExtension.readLiveHeader_facts sR a hdrR readR).1
    have hArrHdrR := readResidentArrayHeader_of_facts hcA readR kindR markerR res0R (by rw [szEqR]; exact capLeR) allocBR
    unfold writeResidentArrayElementRaw LinearMemory.writeWord32
    rw [hArrHdrR]
    simp only [szEqR, hLt, ↓reduceIte, liftMemory, Bind.bind, Except.bind, pure, Except.pure,
      show a.value + headerBytes + Fir.Wasm.Concrete.target.semanticSlotBytes * idx = off from rfl, wMemR]
    rfl
  have commFuel : ∀ (depth fuel : Nat) (hA hB hA' hB' : Heap .bits32) (sA sB : MemoryState) (bA : ReleasedBlockIndex)
      (w : Word32) (v : Value .bits32) (tA tB : MemoryState) (b1 b2 : ReleasedBlockIndex),
      HeapRel tables hA sA am → HeapRel tables hB sB am →
      hA[l]? = some c → hB[l]? = some { c with object := .array (xs.set idx val hLt) } →
      SpecObjectRel am w v → ¬ Reachable hA #[v] l →
      (∀ x, x ≠ l → hB[x]? = hA[x]?) →
      Spec.releaseAt depth hA v = .ok hA' → Spec.releaseAt depth hB v = .ok hB' →
      sB.heapCursor = sA.heapCursor → sB.memory.size = sA.memory.size →
      (∀ p, (p < off ∨ off + 4 ≤ p) → sB.memory.readByte p = sA.memory.readByte p) →
      (∀ p, off ≤ p → p < off + 4 → sB.memory.readByte p = memW.readByte p) →
      releaseFuel tables.descriptors fuel (sA, bA) w true = .ok (tA, b1) →
      releaseFuel tables.descriptors fuel (sB, bA) w true = .ok (tB, b2) →
      HeapRel tables hA' tA am ∧ HeapRel tables hB' tB am ∧
      hA'[l]? = some c ∧ hB'[l]? = some { c with object := .array (xs.set idx val hLt) } ∧
      (∀ x, x ≠ l → hB'[x]? = hA'[x]?) ∧
      b1 = b2 ∧ tA.heapCursor = sA.heapCursor ∧ tB.heapCursor = sB.heapCursor ∧
      tA.memory.size = sA.memory.size ∧ tB.memory.size = tA.memory.size ∧
      (∀ p, (p < off ∨ off + 4 ≤ p) → tB.memory.readByte p = tA.memory.readByte p) ∧
      (∀ p, off ≤ p → p < off + 4 → tB.memory.readByte p = memW.readByte p) := by
    intro depth
    induction depth with
    | zero =>
      intro fuel hA hB hA' hB' sA sB bA w v tA tB b1 b2 relA relB hAL hBL objV _ eqAB s1 s2 curEq szEqB outEq inEq r1 r2
      cases objV with
      | erased =>
        cases s1; cases s2
        cases fuel with
        | zero =>
          simp [releaseFuel, decrementReferenceOnceFuel, Word32.classify_zero] at r1 r2
          cases r1; cases r2; exact ⟨relA, relB, hAL, hBL, eqAB, rfl, rfl, rfl, rfl, szEqB, outEq, inEq⟩
        | succ f =>
          simp [releaseFuel, decrementReferenceOnceFuel, Word32.classify_zero] at r1 r2
          cases r1; cases r2; exact ⟨relA, relB, hAL, hBL, eqAB, rfl, rfl, rfl, rfl, szEqB, outEq, inEq⟩
      | tagged =>
        cases s1; cases s2
        cases fuel with
        | zero =>
          simp [releaseFuel, decrementReferenceOnceFuel, classify_encodeImmediate_bits32] at r1 r2
          cases r1; cases r2; exact ⟨relA, relB, hAL, hBL, eqAB, rfl, rfl, rfl, rfl, szEqB, outEq, inEq⟩
        | succ f =>
          simp [releaseFuel, decrementReferenceOnceFuel, classify_encodeImmediate_bits32] at r1 r2
          cases r1; cases r2; exact ⟨relA, relB, hAL, hBL, eqAB, rfl, rfl, rfl, rfl, szEqB, outEq, inEq⟩
      | heap => simp [Spec.releaseAt] at s1
    | succ d ih =>
      intro fuel hA hB hA' hB' sA sB bA w v tA tB b1 b2 relA relB hAL hBL objV farA eqAB s1 s2 curEq szEqB outEq inEq r1 r2
      cases objV with
      | erased =>
        cases s1; cases s2
        cases fuel <;> (
          simp [releaseFuel, decrementReferenceOnceFuel, Word32.classify_zero] at r1 r2
          cases r1; cases r2; exact ⟨relA, relB, hAL, hBL, eqAB, rfl, rfl, rfl, rfl, szEqB, outEq, inEq⟩)
      | tagged =>
        cases s1; cases s2
        cases fuel <;> (
          simp [releaseFuel, decrementReferenceOnceFuel, classify_encodeImmediate_bits32] at r1 r2
          cases r1; cases r2; exact ⟨relA, relB, hAL, hBL, eqAB, rfl, rfl, rfl, rfl, szEqB, outEq, inEq⟩)
      | heap k w mapK hcK =>
        cases fuel with
        | zero =>
          simp only [Spec.releaseAt, Spec.live, Spec.need, Spec.ensure, bind, Except.bind, pure, Except.pure] at s1
          cases hAk : hA[k]? with
          | none => rw [hAk] at s1; cases s1
          | some ck =>
            rw [hAk] at s1; dsimp only at s1
            cases hlvK : ck.live with
            | false => simp [hlvK] at s1
            | true =>
              obtain ⟨hdrK, readA, _, _, bodyK⟩ := relA.at_live hAk hlvK mapK
              have notProm := bodyK.not_promoted readA
              simp [releaseFuel, decrementReferenceOnceFuel, hcK, readA, notProm, liftMemory,
                Bind.bind, Except.bind, Except.map, throw, throwThe, MonadExceptOf.throw] at r1
        | succ f =>
          have rootK : Reachable hA #[.object (.heap k)] k := .root (Array.mem_singleton.mpr rfl) rfl
          have kNeL : k ≠ l := fun e => farA (e ▸ rootK)
          simp only [Spec.releaseAt, Spec.live, Spec.need, Spec.ensure, bind, Except.bind, pure, Except.pure] at s1 s2
          cases hAk : hA[k]? with
          | none => rw [hAk] at s1; cases s1
          | some ck =>
            rw [hAk] at s1; dsimp only at s1
            have hBk : hB[k]? = some ck := (eqAB k kNeL).trans hAk
            rw [hBk] at s2; dsimp only at s2
            cases hlvK : ck.live with
            | false => rw [hlvK] at s1; cases s1
            | true =>
              simp only [hlvK, ↓reduceIte] at s1 s2
              obtain ⟨hdrK, readA, limitA, ⟨persK, frozK, rcK⟩, bodyK⟩ := relA.at_live hAk hlvK mapK
              obtain ⟨hdrLA, readLA, _, _, bodyLA⟩ := relA.at_live hAL live map
              have disjKL := relA.disjoint k l ck c w a hdrK hdrLA kNeL hAk hlvK hAL live mapK map readA readLA
              have hAllocLA : hdrLA.allocationBytes.toNat = residentArrayAllocationBytes hdrLA.aux2.toNat := by
                simp only [ObjectRel, obj] at bodyLA; exact bodyLA.2.2.2.2.2.1
              have hSzLA : hdrLA.aux1.toNat = xs.size := by simp only [ObjectRel, obj] at bodyLA; exact bodyLA.2.2.1
              have hCapLA : xs.size ≤ hdrLA.aux2.toNat := by simp only [ObjectRel, obj] at bodyLA; exact bodyLA.2.2.2.1
              have offInLA : a.value + headerBytes ≤ off ∧ off + 4 ≤ a.value + hdrLA.allocationBytes.toNat := by
                have al := align8_ge (headerBytes + Fir.Wasm.Concrete.target.semanticSlotBytes * hdrLA.aux2.toNat)
                simp only [off, residentArrayAllocationBytes, Fir.Wasm.Concrete.target] at hAllocLA al ⊢; omega
              have wDisjOff : w.value + hdrK.allocationBytes.toNat ≤ off ∨ off + 4 ≤ w.value := by omega
              have readB : sB.readLiveHeader w = .ok hdrK := by
                have small := (MemoryState.PrefixExtension.readLiveHeader_facts sA w hdrK readA).2.2.2.1
                exact readLiveHeader_of_bytes_eq (Nat.le_of_eq szEqB.symm) readA fun p lo hi => outEq p (by omega)
              have notProm := bodyK.not_promoted readA
              by_cases pf : ck.persistent || ck.frozen
              · have hpfH : hdrK.persistent || hdrK.isFrozen := by rw [persK, frozK]; exact pf
                simp only [pf, ↓reduceIte, Except.ok.injEq] at s1 s2
                subst s1; subst s2
                simp only [releaseFuel, decrementReferenceOnceFuel, hcK, readA, readB, notProm, hpfH,
                  Bool.false_or, Bool.true_or, ↓reduceIte, liftMemory, bind, Except.bind, pure, Except.pure,
                  Except.map] at r1 r2
                obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Except.ok.inj r1)
                obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Except.ok.inj r2)
                exact ⟨relA, relB, hAL, hBL, eqAB, rfl, rfl, rfl, rfl, szEqB, outEq, inEq⟩
              · have hpfC := Bool.or_eq_false_iff.mp (Bool.eq_false_iff.mpr pf)
                have hpH : hdrK.persistent = false := persK.trans hpfC.1
                have hfH : hdrK.isFrozen = false := frozK.trans hpfC.2
                simp only [pf, Bool.false_eq_true, ↓reduceIte] at s1 s2
                rcases rcK with ⟨p, _⟩ | ⟨_, fr⟩ | ⟨_, _, posRc, fitsRc, eqRc⟩
                · rw [hpfC.1] at p; cases p
                · rw [hpfC.2] at fr; cases fr
                · have posB : decide (ck.rc > 0) = true := decide_eq_true (by omega)
                  simp only [posB, ↓reduceIte] at s1 s2
                  by_cases big : ck.rc > 1
                  · simp only [big, ↓reduceIte, Except.ok.injEq] at s1 s2
                    subst s1; subst s2
                    have ne1 : (hdrK.refCount != 1) = true := by
                      simp only [bne_iff_ne, ne_eq]
                      intro h1; have := congrArg UInt32.toNat h1; rw [eqRc] at this; simp at this; omega
                    have hNe0 : (hdrK.refCount == 0) = false := by
                      simp only [beq_eq_false_iff_ne]
                      intro h0; have := congrArg UInt32.toNat h0; rw [eqRc] at this; simp at this; omega
                    have hGt1 : 1 < hdrK.refCount.toNat := by omega
                    have decPos : 1 ≤ ck.rc - 1 := by omega
                    have decFit : ck.rc - 1 ≤ stickyRefCountThreshold := by omega
                    have decExact : (UInt32.ofNat (hdrK.refCount.toNat - 1)).toNat = ck.rc - 1 := by
                      rw [eqRc]
                      exact UInt32.toNat_ofNat_of_lt' (Nat.lt_of_le_of_lt decFit stickyRefCountThreshold_lt_uint32_size)
                    have newRcRel : SpecRcRel { hdrK with refCount := UInt32.ofNat (hdrK.refCount.toNat - 1) } { ck with rc := ck.rc - 1 } := by
                      refine ⟨persK, ?_, .inr (.inr ⟨hpfC.1, hpfC.2, decPos, decFit, decExact⟩)⟩
                      change Header.isFrozen _ = ck.frozen
                      rw [hpfC.2, Header.isFrozen_eq_false_iff]
                      change (UInt32.ofNat (hdrK.refCount.toNat - 1)).toNat ≤ stickyRefCountThreshold
                      rw [decExact]; exact decFit
                    obtain ⟨tA', wA, curA, relA'⟩ := relA.update_header hAk hlvK mapK readA
                      (next := { ck with rc := ck.rc - 1 }) (new := { hdrK with refCount := UInt32.ofNat (hdrK.refCount.toNat - 1) })
                      (fun _ => ⟨rfl, rfl, newRcRel⟩)
                    obtain ⟨tB', wB, curB, relB'⟩ := relB.update_header hBk hlvK mapK readB
                      (next := { ck with rc := ck.rc - 1 }) (new := { hdrK with refCount := UInt32.ofNat (hdrK.refCount.toNat - 1) })
                      (fun _ => ⟨rfl, rfl, newRcRel⟩)
                    simp only [releaseFuel, decrementReferenceOnceFuel, hcK, readA, readB, notProm, hpH, hfH,
                      ne1, hNe0, hGt1, Bool.or_false, Bool.false_or, ↓reduceIte, liftMemory,
                      Bind.bind, Except.bind, pure, Except.pure, Except.map] at r1 r2
                    have wA' : writeLiveHeader sA w { hdrK with persistent := false, refCount := UInt32.ofNat (hdrK.refCount.toNat - 1) } = .ok tA' := by
                      rw [← hpH]; exact wA
                    have wB' : writeLiveHeader sB w { hdrK with persistent := false, refCount := UInt32.ofNat (hdrK.refCount.toNat - 1) } = .ok tB' := by
                      rw [← hpH]; exact wB
                    rw [wA'] at r1; rw [wB'] at r2
                    obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Except.ok.inj r1)
                    obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Except.ok.inj r2)
                    have small := (MemoryState.PrefixExtension.readLiveHeader_facts sA w hdrK readA).2.2.2.1
                    have bA' : w.value + headerBytes ≤ sA.memory.size := by
                      have := relA.frontier.cursorInBounds; omega
                    have bB' : w.value + headerBytes ≤ sB.memory.size := by rw [szEqB]; exact bA'
                    obtain ⟨mA, hmA, _⟩ := Header.write_spec sA.memory w { hdrK with refCount := UInt32.ofNat (hdrK.refCount.toNat - 1) } bA'
                    obtain ⟨mB, hmB, _⟩ := Header.write_spec sB.memory w { hdrK with refCount := UInt32.ofNat (hdrK.refCount.toNat - 1) } bB'
                    unfold writeLiveHeader at wA wB; rw [hmA] at wA; rw [hmB] at wB; cases wA; cases wB
                    have szA := Header.write_preserves_size _ _ _ _ bA' hmA
                    have szB := Header.write_preserves_size _ _ _ _ bB' hmB
                    have hCellEq : ({ ck with rc := ck.rc - 1 } : HeapCell .bits32) =
                        { object := ck.object, rc := ck.rc - 1, persistent := ck.persistent, frozen := ck.frozen } := by
                      cases ck; simp only [HeapCell.mk.injEq, true_and]; exact hlvK
                    rw [hCellEq] at relA' relB'
                    refine ⟨relA', relB', by rwa [Array.getElem?_setIfInBounds_ne (h := kNeL)],
                      by rwa [Array.getElem?_setIfInBounds_ne (h := kNeL)], ?_, rfl, curA, curB, szA,
                      by rw [szB, szA, szEqB], fun p hp => ?_, fun p lo hi => ?_⟩
                    · intro x hxL
                      by_cases eqX : k = x
                      · subst eqX
                        rw [array_getElem?_setIfInBounds_same hA _ (Array.getElem?_eq_some_iff.mp hAk).1,
                          array_getElem?_setIfInBounds_same hB _ (Array.getElem?_eq_some_iff.mp hBk).1]
                      · rw [Array.getElem?_setIfInBounds_ne (h := eqX), Array.getElem?_setIfInBounds_ne (h := eqX)]
                        exact eqAB x hxL
                    · by_cases inW : w.value ≤ p ∧ p < w.value + headerBytes
                      · exact Header.readByte_of_write_eq_both sB.memory sA.memory mB mA w
                          { hdrK with refCount := UInt32.ofNat (hdrK.refCount.toNat - 1) } p bB' bA' hmB hmA inW.1 inW.2
                      · have outW : p < w.value ∨ w.value + headerBytes ≤ p := by omega
                        rw [Header.readByte_of_write_eq_ok_other _ _ _ _ p bB' hmB outW,
                          Header.readByte_of_write_eq_ok_other _ _ _ _ p bA' hmA outW, outEq p hp]
                    · have outW : p < w.value ∨ w.value + headerBytes ≤ p := by omega
                      rw [Header.readByte_of_write_eq_ok_other _ _ _ _ p bB' hmB outW, inEq p lo hi]
                  · -- `ck.rc = 1`: detach `k` and fold over children
                    have hRc1 : ck.rc = 1 := by omega
                    have hHdrRc1 : hdrK.refCount = 1 := UInt32.toNat_inj.mp (by simpa using eqRc.trans hRc1)
                    have notNe1 : (hdrK.refCount != 1) = false := by simp [hHdrRc1]
                    simp only [big, ↓reduceIte, ← Array.foldlM_toList] at s1 s2
                    simp only [releaseFuel, hcK, readA, readB, notProm, hpH, hfH, notNe1, Bool.or_false,
                      Bool.false_eq_true, ↓reduceIte, bind, Except.bind, pure, Except.pure] at r1 r2
                    obtain ⟨wordsA, storedA, ownedA, lenA, childrenA, standsA, hKindA⟩ := bodyK.owned readA
                    have ownedB : readOwnedReferences sB w hdrK tables.descriptors = .ok wordsA := by
                      obtain ⟨hdrKB, readKB, _, _, bodyKB⟩ := relB.at_live hBk hlvK mapK
                      cases readB.symm.trans readKB
                      obtain ⟨wordsB, storedB, ownedB', lenB, childrenB, _, hKindB⟩ := bodyKB.owned readB
                      rcases hKindA with hEqA | ⟨fCl, arCl, xsCl, hClo⟩
                      · rcases hKindB with hEqB | ⟨_, _, _, hCloB⟩
                        · have eqW : wordsB = wordsA := by
                            apply List.ext_getElem?
                            intro i
                            by_cases hi : i < ck.object.fields.size
                            · have hFA : ck.object.fields.toList[i]? = some ck.object.fields[i] := by
                                rw [List.getElem?_eq_getElem (by simpa using hi)]; simp
                              have hLA : i < wordsA.length := by omega
                              have hLB : i < wordsB.length := by omega
                              rw [List.getElem?_eq_getElem hLB, List.getElem?_eq_getElem hLA]
                              congr 1
                              exact specObjectRel_unique
                                (childrenB i _ _ (List.getElem?_eq_getElem hLB) (hEqB ▸ hFA))
                                (childrenA i _ _ (List.getElem?_eq_getElem hLA) (hEqA ▸ hFA))
                            · rw [List.getElem?_eq_none (by omega), List.getElem?_eq_none (by omega)]
                          rwa [← eqW]
                        · have hCloObj := bodyK
                          simp only [ObjectRel, hCloB] at hCloObj
                          obtain ⟨hKCl, _, _, _, hAllocCl, kinds, hDescCl, _, hSzCl, _⟩ := hCloObj
                          have hSameOwned : readOwnedReferences sB w hdrK tables.descriptors =
                              readOwnedReferences sA w hdrK tables.descriptors := by
                            unfold readOwnedReferences
                            rw [hKCl]; dsimp only; rw [hDescCl]
                            simp only [Bind.bind, Except.bind]
                            rw [readClosureOwnedReferences_of_bytes_eq (w := w) 0 kinds.toList fun p lo hi => by
                              simp only [closureCaptureAddress, Nat.zero_add, captureSlotBytes, Array.length_toList] at lo hi
                              exact outEq p (by omega)]
                          rw [hSameOwned, ownedA]
                      · have hCloObj := bodyK
                        simp only [ObjectRel, hClo] at hCloObj
                        obtain ⟨hKCl, _, _, _, hAllocCl, kinds, hDescCl, _, hSzCl, _⟩ := hCloObj
                        have hSameOwned : readOwnedReferences sB w hdrK tables.descriptors =
                            readOwnedReferences sA w hdrK tables.descriptors := by
                          unfold readOwnedReferences
                          rw [hKCl]; dsimp only; rw [hDescCl]
                          simp only [Bind.bind, Except.bind]
                          rw [readClosureOwnedReferences_of_bytes_eq (w := w) 0 kinds.toList fun p lo hi => by
                            simp only [closureCaptureAddress, Nat.zero_add, captureSlotBytes, Array.length_toList] at lo hi
                            exact outEq p (by omega)]
                        rw [hSameOwned, ownedA]
                    rw [ownedA] at r1; rw [ownedB] at r2
                    obtain ⟨sA1, wA, curA1, relA1⟩ := relA.update_header hAk hlvK mapK readA
                      (next := { ck with live := false, rc := 0 }) (new := hdrK.forRelease) (fun h => by cases h)
                    obtain ⟨sB1, wB, curB1, relB1⟩ := relB.update_header hBk hlvK mapK readB
                      (next := { ck with live := false, rc := 0 }) (new := hdrK.forRelease) (fun h => by cases h)
                    rw [wA] at r1; rw [wB] at r2
                    have small := (MemoryState.PrefixExtension.readLiveHeader_facts sA w hdrK readA).2.2.2.1
                    have bA' : w.value + headerBytes ≤ sA.memory.size := by
                      have := relA.frontier.cursorInBounds; omega
                    have bB' : w.value + headerBytes ≤ sB.memory.size := by rw [szEqB]; exact bA'
                    obtain ⟨mA, hmA, _⟩ := Header.write_spec sA.memory w hdrK.forRelease bA'
                    obtain ⟨mB, hmB, _⟩ := Header.write_spec sB.memory w hdrK.forRelease bB'
                    unfold writeLiveHeader at wA wB; rw [hmA] at wA; rw [hmB] at wB
                    have eqSA1 : sA1 = { sA with memory := mA } := (Except.ok.inj wA).symm
                    have eqSB1 : sB1 = { sB with memory := mB } := (Except.ok.inj wB).symm
                    have szA1 : sA1.memory.size = sA.memory.size := by
                      rw [eqSA1]; exact Header.write_preserves_size _ _ _ _ bA' hmA
                    have szB1 : sB1.memory.size = sA1.memory.size := by
                      rw [eqSB1, szA1, ← szEqB]; exact Header.write_preserves_size _ _ _ _ bB' hmB
                    have outEq1 : ∀ p, (p < off ∨ off + 4 ≤ p) → sB1.memory.readByte p = sA1.memory.readByte p := by
                      intro p hp; rw [eqSA1, eqSB1]
                      by_cases inW : w.value ≤ p ∧ p < w.value + headerBytes
                      · exact Header.readByte_of_write_eq_both sB.memory sA.memory mB mA w
                          hdrK.forRelease p bB' bA' hmB hmA inW.1 inW.2
                      · have outW : p < w.value ∨ w.value + headerBytes ≤ p := by omega
                        rw [Header.readByte_of_write_eq_ok_other _ _ _ _ p bB' hmB outW,
                          Header.readByte_of_write_eq_ok_other _ _ _ _ p bA' hmA outW, outEq p hp]
                    have inEq1 : ∀ p, off ≤ p → p < off + 4 → sB1.memory.readByte p = memW.readByte p := by
                      intro p lo hi; rw [eqSB1]
                      have outW : p < w.value ∨ w.value + headerBytes ≤ p := by omega
                      rw [Header.readByte_of_write_eq_ok_other _ _ _ _ p bB' hmB outW, inEq p lo hi]
                    have hAL1 : (hA.setIfInBounds k { ck with live := false, rc := 0 })[l]? = some c := by
                      rwa [Array.getElem?_setIfInBounds_ne (h := kNeL)]
                    have hBL1 : (hB.setIfInBounds k { ck with live := false, rc := 0 })[l]? =
                        some { c with object := .array (xs.set idx val hLt) } := by
                      rwa [Array.getElem?_setIfInBounds_ne (h := kNeL)]
                    have foldComm : ∀ (us : List (Value .bits32)) (ws : List Word32)
                        (h1 h2 h1' h2' : Heap .bits32) (st1 st2 : MemoryState) (blk : ReleasedBlockIndex)
                        (st1' st2' : MemoryState) (bl1 bl2 : ReleasedBlockIndex),
                        us.length = ws.length →
                        (∀ (i : Nat) w u, ws[i]? = some w → us[i]? = some u → SpecObjectRel am w u) →
                        (∀ u ∈ us, ¬ Reachable h1 #[u] l) →
                        (∀ x, x ≠ l → h2[x]? = h1[x]?) →
                        HeapRel tables h1 st1 am → HeapRel tables h2 st2 am →
                        h1[l]? = some c → h2[l]? = some { c with object := .array (xs.set idx val hLt) } →
                        us.foldlM (Spec.releaseAt d) h1 = .ok h1' → us.foldlM (Spec.releaseAt d) h2 = .ok h2' →
                        st2.heapCursor = st1.heapCursor → st2.memory.size = st1.memory.size →
                        (∀ p, (p < off ∨ off + 4 ≤ p) → st2.memory.readByte p = st1.memory.readByte p) →
                        (∀ p, off ≤ p → p < off + 4 → st2.memory.readByte p = memW.readByte p) →
                        ws.foldlM (fun r ch => releaseFuel tables.descriptors f r ch true) (st1, blk) = .ok (st1', bl1) →
                        ws.foldlM (fun r ch => releaseFuel tables.descriptors f r ch true) (st2, blk) = .ok (st2', bl2) →
                        HeapRel tables h1' st1' am ∧ HeapRel tables h2' st2' am ∧
                        h1'[l]? = some c ∧ h2'[l]? = some { c with object := .array (xs.set idx val hLt) } ∧
                        (∀ x, x ≠ l → h2'[x]? = h1'[x]?) ∧
                        bl1 = bl2 ∧ st1'.heapCursor = st1.heapCursor ∧ st2'.heapCursor = st2.heapCursor ∧
                        st1'.memory.size = st1.memory.size ∧ st2'.memory.size = st1'.memory.size ∧
                        (∀ p, (p < off ∨ off + 4 ≤ p) → st2'.memory.readByte p = st1'.memory.readByte p) ∧
                        (∀ p, off ≤ p → p < off + 4 → st2'.memory.readByte p = memW.readByte p) := by
                      intro us; induction us with
                      | nil =>
                        intro ws h1 h2 h1' h2' st1 st2 blk st1' st2' bl1 bl2 len _ _ eqU r1h r2h h1l h2l f1 f2 curE szE oE iE t1 t2
                        cases ws with
                        | nil =>
                          cases f1; cases f2; cases t1; cases t2
                          exact ⟨r1h, r2h, h1l, h2l, eqU, rfl, rfl, rfl, rfl, szE, oE, iE⟩
                        | cons => simp at len
                      | cons u us ihL =>
                        intro ws h1 h2 h1' h2' st1 st2 blk st1' st2' bl1 bl2 len each farU eqU r1h r2h h1l h2l f1 f2 curE szE oE iE t1 t2
                        cases ws with
                        | nil => simp at len
                        | cons w' ws =>
                          simp only [List.foldlM_cons, bind, Except.bind] at f1 f2 t1 t2
                          cases sf1 : Spec.releaseAt d h1 u with
                          | error => rw [sf1] at f1; cases f1
                          | ok h1m =>
                            rw [sf1] at f1
                            cases sf2 : Spec.releaseAt d h2 u with
                            | error => rw [sf2] at f2; cases f2
                            | ok h2m =>
                              rw [sf2] at f2
                              cases st1m : releaseFuel tables.descriptors f (st1, blk) w' true with
                              | error => rw [st1m] at t1; cases t1
                              | ok pr1 =>
                                rw [st1m] at t1
                                cases st2m : releaseFuel tables.descriptors f (st2, blk) w' true with
                                | error => rw [st2m] at t2; cases t2
                                | ok pr2 =>
                                  rw [st2m] at t2
                                  obtain ⟨r1m, r2m, h1ml, h2ml, eqM, blkEq, c1m, c2m, s1m, s2m, oM, iM⟩ :=
                                    ih f h1 h2 h1m h2m st1 st2 blk w' u pr1.1 pr2.1 pr1.2 pr2.2
                                      r1h r2h h1l h2l (each 0 w' u rfl rfl) (farU u (List.mem_cons_self ..))
                                      eqU sf1 sf2 curE szE oE iE st1m st2m
                                  have sub1 := Subgraph.release_at sf1
                                  have liftR : ∀ {w₀ x}, Reachable h1m #[w₀] x → Reachable h1 #[w₀] x := by
                                    intro w₀ x rx; induction rx with
                                    | root m pt => exact .root m pt
                                    | field _ cellM liveM fldM ptM ihR =>
                                      obtain ⟨c0, hc0, hl0, ho0, _⟩ := sub1.back _ _ cellM liveM
                                      exact .field ihR hc0 hl0 (ho0 ▸ fldM) ptM
                                  dsimp only at t1 t2
                                  have t2' : ws.foldlM (fun r ch => releaseFuel tables.descriptors f r ch true) (pr2.1, pr1.2) = .ok (st2', bl2) := by
                                    rw [blkEq]; exact t2
                                  obtain ⟨r1f, r2f, h1fl, h2fl, eqF, bEq, c1f, c2f, s1f, s2f, oF, iF⟩ :=
                                    ihL ws h1m h2m h1' h2' pr1.1 pr2.1 pr1.2 st1' st2' bl1 bl2 (Nat.succ.inj len)
                                      (fun i x y hx hy => each (i + 1) x y hx hy)
                                      (fun u' hu' rx => farU u' (List.mem_cons_of_mem _ hu') (liftR rx))
                                      eqM r1m r2m h1ml h2ml f1 f2 (by omega) s2m oM iM t1 t2'
                                  exact ⟨r1f, r2f, h1fl, h2fl, eqF, bEq, c1f.trans c1m, c2f.trans c2m, s1f.trans s1m, s2f, oF, iF⟩
                    dsimp only at r1 r2
                    cases foldA : wordsA.foldlM (fun r ch => releaseFuel tables.descriptors f r ch true) (sA1, bA) with
                    | error => rw [foldA] at r1; cases r1
                    | ok resA =>
                      rw [foldA] at r1; cases r1
                      cases foldB : wordsA.foldlM (fun r ch => releaseFuel tables.descriptors f r ch true) (sB1, bA) with
                      | error => rw [foldB] at r2; cases r2
                      | ok resB =>
                        rw [foldB] at r2; cases r2
                        have liftK : ∀ u ∈ ck.object.fields.toList, ∀ x,
                            Reachable (hA.setIfInBounds k { ck with live := false, rc := 0 }) #[u] x →
                            Reachable hA #[.object (.heap k)] x := by
                          intro u hu x rx; induction rx with
                          | root m pt =>
                            have e := Array.mem_singleton.mp m; subst e
                            exact .field rootK hAk hlvK (Array.mem_toList_iff.mp hu) pt
                          | field _prev cellM liveM fldM ptM ihR =>
                            rename_i y _ _ _
                            by_cases eqY : k = y
                            · subst eqY; rw [array_getElem?_setIfInBounds_same hA _ (Array.getElem?_eq_some_iff.mp hAk).1] at cellM
                              cases cellM; cases liveM
                            · rw [Array.getElem?_setIfInBounds_ne (h := eqY)] at cellM
                              exact .field ihR cellM liveM fldM ptM
                        have liftKStored : ∀ u ∈ storedA, ∀ x,
                            Reachable (hA.setIfInBounds k { ck with live := false, rc := 0 }) #[u] x →
                            Reachable hA #[.object (.heap k)] x :=
                          fun u hu x rx => by
                            cases rx with
                            | root m pt =>
                              have e : _ = u := Array.mem_singleton.mp m
                              rw [e] at pt m
                              exact liftK u (pointsTo_mem_fields_of_standsAll standsA u hu x pt) x (.root m pt)
                            | field prev cellM liveM fldM ptM =>
                              have hUIn : u ∈ ck.object.fields.toList := by
                                clear cellM liveM fldM ptM
                                induction prev with
                                | root m pt =>
                                  have e : _ = u := Array.mem_singleton.mp m
                                  rw [e] at pt
                                  exact pointsTo_mem_fields_of_standsAll standsA u hu _ pt
                                | field _ _ _ _ _ ihP => exact ihP
                              exact liftK u hUIn x (.field prev cellM liveM fldM ptM)
                        obtain ⟨r1f, r2f, h1fl, h2fl, eqF, bEq, c1f, c2f, s1f, s2f, oF, iF⟩ :=
                          foldComm storedA wordsA _ _ hA' hB' sA1 sB1 bA resA.1 resB.1 resA.2 resB.2
                            (standsA.length_eq.trans (by simpa using lenA.symm)) childrenA
                            (fun u hu rx => farA (liftKStored u hu l rx))
                            (fun x hxL => by
                              by_cases eqX : k = x
                              · subst eqX
                                have ltK := (Array.getElem?_eq_some_iff.mp hAk).1
                                have ltKB := (Array.getElem?_eq_some_iff.mp hBk).1
                                rw [array_getElem?_setIfInBounds_same hA _ ltK, array_getElem?_setIfInBounds_same hB _ ltKB]
                              · rw [Array.getElem?_setIfInBounds_ne (h := eqX), Array.getElem?_setIfInBounds_ne (h := eqX)]
                                exact eqAB x hxL)
                            relA1 relB1 hAL1 hBL1
                            (foldlM_stored (releaseAt_idle d) standsA s1)
                            (foldlM_stored (releaseAt_idle d) standsA s2)
                            (by omega) szB1 outEq1 inEq1 foldA foldB
                        exact ⟨r1f, r2f, h1fl, h2fl, eqF, by rw [bEq], c1f.trans curA1, c2f.trans curB1,
                          s1f.trans szA1, s2f, oF, iF⟩
  have hFuelEq : sW.heapCursor / headerBytes + 1 = s.heapCursor / headerBytes + 1 := rfl
  have hSzPre : h.size = (h.setIfInBounds l { c with object := .array (xs.set idx val hLt) }).size :=
    Array.size_setIfInBounds.symm
  have hRelPreAt : Spec.releaseAt h.size h xs[idx] = .ok h₁ := by
    simpa [Spec.release] using hRelPre
  have hRelPostAt : Spec.releaseAt h.size (h.setIfInBounds l { c with object := .array (xs.set idx val hLt) }) xs[idx] = .ok h₂ := by
    rw [hSzPre]; simpa [Spec.release] using hRelPost
  have hRelWR' : releaseFuel tables.descriptors (s.heapCursor / headerBytes + 1) (sW, s.released) oldWord true = .ok (sWR, blocks1) := by
    simpa [releaseOnce, hFuelEq] using hRelWR
  have hRelR' : releaseFuel tables.descriptors (s.heapCursor / headerBytes + 1) (s, s.released) oldWord true = .ok (sR, blocks2) := by
    simpa [releaseOnce] using hRelR
  obtain ⟨_, _, _, _, _, bEq, curA, curB, szA, szB, outEq, inEq⟩ :=
    commFuel h.size (s.heapCursor / headerBytes + 1) h _ h₁ h₂ s sW s.released oldWord xs[idx] sR sWR blocks2 blocks1
      rel.1 hMemW.1 cell (array_getElem?_setIfInBounds_same h _ (Array.getElem?_eq_some_iff.mp cell).1)
      oldRel noReach
      (fun x hxL => array_getElem?_setIfInBounds_other h _ hxL)
      hRelPreAt hRelPostAt rfl wSz
      (fun p hp => wFrame p (by omega) (by omega) (by omega) (by omega))
      (fun _ _ _ => rfl) hRelR' hRelWR'
  have memEq : sWR.memory = sRW.memory := by
    apply Array.ext
    · rw [szB, wSzR]
    · intro p hp1 hp2
      have hByte : sWR.memory.readByte p = sRW.memory.readByte p := by
        by_cases inOff : off ≤ p ∧ p < off + 4
        · have b1 := inEq p inOff.1 inOff.2
          have hCase : p = off ∨ p = off + 1 ∨ p = off + 2 ∨ p = off + 3 := by omega
          rcases hCase with rfl | rfl | rfl | rfl
          · exact b1.trans (rW0.trans rRW0.symm)
          · exact b1.trans (rW1.trans rRW1.symm)
          · exact b1.trans (rW2.trans rRW2.symm)
          · exact b1.trans (rW3.trans rRW3.symm)
        · have outOff : p < off ∨ off + 4 ≤ p := by omega
          rw [outEq p outOff]
          exact (wFrameR p (by omega) (by omega) (by omega) (by omega)).symm
      simpa [LinearMemory.readByte, hp1, hp2] using hByte
  exact ⟨sW, sR, sWR, sRW, blocks1, blocks2, hWrite1, hRelWR, hRelR, hWrite2, memEq,
    by rw [curWR, curR], bEq.symm⟩

/-! ## 6. The Wasm32 host (`arrayWriteHostIn`, `arrayAllocHostIn`, `arrayAllocHost`) -/

/-- Execute a validated `WritePlan ConcreteValue` against `MemoryState` using
`allocateIn` over `s.released` and matching `ResidentArray` byte-for-byte. -/
def execWriteHost (descriptors : ClosureDescriptorTable) (s : MemoryState) (w : Nat) :
    WritePlan ConcreteValue → TargetReply
  | .alloc cap =>
    place "allocate array" (residentArrayAllocationBytes cap) (allocateResidentArray · #[] cap) s w
  | .push (.word32 a) (.word32 valWord) excl =>
    match arrayHeaderSizes s a with
    | none => .refuse "unsupported array write"
    | some (sz, cap) =>
      if excl && decide (sz < cap) then
        match pushResidentArrayElementInPlaceRaw s a valWord with
        | .ok t => .ok (.word32 a) t w none
        | .error _ => .refuse "unsupported array write"
      else
        match readArrayWords s a sz with
        | none => .refuse "unsupported array write"
        | some words =>
          let newWords := words.push valWord
          let newCap := 2 * (sz + 1)
          if excl then
            match allocateIn (allocateResidentArray · newWords newCap) s.released s with
            | .ok (t₁, rest, dst) =>
              match deleteIn (t₁, rest) a with
              | .ok (t₂, rest₂) => .ok (.word32 dst) { t₂ with released := rest₂ } w none
              | .error _ => .refuse "unsupported array write"
            | .error _ =>
              if lack : wordModulus - s.heapCursor < residentArrayAllocationBytes newCap then
                .exhausted ⟨.heapMemory, "grow array", 0, _, _, lack⟩
              else .refuse "allocation failed"
          else
            placeSharedArray "copy array on push" a newWords newCap words.toList s w
  | .push _ _ _ => .refuse "unsupported array write"
  | .pop (.word32 a) sz excl =>
    if excl then
      if 0 < sz then
        match readArrayWords s a sz with
        | none => .refuse "unsupported array write"
        | some words =>
          match words[sz - 1]? with
          | none => .refuse "unsupported array write"
          | some removedWord =>
            match writeResidentArrayLogicalSizeRaw s a (sz - 1) with
            | .error _ => .refuse "unsupported array write"
            | .ok t₁ =>
              match releaseOnce (t₁, t₁.released) removedWord true descriptors with
              | .ok (t₂, rest₂) =>
                match t₂.readLiveHeader a with
                | .ok _ => .ok (.word32 a) { t₂ with released := rest₂ } w none
                | .error _ => .refuse "unsupported array write"
              | .error _ => .refuse "unsupported array write"
      else
        .ok (.word32 a) s w none
    else
      match readArrayWords s a sz with
      | none => .refuse "unsupported array write"
      | some words =>
        let newWords := words.pop
        placeSharedArray "copy array on pop" a newWords newWords.size newWords.toList s w
  | .pop _ _ _ => .refuse "unsupported array write"
  | .set (.word32 a) idx (.word32 valWord) excl =>
    match arrayHeaderSizes s a with
    | none => .refuse "unsupported array write"
    | some (sz, _) =>
      if idx < sz then
        if excl then
          match readArrayWords s a sz with
          | none => .refuse "unsupported array write"
          | some words =>
            match words[idx]? with
            | none => .refuse "unsupported array write"
            | some oldWord =>
              match writeResidentArrayElementRaw s a idx valWord with
              | .error _ => .refuse "unsupported array write"
              | .ok t₁ =>
                match releaseOnce (t₁, t₁.released) oldWord true descriptors with
                | .ok (t₂, rest₂) => .ok (.word32 a) { t₂ with released := rest₂ } w none
                | .error _ => .refuse "unsupported array write"
        else
          match readArrayWords s a sz with
          | none => .refuse "unsupported array write"
          | some words =>
            if hLt : idx < words.size then
              let newWords := words.set idx valWord hLt
              placeSharedArray "copy array on set" a newWords words.size (words.toList.eraseIdx idx) s w
            else .refuse "unsupported array write"
      else .refuse "unsupported array write"
  | .set _ _ _ _ => .refuse "unsupported array write"
  | .swap (.word32 a) ki kj excl =>
    match arrayHeaderSizes s a with
    | none => .refuse "unsupported array write"
    | some (sz, _) =>
      if ki < sz && kj < sz then
        if excl then
          match swapResidentArrayElementsRaw s a ki kj with
          | .ok t => .ok (.word32 a) t w none
          | .error _ => .refuse "unsupported array write"
        else
          match readArrayWords s a sz with
          | none => .refuse "unsupported array write"
          | some words =>
            if hki : ki < words.size then
              if hkj : kj < words.size then
                let newWords := words.swap ki kj hki hkj
                placeSharedArray "copy array on swap" a newWords words.size words.toList s w
              else .refuse "unsupported array write"
            else .refuse "unsupported array write"
      else .refuse "unsupported array write"
  | .swap _ _ _ _ => .refuse "unsupported array write"

/-- Released-block-aware Wasm32 target host for all 7 clean `Array` write/alloc
primitives. -/
def arrayWriteHostIn (descriptors : ClosureDescriptorTable) (m : Spec.Module) : TargetOracle :=
  fun f args s w =>
    match m.program.findDecl? f with
    | none => .refuse "undeclared primitive"
    | some d =>
      if (ImpureType.ofExpr? d.type).any (admitsWrite (m.metaOf f).resultMode) then
        match (writeOp f).bind fun op => planWrite (hostWriteReader s) op (d.params.toList.zip args.toList) with
        | none => .refuse "unsupported array write"
        | some plan => execWriteHost descriptors s w plan
      else .refuse "unsupported array write"

/-- Released-block-aware Wasm32 target host for `Array.mkEmpty` and
`Array.emptyWithCapacity` (no `ClosureDescriptorTable` needed). -/
def arrayAllocHostIn (m : Spec.Module) : TargetOracle := fun f args s w =>
  if isArrayAlloc f then arrayWriteHostIn #[] m f args s w else .refuse "unsupported array alloc"

/-- Frontier-only Wasm32 target host for `Array.mkEmpty` and
`Array.emptyWithCapacity` (matching `Serves` over `HeapRel`). -/
def arrayAllocHost (m : Spec.Module) : TargetOracle := fun f args s w =>
  if isArrayAlloc f then
    match m.program.findDecl? f with
    | none => .refuse "undeclared primitive"
    | some d =>
      if (ImpureType.ofExpr? d.type).any (admitsWrite (m.metaOf f).resultMode) then
        match (writeOp f).bind fun op => planWrite (hostWriteReader s) op (d.params.toList.zip args.toList) with
        | some (.alloc cap) =>
          let bytes := residentArrayAllocationBytes cap
          if lack : wordModulus - s.heapCursor < bytes then
            .exhausted ⟨.heapMemory, "allocate array", 0, _, _, lack⟩
          else
            match allocateResidentArray s #[] cap with
            | .ok (t, a) => .ok (.word32 a) t w none
            | .error _ => .refuse "allocation failed"
        | _ => .refuse "unsupported array write"
      else .refuse "unsupported array write"
  else .refuse "unsupported array alloc"

/-! ## 7. Cost bounds and `requestBytes` for `Array.mkEmpty` / `Array.emptyWithCapacity` -/

private theorem align8_le_add7 (n : Nat) : align8 n ≤ n + 7 := by
  unfold align8; omega

private theorem residentArrayAllocationBytes_le_alloc (cap : Nat) :
    residentArrayAllocationBytes cap ≤ objectBytes (.array (#[] : Array (Value .bits32))) + 4 * cap := by
  have hAl := align8_le_add7 (headerBytes + Fir.Wasm.Concrete.target.semanticSlotBytes * cap)
  simp only [residentArrayAllocationBytes, objectBytes, headerBytes, Fir.Wasm.Concrete.target, Array.size_empty] at hAl ⊢
  omega

private theorem residentArrayAllocationBytes_le_push (xs : Array (Value .bits32)) (v : Value .bits32) :
    residentArrayAllocationBytes (2 * (xs.size + 1)) ≤ objectBytes (.array (xs.push v)) := by
  have hAl := align8_le_add7 (headerBytes + Fir.Wasm.Concrete.target.semanticSlotBytes * (2 * (xs.size + 1)))
  simp only [residentArrayAllocationBytes, objectBytes, headerBytes, Fir.Wasm.Concrete.target, Array.size_push] at hAl ⊢
  omega

private theorem residentArrayAllocationBytes_le_same (xs : Array (Value .bits32)) :
    residentArrayAllocationBytes xs.size ≤ objectBytes (.array xs) := by
  have hAl := align8_le_add7 (headerBytes + Fir.Wasm.Concrete.target.semanticSlotBytes * xs.size)
  simp only [residentArrayAllocationBytes, objectBytes, headerBytes, Fir.Wasm.Concrete.target] at hAl ⊢
  omega

private theorem observe_noHeap_ok {h : Heap .bits32} {v : Value .bits32} (nh : v.loc?.isNone = true) :
    ∃ x, Spec.observe h v = .ok x := by
  cases v with
  | erased => exact ⟨.erased, by simp [Spec.observe, Spec.observeAt]⟩
  | scalar s => exact ⟨.scalar s, by simp [Spec.observe, Spec.observeAt]⟩
  | object r =>
    cases r with
    | tagged n fit => exact ⟨.tagged n, by simp [Spec.observe, Spec.observeAt]⟩
    | heap l => simp [Value.loc?] at nh

private theorem observe_nat_ok {h : Heap .bits32} {v : Value .bits32} {cap : Nat}
    (hNat : (content h v).bind natContent = some cap) :
    ∃ x, Spec.observe h v = .ok x ∧ askedCount x = cap := by
  cases hC : content h v with
  | none => rw [hC] at hNat; cases hNat
  | some c =>
    rw [hC] at hNat
    cases c with
    | tagged n fit =>
      simp only [Option.bind_some, natContent, Option.some.injEq] at hNat
      subst hNat
      cases v with
      | erased | scalar => simp [content] at hC
      | object r =>
        cases r with
        | tagged m fit' =>
          simp only [content, Option.some.injEq, Content.tagged.injEq] at hC
          subst hC
          exact ⟨.tagged m, by simp [Spec.observe, Spec.observeAt], rfl⟩
        | heap l =>
          unfold content at hC; dsimp only at hC
          cases hl : h[l]? with
          | none => rw [hl] at hC; cases hC
          | some cell =>
            rw [hl] at hC; cases cell.live <;> cases cell.object <;> simp at hC
    | leaf o =>
      cases o with
      | natural n =>
        simp only [Option.bind_some, natContent, Option.some.injEq] at hNat
        subst hNat
        cases v with
        | erased | scalar => simp [content] at hC
        | object r =>
          cases r with
          | tagged => simp [content] at hC
          | heap l =>
            unfold content at hC; dsimp only at hC
            cases hl : h[l]? with
            | none => rw [hl] at hC; cases hC
            | some cell =>
              rw [hl] at hC
              cases hlv : cell.live with
              | false => simp [hlv] at hC
              | true =>
                cases ho : cell.object with
                | natural m =>
                  simp only [Bind.bind, Option.bind, hlv, ho, Bool.true_and, isLeaf, ↓reduceIte, Option.some.injEq,
                    Content.leaf.injEq, HeapObject.natural.injEq] at hC
                  subst hC
                  have lt : l < h.size := (Array.getElem?_eq_some_iff.mp hl).1
                  cases hs : h.size with
                  | zero => rw [hs] at lt; exact absurd lt (Nat.not_lt_zero _)
                  | succ k =>
                    refine ⟨.natural m, ?_, rfl⟩
                    simp [Spec.observe, hs, Spec.observeAt, Spec.live, Spec.need, Spec.ensure,
                      hl, hlv, ho, Bind.bind, Except.bind, pure, Except.pure]
                | _ => simp [hlv, ho, isLeaf] at hC
      | _ => simp [natContent] at hNat
    | _ => simp [natContent] at hNat

private theorem requestBytes_arrayAlloc {m : Spec.Module} {h : Heap .bits32} {q : Request .bits32}
    {op : WriteOp} {cap : Nat} (wf : q.wellFormed m)
    (hop : writeOp q.name = some op)
    (hplan : planWrite (sourceWriteReader h) op (q.params.toList.zip q.args.toList) = some (.alloc cap)) :
    requestBytes h q = 4 * cap := by
  obtain ⟨_, d, _, _, _, _, _, _, env, hTyped⟩ := wf
  obtain ⟨hLen, _⟩ := RC.bindParams_typed hTyped
  obtain ⟨hOp, p0, v0, p1, c, hz, hv0, _, hNat⟩ := planWrite_alloc hplan
  have hName : q.name = ``Array.mkEmpty ∨ q.name = ``Array.emptyWithCapacity := by
    rcases hOp with rfl | rfl <;> (unfold writeOp at hop; split at hop <;> cases hop <;> simp [*])
  have hArgsList : q.args.toList = [v0, c] := by
    have hZ := congrArg (List.map Prod.snd) hz
    rw [List.map_snd_zip (by simp [hLen])] at hZ
    simpa using hZ
  have hArgs : q.args = #[v0, c] := by
    have := congrArg List.toArray hArgsList
    simpa using this
  obtain ⟨x0, hObs0⟩ := observe_noHeap_ok (h := h) hv0
  obtain ⟨x1, hObs1, hAsked1⟩ := observe_nat_ok hNat
  have hMapM : q.args.mapM (Spec.observe h) = .ok #[x0, x1] := by
    rw [hArgs]
    simp [Array.mapM, Array.mapM.map, hObs0, hObs1, Bind.bind, Except.bind, pure, Except.pure]
  unfold requestBytes
  rw [hMapM]
  rcases hName with e | e <;> simp [reservedBytes, Array.back?, slotBytes, e, hAsked1]

/-! ## 8. Main refinement theorems (`arrayWriteHostIn_related`, `OracleRel`, `Frugal`, `Serves`) -/

private theorem specObjectRel_of_valueRel_isWord {c : ConcreteValue} {v : Value .bits32}
    (rel : SpecValueRel am c v) (word : v.matchesType .tobject = true) :
    ∃ w, c = .word32 w ∧ SpecObjectRel am w v := by
  cases rel with
  | erased => exact ⟨_, rfl, .erased⟩
  | tagged n fit => exact ⟨_, rfl, .tagged n fit⟩
  | heap l a map hc => exact ⟨a, rfl, .heap l a map hc⟩
  | _ => cases word

/-- Unified refinement for all 7 clean `Array` write/alloc primitives on
`MemRel true`:
- refusal agreement (exact same reason string);
- marked exhaustion only when `wordModulus + heapBytes h < s.heapCursor + heapBytes h' + requestBytes h q`;
- success preserving `MemRel true`, `am.Extends am'`, `SpecValueRel`, cursor
  monotonicity, and the exact `Frugal` cost bound! -/
theorem arrayWriteHostIn_related (m : Spec.Module) {q : Request .bits32} {args : Array ConcreteValue} (w : Nat)
    (wf : q.wellFormed m) (live : LiveArgs h q.args) (rel : MemRel true tables h s am)
    (vals : TraceRel (SpecValueRel am) args q.args)
    (okOrNoScalar : NoScalarFields h ∨ (∃ v h' w' r, arrayWriteMeaning q h w = .ok v h' w' r) ∨ isArrayAlloc q.name = true) :
    (∃ r, arrayWriteMeaning q h w = .refuse r ∧
      arrayWriteHostIn tables.descriptors m q.name args s w = .refuse r) ∨
    (∃ v h' e, arrayWriteMeaning q h w = .ok v h' w none ∧
      arrayWriteHostIn tables.descriptors m q.name args s w = .exhausted e ∧
      wordModulus + heapBytes h < s.heapCursor + heapBytes h' + requestBytes h q) ∨
    ∃ v h' x t am', arrayWriteMeaning q h w = .ok v h' w none ∧
      arrayWriteHostIn tables.descriptors m q.name args s w = .ok x t w none ∧
      h.size ≤ h'.size ∧ am.Extends am' ∧ MemRel true tables h' t am' ∧
      SpecValueRel am' x v ∧ s.heapCursor ≤ t.heapCursor ∧
      t.heapCursor + heapBytes h ≤ s.heapCursor + heapBytes h' + requestBytes h q := by
  have wf0 := wf
  obtain ⟨_, d, found, _, params, type, _, mode, env, typed⟩ := wf
  unfold arrayWriteMeaning arrayWriteHostIn
  simp only [found, ← params, type, mode, Option.any_some]
  cases fine : admitsWrite q.resultMode q.result with
  | false => exact .inl ⟨_, rfl, rfl⟩
  | true =>
    simp only [ite_true]
    cases hop : writeOp q.name with
    | none => exact .inl ⟨_, rfl, rfl⟩
    | some op =>
      simp only [Option.bind_some]
      have both := planWrite_agree (hostWrite_agree rel.1) op (typed_pairs live typed vals)
      generalize hpx : planWrite (hostWriteReader s) op (q.params.toList.zip args.toList) = px at both
      generalize hpy : planWrite (sourceWriteReader h) op (q.params.toList.zip q.args.toList) = py at both
      cases both with
      | none => exact .inl ⟨_, rfl, rfl⟩
      | alloc cap =>
        have hReqB : requestBytes h q = 4 * cap := requestBytes_arrayAlloc wf0 hop hpy
        have hFresh := array_fresh tables am h.size (words := #[]) (xs := (#[] : Array (Value .bits32)))
          (capacity := cap) rfl (Nat.zero_le cap) (fun _ _ hx => by simp at hx)
        rcases hFresh.place (extra := 4 * cap) (what := "allocate array") rel
            (residentArrayAllocationBytes_le_alloc cap) w with
          ⟨e, hEx, hShort⟩ | ⟨t, dst, hPl, ext, next, val, grow, cost⟩
        · exact .inr (.inl ⟨_, _, e, rfl, hEx, by rw [hReqB]; exact hShort⟩)
        · exact .inr (.inr ⟨_, _, _, t, _, rfl, hPl, by simp, ext, next, val, grow,
            by rw [hReqB]; exact cost⟩)
      | @push aC aS vC vS excl relA relV =>
        obtain ⟨_, p0, v0, p1, p2, sz, hz, _, _, _, hValWord, hArrRd⟩ := planWrite_push hpy
        obtain ⟨⟨l, c, xs⟩, hCellAt, hPairEq⟩ := Option.map_eq_some_iff.mp hArrRd
        cases hPairEq
        obtain ⟨rfl, hCell, hLive, hObj⟩ := arrayCellAt_some hCellAt
        cases hValA : relA.1 with
        | heap _ a map heapClass =>
          obtain ⟨valWord, rfl, hValObj⟩ := specObjectRel_of_valueRel_isWord relV.1 hValWord
          obtain ⟨words, hdr, hRead, hKind, hMark, hRes0, hSz, hCapLe, hAllocB, hLim, hRdW, hWSz, hWElems, hMemElems⟩ :=
            readArrayWords_of_rel rel.1 hCell hLive hObj map
          have hArrHdr := readResidentArrayHeader_of_facts heapClass hRead hKind hMark hRes0 (by rw [hSz]; exact hCapLe) hAllocB
          have hHdrSizes : arrayHeaderSizes s a = some (xs.size, hdr.aux2.toNat) := by
            simp [arrayHeaderSizes, hRead, hKind, hSz]
          simp only [execWrite, execWriteHost, hCellAt, hHdrSizes]
          have hArrMem : Value.object (.heap l) ∈ q.args :=
            Array.mem_toList_iff.mp (List.of_mem_zip (a := p1) (by rw [hz]; simp)).2
          have hReachElem : ∀ u ∈ xs, ∀ x, pointsTo u x → Reachable h q.args x :=
            fun u hu x pt => .field (.root hArrMem rfl) hCell hLive (by rw [hObj]; exact hu) pt
          cases hExcl : c.exclusive with
          | true =>
            by_cases hRoom : xs.size < hdr.aux2.toNat
            · -- Exclusive in-place push (`xs.size < cap`)!
              have hGuard : (true && decide (xs.size < hdr.aux2.toNat)) = true := by simp [hRoom]
              simp only [hGuard, ↓reduceIte, Spec.alloc]
              let off := a.value + headerBytes + Fir.Wasm.Concrete.target.semanticSlotBytes * xs.size
              have hAl := align8_ge (headerBytes + Fir.Wasm.Concrete.target.semanticSlotBytes * hdr.aux2.toNat)
              have offInBounds : off + 3 < s.memory.size := by
                have top := rel.1.frontier.cursorInBounds
                simp only [off, residentArrayAllocationBytes, Fir.Wasm.Concrete.target] at hAllocB hAl ⊢; omega
              obtain ⟨mem1, wMem1, szMem1, _, _, _, _, frame1⟩ :=
                LinearMemory.writeUInt32_spec s.memory off (UInt32.ofNat valWord.value) offInBounds
              let s1 : MemoryState := { s with memory := mem1 }
              have hWCap : writeResidentArrayCapacityElementRaw s a xs.size valWord = .ok s1 := by
                unfold writeResidentArrayCapacityElementRaw LinearMemory.writeWord32
                rw [hArrHdr]
                simp only [hRoom, ↓reduceIte, liftMemory, Bind.bind, Except.bind, pure, Except.pure,
                  show a.value + headerBytes + Fir.Wasm.Concrete.target.semanticSlotBytes * xs.size = off from rfl, wMem1]
                rfl
              have hdrBytes1 : ∀ p, a.value ≤ p → p < a.value + headerBytes → mem1.readByte p = s.memory.readByte p :=
                fun p lo hi => frame1 p (by simp [off]; omega) (by simp [off]; omega) (by simp [off]; omega) (by simp [off]; omega)
              have hRead1 : s1.readLiveHeader a = .ok hdr :=
                readLiveHeader_of_bytes_eq (Nat.le_of_eq szMem1.symm) hRead hdrBytes1
              have hArrHdr1 := readResidentArrayHeader_of_facts heapClass hRead1 hKind hMark hRes0 (by rw [hSz]; exact hCapLe) hAllocB
              have hSzU32 : xs.size + 1 < UInt32.size := by
                have := hdr.aux2.toBitVec.isLt; change hdr.aux2.toNat < UInt32.size at this; omega
              have hBound1 : a.value + headerBytes ≤ s1.memory.size := by
                rw [szMem1]; have := rel.1.frontier.cursorInBounds
                have := (MemoryState.PrefixExtension.readLiveHeader_facts s a hdr hRead).2.2.2.1; omega
              let hdr' : Header := { hdr with aux1 := UInt32.ofNat (xs.size + 1) }
              obtain ⟨mem2, wMem2, _⟩ := Header.write_spec s1.memory a hdr' hBound1
              let s2 : MemoryState := { s1 with memory := mem2 }
              have hWL : writeLiveHeader s1 a hdr' = .ok s2 := by unfold writeLiveHeader; rw [wMem2]; rfl
              have hPushRaw : pushResidentArrayElementInPlaceRaw s a valWord = .ok s2 := by
                unfold pushResidentArrayElementInPlaceRaw readResidentArraySize
                  writeResidentArrayLogicalSizeRaw uint32Field
                rw [hArrHdr]
                simp only [hSz, hWCap, hArrHdr1, Nat.succ_le_of_lt hRoom, hSzU32,
                  ↓reduceIte, Bind.bind, Except.bind, pure, Except.pure]
                exact hWL
              rw [hPushRaw]
              have szMem2 : s2.memory.size = s.memory.size :=
                (Header.write_preserves_size _ _ _ _ hBound1 wMem2).trans szMem1
              have hWrites : WritesOnly s s2 a.value (a.value + hdr.allocationBytes.toNat) := by
                have inside : off + 4 ≤ a.value + hdr.allocationBytes.toNat := by
                  simp only [off, residentArrayAllocationBytes, Fir.Wasm.Concrete.target] at hAllocB hAl ⊢; omega
                refine ⟨rfl, szMem2, fun p out => ?_⟩
                have outH : p < a.value ∨ a.value + headerBytes ≤ p := by
                  have := (MemoryState.PrefixExtension.readLiveHeader_facts s a hdr hRead).2.2.2.1; omega
                rw [Header.readByte_of_write_eq_ok_other _ _ _ _ p hBound1 wMem2 outH]
                exact frame1 p (by omega) (by omega) (by omega) (by omega)
              have hRead2 : s2.readLiveHeader a = .ok hdr' := by
                obtain ⟨hc, _, hlv, hmin, hal, hsiz⟩ := MemoryState.PrefixExtension.readLiveHeader_facts s a hdr hRead
                have hraw := Header.read_of_write_eq_ok _ _ _ _ hBound1 wMem2
                simp [s2, s1, MemoryState.readLiveHeader, hc, hraw, bind, Except.bind, hdr', hlv, hmin, hal,
                  Header.write_preserves_size _ _ _ _ hBound1 wMem2, szMem1, hsiz]
                rfl
              have hExact2 : hdr'.ExactWords s2.memory a := Header.ExactWords.ofWrite_eq_ok hBound1 wMem2
              have hElems2 : ∀ (i : Nat) (x : Value .bits32), (xs.push vS)[i]? = some x →
                  ∃ w, s2.memory.readWord32 (a.value + headerBytes + Fir.Wasm.Concrete.target.semanticSlotBytes * i) = .ok w ∧
                    SpecObjectRel am w x := by
                intro i x hx
                have hSlotOutH : ∀ p, a.value + headerBytes + Fir.Wasm.Concrete.target.semanticSlotBytes * i ≤ p →
                    p < a.value + headerBytes + Fir.Wasm.Concrete.target.semanticSlotBytes * i + 4 →
                    s2.memory.readByte p = mem1.readByte p := fun p lo _ =>
                  Header.readByte_of_write_eq_ok_other _ _ _ _ p hBound1 wMem2 (.inr (by omega))
                have hReadEq1 : s2.memory.readWord32 (a.value + headerBytes + Fir.Wasm.Concrete.target.semanticSlotBytes * i) =
                    mem1.readWord32 (a.value + headerBytes + Fir.Wasm.Concrete.target.semanticSlotBytes * i) := by
                  unfold LinearMemory.readWord32 LinearMemory.readUInt32
                  rw [hSlotOutH _ (by omega) (by omega), hSlotOutH _ (by omega) (by omega),
                    hSlotOutH _ (by omega) (by omega), hSlotOutH _ (by omega) (by omega)]
                rw [hReadEq1]
                by_cases eqI : i = xs.size
                · subst eqI
                  rw [Array.getElem?_push_size] at hx; cases hx
                  exact ⟨valWord, LinearMemory.readWord32_of_writeWord32_eq_ok s.memory mem1 off valWord offInBounds wMem1, hValObj⟩
                · have ltI : i < xs.size := by
                    have := (Array.getElem?_eq_some_iff.mp hx).1; rw [Array.size_push] at this; omega
                  rw [Array.getElem?_push_lt ltI, ← Array.getElem?_eq_getElem ltI] at hx
                  obtain ⟨w0, hw0, ho0⟩ := hMemElems i x hx
                  refine ⟨w0, ?_, ho0⟩
                  unfold LinearMemory.readWord32 at hw0 ⊢
                  rw [LinearMemory.readUInt32_of_writeUInt32_eq_ok_other s.memory mem1 off _ _ offInBounds wMem1
                    (by simp only [off, Fir.Wasm.Concrete.target]; omega)]
                  exact hw0
              obtain ⟨ext, memNext, valRes⟩ := memRel_array_inPlace_move rel hCell hExcl hObj map hRead
                hWrites rfl hRead2 hExact2 (by simp [hdr', Array.size_push])
                (by simpa [Array.size_push] using Nat.succ_le_of_lt hRoom)
                (by simpa [Array.size_push] using hSzU32) hElems2
              have hBytesGrow : heapBytes h ≤
                  heapBytes ((h.setIfInBounds l { c with live := false, rc := 0 }).push { object := .array (xs.push vS) }) := by
                have hDetB : heapBytes (h.setIfInBounds l { c with live := false, rc := 0 }) = heapBytes h :=
                  heapBytes_objects Array.size_setIfInBounds fun i ci hci => by
                    by_cases eq : l = i
                    · subst eq; rw [hci] at hCell; cases hCell
                      exact ⟨{ c with live := false, rc := 0 }, array_getElem?_setIfInBounds_same h _ (Array.getElem?_eq_some_iff.mp hci).1, rfl⟩
                    · exact ⟨ci, by rwa [Array.getElem?_setIfInBounds_ne (h := eq)], rfl⟩
                have := heapBytes_alloc (h := h.setIfInBounds l { c with live := false, rc := 0 }) (.array (xs.push vS))
                simp only [Spec.alloc, hDetB] at this; omega
              exact .inr (.inr ⟨_, _, _, s2, _, rfl, rfl, by simp, ext, memNext, valRes, Nat.le_refl _,
                by change s.heapCursor + heapBytes h ≤ _; omega⟩)
            · -- Exclusive grow push (`xs.size == cap`)!
              have hGuard : (true && decide (xs.size < hdr.aux2.toNat)) = false := by simp [hRoom]
              simp only [hGuard, Bool.false_eq_true, ↓reduceIte, hRdW, Spec.alloc]
              let newWords := words.push valWord
              let newCap := 2 * (xs.size + 1)
              have hNewSz : newWords.size = (xs.push vS).size := by simp [newWords, hWSz]
              have hNewElems : ∀ (i : Nat) (x : Value .bits32), (xs.push vS)[i]? = some x →
                  ∃ w, newWords[i]? = some w ∧ SpecObjectRel am w x := by
                intro i x hx
                by_cases eqI : i = xs.size
                · subst eqI; rw [Array.getElem?_push_size] at hx; cases hx
                  exact ⟨valWord, by show (words.push valWord)[xs.size]? = some valWord; rw [← hWSz, Array.getElem?_push_size], hValObj⟩
                · have ltI : i < xs.size := by
                    have := (Array.getElem?_eq_some_iff.mp hx).1; rw [Array.size_push] at this; omega
                  rw [Array.getElem?_push_lt ltI, ← Array.getElem?_eq_getElem ltI] at hx
                  obtain ⟨w0, hw0, ho0⟩ := hWElems i x hx
                  exact ⟨w0, by rw [Array.getElem?_push_lt (by omega), ← Array.getElem?_eq_getElem (by omega)]; exact hw0, ho0⟩
              have hFresh := array_fresh tables am h.size (capacity := newCap) hNewSz (by simp [newCap]; omega) hNewElems
              have hDetB : heapBytes (h.setIfInBounds l { c with live := false, rc := 0 }) = heapBytes h :=
                heapBytes_objects Array.size_setIfInBounds fun i ci hci => by
                  by_cases eq : l = i
                  · subst eq; rw [hci] at hCell; cases hCell
                    exact ⟨{ c with live := false, rc := 0 }, array_getElem?_setIfInBounds_same h _ (Array.getElem?_eq_some_iff.mp hci).1, rfl⟩
                  · exact ⟨ci, by rwa [Array.getElem?_setIfInBounds_ne (h := eq)], rfl⟩
              have hFinalB : heapBytes ((h.setIfInBounds l { c with live := false, rc := 0 }).push { object := .array (xs.push vS) }) =
                  heapBytes (Spec.alloc h (.array (xs.push vS))).1 := by
                have b1 := heapBytes_alloc (h := h.setIfInBounds l { c with live := false, rc := 0 }) (.array (xs.push vS))
                have b2 := heapBytes_alloc (h := h) (.array (xs.push vS))
                simp only [Spec.alloc, hDetB] at b1 b2 ⊢; rw [b1, b2]
              rcases hFresh.place (extra := 0) (what := "grow array") rel
                  (by simpa using residentArrayAllocationBytes_le_push xs vS) w with
                ⟨e, hEx, hShort⟩ | ⟨t₁, dst, hPl, ext, mem1, val1, grow1, cost1⟩
              · unfold Primitives.place at hEx
                cases ran : allocateIn (allocateResidentArray · newWords newCap) s.released s with
                | ok r => rw [ran] at hEx; cases hEx
                | error err =>
                  rw [ran] at hEx; dsimp only at hEx ⊢
                  exact .inr (.inl ⟨_, _, e, rfl, hEx, by rw [hFinalB]; exact Nat.lt_of_lt_of_le hShort (Nat.le_add_right ..)⟩)
              · unfold Primitives.place at hPl
                cases ran : allocateIn (allocateResidentArray · newWords newCap) s.released s with
                | error err =>
                  rw [ran] at hPl; dsimp only at hPl
                  by_cases lack : wordModulus - s.heapCursor < residentArrayAllocationBytes newCap <;>
                    simp [lack] at hPl
                | ok r =>
                  obtain ⟨tRaw, rest, dst'⟩ := r
                  rw [ran] at hPl; dsimp only at hPl ⊢; cases hPl
                  have ltL := (Array.getElem?_eq_some_iff.mp hCell).1
                  have hLiveP : Spec.live (Spec.alloc h (.array (xs.push vS))).1 l = .ok c := by
                    simp [Spec.live, Spec.need, Spec.ensure, Spec.alloc, Array.getElem?_push_lt ltL,
                      ← Array.getElem?_eq_getElem ltL, hCell, hLive, Bind.bind, Except.bind, pure, Except.pure]
                  have mem1Raw : HeapRel tables (Spec.alloc h (.array (xs.push vS))).1 tRaw (am.extend h.size dst) :=
                    mem1.1.withReleased tRaw.released
                  have free1Raw : Free rest (Spec.alloc h (.array (xs.push vS))).1 tRaw (am.extend h.size dst) :=
                    mem1.2.withReleased tRaw.released
                  obtain ⟨t₂, rest₂, hDel, cur2, heap2, free2⟩ :=
                    mem1Raw.delete_in free1Raw (.heap l a (ext l a map) heapClass) hLiveP
                  rw [hDel]
                  have hEqHeap : (h.setIfInBounds l { c with live := false, rc := 0 }).push { object := .array (xs.push vS) } =
                      (Spec.alloc h (.array (xs.push vS))).1.setIfInBounds l { c with live := false, rc := 0 } :=
                    setIfInBounds_push_comm ltL
                  have hValRes : SpecValueRel (am.extend h.size dst) (.word32 dst)
                      (.object (.heap (h.setIfInBounds l { c with live := false, rc := 0 }).size)) := by
                    rw [Array.size_setIfInBounds]; exact val1
                  refine .inr (.inr ⟨_, _, _, { t₂ with released := rest₂ }, _, rfl, rfl, by simp, ext,
                    by rw [hEqHeap]; exact ⟨heap2.withReleased rest₂, free2.withReleased rest₂⟩, hValRes,
                    by change s.heapCursor ≤ t₂.heapCursor; rw [cur2]; exact grow1, ?_⟩)
                  change t₂.heapCursor + heapBytes h ≤ _
                  rw [cur2, hFinalB]
                  exact Nat.le_trans cost1 (Nat.le_add_right ..)
          | false =>
            -- Shared copy-on-write push!
            have hGuard : (false && decide (xs.size < hdr.aux2.toNat)) = false := rfl
            simp only [hGuard, Bool.false_eq_true, ↓reduceIte, hRdW]
            have hRetOk : ∃ h₁, retainsList h xs.toList = .ok h₁ :=
              retainsList_ok_of_live rel.1 fun u hu => by
                have huA : u ∈ xs := Array.mem_toList_iff.mp hu
                obtain ⟨i, hi, rfl⟩ := Array.getElem_of_mem huA
                obtain ⟨w0, _, ho0⟩ := hWElems i xs[i] (Array.getElem?_eq_getElem hi)
                exact ⟨w0, ho0, fun x pt => live x (hReachElem _ huA x pt)⟩
            obtain ⟨h₁, hRet⟩ := hRetOk
            rw [hRet]
            simp only [Spec.alloc]
            let newWords := words.push valWord
            let newCap := 2 * (xs.size + 1)
            have hNewSz : newWords.size = (xs.push vS).size := by simp [newWords, hWSz]
            have hNewElems : ∀ (i : Nat) (x : Value .bits32), (xs.push vS)[i]? = some x →
                ∃ w, newWords[i]? = some w ∧ SpecObjectRel am w x := by
              intro i x hx
              by_cases eqI : i = xs.size
              · subst eqI; rw [Array.getElem?_push_size] at hx; cases hx
                exact ⟨valWord, by show (words.push valWord)[xs.size]? = some valWord; rw [← hWSz, Array.getElem?_push_size], hValObj⟩
              · have ltI : i < xs.size := by
                  have := (Array.getElem?_eq_some_iff.mp hx).1; rw [Array.size_push] at this; omega
                rw [Array.getElem?_push_lt ltI, ← Array.getElem?_eq_getElem ltI] at hx
                obtain ⟨w0, hw0, ho0⟩ := hWElems i x hx
                exact ⟨w0, by rw [Array.getElem?_push_lt (by omega), ← Array.getElem?_eq_getElem (by omega)]; exact hw0, ho0⟩
            have hCopElems : ∀ (i : Nat) w u, words.toList[i]? = some w → xs.toList[i]? = some u →
                SpecObjectRel am w u := by
              intro i w u hw hu
              simp only [Array.getElem?_toList] at hw hu
              obtain ⟨w0, hw0, ho0⟩ := hWElems i u hu
              rw [hw] at hw0; cases hw0; exact ho0
            rcases placeSharedArray_related (what := "copy array on push") (newCap := newCap)
                rel hCell hLive hObj map hExcl hNewSz (by simp [newCap]; omega)
                hNewElems (by simp [hWSz]) hCopElems (residentArrayAllocationBytes_le_push xs vS) hRet w with
              ⟨e, hEx, hShort⟩ | ⟨t, dst, hOk, ext, memNext, valRes, grow, cost⟩
            · exact .inr (.inl ⟨_, _, e, rfl, hEx, Nat.lt_of_lt_of_le hShort (Nat.le_add_right ..)⟩)
            · exact .inr (.inr ⟨_, _, _, t, _, rfl, hOk,
                by simp [consumeSharedCell_size, retainsList_size hRet], ext, memNext, valRes, grow,
                Nat.le_trans cost (Nat.le_add_right ..)⟩)
      | @pop aC aS sz excl relA =>
        obtain ⟨_, p0, v0, p1, hz, _, _, hArrRd⟩ := planWrite_pop hpy
        obtain ⟨⟨l, c, xs⟩, hCellAt, hPairEq⟩ := Option.map_eq_some_iff.mp hArrRd
        cases hPairEq
        obtain ⟨rfl, hCell, hLive, hObj⟩ := arrayCellAt_some hCellAt
        cases hValA : relA.1 with
        | heap _ a map heapClass =>
          obtain ⟨words, hdr, hRead, hKind, hMark, hRes0, hSz, hCapLe, hAllocB, hLim, hRdW, hWSz, hWElems, hMemElems⟩ :=
            readArrayWords_of_rel rel.1 hCell hLive hObj map
          have hArrHdr := readResidentArrayHeader_of_facts heapClass hRead hKind hMark hRes0 (by rw [hSz]; exact hCapLe) hAllocB
          have hArrMem : Value.object (.heap l) ∈ q.args :=
            Array.mem_toList_iff.mp (List.of_mem_zip (a := p1) (by rw [hz]; simp)).2
          have hReachElem : ∀ u ∈ xs, ∀ x, pointsTo u x → Reachable h q.args x :=
            fun u hu x pt => .field (.root hArrMem rfl) hCell hLive (by rw [hObj]; exact hu) pt
          simp only [execWrite, execWriteHost, hCellAt]
          cases hExcl : c.exclusive with
          | true =>
            by_cases hPos : 0 < xs.size
            · simp only [hPos, ↓reduceIte, ↓reduceDIte, hRdW, Spec.alloc]
              have hLastLt : xs.size - 1 < xs.size := by omega
              obtain ⟨remW, hRemW, hRemObj⟩ := hWElems (xs.size - 1) xs[xs.size - 1] (Array.getElem?_eq_getElem hLastLt)
              rw [hRemW]
              have hPopSzU32 : xs.size - 1 < UInt32.size := by
                have := hdr.aux2.toBitVec.isLt; change hdr.aux2.toNat < UInt32.size at this; omega
              have hBound : a.value + headerBytes ≤ s.memory.size := by
                have := rel.1.frontier.cursorInBounds
                have := (MemoryState.PrefixExtension.readLiveHeader_facts s a hdr hRead).2.2.2.1; omega
              let hdr' : Header := { hdr with aux1 := UInt32.ofNat (xs.size - 1) }
              obtain ⟨mem1, wMem1, _⟩ := Header.write_spec s.memory a hdr' hBound
              let s1 : MemoryState := { s with memory := mem1 }
              have hWL : writeLiveHeader s a hdr' = .ok s1 := by unfold writeLiveHeader; rw [wMem1]; rfl
              have hPopRaw : writeResidentArrayLogicalSizeRaw s a (xs.size - 1) = .ok s1 := by
                unfold writeResidentArrayLogicalSizeRaw uint32Field
                rw [hArrHdr]
                simp only [show xs.size - 1 ≤ hdr.aux2.toNat by omega, hPopSzU32,
                  ↓reduceIte, Bind.bind, Except.bind]
                exact hWL
              rw [hPopRaw]
              have szMem1 : s1.memory.size = s.memory.size := Header.write_preserves_size _ _ _ _ hBound wMem1
              have hWrites : WritesOnly s s1 a.value (a.value + hdr.allocationBytes.toNat) :=
                ⟨rfl, szMem1, fun p out => Header.readByte_of_write_eq_ok_other _ _ _ _ p hBound wMem1 (by
                  have := (MemoryState.PrefixExtension.readLiveHeader_facts s a hdr hRead).2.2.2.1; omega)⟩
              have hRead1 : s1.readLiveHeader a = .ok hdr' := by
                obtain ⟨hc, _, hlv, hmin, hal, hsiz⟩ := MemoryState.PrefixExtension.readLiveHeader_facts s a hdr hRead
                have hraw := Header.read_of_write_eq_ok _ _ _ _ hBound wMem1
                simp [s1, MemoryState.readLiveHeader, hc, hraw, bind, Except.bind, hdr', hlv, hmin, hal, szMem1, hsiz]
                rfl
              have hExact1 : hdr'.ExactWords s1.memory a := Header.ExactWords.ofWrite_eq_ok hBound wMem1
              have hElems1 : ∀ (i : Nat) (x : Value .bits32), xs.pop[i]? = some x →
                  ∃ w, s1.memory.readWord32 (a.value + headerBytes + Fir.Wasm.Concrete.target.semanticSlotBytes * i) = .ok w ∧
                    SpecObjectRel am w x := by
                intro i x hx
                have ltPop : i < xs.size - 1 := by
                  have := (Array.getElem?_eq_some_iff.mp hx).1; rw [Array.size_pop] at this; exact this
                have hSlotOutH : ∀ p, a.value + headerBytes + Fir.Wasm.Concrete.target.semanticSlotBytes * i ≤ p →
                    p < a.value + headerBytes + Fir.Wasm.Concrete.target.semanticSlotBytes * i + 4 →
                    s1.memory.readByte p = s.memory.readByte p := fun p lo _ =>
                  Header.readByte_of_write_eq_ok_other _ _ _ _ p hBound wMem1 (.inr (by omega))
                have hReadEq : s1.memory.readWord32 (a.value + headerBytes + Fir.Wasm.Concrete.target.semanticSlotBytes * i) =
                    s.memory.readWord32 (a.value + headerBytes + Fir.Wasm.Concrete.target.semanticSlotBytes * i) := by
                  unfold LinearMemory.readWord32 LinearMemory.readUInt32
                  rw [hSlotOutH _ (by omega) (by omega), hSlotOutH _ (by omega) (by omega),
                    hSlotOutH _ (by omega) (by omega), hSlotOutH _ (by omega) (by omega)]
                rw [hReadEq]
                have hxOrig : xs[i]? = some x := by
                  rw [Array.getElem?_pop, ite_eq_left ltPop] at hx; exact hx
                exact hMemElems i x hxOrig
              have hMem1 := memRel_array_shrink_same rel hCell hLive hObj map hRead
                hWrites rfl hRead1 hExact1 (by simp [hdr', Array.size_pop])
                (by simpa [Array.size_pop] using (by omega : xs.size - 1 ≤ hdr.aux2.toNat))
                (by simpa [Array.size_pop] using hPopSzU32) hElems1
              let h1 := h.setIfInBounds l { c with object := .array xs.pop }
              have hReach1 : ∀ y, Reachable h1 (q.args.push xs[xs.size - 1]) y → Reachable h q.args y := by
                intro y ry; induction ry with
                | root m pt =>
                  rcases Array.mem_push.mp m with m0 | rfl
                  · exact .root m0 pt
                  · exact hReachElem xs[xs.size - 1] (Array.getElem_mem hLastLt) _ pt
                | field _prev cellK liveK fldK ptK ihR =>
                  rename_i k ck u _
                  by_cases eqK : k = l
                  · subst eqK
                    rw [array_getElem?_setIfInBounds_same h _ (Array.getElem?_eq_some_iff.mp hCell).1] at cellK
                    cases cellK
                    have hu : u ∈ xs := by
                      have : u ∈ xs.pop.toList := Array.mem_toList_iff.mpr fldK
                      rw [Array.toList_pop] at this
                      exact Array.mem_toList_iff.mp (List.dropLast_subset _ this)
                    exact hReachElem u hu _ ptK
                  · rw [array_getElem?_setIfInBounds_other h _ eqK] at cellK
                    exact .field ihR cellK liveK fldK ptK
              have hDc1 : DeadClean h1 h1 s1 am (q.args.push xs[xs.size - 1]) := deadClean_init fun x rx => by
                obtain ⟨cx, hcx, hlvx⟩ := live x (hReach1 x rx)
                by_cases eqX : x = l
                · subst eqX; exact ⟨_, array_getElem?_setIfInBounds_same h _ (Array.getElem?_eq_some_iff.mp hCell).1, hLive⟩
                · exact ⟨cx, by rw [array_getElem?_setIfInBounds_other h _ eqX]; exact hcx, hlvx⟩
              have hReachRem : ∀ x, pointsTo xs[xs.size - 1] x → Reachable h1 (q.args.push xs[xs.size - 1]) x :=
                fun x pt => .root (Array.mem_push_self ..) pt
              have hModePop : NoScalarFields h1 ∨ ∃ h2, Spec.release h1 xs[xs.size - 1] true none = .ok h2 := by
                rcases okOrNoScalar with ns | ⟨vO, hO, wO, rO, hOkM⟩ | hAl
                · left
                  intro i ci hci hlv u hu
                  by_cases eqI : l = i
                  · subst eqI
                    rw [array_getElem?_setIfInBounds_same h _ (Array.getElem?_eq_some_iff.mp hCell).1] at hci
                    cases hci
                    have hu' : u ∈ xs := by
                      have : u ∈ xs.pop.toList := Array.mem_toList_iff.mpr hu
                      rw [Array.toList_pop] at this
                      exact Array.mem_toList_iff.mp (List.dropLast_subset _ this)
                    exact ns l c hCell hLive u (by rw [hObj]; exact hu')
                  · rw [Array.getElem?_setIfInBounds_ne (h := eqI)] at hci
                    exact ns i ci hci hlv u hu
                · right
                  unfold arrayWriteMeaning at hOkM
                  simp only [fine, ite_true, hop,
                    Option.bind_some, hpy, execWrite, hCellAt, hExcl, hPos, ↓reduceDIte] at hOkM
                  cases hRelP : Spec.release h1 xs[xs.size - 1] true none with
                  | error _ => rw [hRelP] at hOkM; cases hOkM
                  | ok h2 => exact ⟨h2, rfl⟩
                · exfalso
                  have hPopOp : op = .pop := (planWrite_pop hpy).1
                  subst hPopOp
                  unfold isArrayAlloc at hAl
                  simp only [Bool.or_eq_true, beq_iff_eq] at hAl
                  rcases hAl with e | e <;> (rw [e] at hop; cases hop)
              rcases releaseOnce_agrees hModePop hMem1 hDc1 hRemObj hReachRem with
                ⟨e1, e2, hE1, hE2⟩ | ⟨h2, t2, rest2, hOk1, hOk2, cur2, hMem2, hDc2, hBytes2⟩
              · change _ ∨ _ ∨ _
                dsimp only [h1] at hE1
                simp only [hE1, show releaseOnce (s1, s1.released) remW true tables.descriptors = .error e2 from hE2]
                exact .inl ⟨_, rfl, rfl⟩
              · dsimp only [h1] at hOk1
                simp only [hOk1, show releaseOnce (s1, s1.released) remW true tables.descriptors = .ok (t2, rest2) from hOk2]
                rcases hDc2.deadAt l (.root (Array.mem_push.mpr (.inl hArrMem)) rfl) with
                  ⟨c2, hCell2, hLive2⟩ | ⟨hDead2, hAddr2⟩
                · have hSpecLive2 : Spec.live h2 l = .ok c2 := by
                    simp [Spec.live, Spec.need, Spec.ensure, hCell2, hLive2, Bind.bind, Except.bind, pure, Except.pure]
                  rw [hSpecLive2]; dsimp only
                  have hC1 : h1[l]? = some { c with object := .array xs.pop } :=
                    array_getElem?_setIfInBounds_same h _ (Array.getElem?_eq_some_iff.mp hCell).1
                  have hC2Eq : c2 = { c with object := .array xs.pop } :=
                    releaseAt_exclusive_preserved h.size (by simpa [Spec.release] using hOk1) hC1 hExcl hCell2 hLive2
                  subst hC2Eq
                  obtain ⟨hdr2, hRead2, _, _, hBody2⟩ := hMem2.1.at_live hCell2 hLive map
                  have hRead2Raw : t2.readLiveHeader a = .ok hdr2 := hRead2
                  rw [hRead2Raw]; dsimp only
                  obtain ⟨_, hExact2, _⟩ := hMem2.2.headers.header l _ a hdr2 hCell2 hLive map hRead2
                  simp only [ObjectRel] at hBody2
                  obtain ⟨_, _, hSz2, hCap2, _, _, hElems2⟩ := hBody2
                  have hHdr2Eq : hdr2 = { hdr2 with aux1 := UInt32.ofNat xs.pop.size } := by
                    cases hdr2; simp only [Header.mk.injEq, true_and, and_true]
                    apply UInt32.toNat_inj.mp
                    rw [hSz2, UInt32.toNat_ofNat_of_lt' (by simpa [Array.size_pop] using hPopSzU32)]
                  have hWritesRefl : WritesOnly { t2 with released := rest2 } { t2 with released := rest2 }
                      a.value (a.value + hdr2.allocationBytes.toNat) := ⟨rfl, rfl, fun _ _ => rfl⟩
                  obtain ⟨ext, memFinal, valRes⟩ := memRel_array_inPlace_move hMem2 hCell2 hExcl rfl map hRead2
                    hWritesRefl rfl hRead2 hExact2 hHdr2Eq hCap2
                    (by simpa [Array.size_pop] using hPopSzU32) hElems2
                  have hSz2Eq : h2.size = h.size :=
                    (release_size hOk1).trans Array.size_setIfInBounds
                  have hBytesH1 : heapBytes h1 + 8 = heapBytes h := by
                    have hObjDiff : objectBytes (.array xs.pop) + 8 = objectBytes c.object := by
                      rw [hObj]; simp only [objectBytes, Array.size_pop]; omega
                    have ltL := (Array.getElem?_eq_some_iff.mp hCell).1
                    have hSum : ∀ (as : List (HeapCell .bits32)) (i : Nat) (hi : i < as.length)
                        (d : HeapCell .bits32), objectBytes d.object + 8 = objectBytes as[i].object →
                        (as.set i d).foldl (fun n x => n + objectBytes x.object) 0 + 8 =
                        as.foldl (fun n x => n + objectBytes x.object) 0 := by
                      intro as; induction as with
                      | nil => intro i hi; simp at hi
                      | cons a0 as ihL =>
                        intro i hi d hd
                        have foldShift : ∀ (k : Nat) (bs : List (HeapCell .bits32)),
                            bs.foldl (fun n x => n + objectBytes x.object) k =
                            k + bs.foldl (fun n x => n + objectBytes x.object) 0 := by
                          intro k bs; induction bs generalizing k with
                          | nil => simp
                          | cons b bs ihB => simp only [List.foldl_cons]; rw [ihB, ihB (0 + _)]; omega
                        cases i with
                        | zero =>
                          simp only [List.getElem_cons_zero, List.set_cons_zero, List.foldl_cons, Nat.zero_add] at hd ⊢
                          rw [foldShift (objectBytes d.object), foldShift (objectBytes a0.object)]; omega
                        | succ i =>
                          simp only [List.set_cons_succ, List.foldl_cons, Nat.zero_add]
                          rw [foldShift (objectBytes a0.object), foldShift (objectBytes a0.object)]
                          have := ihL i (Nat.lt_of_succ_lt_succ hi) d (by simpa using hd); omega
                    have hcL : h.toList[l]'(by simpa using ltL) = c := by
                      have := Array.getElem?_eq_getElem ltL; rw [hCell] at this
                      simpa [Array.getElem_toList] using Option.some.inj this.symm
                    unfold heapBytes
                    rw [← Array.foldl_toList, ← Array.foldl_toList, array_toList_setIfInBounds h l _ ltL]
                    exact hSum h.toList l (by simpa using ltL) _ (by simpa [hcL] using hObjDiff)
                  have hBytesDet : heapBytes (h2.setIfInBounds l { c with object := .array xs.pop, live := false, rc := 0 }) = heapBytes h2 :=
                    heapBytes_objects Array.size_setIfInBounds fun i ci hci => by
                      by_cases eq : l = i
                      · subst eq; rw [hci] at hCell2; cases hCell2
                        exact ⟨{ c with object := .array xs.pop, live := false, rc := 0 },
                          array_getElem?_setIfInBounds_same h2 _ (Array.getElem?_eq_some_iff.mp hci).1, rfl⟩
                      · exact ⟨ci, by rwa [Array.getElem?_setIfInBounds_ne (h := eq)], rfl⟩
                  have hBytesFinal : heapBytes ((h2.setIfInBounds l { c with object := .array xs.pop, live := false, rc := 0 }).push
                      { object := .array xs.pop }) = heapBytes h2 + objectBytes (.array xs.pop) := by
                    have hF := heapBytes_alloc (h := h2.setIfInBounds l { c with object := .array xs.pop, live := false, rc := 0 }) (.array xs.pop)
                    dsimp only [Spec.alloc] at hF
                    rw [hBytesDet] at hF
                    exact hF
                  have hObjPopGe : 40 ≤ objectBytes (.array xs.pop) := by simp [objectBytes, headerBytes]; omega
                  have hBytes2' : heapBytes h2 = heapBytes h1 := hBytes2
                  have hGrow : heapBytes h ≤ heapBytes ((h2.setIfInBounds l { c with object := .array xs.pop, live := false, rc := 0 }).push { object := .array xs.pop }) := by
                    omega
                  have hCurEq : t2.heapCursor = s.heapCursor := cur2
                  exact .inr (.inr ⟨_, _, _, { t2 with released := rest2 }, _, rfl, rfl,
                    by simp [hSz2Eq], ext, memFinal, valRes, by change s.heapCursor ≤ t2.heapCursor; omega,
                    by change t2.heapCursor + heapBytes h ≤ _; rw [hCurEq]; exact Nat.le_trans (Nat.add_le_add_left hGrow _) (Nat.le_add_right ..)⟩)
                · have hSpecErr : ∃ e1, Spec.live h2 l = .error e1 := by
                    cases hl2 : h2[l]? with
                    | none => exact ⟨.invalid, by simp [Spec.live, Spec.need, hl2, Bind.bind, Except.bind]⟩
                    | some c2 => exact ⟨.invalid, by simp [Spec.live, Spec.need, Spec.ensure, hl2, hDead2 c2 hl2, Bind.bind, Except.bind]⟩
                  have hTgtErr : ∃ e2, t2.readLiveHeader a = .error e2 := by
                    cases hr2 : t2.readLiveHeader a with
                    | ok hdr2 => exact absurd hr2 ((hAddr2 a map).1 hdr2)
                    | error e2 => exact ⟨e2, rfl⟩
                  rw [hSpecErr.choose_spec, hTgtErr.choose_spec]
                  exact .inl ⟨_, rfl, rfl⟩
            · simp only [hPos, ↓reduceIte, ↓reduceDIte]
              exact .inr (.inr ⟨_, _, _, s, am, rfl, rfl, Nat.le_refl _, .refl _, rel, relA.1, Nat.le_refl _,
                Nat.le_add_right ..⟩)
          | false =>
            simp only [Bool.false_eq_true, ↓reduceIte, hRdW]
            have hPopSub : ∀ u ∈ xs.pop, u ∈ xs := fun u hu => by
              have : u ∈ xs.pop.toList := Array.mem_toList_iff.mpr hu
              rw [Array.toList_pop] at this
              exact Array.mem_toList_iff.mp (List.dropLast_subset _ this)
            have hRetOk : ∃ h₁, retainsList h xs.pop.toList = .ok h₁ :=
              retainsList_ok_of_live rel.1 fun u hu => by
                have huA : u ∈ xs := hPopSub u (Array.mem_toList_iff.mp hu)
                obtain ⟨i, hi, rfl⟩ := Array.getElem_of_mem huA
                obtain ⟨w0, _, ho0⟩ := hWElems i xs[i] (Array.getElem?_eq_getElem hi)
                exact ⟨w0, ho0, fun x pt => live x (hReachElem _ huA x pt)⟩
            obtain ⟨h₁, hRet⟩ := hRetOk
            rw [hRet]
            simp only [Spec.alloc]
            have hNewSz : words.pop.size = xs.pop.size := by simp [hWSz]
            have hNewElems : ∀ (i : Nat) (x : Value .bits32), xs.pop[i]? = some x →
                ∃ w, words.pop[i]? = some w ∧ SpecObjectRel am w x := by
              intro i x hx
              have ltPop : i < xs.size - 1 := by
                have := (Array.getElem?_eq_some_iff.mp hx).1; rw [Array.size_pop] at this; exact this
              rw [Array.getElem?_pop, ite_eq_left ltPop] at hx
              obtain ⟨w0, hw0, ho0⟩ := hWElems i x hx
              exact ⟨w0, by rw [Array.getElem?_pop, ite_eq_left (by omega)]; exact hw0, ho0⟩
            have hCopElems : ∀ (i : Nat) w u, words.pop.toList[i]? = some w → xs.pop.toList[i]? = some u →
                SpecObjectRel am w u := by
              intro i w u hw hu
              simp only [Array.getElem?_toList] at hw hu
              obtain ⟨w0, hw0, ho0⟩ := hNewElems i u hu
              rw [hw] at hw0; cases hw0; exact ho0
            rcases placeSharedArray_related (what := "copy array on pop") (newCap := words.pop.size)
                rel hCell hLive hObj map hExcl hNewSz (by omega)
                hNewElems (by simp [hWSz]) hCopElems (by rw [hNewSz]; exact residentArrayAllocationBytes_le_same xs.pop) hRet w with
              ⟨e, hEx, hShort⟩ | ⟨t, dst, hOk, ext, memNext, valRes, grow, cost⟩
            · exact .inr (.inl ⟨_, _, e, rfl, hEx, Nat.lt_of_lt_of_le hShort (Nat.le_add_right ..)⟩)
            · exact .inr (.inr ⟨_, _, _, t, _, rfl, hOk,
                by simp [consumeSharedCell_size, retainsList_size hRet], ext, memNext, valRes, grow,
                Nat.le_trans cost (Nat.le_add_right ..)⟩)
      | @set aC aS vC vS idx excl relA relV =>
        obtain ⟨_, p0, v0, p1, p2, idxV, p3, p4, v4, sz, hz, _, _, _, _, hValWord, _, hArrRd, hLtSz⟩ :=
          planWrite_set hpy
        obtain ⟨⟨l, c, xs⟩, hCellAt, hPairEq⟩ := Option.map_eq_some_iff.mp hArrRd
        cases hPairEq
        obtain ⟨rfl, hCell, hLive, hObj⟩ := arrayCellAt_some hCellAt
        cases hValA : relA.1 with
        | heap _ a map heapClass =>
          obtain ⟨valWord, rfl, hValObj⟩ := specObjectRel_of_valueRel_isWord relV.1 hValWord
          obtain ⟨words, hdr, hRead, hKind, hMark, hRes0, hSz, hCapLe, hAllocB, hLim, hRdW, hWSz, hWElems, hMemElems⟩ :=
            readArrayWords_of_rel rel.1 hCell hLive hObj map
          have hArrHdr := readResidentArrayHeader_of_facts heapClass hRead hKind hMark hRes0 (by rw [hSz]; exact hCapLe) hAllocB
          have hHdrSizes : arrayHeaderSizes s a = some (xs.size, hdr.aux2.toNat) := by
            simp [arrayHeaderSizes, hRead, hKind, hSz]
          have hArrMem : Value.object (.heap l) ∈ q.args :=
            Array.mem_toList_iff.mp (List.of_mem_zip (a := p1) (by rw [hz]; simp)).2
          have hReachElem : ∀ u ∈ xs, ∀ x, pointsTo u x → Reachable h q.args x :=
            fun u hu x pt => .field (.root hArrMem rfl) hCell hLive (by rw [hObj]; exact hu) pt
          simp only [execWrite, execWriteHost, hCellAt, hHdrSizes, hLtSz, ↓reduceIte, ↓reduceDIte]
          cases hExcl : c.exclusive with
          | true =>
            simp only [↓reduceIte, hRdW]
            obtain ⟨oldW, hOldW, hOldObj⟩ := hWElems idx xs[idx] (Array.getElem?_eq_getElem hLtSz)
            rw [hOldW]
            let off := a.value + headerBytes + Fir.Wasm.Concrete.target.semanticSlotBytes * idx
            have hAl := align8_ge (headerBytes + Fir.Wasm.Concrete.target.semanticSlotBytes * hdr.aux2.toNat)
            have offInBounds : off + 3 < s.memory.size := by
              have top := rel.1.frontier.cursorInBounds
              simp only [off, residentArrayAllocationBytes, Fir.Wasm.Concrete.target] at hAllocB hAl ⊢; omega
            obtain ⟨mem1, wMem1, szMem1, _, _, _, _, frame1⟩ :=
              LinearMemory.writeUInt32_spec s.memory off (UInt32.ofNat valWord.value) offInBounds
            let s1 : MemoryState := { s with memory := mem1 }
            have hWriteRaw : writeResidentArrayElementRaw s a idx valWord = .ok s1 := by
              unfold writeResidentArrayElementRaw LinearMemory.writeWord32
              rw [hArrHdr]
              simp only [hSz, hLtSz, ↓reduceIte, liftMemory, Bind.bind, Except.bind, pure, Except.pure,
                show a.value + headerBytes + Fir.Wasm.Concrete.target.semanticSlotBytes * idx = off from rfl, wMem1]
              rfl
            rw [hWriteRaw]
            have hWrites : WritesOnly s s1 (a.value + headerBytes) (a.value + hdr.allocationBytes.toNat) := by
              have inside : off + 4 ≤ a.value + hdr.allocationBytes.toNat := by
                simp only [off, residentArrayAllocationBytes, Fir.Wasm.Concrete.target] at hAllocB hAl ⊢; omega
              exact ⟨rfl, szMem1, fun p out => frame1 p (by omega) (by omega) (by omega) (by omega)⟩
            have hElems1 : ∀ (i : Nat) (x : Value .bits32), (xs.set idx vS hLtSz)[i]? = some x →
                ∃ w, s1.memory.readWord32 (a.value + headerBytes + Fir.Wasm.Concrete.target.semanticSlotBytes * i) = .ok w ∧
                  SpecObjectRel am w x := by
              intro i x hx
              by_cases eqI : i = idx
              · subst eqI; rw [Array.getElem?_set_self hLtSz] at hx; cases hx
                exact ⟨valWord, LinearMemory.readWord32_of_writeWord32_eq_ok s.memory mem1 off valWord offInBounds wMem1, hValObj⟩
              · rw [Array.getElem?_set_ne hLtSz (Ne.symm eqI)] at hx
                obtain ⟨w0, hw0, ho0⟩ := hMemElems i x hx
                refine ⟨w0, ?_, ho0⟩
                unfold LinearMemory.readWord32 at hw0 ⊢
                rw [LinearMemory.readUInt32_of_writeUInt32_eq_ok_other s.memory mem1 off _ _ offInBounds wMem1
                  (by simp only [off, Fir.Wasm.Concrete.target]; omega)]
                exact hw0
            have hMem1 := memRel_array_inPlace_same rel hCell hLive hObj map hRead hWrites rfl (Array.size_set ..) hElems1
            let h1 := h.setIfInBounds l { c with object := .array (xs.set idx vS hLtSz) }
            have hDc1 : DeadClean h1 h1 s1 am (q.args.push xs[idx]) := deadClean_init fun x rx => by
              have liveH1 : ∀ y, Reachable h1 (q.args.push xs[idx]) y → Reachable h q.args y := by
                intro y ry; induction ry with
                | root m pt =>
                  rcases Array.mem_push.mp m with m0 | rfl
                  · exact .root m0 pt
                  · exact hReachElem xs[idx] (Array.getElem_mem hLtSz) _ pt
                | field _prev cellK liveK fldK ptK ihR =>
                  rename_i k ck u _
                  by_cases eqK : k = l
                  · subst eqK
                    rw [array_getElem?_setIfInBounds_same h _ (Array.getElem?_eq_some_iff.mp hCell).1] at cellK
                    cases cellK
                    obtain ⟨j, hj, rfl⟩ := Array.getElem_of_mem fldK
                    simp only [HeapObject.fields, Array.size_set] at hj
                    simp only [HeapObject.fields] at ptK
                    by_cases eqJ : idx = j
                    · subst eqJ; simp only [Array.getElem_set_self] at ptK
                      exact .root (Array.mem_toList_iff.mp (List.of_mem_zip (a := p3) (by rw [hz]; simp)).2) ptK
                    · rw [Array.getElem_set_ne (h := eqJ) (pj := hj)] at ptK
                      exact hReachElem xs[j] (Array.getElem_mem hj) _ ptK
                  · rw [array_getElem?_setIfInBounds_other h _ eqK] at cellK
                    exact .field ihR cellK liveK fldK ptK
              obtain ⟨cx, hcx, hlvx⟩ := live x (liveH1 x rx)
              by_cases eqX : x = l
              · subst eqX; exact ⟨_, array_getElem?_setIfInBounds_same h _ (Array.getElem?_eq_some_iff.mp hCell).1, hLive⟩
              · exact ⟨cx, by rw [array_getElem?_setIfInBounds_other h _ eqX]; exact hcx, hlvx⟩
            have hReachOld : ∀ x, pointsTo xs[idx] x → Reachable h1 (q.args.push xs[idx]) x :=
              fun x pt => .root (Array.mem_push_self ..) pt
            have hModeSet : NoScalarFields h1 ∨ ∃ h2, Spec.release h1 xs[idx] true none = .ok h2 := by
              rcases okOrNoScalar with ns | ⟨vO, hO, wO, rO, hOkM⟩ | hAl
              · left
                intro i ci hci hlv u hu
                by_cases eqI : l = i
                · subst eqI
                  rw [array_getElem?_setIfInBounds_same h _ (Array.getElem?_eq_some_iff.mp hCell).1] at hci
                  cases hci
                  obtain ⟨j, hj, rfl⟩ := Array.getElem_of_mem hu
                  simp only [HeapObject.fields, Array.size_set] at hj
                  by_cases eqJ : idx = j
                  · subst eqJ; simp only [HeapObject.fields, Array.getElem_set_self]
                    intro sv hSv; rw [hSv] at hValWord; cases hValWord
                  · simp only [HeapObject.fields]
                    rw [Array.getElem_set_ne (h := eqJ) (pj := hj)]
                    exact ns l c hCell hLive xs[j] (by rw [hObj]; exact Array.getElem_mem hj)
                · rw [Array.getElem?_setIfInBounds_ne (h := eqI)] at hci
                  exact ns i ci hci hlv u hu
              · right
                unfold arrayWriteMeaning at hOkM
                simp only [fine, ite_true, hop,
                  Option.bind_some, hpy, execWrite, hCellAt, hLtSz, hExcl, ↓reduceDIte] at hOkM
                cases hRelS : Spec.release h1 xs[idx] true none with
                | error _ => rw [hRelS] at hOkM; cases hOkM
                | ok h2 => exact ⟨h2, rfl⟩
              · exfalso
                have hSetOp := (planWrite_set hpy).1
                rcases hSetOp with rfl | rfl <;>
                  (unfold isArrayAlloc at hAl; simp only [Bool.or_eq_true, beq_iff_eq] at hAl;
                   rcases hAl with e | e <;> (rw [e] at hop; cases hop))
            rcases releaseOnce_agrees hModeSet hMem1 hDc1 hOldObj hReachOld with
              ⟨e1, e2, hE1, hE2⟩ | ⟨h2, t2, rest2, hOk1, hOk2, cur2, hMem2, _, hBytes2⟩
            · dsimp only [h1] at hE1
              simp only [hE1, show releaseOnce (s1, s1.released) oldW true tables.descriptors = .error e2 from hE2]
              exact .inl ⟨_, rfl, rfl⟩
            · dsimp only [h1] at hOk1
              simp only [hOk1, show releaseOnce (s1, s1.released) oldW true tables.descriptors = .ok (t2, rest2) from hOk2]
              have hSz2 : h2.size = h.size := (release_size hOk1).trans Array.size_setIfInBounds
              have hBytesH1 : heapBytes h1 = heapBytes h := by
                have hObjBytes : objectBytes (.array (xs.set idx vS hLtSz)) = objectBytes c.object := by
                  rw [hObj]; simp [objectBytes]
                have ltL := (Array.getElem?_eq_some_iff.mp hCell).1
                have foldEq (hA : Heap .bits32) :
                    heapBytes hA = (hA.map fun x => objectBytes x.object).foldl (· + ·) 0 := by
                  rw [Array.foldl_map]; rfl
                rw [foldEq, foldEq]
                have hMapEq : h1.map (fun x => objectBytes x.object) = h.map (fun x => objectBytes x.object) := by
                  apply Array.ext_getElem?
                  intro i
                  rw [Array.getElem?_map, Array.getElem?_map]
                  by_cases eq : l = i
                  · subst eq; rw [array_getElem?_setIfInBounds_same h _ ltL, hCell]; simp [hObjBytes]
                  · rw [Array.getElem?_setIfInBounds_ne (h := eq)]
                rw [hMapEq]
              have hCurEq : t2.heapCursor = s.heapCursor := cur2
              exact .inr (.inr ⟨_, _, _, { t2 with released := rest2 }, am, rfl, rfl, by omega, .refl _,
                hMem2, relA.1, by change s.heapCursor ≤ t2.heapCursor; omega,
                by change t2.heapCursor + heapBytes h ≤ _; rw [hCurEq, hBytes2, hBytesH1]; omega⟩)
          | false =>
            simp only [Bool.false_eq_true, ↓reduceIte, hRdW]
            have hLtW : idx < words.size := by omega
            simp only [hLtW, ↓reduceDIte]
            have hRetOk : ∃ h₁, retainsList h (xs.toList.eraseIdx idx) = .ok h₁ :=
              retainsList_ok_of_live rel.1 fun u hu => by
                have huA : u ∈ xs := Array.mem_toList_iff.mp (List.mem_of_mem_eraseIdx hu)
                obtain ⟨i, hi, rfl⟩ := Array.getElem_of_mem huA
                obtain ⟨w0, _, ho0⟩ := hWElems i xs[i] (Array.getElem?_eq_getElem hi)
                exact ⟨w0, ho0, fun x pt => live x (hReachElem _ huA x pt)⟩
            obtain ⟨h₁, hRet⟩ := hRetOk
            rw [hRet]
            simp only [Spec.alloc]
            have hNewSz : (words.set idx valWord hLtW).size = (xs.set idx vS hLtSz).size := by simp [hWSz]
            have hNewElems : ∀ (i : Nat) (x : Value .bits32), (xs.set idx vS hLtSz)[i]? = some x →
                ∃ w, (words.set idx valWord hLtW)[i]? = some w ∧ SpecObjectRel am w x := by
              intro i x hx
              by_cases eqI : i = idx
              · subst eqI; rw [Array.getElem?_set_self hLtSz] at hx; cases hx
                exact ⟨valWord, Array.getElem?_set_self hLtW, hValObj⟩
              · rw [Array.getElem?_set_ne hLtSz (Ne.symm eqI)] at hx
                obtain ⟨w0, hw0, ho0⟩ := hWElems i x hx
                exact ⟨w0, by rw [Array.getElem?_set_ne hLtW (Ne.symm eqI)]; exact hw0, ho0⟩
            have hCopLen : (words.toList.eraseIdx idx).length = (xs.toList.eraseIdx idx).length := by
              simp [List.length_eraseIdx, hWSz]
            have hCopElems : ∀ (i : Nat) w u, (words.toList.eraseIdx idx)[i]? = some w →
                (xs.toList.eraseIdx idx)[i]? = some u → SpecObjectRel am w u := by
              intro i w u hw hu
              by_cases ltI : i < idx
              · rw [List.getElem?_eraseIdx_of_lt ltI] at hw hu
                simp only [Array.getElem?_toList] at hw hu
                obtain ⟨w0, hw0, ho0⟩ := hWElems i u hu
                rw [hw] at hw0; cases hw0; exact ho0
              · have geI : idx ≤ i := Nat.le_of_not_lt ltI
                rw [List.getElem?_eraseIdx_of_ge geI] at hw hu
                simp only [Array.getElem?_toList] at hw hu
                obtain ⟨w0, hw0, ho0⟩ := hWElems (i + 1) u hu
                rw [hw] at hw0; cases hw0; exact ho0
            rcases placeSharedArray_related (what := "copy array on set") (newCap := words.size)
                rel hCell hLive hObj map hExcl hNewSz (by simp [hWSz])
                hNewElems hCopLen hCopElems (by simpa [hWSz] using residentArrayAllocationBytes_le_same (xs.set idx vS hLtSz))
                hRet w with
              ⟨e, hEx, hShort⟩ | ⟨t, dst, hOk, ext, memNext, valRes, grow, cost⟩
            · exact .inr (.inl ⟨_, _, e, rfl, hEx, Nat.lt_of_lt_of_le hShort (Nat.le_add_right ..)⟩)
            · exact .inr (.inr ⟨_, _, _, t, _, rfl, hOk,
                by simp [consumeSharedCell_size, retainsList_size hRet], ext, memNext, valRes, grow,
                Nat.le_trans cost (Nat.le_add_right ..)⟩)
      | @swap aC aS ki kj excl relA =>
        obtain ⟨_, p0, v0, p1, p2, iV, p3, jV, p4, v4, p5, v5, sz, hz, _, _, _, _, _, _, hArrRd, hki, hkj⟩ :=
          planWrite_swap hpy
        obtain ⟨⟨l, c, xs⟩, hCellAt, hPairEq⟩ := Option.map_eq_some_iff.mp hArrRd
        cases hPairEq
        obtain ⟨rfl, hCell, hLive, hObj⟩ := arrayCellAt_some hCellAt
        cases hValA : relA.1 with
        | heap _ a map heapClass =>
          obtain ⟨words, hdr, hRead, hKind, hMark, hRes0, hSz, hCapLe, hAllocB, hLim, hRdW, hWSz, hWElems, hMemElems⟩ :=
            readArrayWords_of_rel rel.1 hCell hLive hObj map
          have hArrHdr := readResidentArrayHeader_of_facts heapClass hRead hKind hMark hRes0 (by rw [hSz]; exact hCapLe) hAllocB
          have hHdrSizes : arrayHeaderSizes s a = some (xs.size, hdr.aux2.toNat) := by
            simp [arrayHeaderSizes, hRead, hKind, hSz]
          have hArrMem : Value.object (.heap l) ∈ q.args :=
            Array.mem_toList_iff.mp (List.of_mem_zip (a := p1) (by rw [hz]; simp)).2
          have hReachElem : ∀ u ∈ xs, ∀ x, pointsTo u x → Reachable h q.args x :=
            fun u hu x pt => .field (.root hArrMem rfl) hCell hLive (by rw [hObj]; exact hu) pt
          have hBothLt : (ki < xs.size && kj < xs.size) = true := by simp [hki, hkj]
          simp only [execWrite, execWriteHost, hCellAt, hHdrSizes, hki, hkj, ↓reduceDIte]
          cases hExcl : c.exclusive with
          | true =>
            simp only [↓reduceIte]
            obtain ⟨wi, hRdI, hObjI⟩ := hMemElems ki xs[ki] (Array.getElem?_eq_getElem hki)
            obtain ⟨wj, hRdJ, hObjJ⟩ := hMemElems kj xs[kj] (Array.getElem?_eq_getElem hkj)
            let offI := a.value + headerBytes + Fir.Wasm.Concrete.target.semanticSlotBytes * ki
            let offJ := a.value + headerBytes + Fir.Wasm.Concrete.target.semanticSlotBytes * kj
            have hAl := align8_ge (headerBytes + Fir.Wasm.Concrete.target.semanticSlotBytes * hdr.aux2.toNat)
            have inI : offI + 3 < s.memory.size := by
              have top := rel.1.frontier.cursorInBounds
              simp only [offI, residentArrayAllocationBytes, Fir.Wasm.Concrete.target] at hAllocB hAl ⊢; omega
            obtain ⟨mem1, wMem1, szMem1, _, _, _, _, frame1⟩ :=
              LinearMemory.writeUInt32_spec s.memory offI (UInt32.ofNat wj.value) inI
            let s1 : MemoryState := { s with memory := mem1 }
            have hRead1 : s1.readLiveHeader a = .ok hdr :=
              readLiveHeader_of_bytes_eq (Nat.le_of_eq szMem1.symm) hRead fun p lo hi =>
                frame1 p (by simp [offI]; omega) (by simp [offI]; omega) (by simp [offI]; omega) (by simp [offI]; omega)
            have hArrHdr1 := readResidentArrayHeader_of_facts heapClass hRead1 hKind hMark hRes0 (by rw [hSz]; exact hCapLe) hAllocB
            have inJ : offJ + 3 < s1.memory.size := by
              rw [szMem1]; have top := rel.1.frontier.cursorInBounds
              simp only [offJ, residentArrayAllocationBytes, Fir.Wasm.Concrete.target] at hAllocB hAl ⊢; omega
            obtain ⟨mem2, wMem2, szMem2, _, _, _, _, frame2⟩ :=
              LinearMemory.writeUInt32_spec s1.memory offJ (UInt32.ofNat wi.value) inJ
            let s2 : MemoryState := { s1 with memory := mem2 }
            have hSwapRaw : swapResidentArrayElementsRaw s a ki kj = .ok s2 := by
              unfold swapResidentArrayElementsRaw readResidentArrayElementBorrowed writeResidentArrayElementRaw
                LinearMemory.writeWord32
              rw [hArrHdr]
              simp only [hSz, hki, hkj, hRdI, hRdJ, ↓reduceIte, liftMemory, Bind.bind, Except.bind, pure, Except.pure]
              have hw1 : s.memory.writeUInt32 (a.value + headerBytes + Fir.Wasm.Concrete.target.semanticSlotBytes * ki)
                  (UInt32.ofNat wj.value) = .ok mem1 := wMem1
              rw [hw1]
              have hs1 : ({ s with memory := mem1 } : MemoryState) = s1 := rfl
              simp only [hs1, hArrHdr1, hSz, hkj, ↓reduceIte]
              have hw2 : s1.memory.writeUInt32 (a.value + headerBytes + Fir.Wasm.Concrete.target.semanticSlotBytes * kj)
                  (UInt32.ofNat wi.value) = .ok mem2 := wMem2
              rw [hw2]
            rw [hSwapRaw]
            have hWrites : WritesOnly s s2 (a.value + headerBytes) (a.value + hdr.allocationBytes.toNat) := by
              have insI : offI + 4 ≤ a.value + hdr.allocationBytes.toNat := by
                simp only [offI, residentArrayAllocationBytes, Fir.Wasm.Concrete.target] at hAllocB hAl ⊢; omega
              have insJ : offJ + 4 ≤ a.value + hdr.allocationBytes.toNat := by
                simp only [offJ, residentArrayAllocationBytes, Fir.Wasm.Concrete.target] at hAllocB hAl ⊢; omega
              refine ⟨rfl, szMem2.trans szMem1, fun p out => ?_⟩
              rw [frame2 p (by omega) (by omega) (by omega) (by omega)]
              exact frame1 p (by omega) (by omega) (by omega) (by omega)
            have hElems2 : ∀ (k : Nat) (x : Value .bits32), (xs.swap ki kj hki hkj)[k]? = some x →
                ∃ w, s2.memory.readWord32 (a.value + headerBytes + Fir.Wasm.Concrete.target.semanticSlotBytes * k) = .ok w ∧
                  SpecObjectRel am w x := by
              intro k x hx
              have ltK : k < xs.size := by
                have := (Array.getElem?_eq_some_iff.mp hx).1; rw [Array.size_swap] at this; exact this
              rw [Array.getElem?_eq_getElem (by simpa using ltK), Array.getElem_swap] at hx
              by_cases eqJ : k = kj
              · subst k
                have hValX : x = xs[ki] := by
                  by_cases eqIJ : ki = kj
                  · subst eqIJ; simp at hx; exact hx.symm
                  · simp [Ne.symm eqIJ] at hx; exact hx.symm
                subst hValX
                exact ⟨wi, LinearMemory.readWord32_of_writeWord32_eq_ok s1.memory mem2 offJ wi inJ wMem2, hObjI⟩
              · by_cases eqI : k = ki
                · subst k
                  simp at hx; subst hx
                  have hReadM1 := LinearMemory.readWord32_of_writeWord32_eq_ok s.memory mem1 offI wj inI wMem1
                  refine ⟨wj, ?_, hObjJ⟩
                  unfold LinearMemory.readWord32 at hReadM1 ⊢
                  rw [LinearMemory.readUInt32_of_writeUInt32_eq_ok_other s1.memory mem2 offJ offI _ inJ wMem2
                    (by simp only [offI, offJ, Fir.Wasm.Concrete.target]; omega)]
                  exact hReadM1
                · simp [eqI, eqJ] at hx; subst hx
                  obtain ⟨w0, hw0, ho0⟩ := hMemElems k xs[k] (Array.getElem?_eq_getElem ltK)
                  refine ⟨w0, ?_, ho0⟩
                  unfold LinearMemory.readWord32 at hw0 ⊢
                  rw [LinearMemory.readUInt32_of_writeUInt32_eq_ok_other s1.memory mem2 offJ _ _ inJ wMem2
                    (by simp only [offJ, Fir.Wasm.Concrete.target]; omega)]
                  rw [LinearMemory.readUInt32_of_writeUInt32_eq_ok_other s.memory mem1 offI _ _ inI wMem1
                    (by simp only [offI, Fir.Wasm.Concrete.target]; omega)]
                  exact hw0
            have hMem2 := memRel_array_inPlace_same rel hCell hLive hObj map hRead hWrites rfl (Array.size_swap ..) hElems2
            have hBytesEq : heapBytes (h.setIfInBounds l { c with object := .array (xs.swap ki kj hki hkj) }) = heapBytes h := by
              have hObjBytes : objectBytes (.array (xs.swap ki kj hki hkj)) = objectBytes c.object := by
                rw [hObj]; simp [objectBytes]
              have ltL := (Array.getElem?_eq_some_iff.mp hCell).1
              have foldEq (hA : Heap .bits32) :
                  heapBytes hA = (hA.map fun x => objectBytes x.object).foldl (· + ·) 0 := by
                rw [Array.foldl_map]; rfl
              rw [foldEq, foldEq]
              have hMapEq : (h.setIfInBounds l { c with object := .array (xs.swap ki kj hki hkj) }).map (fun x => objectBytes x.object) =
                  h.map (fun x => objectBytes x.object) := by
                apply Array.ext_getElem?
                intro i
                rw [Array.getElem?_map, Array.getElem?_map]
                by_cases eq : l = i
                · subst eq; rw [array_getElem?_setIfInBounds_same h _ ltL, hCell]; simp [hObjBytes]
                · rw [Array.getElem?_setIfInBounds_ne (h := eq)]
              rw [hMapEq]
            exact .inr (.inr ⟨_, _, _, s2, am, rfl, rfl, by simp, .refl _, hMem2, relA.1, Nat.le_refl _,
              by change s.heapCursor + heapBytes h ≤ _; rw [hBytesEq]; exact Nat.le_add_right ..⟩)
          | false =>
            simp only [Bool.false_eq_true, ↓reduceIte, hRdW]
            have hkiW : ki < words.size := by omega
            have hkjW : kj < words.size := by omega
            simp only [hkiW, hkjW, ↓reduceDIte]
            have hRetOk : ∃ h₁, retainsList h xs.toList = .ok h₁ :=
              retainsList_ok_of_live rel.1 fun u hu => by
                have huA : u ∈ xs := Array.mem_toList_iff.mp hu
                obtain ⟨i, hi, rfl⟩ := Array.getElem_of_mem huA
                obtain ⟨w0, _, ho0⟩ := hWElems i xs[i] (Array.getElem?_eq_getElem hi)
                exact ⟨w0, ho0, fun x pt => live x (hReachElem _ huA x pt)⟩
            obtain ⟨h₁, hRet⟩ := hRetOk
            rw [hRet]
            simp only [Spec.alloc]
            have hNewSz : (words.swap ki kj hkiW hkjW).size = (xs.swap ki kj hki hkj).size := by simp [hWSz]
            have hNewElems : ∀ (k : Nat) (x : Value .bits32), (xs.swap ki kj hki hkj)[k]? = some x →
                ∃ w, (words.swap ki kj hkiW hkjW)[k]? = some w ∧ SpecObjectRel am w x := by
              intro k x hx
              have ltK : k < xs.size := by
                have := (Array.getElem?_eq_some_iff.mp hx).1; rw [Array.size_swap] at this; exact this
              rw [Array.getElem?_eq_getElem (by simpa using ltK), Array.getElem_swap] at hx
              rw [Array.getElem?_eq_getElem (by simpa [hWSz] using ltK), Array.getElem_swap]
              split at hx
              · next h1 =>
                simp only [h1, ↓reduceIte]
                obtain ⟨w0, hw0, ho0⟩ := hWElems kj xs[kj] (Array.getElem?_eq_getElem hkj)
                rw [Array.getElem?_eq_getElem hkjW] at hw0; cases hw0; cases hx; exact ⟨_, rfl, ho0⟩
              · next h1 =>
                simp only [h1, ↓reduceIte]
                split at hx
                · next h2 =>
                  simp only [h2, ↓reduceIte]
                  obtain ⟨w0, hw0, ho0⟩ := hWElems ki xs[ki] (Array.getElem?_eq_getElem hki)
                  rw [Array.getElem?_eq_getElem hkiW] at hw0; cases hw0; cases hx; exact ⟨_, rfl, ho0⟩
                · next h2 =>
                  simp only [h2, ↓reduceIte]
                  obtain ⟨w0, hw0, ho0⟩ := hWElems k xs[k] (Array.getElem?_eq_getElem ltK)
                  rw [Array.getElem?_eq_getElem (by omega)] at hw0; cases hw0; cases hx; exact ⟨_, rfl, ho0⟩
            have hCopElems : ∀ (i : Nat) w u, words.toList[i]? = some w → xs.toList[i]? = some u →
                SpecObjectRel am w u := by
              intro i w u hw hu
              simp only [Array.getElem?_toList] at hw hu
              obtain ⟨w0, hw0, ho0⟩ := hWElems i u hu
              rw [hw] at hw0; cases hw0; exact ho0
            rcases placeSharedArray_related (what := "copy array on swap") (newCap := words.size)
                rel hCell hLive hObj map hExcl hNewSz (by simp [hWSz])
                hNewElems (by simp [hWSz]) hCopElems
                (by simpa [hWSz] using residentArrayAllocationBytes_le_same (xs.swap ki kj hki hkj)) hRet w with
              ⟨e, hEx, hShort⟩ | ⟨t, dst, hOk, ext, memNext, valRes, grow, cost⟩
            · exact .inr (.inl ⟨_, _, e, rfl, hEx, Nat.lt_of_lt_of_le hShort (Nat.le_add_right ..)⟩)
            · exact .inr (.inr ⟨_, _, _, t, _, rfl, hOk,
                by simp [consumeSharedCell_size, retainsList_size hRet], ext, memNext, valRes, grow,
                Nat.le_trans cost (Nat.le_add_right ..)⟩)

/-- `OracleRel` for all 7 clean `Array` write/alloc primitives on `MemRel true` + `NoScalarFields`
(private requests; public IO requests go to `denySource`/`denyTarget`, matching
`ArrayHost.Serves`). -/
theorem arrayWriteHostIn_oracleRel (m : Spec.Module) (tables : ClosureTables) :
    ∀ (q : Request .bits32) (h : Heap .bits32) (s : MemoryState) (am : AddrMap)
      (args : Array ConcreteValue) (w : Nat),
      q.wellFormed m → q.typed h = true → LiveArgs h q.args →
      MemRel true tables h s am → NoScalarFields h →
      TraceRel (SpecValueRel am) args q.args →
      match (if q.publicIO then denySource q h w else arrayWriteMeaning q h w) with
      | .refuse reason => besidePublic m (arrayWriteHostIn tables.descriptors m) denyTarget q.name args s w = .refuse reason
      | .panic msg => besidePublic m (arrayWriteHostIn tables.descriptors m) denyTarget q.name args s w = .panic msg
      | .ok resVal h' w' report? =>
          (∃ witness, besidePublic m (arrayWriteHostIn tables.descriptors m) denyTarget q.name args s w = .exhausted witness) ∨
          (∃ tRes mem' addrMap' event?,
            besidePublic m (arrayWriteHostIn tables.descriptors m) denyTarget q.name args s w = .ok tRes mem' w' event? ∧
            h.size ≤ h'.size ∧ am.Extends addrMap' ∧ MemRel true tables h' mem' addrMap' ∧
            SpecValueRel addrMap' tRes resVal ∧
            if q.publicIO || report?.isSome then True else event? = none) := by
  intro q h s am args w wf _ live rel ns vals
  have io : (m.metaOf q.name).publicIO = q.publicIO := by
    obtain ⟨_, _, _, _, _, _, io, _⟩ := wf; exact io
  simp only [besidePublic, io]
  cases pub : q.publicIO with
  | true => rfl
  | false =>
    simp only [Bool.false_eq_true, ite_false]
    rcases arrayWriteHostIn_related m w wf live rel vals (.inl ns) with
      ⟨r, src, tgt⟩ | ⟨v, h', e, src, tgt, _⟩ | ⟨v, h', x, t, am', src, tgt, sz, ext, next, val, _, _⟩
    · rw [src, tgt]
    · rw [src]; exact .inl ⟨e, tgt⟩
    · rw [src]; exact .inr ⟨x, t, am', none, tgt, sz, ext, next, val, by simp⟩

/-- `Frugal` for all 7 clean `Array` write/alloc primitives on `MemRel true` (100% unconditional). -/
theorem arrayWriteHostIn_frugal (m : Spec.Module) (tables : ClosureTables) :
    Frugal m (MemRel true tables) arrayWriteMeaning (arrayWriteHostIn tables.descriptors m) := by
  intro q h s am args w wf _ live rel vals
  constructor
  · intro v h' w' r ok room e hEx
    rcases arrayWriteHostIn_related m w wf live rel vals (.inr (.inl ⟨v, h', w', r, ok⟩)) with
      ⟨_, src, _⟩ | ⟨_, _, _, src, _, short⟩ | ⟨_, _, _, _, _, _, tgt, _, _, _, _, _, _⟩
    · rw [src] at ok; cases ok
    · rw [src] at ok; cases ok; omega
    · rw [tgt] at hEx; cases hEx
  · intro v h' w' r x t z e ok hTgt
    rcases arrayWriteHostIn_related m w wf live rel vals (.inr (.inl ⟨v, h', w', r, ok⟩)) with
      ⟨_, src, _⟩ | ⟨_, _, _, _, tgt, _⟩ | ⟨_, _, _, _, _, src, tgt, _, _, _, _, _, cost⟩
    · rw [src] at ok; cases ok
    · rw [tgt] at hTgt; cases hTgt
    · rw [src] at ok; rw [tgt] at hTgt; cases ok; cases hTgt; exact cost

/-! ## 9. Unconditional `arrayAllocHostIn` & `Serves arrayAllocPrimitives arrayAllocHost` -/

private theorem arrayWriteHostIn_alloc_descriptors (d₁ d₂ : ClosureDescriptorTable) (m : Spec.Module)
    {f : Name} (ha : isArrayAlloc f = true) (args : Array ConcreteValue) (s : MemoryState) (w : Nat) :
    arrayWriteHostIn d₁ m f args s w = arrayWriteHostIn d₂ m f args s w := by
  unfold arrayWriteHostIn
  cases hD : m.program.findDecl? f with
  | none => rfl
  | some d =>
    dsimp only
    split
    · have hOp : ∃ op, writeOp f = some op ∧ (op = .mkEmpty ∨ op = .emptyWithCapacity) := by
        unfold isArrayAlloc at ha; simp only [Bool.or_eq_true, beq_iff_eq] at ha
        rcases ha with rfl | rfl
        · exact ⟨.mkEmpty, by simp [writeOp], .inl rfl⟩
        · exact ⟨.emptyWithCapacity, by simp [writeOp], .inr rfl⟩
      obtain ⟨op, hOp, hKind⟩ := hOp
      rw [hOp]; simp only [Option.bind_some]
      cases hp : planWrite (hostWriteReader s) op (d.params.toList.zip args.toList) with
      | none => rfl
      | some pl =>
        obtain ⟨cap, rfl⟩ : ∃ cap, pl = .alloc cap := by
          rcases hKind with rfl | rfl <;>
            cases hps : d.params.toList.zip args.toList with
            | nil => rw [hps] at hp; simp [planWrite] at hp
            | cons x0 r0 =>
              cases r0 with
              | nil => rw [hps] at hp; simp [planWrite] at hp
              | cons x1 r1 =>
                cases r1 with
                | nil =>
                  rw [hps] at hp; simp only [planWrite] at hp
                  split at hp
                  · cases hN : (hostWriteReader s).nat x1.1 x1.2 with
                    | none => rw [hN] at hp; cases hp
                    | some cap => rw [hN] at hp; cases hp; exact ⟨cap, rfl⟩
                  · cases hp
                | cons _ _ => rw [hps] at hp; simp [planWrite] at hp
        rfl
    · rfl

theorem arrayAllocHostIn_related (m : Spec.Module) {q : Request .bits32} {args : Array ConcreteValue} (w : Nat)
    (wf : q.wellFormed m) (live : LiveArgs h q.args) (rel : MemRel true tables h s am)
    (vals : TraceRel (SpecValueRel am) args q.args) :
    (∃ r, arrayAllocMeaning q h w = .refuse r ∧ arrayAllocHostIn m q.name args s w = .refuse r) ∨
    (∃ v h' e, arrayAllocMeaning q h w = .ok v h' w none ∧
      arrayAllocHostIn m q.name args s w = .exhausted e ∧
      wordModulus + heapBytes h < s.heapCursor + heapBytes h' + requestBytes h q) ∨
    ∃ v h' x t am', arrayAllocMeaning q h w = .ok v h' w none ∧
      arrayAllocHostIn m q.name args s w = .ok x t w none ∧
      h.size ≤ h'.size ∧ am.Extends am' ∧ MemRel true tables h' t am' ∧
      SpecValueRel am' x v ∧ s.heapCursor ≤ t.heapCursor ∧
      t.heapCursor + heapBytes h ≤ s.heapCursor + heapBytes h' + requestBytes h q := by
  unfold arrayAllocMeaning arrayAllocHostIn
  cases ha : isArrayAlloc q.name with
  | false => exact .inl ⟨_, rfl, rfl⟩
  | true =>
    simp only [ite_true]
    rw [arrayWriteHostIn_alloc_descriptors #[] tables.descriptors m ha]
    exact arrayWriteHostIn_related (tables := tables) m w wf live rel vals (.inr (.inr ha))

/-- `OracleRel` for `arrayAllocPrimitives` (`Array.mkEmpty`, `Array.emptyWithCapacity`)
on `MemRel true`. -/
theorem arrayAllocHostIn_oracleRel (m : Spec.Module) (tables : ClosureTables) :
    OracleRel m (MemRel true tables) (withPublic arrayAllocPrimitives denySource)
      (besidePublic m (arrayAllocHostIn m) denyTarget) := by
  intro q h s am args w wf _ live rel vals
  have io : (m.metaOf q.name).publicIO = q.publicIO := by
    obtain ⟨_, _, _, _, _, _, io, _⟩ := wf; exact io
  simp only [withPublic, besidePublic, io]
  cases pub : q.publicIO with
  | true => rfl
  | false =>
    simp only [Bool.false_eq_true, ite_false, arrayAllocPrimitives]
    rcases arrayAllocHostIn_related (tables := tables) m w wf live rel vals with
      ⟨r, src, tgt⟩ | ⟨v, h', e, src, tgt, _⟩ | ⟨v, h', x, t, am', src, tgt, sz, ext, next, val, _, _⟩
    · rw [src, tgt]
    · rw [src]; exact .inl ⟨e, tgt⟩
    · rw [src]; exact .inr ⟨x, t, am', none, tgt, sz, ext, next, val, by simp⟩

/-- `Frugal` for `arrayAllocPrimitives` on `MemRel true`. -/
theorem arrayAllocHostIn_frugal (m : Spec.Module) (tables : ClosureTables) :
    Frugal m (MemRel true tables) arrayAllocPrimitives.meaning (arrayAllocHostIn m) := by
  intro q h s am args w wf _ live rel vals
  rcases arrayAllocHostIn_related (tables := tables) m w wf live rel vals with
    ⟨r, src, tgt⟩ | ⟨v, h', e, src, tgt, short⟩ | ⟨v, h', x, t, am', src, tgt, _, _, _, _, _, cost⟩
  · constructor
    · intro _ _ _ _ ok; change arrayAllocMeaning q h w = _ at ok; rw [src] at ok; cases ok
    · intro _ _ _ _ _ _ _ _ ok; change arrayAllocMeaning q h w = _ at ok; rw [src] at ok; cases ok
  · constructor
    · intro _ _ _ _ ok room _ _; change arrayAllocMeaning q h w = _ at ok; rw [src] at ok; cases ok; omega
    · intro _ _ _ _ _ _ _ _ _ hTgt; rw [tgt] at hTgt; cases hTgt
  · constructor
    · intro _ _ _ _ _ _ _ hEx; rw [tgt] at hEx; cases hEx
    · intro _ _ _ _ _ _ _ _ ok hTgt; change arrayAllocMeaning q h w = _ at ok; rw [src] at ok; rw [tgt] at hTgt; cases ok; cases hTgt; exact cost

/-- Frontier-only `Serves` for `arrayAllocPrimitives` (`Array.mkEmpty`, `Array.emptyWithCapacity`). -/
theorem arrayAlloc_serves : Serves arrayAllocPrimitives arrayAllocHost where
  related m tables q h s am args w wf _ live rel vals := by
    obtain ⟨_, d, found, _, params, type, io, mode, env, typed⟩ := wf
    simp only [withPublic, besidePublic, io]
    cases pub : q.publicIO with
    | true => rfl
    | false =>
      simp only [Bool.false_eq_true, ite_false, arrayAllocPrimitives]
      unfold arrayAllocMeaning arrayAllocHost
      cases ha : isArrayAlloc q.name with
      | false => rfl
      | true =>
        simp only [ite_true, arrayWriteMeaning, found, ← params, type, mode, Option.any_some]
        cases fine : admitsWrite q.resultMode q.result with
        | false => rfl
        | true =>
          simp only [ite_true]
          cases hop : writeOp q.name with
          | none => rfl
          | some op =>
            simp only [Option.bind_some]
            have both := planWrite_agree (hostWrite_agree rel) op (typed_pairs live typed vals)
            generalize hpx : planWrite (hostWriteReader s) op (q.params.toList.zip args.toList) = px at both
            generalize hpy : planWrite (sourceWriteReader h) op (q.params.toList.zip q.args.toList) = py at both
            have isAllocOp : op = .mkEmpty ∨ op = .emptyWithCapacity := by
              unfold isArrayAlloc at ha; simp only [Bool.or_eq_true, beq_iff_eq] at ha
              rcases ha with e | e <;> rw [e] at hop <;> cases hop <;> simp
            cases both with
            | none => rfl
            | alloc cap =>
              simp only [execWrite, Spec.alloc]
              by_cases lack : wordModulus - s.heapCursor < residentArrayAllocationBytes cap
              · exact .inl ⟨_, by simp only [lack, ↓reduceDIte]; rfl⟩
              · have room : residentArrayAllocationBytes cap ≤ wordModulus - s.heapCursor := Nat.le_of_not_lt lack
                obtain ⟨t, a, hOk⟩ := allocateResidentArray_enough rel (words := #[]) (Nat.zero_le cap) room
                obtain ⟨ext, next, val⟩ := rel.alloc_array (xs := #[]) rfl (fun _ _ hx => by simp at hx) hOk
                exact .inr ⟨.word32 a, t, am.extend h.size a, none,
                  by simp only [lack, ↓reduceDIte, hOk], by simp, ext, next, val, by simp⟩
            | push => rcases isAllocOp with rfl | rfl <;> exact nomatch (planWrite_push hpy).1
            | pop => rcases isAllocOp with rfl | rfl <;> exact nomatch (planWrite_pop hpy).1
            | set => rcases isAllocOp with rfl | rfl <;> rcases (planWrite_set hpy).1 with h | h <;> cases h
            | swap => rcases isAllocOp with rfl | rfl <;> exact nomatch (planWrite_swap hpy).1
  room {m tables q h s am args w} wf live rel vals := by
    have wf0 := wf
    obtain ⟨_, d, found, _, params, type, _, mode, env, typed⟩ := wf
    change (∀ e, arrayAllocHost m q.name args s w = .exhausted e →
      ∃ v h' w' r, arrayAllocMeaning q h w = .ok v h' w' r ∧
        wordModulus + heapBytes h < s.heapCursor + heapBytes h' + requestBytes h q) ∧
      (∀ v h' w' r x t w'' r', arrayAllocMeaning q h w = .ok v h' w' r →
        arrayAllocHost m q.name args s w = .ok x t w'' r' →
        t.heapCursor + heapBytes h ≤ s.heapCursor + heapBytes h' + requestBytes h q)
    unfold arrayAllocMeaning arrayAllocHost
    cases ha : isArrayAlloc q.name with
    | false =>
      exact ⟨(fun _ no => nomatch no), (fun _ _ _ _ _ _ _ _ _ no => nomatch no)⟩
    | true =>
      simp only [ite_true, arrayWriteMeaning, found, ← params, type, mode, Option.any_some]
      cases fine : admitsWrite q.resultMode q.result with
      | false => exact ⟨(fun _ no => nomatch no), (fun _ _ _ _ _ _ _ _ _ no => nomatch no)⟩
      | true =>
        simp only [ite_true]
        cases hop : writeOp q.name with
        | none => exact ⟨(fun _ no => nomatch no), (fun _ _ _ _ _ _ _ _ _ no => nomatch no)⟩
        | some op =>
          simp only [Option.bind_some]
          have both := planWrite_agree (hostWrite_agree rel) op (typed_pairs live typed vals)
          generalize hpx : planWrite (hostWriteReader s) op (q.params.toList.zip args.toList) = px at both
          generalize hpy : planWrite (sourceWriteReader h) op (q.params.toList.zip q.args.toList) = py at both
          have isAllocOp : op = .mkEmpty ∨ op = .emptyWithCapacity := by
            unfold isArrayAlloc at ha; simp only [Bool.or_eq_true, beq_iff_eq] at ha
            rcases ha with e | e <;> rw [e] at hop <;> cases hop <;> simp
          cases both with
          | none => exact ⟨(fun _ no => nomatch no), (fun _ _ _ _ _ _ _ _ _ no => nomatch no)⟩
          | alloc cap =>
            have hReqB : requestBytes h q = 4 * cap := requestBytes_arrayAlloc wf0 hop hpy
            have hCost := residentArrayAllocationBytes_le_alloc cap
            have hHB : heapBytes (Spec.alloc h (.array #[])).1 = heapBytes h + objectBytes (.array #[]) :=
              heapBytes_alloc (.array #[])
            simp only [execWrite]
            by_cases lack : wordModulus - s.heapCursor < residentArrayAllocationBytes cap
            · simp only [lack, ↓reduceDIte]
              refine ⟨(fun _ _ => ⟨_, _, _, _, rfl, ?_⟩), (fun _ _ _ _ _ _ _ _ _ no => nomatch no)⟩
              rw [hReqB, hHB]; omega
            · have room : residentArrayAllocationBytes cap ≤ wordModulus - s.heapCursor := Nat.le_of_not_lt lack
              obtain ⟨t, a, hOk⟩ := allocateResidentArray_enough rel (words := #[]) (Nat.zero_le cap) room
              have hSpent := rel.array_spent hOk
              simp only [lack, ↓reduceDIte, hOk]
              refine ⟨(fun _ no => nomatch no), fun _ _ _ _ _ _ _ _ h1 h2 => ?_⟩
              cases h1; cases h2
              rw [hSpent, hReqB, hHB]; omega
          | push => rcases isAllocOp with rfl | rfl <;> exact nomatch (planWrite_push hpy).1
          | pop => rcases isAllocOp with rfl | rfl <;> exact nomatch (planWrite_pop hpy).1
          | set => rcases isAllocOp with rfl | rfl <;> rcases (planWrite_set hpy).1 with h | h <;> cases h
          | swap => rcases isAllocOp with rfl | rfl <;> exact nomatch (planWrite_swap hpy).1

end Fir.Compiler.Primitives
