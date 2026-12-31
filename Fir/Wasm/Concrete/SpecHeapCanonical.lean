module

public import Fir.Wasm.Concrete.SpecHeapRC

@[expose] public section

set_option autoImplicit false

/-!
# Header words exactly as FIR writes them

`HeapRel` reads the flags bit by bit and ignores the count of a persistent
object. The checked helpers compare whole words. `CanonicalHeaders` is what they
need. It holds at the start, and allocation, increments and releases keep it.
-/

namespace Fir.Wasm.Concrete.SpecHeap

open Fir.LeanIR

variable {tables : ClosureTables} {s t : MemoryState} {m : AddrMap}
  {a : Word32} {h : Spec.Heap .bits32}

/-- The headers of live objects have canonical words, and no object is below `low`. -/
structure CanonicalFrom (low : Nat) (h : Spec.Heap .bits32) (s : MemoryState) (m : AddrMap) : Prop where
  cursor : low ≤ s.heapCursor
  header : ∀ (l : Spec.Location) c a hdr, h[l]? = some c → c.live = true → m l = some a →
    s.readLiveHeader a = .ok hdr →
    low ≤ a.value ∧ hdr.ExactWords s.memory a ∧ (hdr.persistent = true → hdr.refCount = 0)

abbrev CanonicalHeaders := CanonicalFrom heapBase

variable {low : Nat}

theorem CanonicalHeaders.initial : CanonicalHeaders #[] MemoryState.initial AddrMap.empty where
  cursor := by decide
  header := fun _ _ _ _ no => by simp at no

theorem exactWords_of_bytes_eq {hdr : Header} (exact : hdr.ExactWords s.memory a)
    (bytes : ∀ off, a.value ≤ off → off < a.value + headerBytes →
      t.memory.readByte off = s.memory.readByte off) : hdr.ExactWords t.memory a where
  wordAt i w at_ := by
    have lt : i < 8 := by simpa [Header.words] using (List.getElem?_eq_some_iff.mp at_).1
    rw [← exact.wordAt i w at_]
    unfold LinearMemory.readUInt32
    unfold headerBytes at bytes
    rw [bytes _ (by omega) (by omega), bytes _ (by omega) (by omega), bytes _ (by omega) (by omega),
      bytes _ (by omega) (by omega)]

/-- Count updates, marking and shallow releases write whole headers. -/
theorem CanonicalFrom.stable : CountStable tables m fun h s => CanonicalFrom low h s m := by
  intro h s l c a hdr next new t rel atCell alive map read post counted ok inv
  have lt := (Array.getElem?_eq_some_iff.mp atCell).1
  obtain ⟨hdr', get, limit, _, _⟩ := rel.at_live atCell alive map
  cases read.symm.trans get
  obtain ⟨_, _, live, minimum, _, _⟩ := MemoryState.PrefixExtension.readLiveHeader_facts s a hdr read
  have bound : a.value + headerBytes ≤ s.memory.size := by
    have := rel.frontier.cursorInBounds; omega
  obtain ⟨memory, write, _⟩ := Header.write_spec s.memory a new bound
  unfold writeLiveHeader at ok
  rw [write] at ok
  cases ok
  refine ⟨inv.cursor, fun i d w r atD liveD mapD readD => ?_⟩
  by_cases eq : i = l
  · subst i
    rw [array_getElem?_setIfInBounds_same h next lt] at atD
    cases atD
    cases map.symm.trans mapD
    have raw := (MemoryState.PrefixExtension.readLiveHeader_facts _ _ _ readD).2.1
    have written := Header.read_of_write_eq_ok _ _ _ _ bound write
    cases raw.symm.trans written
    exact ⟨(inv.header l c a hdr atCell alive map read).1, .ofWrite_eq_ok bound write,
      counted liveD⟩
  · rw [array_getElem?_setIfInBounds_other h next eq] at atD
    obtain ⟨old, oldRead, _⟩ := rel.at_live atD liveD mapD
    have disj := rel.disjoint _ _ _ _ _ _ _ _ eq atD liveD atCell alive mapD map oldRead read
    have small := (MemoryState.PrefixExtension.readLiveHeader_facts s w old oldRead).2.2.2.1
    have bytes : ∀ off, w.value ≤ off → off < w.value + headerBytes →
        memory.readByte off = s.memory.readByte off := fun off low high =>
      Header.readByte_of_write_eq_ok_other s.memory memory a new off bound write (by omega)
    have same := readLiveHeader_of_bytes_eq (s₂ := { s with memory })
      (Nat.le_of_eq (Header.write_preserves_size _ _ _ _ bound write).symm) oldRead bytes
    cases same.symm.trans readD
    obtain ⟨base, exact, zero⟩ := inv.header i d w r atD liveD mapD oldRead
    exact ⟨base, exactWords_of_bytes_eq (t := { s with memory }) exact bytes, zero⟩

/-- Without an allocation only the address map can grow. -/
theorem CanonicalFrom.mono (inv : CanonicalFrom low h s m) (rel : HeapRel tables h s m) {m' : AddrMap}
    (ext : m.Extends m') : CanonicalFrom low h s m' where
  cursor := inv.cursor
  header l c w r cell live map get := by
    obtain ⟨w', old, _⟩ := rel.live l c cell live
    cases (ext _ _ old).symm.trans map
    exact inv.header l c w r cell live old get

/-- Every allocation path writes a whole header and keeps the old memory. -/
theorem CanonicalFrom.alloc (inv : CanonicalFrom low h s m) (rel : HeapRel tables h s m)
    {obj : Spec.HeapObject .bits32} {hdr : Header} {m' : AddrMap}
    (ext : m.Extends m') (new : m' h.size = some a)
    (growth : s.PrefixExtension t) (fresh : s.heapCursor ≤ a.value)
    (read : t.readLiveHeader a = .ok hdr) (exact : hdr.ExactWords t.memory a)
    (count : hdr.persistent = true → hdr.refCount = 0) :
    CanonicalFrom low (Spec.alloc h obj).1 t m' where
  cursor := Nat.le_trans inv.cursor growth.cursor
  header l c w r atCell live map get := by
    by_cases eq : l = h.size
    · subst l
      cases new.symm.trans map
      cases read.symm.trans get
      exact ⟨Nat.le_trans inv.cursor fresh, exact, count⟩
    · have old : h[l]? = some c := by
        change (h.push { object := obj })[l]? = some c at atCell
        have lt := (Array.getElem?_eq_some_iff.mp atCell).1
        rw [Array.size_push] at lt
        have bound : l < h.size := Nat.lt_of_le_of_ne (Nat.le_of_lt_succ lt) eq
        rw [Array.getElem?_push_lt bound] at atCell
        rwa [Array.getElem?_eq_getElem bound]
      obtain ⟨w', before, _⟩ := rel.live l c old live
      cases (ext _ _ before).symm.trans map
      obtain ⟨r', get', limit, _⟩ := rel.at_live old live before
      have minimum := (MemoryState.PrefixExtension.readLiveHeader_facts s w r' get').2.2.2.1
      have same := growth.readLiveHeader_eq_ok w r' (by omega) get'
      cases same.symm.trans get
      obtain ⟨base, words, zero⟩ := inv.header l c w r old live before get'
      exact ⟨base, words.prefixExtension growth (by omega), zero⟩

/-- `Spec.retains` and `incrementReference` together. -/
theorem CanonicalFrom.inc_value (inv : CanonicalFrom low h s m) (rel : HeapRel tables h s m)
    {v : Spec.Value .bits32} (val : SpecObjectRel m a v) {n : Nat} {check : Bool} {h' : Spec.Heap .bits32}
    (step : Spec.retains h v n check = .ok h') (run : incrementReference s a n check = .ok t) :
    HeapRel tables h' t m ∧ CanonicalFrom low h' t m := by
  obtain ⟨t', ok, _, next⟩ := rel.inc_value_with (I := fun h s => CanonicalFrom low h s m) stable inv val step
  cases run.symm.trans ok
  exact next

/-- `Spec.release` and the recursive decrement together. -/
theorem CanonicalFrom.dec (inv : CanonicalFrom low h s m) (rel : HeapRel tables h s m)
    {v : Spec.Value .bits32} (val : SpecObjectRel m a v) {check : Bool} {known : Option Nat}
    {h' : Spec.Heap .bits32} (step : Spec.release h v check known = .ok h')
    (run : decrementReferenceOnce s a check tables.descriptors = .ok t) :
    HeapRel tables h' t m ∧ CanonicalFrom low h' t m := by
  obtain ⟨t', ok, _, next⟩ := rel.dec_with (I := fun h s => CanonicalFrom low h s m) stable inv val step
  cases run.symm.trans ok
  exact next

end Fir.Wasm.Concrete.SpecHeap
