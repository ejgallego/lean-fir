module

public import Fir.Wasm.Concrete.SpecHeapRC

/-!
# Numbers in the form that FIR writes

`HeapRel` relates a natural or an integer to any list of limbs with the right value. With it,
`2^31` could be stored as the limbs `[2^31, 0]`, and the emitted number helpers trap on that
block. `Numbers` says that the count of limbs is the least one. All count updates keep it.
-/

@[expose] public section

set_option autoImplicit false
namespace Fir.Wasm.Concrete.SpecHeap
open Fir.LeanIR Fir.LeanIR.Spec

variable {tables : ClosureTables} {s t : MemoryState} {m : AddrMap} {h : Heap .bits32} {a : Word32}

/-- A block of limbs needs no padding. -/
theorem align8_limbs (n : Nat) : align8 (headerBytes + naturalLimbBytes * n) = headerBytes + naturalLimbBytes * n := by
  simp only [align8, headerBytes, naturalLimbBytes]; omega

/-- What the number helpers check in the header, and what `ObjectRel` leaves open: a number that fits in a
tagged word has no object, the count of limbs is the least one, and the block of a natural ends with them. -/
def NumberShape : HeapObject .bits32 → Header → Prop
  | .natural n, hdr => WordSize.bits32.maxTaggedPayload < n ∧
      hdr.aux1.toNat = (naturalLimbs n).length ∧ hdr.aux2 = 0 ∧ hdr.aux3 = 0 ∧
      hdr.allocationBytes.toNat = headerBytes + naturalLimbBytes * (naturalLimbs n).length
  | .integer i, hdr => WordSize.bits32.isSmallInt i = false ∧
      hdr.aux1.toNat = (naturalLimbs (integerMagnitude i)).length
  | _, _ => True

/-- Every live natural and integer has the header that FIR writes for its value. -/
def Numbers (h : Heap .bits32) (s : MemoryState) (m : AddrMap) : Prop :=
  ∀ (l : Location) c a hdr, h[l]? = some c → c.live = true → m l = some a →
    s.readLiveHeader a = .ok hdr → NumberShape c.object hdr

theorem NumberShape.counts {o : HeapObject .bits32} {hdr new : Header} (shape : NumberShape o hdr)
    (same : new = { hdr with persistent := new.persistent, refCount := new.refCount }) : NumberShape o new := by
  cases o <;> first | trivial | (rw [same]; exact shape)

theorem Numbers.withReleased (inv : Numbers h s m) (list : ReleasedBlockIndex) :
    Numbers h { s with released := list } m := inv

/-- Counts, persistence and release write headers, and keep the shape. -/
theorem Numbers.stable : CountStable tables m fun h s => Numbers h s m := by
  intro h s l c a hdr next new t rel atCell alive map read post counted ok inv
  have lt := (Array.getElem?_eq_some_iff.mp atCell).1
  obtain ⟨hdr', get, limit, _, _⟩ := rel.at_live atCell alive map
  cases read.symm.trans get
  obtain ⟨_, _, _, minimum, _, _⟩ := MemoryState.PrefixExtension.readLiveHeader_facts s a hdr read
  have bound : a.value + headerBytes ≤ s.memory.size := by
    have := rel.frontier.cursorInBounds; omega
  obtain ⟨memory, write, _⟩ := Header.write_spec s.memory a new bound
  unfold writeLiveHeader at ok
  rw [write] at ok
  cases ok
  intro i d w r atD liveD mapD readD
  by_cases eq : i = l
  · subst i
    rw [array_getElem?_setIfInBounds_same h next lt] at atD
    cases atD
    cases map.symm.trans mapD
    have raw := (MemoryState.PrefixExtension.readLiveHeader_facts _ _ _ readD).2.1
    cases raw.symm.trans (Header.read_of_write_eq_ok _ _ _ _ bound write)
    obtain ⟨obj, same, _⟩ := post liveD
    rw [obj]
    exact (inv l c a hdr atCell alive map read).counts same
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
    exact inv i d w r atD liveD mapD oldRead

/-- A step that keeps the headers of the live objects keeps the numbers. -/
theorem Numbers.of_kept (inv : Numbers h s m) (rel : HeapRel tables h s m)
    (kept : ∀ (l : Location) c a hdr, h[l]? = some c → c.live = true → m l = some a →
      s.readLiveHeader a = .ok hdr → t.readLiveHeader a = .ok hdr) : Numbers h t m := by
  intro l c a hdr cell live map read
  obtain ⟨old, before, _⟩ := rel.at_live cell live map
  cases (kept l c a old cell live map before).symm.trans read
  exact inv l c a hdr cell live map before

/-- Two facts that survive every count update survive together. -/
theorem CountStable.and {I J : Heap .bits32 → MemoryState → Prop} (one : CountStable tables m I)
    (two : CountStable tables m J) : CountStable tables m fun h s => I h s ∧ J h s := by
  intro h s l c a hdr next new t rel atCell alive map read post counted ok inv
  exact ⟨one rel atCell alive map read post counted ok inv.1, two rel atCell alive map read post counted ok inv.2⟩

end Fir.Wasm.Concrete.SpecHeap
