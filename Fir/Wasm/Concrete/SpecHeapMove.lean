module

public import Fir.Wasm.Concrete.SpecHeapFrame

/-!
# An object keeps its meaning when its block moves

The payload of an object holds the addresses of other objects, never its own.
So a copy of the bytes at another address represents the same object.
-/

@[expose] public section

set_option autoImplicit false
namespace Fir.Wasm.Concrete.SpecHeap
open Fir.LeanIR

/-- `n` has at `b` the `len` bytes that `m` has at `a`. -/
def Copied (m n : LinearMemory) (a b len : Nat) : Prop :=
  ∀ off, off < len → n.readByte (b + off) = m.readByte (a + off)

variable {m n : LinearMemory} {a b len : Nat}

theorem Copied.word (same : Copied m n a b len) {off : Nat} (lt : off + 4 ≤ len) :
    n.readUInt32 (b + off) = m.readUInt32 (a + off) := by
  unfold LinearMemory.readUInt32
  rw [same off (by omega), Nat.add_assoc b, Nat.add_assoc b, Nat.add_assoc b, same (off + 1) (by omega),
    same (off + 2) (by omega), same (off + 3) (by omega)]
  simp only [Nat.add_assoc]

theorem Copied.long (same : Copied m n a b len) {off : Nat} (lt : off + 8 ≤ len) :
    n.readUInt64 (b + off) = m.readUInt64 (a + off) := by
  unfold LinearMemory.readUInt64
  rw [same.word (by omega), Nat.add_assoc b, same.word (by omega), Nat.add_assoc a]

theorem Copied.word32 (same : Copied m n a b len) {off : Nat} (lt : off + 4 ≤ len) :
    n.readWord32 (b + off) = m.readWord32 (a + off) := by
  unfold LinearMemory.readWord32
  rw [same.word lt]

theorem Copied.capture (same : Copied m n a b len) {off : Nat} (lt : off + 8 ≤ len) {k : AbiKind} {v : LaneValue}
    (read : m.readClosureCapture (a + off) k = .ok v) : n.readClosureCapture (b + off) k = .ok v := by
  unfold LinearMemory.readClosureCapture at read ⊢
  rw [Nat.add_assoc] at read ⊢
  rw [same.word32 (by omega), same.word (by omega), same.long lt, same.word (by omega)]
  simp only [bind, Except.bind, pure, Except.pure, throw, throwThe, MonadExceptOf.throw] at read ⊢
  split at read <;> repeat' split at read
  all_goals first
    | cases read; done
    | simp_all

theorem Copied.limbs (same : Copied m n a b len) {count : Nat} : ∀ {index : Nat},
    headerBytes + naturalLimbBytes * (index + count) ≤ len →
    readNaturalLimbs n b index count = readNaturalLimbs m a index count := by
  induction count with
  | zero => intros; rfl
  | succ k ih =>
    intro index lt
    have width : naturalLimbBytes = 8 := rfl
    rw [readNaturalLimbs, readNaturalLimbs, Nat.add_assoc b, Nat.add_assoc a, same.long (by rw [width] at lt ⊢; omega),
      ih (by rw [width] at lt ⊢; omega)]

theorem Copied.header {p q : Word32} (same : Copied m n p.value q.value len) (lt : headerBytes ≤ len) :
    Header.read n q = Header.read m p := by
  have : headerBytes = 32 := rfl
  unfold Header.read
  simp only [headerKindOffset, headerFlagsOffset, headerRefCountOffset, headerAllocationBytesOffset, headerAux0Offset,
    headerAux1Offset, headerAux2Offset, headerAux3Offset]
  rw [same.word (by omega), same.word (by omega), same.word (by omega), same.word (by omega), same.word (by omega),
    same.word (by omega), same.word (by omega), same.word (by omega)]

variable {tables : ClosureTables} {s t : MemoryState} {am : AddrMap} {p q : Word32} {c : Spec.HeapCell .bits32} {hdr : Header}

theorem Copied.live (same : Copied s.memory t.memory p.value q.value hdr.allocationBytes.toNat)
    (read : s.readLiveHeader p = .ok hdr) (heap : q.classify = .heap)
    (inside : q.value + hdr.allocationBytes.toNat ≤ t.memory.size) : t.readLiveHeader q = .ok hdr := by
  obtain ⟨_, raw, alive, least, mod, _⟩ := MemoryState.PrefixExtension.readLiveHeader_facts s p hdr read
  unfold MemoryState.readLiveHeader
  rw [same.header least, raw]
  simp [heap, alive, least, mod, inside, bind, Except.bind, pure, Except.pure]

/-- The map may change if the values in the object keep their words. -/
theorem CellRel.moved {am' : AddrMap} (rel : CellRel tables s am p c) (heap : q.classify = .heap)
    (vals : ∀ v ∈ c.object.fields, ∀ w, SpecObjectRel am w v → SpecObjectRel am' w v)
    (same : ∀ hdr, s.readLiveHeader p = .ok hdr → Copied s.memory t.memory p.value q.value hdr.allocationBytes.toNat ∧
      q.value + hdr.allocationBytes.toNat ≤ t.heapCursor)
    (bound : t.heapCursor ≤ t.memory.size) : CellRel tables t am' q c := by
  obtain ⟨hdr, read, limit, rc, obj⟩ := rel
  obtain ⟨same, limit'⟩ := same hdr read
  have read' := same.live read heap (Nat.le_trans limit' bound)
  refine ⟨hdr, read', limit', rc, ?_⟩
  have h32 : headerBytes = 32 := rfl
  have slot : target.semanticSlotBytes = 4 := rfl
  cases e : c.object <;> simp only [ObjectRel, e, Spec.HeapObject.fields] at obj vals ⊢
  case ctor k =>
    obtain ⟨old, get, kind, least, _, tag, objs, usizes, scalars, _⟩ := obj.header
    rw [read] at get
    cases get
    have raw := Nat.le_trans (specCtorAllocationBytes_ge_raw k) least
    rw [slot] at raw
    have one := readConstructorHeader_eq_ok_of_readLiveHeader s p hdr read kind
    have two := readConstructorHeader_eq_ok_of_readLiveHeader t q hdr read' kind
    refine ⟨⟨hdr, read', kind, least, limit', tag, objs, usizes, scalars, rc⟩, ?_, ?_, ?_⟩
    · intro i v at_
      have lt := (Array.getElem?_eq_some_iff.mp at_).1
      obtain ⟨w, get, val⟩ := obj.objectFields i v at_
      refine ⟨w, ?_, vals v (Array.mem_of_getElem? at_) w val⟩
      rw [← get]
      unfold readObjectField
      rw [one, two]
      simp only [Bind.bind, Except.bind, objs, lt, ↓reduceIte]
      change liftMemory (t.memory.readWord32 _) = liftMemory (s.memory.readWord32 _)
      rw [Nat.add_assoc q.value, Nat.add_assoc p.value, same.word32 (by rw [slot]; omega)]
    · intro i u at_
      have lt := (Array.getElem?_eq_some_iff.mp at_).1
      rw [← obj.usizeFields i u at_]
      unfold readUSizeField
      rw [one, two]
      simp only [Bind.bind, Except.bind, objs, usizes, lt, ↓reduceIte]
      change liftMemory (t.memory.readUInt32 _) = liftMemory (s.memory.readUInt32 _)
      rw [Nat.add_assoc q.value, Nat.add_assoc p.value, same.word (by rw [slot]; omega)]
    · intro off x at_
      have lt := (Array.getElem?_eq_some_iff.mp at_).1
      have := same (headerBytes + target.semanticSlotBytes * (k.objectFields.size + k.usizeFields.size) + off) (by rw [slot]; omega)
      rw [← obj.scalarBytes off x at_]
      simpa only [Nat.add_assoc] using this
  case closure f arity xs =>
    obtain ⟨kind, dispatch, ar, len, bound', kinds, desc, shape, count, fields⟩ := obj
    refine ⟨kind, dispatch, ar, len, bound', kinds, desc, shape, count, fun i k v hk hv => ?_⟩
    obtain ⟨field, w, get, val⟩ := fields i k v hk hv
    have lt := (Array.getElem?_eq_some_iff.mp hv).1
    refine ⟨field, w, ?_, val.imp (vals v (Array.mem_of_getElem? hv) w)⟩
    simp only [closureCaptureAddress, captureSlotBytes_eq, Nat.add_assoc] at get ⊢
    exact same.capture (by omega) get
  case boxed =>
    obtain ⟨kind, code, width, u, v, size, x, get, bits⟩ := obj
    refine ⟨kind, code, width, u, v, size, x, ?_, bits⟩
    rw [← get]
    have := align8_ge (headerBytes + boxedPayloadBytes)
    have : boxedPayloadBytes = 8 := rfl
    exact same.long (by omega)
  case string =>
    obtain ⟨kind, mark, len, short, u, v, size, fields⟩ := obj
    refine ⟨kind, mark, len, short, u, v, size, fun i x at_ => ?_⟩
    have lt := (List.getElem?_eq_some_iff.mp at_).1
    rw [← fields i x at_, Nat.add_assoc, Nat.add_assoc p.value]
    exact same _ (by omega)
  case natural =>
    obtain ⟨kind, mark, size, limbs⟩ := obj
    exact ⟨kind, mark, size, by rw [same.limbs (by rw [Nat.zero_add]; exact size)]; exact limbs⟩
  case integer =>
    obtain ⟨kind, mark, sign, zero, pos, size, limbs⟩ := obj
    refine ⟨kind, mark, sign, zero, pos, size, ?_⟩
    rw [same.limbs (by rw [Nat.zero_add, size]; exact align8_ge _)]
    exact limbs
  case byteArray data =>
    obtain ⟨kind, mark, len, cap, short, zero, size, fields⟩ := obj
    refine ⟨kind, mark, len, cap, short, zero, size, fun i x at_ => ?_⟩
    have lt := (List.getElem?_eq_some_iff.mp at_).1
    simp only [Array.length_toList] at lt
    have : data.data.size ≤ hdr.aux2.toNat := by cases data; exact cap
    rw [← fields i x at_, Nat.add_assoc, Nat.add_assoc p.value]
    exact same _ (by omega)
  case array =>
    obtain ⟨kind, mark, len, cap, zero, size, fields⟩ := obj
    refine ⟨kind, mark, len, cap, zero, size, fun i v at_ => ?_⟩
    have lt := (Array.getElem?_eq_some_iff.mp at_).1
    obtain ⟨w, get, val⟩ := fields i v at_
    refine ⟨w, ?_, vals v (Array.mem_of_getElem? at_) w val⟩
    have room := align8_ge (headerBytes + target.semanticSlotBytes * hdr.aux2.toNat)
    rw [← show hdr.allocationBytes.toNat = align8 _ from size, slot] at room
    rw [← get, Nat.add_assoc, Nat.add_assoc p.value]
    exact same.word32 (by rw [slot]; omega)

end Fir.Wasm.Concrete.SpecHeap
