module

public import Fir.Compiler.LeafPrimitives
public import Fir.Compiler.HeapHeadroom
public import Fir.Compiler.PrimitiveString

@[expose] public section

set_option autoImplicit false

/-!
# Leaf objects in Wasm32 memory

A leaf primitive reads strings, numbers, boxes and byte arrays, and may return a
new one. This file relates both to the source heap: what the target reads is the
source object, and a new block costs no more than the source charges for it.
-/

namespace Fir.Compiler.Primitives

open Lean Fir.LeanIR Fir.LeanIR.Spec Fir.Compiler.Contract
open Fir.Wasm.Concrete hiding ObjectKind
open Fir.Wasm.Concrete.SpecHeap

variable {tables : ClosureTables} {s t : MemoryState} {am : AddrMap} {a : Word32}
  {h : Heap .bits32}

/-! ## Reading -/

/-- The scalar in a box, with the kind that the box records. -/
def boxOutput : BoxedScalar → ScalarValue .bits32
  | .uint8 x => .uint8 x
  | .uint16 x => .uint16 x
  | .uint32 x => .uint32 x
  | .uint64 x => .uint64 x
  | .usize x => .usize x.toBitVec
  | .float32 x => .float32 x
  | .float x => .float x

theorem boxOutput_input (x : ScalarValue .bits32) : boxOutput (boxInput x) = x := by
  cases x <;> rfl

/-- The string with these UTF-8 bytes. -/
def stringOf (bs : List UInt8) : Option String :=
  if h : (ByteArray.mk bs.toArray).IsValidUTF8 then some (.ofByteArray _ h) else none

theorem stringOf_bytes (x : String) : stringOf (stringUtf8Bytes x) = some x := by
  have same : ByteArray.mk (stringUtf8Bytes x).toArray = x.toByteArray := by
    apply ByteArray.ext
    simp [stringUtf8Bytes]
  unfold stringOf
  rw [dite_eq_left (by rw [same]; exact x.isValidUTF8)]
  exact congrArg some (String.toByteArray_inj.mp same)

/-- The leaf object at an address, if it is one. -/
def readObject (s : MemoryState) (a : Word32) : Option (HeapObject .bits32) :=
  match s.readLiveHeader a with
  | .error _ => none
  | .ok hdr =>
    match hdr.kind with
    | .string => (readStringPayload s a).toOption.bind fun bs => (stringOf bs).map .string
    | .natural => (readNatural s a).toOption.map .natural
    | .integer => (readInteger s a).toOption.map .integer
    | .boxed => (readBoxedScalar s .uint8 a).toOption.map fun x => .boxed (boxOutput x)
    | .byteArray => (readStringBytes s.memory a.value 0 hdr.aux1.toNat).toOption.map
        fun bs => .byteArray ⟨bs.toArray⟩
    | _ => none

theorem readObject_eq (rel : HeapRel tables h s am) {l : Location} {c : HeapCell .bits32}
    (map : am l = some a) (heap : a.classify = .heap) (cell : h[l]? = some c)
    (live : c.live = true) :
    readObject s a = if isLeaf c.object then some c.object else none := by
  have val : SpecValueRel am (.word32 a) (.object (.heap l)) := .heap l a map heap
  have at_ := spec_live_iff.mpr ⟨cell, live⟩
  obtain ⟨hdr, read, _, _, obj⟩ := rel.at_live cell live map
  unfold readObject
  rw [read]
  cases o : c.object with
  | string x =>
    simp only [ObjectRel, o] at obj
    simp [obj.1, rel.read_string val at_ o, stringOf_bytes, isLeaf, Except.toOption]
  | natural n =>
    simp only [ObjectRel, o] at obj
    simp [obj.1, rel.read_natural val at_ o, isLeaf, Except.toOption]
  | integer i =>
    simp only [ObjectRel, o] at obj
    simp [obj.1, rel.read_integer val at_ o, isLeaf, Except.toOption]
  | boxed x =>
    simp only [ObjectRel, o] at obj
    simp [obj.1, rel.read_box val at_ o, isLeaf, Except.toOption, boxOutput_input]
  | byteArray b =>
    simp only [ObjectRel, o] at obj
    obtain ⟨kind, _, size, _, _, _, _, data⟩ := obj
    have bytes := readStringBytes_of_byteAt s.memory a.value 0 b.data.toList data
    have len : hdr.aux1.toNat = b.data.toList.length := size
    simp only [kind, len, bytes, isLeaf, Except.toOption, Option.map_some, ite_true]
  | ctor x =>
    simp only [ObjectRel, o] at obj
    obtain ⟨hdr', read', kind, _⟩ := obj.header
    cases read.symm.trans read'
    simp [kind, isLeaf]
  | closure =>
    simp only [ObjectRel, o] at obj
    simp [obj.1, isLeaf]
  | array =>
    simp only [ObjectRel, o] at obj
    simp [obj.1, isLeaf]
  | «opaque» =>
    simp only [ObjectRel, o] at obj

/-! ## Allocating -/

/-- A new byte array, without spare capacity. Above the size limit it exhausts
memory, see `containerExtent`. -/
def allocateByteArray (s : MemoryState) (b : ByteArray) :
    Except ConcreteError (MemoryState × Word32) := do
  let (s, a) ← liftMemory <| s.allocateObject .byteArray
    (containerExtent b.data.toList.length) false
    Fir.Wasm.Emit.ResidentContainerLayout.byteArrayMarker (UInt32.ofNat b.size) (UInt32.ofNat b.size)
  let memory ← liftMemory <| writeStringBytes s.memory a.value 0 b.data.toList
  return ({ s with memory }, a)

/-- A block at the old end of the heap that holds a new object. -/
structure Placed (tables : ClosureTables) (s t : MemoryState) (a : Word32)
    (o : HeapObject .bits32) : Prop where
  frontier : t.FrontierInvariant
  growth : s.PrefixExtension t
  fresh : s.heapCursor ≤ a.value
  heap : a.classify = .heap
  cell : ∀ am, CellRel tables t am a { object := o }
  spent : t.heapCursor = s.heapCursor + cellBytes o

/-- A byte array that was allocated is within the size limit. -/
theorem allocateByteArray_small {b : ByteArray} (ok : allocateByteArray s b = .ok (t, a)) :
    b.data.toList.length ≤ maxImmediatePayload := by
  unfold allocateByteArray at ok
  cases block : s.allocateObject .byteArray (containerExtent b.data.toList.length) false
      Fir.Wasm.Emit.ResidentContainerLayout.byteArrayMarker (UInt32.ofNat b.size) (UInt32.ofNat b.size) with
  | error => rw [block] at ok; cases ok
  | ok pair =>
    obtain ⟨_, raw, _⟩ := MemoryState.allocateObject_header _ _ _ _ _ _ _ _ _ _ block
    have within := (MemoryState.allocate_spec _ _ _ _ raw).endWithinAddressSpace
    rw [align8_align8] at within
    have extent := align8_ge (headerBytes + containerExtent b.data.toList.length)
    have : 0 < headerBytes := by decide
    exact containerExtent_small (by omega)

theorem byteArray_placed (valid : s.FrontierInvariant) {b : ByteArray}
    (ok : allocateByteArray s b = .ok (t, a)) : Placed tables s t a (.byteArray b) := by
  have short : b.data.toList.length ≤ maxImmediatePayload := allocateByteArray_small ok
  unfold allocateByteArray at ok
  rw [containerExtent_eq short] at ok
  cases block : s.allocateObject .byteArray b.data.toList.length false
      Fir.Wasm.Emit.ResidentContainerLayout.byteArrayMarker (UInt32.ofNat b.size) (UInt32.ofNat b.size) with
  | error => rw [block] at ok; cases ok
  | ok pair =>
    obtain ⟨mid, a'⟩ := pair
    rw [block] at ok
    simp only [liftMemory, Bind.bind, Except.bind] at ok
    cases write : writeStringBytes mid.memory a'.value 0 b.data.toList with
    | error => rw [write] at ok; cases ok
    | ok memory =>
      rw [write] at ok
      cases ok
      have extent := MemoryState.allocateObject_extent block
      have start := valid.allocateObject_address block
      have midValid := valid.allocateObject block
      have grow := valid.allocateObject_prefixExtension block
      have room := align8_ge (headerBytes + b.data.toList.length)
      have inside : a.value + headerBytes + 0 + b.data.toList.length ≤ mid.heapCursor := by omega
      have post := writeStringBytes_post mid.memory memory a.value 0 b.data.toList
        (Nat.le_trans inside midValid.cursorInBounds) write
      have header := (mid.readLiveHeader_of_writeStringBytes memory a b.data.toList post).trans
        (MemoryState.readLiveHeader_of_allocateObject_eq_ok _ _ _ _ _ _ _ _ _ _ block)
      obtain ⟨raw, rawAlloc, _⟩ := MemoryState.allocateObject_header _ _ _ _ _ _ _ _ _ _ block
      have within := (MemoryState.allocate_spec _ _ _ _ rawAlloc).endWithinAddressSpace
      rw [align8_align8] at within
      have size : b.data.toList.length = b.size := rfl
      have word : wordModulus = UInt32.size := rfl
      have total : (UInt32.ofNat (align8 (headerBytes + b.data.toList.length))).toNat =
          align8 (headerBytes + b.data.toList.length) := UInt32.toNat_ofNat_of_lt' (by
        have : 0 < headerBytes := by decide
        have heap := (MemoryState.PrefixExtension.readLiveHeader_facts _ _ _ header).1
        have : a.value ≠ 0 := by
          intro zero
          simp [Word32.classify, zero] at heap
        omega)
      have count : (UInt32.ofNat b.size).toNat = b.size := UInt32.toNat_ofNat_of_lt' (by
        have : 0 < headerBytes := by decide
        omega)
      refine
        { frontier := midValid.writeStringBytes inside write
          growth := ⟨grow.cursor, Nat.le_trans grow.memorySize (Nat.le_of_eq post.size.symm), ?_⟩
          fresh := Nat.le_of_eq start.symm
          heap := (MemoryState.PrefixExtension.readLiveHeader_facts _ _ _ header).1
          cell := fun am => ⟨_, header, ?_, SpecRcRel.fresh _ _ rfl rfl rfl rfl rfl,
            rfl, rfl, count, Nat.le_of_eq count.symm, Nat.le_trans (Nat.le_of_eq count) short, rfl, ?_, ?_⟩
          spent := ?_ }
      · intro byte before
        exact (post.byteFrame byte (.inl (by omega))).trans (grow.readByte byte before)
      · change a.value + (UInt32.ofNat _).toNat ≤ mid.heapCursor
        rw [total]
        omega
      · change headerBytes + (UInt32.ofNat b.size).toNat ≤ (UInt32.ofNat _).toNat
        rw [total, count]
        omega
      · intro i x at_
        simpa only [Nat.add_zero] using post.byteAt i x at_
      · change mid.heapCursor = _
        rw [extent, start, ← containerExtent_eq short]
        rfl

theorem byteArray_enough (rel : HeapRel tables h s am) (b : ByteArray)
    (room : cellBytes (.byteArray b) ≤ wordModulus - s.heapCursor) :
    ∃ t a, allocateByteArray s b = .ok (t, a) := by
  have : 0 < headerBytes := by decide
  have short : containerExtent b.data.toList.length = b.data.toList.length := by
    refine containerExtent_eq (containerExtent_small ?_)
    have := align8_ge (headerBytes + containerExtent b.data.toList.length)
    change align8 (headerBytes + containerExtent b.data.toList.length) ≤ _ at room
    omega
  have cost : cellBytes (.byteArray b) = align8 (headerBytes + b.data.toList.length) := by
    rw [← short]; rfl
  have pos := align8_ge (headerBytes + b.data.toList.length)
  have budget : s.AddressSpaceBudget (cellBytes (.byteArray b)) := ⟨rel.cursorPos, by omega⟩
  obtain ⟨mid, a, block⟩ := s.allocateObject_eq_ok_of_capacity .byteArray b.data.toList.length false
    Fir.Wasm.Emit.ResidentContainerLayout.byteArrayMarker (UInt32.ofNat b.size) (UInt32.ofNat b.size) 0
    rel.frontier.cursorAligned (budget.allocationCapacity (by rw [cost, align8_align8]; exact Nat.le_refl _))
  have extent := MemoryState.allocateObject_extent block
  have inside := (rel.frontier.allocateObject block).cursorInBounds
  obtain ⟨memory, write, _⟩ := writeStringBytes_spec mid.memory a.value 0 b.data.toList (by omega)
  refine ⟨{ mid with memory }, a, ?_⟩
  unfold allocateByteArray
  rw [short, block]
  simp only [liftMemory, Bind.bind, Except.bind]
  rw [write]
  rfl

/-- The allocators of the runtime. Objects with references are not leaves. -/
def allocateLeaf (s : MemoryState) : HeapObject .bits32 → Except ConcreteError (MemoryState × Word32)
  | .string x => allocateString s x
  | .natural n => allocateNatural s n
  | .integer i => allocateInteger s i
  | .boxed x => boxScalar s (boxInput x)
  | .byteArray b => allocateByteArray s b
  | _ => .error (.source .expectedObject)

/-- The relation on a leaf cell does not depend on other addresses. -/
theorem leafCell_anyMap {am' : AddrMap} {o : HeapObject .bits32} (leaf : isLeaf o = true)
    (cell : CellRel tables t am a { object := o }) : CellRel tables t am' a { object := o } := by
  cases o <;> first | exact cell | cases leaf

theorem payload_placed (rel : HeapRel tables h s am) (p : Payload) {o : HeapObject .bits32}
    (leaf : isLeaf o = true) (source : p.source h = .ok (alloc h o))
    (growth : s.PrefixExtension t) (fresh : s.heapCursor ≤ a.value) (size : p.bytes = cellBytes o)
    (ok : p.run s = .ok (t, a)) : Placed tables s t a o := by
  obtain ⟨h', v, am', eq, _, rel', val⟩ := p.success rel ok
  rw [source] at eq
  cases eq
  cases val with
  | heap _ _ map heap =>
    exact ⟨rel'.frontier, growth, fresh, heap,
      fun _ => leafCell_anyMap leaf (rel'.at_live (c := { object := o }) (by simp) rfl map),
      by rw [p.spent rel ok, size]⟩

theorem allocateLeaf_placed (rel : HeapRel tables h s am) {o : HeapObject .bits32}
    (fine : answerable (.leaf o) = true) (ok : allocateLeaf s o = .ok (t, a)) :
    Placed tables s t a o := by
  have leaf := answerable_isLeaf fine
  cases o with
  | string x =>
    obtain ⟨_, _, _, alloc, _⟩ := allocateString_decompose s t x a ok
    exact payload_placed rel (.string x) leaf rfl
      (allocateString_prefixExtension s t x a rel.frontier ok)
      (Nat.le_of_eq (rel.frontier.allocateObject_address alloc).symm) rfl ok
  | integer i =>
    obtain ⟨_, _, _, alloc, _⟩ := allocateInteger_decompose s t i a ok
    exact payload_placed rel (.heapInteger i) leaf rfl
      (allocateInteger_prefixExtension s t i a rel.frontier ok)
      (Nat.le_of_eq (rel.frontier.allocateObject_address alloc).symm) rfl ok
  | natural n =>
    have big : Impure.maxTaggedPayload < n := of_decide_eq_true fine
    have off : ¬ n ≤ WordSize.bits32.maxTaggedPayload := Nat.not_le_of_lt big
    obtain ⟨_, _, _, alloc, _⟩ := allocateNatural_heap_decompose s t n a big ok
    refine payload_placed rel (.natural n) leaf ?_
      (allocateNatural_heap_prefixExtension s t n a rel.frontier big ok)
      (Nat.le_of_eq (rel.frontier.allocateObject_address alloc).symm) ?_ ok
    · simp only [Payload.source, Spec.literal, off, ↓reduceIte]
      rfl
    · rw [Payload.bytes, naturalAllocationBytes, ite_eq_right (Nat.not_le_of_lt big)]
      rfl
  | boxed x =>
    have off : x.type.boxIsTagged .bits32 = false := by simpa [answerable] using fine
    have direct : allocateBoxedScalar s (boxInput x) = .ok (t, a) := by
      rw [← boxScalar_of_tagged_disallowed _ _ ((boxInput_tagged x).trans off)]
      exact ok
    obtain ⟨_, alloc, _⟩ := allocateBoxedScalar_decompose s t _ a direct
    refine payload_placed rel (.box x) leaf ?_
      (allocateBoxedScalar_prefixExtension s t _ a rel.frontier direct)
      (Nat.le_of_eq (rel.frontier.allocateObject_address alloc).symm) ?_ ok
    · simp only [Payload.source, off, Bool.false_eq_true, ↓reduceIte]
      rfl
    · rw [Payload.bytes, ite_eq_right (by simp [off])]
      rfl
  | byteArray b => exact byteArray_placed rel.frontier ok
  | _ => cases leaf

theorem allocateLeaf_enough (rel : HeapRel tables h s am) {o : HeapObject .bits32}
    (fine : answerable (.leaf o) = true) (room : cellBytes o ≤ wordModulus - s.heapCursor) :
    ∃ t a, allocateLeaf s o = .ok (t, a) := by
  have leaf := answerable_isLeaf fine
  cases o with
  | string x => exact Payload.enough (.string x) rel room
  | integer i => exact Payload.enough (.heapInteger i) rel room
  | natural n =>
    have big : Impure.maxTaggedPayload < n := of_decide_eq_true fine
    refine Payload.enough (.natural n) rel ?_
    rw [Payload.bytes, naturalAllocationBytes, ite_eq_right (Nat.not_le_of_lt big)]
    exact room
  | boxed x =>
    have off : x.type.boxIsTagged .bits32 = false := by simpa [answerable] using fine
    refine Payload.enough (.box x) rel ?_
    rw [Payload.bytes, ite_eq_right (by simp [off])]
    exact room
  | byteArray b => exact byteArray_enough rel b room
  | _ => cases leaf

/-- A new block extends the relation. -/
theorem Placed.related {o : HeapObject .bits32} (new : Placed tables s t a o)
    (rel : HeapRel tables h s am) :
    am.Extends (am.extend h.size a) ∧ HeapRel tables (alloc h o).1 t (am.extend h.size a) ∧
      SpecValueRel (am.extend h.size a) (.word32 a) (alloc h o).2 :=
  rel.alloc new.frontier new.growth new.fresh new.heap (new.cell _)

end Fir.Compiler.Primitives
