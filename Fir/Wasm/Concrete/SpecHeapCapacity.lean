module

public import Fir.Wasm.Concrete.SpecHeapAlloc
public import Fir.Wasm.Concrete.IntegerAllocationCorrectness

/-!
# Capacity and failure of Wasm32 payload allocations

Immediate results cost zero bytes. A failed 32-bit header conversion is
different from a real out-of-address-space failure at the current cursor.
-/

@[expose] public section

namespace Fir.Wasm.Concrete.SpecHeap

open Fir.LeanIR Fir.Compiler

variable {tables : ClosureTables} {s t : MemoryState} {m : AddrMap}
  {a : Word32} {h : Spec.Heap .bits32}

/-- The heap-Int producer. The immediate encoding of small integers is
handled by the caller before invoking this primitive. -/
theorem HeapRel.alloc_integer (rel : HeapRel tables h s m) {n : Int}
    (ok : allocateInteger s n = .ok (t, a)) :
    let next := m.extend h.size a
    m.Extends next ∧ HeapRel tables (Spec.alloc h (.integer n)).1 t next ∧
      SpecValueRel next (.word32 a) (Spec.alloc h (.integer n)).2 := by
  obtain ⟨valid, growth, hdr, r, one, ordinary⟩ := allocateInteger_objectRel s t n a rel.frontier ok
  obtain ⟨_, mid, _, alloc, write, _⟩ := allocateInteger_decompose s t n a ok
  have heap := (MemoryState.PrefixExtension.readLiveHeader_facts t a hdr r.headerRead).1
  have fresh := rel.frontier.allocateObject_address alloc
  apply rel.alloc valid growth (by omega) heap
  refine ⟨hdr, r.headerRead, r.extent,
    SpecRcRel.fresh _ _ ordinary (UInt32.toNat_inj.mp one) rfl rfl rfl,
    r.headerKind, r.marker, r.sign, r.reserved, ?_, ?_, ?_⟩
  · rw [r.limbCount]
    exact List.length_pos_iff.mpr (naturalLimbs_ne_nil _)
  · rw [r.limbCount, r.allocationBytes]
  · rw [r.limbCount]
    have bound := (rel.frontier.allocateObject alloc).cursorInBounds
    rw [MemoryState.allocateObject_extent alloc] at bound
    have := align8_ge (headerBytes + naturalLimbBytes * (naturalLimbs (integerMagnitude n)).length)
    rw [readNaturalLimbs_of_write_eq_ok _ _ _ _ _ (by rw [Nat.zero_add]; omega) write,
      naturalLimbs_value]

/-- Actual arguments of the four payload allocators. -/
inductive Payload where
  | string (str : String)
  | natural (n : Nat)
  | heapInteger (z : Int)
  | box (x : Spec.ScalarValue .bits32)

namespace Payload

def run (s : MemoryState) : Payload → Except ConcreteError (MemoryState × Word32)
  | .string str => allocateString s str
  | .natural n => allocateNatural s n
  | .heapInteger z => allocateInteger s z
  | .box x => boxScalar s (boxInput x)

def source (h : Spec.Heap .bits32) : Payload → Spec.Exec (Spec.Heap .bits32 × Spec.Value .bits32)
  | .string str => Spec.literal h (.str str)
  | .natural n => Spec.literal h (.nat n)
  | .heapInteger z => .ok (Spec.alloc h (.integer z))
  | .box x =>
      if x.type.boxIsTagged .bits32 then do pure (h, ← Spec.tag x.bits)
      else pure (Spec.alloc h (.boxed x))

def bytes : Payload → Nat
  | .string str => align8 (headerBytes + containerExtent (stringUtf8Bytes str).length)
  | .natural n => naturalAllocationBytes n
  | .heapInteger z => integerAllocationBytes z
  | .box x => if x.type.boxIsTagged .bits32 then 0 else boxScalarAllocationBytes

def operation : Payload → String
  | .string _ => "allocateString"
  | .natural _ => "allocateNatural"
  | .heapInteger _ => "allocateInteger"
  | .box _ => "boxScalar"

theorem success (p : Payload) (rel : HeapRel tables h s m) (ok : p.run s = .ok (t, a)) :
    ∃ h' v m', p.source h = .ok (h', v) ∧
      m.Extends m' ∧ HeapRel tables h' t m' ∧ SpecValueRel m' (.word32 a) v := by
  cases p with
  | string str => exact rel.literal_string (value := str) ok
  | natural n => exact rel.literal_nat (value := n) ok
  | heapInteger z => exact ⟨_, _, _, rfl, rel.alloc_integer (n := z) ok⟩
  | box x => exact rel.box_scalar (x := x) ok

private theorem room_budget (rel : HeapRel tables h s m) {n : Nat}
    (room : n ≤ wordModulus - s.heapCursor) (pos : 0 < n) :
    s.AddressSpaceBudget n := ⟨rel.cursorPos, by omega⟩

private theorem block_pos (n : Nat) : 0 < align8 (headerBytes + n) :=
  Nat.lt_of_lt_of_le (Nat.lt_of_lt_of_le (by decide : 0 < headerBytes)
    (Nat.le_add_right _ _)) (align8_ge _)

theorem enough (p : Payload) (rel : HeapRel tables h s m)
    (room : p.bytes ≤ wordModulus - s.heapCursor) : ∃ t a, p.run s = .ok (t, a) := by
  cases p with
  | string str =>
    obtain ⟨t, a, ok, _⟩ := rel.frontier.allocateString_eq_ok_of_budget str
      (room_budget rel room (block_pos _)) (Nat.le_refl _)
    exact ⟨t, a, ok⟩
  | heapInteger z =>
    obtain ⟨t, a, ok, _⟩ := rel.frontier.allocateInteger_eq_ok_of_budget z
      (room_budget rel room (block_pos _)) (Nat.le_refl _)
    exact ⟨t, a, ok⟩
  | natural n =>
    by_cases tag : n ≤ Impure.maxTaggedPayload
    · have lt := Nat.lt_of_le_of_lt tag (by decide : Impure.maxTaggedPayload < UInt64.size)
      have fit : (UInt64.ofNat n).toNat ≤ maxImmediatePayload := by
        rw [UInt64.toNat_ofNat_of_lt' lt]
        exact tag
      rw [run, allocateNatural, ite_eq_left tag, encodeTagged_immediate _ _ fit]
      exact ⟨_, _, rfl⟩
    · have pos : 0 < naturalAllocationBytes n := by
        rw [naturalAllocationBytes, ite_eq_right tag]
        exact block_pos _
      obtain ⟨t, a, ok, _⟩ := rel.frontier.allocateNatural_eq_ok_of_budget n
        (room_budget rel room pos) (Nat.le_refl _)
      exact ⟨t, a, ok⟩
  | box x =>
    by_cases tag : x.type.boxIsTagged .bits32
    · have fits : (boxInput x).payload.toNat ≤ Impure.maxTaggedPayload := by
        rw [boxInput_bits]
        exact tagged_bits tag
      rw [run, boxScalar_of_tagged _ _ ((boxInput_tagged x).trans tag) fits,
        encodeTagged_immediate _ _ fits]
      exact ⟨_, _, rfl⟩
    · rw [bytes, ite_eq_right tag] at room
      obtain ⟨t, a, ok, _⟩ := rel.frontier.boxScalar_eq_ok_of_budget (boxInput x)
        (room_budget rel room (block_pos _)) (Nat.le_refl _)
      exact ⟨t, a, ok⟩

private theorem block_exhausted (rel : HeapRel tables h s m)
    (kind : ObjectKind) (n : Nat) (u v w : UInt32)
    (lack : wordModulus - s.heapCursor < align8 (headerBytes + n)) :
    s.allocateObject kind n false u v w 0 =
      .error (.addressSpaceExhausted (s.heapCursor + align8 (headerBytes + n))) := by
  have aligned : align8 s.heapCursor = s.heapCursor :=
    align8_eq_of_mod_eq_zero _ (by simpa [target] using rel.frontier.cursorAligned)
  have min := align8_ge (headerBytes + n)
  unfold MemoryState.allocateObject MemoryState.allocate
  dsimp only
  rw [align8_align8, aligned, ite_eq_right (by omega), ite_eq_left (by omega)]
  rfl

/-- The String allocator reports the exact aligned request, also for a string
above the size limit. -/
theorem string_insufficient (str : String) (rel : HeapRel tables h s m)
    (lack : wordModulus - s.heapCursor < (string str).bytes) :
    (string str).run s = .error (.target (.addressSpaceExhausted
      (s.heapCursor + (string str).bytes))) := by
  rw [bytes] at lack
  by_cases fit : (stringUtf8Bytes str).length < UInt32.size
  · have fail := block_exhausted rel .string _ stringUtf8Marker
      (UInt32.ofNat (stringUtf8Bytes str).length) 0 lack
    simp only [run, allocateString, checkedPayloadCount, uint32Field_eq_ok _ _ fit,
      Except.mapError, bind, Except.bind, fail, liftMemory, bytes, ConcreteError.ofMemory]
  · simp only [run, allocateString, checkedPayloadCount, uint32Field, ite_eq_right fit,
      Except.mapError, ite_eq_left lack, bind, Except.bind, bytes]

/-- Likewise for heap naturals. An immediate natural never needs space. -/
theorem natural_insufficient (n : Nat) (rel : HeapRel tables h s m)
    (lack : wordModulus - s.heapCursor < (natural n).bytes) :
    (natural n).run s = .error (.target (.addressSpaceExhausted
      (s.heapCursor + (natural n).bytes))) := by
  by_cases tag : n ≤ Impure.maxTaggedPayload
  · simp [bytes, naturalAllocationBytes, tag] at lack
  rw [bytes, naturalAllocationBytes, ite_eq_right tag] at lack
  by_cases fit : (naturalLimbs n).length < UInt32.size
  · have fail := block_exhausted rel .natural _ bigNaturalMarker
      (UInt32.ofNat (naturalLimbs n).length) 0 lack
    simp only [run, allocateNatural, tag, ↓reduceIte, checkedPayloadCount,
      uint32Field_eq_ok _ _ fit, Except.mapError, bind, Except.bind, fail,
      liftMemory, bytes, naturalAllocationBytes, ConcreteError.ofMemory]
  · simp only [run, allocateNatural, ite_eq_right tag, checkedPayloadCount, uint32Field,
      ite_eq_right fit, Except.mapError, ite_eq_left lack, bind, Except.bind, bytes,
      naturalAllocationBytes]

/-- An independent overflow in a payload header is not exhaustion. This
alternative remains for heap integers. -/
def Overflow (p : Payload) (s : MemoryState) : Prop :=
  ∃ field count, UInt32.size ≤ count ∧
    p.run s = .error (.target (.headerValueOverflow field count))

theorem insufficient (p : Payload) (rel : HeapRel tables h s m)
    (lack : wordModulus - s.heapCursor < p.bytes) :
    p.run s = .error (.target (.addressSpaceExhausted (s.heapCursor + p.bytes))) ∨
      p.Overflow s := by
  cases p with
  | string str => exact .inl (string_insufficient str rel lack)
  | heapInteger z =>
    by_cases fit : (naturalLimbs (integerMagnitude z)).length < UInt32.size
    · left
      have fail := block_exhausted rel .integer _ integerSignMagnitudeMarker
        (UInt32.ofNat (naturalLimbs (integerMagnitude z)).length) (integerSign z) lack
      simp only [run, allocateInteger, uint32Field_eq_ok _ _ fit, bind, Except.bind, fail,
        liftMemory, bytes, integerAllocationBytes, ConcreteError.ofMemory]
    · right
      refine ⟨"integer limb count", _, Nat.le_of_not_gt fit, ?_⟩
      simp [run, allocateInteger, uint32Field, fit, bind, Except.bind]
  | natural n => exact .inl (natural_insufficient n rel lack)
  | box x =>
    by_cases tag : x.type.boxIsTagged .bits32
    · simp [bytes, tag] at lack
    left
    rw [bytes, ite_eq_right tag] at lack
    have fail := block_exhausted rel .boxed boxedPayloadBytes (boxInput x).kind.code
      (UInt32.ofNat (boxInput x).kind.payloadBytes) 0 lack
    have off := (boxInput_tagged x).trans (Bool.eq_false_iff.mpr tag)
    rw [run, boxScalar_of_tagged_disallowed _ _ off, bytes, ite_eq_right tag]
    simp only [allocateBoxedScalar, fail, liftMemory, bind, Except.bind, boxScalarAllocationBytes,
      ConcreteError.ofMemory]

/-- One failing concrete allocator, with its actual pre-step effects and
the aligned byte request. This is a local cut, before lifting a machine path. -/
def Cut {E : Type} (p : Payload) (s : MemoryState) (before : Array E) (w k : Nat)
    (trace : Array E) (world : Nat) (ev : ExhaustionWitness) : Prop :=
  trace = before ∧ world = w ∧ ev.stepIndex = k ∧ ev.kind = .heapMemory ∧
  ev.operation = p.operation ∧ ev.requested = p.bytes ∧ ev.available = wordModulus - s.heapCursor ∧
  p.run s = .error (.target (.addressSpaceExhausted (s.heapCursor + p.bytes)))

/-- A cut is possible exactly at the allocator's real out-of-memory error.
The proof also fixes the reported end address from the logical operation. -/
theorem cut_iff {E : Type} (p : Payload) (rel : HeapRel tables h s m)
    (trace : Array E) (world step : Nat) :
    (∃ ev, p.Cut s trace world step trace world ev) ↔
    ∃ addr, p.run s = .error (.target (.addressSpaceExhausted addr)) := by
  constructor
  · rintro ⟨_, _, _, _, _, _, _, _, fail⟩
    exact ⟨_, fail⟩
  · rintro ⟨addr, fail⟩
    have lack : wordModulus - s.heapCursor < p.bytes := by
      apply Nat.lt_of_not_ge
      intro room
      obtain ⟨_, _, ok⟩ := p.enough rel room
      rw [ok] at fail
      contradiction
    rcases p.insufficient rel lack with exactFail | ⟨_, _, _, wrong⟩
    · exact ⟨⟨.heapMemory, p.operation, step, p.bytes, wordModulus - s.heapCursor, lack⟩,
        rfl, rfl, rfl, rfl, rfl, rfl, rfl, exactFail⟩
    · rw [wrong] at fail
      cases fail

/-- All concrete outcomes. No well-formedness hypothesis on the literal
length is needed. Overflowing the header field is a separate outcome. -/
theorem progress {E : Type} (p : Payload) (rel : HeapRel tables h s m)
    (trace : Array E) (world step : Nat) :
    (∃ t a h' v m', p.run s = .ok (t, a) ∧ p.source h = .ok (h', v) ∧
      m.Extends m' ∧ HeapRel tables h' t m' ∧ SpecValueRel m' (.word32 a) v) ∨
    (∃ ev, p.Cut s trace world step trace world ev) ∨ p.Overflow s := by
  by_cases room : p.bytes ≤ wordModulus - s.heapCursor
  · obtain ⟨t, a, ok⟩ := p.enough rel room
    obtain ⟨h', v, m', source, post⟩ := p.success rel ok
    exact .inl ⟨t, a, h', v, m', ok, source, post⟩
  · right
    rw [p.cut_iff rel]
    exact (p.insufficient rel (Nat.lt_of_not_ge room)).imp_left fun fail => ⟨_, fail⟩

end Payload
end Fir.Wasm.Concrete.SpecHeap
