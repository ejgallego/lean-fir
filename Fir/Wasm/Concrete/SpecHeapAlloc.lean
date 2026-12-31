module

public import Fir.Wasm.Concrete.SpecHeapFrame
public import Fir.Wasm.Concrete.StringAllocationCorrectness
public import Fir.Wasm.Concrete.BoxingCorrectness

/-!
# Wasm32 literals and scalar boxes on mixed heaps

Concrete successes supply the new allocation, contents and frontier.
Old objects and their references are preserved by `HeapRel.alloc`.
-/

@[expose] public section

namespace Fir.Wasm.Concrete.SpecHeap

open Fir.LeanIR Fir.Compiler

variable {tables : ClosureTables} {s t : MemoryState} {m : AddrMap}
  {a : Word32} {h : Spec.Heap .bits32}

private theorem freshRc {hdr : Header} (obj : Spec.HeapObject .bits32)
    (ordinary : hdr.persistent = false) (one : hdr.refCount.toNat = 1) :
    SpecRcRel hdr { object := obj } :=
  SpecRcRel.fresh _ _ ordinary (UInt32.toNat_inj.mp one) rfl rfl rfl

theorem HeapRel.literal_string (rel : HeapRel tables h s m) {value : String}
    (ok : allocateString s value = .ok (t, a)) :
    ∃ h' v m', Spec.literal h (.str value) = .ok (h', v) ∧
      m.Extends m' ∧ HeapRel tables h' t m' ∧ SpecValueRel m' (.word32 a) v := by
  obtain ⟨valid, hdr, r, ordinary, one⟩ := allocateString_objectRel s t value a rel.frontier ok
  obtain ⟨_, mid, _, alloc, write, _⟩ := allocateString_decompose s t value a ok
  have heap := (MemoryState.PrefixExtension.readLiveHeader_facts t a hdr r.headerRead).1
  have fresh := rel.frontier.allocateObject_address alloc
  have growth := allocateString_prefixExtension s t value a rel.frontier ok
  refine ⟨_, _, _, rfl, rel.alloc (obj := .string value) valid growth (by omega) heap ?_⟩
  have cap := r.bytesFit
  rw [r.byteCount] at cap
  refine ⟨hdr, r.headerRead, r.extent, freshRc _ ordinary one, ?_⟩
  change hdr.kind = .string ∧ _
  refine ⟨r.headerKind, r.marker, r.byteCount, allocateString_small ok, r.reserved2, r.reserved3, cap, ?_⟩
  have extent := MemoryState.allocateObject_extent alloc
  have bound : a.value + headerBytes + 0 + (stringUtf8Bytes value).length ≤ mid.memory.size := by
    apply Nat.le_trans _ (rel.frontier.allocateObject alloc).cursorInBounds
    rw [extent]
    have := align8_ge (headerBytes + (stringUtf8Bytes value).length)
    omega
  have written := writeStringBytes_post _ _ _ _ _ bound write
  intro i b atByte
  simpa only [Nat.add_zero] using written.byteAt i b atByte

theorem HeapRel.literal_nat (rel : HeapRel tables h s m) {value : Nat}
    (ok : allocateNatural s value = .ok (t, a)) :
    ∃ h' v m', Spec.literal h (.nat value) = .ok (h', v) ∧
      m.Extends m' ∧ HeapRel tables h' t m' ∧ SpecValueRel m' (.word32 a) v := by
  by_cases small : value ≤ WordSize.bits32.maxTaggedPayload
  · have bound : value < UInt64.size :=
      Nat.lt_of_le_of_lt small (by decide)
    have eq : (UInt64.ofNat value).toNat = value := UInt64.toNat_ofNat_of_lt' bound
    have fits : (UInt64.ofNat value).toNat ≤ maxImmediatePayload := by
      rw [eq]
      exact small
    have encoded : encodeTagged s (UInt64.ofNat value) = .ok (t, a) := by
      rw [allocateNatural, ite_eq_left (show value ≤ Impure.maxTaggedPayload from small)] at ok
      exact ok
    rw [encodeTagged_immediate _ _ fits] at encoded
    have pair := Except.ok.inj encoded
    simp only [Prod.mk.injEq] at pair
    obtain ⟨rfl, rfl⟩ := pair
    refine ⟨h, .object (.tagged value small), m, ?_, AddrMap.Extends.refl _, rel, ?_⟩
    · simp only [Spec.literal, Spec.tag, small, ↓reduceIte, ↓reduceDIte]
      rfl
    · simpa only [eq] using SpecValueRel.tagged (addrMap := m) value small
  · have large : Impure.maxTaggedPayload < value := Nat.lt_of_not_ge small
    obtain ⟨valid, hdr, r⟩ := allocateNatural_heap_objectRel s t value a rel.frontier large ok
    obtain ⟨_, _, _, alloc, _⟩ := allocateNatural_heap_decompose s t value a large ok
    have fresh := rel.frontier.allocateObject_address alloc
    have heap := (MemoryState.PrefixExtension.readLiveHeader_facts t a hdr r.headerRead).1
    have growth := allocateNatural_heap_prefixExtension s t value a rel.frontier large ok
    refine ⟨_, _, _, ?_, rel.alloc (obj := .natural value) valid growth (by omega) heap ?_⟩
    · simp only [Spec.literal, small, ↓reduceIte]
      rfl
    · exact ⟨hdr, r.headerRead, r.extent, freshRc _ r.ordinary r.refCountOne,
        r.headerKind, r.marker, r.limbsFit, r.decodedLimbs⟩

/-- Preserve the actual bits, including all NaN payloads. -/
def boxInput : Spec.ScalarValue .bits32 → BoxedScalar
  | .uint8 x => .uint8 x
  | .uint16 x => .uint16 x
  | .uint32 x => .uint32 x
  | .uint64 x => .uint64 x
  | .usize x => .usize (UInt32.ofBitVec x)
  | .float32 x => .float32 x
  | .float x => .float x

theorem boxInput_kind (x) : (boxInput x).kind = boxKind x := by cases x <;> rfl

theorem boxInput_bits (x) : (boxInput x).payload.toNat = x.bits := by
  cases x <;> simp [boxInput, BoxedScalar.payload, Spec.ScalarValue.bits]
  rfl

theorem boxInput_tagged (x) :
    (boxInput x).kind.allowsTaggedRepresentation = x.type.boxIsTagged .bits32 := by
  cases x <;> rfl

theorem tagged_bits {x : Spec.ScalarValue .bits32} (tag : x.type.boxIsTagged .bits32) :
    x.bits ≤ WordSize.bits32.maxTaggedPayload := by
  cases x with
  | uint8 v => exact Nat.le_of_lt_succ (Nat.lt_of_lt_of_le v.toNat_lt (by decide))
  | uint16 v => exact Nat.le_of_lt_succ (Nat.lt_of_lt_of_le v.toNat_lt (by decide))
  | _ => cases tag

/-- The scalar boxing branch of `Spec.evalLet` after the operand and type checks.
On Wasm32 only UInt8 and UInt16 take the immediate path. -/
theorem HeapRel.box_scalar (rel : HeapRel tables h s m) {x : Spec.ScalarValue .bits32}
    (ok : boxScalar s (boxInput x) = .ok (t, a)) :
    ∃ h' v m',
      (if x.type.boxIsTagged .bits32 then (do pure (h, ← Spec.tag x.bits))
       else pure (Spec.alloc h (.boxed x)) : Spec.Exec _) = .ok (h', v) ∧
      m.Extends m' ∧ HeapRel tables h' t m' ∧ SpecValueRel m' (.word32 a) v := by
  unfold boxScalar at ok
  rw [boxInput_tagged] at ok
  by_cases tag : x.type.boxIsTagged .bits32
  · have small := tagged_bits tag
    have fits : (boxInput x).payload.toNat ≤ Impure.maxTaggedPayload := by
      rw [boxInput_bits]
      exact small
    simp only [tag, fits, decide_true, Bool.and_self, ↓reduceIte] at ok
    rw [encodeTagged_immediate _ _ fits] at ok
    obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Except.ok.inj ok)
    refine ⟨h, .object (.tagged x.bits small), m, ?_, .refl _, rel, ?_⟩
    · simp only [tag, Spec.tag, small, ↓reduceIte, ↓reduceDIte]
      rfl
    · simpa only [boxInput_bits] using SpecValueRel.tagged (addrMap := m) x.bits small
  · simp only [Bool.eq_false_iff.mpr tag, Bool.false_and, Bool.false_eq_true, ↓reduceIte] at ok
    obtain ⟨valid, hdr, r, one, ordinary⟩ :=
      allocateBoxedScalar_objectRel s t _ a rel.frontier ok
    obtain ⟨mid, alloc, write, _⟩ := allocateBoxedScalar_decompose s t _ a ok
    have heap := (MemoryState.PrefixExtension.readLiveHeader_facts t a hdr r.headerRead).1
    have fresh := rel.frontier.allocateObject_address alloc
    have growth := allocateBoxedScalar_prefixExtension s t _ a rel.frontier ok
    refine ⟨_, _, _, ?_, rel.alloc (obj := .boxed x) valid growth (by omega) heap ?_⟩
    · rw [ite_eq_right tag]
      rfl
    · have bound : a.value + headerBytes + 7 < mid.memory.size := by
        have top := (rel.frontier.allocateObject alloc).cursorInBounds
        rw [MemoryState.allocateObject_extent alloc] at top
        have := align8_ge (headerBytes + boxedPayloadBytes)
        have : boxedPayloadBytes = 8 := rfl
        omega
      have payload := LinearMemory.readUInt64_of_writeUInt64_eq_ok _ _ _ _ bound write
      refine ⟨hdr, r.headerRead, r.extent, freshRc _ ordinary one, r.headerKind,
        ?_, ?_, r.reserved2, r.reserved3, ?_, _, payload, boxInput_bits x⟩
      · rw [← boxInput_kind]
        exact r.kindCode
      · rw [← boxInput_kind]
        exact r.payloadBytes
      · exact r.allocationBytes

end Fir.Wasm.Concrete.SpecHeap
