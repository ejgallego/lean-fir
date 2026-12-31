module

public import Fir.Wasm.Concrete.SpecHeapCanonical
public import Fir.Wasm.Concrete.SpecHeapCapacity
public import Fir.Wasm.Concrete.SpecHeapCtor
import Fir.LeanIR.CoreBodies

@[expose] public section

set_option autoImplicit false

/-!
# New objects have canonical headers

Each allocator writes the header with `allocateObject` and then only bytes
after it. The theorems take the address map that the refinement theorem of the
same allocator returns.
-/

namespace Fir.Wasm.Concrete.SpecHeap

open Fir.LeanIR

variable {low : Nat} {tables : ClosureTables} {s mid t : MemoryState} {m m' : AddrMap}
  {a : Word32} {h h' : Spec.Heap .bits32} {v : Spec.Value .bits32}

theorem CanonicalFrom.object (inv : CanonicalFrom low h s m) (rel : HeapRel tables h s m)
    {obj : Spec.HeapObject .bits32} {kind : ObjectKind} {n : Nat} {a0 a1 a2 a3 : UInt32}
    (alloc : s.allocateObject kind n false a0 a1 a2 a3 = .ok (mid, a))
    (growth : s.PrefixExtension t) (size : t.memory.size = mid.memory.size)
    (frame : ∀ off, off < a.value + headerBytes → t.memory.readByte off = mid.memory.readByte off)
    (ext : m.Extends m') (val : SpecValueRel m' (.word32 a) (Spec.alloc h obj).2) :
    CanonicalFrom low (Spec.alloc h obj).1 t m' := by
  have new : m' h.size = some a := by cases val with | heap _ _ map _ => exact map
  have read := readLiveHeader_of_bytes_eq (s₂ := t) (Nat.le_of_eq size.symm)
    (MemoryState.readLiveHeader_of_allocateObject_eq_ok _ _ _ _ _ _ _ _ _ _ alloc)
    fun off _ high => frame off high
  exact inv.alloc rel ext new growth (Nat.le_of_eq (rel.frontier.allocateObject_address alloc).symm) read
    (exactWords_of_bytes_eq (Header.ExactWords.ofAllocateObject alloc) fun off _ high => frame off high)
    fun no => by cases no

/-- Strings, naturals, integers and boxed scalars, on the heap or immediate. -/
theorem CanonicalFrom.payload (inv : CanonicalFrom low h s m) (rel : HeapRel tables h s m) (p : Payload)
    (ok : p.run s = .ok (t, a)) (source : p.source h = .ok (h', v))
    (ext : m.Extends m') (val : SpecValueRel m' (.word32 a) v) : CanonicalFrom low h' t m' := by
  have room {mid : MemoryState} {kind : ObjectKind} {n : Nat} {a0 a1 a2 a3 : UInt32}
      (alloc : s.allocateObject kind n false a0 a1 a2 a3 = .ok (mid, a)) :
      a.value + headerBytes + n ≤ mid.memory.size := by
    have top := (rel.frontier.allocateObject alloc).cursorInBounds
    rw [MemoryState.allocateObject_extent alloc] at top
    have := align8_ge (headerBytes + n)
    omega
  cases p with
  | string str =>
    simp only [Payload.run] at ok
    cases source
    obtain ⟨_, mid, _, alloc, write, _⟩ := allocateString_decompose s t str a ok
    have post := writeStringBytes_post _ _ _ _ _ (by have := room alloc; omega) write
    exact inv.object rel alloc (allocateString_prefixExtension s t str a rel.frontier ok) post.size
      (fun off high => post.byteFrame off (.inl (by omega))) ext val
  | natural n =>
    simp only [Payload.run] at ok
    by_cases small : n ≤ WordSize.bits32.maxTaggedPayload
    · have eq : (UInt64.ofNat n).toNat = n :=
        UInt64.toNat_ofNat_of_lt' (Nat.lt_of_le_of_lt small (by decide))
      rw [allocateNatural, ite_eq_left (show n ≤ Impure.maxTaggedPayload from small),
        encodeTagged_immediate _ _ (by rw [eq]; exact small)] at ok
      obtain ⟨rfl, _⟩ := Prod.mk.inj (Except.ok.inj ok)
      simp only [Payload.source, Spec.literal, Spec.tag, small, ↓reduceIte, ↓reduceDIte] at source
      cases source
      exact inv.mono rel ext
    · have large : Impure.maxTaggedPayload < n := Nat.lt_of_not_ge small
      simp only [Payload.source, Spec.literal, small, ↓reduceIte] at source
      cases source
      obtain ⟨_, mid, _, alloc, write, _⟩ := allocateNatural_heap_decompose s t n a large ok
      have post := writeNaturalLimbs_post _ _ _ _ _ (by rw [Nat.zero_add]; exact room alloc) write
      exact inv.object rel alloc (allocateNatural_heap_prefixExtension s t n a rel.frontier large ok) post.size
        (fun off high => post.byteFrame off (.inl (by omega))) ext val
  | heapInteger z =>
    simp only [Payload.run] at ok
    cases source
    obtain ⟨_, mid, _, alloc, write, _⟩ := allocateInteger_decompose s t z a ok
    have post := writeNaturalLimbs_post _ _ _ _ _ (by rw [Nat.zero_add]; exact room alloc) write
    exact inv.object rel alloc (allocateInteger_prefixExtension s t z a rel.frontier ok) post.size
      (fun off high => post.byteFrame off (.inl (by omega))) ext val
  | box x =>
    simp only [Payload.run] at ok
    unfold boxScalar at ok
    rw [boxInput_tagged] at ok
    by_cases tag : x.type.boxIsTagged .bits32
    · have small := tagged_bits tag
      have fits : (boxInput x).payload.toNat ≤ Impure.maxTaggedPayload := by rw [boxInput_bits]; exact small
      simp only [tag, fits, decide_true, Bool.and_self, ↓reduceIte] at ok
      rw [encodeTagged_immediate _ _ fits] at ok
      obtain ⟨rfl, _⟩ := Prod.mk.inj (Except.ok.inj ok)
      simp only [Payload.source, tag, Spec.tag, small, ↓reduceIte, ↓reduceDIte] at source
      cases source
      exact inv.mono rel ext
    · simp only [Bool.eq_false_iff.mpr tag, Bool.false_and, Bool.false_eq_true, ↓reduceIte] at ok
      simp only [Payload.source, tag] at source
      cases source
      obtain ⟨mid, alloc, write, _⟩ := allocateBoxedScalar_decompose s t _ a ok
      have bound : a.value + headerBytes + 7 < mid.memory.size := by
        have := room alloc
        have : boxedPayloadBytes = 8 := rfl
        omega
      exact inv.object rel alloc (allocateBoxedScalar_prefixExtension s t _ a rel.frontier ok)
        (LinearMemory.size_of_writeUInt64_eq_ok _ _ _ _ bound write)
        (fun off high => LinearMemory.readByte_of_writeUInt64_eq_ok_other _ _ _ _ bound write off
          (.inl high)) ext val

theorem CanonicalFrom.alloc_ctor (inv : CanonicalFrom low h s m) (rel : HeapRel tables h s m)
    {info : Lean.Compiler.LCNF.CtorInfo} {fields : Array Word32} {xs : Array (Spec.Value .bits32)}
    (fits : Spec.layoutFits .bits32 .leanC info = true) (arity : fields.size = info.size)
    (ok : allocateConstructor s info fields = .ok (t, a))
    (source : (if info.isRef then pure (Spec.alloc h (.ctor (newCtor info xs)))
      else (do pure (h, ← Spec.tag info.cidx)) : Spec.Exec _) = .ok (h', v))
    (ext : m.Extends m') (val : SpecValueRel m' (.word32 a) v) : CanonicalFrom low h' t m' := by
  by_cases ref : info.isRef
  · simp only [ref, ↓reduceIte] at source
    cases source
    obtain ⟨nonempty, tag, size, usize, ssize⟩ := layoutFits_bits32_ref_bounds fits ref
    obtain ⟨mid, alloc, write, _⟩ := allocateConstructor_nonempty_decompose s t info fields a
      arity nonempty tag size usize ssize ok
    have growth := allocateConstructor_nonempty_prefixExtension s t info fields a
      rel.frontier arity nonempty tag size usize ssize ok
    have top := (rel.frontier.allocateObject alloc).cursorInBounds
    rw [MemoryState.allocateObject_extent alloc] at top
    have layout := align8_ge (headerBytes + target.semanticSlotBytes * (info.size + info.usize) + info.ssize)
    have round := align8_ge (headerBytes + ((ConstructorLayout.ofInfo info).allocationBytes - headerBytes))
    have post := writeObjectFields_post _ _ _ _ _ (by
      simp only [objectFieldAddress, ConstructorLayout.ofInfo, target, Array.length_toList] at layout round top ⊢
      omega) write
    exact inv.object rel alloc growth post.size
      (fun off high => post.byteFrame off (.inl (by simpa [objectFieldAddress] using high))) ext val
  · have empty : info.size = 0 ∧ info.usize = 0 ∧ info.ssize = 0 := by
      simp [Fir.LeanIR.CoreBodies.ctorInfo_isRef] at ref; omega
    simp only [ref, Bool.false_eq_true, ite_false, Spec.tag] at source
    split at source
    case isFalse => cases source
    next small =>
    cases source
    have tag : info.cidx < UInt32.size := Nat.lt_of_le_of_lt small (by decide)
    have wide : (UInt32.ofNat info.cidx).toNat = info.cidx := UInt32.toNat_ofNat_of_lt' tag
    have eq : (UInt64.ofNat info.cidx).toNat = info.cidx :=
      UInt64.toNat_ofNat_of_lt' (Nat.lt_of_le_of_lt small (by decide))
    have same : t = s := by
      simp only [allocateConstructor, arity, empty, uint32Field, tag, wide, fits, bind, Except.bind, pure,
        Except.pure, Bool.and_self, decide_true, ite_true,
        encodeTagged_immediate _ _ (show (UInt64.ofNat info.cidx).toNat ≤ maxImmediatePayload by
          rw [eq]; exact small)] at ok
      exact (Prod.mk.inj (Except.ok.inj ok)).1.symm
    subst same
    exact inv.mono rel ext

end Fir.Wasm.Concrete.SpecHeap
