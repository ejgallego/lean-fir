module

public import Fir.Wasm.Concrete.SpecHeap
public import Fir.Wasm.Concrete.ClosureCorrectness

/-!
# Frames for the Wasm32 heap relation

An allocation can grow memory and extend the location map. Its writes must
preserve each live block, even when the block contains references to cells
of other kinds. The proof uses each header's allocation size, so unused
capacity does not change the extent needed for disjointness.
-/

@[expose] public section

namespace Fir.Wasm.Concrete.SpecHeap

open Fir.LeanIR Fir.Compiler

private theorem limbs_frame {m n : LinearMemory} {base index count : Nat}
    (bytes : ∀ off, base + headerBytes + naturalLimbBytes * index ≤ off →
      off < base + headerBytes + naturalLimbBytes * (index + count) →
      n.readByte off = m.readByte off) :
    readNaturalLimbs n base index count = readNaturalLimbs m base index count := by
  induction count generalizing index with
  | zero => rfl
  | succ k ih =>
    have head := LinearMemory.readUInt64_of_byteFrame m n
        (base + headerBytes + naturalLimbBytes * index) (by
          intro j hj
          apply bytes <;> unfold naturalLimbBytes <;> omega)
    have tail := ih (index := index + 1) (by
      intro off lo hi
      apply bytes <;> unfold naturalLimbBytes at * <;> omega)
    rw [readNaturalLimbs, readNaturalLimbs, head, tail]

variable {tables : ClosureTables} {s t : MemoryState} {m n : AddrMap}
  {a : Word32} {c : Spec.HeapCell .bits32}

/-- Payloads survive an ownership update, provided the new header is
readable and the new source count agrees. This applies to every layout. -/
theorem ObjectRel.of_payload_eq {hdr : Header} {p : Bool} {count : UInt32}
    {next : Spec.HeapCell .bits32} (obj : ObjectRel tables s m a hdr c)
    (same : next.object = c.object)
    (ext : m.Extends n) (cursor : s.heapCursor ≤ t.heapCursor)
    (read : s.readLiveHeader a = .ok hdr)
    (get : t.readLiveHeader a = .ok {hdr with persistent := p, refCount := count})
    (rc : SpecRcRel {hdr with persistent := p, refCount := count} next)
    (bytes : ∀ off, a.value + headerBytes ≤ off → off < a.value + hdr.allocationBytes.toNat →
        t.memory.readByte off = s.memory.readByte off) :
    ObjectRel tables t n a {hdr with persistent := p, refCount := count} next := by
  cases e : c.object <;> simp only [ObjectRel, same, e] at obj ⊢
  case ctor => exact obj.of_payload_eq ext cursor read get rc bytes
  case closure f arity xs =>
    obtain ⟨kind, dispatch, ar, len, bound, kinds, desc, shape, count, fields⟩ := obj
    refine ⟨kind, dispatch, ar, len, bound, kinds, desc, shape, count, ?_⟩
    intro i k v hk hv
    obtain ⟨field, w, get, val⟩ := fields i k v hk hv
    have lt := (Array.getElem?_eq_some_iff.mp hv).1
    refine ⟨field, w, ?_, val.mono ext⟩
    rw [LinearMemory.readClosureCapture_of_byteFrame s.memory t.memory _ k, get]
    intro j hj
    simp only [closureCaptureAddress, captureSlotBytes_eq]
    apply bytes <;> omega
  case boxed =>
    obtain ⟨kind, code, width, u, v, bound, p, get, bits⟩ := obj
    refine ⟨kind, code, width, u, v, bound, p, ?_, bits⟩
    rw [LinearMemory.readUInt64_of_byteFrame s.memory t.memory, get]
    intro j hj
    have : headerBytes + 8 ≤ hdr.allocationBytes.toNat := by rw [bound]; exact align8_ge _
    apply bytes <;> omega
  case string =>
    obtain ⟨kind, mark, len, short, u, v, bound, fields⟩ := obj
    refine ⟨kind, mark, len, short, u, v, bound, ?_⟩
    intro i b h
    have lt := (List.getElem?_eq_some_iff.mp h).1
    rw [bytes _ (by omega) (by omega), fields i b h]
  case natural =>
    obtain ⟨kind, mark, bound, limbs⟩ := obj
    refine ⟨kind, mark, bound, ?_⟩
    rw [limbs_frame (m := s.memory), limbs]
    intro off lo hi
    simp only [Nat.zero_add] at hi
    apply bytes <;> omega
  case integer =>
    obtain ⟨kind, mark, sign, zero, pos, size, limbs⟩ := obj
    refine ⟨kind, mark, sign, zero, pos, size, ?_⟩
    have bound := align8_ge (headerBytes + naturalLimbBytes * hdr.aux1.toNat)
    rw [← size] at bound
    rw [limbs_frame (m := s.memory), limbs]
    intro off lo hi
    simp only [Nat.zero_add] at hi
    apply bytes <;> omega
  case byteArray data =>
    obtain ⟨kind, mark, len, cap, short, zero, bound, fields⟩ := obj
    refine ⟨kind, mark, len, cap, short, zero, bound, ?_⟩
    intro i b h
    have lt := (List.getElem?_eq_some_iff.mp h).1
    simp only [Array.length_toList] at lt
    have capacity : data.data.size ≤ hdr.aux2.toNat := by
      cases data
      exact cap
    rw [bytes _ (by omega) (by omega), fields i b h]
  case array =>
    obtain ⟨kind, mark, len, cap, zero, bound, fields⟩ := obj
    refine ⟨kind, mark, len, cap, zero, bound, ?_⟩
    intro i v h
    have lt := (Array.getElem?_eq_some_iff.mp h).1
    obtain ⟨w, get, val⟩ := fields i v h
    refine ⟨w, ?_, val.mono ext⟩
    rw [readWord32_of_bytes_eq (m₁ := s.memory), get]
    intro j hj
    have capBound := align8_ge (headerBytes + target.semanticSlotBytes * hdr.aux2.toNat)
    rw [← show hdr.allocationBytes.toNat = align8 _ from bound] at capBound
    simp only [target] at capBound ⊢
    apply bytes <;> omega

/-- A bytewise frame for one live object. The map may gain new addresses. -/
theorem CellRel.of_bytes_eq (rel : CellRel tables s m a c)
    (ext : m.Extends n) (cursor : s.heapCursor ≤ t.heapCursor)
    (size : s.memory.size ≤ t.memory.size)
    (frame : ∀ hdr, s.readLiveHeader a = .ok hdr →
      ∀ off, a.value ≤ off → off < a.value + hdr.allocationBytes.toNat →
        t.memory.readByte off = s.memory.readByte off) :
    CellRel tables t n a c := by
  obtain ⟨hdr, read, limit, rc, obj⟩ := rel
  have minimum := (MemoryState.PrefixExtension.readLiveHeader_facts s a hdr read).2.2.2.1
  have header := readLiveHeader_of_bytes_eq size read (fun off lo hi =>
    frame hdr read off lo (by omega))
  refine ⟨hdr, header, Nat.le_trans limit cursor, rc, ?_⟩
  exact obj.of_payload_eq (p := hdr.persistent) (count := hdr.refCount)
    rfl ext cursor read header rc (fun off lo hi => frame hdr read off (by omega) hi)

variable {h : Spec.Heap .bits32}

theorem HeapRel.fresh (rel : HeapRel tables h s m) : m h.size = none := by
  cases eq : m h.size with
  | none => rfl
  | some w => exact False.elim (Nat.lt_irrefl _ (rel.domainBound _ w eq))

/-- All allocation paths share this step. Each path supplies the concrete
cell it wrote, the old prefix of memory, and the new frontier. -/
theorem HeapRel.alloc (rel : HeapRel tables h s m)
    {obj : Spec.HeapObject .bits32} (frontier : t.FrontierInvariant)
    (growth : s.PrefixExtension t) (fresh : s.heapCursor ≤ a.value)
    (heap : a.classify = .heap)
    (cell : CellRel tables t (m.extend h.size a) a { object := obj }) :
    m.Extends (m.extend h.size a) ∧
    HeapRel tables (Spec.alloc h obj).1 t (m.extend h.size a) ∧
    SpecValueRel (m.extend h.size a) (.word32 a) (Spec.alloc h obj).2 := by
  have ext := m.extend_extends h.size a rel.fresh
  have old {l : Nat} {c : Spec.HeapCell .bits32}
      (ne : l ≠ h.size) (atCell : (h.push { object := obj })[l]? = some c) :
      h[l]? = some c := by
    have lt := (Array.getElem?_eq_some_iff.mp atCell).1
    rw [Array.size_push] at lt
    have bound : l < h.size := by omega
    rw [Array.getElem?_push_lt bound] at atCell
    rwa [Array.getElem?_eq_getElem bound]
  refine ⟨ext, ?_, SpecValueRel.heap h.size a (m.extend_self _ _) heap⟩
  refine {
    frontier := frontier
    cursorPos := Nat.lt_of_lt_of_le rel.cursorPos growth.cursor
    domainBound := ?_
    live := ?_
    disjoint := ?_ }
  · intro l w found
    simp only [Spec.alloc, Array.size_push]
    by_cases eq : l = h.size
    · rw [eq]
      exact Nat.lt_succ_self _
    rw [AddrMap.extend_other m a eq] at found
    exact Nat.lt_succ_of_lt (rel.domainBound l w found)
  · intro l c atCell live
    by_cases eq : l = h.size
    · subst l
      simp [Spec.alloc] at atCell
      subst c
      exact ⟨a, m.extend_self _ _, heap, cell⟩
    obtain ⟨w, map, class_, objRel⟩ := rel.live l c (old eq atCell) live
    refine ⟨w, ext _ _ map, class_, objRel.of_bytes_eq ext growth.cursor growth.memorySize ?_⟩
    intro hdr read off _ hi
    obtain ⟨hdr', read', bound, _⟩ := objRel
    rw [read] at read'
    cases read'
    exact growth.readByte off (Nat.lt_of_lt_of_le hi bound)
  · intro l₁ l₂ c₁ c₂ w₁ w₂ r₁ r₂ ne at₁ live₁ at₂ live₂ map₁ map₂ read₁ read₂
    have before {l c w r} (other : l ≠ h.size)
        (atCell : (h.push { object := obj })[l]? = some c) (live : c.live = true)
        (map : m.extend h.size a l = some w) (read : t.readLiveHeader w = .ok r) :
        h[l]? = some c ∧ m l = some w ∧ s.readLiveHeader w = .ok r ∧
        w.value + r.allocationBytes.toNat ≤ s.heapCursor := by
      rw [AddrMap.extend_other m a other] at map
      have prev := old other atCell
      obtain ⟨w', found, _, r', get, bound, _⟩ := rel.live l c prev live
      rw [map] at found
      cases found
      have minimum := (MemoryState.PrefixExtension.readLiveHeader_facts s w r' get).2.2.2.1
      have same := growth.readLiveHeader_eq_ok w r' (by omega) get
      rw [read] at same
      cases same
      exact ⟨prev, map, get, bound⟩
    by_cases eq₁ : l₁ = h.size
    · subst l₁
      obtain ⟨_, _, _, bound⟩ := before (Ne.symm ne) at₂ live₂ map₂ read₂
      simp only [AddrMap.extend_self, Option.some.injEq] at map₁
      subst w₁
      exact Or.inr (Nat.le_trans bound fresh)
    obtain ⟨pos₁, get₁, hdr₁, bound₁⟩ := before eq₁ at₁ live₁ map₁ read₁
    by_cases eq₂ : l₂ = h.size
    · subst l₂
      simp only [AddrMap.extend_self, Option.some.injEq] at map₂
      subst w₂
      exact Or.inl (Nat.le_trans bound₁ fresh)
    obtain ⟨pos₂, get₂, hdr₂, _⟩ := before eq₂ at₂ live₂ map₂ read₂
    exact rel.disjoint _ _ _ _ _ _ _ _ ne pos₁ live₁ pos₂ live₂ get₁ get₂ hdr₁ hdr₂

end Fir.Wasm.Concrete.SpecHeap
