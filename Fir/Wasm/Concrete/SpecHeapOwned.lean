import Fir.Wasm.Concrete.SpecHeapFrame

/-!
# Ordered release inputs for a mixed heap

`Spec.releaseAt` releases the children in `HeapObject.fields` order. The
concrete decoder must see precisely those words, including erased slots.
-/

namespace Fir.Wasm.Concrete.SpecHeap

open Fir.LeanIR

variable {s : MemoryState} {m : AddrMap} {a : Word32} {hdr : Header}
  {c : Spec.HeapCell .bits32} {tables : ClosureTables}

/-- The shared-call retain pass and recursive release traverse these same
words in capture order. Erased slots carry zero. -/
theorem closure_words {kinds : List AbiKind} {xs : List (Spec.Value .bits32)}
    {start : Nat} (len : kinds.length = xs.length)
    (fields : ∀ (i : Nat) k v, kinds[i]? = some k → xs[i]? = some v →
      k.isObjectField = true ∧
      ∃ w, s.memory.readClosureCapture (closureCaptureAddress a.value (start + i)) k =
        .ok (.word32 w) ∧ SpecObjectRel m w v) :
    ∃ words, readClosureOwnedReferences s a start kinds = .ok words ∧
      words.length = xs.length ∧
      ∀ (i : Nat) w v, words[i]? = some w → xs[i]? = some v → SpecObjectRel m w v := by
  induction kinds generalizing xs start with
  | nil =>
    cases xs with
    | nil => exact ⟨[], rfl, rfl, by simp⟩
    | cons => simp at len
  | cons k rest ih =>
    cases xs with
    | nil => simp at len
    | cons x xs =>
      obtain ⟨owned, w, read, rel⟩ := fields 0 k x rfl rfl
      rw [Nat.add_zero] at read
      obtain ⟨ws, get, size, related⟩ := ih (xs := xs) (start := start + 1)
        (by simpa using len) (by
          intro i kind val hk hv
          rw [show start + 1 + i = start + (i + 1) by omega]
          exact fields (i + 1) kind val hk hv)
      refine ⟨w :: ws, ?_, by simp [size], ?_⟩
      · rw [readClosureOwnedReferences]
        simp only [owned, ↓reduceIte, read, liftMemory, bind, Except.bind, get]
        rfl
      · intro i word val hw hv
        cases i with
        | zero =>
          simp at hw hv
          subst word val
          exact rel
        | succ i => exact related i word val hw hv

private theorem array_words {xs : Array (Spec.Value .bits32)}
    (kind : hdr.kind = .opaque) (mark : hdr.aux0 = residentArrayMarker)
    (len : hdr.aux1.toNat = xs.size) (cap : xs.size ≤ hdr.aux2.toNat)
    (zero : hdr.aux3 = 0)
    (bound : hdr.allocationBytes.toNat = residentArrayAllocationBytes hdr.aux2.toNat)
    (fields : WordsRel s m (a.value + headerBytes) target.semanticSlotBytes xs) :
    ∃ words, readResidentArrayOwnedReferences s a hdr = .ok words ∧
      words.length = xs.size ∧
      ∀ (i : Nat) w v, words[i]? = some w → xs[i]? = some v → SpecObjectRel m w v := by
  unfold readResidentArrayOwnedReferences
  rw [kind, mark, len, bound, zero]
  simp only [beq_self_eq_true, cap, decide_true, bind, Except.bind]
  apply specObjectFields_ofFnM
  intro i
  obtain ⟨w, read, val⟩ := fields i.val xs[i] (Array.getElem?_eq_getElem i.isLt)
  exact ⟨w, by rw [read]; rfl, val⟩

/-- Read exactly the source's immediate children with the closure descriptor
table that supplied the corresponding allocation. -/
theorem ObjectRel.owned (obj : ObjectRel tables s m a hdr c)
    (read : s.readLiveHeader a = .ok hdr) :
    ∃ words, readOwnedReferences s a hdr tables.descriptors = .ok words ∧
      words.length = c.object.fields.size ∧
      ∀ (i : Nat) w v, words[i]? = some w → c.object.fields[i]? = some v → SpecObjectRel m w v := by
  cases e : c.object <;> simp only [ObjectRel, e, Spec.HeapObject.fields] at obj ⊢
  case ctor val =>
    obtain ⟨r, get, kind, _, _, _, len, _⟩ := obj.header
    rw [read] at get
    cases get
    rw [readOwnedReferences, kind, len]
    exact specObjectFields_ofFnM val.objectFields (fun i => readObjectField s a i.val)
      (fun i => obj.objectFields i.val _ (Array.getElem?_eq_getElem i.isLt))
  case closure f arity xs =>
    obtain ⟨kind, _, _, len, _, kinds, desc, size, fields⟩ := obj
    obtain ⟨words, get, count, each⟩ :=
      closure_words (s := s) (m := m) (a := a) (start := 0) (kinds := kinds.toList)
        (xs := xs.toList) (by simpa using size) (by
          intro i k v hk hv
          simpa only [Nat.zero_add] using fields i k v (by simpa using hk) (by simpa using hv))
    refine ⟨words, ?_, by simpa using count, ?_⟩
    · rw [readOwnedReferences, kind]
      simp [desc, len, size, get]
    · intro i w v hw hv
      exact each i w v hw (by simpa using hv)
  case array =>
    obtain ⟨kind, mark, len, cap, zero, bound, fields⟩ := obj
    rw [readOwnedReferences, kind]
    simp only [mark, beq_self_eq_true, ↓reduceIte]
    exact array_words kind mark len cap zero bound fields
  all_goals
    refine ⟨[], ?_, rfl, by simp⟩
    rw [readOwnedReferences, obj.1]

/-- No object in the source relation uses the historical tag marker. -/
theorem ObjectRel.not_promoted (obj : ObjectRel tables s m a hdr c)
    (read : s.readLiveHeader a = .ok hdr) : hdr.isPromotedTag = false := by
  cases e : c.object <;> simp only [ObjectRel, e] at obj
  case ctor =>
    obtain ⟨r, get, kind, _⟩ := obj.header
    rw [read] at get
    cases get
    exact header_not_promotedTag_of_constructor kind
  case natural =>
    unfold Header.isPromotedTag
    rw [obj.1, obj.2.1]
    cases hdr.persistent <;> rfl
  all_goals
    unfold Header.isPromotedTag
    rw [obj.1]
    rfl

variable {h : Spec.Heap .bits32} {l : Spec.Location}

theorem HeapRel.at_live (rel : HeapRel tables h s m) (atCell : h[l]? = some c)
    (live : c.live = true) (map : m l = some a) : CellRel tables s m a c := by
  obtain ⟨w, found, _, r⟩ := rel.live l c atCell live
  rw [map] at found
  cases found
  exact r

theorem HeapRel.isShared (rel : HeapRel tables h s m)
    (val : SpecValueRel m (.word32 a) (.object (.heap l))) (live : Spec.live h l = .ok c) :
    readIsShared s a = .ok (if (Spec.stickyRcPolicy .bits32).choose c then 0 else 1) := by
  cases val with
  | heap _ _ map _ =>
    obtain ⟨atCell, alive⟩ := spec_live_iff.mp live
    obtain ⟨_, read, _, rc, _⟩ := rel.at_live atCell alive map
    exact rc.readIsShared_eq read alive

/-- The byte budget for release bounds the length of every live path,
even when objects of different kinds refer to each other. -/
theorem HeapRel.liveCount_le_fuel (rel : HeapRel tables h s m) :
    liveCount h ≤ s.heapCursor / headerBytes := by
  apply (Nat.le_div_iff_mul_le (by decide : 0 < headerBytes)).mpr
  apply liveCount_bound_of_disjoint _ rel.disjoint
  intro l c atCell live
  obtain ⟨w, found, _, header, read, bound, _⟩ := rel.live l c atCell live
  exact ⟨w, header, found, read, bound⟩

end Fir.Wasm.Concrete.SpecHeap
