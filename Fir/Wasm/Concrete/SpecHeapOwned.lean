module

public import Fir.Wasm.Concrete.SpecHeapFrame

/-!
# Ordered release inputs for a mixed heap

`Spec.releaseAt` releases the children in `HeapObject.fields` order. The
concrete decoder must see precisely those words, including erased slots.
-/

@[expose] public section

namespace Fir.Wasm.Concrete.SpecHeap

open Fir.LeanIR

variable {s : MemoryState} {m : AddrMap} {a : Word32} {hdr : Header}
  {c : Spec.HeapCell .bits32} {tables : ClosureTables}

/-- `stored` is what the source object keeps as `v`: the same value, or the erased
value for one that has no address. -/
def Stands (stored v : Spec.Value .bits32) : Prop := stored = v ∨ (stored = .erased ∧ v.loc? = none)

/-- `Stands` for two lists of the same length. -/
inductive StandsAll : List (Spec.Value .bits32) → List (Spec.Value .bits32) → Prop
  | nil : StandsAll [] []
  | cons {x v xs vs} : Stands x v → StandsAll xs vs → StandsAll (x :: xs) (v :: vs)

theorem StandsAll.length_eq {xs vs : List (Spec.Value .bits32)} (all : StandsAll xs vs) : xs.length = vs.length := by
  induction all with
  | nil => rfl
  | cons _ _ ih => simp [ih]

theorem StandsAll.get {xs vs : List (Spec.Value .bits32)} (all : StandsAll xs vs) {i : Nat}
    (hi : i < xs.length) (hv : i < vs.length) : Stands xs[i] vs[i] := by
  induction all generalizing i with
  | nil => simp at hi
  | cons one _ ih =>
    cases i with
    | zero => exact one
    | succ i => exact ih (by simpa using hi) (by simpa using hv)

theorem StandsAll.refl : ∀ xs : List (Spec.Value .bits32), StandsAll xs xs
  | [] => .nil
  | _ :: xs => .cons (.inl rfl) (StandsAll.refl xs)

/-- The value that the word of a slot represents. -/
theorem CaptureRel.stands {k : AbiKind} {w : Word32} {v : Spec.Value .bits32} (rel : CaptureRel m k w v) :
    ∃ x, SpecObjectRel m w x ∧ Stands x v := by
  rcases rel with word | ⟨_, rfl, plain⟩
  · exact ⟨v, word, .inl rfl⟩
  · exact ⟨.erased, .erased, .inr ⟨rfl, plain⟩⟩

/-- An operation that does nothing for a value without an address runs on the
stored values as on the fields. -/
theorem foldlM_stored {op : Spec.Heap .bits32 → Spec.Value .bits32 → Spec.Exec (Spec.Heap .bits32)}
    (idle : ∀ h h' v, v.loc? = none → op h v = .ok h' → op h .erased = .ok h') :
    ∀ {stored fields : List (Spec.Value .bits32)} {h h' : Spec.Heap .bits32}, StandsAll stored fields →
      fields.foldlM op h = .ok h' → stored.foldlM op h = .ok h'
  | _, _, _, _, .nil, run => run
  | _, _, h, h', .cons (x := x) (v := v) one rest, run => by
    rw [List.foldlM_cons] at run ⊢
    cases step : op h v with
    | error => rw [step] at run; cases run
    | ok mid =>
      rw [step] at run
      have same : op h x = .ok mid := by
        rcases one with rfl | ⟨rfl, none_⟩
        · exact step
        · exact idle h mid v none_ step
      rw [same]
      exact foldlM_stored idle rest run

theorem releaseAt_idle (depth : Nat) (h h' : Spec.Heap .bits32) (v : Spec.Value .bits32) (none_ : v.loc? = none)
    (step : Spec.releaseAt depth h v = .ok h') : Spec.releaseAt depth h .erased = .ok h' := by
  cases v with
  | scalar => simp [Spec.releaseAt] at step
  | erased => exact step
  | object o => cases o with
    | tagged => simpa [Spec.releaseAt] using step
    | heap => cases none_

theorem persistAt_idle (depth : Nat) (h h' : Spec.Heap .bits32) (v : Spec.Value .bits32) (none_ : v.loc? = none)
    (step : Spec.persistAt depth h v = .ok h') : Spec.persistAt depth h .erased = .ok h' := by
  cases v with
  | scalar => simpa [Spec.persistAt] using step
  | erased => exact step
  | object o => cases o with
    | tagged => simpa [Spec.persistAt] using step
    | heap => cases none_

theorem retains_idle (h h' : Spec.Heap .bits32) (v : Spec.Value .bits32) (none_ : v.loc? = none)
    (step : Spec.retains h v = .ok h') : Spec.retains h .erased = .ok h' := by
  cases v with
  | scalar => cases step
  | erased => exact step
  | object o => cases o with
    | tagged => exact step
    | heap => cases none_

/-- The shared-call retain pass and recursive release traverse these same
words in capture order. Erased slots carry zero. -/
theorem closure_words {kinds : List AbiKind} {xs : List (Spec.Value .bits32)}
    {start : Nat} (len : kinds.length = xs.length)
    (fields : ∀ (i : Nat) k v, kinds[i]? = some k → xs[i]? = some v →
      k.isObjectField = true ∧
      ∃ w, s.memory.readClosureCapture (closureCaptureAddress a.value (start + i)) k =
        .ok (.word32 w) ∧ CaptureRel m k w v) :
    ∃ words stored, readClosureOwnedReferences s a start kinds = .ok words ∧
      words.length = xs.length ∧
      (∀ (i : Nat) w v, words[i]? = some w → stored[i]? = some v → SpecObjectRel m w v) ∧
      StandsAll stored xs := by
  induction kinds generalizing xs start with
  | nil =>
    cases xs with
    | nil => exact ⟨[], [], rfl, rfl, by simp, .nil⟩
    | cons => simp at len
  | cons k rest ih =>
    cases xs with
    | nil => simp at len
    | cons x xs =>
      obtain ⟨owned, w, read, rel⟩ := fields 0 k x rfl rfl
      rw [Nat.add_zero] at read
      obtain ⟨ws, stored, get, size, related, stands⟩ := ih (xs := xs) (start := start + 1)
        (by simpa using len) (by
          intro i kind val hk hv
          rw [show start + 1 + i = start + (i + 1) by omega]
          exact fields (i + 1) kind val hk hv)
      obtain ⟨y, word, one⟩ := rel.stands
      refine ⟨w :: ws, y :: stored, ?_, by simp [size], ?_, .cons one stands⟩
      · rw [readClosureOwnedReferences]
        simp only [owned, ↓reduceIte, read, liftMemory, bind, Except.bind, get]
        rfl
      · intro i word val hw hv
        cases i with
        | zero =>
          simp at hw hv
          subst word val
          exact word
        | succ i => exact related i word val hw hv

/-- Each word of a successful scan is the word of its slot. -/
theorem closure_word_read {kinds : List AbiKind} {start : Nat} {words : List Word32}
    (owned : ∀ k ∈ kinds, k.isObjectField = true) (ok : readClosureOwnedReferences s a start kinds = .ok words)
    {i : Nat} {k : AbiKind} {w : Word32} (atKind : kinds[i]? = some k) (atWord : words[i]? = some w) :
    s.memory.readClosureCapture (closureCaptureAddress a.value (start + i)) k = .ok (.word32 w) := by
  induction kinds generalizing start words i with
  | nil => cases atKind
  | cons kind rest ih =>
    rw [readClosureOwnedReferences] at ok
    simp only [owned kind (by simp), ↓reduceIte, bind, Except.bind] at ok
    cases read : s.memory.readClosureCapture (closureCaptureAddress a.value start) kind with
    | error => simp [read, liftMemory] at ok
    | ok lane =>
      simp only [read, liftMemory] at ok
      cases lane with
      | word32 word =>
        dsimp only at ok
        cases more : readClosureOwnedReferences s a (start + 1) rest with
        | error => simp [more] at ok
        | ok tail =>
          simp only [more, pure, Except.pure, Except.ok.injEq] at ok
          subst words
          cases i with
          | zero => cases atKind; cases atWord; exact read
          | succ i =>
            rw [show start + (i + 1) = start + 1 + i by omega]
            exact ih (fun k mem => owned k (by simp [mem])) more atKind atWord
      | _ => cases ok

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
    ∃ words stored, readOwnedReferences s a hdr tables.descriptors = .ok words ∧
      words.length = c.object.fields.size ∧
      (∀ (i : Nat) w v, words[i]? = some w → stored[i]? = some v → SpecObjectRel m w v) ∧
      StandsAll stored c.object.fields.toList ∧
      (stored = c.object.fields.toList ∨ ∃ f arity xs, c.object = .closure f arity xs) := by
  cases e : c.object <;> simp only [ObjectRel, e, Spec.HeapObject.fields] at obj ⊢
  case ctor val =>
    obtain ⟨r, get, kind, _, _, _, len, _⟩ := obj.header
    rw [read] at get
    cases get
    rw [readOwnedReferences, kind, len]
    obtain ⟨words, get, count, each⟩ := specObjectFields_ofFnM val.objectFields (fun i => readObjectField s a i.val)
      (fun i => obj.objectFields i.val _ (Array.getElem?_eq_getElem i.isLt))
    exact ⟨words, _, get, count, fun i w v hw hv => each i w v hw (by simpa using hv), .refl _, .inl rfl⟩
  case closure f arity xs =>
    obtain ⟨kind, _, _, len, _, kinds, desc, _, size, fields⟩ := obj
    obtain ⟨words, stored, get, count, each, stands⟩ :=
      closure_words (s := s) (m := m) (a := a) (start := 0) (kinds := kinds.toList)
        (xs := xs.toList) (by simpa using size) (by
          intro i k v hk hv
          simpa only [Nat.zero_add] using fields i k v (by simpa using hk) (by simpa using hv))
    refine ⟨words, stored, ?_, by simpa using count, each, stands, .inr ⟨_, _, _, rfl⟩⟩
    rw [readOwnedReferences, kind]
    simp [desc, len, size, get]
  case array =>
    obtain ⟨kind, mark, len, cap, zero, bound, fields⟩ := obj
    rw [readOwnedReferences, kind]
    simp only [mark, beq_self_eq_true, ↓reduceIte]
    obtain ⟨words, get, count, each⟩ := array_words kind mark len cap zero bound fields
    exact ⟨words, _, get, count, fun i w v hw hv => each i w v hw (by simpa using hv), .refl _, .inl rfl⟩
  all_goals
    refine ⟨[], [], ?_, rfl, by simp, .nil, .inl rfl⟩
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
