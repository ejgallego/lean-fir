module

public import Fir.Wasm.Concrete.SpecHeapPersist
public import Fir.LeanIR.Spec.Proofs.Forest

@[expose] public section

set_option autoImplicit false

/-!
# The steps of marking a value permanent

`Marks` records a run of the marking function step by step, with the word of
each child as it is read after the earlier children were marked. It has no
fuel. Every marking in the source has such a record, for the memory that
`markPersistent` computes.
-/

namespace Fir.Wasm.Concrete.SpecHeap

open Fir.LeanIR

variable {tables : ClosureTables} {s t : MemoryState} {m : AddrMap}
  {a : Word32} {h h' : Spec.Heap .bits32} {l : Spec.Location} {c : Spec.HeapCell .bits32}
  {v : Spec.Value .bits32} {hdr : Header}

/-- Where the `n` children of an object are, relative to its address. -/
inductive ChildSlots (tables : ClosureTables) (hdr : Header) : Nat → (Nat → Nat) → Prop where
  | words : hdr.kind = .constructor ∨ (hdr.kind = .opaque ∧ hdr.aux0 = residentArrayMarker) →
      ChildSlots tables hdr hdr.aux1.toNat fun i => headerBytes + target.semanticSlotBytes * i
  | captures (kinds : Array AbiKind) : hdr.kind = .closure → tables.descriptors.lookup? hdr.aux3 = some kinds →
      hdr.aux2.toNat = kinds.size → (∀ k ∈ kinds, k.isObjectField = true) →
      ChildSlots tables hdr kinds.size fun i => headerBytes + captureSlotBytes * i
  | leaf (at_ : Nat → Nat) : hdr.kind ≠ .constructor → hdr.kind ≠ .closure → hdr.kind ≠ .opaque →
      ChildSlots tables hdr 0 at_

/-- Marking the word `a` takes the memory `s` to `t`. -/
inductive Marks (tables : ClosureTables) : MemoryState → Word32 → MemoryState → Prop where
  | skip {s : MemoryState} {a : Word32} : a.classify = .immediate ∨ a.classify = .sentinel → Marks tables s a s
  | done {s : MemoryState} {a : Word32} (hdr : Header) : s.readLiveHeader a = .ok hdr → heapBase ≤ a.value →
      hdr.ExactWords s.memory a → hdr.persistent = true → Marks tables s a s
  | mark {s : MemoryState} {a : Word32} (hdr : Header) (n : Nat) (at_ : Nat → Nat) (u : Nat → MemoryState)
      (w : Nat → Word32) : s.readLiveHeader a = .ok hdr → heapBase ≤ a.value →
      hdr.ExactWords s.memory a → hdr.persistent = false →
      writeLiveHeader s a { hdr with persistent := true, refCount := 0 } = .ok (u 0) →
      ChildSlots tables hdr n at_ →
      (∀ i, i < n → (u i).memory.readWord32 (a.value + at_ i) = .ok (w i)) →
      (∀ i, i < n → Marks tables (u i) (w i) (u (i + 1))) → Marks tables s a (u n)

theorem SpecObjectRel.unique {w w' : Word32} (x : SpecObjectRel m w v) (y : SpecObjectRel m w' v) : w = w' := by
  cases x with
  | heap l a map _ => cases y with | heap _ _ map' _ => exact Option.some.inj (map.symm.trans map')
  | tagged => cases y; rfl
  | erased => cases y; rfl

private theorem mark_idle {w : Word32} {d : ClosureDescriptorTable} (fuel : Nat) (s : MemoryState) (rel : SpecObjectRel m w v)
    (none_ : v.loc? = none) : markPersistentFuel fuel s w d = .ok s := by
  cases rel with
  | erased => cases fuel <;> (rw [markPersistentFuel, Word32.classify_zero]; rfl)
  | tagged => cases fuel <;> (rw [markPersistentFuel, classify_encodeImmediate_bits32]; rfl)
  | heap => cases none_

theorem Stands.loc {x v : Spec.Value .bits32} (stands : Stands x v) (none_ : v.loc? = none) : x.loc? = none := by
  rcases stands with rfl | ⟨rfl, _⟩
  · exact none_
  · rfl

/-- Two words for the same field are marked in the same way. -/
private theorem mark_same {w w' : Word32} {x x' : Spec.Value .bits32} {d : ClosureDescriptorTable} (fuel : Nat)
    (s : MemoryState) (rel : SpecObjectRel m w x) (stands : Stands x v) (rel' : SpecObjectRel m w' x')
    (stands' : Stands x' v) : markPersistentFuel fuel s w d = markPersistentFuel fuel s w' d := by
  by_cases none_ : v.loc? = none
  · rw [mark_idle fuel s rel (stands.loc none_), mark_idle fuel s rel' (stands'.loc none_)]
  · have same : x = v := stands.resolve_right fun no => none_ no.2
    have same' : x' = v := stands'.resolve_right fun no => none_ no.2
    subst x x'
    rw [SpecObjectRel.unique rel rel']

/-- Offset of a child, by kind of object. -/
def childAt : Spec.HeapObject .bits32 → Nat → Nat
  | .closure .., i => headerBytes + captureSlotBytes * i
  | _, i => headerBytes + target.semanticSlotBytes * i

theorem ObjectRel.child (obj : ObjectRel tables s m a hdr c) {i : Nat} (field : c.object.fields[i]? = some v) :
    ∃ w x, s.memory.readWord32 (a.value + childAt c.object i) = .ok w ∧ SpecObjectRel m w x ∧ Stands x v := by
  cases e : c.object <;> simp only [ObjectRel, e, Spec.HeapObject.fields, childAt] at obj field ⊢
  case ctor val =>
    obtain ⟨w, read, val⟩ := obj.objectFields i v field
    refine ⟨w, v, ?_, val, .inl rfl⟩
    unfold readObjectField at read
    simp only [bind, Except.bind] at read
    split at read
    · cases read
    · split at read
      · rw [← Nat.add_assoc]
        unfold liftMemory at read
        split at read
        · next ok => cases read; exact ok
        · cases read
      · cases read
  case closure f arity xs =>
    obtain ⟨_, _, _, _, _, kinds, _, _, size, fields⟩ := obj
    have lt : i < kinds.size := by rw [size]; exact (Array.getElem?_eq_some_iff.mp field).1
    obtain ⟨isObject, w, read, val⟩ := fields i _ v (Array.getElem?_eq_getElem lt) field
    obtain ⟨x, word, stands⟩ := val.stands
    refine ⟨w, x, ?_, word, stands⟩
    unfold LinearMemory.readClosureCapture closureCaptureAddress at read
    rw [← Nat.add_assoc]
    generalize kinds[i] = k at isObject read
    cases k <;> simp only [AbiKind.isObjectField, Bool.false_eq_true] at isObject <;>
      simp only [AbiKind.valueType, bind, Except.bind] at read
    all_goals
      split at read
      · cases read
      · split at read
        · cases read
        · split at read
          · cases read; assumption
          · cases read
  case array xs =>
    obtain ⟨_, _, _, _, _, _, words⟩ := obj
    obtain ⟨w, read, val⟩ := words i v field
    exact ⟨w, v, by rw [← Nat.add_assoc]; exact read, val, .inl rfl⟩
  all_goals simp at field

theorem ObjectRel.childSlots (obj : ObjectRel tables s m a hdr c) (read : s.readLiveHeader a = .ok hdr) :
    ∃ at_, ChildSlots tables hdr c.object.fields.size at_ ∧ ∀ i, i < c.object.fields.size →
      at_ i = childAt c.object i := by
  cases e : c.object <;> simp only [ObjectRel, e, Spec.HeapObject.fields, childAt] at obj ⊢
  case ctor val =>
    obtain ⟨r, get, kind, _, _, _, len, _⟩ := obj.header
    rw [read] at get
    cases get
    exact ⟨_, len ▸ .words (.inl kind), fun _ _ => rfl⟩
  case closure f arity xs =>
    obtain ⟨kind, _, _, len, _, kinds, desc, _, size, fields⟩ := obj
    refine ⟨_, size ▸ .captures kinds kind desc (len.trans size.symm) fun k mem => ?_, fun _ _ => rfl⟩
    obtain ⟨i, lt, rfl⟩ := Array.mem_iff_getElem.mp mem
    exact (fields i _ _ (Array.getElem?_eq_getElem lt) (Array.getElem?_eq_getElem (size ▸ lt))).1
  case array xs =>
    obtain ⟨kind, mark, len, _⟩ := obj
    exact ⟨_, len ▸ .words (.inr ⟨kind, mark⟩), fun _ _ => rfl⟩
  all_goals
    refine ⟨fun _ => 0, .leaf _ ?_ ?_ ?_, fun _ lt => absurd lt (Nat.not_lt_zero _)⟩ <;>
      (rw [obj.1]; exact fun no => by cases no)

/-- `n` steps, each from the state that the step before it left. -/
theorem chain {S W : Type} [Inhabited W] {Inv : Nat → S → Prop} {Step : Nat → S → W → S → Prop} {x : S}
    (n : Nat) (start : Inv 0 x) (next : ∀ i, i < n → ∀ x, Inv i x → ∃ w y, Step i x w y ∧ Inv (i + 1) y) :
    ∃ (u : Nat → S) (w : Nat → W), u 0 = x ∧ (∀ i, i < n → Step i (u i) (w i) (u (i + 1))) ∧ Inv n (u n) := by
  induction n with
  | zero => exact ⟨fun _ => x, fun _ => default, rfl, fun _ lt => absurd lt (Nat.not_lt_zero _), start⟩
  | succ n ih =>
    obtain ⟨u, w, zero, steps, inv⟩ := ih fun i lt => next i (Nat.lt_succ_of_lt lt)
    obtain ⟨b, y, step, inv'⟩ := next n (Nat.lt_succ_self n) _ inv
    refine ⟨fun i => if i ≤ n then u i else y, fun i => if i < n then w i else b, by simp [zero], ?_, by
      show Inv (n + 1) (if n + 1 ≤ n then _ else y)
      rw [ite_eq_right (by omega)]; exact inv'⟩
    intro i lt
    by_cases last : i = n
    · subst last
      show Step i (if i ≤ i then _ else _) (if i < i then _ else _) (if i + 1 ≤ i then _ else _)
      rw [ite_eq_left (Nat.le_refl i), ite_eq_right (Nat.lt_irrefl i), ite_eq_right (by omega)]
      exact step
    · have small : i < n := by omega
      have h1 : i ≤ n := by omega
      have h2 : i + 1 ≤ n := by omega
      simpa [small, h1, h2] using steps i small

/-- A marking in the source has a record on the related memory, which ends in
the memory that the runtime model computes. -/
theorem HeapRel.marks (depth : Nat) {fuel : Nat} (rel : HeapRel tables h s m) (canonical : CanonicalHeaders h s m)
    (val : SpecObjectRel m a v) (enough : unmarked h ≤ fuel) (step : Spec.persistAt depth h v = .ok h') :
    ∃ t, markPersistentFuel fuel s a tables.descriptors = .ok t ∧ Marks tables s a t ∧
      t.heapCursor = s.heapCursor ∧ unmarked h' ≤ unmarked h ∧ HeapRel tables h' t m ∧
      CanonicalHeaders h' t m := by
  induction depth generalizing h h' s a v fuel with
  | zero =>
    cases val with
    | erased =>
      cases step
      refine ⟨s, ?_, .skip (.inr Word32.classify_zero), rfl, Nat.le_refl _, rel, canonical⟩
      cases fuel <;> (rw [markPersistentFuel, Word32.classify_zero]; rfl)
    | tagged p b =>
      cases step
      refine ⟨s, ?_, .skip (.inl (classify_encodeImmediate_bits32 ..)), rfl, Nat.le_refl _, rel, canonical⟩
      cases fuel <;> (rw [markPersistentFuel, classify_encodeImmediate_bits32]; rfl)
    | heap => cases step
  | succ depth ih =>
    cases val with
    | erased =>
      cases step
      refine ⟨s, ?_, .skip (.inr Word32.classify_zero), rfl, Nat.le_refl _, rel, canonical⟩
      cases fuel <;> (rw [markPersistentFuel, Word32.classify_zero]; rfl)
    | tagged p b =>
      cases step
      refine ⟨s, ?_, .skip (.inl (classify_encodeImmediate_bits32 ..)), rfl, Nat.le_refl _, rel, canonical⟩
      cases fuel <;> (rw [markPersistentFuel, classify_encodeImmediate_bits32]; rfl)
    | heap loc word map heap =>
      rw [Spec.persistAt] at step
      cases live : Spec.live h loc with
      | error => simp [live, bind, Except.bind] at step
      | ok cell =>
        obtain ⟨atCell, alive⟩ := spec_live_iff.mp live
        obtain ⟨head, read, _, ⟨pers, frozen, rc⟩, obj⟩ := rel.at_live atCell alive map
        obtain ⟨base, exact_, _⟩ := canonical.header loc cell a head atCell alive map read
        simp only [live, bind, Except.bind] at step
        by_cases keep : cell.persistent
        · simp only [keep, ↓reduceIte, pure, Except.pure, Except.ok.injEq] at step
          subst h'
          refine ⟨s, ?_, .done head read base exact_ (pers.trans keep), rfl, Nat.le_refl _, rel, canonical⟩
          cases fuel <;> (rw [markPersistentFuel, heap]; simp [read, pers, keep]; rfl)
        have counted : cell.persistent = false := Bool.eq_false_iff.mpr keep
        have less := unmarked_mark atCell alive counted
        cases fuel with
        | zero => omega
        | succ fuel =>
          simp only [counted, Bool.false_eq_true, ↓reduceIte, ← Array.foldlM_toList] at step
          obtain ⟨words, stored, owned, len, children, stands, _⟩ := obj.owned read
          obtain ⟨slot, slots, slotEq⟩ := obj.childSlots read
          obtain ⟨mid, marked, cursor, next, canonical'⟩ := rel.update_with CanonicalFrom.stable canonical
            atCell alive map read (next := { cell with persistent := true, rc := 0, frozen := false })
            (new := { head with persistent := true, refCount := 0 })
            (fun _ => ⟨rfl, rfl, rfl, by simp [Header.isFrozen], .inl ⟨rfl, rfl, rfl⟩⟩) (fun _ _ => rfl)
          have inside : loc < h.size := (Array.getElem?_eq_some_iff.mp atCell).1
          have here : (h.setIfInBounds loc { cell with persistent := true, rc := 0, frozen := false })[loc]? =
              some { cell with persistent := true, rc := 0, frozen := false } := by simp [inside]
          let visit := fun state child => markPersistentFuel fuel state child tables.descriptors
          obtain ⟨u, w, zero, steps, last⟩ := @chain MemoryState Word32 ⟨Word32.zero⟩
            (fun i u => ∃ g, (cell.object.fields.toList.drop i).foldlM (Spec.persistAt depth) g = .ok h' ∧
              unmarked g ≤ unmarked (h.setIfInBounds loc { cell with persistent := true, rc := 0, frozen := false }) ∧
              HeapRel tables g u m ∧ CanonicalHeaders g u m ∧ u.heapCursor = s.heapCursor ∧
              (∃ d, g[loc]? = some d ∧ d.live = true ∧ d.persistent = true ∧ d.object = cell.object) ∧
              words.foldlM (init := mid) visit = (words.drop i).foldlM (init := u) visit)
            (fun i u w u' => u.memory.readWord32 (a.value + slot i) = .ok w ∧ Marks tables u w u')
            mid cell.object.fields.size
            ⟨_, step, Nat.le_refl _, next, canonical', cursor, ⟨_, here, alive, rfl, rfl⟩, rfl⟩
            (by
              rintro i lt x ⟨g, run, count, relG, canonG, cursorG, ⟨d, atD, liveD, persD, same⟩, fold⟩
              have field : cell.object.fields[i]? = some cell.object.fields[i] := Array.getElem?_eq_getElem lt
              have ltList : i < cell.object.fields.toList.length := by simpa using lt
              have ltWords : i < words.length := by omega
              rw [List.drop_eq_getElem_cons ltList, List.foldlM_cons] at run
              obtain ⟨_, _, _, _, objD⟩ := relG.at_live atD liveD map
              obtain ⟨w, x', readW, valW, standsW⟩ := objD.child (i := i) (v := cell.object.fields[i]) (by rw [same]; exact field)
              have ltStored : i < stored.length := by
                rw [stands.length_eq]; exact ltList
              have wordEq : markPersistentFuel fuel x words[i] tables.descriptors =
                  markPersistentFuel fuel x w tables.descriptors :=
                mark_same fuel x (children i _ _ (List.getElem?_eq_getElem ltWords)
                  (List.getElem?_eq_getElem ltStored))
                  (stands.get ltStored ltList) valW standsW
              cases one : Spec.persistAt depth g cell.object.fields[i] with
              | error => simp [one, bind, Except.bind] at run
              | ok g1 =>
                simp only [Array.getElem_toList, one, bind, Except.bind] at run
                obtain ⟨y, okY, marks, cursorY, countY, relY, canonY⟩ := ih (fuel := fuel) relG canonG valW (by omega)
                  (standsW.elim (fun same => by rw [same]; exact one) fun ⟨same, none_⟩ => by
                    rw [same]; exact persistAt_idle depth _ _ _ none_ one)
                obtain ⟨d', atD', liveD', persD'⟩ := (Spec.Marked.persist_at one).1.perm loc ⟨d, atD, liveD, persD⟩
                obtain ⟨d2, atD2, _, objEq, _⟩ := (Spec.Marked.persist_at one).1.back loc d' atD' liveD'
                cases atD.symm.trans atD2
                refine ⟨w, y, ⟨?_, marks⟩, g1, run, by omega, relY, canonY, cursorY.trans cursorG,
                  ⟨d', atD', liveD', persD', objEq.trans same⟩, ?_⟩
                · rw [slotEq i lt, ← same]; exact readW
                · rw [fold, List.drop_eq_getElem_cons ltWords, List.foldlM_cons]
                  show (markPersistentFuel fuel x words[i] tables.descriptors >>= _) = _
                  rw [wordEq, okY]
                  rfl)
          obtain ⟨g, run, count, relG, canonG, cursorG, _, fold⟩ := last
          rw [List.drop_eq_nil_of_le (by simp)] at run
          cases run
          rw [List.drop_eq_nil_of_le (by omega)] at fold
          refine ⟨_, ?_, .mark head _ slot u w read base exact_ (pers.trans counted) (by rw [zero]; exact marked)
            slots (fun i lt => (steps i lt).1) (fun i lt => (steps i lt).2), cursorG, by omega, relG, canonG⟩
          rw [markPersistentFuel, heap]
          simp only [read, pers, counted, Bool.false_eq_true, ↓reduceIte, owned, marked, bind, Except.bind]
          exact fold

/-- `Spec.persistAt` as used for constants: the runtime model marks the value,
and `Marks` describes its steps. -/
theorem HeapRel.persist_marks (rel : HeapRel tables h s m) (canonical : CanonicalHeaders h s m)
    (val : SpecObjectRel m a v) (step : Spec.persistAt h.size h v = .ok h') :
    ∃ t, markPersistent s a tables.descriptors = .ok t ∧ Marks tables s a t ∧ t.heapCursor = s.heapCursor ∧
      HeapRel tables h' t m ∧ CanonicalHeaders h' t m := by
  have enough : unmarked h ≤ s.heapCursor / headerBytes + 1 :=
    Nat.le_trans unmarked_le (Nat.le_trans rel.liveCount_le_fuel (Nat.le_succ _))
  obtain ⟨t, ok, marks, cursor, _, next, canonical'⟩ := rel.marks h.size canonical val enough step
  exact ⟨t, ok, marks, cursor, next, canonical'⟩

end Fir.Wasm.Concrete.SpecHeap
