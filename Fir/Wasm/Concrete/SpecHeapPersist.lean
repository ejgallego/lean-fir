module

public import Fir.Wasm.Concrete.SpecHeapCanonical

@[expose] public section

set_option autoImplicit false

/-!
# Marking a value permanent

The source and the runtime both mark an object before they visit its children,
in the same order. The runtime's fuel suffices because every nested call has
one unmarked object less to deal with.
-/

namespace Fir.Wasm.Concrete.SpecHeap

open Fir.LeanIR

variable {tables : ClosureTables} {s : MemoryState} {m : AddrMap}
  {a : Word32} {h h' : Spec.Heap .bits32} {l : Spec.Location} {c : Spec.HeapCell .bits32}
  {v : Spec.Value .bits32} {I : Spec.Heap .bits32 → MemoryState → Prop}

/-- Live objects that are not permanent yet, seen as the only live ones. -/
private def pendingCell (c : Spec.HeapCell .bits32) : Spec.HeapCell .bits32 :=
  { c with live := c.live && !c.persistent, persistent := false, frozen := false, rc := 0 }

@[no_expose] def unmarked (h : Spec.Heap .bits32) : Nat := liveCount (h.map pendingCell)

theorem unmarked_le : unmarked h ≤ liveCount h := by
  unfold unmarked liveCount
  rw [Array.size_map]
  apply List.countP_mono_left
  intro i _ pending
  rw [Array.getElem?_map] at pending
  cases at_ : h[i]? with
  | none => simp [at_] at pending
  | some c =>
    simp only [at_, Option.map_some, pendingCell, Bool.and_eq_true] at pending
    exact pending.1

theorem unmarked_mark (atCell : h[l]? = some c) (live : c.live = true) (counted : c.persistent = false) :
    unmarked (h.setIfInBounds l { c with persistent := true, rc := 0, frozen := false }) + 1 = unmarked h := by
  have view : (h.map pendingCell)[l]? = some (pendingCell c) := by simp [atCell]
  rw [unmarked, unmarked, ← liveCount_markDead view (by simp [pendingCell, live, counted]),
    Array.map_setIfInBounds]
  simp [pendingCell]

/-- A property of related heaps that survives the marking of one live object. -/
def MarkStable (tables : ClosureTables) (m : AddrMap) (I : Spec.Heap .bits32 → MemoryState → Prop) : Prop :=
  ∀ {h s l c a hdr t}, HeapRel tables h s m → h[l]? = some c → c.live = true → c.persistent = false → m l = some a →
    s.readLiveHeader a = .ok hdr → writeLiveHeader s a { hdr with persistent := true, refCount := 0 } = .ok t →
    I h s → I (h.setIfInBounds l { c with persistent := true, rc := 0, frozen := false }) t

theorem CountStable.marks (stable : CountStable tables m I) : MarkStable tables m I :=
  fun rel atCell alive _ map read ok inv => stable rel atCell alive map read
    (fun _ => ⟨rfl, rfl, rfl, by simp [Header.isFrozen], .inl ⟨rfl, rfl, rfl⟩⟩) (fun _ _ => rfl) ok inv

private theorem mark_at (depth : Nat) {fuel : Nat} (stable : MarkStable tables m I)
    (rel : HeapRel tables h s m) (inv : I h s) (val : SpecObjectRel m a v)
    (enough : unmarked h ≤ fuel) (step : Spec.persistAt depth h v = .ok h') :
    ∃ t, markPersistentFuel fuel s a tables.descriptors = .ok t ∧ t.heapCursor = s.heapCursor ∧
      unmarked h' ≤ unmarked h ∧ HeapRel tables h' t m ∧ I h' t := by
  induction depth generalizing h h' s a v fuel with
  | zero =>
    cases val with
    | erased =>
      cases step
      refine ⟨s, ?_, rfl, Nat.le_refl _, rel, inv⟩
      cases fuel <;> (rw [markPersistentFuel, Word32.classify_zero]; rfl)
    | tagged p b =>
      cases step
      refine ⟨s, ?_, rfl, Nat.le_refl _, rel, inv⟩
      cases fuel <;> (rw [markPersistentFuel, classify_encodeImmediate_bits32]; rfl)
    | heap => cases step
  | succ depth ih =>
    cases val with
    | erased =>
      cases step
      refine ⟨s, ?_, rfl, Nat.le_refl _, rel, inv⟩
      cases fuel <;> (rw [markPersistentFuel, Word32.classify_zero]; rfl)
    | tagged p b =>
      cases step
      refine ⟨s, ?_, rfl, Nat.le_refl _, rel, inv⟩
      cases fuel <;> (rw [markPersistentFuel, classify_encodeImmediate_bits32]; rfl)
    | heap loc word map heap =>
      rw [Spec.persistAt] at step
      cases live : Spec.live h loc with
      | error => simp [live, bind, Except.bind] at step
      | ok cell =>
        obtain ⟨atCell, alive⟩ := spec_live_iff.mp live
        obtain ⟨head, read, _, ⟨pers, frozen, rc⟩, obj⟩ := rel.at_live atCell alive map
        simp only [live, bind, Except.bind] at step
        by_cases keep : cell.persistent
        · simp only [keep, ↓reduceIte, pure, Except.pure, Except.ok.injEq] at step
          subst h'
          refine ⟨s, ?_, rfl, Nat.le_refl _, rel, inv⟩
          cases fuel <;> (rw [markPersistentFuel, heap]; simp [read, pers, keep]; rfl)
        have counted : cell.persistent = false := Bool.eq_false_iff.mpr keep
        have less := unmarked_mark atCell alive counted
        cases fuel with
        | zero => omega
        | succ fuel =>
          simp only [counted, Bool.false_eq_true, ↓reduceIte, ← Array.foldlM_toList] at step
          obtain ⟨words, stored, owned, len, children, stands, _⟩ := obj.owned read
          obtain ⟨mid, marked, cursor, next⟩ := rel.update_header atCell alive map read
            (next := { cell with persistent := true, rc := 0, frozen := false })
            (new := { head with persistent := true, refCount := 0 })
            (fun _ => ⟨rfl, rfl, rfl, by simp [Header.isFrozen], .inl ⟨rfl, rfl, rfl⟩⟩)
          have inv' := stable rel atCell alive counted map read marked inv
          have visit : ∀ (words : List Word32) (xs : List (Spec.Value .bits32)) (g g' : Spec.Heap .bits32)
              (u : MemoryState), words.length = xs.length →
              (∀ (i : Nat) w x, words[i]? = some w → xs[i]? = some x → SpecObjectRel m w x) →
              HeapRel tables g u m → I g u → unmarked g ≤ fuel →
              xs.foldlM (Spec.persistAt depth) g = .ok g' →
              ∃ t, words.foldlM (init := u) (fun state child =>
                  markPersistentFuel fuel state child tables.descriptors) = .ok t ∧
                t.heapCursor = u.heapCursor ∧ unmarked g' ≤ unmarked g ∧ HeapRel tables g' t m ∧ I g' t := by
            intro words
            induction words with
            | nil =>
              intro xs g g' u len _ rel inv _ run
              cases xs with
              | nil => cases run; exact ⟨u, rfl, rfl, Nat.le_refl _, rel, inv⟩
              | cons => simp at len
            | cons w words tail =>
              intro xs g g' u len each rel inv enough run
              cases xs with
              | nil => simp at len
              | cons x xs =>
                rw [List.foldlM_cons] at run
                cases first : Spec.persistAt depth g x with
                | error => simp [first, bind, Except.bind] at run
                | ok g1 =>
                  simp only [first, bind, Except.bind] at run
                  obtain ⟨u1, ok1, cursor1, count1, rel1, inv1⟩ := ih rel inv (each 0 w x rfl rfl) enough first
                  obtain ⟨t, ok, cursor, count, rel', inv'⟩ := tail xs g1 g' u1 (by simpa using len)
                    (fun i w x hw hx => each (i + 1) w x (by simpa using hw) (by simpa using hx))
                    rel1 inv1 (Nat.le_trans count1 enough) run
                  refine ⟨t, ?_, cursor.trans cursor1, Nat.le_trans count count1, rel', inv'⟩
                  rw [List.foldlM_cons, ok1]
                  exact ok
          obtain ⟨t, ok, cursor', count, result⟩ := visit words stored _ h' mid
            (by simpa using len.trans stands.length_eq.symm) children
            next inv' (by omega) (foldlM_stored (persistAt_idle depth) stands step)
          refine ⟨t, ?_, cursor'.trans cursor, by omega, result⟩
          rw [markPersistentFuel, heap]
          simp only [read, pers, counted, Bool.false_eq_true, ↓reduceIte, owned, marked, bind, Except.bind]
          exact ok

/-- `Spec.persistAt` with a property that survives every single mark. -/
theorem HeapRel.persist_with (rel : HeapRel tables h s m) (stable : MarkStable tables m I) (inv : I h s)
    (val : SpecObjectRel m a v) (step : Spec.persistAt h.size h v = .ok h') :
    ∃ t, markPersistent s a tables.descriptors = .ok t ∧ t.heapCursor = s.heapCursor ∧ HeapRel tables h' t m ∧ I h' t := by
  have enough : unmarked h ≤ s.heapCursor / headerBytes + 1 :=
    Nat.le_trans unmarked_le (Nat.le_trans rel.liveCount_le_fuel (Nat.le_succ _))
  obtain ⟨t, ok, cursor, _, next, inv'⟩ := mark_at h.size stable rel inv val enough step
  exact ⟨t, ok, cursor, next, inv'⟩

/-- `Spec.persistAt`, used for constants and initialised globals. -/
theorem HeapRel.persist (rel : HeapRel tables h s m) (val : SpecObjectRel m a v)
    (step : Spec.persistAt h.size h v = .ok h') :
    ∃ t, markPersistent s a tables.descriptors = .ok t ∧ t.heapCursor = s.heapCursor ∧
      HeapRel tables h' t m ∧ (∀ {low : Nat}, CanonicalFrom low h s m → CanonicalFrom low h' t m) := by
  obtain ⟨t, ok, cursor, next, _⟩ := rel.persist_with CountStable.trivial.marks True.intro val step
  refine ⟨t, ok, cursor, next, fun {low} inv => ?_⟩
  obtain ⟨t', ok', _, _, result⟩ :=
    rel.persist_with (I := fun h s => CanonicalFrom low h s m) (CountStable.marks CanonicalFrom.stable) inv val step
  cases ok.symm.trans ok'
  exact result

/-- Released blocks stay free when objects become persistent. -/
theorem HeapRel.persist_blocks (rel : HeapRel tables h s m) (val : SpecObjectRel m a v)
    (step : Spec.persistAt h.size h v = .ok h') {t : MemoryState} (ok : markPersistent s a tables.descriptors = .ok t)
    {blocks : ReleasedBlockIndex} (free : Blocks blocks h s m) : Blocks blocks h' t m := by
  obtain ⟨t', ok', _, _, result⟩ :=
    rel.persist_with (I := fun h s => Blocks blocks h s m) (CountStable.marks Blocks.stable) free val step
  cases ok.symm.trans ok'
  exact result

end Fir.Wasm.Concrete.SpecHeap
