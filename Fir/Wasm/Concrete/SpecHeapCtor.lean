import Fir.Wasm.Concrete.SpecHeapFrame

/-!
# Constructors on a mixed heap

A constructor projection only needs the cells reached by a successful
`ctorAt`. Restrict the old constructor proof to those locations, retaining
all indices, addresses and concrete memory. For fresh blocks the same view
provides the new constructor contents, and the mixed heap frame proof
preserves every other live cell.
-/

namespace Fir.Wasm.Concrete.SpecHeap

open Lean.Compiler Fir.LeanIR Fir.Compiler

variable {tables : ClosureTables} {s t : MemoryState} {m : AddrMap}
  {a : Word32} {h : Spec.Heap .bits32} {cell : Spec.HeapCell .bits32}
  {v : Spec.Value .bits32} {c : Spec.Constructor .bits32}

def ctorCell (x : Spec.HeapCell .bits32) : Spec.HeapCell .bits32 :=
  match x.object with
  | .ctor _ => x
  | _ => { x with live := false }

/-- Proof-only constructor view. Heap size and all field values stay fixed. -/
def constructors (h : Spec.Heap .bits32) := h.map ctorCell

@[simp] theorem constructors_size : (constructors h).size = h.size := by
  simp [constructors]

private theorem live_ctor {l : Spec.Location} (atCell : (constructors h)[l]? = some cell)
    (live : cell.live = true) : h[l]? = some cell ∧ ∃ x, cell.object = .ctor x := by
  simp only [constructors, Array.getElem?_map, Option.map_eq_some_iff] at atCell
  obtain ⟨old, get, rfl⟩ := atCell
  cases eq : old.object <;> simp [ctorCell, eq] at live ⊢
  exact get

theorem HeapRel.constructors (rel : HeapRel tables h s m) : SpecHeapRel (SpecHeap.constructors h) s m where
  frontier := rel.frontier
  cursorPos := rel.cursorPos
  domainBound := fun l addr map => by simpa using rel.domainBound l addr map
  liveMapped := by
    intro l x atCell live
    obtain ⟨atHeap, c, ctor⟩ := live_ctor atCell live
    obtain ⟨addr, map, heap, hdr, _, _, _, obj⟩ := rel.live l x atHeap live
    refine ⟨addr, map, heap, ?_⟩
    simp only [ObjectRel, ctor] at obj ⊢
    exact obj
  disjoint := by
    intro l k x y a b u v ne hx lx hy ly
    exact rel.disjoint l k x y a b u v ne (live_ctor hx lx).1 lx (live_ctor hy ly).1 ly

theorem ctorAt_view (ok : Spec.ctorAt h v = .ok c) : Spec.ctorAt (constructors h) v = .ok c := by
  obtain ⟨l, x, eq, atCell, live, obj⟩ := spec_ctorAt_iff.mp ok
  refine spec_ctorAt_iff.mpr ⟨l, x, eq, ?_, live, obj⟩
  simp [constructors, atCell, ctorCell, obj]

theorem HeapRel.oproj (rel : HeapRel tables h s m)
    (val : SpecValueRel m (.word32 a) v) (ctor : Spec.ctorAt h v = .ok c)
    {i : Nat} {x : Spec.Value .bits32} (field : c.objectFields[i]? = some x) :
    ∃ w, readObjectField s a i = .ok w ∧ SpecObjectRel m w x ∧ SpecValueRel m (.word32 w) x :=
  spec_oproj_refines rel.constructors val (ctorAt_view ctor) field

theorem HeapRel.uproj (rel : HeapRel tables h s m)
    (val : SpecValueRel m (.word32 a) v) (ctor : Spec.ctorAt h v = .ok c)
    {slot i : Nat} (index : c.usizeIndex slot = .ok i)
    {u : Spec.USizeVal .bits32} (field : c.usizeFields[i]? = some (some u)) :
    readUSizeSlot s a slot = .ok (UInt32.ofBitVec u) ∧
    SpecValueRel m (.word32 (Word32.ofUInt32 (UInt32.ofBitVec u))) (.scalar (.usize u)) :=
  spec_uproj_refines rel.constructors val (ctorAt_view ctor) index field

theorem HeapRel.sproj (rel : HeapRel tables h s m)
    (val : SpecValueRel m (.word32 a) v) (ctor : Spec.ctorAt h v = .ok c)
    {slot off : Nat} {ty : ScalarType} {x : Spec.ScalarValue .bits32}
    (read : c.read slot off ty = .ok x) :
    ∃ cv, readScalarField s a slot off ty = .ok cv ∧ SpecValueRel m cv (.scalar x) :=
  spec_sproj_refines rel.constructors val (ctorAt_view ctor) read

theorem HeapRel.discriminator (rel : HeapRel tables h s m)
    (val : SpecValueRel m (.word32 a) v) {tag : Nat} (read : Spec.discriminator h v = .ok tag) :
    readDiscriminator s (match v with | .scalar _ => true | _ => false) a = .ok tag := by
  have view : Spec.discriminator (SpecHeap.constructors h) v = .ok tag := by
    cases v with
    | object ref =>
      cases ref with
      | tagged => exact read
      | heap l =>
        cases found : Spec.ctorAt h (.object (.heap l)) with
        | error => simp [Spec.discriminator, found, bind, Except.bind] at read
        | ok x => simpa only [Spec.discriminator, ctorAt_view found, found] using read
    | scalar x => cases x <;> exact read
    | erased => exact read
  cases v <;> exact spec_discriminator_refines rel.constructors val view

/-- Source constructor allocation after the layout check and argument
evaluation in `Spec.evalLet`. Empty constructors are immediate values. -/
def newCtor (info : LCNF.CtorInfo) (xs : Array (Spec.Value .bits32)) :
    Spec.Constructor .bits32 :=
  ⟨info.cidx, xs, Array.replicate info.usize none, Array.replicate info.ssize none⟩

/-- A constructor with an allocation. The new object is at the returned address. -/
theorem HeapRel.alloc_ctor_new (rel : HeapRel tables h s m)
    {info : LCNF.CtorInfo} {fields : Array Word32} {xs : Array (Spec.Value .bits32)}
    (fits : Spec.layoutFits .bits32 .leanC info = true) (ref : info.isRef = true)
    (arity : fields.size = info.size) (count : xs.size = info.size)
    (words : ∀ (i : Nat) (x : Spec.Value .bits32), xs[i]? = some x →
      ∃ w, fields[i]? = some w ∧ SpecObjectRel m w x)
    (ok : allocateConstructor s info fields = .ok (t, a)) :
    let result := Spec.alloc h (.ctor (newCtor info xs))
    m.Extends (m.extend h.size a) ∧ HeapRel tables result.1 t (m.extend h.size a) ∧
      SpecValueRel (m.extend h.size a) (.word32 a) result.2 := by
  have sub := spec_allocCtor_refines rel.constructors info fields xs fits arity count words ok
  simp only [ref, ↓reduceIte, constructors_size] at sub
  obtain ⟨nonempty, tag, size, usize, ssize⟩ := layoutFits_bits32_ref_bounds fits ref
  have growth := allocateConstructor_nonempty_prefixExtension s t info fields a
    rel.frontier arity nonempty tag size usize ssize ok
  obtain ⟨_, alloc, _, _⟩ := allocateConstructor_nonempty_decompose s t info fields a
    arity nonempty tag size usize ssize ok
  have fresh := rel.frontier.allocateObject_address alloc
  let ctor := newCtor info xs
  let next : Spec.HeapCell .bits32 := { object := .ctor ctor }
  have atCell : (Spec.alloc (SpecHeap.constructors h) (.ctor ctor)).1[h.size]? = some next := by
    change ((SpecHeap.constructors h).push next)[h.size]? = some next
    rw [Array.getElem?_push, ite_eq_left constructors_size.symm]
  obtain ⟨w, map, heap, obj⟩ := sub.2.1.liveMapped h.size next atCell rfl
  rw [AddrMap.extend_self] at map
  cases map
  change SpecCtorCellRel t (m.extend h.size a) a next ctor at obj
  obtain ⟨hdr, read, _, _, extent, _, _, _, _, rc⟩ := obj.header
  exact rel.alloc (obj := .ctor ctor) sub.2.1.frontier growth (by omega)
    heap ⟨hdr, read, extent, rc, obj⟩

theorem HeapRel.alloc_ctor (rel : HeapRel tables h s m)
    {info : LCNF.CtorInfo} {fields : Array Word32} {xs : Array (Spec.Value .bits32)}
    (fits : Spec.layoutFits .bits32 .leanC info = true)
    (arity : fields.size = info.size) (count : xs.size = info.size)
    (words : ∀ (i : Nat) (x : Spec.Value .bits32), xs[i]? = some x →
      ∃ w, fields[i]? = some w ∧ SpecObjectRel m w x)
    (ok : allocateConstructor s info fields = .ok (t, a)) :
    ∃ h' v m',
      (if info.isRef then pure (Spec.alloc h (.ctor (newCtor info xs)))
       else (do pure (h, ← Spec.tag info.cidx)) : Spec.Exec _) = .ok (h', v) ∧
      m.Extends m' ∧ HeapRel tables h' t m' ∧ SpecValueRel m' (.word32 a) v := by
  by_cases ref : info.isRef
  · obtain ⟨ext, next, val⟩ := rel.alloc_ctor_new fits ref arity count words ok
    exact ⟨_, _, _, by rw [ite_eq_left ref]; rfl, ext, next, val⟩
  · have sub := spec_allocCtor_refines rel.constructors info fields xs fits arity count words ok
    simp only [ref] at sub ⊢
    obtain ⟨bound, eq, _, _, val⟩ := sub
    refine ⟨h, .object (.tagged info.cidx bound), m, ?_, .refl _, ?_, val⟩
    · simp only [Spec.tag, bound, ↓reduceDIte]
      rfl
    · rwa [eq]

/-- A heap constructor spends exactly the aligned layout size. -/
theorem HeapRel.ctor_spent (rel : HeapRel tables h s m)
    {info : LCNF.CtorInfo} {fields : Array Word32}
    (fits : Spec.layoutFits .bits32 .leanC info = true)
    (ref : info.isRef = true) (arity : fields.size = info.size)
    (ok : allocateConstructor s info fields = .ok (t, a)) :
    t.heapCursor = s.heapCursor + (ConstructorLayout.ofInfo info).allocationBytes := by
  obtain ⟨nonempty, tag, size, usize, ssize⟩ := layoutFits_bits32_ref_bounds fits ref
  obtain ⟨_, alloc, _, cursor⟩ := allocateConstructor_nonempty_decompose s t info fields a
    arity nonempty tag size usize ssize ok
  have min : headerBytes ≤ (ConstructorLayout.ofInfo info).allocationBytes := by
    dsimp only [ConstructorLayout.ofInfo]
    exact Nat.le_trans (by omega) (align8_ge _)
  rw [cursor, MemoryState.allocateObject_extent alloc, rel.frontier.allocateObject_address alloc,
    Nat.add_sub_of_le min]
  simp only [ConstructorLayout.ofInfo, align8_align8]

/-- Actual heap constructor execution. The mixed frame in the successful
branch includes non-constructors and the cut uses the original state. -/
theorem HeapRel.ctor_dichotomy (rel : HeapRel tables h s m)
    {info : LCNF.CtorInfo} {fields : Array Word32} {xs : Array (Spec.Value .bits32)}
    (fits : Spec.layoutFits .bits32 .leanC info = true) (ref : info.isRef = true)
    (arity : fields.size = info.size) (count : xs.size = info.size)
    (words : ∀ (i : Nat) (x : Spec.Value .bits32), xs[i]? = some x →
      ∃ w, fields[i]? = some w ∧ SpecObjectRel m w x)
    (trace : Array (Spec.Event .bits32)) (world step : Nat) :
    (∃ t a next, allocateConstructor s info fields = .ok (t, a) ∧
      let result := Spec.alloc h (.ctor (newCtor info xs))
      m.Extends next ∧ HeapRel tables result.1 t next ∧ SpecValueRel next (.word32 a) result.2) ∨
    (∃ ev, SpecAllocExhaustedCut s info fields trace world step trace world ev) := by
  rcases spec_allocCtor_dichotomy rel.constructors info fields xs fits ref arity count words
      trace world step with ⟨t, a, ok, _⟩ | ⟨_, ev, _, _, cut⟩
  · obtain ⟨h', v, next, eval, post⟩ := rel.alloc_ctor fits arity count words ok
    rw [ite_eq_left ref] at eval
    cases eval
    exact .inl ⟨t, a, next, ok, post⟩
  · exact .inr ⟨ev, cut⟩

end Fir.Wasm.Concrete.SpecHeap
