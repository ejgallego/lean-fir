module

public import FirTalos.Binary.ExternalEmbedding

/-!
# Heap facts for the external oracle embedding
-/

@[expose] public section

set_option autoImplicit false
namespace FirTalos.Binary.ExternalEmbedding

open Fir.LeanIR Fir.LeanIR.Spec Fir.Compiler Fir.Compiler.Contract

variable {ρ : Renaming} {h k : H}

/-- Related objects have the same allocation charge. -/
theorem ObjRel.bytes {a b : Obj} (related : ObjRel ρ a b) :
    Contract.objectBytes a = Contract.objectBytes b := by
  cases related with
  | ctor fields => simp [Contract.objectBytes, fields.fields.1, fields.usize, fields.bytes]
  | closure f arity captures => simp [Contract.objectBytes, captures.1]
  | array values => simp [Contract.objectBytes, values.1]
  | boxed s => rfl
  | string s => rfl
  | natural n => rfl
  | integer i => rfl
  | byteArray b => rfl
  | opaque_ n => rfl

/-- Related cells agree on whether the specification permits reuse. -/
theorem CellRel.exclusive {c d : Cell} (related : CellRel ρ c d) :
    c.exclusive = d.exclusive := by
  simp [HeapCell.exclusive, related.rc, related.live, related.persistent, related.frozen]

/-- A related address is live in both heaps or invalid in both. -/
theorem Heaps.live (related : Heaps ρ h k) {i j : Location}
    (pair : ρ.pairs i j) :
    Both (fun c d => CellRel ρ c d ∧ c.live = true)
      (Spec.live h i) (Spec.live k j) := by
  obtain ⟨c, d, atH, atK, cells⟩ := related.atPair pair
  cases liveC : c.live with
  | false =>
      have liveD : d.live = false := by rw [← cells.live, liveC]
      have left : Spec.live h i = .error .invalid := by
        simp [Spec.live, atH, liveC, need, ensure, Bind.bind, Except.bind] <;> rfl
      have right : Spec.live k j = .error .invalid := by
        simp [Spec.live, atK, liveD, need, ensure, Bind.bind, Except.bind] <;> rfl
      rw [left, right]
      exact .error .invalid
  | true =>
      have liveD : d.live = true := by rw [← cells.live, liveC]
      have left : Spec.live h i = .ok c := by
        simp [Spec.live, atH, liveC, need, ensure, Bind.bind, Except.bind] <;> rfl
      have right : Spec.live k j = .ok d := by
        simp [Spec.live, atK, liveD, need, ensure, Bind.bind, Except.bind] <;> rfl
      rw [left, right]
      exact .ok ⟨cells, liveC⟩

private def chargeList (xs : List Cell) : Nat :=
  (xs.map fun c => Contract.objectBytes c.object).sum

private theorem fold_charge (xs : List Cell) (start : Nat) :
    xs.foldl (fun total c => total + Contract.objectBytes c.object) start =
      start + chargeList xs := by
  induction xs generalizing start with
  | nil => simp [chargeList]
  | cons c xs ih =>
      change xs.foldl (fun total cell => total + Contract.objectBytes cell.object)
        (start + Contract.objectBytes c.object) =
          start + (Contract.objectBytes c.object + chargeList xs)
      rw [ih]
      omega

private theorem chargeList_set {xs : List Cell} {i : Nat} {old new : Cell}
    (lookup : xs[i]? = some old) :
    chargeList (xs.set i new) + Contract.objectBytes old.object =
      chargeList xs + Contract.objectBytes new.object := by
  induction xs generalizing i old with
  | nil => simp at lookup
  | cons c xs ih =>
      cases i with
      | zero =>
          have same : c = old := by simpa [List.getElem?_cons_zero] using lookup
          subst old
          simp only [chargeList, List.set_cons_zero, List.map_cons, List.sum_cons]
          omega
      | succ i =>
          have atTail : xs[i]? = some old := by simpa using lookup
          have rest := ih atTail
          change (Contract.objectBytes c.object + chargeList (xs.set i new)) +
              Contract.objectBytes old.object =
            (Contract.objectBytes c.object + chargeList xs) +
              Contract.objectBytes new.object
          omega

private theorem heapBytes_eq_chargeList (a : H) :
    Contract.heapBytes a = chargeList a.toList := by
  simp only [Contract.heapBytes]
  rw [← Array.foldl_toList]
  simpa [chargeList] using fold_charge a.toList 0

private theorem update_at_same (a : H) (c : Cell) {i : Nat} (hi : i < a.size) :
    (a.setIfInBounds i c)[i]? = some c := by
  simp [hi]

private theorem update_at_other (a : H) (c : Cell) {i j : Nat} (away : j ≠ i) :
    (a.setIfInBounds i c)[j]? = a[j]? := by
  by_cases eq : i = j
  · exact False.elim (away eq.symm)
  · simp [eq]

private theorem heapBytes_setIfInBounds {a : H} {i : Nat} {old new : Cell}
    (lookup : a[i]? = some old) :
    Contract.heapBytes (a.setIfInBounds i new) + Contract.objectBytes old.object =
      Contract.heapBytes a + Contract.objectBytes new.object := by
  have listAt : a.toList[i]? = some old := by simpa using lookup
  rw [heapBytes_eq_chargeList (a.setIfInBounds i new), Array.toList_setIfInBounds,
    heapBytes_eq_chargeList a]
  exact chargeList_set (new := new) listAt

private theorem heapBytes_append (a b : H) :
    Contract.heapBytes (a ++ b) = Contract.heapBytes a + chargeList b.toList := by
  change Array.foldl (fun n c => n + Contract.objectBytes c.object) 0 (a ++ b) = _
  rw [Array.foldl_append]
  change Array.foldl (fun n c => n + Contract.objectBytes c.object)
    (Contract.heapBytes a) b = _
  have suffix :
      Array.foldl (fun n c => n + Contract.objectBytes c.object)
        (Contract.heapBytes a) b = Contract.heapBytes a + chargeList b.toList := by
    rw [← Array.foldl_toList]
    exact fold_charge b.toList (Contract.heapBytes a)
  rw [suffix]

private theorem prefix_append {a b : H} (size : a.size ≤ b.size)
    (prefixEq : ∀ i, i < a.size → b[i]? = a[i]?) :
    b = a ++ b.extract a.size b.size := by
  apply Array.ext_getElem?
  intro i
  by_cases left : i < a.size
  · rw [Array.getElem?_append]
    simp [left, prefixEq i left]
  · by_cases right : i < b.size
    · have lower : a.size ≤ i := Nat.le_of_not_lt left
      have upper : i - a.size < b.size - a.size := by omega
      have index : a.size + (i - a.size) = i := by omega
      calc
        b[i]? = b[a.size + (i - a.size)]? := by rw [index]
        _ = (b.extract a.size b.size)[i - a.size]? := by
          rw [Array.getElem?_extract]
          simp [upper, index]
        _ = (a ++ b.extract a.size b.size)[i]? := by
          rw [Array.getElem?_append]
          simp [left]
    · have lower : b.size ≤ i := by omega
      have beyond : ¬ i - a.size < b.size - a.size := by omega
      rw [Array.getElem?_append]
      simp [left, lower, beyond]

/-- Extend the right heap with arbitrary cells while preserving every old slot.
The existing partial renaming continues to relate the original prefix. -/
theorem Heaps.appendRight (related : Heaps ρ h k) {k' : H}
    (size : k.size ≤ k'.size)
    (samePrefix : ∀ i, i < k.size → k'[i]? = k[i]?) : Heaps ρ h k' := by
  have oldSize : h.size ≤ k.size := related.size
  have oldBytes : Contract.heapBytes h ≤ Contract.heapBytes k := related.bytes
  refine ⟨?_, ?_, related.total, ?_⟩
  · omega
  · rw [prefix_append size samePrefix, heapBytes_append]
    have extra : 0 ≤ chargeList (k'.extract k.size k'.size).toList := Nat.zero_le _
    omega
  · intro i j pair
    obtain ⟨c, d, atH, atK, cells⟩ := related.atPair pair
    have inPrefix : j < k.size := (Array.getElem?_eq_some_iff.mp atK).1
    exact ⟨c, d, atH, (samePrefix j inPrefix).trans atK, cells⟩

/-- Updating a related pair preserves the heap relation when the new cells are
related. The existing address map is unchanged. -/
theorem Heaps.set (related : Heaps ρ h k) {i j : Location}
    (pair : ρ.pairs i j) {c d : Cell} (cell : CellRel ρ c d) :
    Heaps ρ (h.setIfInBounds i c) (k.setIfInBounds j d) := by
  obtain ⟨old, oldRight, atH, atK, oldCell⟩ := related.atPair pair
  have hi : i < h.size := (Array.getElem?_eq_some_iff.mp atH).1
  have hj : j < k.size := (Array.getElem?_eq_some_iff.mp atK).1
  refine ⟨?_, ?_, ?_, ?_⟩
  · simpa using related.size
  · have left := heapBytes_setIfInBounds (new := c) atH
    have right := heapBytes_setIfInBounds (new := d) atK
    rw [← oldCell.charge, ← cell.charge] at right
    have base : Contract.heapBytes h ≤ Contract.heapBytes k := related.bytes
    omega
  · intro x hx
    exact related.total x (by simpa using hx)
  · intro x y xy
    by_cases same : x = i
    · subst x
      have ySame : y = j := ρ.unique xy pair
      subst y
      exact ⟨c, d, update_at_same h c hi, update_at_same k d hj, cell⟩
    · have yAway : y ≠ j := by
        intro yEq
        subst y
        exact same (ρ.injective xy pair)
      obtain ⟨cOld, dOld, atOldL, atOldR, oldRel⟩ := related.atPair xy
      exact ⟨cOld, dOld,
        (update_at_other h c same).trans atOldL,
        (update_at_other k d yAway).trans atOldR,
        oldRel⟩


end FirTalos.Binary.ExternalEmbedding
