module

public import Fir.LeanIR.Spec.Step

/-!
# Agreement with Lean's reference counts

Lean verifies a model of its own reference counts in
[`tests/verif/Verif/runtime/RC.lean`](https://github.com/leanprover/lean4/blob/v4.37.1/tests/verif/Verif/runtime/RC.lean)
(Lean v4.37.1). There a count is the C field `m_rc`. This file shows that `retain`,
`releaseAt` and `HeapCell.exclusive` do the same as that model.

`isStuckSt`, `incRefN` and `decRef` below are copied from Lean's file, with two
changes. The arms for counts shared between threads are left out, since the machine
has no threads. The increment is a `Nat`, where C has a `size_t`.
-/

@[expose] public section
namespace Fir.LeanIR.Spec.NativeCount

/-- `LEAN_RC_INC_MAX` -/
def incMax : Nat := 0x10000

/-- `LEAN_RC_STUCK_ST` -/
def stuckSt : Int32 := Int32.minValue + 0x10000

/-- `lean_is_st` -/
abbrev isSt (rc : Int32) : Bool := rc > 0

/-- A count of one thread that has overflowed. -/
abbrev isStuckSt (rc : Int32) : Bool := rc ≤ stuckSt

/-- `lean_inc_ref_n` and `lean_inc_ref_huge_n` -/
def incRefN (rc : Int32) (n : Nat) : Int32 :=
  if n > incMax then
    if isSt rc then
      if (n : Int) > Int32.maxValue.toInt - rc.toInt then stuckSt else rc + Int32.ofNat n
    else rc
  else if isSt rc then rc + Int32.ofNat n
  else rc

/-- `lean_dec_ref`. The result is `none` if the object is freed. -/
def decRef (rc : Int32) : Option Int32 :=
  if rc > 1 then some (rc - 1)
  else if rc == 1 then none
  else some rc

/-- `lean_is_exclusive` -/
def isExclusive (rc : Int32) : Bool := isSt rc && rc == 1

variable {a : WordSize} {c : HeapCell a} {rc : Int32}

/-- The field `m_rc` of the cell. All counts in the overflow range mean the same. -/
def Represents (c : HeapCell a) (rc : Int32) : Prop :=
  if c.persistent then rc = 0
  else if c.frozen then isStuckSt rc = true
  else 0 < c.rc ∧ rc.toInt = c.rc

private theorem stuck_toInt : stuckSt.toInt = -0x7fff0000 := by decide

private theorem add_toInt (rc : Int32) (n : Nat) :
    (rc + Int32.ofNat n).toInt = (rc.toInt + n).bmod (2^32) := by
  simp [Int32.toInt_add]

theorem isSt_iff : isSt rc = true ↔ 0 < rc.toInt := by
  simp [isSt, Int32.lt_iff_toInt_lt]

theorem isStuckSt_iff : isStuckSt rc = true ↔ rc.toInt ≤ -0x7fff0000 := by
  simp [isStuckSt, Int32.le_iff_toInt_le, stuck_toInt]

/-- `HeapCell.retain` is `lean_inc_ref_n`. -/
theorem represents_retain (alive : c.live) (r : Represents c rc) (n : Nat) :
    Represents (c.retain n) (incRefN rc n) := by
  have low := Int32.le_toInt rc
  have high := Int32.toInt_lt rc
  unfold Represents at r
  by_cases p : c.persistent
  · simp only [p, ite_true] at r
    subst r
    simp [HeapCell.retain, Represents, incRefN, isSt, p]
  by_cases f : c.frozen
  · simp only [p, f, Bool.false_eq_true, ite_true, ite_false] at r
    have stuck := isStuckSt_iff.mp r
    have idle : isSt rc = false := by
      rw [Bool.eq_false_iff]; intro h; have := isSt_iff.mp h; omega
    simpa [HeapCell.retain, Represents, incRefN, idle, p, f] using r
  simp only [p, f, Bool.false_eq_true, ite_false] at r
  obtain ⟨pos, same⟩ := r
  have st : isSt rc = true := isSt_iff.mpr (by omega)
  have top : Int32.maxValue.toInt = 2^31 - 1 := by decide
  have sum := add_toInt rc n
  by_cases over : c.rc + n > maxExactRC
  · have cell : c.retain n = { c with frozen := true, rc := maxExactRC + 1 } := by
      simp [HeapCell.retain, alive, p, f, over]
    rw [cell]
    simp only [Represents, p, Bool.false_eq_true, ite_true, ite_false]
    unfold maxExactRC at over
    unfold incRefN
    rw [st, top]
    by_cases big : n > incMax
    · rw [ite_eq_left big, ite_eq_left rfl, ite_eq_left (by omega)]
      exact isStuckSt_iff.mpr (by rw [stuck_toInt]; omega)
    · rw [ite_eq_right big, ite_eq_left rfl]
      unfold incMax at big
      refine isStuckSt_iff.mpr ?_
      rw [sum, Int.bmod]
      dsimp only
      split <;> omega
  · have cell : c.retain n = { c with rc := c.rc + n } := by
      simp [HeapCell.retain, alive, p, f, over]
    rw [cell]
    simp only [Represents, p, f, Bool.false_eq_true, ite_false]
    unfold maxExactRC at over
    have value : (rc + Int32.ofNat n).toInt = ((c.rc + n : Nat) : Int) := by
      rw [sum, Int.bmod]
      dsimp only
      split <;> omega
    have run : incRefN rc n = rc + Int32.ofNat n := by
      unfold incRefN
      rw [st, top]
      by_cases big : n > incMax
      · rw [ite_eq_left big, ite_eq_left rfl, ite_eq_right (by omega)]
      · rw [ite_eq_right big, ite_eq_left rfl]
    rw [run]
    exact ⟨by omega, value⟩

/-- `releaseAt` is `lean_dec_ref`: it frees a cell in the same cases, and otherwise
leaves the same count. Freeing releases the fields. -/
theorem represents_release {h : Heap a} {l : Location} (found : h[l]? = some c) (alive : c.live)
    (r : Represents c rc) (depth : Nat) :
    match decRef rc with
    | some left => ∃ d : HeapCell a, d.live ∧ d.object = c.object ∧ Represents d left ∧
        releaseAt (depth+1) h (.object (.heap l)) = .ok (h.setIfInBounds l d)
    | none => releaseAt (depth+1) h (.object (.heap l)) =
        c.object.fields.foldlM (releaseAt depth)
          (h.setIfInBounds l { c with live := false, rc := 0 }) := by
  have self : h.setIfInBounds l c = h := by
    obtain ⟨bound, at_⟩ := Array.getElem?_eq_some_iff.mp found
    simp [Array.setIfInBounds, bound, ← at_]
  have cell : live h l = .ok c := by
    simp [live, need, ensure, found, alive, bind, Except.bind, pure, Except.pure]
  have one : (1 : Int32).toInt = 1 := by decide
  unfold Represents at r
  by_cases p : c.persistent
  · simp only [p, ite_true] at r
    subst r
    refine ⟨c, alive, rfl, by simp [Represents, p], ?_⟩
    simp [releaseAt, cell, p, self, bind, Except.bind, pure, Except.pure]
  by_cases f : c.frozen
  · simp only [p, f, Bool.false_eq_true, ite_true, ite_false] at r
    have stuck := isStuckSt_iff.mp r
    have keep : decRef rc = some rc := by
      have n1 : ¬ rc > 1 := by rw [gt_iff_lt, Int32.lt_iff_toInt_lt]; omega
      have n2 : (rc == 1) = false := by
        rw [beq_eq_false_iff_ne]; rintro rfl; omega
      simp [decRef, n1, n2]
    rw [keep]
    refine ⟨c, alive, rfl, by simpa [Represents, p, f] using r, ?_⟩
    simp [releaseAt, cell, f, self, bind, Except.bind, pure, Except.pure]
  simp only [p, f, Bool.false_eq_true, ite_false] at r
  obtain ⟨pos, same⟩ := r
  by_cases many : c.rc > 1
  · have gt : rc > 1 := by rw [gt_iff_lt, Int32.lt_iff_toInt_lt]; omega
    have less : (rc - 1).toInt = ((c.rc - 1 : Nat) : Int) := by
      have high := Int32.toInt_lt rc
      rw [Int32.toInt_sub, one, Int.bmod]
      dsimp only
      split <;> omega
    have drop : decRef rc = some (rc - 1) := by simp [decRef, gt]
    rw [drop]
    refine ⟨{ c with rc := c.rc - 1 }, alive, rfl, ?_, ?_⟩
    · simp only [Represents, p, f, Bool.false_eq_true, ite_false]
      exact ⟨by omega, less⟩
    · simp [releaseAt, cell, p, f, pos, many, ensure, bind, Except.bind, pure, Except.pure]
  · have eq : rc = 1 := Int32.toInt_inj.mp (by omega)
    subst eq
    show releaseAt (depth+1) h (.object (.heap l)) = _
    simp [releaseAt, cell, p, f, pos, many, ensure, bind, Except.bind]

/-- `HeapCell.exclusive` is `lean_is_exclusive`. -/
theorem represents_exclusive (alive : c.live) (r : Represents c rc) :
    c.exclusive = isExclusive rc := by
  have one : (1 : Int32).toInt = 1 := by decide
  unfold Represents at r
  by_cases p : c.persistent
  · simp only [p, ite_true] at r
    subst r
    simp [HeapCell.exclusive, isExclusive, p]
  by_cases f : c.frozen
  · simp only [p, f, Bool.false_eq_true, ite_true, ite_false] at r
    have stuck := isStuckSt_iff.mp r
    have ne : (rc == 1) = false := by rw [beq_eq_false_iff_ne]; rintro rfl; omega
    simp [HeapCell.exclusive, isExclusive, f, ne]
  simp only [p, f, Bool.false_eq_true, ite_false] at r
  obtain ⟨pos, same⟩ := r
  by_cases eq : c.rc = 1
  · have is1 : rc = 1 := Int32.toInt_inj.mp (by omega)
    subst is1
    simp [HeapCell.exclusive, isExclusive, isSt, alive, p, f, eq]
  · have ne : (rc == 1) = false := by rw [beq_eq_false_iff_ne]; rintro rfl; omega
    simp [HeapCell.exclusive, isExclusive, eq, ne]

/-- A new cell starts with the count 1, as in `lean_set_st_header`. -/
theorem represents_new (obj : HeapObject a) : Represents { object := obj } 1 := by
  simp only [Represents, Bool.false_eq_true, ite_false]
  exact ⟨by decide, by decide⟩

end Fir.LeanIR.Spec.NativeCount
