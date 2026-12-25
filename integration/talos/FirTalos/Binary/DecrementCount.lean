import Fir.Wasm.Emit.ResidentCallSite
import Batteries.Tactic.OpenPrivate
import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Algebra.Order.BigOperators.Group.Finset

/-!
# The analysis counts assignments

`ResidentCallSite` compares two numbers for a local: the assignments that follow a
matching call, and all assignments. If the numbers are equal, then each assignment
follows a matching call (`Equal.set`), also in nested code (`Equal.block` and so on).
-/

set_option autoImplicit false

namespace FirTalos.DecrementPass

open Fir.Wasm Fir.Wasm.Emit
open Lean (FVarId)
open private occurrenceCount refinedResultLocals assignedLocals callArgumentsMatch LocalFacts
  from Fir.Wasm.Emit.ResidentCallSite

theorem count_append (xs ys : Array FVarId) (x : FVarId) :
    occurrenceCount (xs ++ ys) x = occurrenceCount xs x + occurrenceCount ys x := by
  simp [occurrenceCount, Array.filter_append]

theorem count_empty (x : FVarId) : occurrenceCount #[] x = 0 := by simp [occurrenceCount]

theorem count_push (xs : Array FVarId) (y x : FVarId) :
    occurrenceCount (xs.push y) x = occurrenceCount xs x + if y.name == x.name then 1 else 0 := by
  rw [Array.push_eq_append, count_append]
  congr 1
  simp only [occurrenceCount]
  split <;> simp_all

theorem count_fold {α : Type} (step : Array FVarId → α → Array FVarId) (c : α → Nat) (x : FVarId)
    (h : ∀ acc e, occurrenceCount (step acc e) x = occurrenceCount acc x + c e) (xs : List α) (init : Array FVarId) :
    occurrenceCount (xs.foldl step init) x = occurrenceCount init x + (xs.map c).sum := by
  induction xs generalizing init with
  | nil => simp
  | cons e xs ih => rw [List.foldl_cons, ih, h, List.map_cons, List.sum_cons, Nat.add_assoc]

theorem sum_index {α : Type} (c : α → Nat → Nat) (xs : List α) (k : Nat) :
    ((xs.zipIdx k).map fun e => c e.1 e.2).sum =
      ∑ i ∈ Finset.range xs.length, (xs[i]?.map fun e => c e (k + i)).getD 0 := by
  induction xs generalizing k with
  | nil => simp
  | cons e xs ih =>
    rw [List.zipIdx_cons, List.map_cons, List.sum_cons, ih, List.length_cons, Finset.sum_range_succ', Nat.add_comm]
    simp only [List.getElem?_cons_succ, List.getElem?_cons_zero, Option.map_some, Option.getD_some, Nat.add_zero]
    congr 1
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [show k + 1 + i = k + (i + 1) by omega]

theorem unattach_mk {α : Type} {P : α → Prop} (o : Option α) (h : ∀ a ∈ o, P a) :
    (Option.pmap Subtype.mk o h).unattach = o := by cases o <;> rfl

/-- Assignments of `x` that follow a matching call, and all assignments of `x`. -/
def hits (t : CallTarget) (L : LocalKinds) (F : LocalFacts) (r : ResidentCallSite.ConditionalResultRefinement)
    (p : List Instruction) (x : FVarId) : Nat := occurrenceCount (refinedResultLocals t L F r p) x

def writes (p : List Instruction) (x : FVarId) : Nat := occurrenceCount (assignedLocals p) x

variable {t : CallTarget} {L : LocalKinds} {F : LocalFacts} {r : ResidentCallSite.ConditionalResultRefinement}
  {x : FVarId}

/-- The share of nested code. -/
def inner (c : List Instruction → Nat) : Instruction → Nat
  | .block _ b | .loop _ b => c b
  | .ifElse b b' => c b + c b'
  | _ => 0

def setHere (x : FVarId) : Instruction → Nat
  | .localSet y => if y.name == x.name then 1 else 0
  | _ => 0

def callHere (t : CallTarget) (L : LocalKinds) (F : LocalFacts) (r : ResidentCallSite.ConditionalResultRefinement)
    (p : List Instruction) (x : FVarId) (n : Nat) : Instruction → Nat
  | .call a => if a == t && callArgumentsMatch L F r p.toArray n then ((p[n + 1]?).map (setHere x)).getD 0 else 0
  | _ => 0

theorem writes_sum (p : List Instruction) : writes p x =
    ∑ i ∈ Finset.range p.length, (p[i]?.map fun e => setHere x e + inner (writes · x) e).getD 0 := by
  rw [show writes p x = occurrenceCount (assignedLocals p) x from rfl, assignedLocals.eq_def]
  rw [count_fold _ (fun e => setHere x e.val + inner (writes · x) e.val)]
  · rw [count_empty, Nat.zero_add]
    have := sum_index (fun e _ => setHere x e + inner (writes · x) e) p 0
    rw [← this]
    congr 1
    rw [show (p.attach.map fun e => setHere x e.val + inner (writes · x) e.val) =
      (p.attach.map Subtype.val).map fun e => setHere x e + inner (writes · x) e by rw [List.map_map]; rfl]
    rw [List.attach_map_subtype_val]
    rw [show ((p.zipIdx 0).map fun e => setHere x e.1 + inner (writes · x) e.1) =
      ((p.zipIdx 0).map Prod.fst).map fun e => setHere x e + inner (writes · x) e by rw [List.map_map]; rfl]
    rw [List.zipIdx_map_fst]
  · intro acc e
    split <;> rename_i eq <;> simp only [eq, setHere, inner, count_push, count_append, writes] <;> omega

theorem hits_sum (p : List Instruction) : hits t L F r p x =
    ∑ i ∈ Finset.range p.length,
      (p[i]?.map fun e => callHere t L F r p x i e + inner (hits t L F r · x) e).getD 0 := by
  rw [show hits t L F r p x = occurrenceCount (refinedResultLocals t L F r p) x from rfl, refinedResultLocals.eq_def]
  dsimp only
  rw [← Array.foldl_toList]
  rw [count_fold _ (fun e => callHere t L F r p x e.2 e.1.val + inner (hits t L F r · x) e.1.val)]
  · rw [count_empty, Nat.zero_add]
    have := sum_index (fun e i => callHere t L F r p x i e + inner (hits t L F r · x) e) p 0
    simp only [Nat.zero_add] at this
    refine Eq.trans ?_ this
    congr 1
    rw [show ((p.toArray.attach.zipIdx).toList.map fun e => callHere t L F r p x e.2 e.1.val + inner (hits t L F r · x) e.1.val) =
      ((p.toArray.attach.zipIdx).toList.map fun e => (e.1.val, e.2)).map
        fun e => callHere t L F r p x e.2 e.1 + inner (hits t L F r · x) e.1 by rw [List.map_map]; rfl]
    congr 1
    apply List.ext_getElem?
    intro i
    simp [unattach_mk]
  · intro acc e
    split <;> rename_i eq
    · simp only [eq, callHere, inner, Nat.add_zero]
      split
      · next yes =>
        simp only [List.getElem?_toArray]
        split
        · next set => simp [set, count_push, setHere]
        · next no =>
          cases h : p[e.2 + 1]? with
          | none => simp
          | some i =>
            cases i <;> simp [setHere]
            exact absurd h (no _)
      · simp
    · simp only [eq, callHere, inner, count_append, hits, Nat.zero_add]
    · simp only [eq, callHere, inner, count_append, hits, Nat.zero_add]
    · simp only [eq, callHere, inner, count_append, hits, Nat.zero_add, Nat.add_assoc]
    · cases h : e.1.val <;> simp_all [callHere, inner]

theorem setHere_eq {i : Instruction} : setHere x i ≠ 0 ↔ i = .localSet x := by
  obtain ⟨x⟩ := x
  cases i <;> simp [setHere]
  rename_i y
  obtain ⟨y⟩ := y
  simp

/-- The assignments right after position `i`, and the nested ones at `i`. -/
theorem writes_shift (p : List Instruction) : writes p x = ((p[0]?).map (setHere x)).getD 0 +
    ∑ i ∈ Finset.range p.length,
      (((p[i + 1]?).map (setHere x)).getD 0 + ((p[i]?).map (inner (writes · x))).getD 0) := by
  rw [writes_sum]
  have split_ : ∀ i : Nat, (p[i]?.map fun e => setHere x e + inner (writes · x) e).getD 0 =
      ((p[i]?).map (setHere x)).getD 0 + ((p[i]?).map (inner (writes · x))).getD 0 := by
    intro i; cases p[i]? <;> rfl
  simp only [split_, Finset.sum_add_distrib]
  rw [← Nat.add_assoc]
  congr 1
  have := Finset.sum_range_succ (fun i : Nat => ((p[i]?).map (setHere x)).getD 0) p.length
  rw [show ((p[p.length]?).map (setHere x)).getD 0 = 0 by simp, Nat.add_zero, Finset.sum_range_succ'] at this
  omega

theorem call_le (p : List Instruction) (n : Nat) (e : Instruction) :
    callHere t L F r p x n e ≤ ((p[n + 1]?).map (setHere x)).getD 0 := by
  cases e <;> simp only [callHere, Nat.zero_le]
  split <;> simp

theorem hits_le (p : List Instruction) : hits t L F r p x ≤ writes p x := by
  rw [hits_sum, writes_shift]
  refine Nat.le_trans (Finset.sum_le_sum fun i _ => ?_) (Nat.le_add_left _ _)
  cases h : p[i]? with
  | none => exact Nat.zero_le _
  | some e =>
    have mem := List.mem_of_getElem? h
    refine Nat.add_le_add (call_le p i e) ?_
    simp only [Option.map_some, Option.getD_some]
    have smaller := List.sizeOf_lt_of_mem mem
    cases e <;> simp only [inner, Nat.le_refl]
    case block b => exact hits_le b
    case loop b => exact hits_le b
    case ifElse b b' => exact Nat.add_le_add (hits_le b) (hits_le b')
termination_by sizeOf p
decreasing_by
  all_goals
    simp only [Instruction.block.sizeOf_spec, Instruction.loop.sizeOf_spec, Instruction.ifElse.sizeOf_spec] at smaller
    omega

/-- Equal numbers: position by position. -/
theorem equal_at {p : List Instruction} (eq : hits t L F r p x = writes p x) :
    ((p[0]?).map (setHere x)).getD 0 = 0 ∧ ∀ (i : Nat) (e : Instruction), p[i]? = some e →
      callHere t L F r p x i e = ((p[i + 1]?).map (setHere x)).getD 0 ∧
      inner (hits t L F r · x) e = inner (writes · x) e := by
  rw [hits_sum, writes_shift] at eq
  have inner_le : ∀ e, inner (hits t L F r · x) e ≤ inner (writes · x) e := by
    intro e
    cases e <;> simp only [inner, Nat.le_refl]
    exacts [hits_le _, hits_le _, Nat.add_le_add (hits_le _) (hits_le _)]
  have le : ∀ i ∈ Finset.range p.length,
      (p[i]?.map fun e => callHere t L F r p x i e + inner (hits t L F r · x) e).getD 0 ≤
        ((p[i + 1]?).map (setHere x)).getD 0 + ((p[i]?).map (inner (writes · x))).getD 0 := by
    intro i _
    cases p[i]? with
    | none => exact Nat.zero_le _
    | some e => exact Nat.add_le_add (call_le p i e) (inner_le e)
  have total := Finset.sum_le_sum le
  refine ⟨by omega, fun i e at_ => ?_⟩
  have same := (Finset.sum_eq_sum_iff_of_le le).mp (by omega) i
    (Finset.mem_range.mpr (List.getElem?_eq_some_iff.mp at_).1)
  simp only [at_, Option.map_some, Option.getD_some] at same
  have a := call_le (t := t) (L := L) (F := F) (r := r) (x := x) p i e
  have b := inner_le e
  omega

theorem declaration_eq {a : CallTarget} {name : Lean.Name} (h : (a == .declaration name) = true) :
    a = .declaration name := by
  cases a with
  | declaration other => exact congrArg _ (eq_of_beq (α := Lean.Name) h)
  | runtime => cases h

/-- Each assignment follows a matching call. -/
theorem equal_set {p : List Instruction} {name : Lean.Name} (named : t = .declaration name) (eq : hits t L F r p x = writes p x) {n : Nat}
    (set : p[n]? = some (.localSet x)) :
    ∃ c, n = c + 1 ∧ p[c]? = some (.call t) ∧ callArgumentsMatch L F r p.toArray c = true := by
  obtain ⟨first, rest⟩ := equal_at eq
  have one : setHere x (.localSet x) ≠ 0 := setHere_eq.mpr rfl
  cases n with
  | zero => rw [set] at first; exact absurd first one
  | succ c =>
    have bound := (List.getElem?_eq_some_iff.mp set).1
    have at_ : p[c]? = some p[c] := List.getElem?_eq_getElem (by omega)
    have here := (rest c _ at_).1
    rw [set] at here
    simp only [Option.map_some, Option.getD_some] at here
    refine ⟨c, rfl, ?_⟩
    rw [at_]
    revert here
    generalize p[c] = e
    intro here
    cases e <;> simp only [callHere] at here <;> try exact absurd here.symm one
    split at here
    · next yes =>
      simp only [Bool.and_eq_true] at yes
      subst named
      exact ⟨by rw [declaration_eq yes.1], yes.2⟩
    · exact absurd here.symm one

theorem equal_block {p b : List Instruction} {l : FVarId} {n : Nat} (eq : hits t L F r p x = writes p x)
    (at_ : p[n]? = some (.block l b)) : hits t L F r b x = writes b x := ((equal_at eq).2 n _ at_).2

theorem equal_loop {p b : List Instruction} {l : FVarId} {n : Nat} (eq : hits t L F r p x = writes p x)
    (at_ : p[n]? = some (.loop l b)) : hits t L F r b x = writes b x := ((equal_at eq).2 n _ at_).2

theorem equal_if {p b b' : List Instruction} {n : Nat} (eq : hits t L F r p x = writes p x)
    (at_ : p[n]? = some (.ifElse b b')) : hits t L F r b x = writes b x ∧ hits t L F r b' x = writes b' x := by
  have := ((equal_at eq).2 n _ at_).2
  have a := hits_le (t := t) (L := L) (F := F) (r := r) (x := x) b
  have b := hits_le (t := t) (L := L) (F := F) (r := r) (x := x) b'
  simp only [inner] at this
  omega

end FirTalos.DecrementPass
