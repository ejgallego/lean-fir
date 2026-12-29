import Fir.Compiler.Primitives
import Fir.LeanIR.Spec.Preservation

set_option autoImplicit false

/-!
# Primitives that read their arguments and return a new value

A leaf primitive borrows its arguments and depends only on their contents:
scalars, immediate values, and objects without references to other objects. Its
result is again such a value, in a fresh object if it needs one. Any Lean
function on contents gives a primitive with the laws of `Primitives`.
-/

namespace Fir.Compiler.Primitives

open Lean Fir.LeanIR Fir.LeanIR.Spec Fir.Compiler.Contract

/-! ## Contents of leaf values -/

/-- What a leaf primitive sees of an argument: no address and no count. -/
inductive Content where
  | erased
  | scalar (s : ScalarValue .bits32)
  | tagged (n : Nat) (bound : n ≤ WordSize.bits32.maxTaggedPayload)
  | leaf (o : HeapObject .bits32)

/-- An object without references to other objects. -/
def isLeaf : HeapObject .bits32 → Bool
  | .string _ | .natural _ | .integer _ | .byteArray _ | .boxed _ => true
  | _ => false

def content (h : Heap .bits32) : Value .bits32 → Option Content
  | .erased => some .erased
  | .scalar s => some (.scalar s)
  | .object (.tagged n p) => some (.tagged n p)
  | .object (.heap i) => do
    let c ← h[i]?
    if c.live && isLeaf c.object then some (.leaf c.object) else none

def contents (h : Heap .bits32) (args : Array (Value .bits32)) : Option (List Content) :=
  args.toList.mapM (content h)

theorem content_same {h k : Heap .bits32} {v w : Value .bits32} (same : Same h k v w) :
    content h v = content k w := by
  cases same with
  | erased => rfl
  | scalar => rfl
  | tagged => rfl
  | @heap i j c d hi hj live live' shapes _ =>
    simp only [content, hi, hj, Option.bind_eq_bind, Option.bind_some, live, live', Bool.true_and]
    cases ho : c.object <;> cases hp : d.object <;>
      simp only [ho, hp, Contract.shape] at shapes <;> first
      | (cases shapes; rfl)
      | rfl
      | (cases shapes)

theorem content_renamed {ρ : Renaming} {h k : Heap .bits32} {v w : Value .bits32}
    (heaps : ρ.heap h k) (related : ρ.value v w) : content h v = content k w := by
  unfold Renaming.value at related
  split at related
  · next i j =>
    obtain ⟨c, d, hi, hj, _, live, _, _, objects⟩ := heaps.2.2 i j related
    simp only [content, hi, hj, Option.bind_eq_bind, Option.bind_some, live]
    split at objects
    · next e f => simp [e, f, isLeaf]
    · next e f => simp [e, f, isLeaf]
    · next e f => simp [e, f, isLeaf]
    · rw [objects]
  · next apart =>
    subst related
    cases v with
    | object r =>
      cases r with
      | heap i => exact absurd rfl (apart i i rfl)
      | tagged => rfl
    | _ => rfl

theorem contents_of {R : Value .bits32 → Value .bits32 → Prop} {h k : Heap .bits32}
    (one : ∀ v w, R v w → content h v = content k w) {xs ys : Array (Value .bits32)}
    (all : TraceRel R xs ys) : contents h xs = contents k ys := by
  obtain ⟨size, each⟩ := all
  obtain ⟨xs⟩ := xs
  obtain ⟨ys⟩ := ys
  simp only [List.size_toArray, List.getElem_toArray] at size each
  unfold contents
  induction xs generalizing ys with
  | nil => cases ys <;> simp_all
  | cons x xs ih =>
    cases ys with
    | nil => simp at size
    | cons y ys =>
      have first := one x y (each 0 (by simp) (by simp))
      have rest := ih ys (by simpa using size) fun i p q => by
        simpa using each (i + 1) (by simpa using p) (by simpa using q)
      simp only [List.mapM_cons, first, rest]

/-! ## Results -/

/-- A result that the representation allows. -/
def answerable : Content → Bool
  | .leaf (.natural n) => decide (n > WordSize.bits32.maxTaggedPayload)
  | .leaf (.integer i) => !WordSize.bits32.isSmallInt i
  | .leaf (.boxed v) => !v.type.boxIsTagged .bits32
  | .leaf o => isLeaf o
  | _ => true

/-- Return a content: a fresh object, or an immediate value. -/
def build (h : Heap .bits32) : Content → Heap .bits32 × Value .bits32
  | .erased => (h, .erased)
  | .scalar s => (h, .scalar s)
  | .tagged n p => (h, .object (.tagged n p))
  | .leaf o => alloc h o

/-- No argument gives up a share: each reference is lent. -/
def allLent (ps : Array Spec.Param) (args : Array (Value .bits32)) : Bool :=
  (ps.toList.zip args.toList).all fun (p, v) => p.borrow || v.loc?.isNone

/-- The meaning of a leaf primitive. It reads its arguments, which the caller
lends, and returns a new value. -/
def leafMeaning (run : List Content → Option Content) (req : Request .bits32)
    (h : Heap .bits32) (w : Nat) : Reply .bits32 :=
  if allLent req.params req.args && req.resultMode == .owned then
    match (contents h req.args).bind run with
    | none => .refuse "unsupported arguments"
    | some c =>
      if answerable c && (build h c).2.matchesType req.result then
        .ok (build h c).2 (build h c).1 w
      else .refuse "unsupported result"
  else .refuse "unsupported ownership"

theorem build_fresh {h : Heap .bits32} {c : Content} (o : HeapObject .bits32) (is : c = .leaf o) :
    build h c = (h.push { object := o }, .object (.heap h.size)) := by subst is; rfl

theorem answerable_leaf {o : HeapObject .bits32} (ok : answerable (.leaf o) = true) (m : Spec.Module) :
    ObjectWF m o ∧ o.fields = #[] := by
  cases o <;> simp_all [answerable, isLeaf, ObjectWF, HeapObject.fields]

theorem requestRoots_lent (caller : Roots) (ps : List Spec.Param) (vs : List (Value .bits32))
    (lent : (ps.zip vs).all (fun (p, v) => p.borrow || v.loc?.isNone) = true) :
    let r := (ps.zip vs).foldl (fun acc (p, v) => acc.add v p.borrow) caller
    r.owned = caller.owned ∧ ∃ extra, r.borrowed = extra ++ caller.borrowed := by
  induction ps generalizing vs caller with
  | nil => exact ⟨rfl, [], rfl⟩
  | cons p ps ih =>
    cases vs with
    | nil => exact ⟨rfl, [], rfl⟩
    | cons v vs =>
      simp only [List.zip_cons_cons, List.all_cons, Bool.and_eq_true] at lent
      obtain ⟨owned, extra, borrowed⟩ := ih (caller.add v p.borrow) vs lent.2
      simp only [List.zip_cons_cons, List.foldl_cons]
      rw [owned, borrowed]
      unfold Roots.add
      cases e : v.loc? with
      | none => exact ⟨rfl, extra, rfl⟩
      | some l =>
        have : p.borrow = true := by simpa [e] using lent.1
        simp only [this, ite_true]
        exact ⟨by trivial, extra ++ [l], by simp⟩

theorem renamed_grow {ρ : Renaming} {h k : Heap .bits32} (heaps : ρ.heap h k)
    (o : HeapObject .bits32) (leaf : isLeaf o = true) :
    ∃ σ : Renaming, (∀ i j, ρ.pairs i j → σ.pairs i j) ∧
      (∀ i j, σ.pairs i j → ρ.pairs i j ∨ (h.size ≤ i ∧ k.size ≤ j)) ∧
      σ.pairs h.size k.size ∧ σ.heap (h.push { object := o }) (k.push { object := o }) := by
  have inside : ∀ {i j}, ρ.pairs i j → i < h.size ∧ j < k.size := by
    intro i j p
    obtain ⟨c, d, hi, hj, _⟩ := heaps.2.2 i j p
    exact ⟨(Array.getElem?_eq_some_iff.mp hi).1, (Array.getElem?_eq_some_iff.mp hj).1⟩
  let σ : Renaming :=
    { pairs := fun i j => ρ.pairs i j ∨ (i = h.size ∧ j = k.size)
      unique := by
        rintro x y z (a | ⟨rfl, rfl⟩) (b | ⟨e, rfl⟩)
        · exact ρ.unique a b
        · exact absurd (inside a).1 (by rw [e]; exact Nat.lt_irrefl _)
        · exact absurd (inside b).1 (Nat.lt_irrefl _)
        · rfl
      injective := by
        rintro x y z (a | ⟨rfl, rfl⟩) (b | ⟨rfl, e⟩)
        · exact ρ.injective a b
        · exact absurd (inside a).2 (by rw [e]; exact Nat.lt_irrefl _)
        · exact absurd (inside b).2 (Nat.lt_irrefl _)
        · rfl }
  refine ⟨σ, fun _ _ => .inl, ?_, .inr ⟨rfl, rfl⟩, ?_, ?_, ?_⟩
  · rintro i j (p | ⟨rfl, rfl⟩)
    · exact .inl p
    · exact .inr ⟨Nat.le_refl _, Nat.le_refl _⟩
  · intro i hi
    rcases Nat.lt_or_eq_of_le (Nat.lt_succ_iff.mp (by simpa using hi)) with lt | rfl
    · obtain ⟨j, p⟩ := heaps.1 i lt; exact ⟨j, .inl p⟩
    · exact ⟨_, .inr ⟨rfl, rfl⟩⟩
  · intro j hj
    rcases Nat.lt_or_eq_of_le (Nat.lt_succ_iff.mp (by simpa using hj)) with lt | rfl
    · obtain ⟨i, p⟩ := heaps.2.1 j lt; exact ⟨i, .inl p⟩
    · exact ⟨_, .inr ⟨rfl, rfl⟩⟩
  · have wider : ∀ v w : Value .bits32, ρ.value v w → σ.value v w := by
      intro v w rel
      unfold Renaming.value at rel ⊢
      split at rel
      · exact .inl rel
      · exact rel
    rintro i j (p | ⟨rfl, rfl⟩)
    · obtain ⟨c, d, hi, hj, rc, live, persistent, frozen, objects⟩ := heaps.2.2 i j p
      have old := inside p
      refine ⟨c, d, ?_, ?_, rc, live, persistent, frozen, ?_⟩
      · rw [Array.getElem?_push_lt old.1]; exact hi ▸ (Array.getElem?_eq_getElem old.1).symm
      · rw [Array.getElem?_push_lt old.2]; exact hj ▸ (Array.getElem?_eq_getElem old.2).symm
      · split at objects
        · exact ⟨objects.1, objects.2.1, objects.2.2.1, objects.2.2.2.1,
            fun n a b => wider _ _ (objects.2.2.2.2 n a b)⟩
        · exact ⟨objects.1, fun n a b => wider _ _ (objects.2 n a b)⟩
        · exact ⟨objects.1, objects.2.1, objects.2.2.1, fun n a b => wider _ _ (objects.2.2.2 n a b)⟩
        · exact objects
    · refine ⟨{ object := o }, { object := o }, by simp, by simp, rfl, rfl, rfl, rfl, ?_⟩
      cases o <;> simp_all [isLeaf]

theorem slotCount_push (h : Heap .bits32) (o : OpenSlots) (obj : HeapObject .bits32)
    (none : obj.fields = #[]) (l : Location) :
    slotCount (h.push { object := obj }) o l = slotCount h o l := by
  simp only [slotCount, Array.size_push, List.range_succ, List.map_append, List.sum_append,
    List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, Nat.add_zero]
  have last : outgoing o h.size l (h.push { object := obj })[h.size]? = 0 := by
    simp [outgoing, none]
  rw [last, Nat.add_zero]
  congr 1
  apply List.map_congr_left
  intro j hj
  rw [Array.getElem?_push_lt (List.mem_range.mp hj), Array.getElem?_eq_getElem (List.mem_range.mp hj)]

/-- A fresh object without fields, owned by the caller. -/
theorem ownership_push {m : Spec.Module} {rt : Runtime .bits32} {r : Roots} {o : OpenSlots}
    (ok : Ownership m rt r o) {obj : HeapObject .bits32} (wf : ObjectWF m obj)
    (none : obj.fields = #[]) :
    Ownership m { rt with heap := rt.heap.push { object := obj } }
      (r.add (.object (.heap rt.heap.size) : Value .bits32)) o := by
  have unopened : ∀ j, o rt.heap.size j = false := by
    intro j
    apply Bool.eq_false_iff.mpr
    intro op
    obtain ⟨c, _, e, _⟩ := ok.opened _ _ op
    simp at e
  have old : ∀ {i : Nat} {c : HeapCell .bits32}, rt.heap[i]? = some c → (rt.heap.push { object := obj })[i]? = some c := by
    intro i c e
    have lt := (Array.getElem?_eq_some_iff.mp e).1
    rw [Array.getElem?_push_lt lt, ← e, Array.getElem?_eq_getElem lt]
  have paid := Maintained.alloc (obj := obj) (m := m) (h := rt.heap) (o := o) (r := r.shares)
    (by rw [none]; simpa using ok.maintained) wf unopened
  have shares : (r.add (.object (.heap rt.heap.size) : Value .bits32)).shares =
      pay r.shares (.object (.heap rt.heap.size) : Value .bits32) := by
    funext l
    simp [Roots.add, Roots.shares, pay, Value.loc?, List.count_cons]
  refine Maintained.ownership (rt := { rt with heap := _ }) (by rw [shares]; exact paid) ⟨?_, ?_⟩ ?_
  · intro i mem
    rcases ok.permissions.borrow i mem with own | ⟨j, c, b, v, e, rest⟩ | ⟨c, e, rest⟩
    · exact .inl (List.mem_cons_of_mem _ own)
    · exact .inr (.inl ⟨j, c, b, v, old e, rest⟩)
    · exact .inr (.inr ⟨c, old e, rest⟩)
  · intro i j op
    obtain ⟨count, slots, notLent, cells⟩ := ok.permissions.openSlot i j op
    have apart : rt.heap.size ≠ i := by
      rintro rfl; rw [unopened j] at op; cases op
    refine ⟨?_, by rw [slotCount_push _ _ _ none]; exact slots, notLent, ?_⟩
    · simpa [Roots.add, Value.loc?, List.count_cons, apart] using count
    · intro c e
      obtain ⟨c', _, e', _⟩ := ok.opened _ _ op
      have := old e'
      rw [this] at e
      cases e
      exact cells _ e'
  · exact Globals.move (rt := rt) (show Globals rt from ok.global) rfl fun _ p => p.push

theorem contents_array {h : Heap .bits32} {args : Array (Value .bits32)} {cs : List Content}
    (ok : contents h args = some cs) {i l : Nat} {c : HeapCell .bits32} {xs}
    (arg : args[i]? = some (.object (.heap l))) (cell : h[l]? = some c) : c.object ≠ .array xs := by
  intro is
  have mem : (.object (.heap l) : Value .bits32) ∈ args.toList := by
    obtain ⟨lt, e⟩ := Array.getElem?_eq_some_iff.mp arg
    rw [← e]; simp
  unfold contents at ok
  have all : ∀ (vs : List (Value .bits32)) cs, vs.mapM (content h) = some cs →
      ∀ v ∈ vs, ∃ c, content h v = some c := by
    intro vs
    induction vs with
    | nil => intro _ _ v mem; cases mem
    | cons x xs ih =>
      intro cs run v mem
      simp only [List.mapM_cons, Option.bind_eq_bind, Option.bind_eq_some_iff] at run
      obtain ⟨y, hy, ys, hys, _⟩ := run
      rcases List.mem_cons.mp mem with rfl | mem
      · exact ⟨y, hy⟩
      · exact ih ys hys v mem
  obtain ⟨x, hx⟩ := all _ _ ok _ mem
  simp [content, cell, is, isLeaf] at hx

theorem no_bounds {h : Heap .bits32} {q : Request .bits32} {cs : List Content}
    (ok : contents h q.args = some cs) : q.boundsPanic h = false := by
  unfold Request.boundsPanic
  simp only [Id.run]
  split <;> try rfl
  all_goals
    simp only [pure_bind]
    split
    · next l arg =>
      split
      · next c cell =>
        split
        · next xs is => exact absurd is (contents_array ok arg cell)
        · rfl
      · rfl
    · rfl

theorem leafMeaning_ok {run : List Content → Option Content} {q : Request .bits32}
    {h h' : Heap .bits32} {w w' : Nat} {v : Value .bits32} {r : Option String}
    (ok : leafMeaning run q h w = .ok v h' w' r) :
    allLent q.params q.args = true ∧ q.resultMode = .owned ∧ ∃ cs c, contents h q.args = some cs ∧
      run cs = some c ∧ answerable c = true ∧ (build h c).2.matchesType q.result = true ∧
      v = (build h c).2 ∧ h' = (build h c).1 ∧ w' = w ∧ r = none := by
  unfold leafMeaning at ok
  split at ok
  · next lent =>
    rw [Bool.and_eq_true] at lent
    have mode : q.resultMode = .owned := by
      cases e : q.resultMode with
      | owned => rfl
      | borrowed => rw [e] at lent; exact absurd lent.2 (by decide)
    split at ok
    · cases ok
    · next c found =>
      split at ok
      · next fine =>
        simp only [Bool.and_eq_true] at fine
        obtain ⟨cs, some, ran⟩ := Option.bind_eq_some_iff.mp found
        cases ok
        exact ⟨lent.1, mode, cs, c, some, ran, fine.1, fine.2, rfl, rfl, rfl, rfl⟩
      · cases ok
  · cases ok

theorem leaf_preserves (m : Spec.Module) (run : List Content → Option Content)
    (rt : Runtime .bits32) (caller : Roots) (q : Request .bits32) (o : OpenSlots)
    (pre : Ownership m rt (requestRoots caller q) o) (v : Value .bits32) (h : Heap .bits32) (w : Nat)
    (r : Option String) (reply : leafMeaning run q rt.heap rt.world = .ok v h w r) :
    LeafPost m rt caller q o v h w r := by
  obtain ⟨lent, mode, cs, c, read, ran, fine, typed, rfl, rfl, rfl, rfl⟩ := leafMeaning_ok reply
  have roots := requestRoots_lent caller q.params.toList q.args.toList lent
  have folded : requestRoots caller q = (q.params.toList.zip q.args.toList).foldl
      (fun acc (p, v) => acc.add v p.borrow) caller := by
    unfold requestRoots
    rw [← Array.foldl_toList, Array.toList_zip]
  have kept : Ownership m rt caller o := by
    refine Primitives.Ownership.dropBorrowed (s := requestRoots caller q) ?_ ?_ pre
    · rw [folded]; exact roots.1
    · rw [folded]; exact roots.2
  have old : ∀ l, l < rt.heap.size → (build rt.heap c).1[l]? = rt.heap[l]? := by
    intro l lt
    cases c <;> try rfl
    simp only [build, alloc]
    rw [Array.getElem?_push_lt lt, Array.getElem?_eq_getElem lt]
  refine
    { bounds := fun b => by rw [no_bounds read] at b; cases b
      loan := fun b => by rw [mode] at b; cases b
      typed := typed
      monotone := ?_
      privateWorld := fun _ => rfl
      preserved := ?_
      frame := fun l lt _ => old l lt
      immutable := fun l d cell live _ =>
        ⟨d, by rw [old l (Array.getElem?_eq_some_iff.mp cell).1]; exact cell, live, rfl, id, .inl⟩ }
  · cases c <;> simp [build, alloc]
  · rw [mode]
    cases c with
    | leaf obj =>
      obtain ⟨wf, none⟩ := answerable_leaf fine m
      exact ownership_push kept wf none
    | _ => exact kept

theorem allLent_congr {R : Value .bits32 → Value .bits32 → Prop}
    (one : ∀ v w, R v w → v.loc?.isNone = w.loc?.isNone) (ps : Array Spec.Param)
    {xs ys : Array (Value .bits32)} (all : TraceRel R xs ys) : allLent ps xs = allLent ps ys := by
  obtain ⟨size, each⟩ := all
  obtain ⟨ps⟩ := ps
  obtain ⟨xs⟩ := xs
  obtain ⟨ys⟩ := ys
  simp only [List.size_toArray, List.getElem_toArray] at size each
  unfold allLent
  induction xs generalizing ps ys with
  | nil => cases ys <;> simp_all
  | cons x xs ih =>
    cases ys with
    | nil => simp at size
    | cons y ys =>
      cases ps with
      | nil => rfl
      | cons p ps =>
        have first := one x y (each 0 (by simp) (by simp))
        have rest := ih ps ys (by simpa using size) fun i p q => by
          simpa using each (i + 1) (by simpa using p) (by simpa using q)
        simp only [List.zip_cons_cons, List.all_cons, first, rest]

/-- Equal contents give the same refusal, or the same new content. -/
theorem leafMeaning_agree (run : List Content → Option Content) (q : Request .bits32)
    (ys : Array (Value .bits32)) (h k : Heap .bits32) (w z : Nat)
    (lent : allLent q.params q.args = allLent q.params ys) (same : contents h q.args = contents k ys) :
    (∃ s, leafMeaning run q h w = .refuse s ∧ leafMeaning run { q with args := ys } k z = .refuse s) ∨
    ∃ c, answerable c = true ∧
      leafMeaning run q h w = .ok (build h c).2 (build h c).1 w ∧
      leafMeaning run { q with args := ys } k z = .ok (build k c).2 (build k c).1 z := by
  have typed (c : Content) : (build h c).2.matchesType q.result = (build k c).2.matchesType q.result := by
    cases c <;> rfl
  unfold leafMeaning
  simp only [← lent, ← same]
  split
  · split
    · exact .inl ⟨_, rfl, rfl⟩
    · next c _ =>
      rw [← typed c]
      split
      · next fine =>
        simp only [Bool.and_eq_true] at fine
        exact .inr ⟨c, fine.1, rfl, rfl⟩
      · exact .inl ⟨_, rfl, rfl⟩
  · exact .inl ⟨_, rfl, rfl⟩

theorem answerable_isLeaf {o : HeapObject .bits32} (ok : answerable (.leaf o) = true) :
    isLeaf o = true := by
  cases o <;> simp_all [answerable, isLeaf]

theorem leaf_equivariant (run : List Content → Option Content) (ρ : Renaming) (q : Request .bits32)
    (args : Array (Value .bits32)) (h k : Heap .bits32) (w : Nat) (heaps : ρ.heap h k)
    (related : TraceRel ρ.value q.args args) :
    ρ.reply h k (leafMeaning run q h w) (leafMeaning run { q with args } k w) := by
  have lent := allLent_congr (R := ρ.value) (fun v w rel => by
    unfold Renaming.value at rel
    split at rel
    · rfl
    · rw [rel]) q.params related
  rcases leafMeaning_agree run q args h k w w lent
      (contents_of (fun _ _ => content_renamed heaps) related) with ⟨s, a, b⟩ | ⟨c, fine, a, b⟩
  · rw [a, b]; rfl
  · rw [a, b]
    refine ⟨rfl, rfl, ?_⟩
    cases c with
    | leaf o =>
      obtain ⟨σ, wider, fresh, new, all⟩ := renamed_grow heaps o (answerable_isLeaf fine)
      exact ⟨σ, wider, fresh, new, all⟩
    | _ => exact ⟨ρ, fun _ _ => id, fun _ _ => .inl, rfl, heaps⟩

theorem leaf_pure (run : List Content → Option Content) (q : Request .bits32)
    (ys : Array (Value .bits32)) (h k : Heap .bits32) (w z : Nat)
    (related : TraceRel (Same h k) q.args ys) :
    match leafMeaning run q h w, leafMeaning run { q with args := ys } k z with
    | .ok v h' w' r, .ok u k' z' s => Same h' k' v u ∧ r = s ∧ w' = w ∧ z' = z
    | .refuse a, .refuse b | .panic a, .panic b => a = b
    | _, _ => False := by
  have lent := allLent_congr (R := Same h k) (fun v w rel => by cases rel <;> rfl) q.params related
  rcases leafMeaning_agree run q ys h k w z lent
      (contents_of (fun _ _ => content_same) related) with ⟨s, a, b⟩ | ⟨c, fine, a, b⟩
  · rw [a, b]
  · rw [a, b]
    refine ⟨?_, rfl, rfl, rfl⟩
    cases c with
    | erased => exact .erased
    | scalar s => exact .scalar s
    | tagged n p => exact .tagged n p p
    | leaf o =>
      have none := (answerable_leaf fine { program := { decls := #[] }, metaOf := fun _ => {} }).2
      refine .heap (c := { object := o }) (d := { object := o }) (by simp [build, alloc])
        (by simp [build, alloc]) rfl rfl rfl ?_
      intro n v w e
      simp [none] at e

/-- The primitives given by a table of Lean functions on contents. -/
def leafPrimitives (table : Name → List Content → Option Content) : Primitives where
  meaning q := leafMeaning (table q.name) q
  admissible m :=
    ⟨fun rt caller q o _ pre v h w r => leaf_preserves m (table q.name) rt caller q o pre.owned v h w r,
     fun ρ q args h k w => leaf_equivariant (table q.name) ρ q args h k w⟩
  pure _ q ys := fun _ _ _ _ same => leaf_pure (table q.name) q ys _ _ _ _ same

/-- Two tables side by side: `first` answers the names that `mine` selects. -/
def _root_.Fir.Compiler.Contract.Primitives.select (mine : Name → Bool) (first second : Primitives) :
    Primitives where
  meaning q := if mine q.name then first.meaning q else second.meaning q
  admissible m := by
    constructor
    · intro rt caller q o wf pre v h w r reply
      cases e : mine q.name <;> simp only [e, Bool.false_eq_true, ite_false, ite_true] at reply
      · exact (second.admissible m).preserves rt caller q o wf pre v h w r reply
      · exact (first.admissible m).preserves rt caller q o wf pre v h w r reply
    · intro ρ q args h k w heaps related
      cases mine q.name <;> simp only [Bool.false_eq_true, ite_false, ite_true]
      · exact (second.admissible m).equivariant ρ q args h k w heaps related
      · exact (first.admissible m).equivariant ρ q args h k w heaps related
  pure m q ys := fun wf wf' call call' related => by
    cases mine q.name <;> simp only [Bool.false_eq_true, ite_false, ite_true]
    · exact second.pure m q ys wf wf' call call' related
    · exact first.pure m q ys wf wf' call call' related

end Fir.Compiler.Primitives
