module

public import Fir.Compiler.LeafPrimitives
public import Fir.LeanIR.Spec.Ownership.Soundness
public import Fir.Wasm.Emit.ResidentPanicReport
import Fir.LeanIR.CoreBodies

@[expose] public section

set_option autoImplicit false

/-!
# Array reads

The primitives that read a borrowed array: its size, an element as a loan, or an
element with a share of its own. An index out of bounds reports Lean's message
and returns the default.

`find` is the only algorithm. A `Reader` tells it how to look at arguments, once
for the source heap and once for Wasm32 memory. `find_agree` compares any two.
-/

namespace Fir.Compiler.Primitives

open Lean Fir.LeanIR Fir.LeanIR.Spec Fir.Compiler.Contract
open Fir.Wasm.Emit.ResidentPanicReport (boundsMessage)

/-! ## The algorithm -/

/-- A loan needs no count. `bang` checks the index and has a default. -/
inductive ReadOp where
  | size
  | usize
  | get (loan : Bool)
  | bang (loan : Bool)

def readOp : Name → Option ReadOp
  | `Array.size => some .size
  | `Array.usize => some .usize
  | `Array.getInternal | `Array.uget => some (.get false)
  | `Array.getInternalBorrowed | `Array.ugetBorrowed => some (.get true)
  | `Array.get!Internal => some (.bang false)
  | `Array.get!InternalBorrowed => some (.bang true)
  | _ => none

inductive Found (α : Type) where
  | count (n : Nat) (word : Bool)
  | item (loan : Bool) (v : α) (report : Option String)

/-- How to look at an argument of the given parameter. -/
structure Reader (α : Type) where
  array : Spec.Param → α → Option (Nat × (Nat → Option α))
  index : Spec.Param → α → Option Nat
  isWord : Spec.Param → α → Bool

/-- The first argument is the erased element type, a proof may come last. -/
def find {α : Type} (rd : Reader α) : ReadOp → List (Spec.Param × α) → Option (Found α)
  | .size, [_, (p, xs)] => (rd.array p xs).map fun a => .count a.1 false
  | .usize, [_, (p, xs)] => (rd.array p xs).map fun a => .count a.1 true
  | .get loan, [_, (p, xs), (q, i), _] =>
    if p.borrow then
      match rd.array p xs, rd.index q i with
      | some a, some k => (a.2 k).map fun v => .item loan v none
      | _, _ => none
    else none
  | .bang loan, [_, (e, d), (p, xs), (q, i)] =>
    if e.borrow && p.borrow && rd.isWord e d then
      match rd.array p xs, rd.index q i with
      | some a, some k =>
        if k < a.1 then (a.2 k).map fun v => .item loan v none
        else some (.item loan d (some boundsMessage))
      | _, _ => none
    else none
  | _, _ => none

section Agreement
variable {α β : Type}

inductive Pairs (R : Spec.Param → α → β → Prop) : List (Spec.Param × α) → List (Spec.Param × β) → Prop
  | nil : Pairs R [] []
  | cons {p v w xs ys} : R p v w → Pairs R xs ys → Pairs R ((p, v) :: xs) ((p, w) :: ys)

inductive FoundRel (E : α → β → Prop) : Option (Found α) → Option (Found β) → Prop
  | none : FoundRel E none none
  | count (n b) : FoundRel E (some (.count n b)) (some (.count n b))
  | item {v w} (l r) : E v w → FoundRel E (some (.item l v r)) (some (.item l w r))

/-- Two readers that see the same array, with related elements. -/
structure Agree (R : Spec.Param → α → β → Prop) (E : α → β → Prop) (rd : Reader α) (rd' : Reader β) :
    Prop where
  array : ∀ {p v w}, R p v w → (rd.array p v = none ∧ rd'.array p w = none) ∨
    ∃ n f g, rd.array p v = some (n, f) ∧ rd'.array p w = some (n, g) ∧
      ∀ i, (f i = none ∧ g i = none) ∨ ∃ x y, f i = some x ∧ g i = some y ∧ E x y
  index : ∀ {p v w}, R p v w → rd.index p v = rd'.index p w
  isWord : ∀ {p v w}, R p v w → rd.isWord p v = rd'.isWord p w
  same : ∀ {p v w}, R p v w → E v w

theorem find_agree {R : Spec.Param → α → β → Prop} {E : α → β → Prop} {rd : Reader α} {rd' : Reader β}
    (ag : Agree R E rd rd') (op : ReadOp) {xs ys} (all : Pairs R xs ys) :
    FoundRel E (find rd op xs) (find rd' op ys) := by
  have element (loan : Bool) {f : Nat → Option α} {g : Nat → Option β} (k : Nat)
      (each : ∀ i, (f i = none ∧ g i = none) ∨ ∃ x y, f i = some x ∧ g i = some y ∧ E x y) :
      FoundRel E ((f k).map fun v => Found.item loan v none) ((g k).map fun v => Found.item loan v none) := by
    rcases each k with ⟨a, b⟩ | ⟨x, y, a, b, rel⟩ <;> rw [a, b]
    · exact .none
    · exact .item _ _ rel
  cases op with
  | size | usize =>
    match all with
    | .nil | .cons _ .nil | .cons _ (.cons _ (.cons _ _)) => exact .none
    | .cons _ (.cons r .nil) =>
      simp only [find]
      rcases ag.array r with ⟨a, b⟩ | ⟨n, f, g, a, b, _⟩ <;> rw [a, b]
      · exact .none
      · exact .count _ _
  | get loan =>
    match all with
    | .nil | .cons _ .nil | .cons _ (.cons _ .nil) | .cons _ (.cons _ (.cons _ .nil))
    | .cons _ (.cons _ (.cons _ (.cons _ (.cons _ _)))) => exact .none
    | .cons _ (.cons r (.cons i (.cons _ .nil))) =>
      simp only [find, ag.index i]
      split
      · rcases ag.array r with ⟨a, b⟩ | ⟨n, f, g, a, b, each⟩ <;> rw [a, b]
        · exact .none
        · generalize rd'.index _ _ = k
          cases k with
          | none => exact .none
          | some k => exact element loan k each
      · exact .none
  | bang loan =>
    match all with
    | .nil | .cons _ .nil | .cons _ (.cons _ .nil) | .cons _ (.cons _ (.cons _ .nil))
    | .cons _ (.cons _ (.cons _ (.cons _ (.cons _ _)))) => exact .none
    | .cons _ (.cons d (.cons r (.cons i .nil))) =>
      simp only [find, ag.index i, ag.isWord d]
      split
      · rcases ag.array r with ⟨a, b⟩ | ⟨n, f, g, a, b, each⟩ <;> rw [a, b]
        · exact .none
        · generalize rd'.index _ _ = k
          cases k with
          | none => exact .none
          | some k =>
            simp only
            split
            · exact element loan k each
            · exact .item _ _ (ag.same d)
      · exact .none

theorem pairs_of {R : α → β → Prop} (ps : List Spec.Param) {xs : Array α} {ys : Array β}
    (all : TraceRel R xs ys) : Pairs (fun _ => R) (ps.zip xs.toList) (ps.zip ys.toList) := by
  obtain ⟨size, each⟩ := all
  obtain ⟨xs⟩ := xs
  obtain ⟨ys⟩ := ys
  simp only [List.size_toArray, List.getElem_toArray] at size each
  simp only
  induction ps generalizing xs ys with
  | nil => exact .nil
  | cons p ps ih =>
    cases xs with
    | nil => cases ys <;> first | exact .nil | simp at size
    | cons x xs =>
      cases ys with
      | nil => simp at size
      | cons y ys =>
        exact .cons (each 0 (by simp) (by simp)) (ih xs ys (by simpa using size) fun i p q => by
          simpa using each (i + 1) (by simpa using p) (by simpa using q))

end Agreement

/-! ## Reading the source heap -/

def position : Content → Option Nat
  | .tagged n _ | .leaf (.natural n) => some n
  | .scalar (.usize i) => some i.toNat
  | _ => none

/-- A live array. An element that is not a word cannot be stored in one. -/
def arrayAt (h : Heap .bits32) : Value .bits32 → Option (Array (Value .bits32))
  | .object (.heap l) =>
    match h[l]? with
    | some { object := .array xs, live := true, .. } => some xs
    | _ => none
  | _ => none

def elementOf (xs : Array (Value .bits32)) (i : Nat) : Option (Value .bits32) :=
  xs[i]?.filter (·.matchesType .tobject)

def sourceReader (h : Heap .bits32) : Reader (Value .bits32) where
  array _ v := (arrayAt h v).map fun xs => (xs.size, elementOf xs)
  index _ v := (content h v).bind position
  isWord _ v := v.matchesType .tobject

theorem arrayAt_some {h : Heap .bits32} {v : Value .bits32} {xs} (e : arrayAt h v = some xs) :
    ∃ l c, v = .object (.heap l) ∧ h[l]? = some c ∧ c.live = true ∧ c.object = .array xs := by
  unfold arrayAt at e
  split at e
  · next l =>
    split at e
    · next cell => cases e; exact ⟨l, _, rfl, cell, rfl, rfl⟩
    · cases e
  · cases e

theorem elementOf_some {xs : Array (Value .bits32)} {i : Nat} {v} (e : elementOf xs i = some v) :
    xs[i]? = some v ∧ v.matchesType .tobject = true := by
  unfold elementOf at e
  rw [Option.filter_eq_some_iff] at e
  exact e

theorem indexOf_of {h : Heap .bits32} {v : Value .bits32} {n : Nat}
    (e : (content h v).bind position = some n) : indexOf h v = some n := by
  obtain ⟨c, read, pos⟩ := Option.bind_eq_some_iff.mp e
  cases v with
  | erased => cases read; cases pos
  | scalar s =>
    cases read
    cases s <;> first | exact pos | cases pos
  | object r =>
    cases r with
    | tagged => cases read; exact pos
    | heap l =>
      simp only [content, Option.bind_eq_bind] at read
      obtain ⟨d, cell, read⟩ := Option.bind_eq_some_iff.mp read
      split at read
      · cases read
        simp only [indexOf, cell]
        obtain ⟨object, _, _, _, _⟩ := d
        cases object <;> first | exact pos | cases pos
      · cases read

/-! ## Meaning -/

/-- The declaration and the result agree. A size must fit in a tagged value. -/
def admits {α : Type} (mode : ResultMode) (result : ImpureType) : Found α → Bool
  | .count n false => decide (mode = .owned) && (decide (result = .tagged) || decide (result = .tobject)) &&
      decide (n ≤ WordSize.bits32.maxTaggedPayload)
  | .count _ true => decide (mode = .owned) && decide (result = .scalar .usize)
  | .item loan _ _ => decide (mode = if loan then .borrowed else .owned) && decide (result = .tobject)

def counted (n : Nat) (word : Bool) : Value .bits32 :=
  if word then .scalar (.usize (BitVec.ofNat 32 n))
  else if p : n ≤ WordSize.bits32.maxTaggedPayload then .object (.tagged n p) else .erased

def finish (h : Heap .bits32) (w : Nat) : Found (Value .bits32) → Reply .bits32
  | .count n word => .ok (counted n word) h w none
  | .item true v r => .ok v h w r
  | .item false v r =>
    match retains h v with
    | .ok k => .ok v k w r
    | .error _ => .refuse "unsupported array read"

def arrayMeaning : ExternalOracle .bits32 := fun q h w =>
  if allLent q.params q.args then
    match (readOp q.name).bind fun op => find (sourceReader h) op (q.params.toList.zip q.args.toList) with
    | none => .refuse "unsupported array read"
    | some f => if admits q.resultMode q.result f then finish h w f else .refuse "unsupported array read"
  else .refuse "unsupported array read"

/-! ## What a successful read says -/

/-- The value is an element of a lent array, or the lent default. -/
theorem find_item {h : Heap .bits32} {op : ReadOp} {ps : List Spec.Param} {vs : List (Value .bits32)}
    {loan : Bool} {v : Value .bits32} {r : Option String}
    (e : find (sourceReader h) op (ps.zip vs) = some (.item loan v r)) :
    v.matchesType .tobject = true ∧
    ((∃ (p : Spec.Param) (l : Location) (c : HeapCell .bits32) (xs : Array (Value .bits32)) (n : Nat),
        (p, .object (.heap l)) ∈ ps.zip vs ∧ p.borrow = true ∧ h[l]? = some c ∧ c.live = true ∧
        c.object = .array xs ∧ xs[n]? = some v) ∨
      ∃ p, (p, v) ∈ ps.zip vs ∧ p.borrow = true) ∧
    ((op = .get loan ∧ r = none) ∨ op = .bang loan) := by
  generalize zs : ps.zip vs = z at e
  unfold find at e
  split at e
  · obtain ⟨_, _, no⟩ := Option.map_eq_some_iff.mp e; cases no
  · obtain ⟨_, _, no⟩ := Option.map_eq_some_iff.mp e; cases no
  · next loan' _ p xs q i _ =>
    split at e
    · next lent =>
      split at e
      · next a k arr _ =>
        obtain ⟨u, at_, same⟩ := Option.map_eq_some_iff.mp e
        cases same
        obtain ⟨ys, found, rfl⟩ := Option.map_eq_some_iff.mp arr
        obtain ⟨l, c, rfl, cell, live, obj⟩ := arrayAt_some found
        obtain ⟨elem, word⟩ := elementOf_some at_
        exact ⟨word, .inl ⟨p, l, c, ys, k, by simp, lent, cell, live, obj, elem⟩, .inl ⟨rfl, rfl⟩⟩
      · cases e
    · cases e
  · next loan' _ d v' p xs q i =>
    split at e
    · next lent =>
      simp only [Bool.and_eq_true] at lent
      split at e
      · next a k arr _ =>
        split at e
        · obtain ⟨u, at_, same⟩ := Option.map_eq_some_iff.mp e
          cases same
          obtain ⟨ys, found, rfl⟩ := Option.map_eq_some_iff.mp arr
          obtain ⟨l, c, rfl, cell, live, obj⟩ := arrayAt_some found
          obtain ⟨elem, word⟩ := elementOf_some at_
          exact ⟨word, .inl ⟨p, l, c, ys, k, by simp, lent.1.2, cell, live, obj, elem⟩, .inr rfl⟩
        · cases e
          exact ⟨lent.2, .inr ⟨d, by simp, lent.1.1⟩, .inr rfl⟩
      · cases e
    · cases e
  · cases e

/-! ## Ownership -/

section Ownership
variable {m : Spec.Module} {rt : Runtime .bits32} {s caller : Roots} {o : OpenSlots}

/-- Where a returned reference comes from. -/
def Sourced (h : Heap .bits32) (s : Roots) (v : Value .bits32) : Prop :=
  ∀ i, pointsTo v i → i ∈ s.borrowed ∨
    ∃ (j b : Nat) (c : HeapCell .bits32) (xs : Array (Value .bits32)),
      h[j]? = some c ∧ c.live = true ∧ c.object = .array xs ∧ xs[b]? = some v

private theorem closed_array (pre : Ownership m rt s o) {j : Nat} {c : HeapCell .bits32} {xs}
    (cell : rt.heap[j]? = some c) (obj : c.object = .array xs) (b : Nat) : o j b = false := by
  apply Bool.eq_false_iff.mpr
  intro op
  obtain ⟨d, x, cell', _, _, _, ctor, _⟩ := pre.opened j b op
  rw [cell] at cell'
  cases cell'
  rw [obj] at ctor
  cases ctor

private theorem not_open (pre : Ownership m rt s o) {v : Value .bits32} (src : Sourced rt.heap s v)
    {i j : Nat} (op : o i j = true) : v.loc? ≠ some i := by
  intro pt
  obtain ⟨_, zero, unlent, _⟩ := pre.permissions.openSlot i j op
  rcases src i pt with lent | ⟨k, b, c, xs, cell, live, obj, elem⟩
  · exact unlent lent
  · have := edge_count (o := o) cell live (v := v) (j := b) (by rw [obj]; exact elem)
      (closed_array pre cell obj b) pt
    omega

theorem ownership_lend (pre : Ownership m rt s o) (owned : s.owned = caller.owned)
    (borrowed : ∃ extra, s.borrowed = extra ++ caller.borrowed) {v : Value .bits32}
    (src : Sourced rt.heap s v) : Ownership m rt (caller.add v true) o := by
  have kept := Primitives.Ownership.dropBorrowed owned borrowed pre
  cases e : v.loc? with
  | none => simpa [Roots.add, e] using kept
  | some l =>
    have eq : caller.add v true = { caller with borrowed := l :: caller.borrowed } := by
      simp [Roots.add, e]
    rw [eq]
    refine Maintained.ownership kept.maintained ⟨?_, ?_⟩ (show Globals rt from kept.global)
    · intro i mem
      rcases List.mem_cons.mp mem with rfl | old
      · rcases src i e with lent | ⟨j, b, c, xs, cell, live, obj, elem⟩
        · have := pre.permissions.borrow i lent
          rwa [owned] at this
        · exact .inr (.inl ⟨j, c, b, v, cell, live, by rw [obj]; exact elem,
            closed_array pre cell obj b, e⟩)
      · exact kept.permissions.borrow i old
    · intro i j op
      obtain ⟨one, zero, unlent, cells⟩ := kept.permissions.openSlot i j op
      refine ⟨one, zero, ?_, cells⟩
      intro mem
      rcases List.mem_cons.mp mem with rfl | old
      · exact not_open pre src op e
      · exact unlent old

theorem ownership_share (pre : Ownership m rt s o) (owned : s.owned = caller.owned)
    (borrowed : ∃ extra, s.borrowed = extra ++ caller.borrowed) {v : Value .bits32}
    (src : Sourced rt.heap s v) {k : Heap .bits32} (run : retains rt.heap v = .ok k) :
    Ownership m { rt with heap := k } (caller.add v false) o := by
  have kept := Primitives.Ownership.dropBorrowed owned borrowed pre
  have shares : (caller.add v false).shares = pay caller.shares v := by
    funext l
    cases e : v.loc? <;> simp [Roots.add, Roots.shares, pay, e, List.count_cons]
  have loans : (caller.add v false).borrowed = caller.borrowed := by
    cases e : v.loc? <;> simp [Roots.add, e]
  have paid := kept.maintained.retain run
  refine Maintained.ownership (rt := { rt with heap := k }) (by rw [shares]; exact paid) ⟨?_, ?_⟩ ?_
  · intro i mem
    rw [loans] at mem
    rcases kept.permissions.borrow i mem with own | ⟨j, c, b, u, cell, live, field, cl, pt⟩ | ⟨c, cell, live, per⟩
    · refine .inl ?_
      cases e : v.loc? <;> simp [Roots.add, e, own]
    · obtain ⟨d, cell', live', obj, _⟩ := retainsPreserveCell run cell
      exact .inr (.inl ⟨j, d, b, u, cell', live'.trans live, by rw [obj]; exact field, cl, pt⟩)
    · obtain ⟨d, cell', live', _, pers, froz⟩ := retainsPreserveCell run cell
      exact .inr (.inr ⟨d, cell', live'.trans live, per.imp pers froz⟩)
  · intro i j op
    have away := not_open pre src op
    obtain ⟨one, zero, unlent, cells⟩ := kept.permissions.openSlot i j op
    refine ⟨?_, by rw [slotCount_retainRun run]; exact zero, by rw [loans]; exact unlent, ?_⟩
    · cases e : v.loc? with
      | none => simpa [Roots.add, e] using one
      | some l =>
        have ne : l ≠ i := by rintro rfl; exact away e
        simpa [Roots.add, e, List.count_cons, ne] using one
    · intro c cell
      rw [retainFrameCell run away] at cell
      exact cells c cell
  · intro p mem l pt
    exact (Subgraph.retain_run run).perm l ((show Globals rt from kept.global) p mem l pt)

end Ownership

/-! ## The laws of a leaf -/

theorem retains_cell (h : Heap .bits32) (l : Location) : retains h (.object (.heap l)) =
    match h[l]? with
    | some c => if c.live then .ok (h.setIfInBounds l (c.retain 1)) else .error .invalid
    | none => .error .invalid := by
  simp only [retains, ensure, live, need, Bind.bind, Except.bind]
  cases h[l]? with
  | none => rfl
  | some c => cases c with | mk _ _ _ _ live => cases live <;> rfl

theorem retains_size {h k : Heap .bits32} {v : Value .bits32} (run : retains h v = .ok k) :
    k.size = h.size := by
  cases v with
  | erased => cases run; rfl
  | scalar => cases run
  | object r =>
    cases r with
    | tagged => cases run; rfl
    | heap l =>
      rw [retains_cell] at run
      split at run
      · split at run <;> cases run
        exact Array.size_setIfInBounds
      · cases run

theorem lent_root (ps : List Spec.Param) (vs : List (Value .bits32)) (r : Roots) {p : Spec.Param}
    {v : Value .bits32} {l : Location} (mem : (p, v) ∈ ps.zip vs) (lent : p.borrow = true)
    (pt : v.loc? = some l) :
    l ∈ ((ps.zip vs).foldl (fun acc (p, v) => acc.add v p.borrow) r).borrowed := by
  have keep (zs : List (Spec.Param × Value .bits32)) (r : Roots) (old : l ∈ r.borrowed) :
      l ∈ (zs.foldl (fun acc (p, v) => acc.add v p.borrow) r).borrowed := by
    induction zs generalizing r with
    | nil => exact old
    | cons z zs ih =>
      refine ih _ ?_
      change l ∈ (r.add z.2 z.1.borrow).borrowed
      unfold Roots.add
      split
      · exact old
      · split
        · exact List.mem_cons_of_mem _ old
        · exact old
  generalize ps.zip vs = zs at mem ⊢
  induction zs generalizing r with
  | nil => cases mem
  | cons z zs ih =>
    rcases List.mem_cons.mp mem with rfl | mem
    · exact keep zs _ (by simp [Roots.add, pt, lent])
    · exact ih _ mem

/-- Where the array and the index are among the arguments, for the loan rule and
the bounds report. The default of `bang` is argument 1. -/
theorem find_spot {h : Heap .bits32} {op : ReadOp} {ps : List Spec.Param} {vs : List (Value .bits32)}
    {loan : Bool} {v : Value .bits32} {r : Option String}
    (e : find (sourceReader h) op (ps.zip vs) = some (.item loan v r)) :
    ∃ (i : Nat) (l : Location) (c : HeapCell .bits32) (xs : Array (Value .bits32)) (idx : Value .bits32) (n : Nat),
      vs[i]? = some (.object (.heap l)) ∧ (ps[i]?.map (·.borrow)) = some true ∧ h[l]? = some c ∧
      c.live = true ∧ c.object = .array xs ∧ vs[i+1]? = some idx ∧ indexOf h idx = some n ∧
      ((op = .get loan ∧ i = 1 ∧ xs[n]? = some v ∧ r = none) ∨
        (op = .bang loan ∧ i = 2 ∧ ((xs[n]? = some v ∧ r = none) ∨
          (xs.size ≤ n ∧ vs[1]? = some v ∧ (ps[1]?.map (·.borrow)) = some true ∧ r = some boundsMessage)))) := by
  have at_ {z : List (Spec.Param × Value .bits32)} (zs : ps.zip vs = z) (i : Nat) {p v}
      (here : z[i]? = some (p, v)) : ps[i]? = some p ∧ vs[i]? = some v := by
    rw [← zs, List.getElem?_zip_eq_some] at here
    exact here
  generalize zs : ps.zip vs = z at e
  unfold find at e
  split at e
  · obtain ⟨_, _, no⟩ := Option.map_eq_some_iff.mp e; cases no
  · obtain ⟨_, _, no⟩ := Option.map_eq_some_iff.mp e; cases no
  · split at e
    · next lent =>
      split at e
      · next a k arr pos =>
        obtain ⟨u, elem, same⟩ := Option.map_eq_some_iff.mp e
        cases same
        obtain ⟨ys, found, rfl⟩ := Option.map_eq_some_iff.mp arr
        obtain ⟨l, c, rfl, cell, live, obj⟩ := arrayAt_some found
        obtain ⟨p1, v1⟩ := at_ zs 1 rfl
        exact ⟨1, l, c, ys, _, k, v1, by rw [p1]; exact congrArg some lent, cell, live, obj, (at_ zs 2 rfl).2,
          indexOf_of pos, .inl ⟨rfl, rfl, (elementOf_some elem).1, rfl⟩⟩
      · cases e
    · cases e
  · split at e
    · next lent =>
      simp only [Bool.and_eq_true] at lent
      split at e
      · next a k arr pos =>
        obtain ⟨ys, found, rfl⟩ := Option.map_eq_some_iff.mp arr
        obtain ⟨l, c, rfl, cell, live, obj⟩ := arrayAt_some found
        obtain ⟨p2, v2⟩ := at_ zs 2 rfl
        obtain ⟨p1, v1⟩ := at_ zs 1 rfl
        refine ⟨2, l, c, ys, _, k, v2, by rw [p2]; exact congrArg some lent.1.2, cell, live, obj, (at_ zs 3 rfl).2,
          indexOf_of pos, .inr ?_⟩
        split at e
        · obtain ⟨u, elem, same⟩ := Option.map_eq_some_iff.mp e
          cases same
          exact ⟨rfl, rfl, .inl ⟨(elementOf_some elem).1, rfl⟩⟩
        · next out =>
          cases e
          exact ⟨rfl, rfl, .inr ⟨Nat.le_of_not_lt out, v1, by rw [p1]; exact congrArg some lent.1.1, rfl⟩⟩
      · cases e
    · cases e
  · cases e

/-- The operation determines the names that the ownership rules mention. -/
theorem readOp_bang {f : Name} {loan : Bool} (e : readOp f = some (.bang loan)) :
    f = if loan then `Array.get!InternalBorrowed else `Array.get!Internal := by
  unfold readOp at e
  split at e <;> cases e <;> rfl

theorem readOp_get {f : Name} {loan : Bool} (e : readOp f = some (.get loan)) :
    (f == `Array.get!InternalBorrowed) = false := by
  unfold readOp at e
  split at e <;> cases e <;> (rw [Fir.LeanIR.CoreBodies.name_beq_str]; rfl)

theorem readOp_bounds {f : Name} {op : ReadOp} (e : readOp f = some op) (other : op ≠ .bang false)
    (q : Request .bits32) (name : q.name = f) (h : Heap .bits32) : q.boundsPanic h = false := by
  unfold readOp at e
  split at e <;> first
    | cases e; exact absurd rfl other
    | (simp only [Request.boundsPanic, name]; rfl)
    | cases e

theorem arrayMeaning_ok {q : Request .bits32} {h h' : Heap .bits32} {w w' : Nat} {v : Value .bits32}
    {r : Option String} (ok : arrayMeaning q h w = .ok v h' w' r) :
    allLent q.params q.args = true ∧ ∃ op f, readOp q.name = some op ∧
      find (sourceReader h) op (q.params.toList.zip q.args.toList) = some f ∧
      admits q.resultMode q.result f = true ∧ finish h w f = .ok v h' w' r := by
  unfold arrayMeaning at ok
  split at ok
  · next lent =>
    split at ok
    · cases ok
    · next f found =>
      split at ok
      · next fine =>
        obtain ⟨op, name, found⟩ := Option.bind_eq_some_iff.mp found
        exact ⟨lent, op, f, name, found, fine, ok⟩
      · cases ok
  · cases ok

theorem array_preserves (m : Spec.Module) (rt : Runtime .bits32) (caller : Roots) (q : Request .bits32)
    (o : OpenSlots) (pre : Ownership m rt (requestRoots caller q) o) (v : Value .bits32)
    (h : Heap .bits32) (w : Nat) (r : Option String)
    (reply : arrayMeaning q rt.heap rt.world = .ok v h w r) : LeafPost m rt caller q o v h w r := by
  obtain ⟨lent, op, f, name, found, fine, done⟩ := arrayMeaning_ok reply
  have folded : requestRoots caller q = (q.params.toList.zip q.args.toList).foldl
      (fun acc (p, v) => acc.add v p.borrow) caller := by
    unfold requestRoots
    rw [← Array.foldl_toList, Array.toList_zip]
  have roots := requestRoots_lent caller q.params.toList q.args.toList lent
  simp only at roots
  rw [← folded] at roots
  cases f with
  | count n word =>
    cases done
    have kept := Primitives.Ownership.dropBorrowed roots.1 roots.2 pre
    have other : op ≠ .bang false := by
      rintro rfl
      unfold find at found
      split at found <;> simp only [reduceCtorEq] at *
      split at found
      · split at found
        · split at found
          · obtain ⟨_, _, no⟩ := Option.map_eq_some_iff.mp found; cases no
          · cases found
        · cases found
      · cases found
    have shape : q.resultMode = .owned ∧ (counted n word).matchesType q.result = true ∧
        (counted n word).loc? = none := by
      cases word with
      | true =>
        simp only [admits, Bool.and_eq_true, decide_eq_true_eq] at fine
        exact ⟨fine.1, by rw [fine.2]; rfl, rfl⟩
      | false =>
        simp only [admits, Bool.and_eq_true, Bool.or_eq_true, decide_eq_true_eq] at fine
        obtain ⟨⟨mode, type⟩, small⟩ := fine
        have eq : counted n false = .object (.tagged n small) := by
          unfold counted
          rw [ite_eq_right (by decide), dite_eq_left small]
        rw [eq]
        exact ⟨mode, by rcases type with e | e <;> rw [e] <;> rfl, rfl⟩
    exact
      { bounds := fun b => by rw [readOp_bounds name other q rfl] at b; cases b
        loan := fun b => by rw [shape.1] at b; cases b
        typed := shape.2.1
        monotone := Nat.le_refl _
        privateWorld := fun _ => rfl
        preserved := by simpa [Roots.add, shape.2.2] using kept
        frame := fun _ _ _ => rfl
        immutable := fun _ c cell live _ => ⟨c, cell, live, rfl, id, .inl⟩ }
  | item loan u r' =>
    simp only [admits, Bool.and_eq_true, decide_eq_true_eq] at fine
    obtain ⟨mode, type⟩ := fine
    obtain ⟨word, origin, _⟩ := find_item found
    obtain ⟨i, l, c, xs, idx, n, arr, arrLent, cell, live, obj, index, pos, which⟩ := find_spot found
    simp only [Array.getElem?_toList] at arr arrLent index which
    have src : Sourced rt.heap (requestRoots caller q) u := by
      intro k pt
      rcases origin with ⟨_, l', c', ys, n', _, _, cell', live', obj', elem⟩ | ⟨p, mem, lent⟩
      · exact .inr ⟨l', n', c', ys, cell', live', obj', elem⟩
      · exact .inl (by rw [folded]; exact lent_root _ _ caller mem lent pt)
    have reach : ∀ k, pointsTo u k → Reachable rt.heap q.args k := by
      intro k pt
      rcases origin with ⟨_, l', c', ys, n', mem, _, cell', live', obj', elem⟩ | ⟨p, mem, _⟩
      · refine .field (.root (Array.mem_toList_iff.mp (List.of_mem_zip mem).2) rfl) cell' live' ?_ pt
        rw [obj']
        exact Array.mem_of_getElem? elem
      · exact .root (Array.mem_toList_iff.mp (List.of_mem_zip mem).2) pt
    have result : v = u ∧ r = r' ∧ w = rt.world ∧
        ((loan = true ∧ h = rt.heap) ∨ (loan = false ∧ retains rt.heap u = .ok h)) := by
      cases loan with
      | true => cases done; exact ⟨rfl, rfl, rfl, .inl ⟨rfl, rfl⟩⟩
      | false =>
        simp only [finish] at done
        split at done
        · next k run => cases done; exact ⟨rfl, rfl, rfl, .inr ⟨rfl, run⟩⟩
        · cases done
    obtain ⟨rfl, rfl, rfl, heap⟩ := result
    have bounds : q.boundsPanic rt.heap = true → r.isSome = true := by
      intro panics
      rcases which with ⟨rfl, _⟩ | ⟨rfl, rfl, inside⟩
      · rw [readOp_bounds name (by simp) q rfl] at panics
        cases panics
      · cases loan with
        | true =>
          rw [readOp_bounds name (by simp) q rfl] at panics
          cases panics
        | false =>
          rcases inside with ⟨elem, _⟩ | ⟨_, _, _, report⟩
          · have lt := (Array.getElem?_eq_some_iff.mp elem).1
            simp only [Request.boundsPanic, readOp_bang name, Bool.false_eq_true, ite_false, Id.run,
              pure_bind, arr, cell, obj, index, Option.bind_some, pos] at panics
            exact absurd (of_decide_eq_true panics) (Nat.not_le_of_lt lt)
          · rw [report]; rfl
    have typed : v.matchesType q.result = true := by rw [type]; exact word
    rcases heap with ⟨rfl, rfl⟩ | ⟨rfl, run⟩
    · simp only [ite_true] at mode
      exact
        { bounds, typed
          loan := fun _ => by
            unfold Request.readLoan
            rcases which with ⟨rfl, rfl, elem, report⟩ | ⟨rfl, rfl, inside⟩
            · simp only [readOp_get name, Bool.false_eq_true, ite_false]
              exact ⟨l, c, xs, idx, n, arr, arrLent, cell, live, obj, index, pos, .inl ⟨elem, report⟩⟩
            · have bang : (q.name == `Array.get!InternalBorrowed) = true := by simp [readOp_bang name]
              simp only [bang, ite_true]
              refine ⟨l, c, xs, idx, n, arr, arrLent, cell, live, obj, index, pos, ?_⟩
              rcases inside with ⟨elem, report⟩ | ⟨out, dflt, dLent, report⟩
              · exact .inl ⟨elem, report⟩
              · exact .inr ⟨trivial, out, dflt, dLent, by rw [report]; rfl⟩
          monotone := Nat.le_refl _
          privateWorld := fun _ => rfl
          preserved := by rw [mode]; exact ownership_lend pre roots.1 roots.2 src
          frame := fun _ _ _ => rfl
          immutable := fun _ c cell live _ => ⟨c, cell, live, rfl, id, .inl⟩ }
    · simp only [Bool.false_eq_true, ite_false] at mode
      have size := retains_size run
      exact
        { bounds, typed
          loan := fun b => by rw [mode] at b; cases b
          monotone := Nat.le_of_eq size.symm
          privateWorld := fun _ => rfl
          preserved := by rw [mode]; exact ownership_share pre roots.1 roots.2 src run
          frame := fun k _ far => retainFrameCell run fun pt => far (reach k pt)
          immutable := fun k c cell live _ => by
            obtain ⟨d, cell', live', obj, pers, froz⟩ := retainsPreserveCell run cell
            exact ⟨d, cell', live'.trans live, obj, pers, fun f => .inl (froz f)⟩ }

/-! ## Two heaps -/

theorem arrayAt_cell {h : Heap .bits32} {l : Location} {c : HeapCell .bits32} (cell : h[l]? = some c) :
    arrayAt h (.object (.heap l)) = match c.object with
      | .array xs => if c.live then some xs else none
      | _ => none := by
  unfold arrayAt
  simp only [cell]
  obtain ⟨o, _, _, _, live⟩ := c
  cases o <;> cases live <;> rfl

theorem reader_agree {R : Value .bits32 → Value .bits32 → Prop} {h k : Heap .bits32}
    (one : ∀ {v w}, R v w → content h v = content k w)
    (word : ∀ {v w}, R v w → v.matchesType .tobject = w.matchesType .tobject)
    (arrays : ∀ {v w}, R v w → (arrayAt h v = none ∧ arrayAt k w = none) ∨
      ∃ xs ys, arrayAt h v = some xs ∧ arrayAt k w = some ys ∧ TraceRel R xs ys) :
    Agree (fun _ => R) R (sourceReader h) (sourceReader k) where
  array rel := by
    simp only [sourceReader]
    rcases arrays rel with ⟨a, b⟩ | ⟨xs, ys, a, b, size, each⟩ <;> rw [a, b]
    · exact .inl ⟨rfl, rfl⟩
    · refine .inr ⟨xs.size, _, _, rfl, by rw [size]; rfl, fun i => ?_⟩
      unfold elementOf
      by_cases lt : i < xs.size
      · have lt' : i < ys.size := by rw [← size]; exact lt
        have rel := each i lt lt'
        rw [Array.getElem?_eq_getElem lt, Array.getElem?_eq_getElem lt']
        cases e : xs[i].matchesType .tobject with
        | true =>
          have e' := (word rel).symm.trans e
          exact .inr ⟨_, _, by simp [e], by simp [e'], rel⟩
        | false =>
          have e' := (word rel).symm.trans e
          exact .inl ⟨by simp [e], by simp [e']⟩
      · rw [Array.getElem?_eq_none (Nat.le_of_not_lt lt),
          Array.getElem?_eq_none (by rw [← size]; exact Nat.le_of_not_lt lt)]
        exact .inl ⟨rfl, rfl⟩
  index rel := by simp only [sourceReader, one rel]
  isWord rel := word rel
  same rel := rel

theorem renaming_loc {ρ : Renaming} {v w : Value .bits32} (rel : ρ.value v w) :
    v.loc?.isNone = w.loc?.isNone ∧ v.matchesType .tobject = w.matchesType .tobject := by
  unfold Renaming.value at rel
  split at rel
  · exact ⟨rfl, rfl⟩
  · rw [rel]; exact ⟨rfl, rfl⟩

theorem renaming_reader {ρ : Renaming} {h k : Heap .bits32} (heaps : ρ.heap h k) :
    Agree (fun _ => ρ.value) ρ.value (sourceReader h) (sourceReader k) := by
  refine reader_agree (content_renamed heaps) (fun rel => (renaming_loc rel).2) fun {v w} rel => ?_
  unfold Renaming.value at rel
  split at rel
  · next i j =>
    obtain ⟨c, d, hi, hj, _, live, _, _, objects⟩ := heaps.2.2 i j rel
    rw [arrayAt_cell hi, arrayAt_cell hj, ← live]
    split at objects
    · next a b => rw [a, b]; exact .inl ⟨rfl, rfl⟩
    · next a b =>
      rw [a, b]
      cases c.live
      · exact .inl ⟨rfl, rfl⟩
      · exact .inr ⟨_, _, rfl, rfl, objects⟩
    · next a b => rw [a, b]; exact .inl ⟨rfl, rfl⟩
    · next other _ =>
      rw [← objects]
      cases o : c.object <;> first
        | exact .inl ⟨rfl, rfl⟩
        | exact absurd (objects ▸ o) (other _ _ o)
  · next apart =>
    subst rel
    cases v with
    | object r =>
      cases r with
      | heap i => exact absurd rfl (apart i i rfl)
      | tagged => exact .inl ⟨rfl, rfl⟩
    | _ => exact .inl ⟨rfl, rfl⟩

theorem same_reader {h k : Heap .bits32} :
    Agree (fun _ => Same h k) (Same h k) (sourceReader h) (sourceReader k) := by
  refine reader_agree content_same (fun rel => by cases rel <;> rfl) fun {v w} rel => ?_
  cases rel with
  | erased | scalar | tagged => exact .inl ⟨rfl, rfl⟩
  | @heap i j c d hi hj live live' shapes fields =>
    rw [arrayAt_cell hi, arrayAt_cell hj, live, live']
    cases ho : c.object <;> cases hp : d.object <;>
      simp only [ho, hp, Contract.shape, reduceCtorEq, HeapObject.array.injEq] at shapes <;>
      first
      | exact .inl ⟨rfl, rfl⟩
      | next xs ys =>
        refine .inr ⟨xs, ys, rfl, rfl, by simpa using congrArg Array.size shapes, fun n a b => ?_⟩
        exact fields n _ _ (by rw [ho]; exact Array.getElem?_eq_getElem a)
          (by rw [hp]; exact Array.getElem?_eq_getElem b)

/-- Contents stay the same when only counts change. -/
theorem same_retained {h k h' k' : Heap .bits32} {v w : Value .bits32} (same : Same h k v w)
    (left : ∀ {i : Nat} {c : HeapCell .bits32}, h[i]? = some c → ∃ d, h'[i]? = some d ∧ d.live = c.live ∧ d.object = c.object)
    (right : ∀ {i : Nat} {c : HeapCell .bits32}, k[i]? = some c → ∃ d, k'[i]? = some d ∧ d.live = c.live ∧ d.object = c.object) :
    Same h' k' v w := by
  induction same with
  | erased => exact .erased
  | scalar s => exact .scalar s
  | tagged n p q => exact .tagged n p q
  | heap hi hj live live' shapes _ ih =>
    obtain ⟨c, ci, cl, co⟩ := left hi
    obtain ⟨d, dj, dl, dobj⟩ := right hj
    exact .heap ci dj (cl.trans live) (dl.trans live') (by rw [co, dobj]; exact shapes)
      fun n v w a b => ih n v w (by rwa [co] at a) (by rwa [dobj] at b)

theorem renaming_retain {ρ : Renaming} {h k : Heap .bits32} (heaps : ρ.heap h k) {v w : Value .bits32}
    (rel : ρ.value v w) : (∃ e e', retains h v = .error e ∧ retains k w = .error e') ∨
      ∃ h' k', retains h v = .ok h' ∧ retains k w = .ok k' ∧ ρ.heap h' k' := by
  unfold Renaming.value at rel
  split at rel
  · next i j =>
    obtain ⟨c, d, hi, hj, rc, live, pers, froz, objects⟩ := heaps.2.2 i j rel
    rw [retains_cell, retains_cell, hi, hj]
    simp only [← live]
    split
    · refine .inr ⟨_, _, rfl, rfl, ?_, ?_, ?_⟩
      · intro x lt; exact heaps.1 x (by simpa using lt)
      · intro x lt; exact heaps.2.1 x (by simpa using lt)
      · intro x y pair
        have ix := (Array.getElem?_eq_some_iff.mp hi).1
        have jy := (Array.getElem?_eq_some_iff.mp hj).1
        by_cases eq : i = x
        · subst eq
          have := ρ.unique rel pair
          subst this
          refine ⟨c.retain 1, d.retain 1, by simp [ix], by simp [jy], ?_⟩
          have cs := retainFacts c 1
          have ds := retainFacts d 1
          refine ⟨?_, by rw [cs.1, ds.1, live], ?_, ?_, by rw [cs.2.1, ds.2.1]; exact objects⟩ <;>
            (unfold HeapCell.retain; rw [← live, ← froz, ← pers, ← rc]; split <;> try split) <;>
            simp [rc, pers, froz]
        · have ne : j ≠ y := by rintro rfl; exact eq (ρ.injective rel pair)
          obtain ⟨c', d', a, b, rest⟩ := heaps.2.2 x y pair
          exact ⟨c', d', by simpa [Array.getElem?_setIfInBounds, eq] using a,
            by simpa [Array.getElem?_setIfInBounds, ne] using b, rest⟩
    · exact .inl ⟨_, _, rfl, rfl⟩
  · next apart =>
    subst rel
    cases v with
    | object r =>
      cases r with
      | heap i => exact absurd rfl (apart i i rfl)
      | tagged => exact .inr ⟨h, k, rfl, rfl, heaps⟩
    | erased => exact .inr ⟨h, k, rfl, rfl, heaps⟩
    | scalar => exact .inl ⟨_, _, rfl, rfl⟩

theorem array_equivariant (ρ : Renaming) (q : Request .bits32) (args : Array (Value .bits32))
    (h k : Heap .bits32) (w : Nat) (heaps : ρ.heap h k) (related : TraceRel ρ.value q.args args) :
    ρ.reply h k (arrayMeaning q h w) (arrayMeaning { q with args } k w) := by
  have lent := allLent_congr (R := ρ.value) (fun _ _ rel => (renaming_loc rel).1) q.params related
  unfold arrayMeaning
  simp only [← lent]
  split
  · cases readOp q.name with
    | none => rfl
    | some op =>
      simp only [Option.bind_some]
      have found := find_agree (renaming_reader heaps) op (pairs_of q.params.toList related)
      generalize find (sourceReader h) op _ = x at found
      generalize find (sourceReader k) op _ = y at found
      cases found with
      | none => rfl
      | count n b =>
        simp only
        split
        · refine ⟨rfl, rfl, ρ, fun _ _ => id, fun _ _ => .inl, ?_, heaps⟩
          unfold counted
          split
          · rfl
          · split <;> rfl
        · rfl
      | @item v u l r rel =>
        simp only [show admits q.resultMode q.result (.item l u r) = admits q.resultMode q.result (.item l v r) from rfl]
        split
        · cases l with
          | true => exact ⟨rfl, rfl, ρ, fun _ _ => id, fun _ _ => .inl, rel, heaps⟩
          | false =>
            simp only [finish]
            rcases renaming_retain heaps rel with ⟨e, e', a, b⟩ | ⟨h', k', a, b, next⟩ <;> rw [a, b]
            · rfl
            · exact ⟨rfl, rfl, ρ, fun _ _ => id, fun _ _ => .inl, rel, next⟩
        · rfl
  · rfl

theorem array_pure (q : Request .bits32) (ys : Array (Value .bits32)) (h k : Heap .bits32) (w z : Nat)
    (related : TraceRel (Same h k) q.args ys) :
    match arrayMeaning q h w, arrayMeaning { q with args := ys } k z with
    | .ok v h' w' r, .ok u k' z' s => Same h' k' v u ∧ r = s ∧ w' = w ∧ z' = z
    | .refuse a, .refuse b | .panic a, .panic b => a = b
    | _, _ => False := by
  have lent := allLent_congr (R := Same h k) (fun v w rel => by cases rel <;> rfl) q.params related
  unfold arrayMeaning
  simp only [← lent]
  cases allLent q.params q.args with
  | false => rfl
  | true =>
    simp only [ite_true]
    cases readOp q.name with
    | none => rfl
    | some op =>
      simp only [Option.bind_some]
      have found := find_agree same_reader op (pairs_of q.params.toList related)
      generalize find (sourceReader h) op _ = x at found
      generalize find (sourceReader k) op _ = y at found
      cases found with
      | none => rfl
      | count n b =>
        simp only
        cases admits q.resultMode q.result (.count n b : Found (Value .bits32)) with
        | false => rfl
        | true =>
          refine ⟨?_, rfl, rfl, rfl⟩
          unfold counted
          split
          · exact .scalar _
          · split
            · exact .tagged _ _ _
            · exact .erased
      | @item v u l r rel =>
        simp only [show admits q.resultMode q.result (.item l u r) = admits q.resultMode q.result (.item l v r) from rfl]
        cases admits q.resultMode q.result (.item l v r) with
        | false => rfl
        | true =>
          simp only [ite_true]
          cases l with
          | true => exact ⟨rel, rfl, rfl, rfl⟩
          | false =>
            have lift {h h' : Heap .bits32} {v} (run : retains h v = .ok h') {i : Nat} {c : HeapCell .bits32}
                (cell : h[i]? = some c) : ∃ d, h'[i]? = some d ∧ d.live = c.live ∧ d.object = c.object := by
              obtain ⟨d, a, b, c, _⟩ := retainsPreserveCell run cell
              exact ⟨d, a, b, c⟩
            have both : (∃ e e', retains h v = .error e ∧ retains k u = .error e') ∨
                ∃ h' k', retains h v = .ok h' ∧ retains k u = .ok k' := by
              cases rel with
              | erased | tagged => exact .inr ⟨h, k, rfl, rfl⟩
              | scalar => exact .inl ⟨_, _, rfl, rfl⟩
              | heap hi hj live live' =>
                rw [retains_cell, retains_cell, hi, hj]
                simp only [live, live', ite_true]
                exact .inr ⟨_, _, rfl, rfl⟩
            simp only [finish]
            rcases both with ⟨e, e', a, b⟩ | ⟨h', k', a, b⟩ <;> rw [a, b]
            exact ⟨same_retained rel (lift a) (lift b), rfl, rfl, rfl⟩

/-- The array reads, with the bounds report of `get!`. -/
def arrayPrimitives : Primitives where
  meaning := arrayMeaning
  admissible m :=
    ⟨fun rt caller q o _ pre v h w r => array_preserves m rt caller q o pre.owned v h w r,
     fun ρ q args h k w => array_equivariant ρ q args h k w⟩
  pure _ q ys := fun _ _ _ _ same => array_pure q ys _ _ _ _ same

end Fir.Compiler.Primitives
