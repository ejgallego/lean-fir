import Fir.Compiler.ArrayHost
import Fir.Compiler.ArrayWrites
import Fir.LeanIR.Spec.Proofs.Liveness

/-!
# Primitives that consume arguments

For a scalar primitive that takes ownership of an argument, the host reads
the contents, builds the result and releases the consumed leaf objects.
`Array.push` can transfer references into the result. Its array plan accounts
for that transfer, including when a shared receiver requires a copy.
Empty-array constructors borrow their capacity and share the array planner.

`CallState` provides the ownership and loan invariants used by both paths.
-/

set_option autoImplicit false
namespace Fir.Compiler.Primitives

open Lean Fir.LeanIR Fir.LeanIR.Spec Fir.Compiler Fir.Compiler.Contract

/-! ## The arguments that a call consumes -/

/-- The objects of which the call gives up a share, with repetitions. -/
def taken (ps : List Spec.Param) (vs : List (Value .bits32)) : List Location :=
  (ps.zip vs).filterMap fun (p, v) => if p.borrow then none else v.loc?

def releaseAll (h : Heap .bits32) (ls : List Location) : Exec (Heap .bits32) :=
  ls.foldlM (fun h l => release h (.object (.heap l))) h

/-- The meaning of a table row for a call that may consume arguments. -/
def ownedMeaning (run : List Content → Option Content) (req : Request .bits32)
    (h : Heap .bits32) (w : Nat) : Reply .bits32 :=
  if req.resultMode == .owned then
    match (contents h req.args).bind run with
    | none => .refuse "unsupported arguments"
    | some c =>
      if answerable c && (build h c).2.matchesType req.result then
        match releaseAll (build h c).1 (taken req.params.toList req.args.toList) with
        | .ok h' => .ok (build h c).2 h' w
        | .error _ => .refuse "unsupported ownership"
      else .refuse "unsupported result"
  else .refuse "unsupported ownership"

theorem ownedMeaning_ok {run : List Content → Option Content} {q : Request .bits32}
    {h h' : Heap .bits32} {w w' : Nat} {v : Value .bits32} {r : Option String}
    (ok : ownedMeaning run q h w = .ok v h' w' r) :
    q.resultMode = .owned ∧ ∃ cs c, contents h q.args = some cs ∧ run cs = some c ∧ answerable c = true ∧
      (build h c).2.matchesType q.result = true ∧ v = (build h c).2 ∧
      releaseAll (build h c).1 (taken q.params.toList q.args.toList) = .ok h' ∧ w' = w ∧ r = none := by
  unfold ownedMeaning at ok
  split at ok
  · next mode =>
    split at ok
    · cases ok
    · next c found =>
      split at ok
      · next fine =>
        rw [Bool.and_eq_true] at fine
        obtain ⟨cs, some, ran⟩ := Option.bind_eq_some_iff.mp found
        split at ok
        · next out =>
          cases ok
          refine ⟨?_, cs, c, some, ran, fine.1, fine.2, rfl, out, rfl, rfl⟩
          cases e : q.resultMode with
          | owned => rfl
          | borrowed => rw [e] at mode; cases mode
        · cases ok
      · cases ok
  · cases ok

/-! ## The release of one object without references -/

/-- The cell after the release of a share, if the cell has one. -/
def drop (c : HeapCell .bits32) : Option (HeapCell .bits32) :=
  if !c.live then none
  else if c.persistent || c.frozen then some c
  else if c.rc = 0 then none
  else if 1 < c.rc then some { c with rc := c.rc - 1 }
  else some { c with live := false, rc := 0 }

/-- Cells without references, so that a release stays in the cell. -/
def Leaves (h : Heap .bits32) (ls : List Location) : Prop :=
  ∀ l ∈ ls, ∃ c, h[l]? = some c ∧ c.object.fields = #[]

theorem set_self {h : Heap .bits32} {l : Location} {c : HeapCell .bits32} (cell : h[l]? = some c) :
    h.setIfInBounds l c = h := by
  apply Array.ext_getElem?
  intro i
  rw [Array.getElem?_setIfInBounds]
  split
  · next e => subst e; rw [cell]; simp [(Array.getElem?_eq_some_iff.mp cell).1]
  · rfl

theorem release_leaf {h : Heap .bits32} {l : Location} {c : HeapCell .bits32} (cell : h[l]? = some c)
    (leaf : c.object.fields = #[]) :
    release h (.object (.heap l)) = match drop c with
      | some d => .ok (h.setIfInBounds l d)
      | none => .error .invalid := by
  have size : h.size = (h.size - 1) + 1 := by
    have := (Array.getElem?_eq_some_iff.mp cell).1; omega
  unfold release
  simp only [Bool.not_true, Bool.false_eq_true, ↓reduceIte]
  rw [size, releaseAt]
  unfold drop
  cases alive : c.live with
  | false => simp [live, cell, need, ensure, alive, bind, Except.bind]
  | true =>
    rw [live_of cell alive]
    simp only [bind, Except.bind, Bool.not_true, Bool.false_eq_true, ↓reduceIte]
    split
    · simp [set_self cell, pure, Except.pure]
    · by_cases zero : c.rc = 0
      · simp [ensure, zero]
      · have pos : c.rc > 0 := Nat.pos_of_ne_zero zero
        simp only [ensure, pos, decide_true, ↓reduceIte, zero]
        split
        · simp [alive, pure, Except.pure]
        · simp [leaf, pure, Except.pure]

theorem drop_same {c d : HeapCell .bits32} (ok : drop c = some d) :
    d.object = c.object ∧ d.persistent = c.persistent ∧ d.frozen = c.frozen ∧ c.live = true ∧
      ((c.persistent ∨ c.frozen) → d = c) := by
  unfold drop at ok
  split at ok
  · cases ok
  next alive =>
  have alive : c.live = true := by simpa using alive
  split at ok
  · cases ok; exact ⟨rfl, rfl, rfl, alive, fun _ => rfl⟩
  next plain =>
  have no : ¬ (c.persistent = true ∨ c.frozen = true) := by simpa using plain
  split at ok
  · cases ok
  split at ok <;> cases ok <;> exact ⟨rfl, rfl, rfl, alive, fun is => absurd is no⟩

/-- What a release of the objects `ls` leaves: every cell keeps its object, only the
cells in `ls` change, and permanent cells do not change at all. -/
structure Dropped (ls : List Location) (h k : Heap .bits32) : Prop where
  size : k.size = h.size
  cell : ∀ l c, h[l]? = some c → ∃ d, k[l]? = some d ∧ d.object = c.object ∧
    d.persistent = c.persistent ∧ d.frozen = c.frozen ∧ (d.live = true → c.live = true) ∧
    ((l ∉ ls ∨ c.persistent ∨ c.frozen) → d = c)

theorem Dropped.back {ls : List Location} {h k : Heap .bits32} (x : Dropped ls h k) {l : Location}
    {d : HeapCell .bits32} (at_ : k[l]? = some d) : ∃ c, h[l]? = some c ∧ d.object = c.object ∧
      d.persistent = c.persistent ∧ d.frozen = c.frozen ∧ (d.live = true → c.live = true) := by
  have lt : l < h.size := x.size ▸ (Array.getElem?_eq_some_iff.mp at_).1
  obtain ⟨d', at', a, b, c, e, _⟩ := x.cell l _ (Array.getElem?_eq_getElem lt)
  cases at_.symm.trans at'
  exact ⟨_, Array.getElem?_eq_getElem lt, a, b, c, e⟩

theorem Dropped.step {l : Location} {ls : List Location} {h k : Heap .bits32} {c d : HeapCell .bits32}
    (cell : h[l]? = some c) (ok : drop c = some d) (rest : Dropped ls (h.setIfInBounds l d) k) :
    Dropped (l :: ls) h k := by
  obtain ⟨object, persistent, frozen, alive, same⟩ := drop_same ok
  have lt := (Array.getElem?_eq_some_iff.mp cell).1
  refine ⟨by simpa using rest.size, fun i b at_ => ?_⟩
  by_cases e : l = i
  · subst e
    cases cell.symm.trans at_
    obtain ⟨x, atx, o, p, f, _, keep⟩ := rest.cell l d (by simp [lt])
    refine ⟨x, atx, o.trans object, p.trans persistent, f.trans frozen, fun _ => alive, ?_⟩
    rintro (no | perm)
    · exact absurd List.mem_cons_self no
    · have eq := same perm
      subst eq
      exact keep (.inr perm)
  · obtain ⟨x, atx, o, p, f, liv, keep⟩ := rest.cell i b (by rw [Array.getElem?_setIfInBounds, ite_eq_right e]; exact at_)
    exact ⟨x, atx, o, p, f, liv, fun why => keep (why.imp_left fun no mem => no (List.mem_cons_of_mem _ mem))⟩

theorem Leaves.step {l : Location} {ls : List Location} {h : Heap .bits32} {c d : HeapCell .bits32}
    (leaves : Leaves h (l :: ls)) (cell : h[l]? = some c) (same : d.object = c.object) :
    Leaves (h.setIfInBounds l d) ls := by
  intro i mem
  obtain ⟨b, at_, leaf⟩ := leaves i (List.mem_cons_of_mem _ mem)
  rw [Array.getElem?_setIfInBounds]
  split
  · next e =>
    subst e
    cases cell.symm.trans at_
    exact ⟨d, by simp [(Array.getElem?_eq_some_iff.mp cell).1], same ▸ leaf⟩
  · exact ⟨b, at_, leaf⟩

theorem releaseAll_cons {l : Location} {ls : List Location} {h : Heap .bits32} {c : HeapCell .bits32}
    (cell : h[l]? = some c) (leaf : c.object.fields = #[]) :
    releaseAll h (l :: ls) = match drop c with
      | some d => releaseAll (h.setIfInBounds l d) ls
      | none => .error .invalid := by
  unfold releaseAll
  rw [List.foldlM_cons, release_leaf cell leaf]
  cases drop c <;> rfl

theorem releaseAll_dropped {ls : List Location} {h k : Heap .bits32} (leaves : Leaves h ls)
    (ok : releaseAll h ls = .ok k) : Dropped ls h k := by
  induction ls generalizing h with
  | nil => cases ok; exact ⟨rfl, fun l c at_ => ⟨c, at_, rfl, rfl, rfl, id, fun _ => rfl⟩⟩
  | cons l ls ih =>
    obtain ⟨c, cell, leaf⟩ := leaves l List.mem_cons_self
    rw [releaseAll_cons cell leaf] at ok
    split at ok
    · next d gone => exact .step cell gone (ih (leaves.step cell (drop_same gone).1) ok)
    · cases ok

/-! ## Accounting -/

variable {m : Spec.Module} {o : OpenSlots}

/-- Shares paid for the arguments are enough to release them. -/
theorem releaseAll_paid {ls : List Location} {h : Heap .bits32} {r : Shares} (leaves : Leaves h ls)
    (paid : Account m h o (give r (ls.map fun l => (.object (.heap l) : Value .bits32)))) (keep : Reserved o r) :
    ∃ k, releaseAll h ls = .ok k ∧ Account m k o r := by
  induction ls generalizing h with
  | nil => exact ⟨h, rfl, by simpa using paid⟩
  | cons l ls ih =>
    obtain ⟨c, cell, leaf⟩ := leaves l List.mem_cons_self
    rw [List.map_cons, give_cons] at paid
    obtain ⟨c', cell', alive⟩ := paid.liveAt (i := l) (by simp [pay, Value.loc?]; omega)
    cases cell.symm.trans cell'
    have count := (paid.atCell cell alive).2
    have ran := release_leaf cell leaf
    rw [releaseAll_cons cell leaf]
    have some_ : ∃ d, drop c = some d := by
      unfold drop
      simp only [alive, Bool.not_true, Bool.false_eq_true, ↓reduceIte]
      split
      · exact ⟨_, rfl⟩
      · next plain =>
        have : c.rc ≠ 0 := by
          rcases count with ⟨p, _⟩ | ⟨_, f, _⟩ | ⟨_, _, pos, _⟩
          · simp [p] at plain
          · simp [f] at plain
          · omega
        rw [ite_eq_right this]
        split <;> exact ⟨_, rfl⟩
    obtain ⟨d, gone⟩ := some_
    rw [gone] at ran ⊢
    exact ih (leaves.step cell (drop_same gone).1) (paid.release_run keep.give ran)

theorem requestRoots_shares (caller : Roots) (ps : List Spec.Param) (vs : List (Value .bits32)) :
    let r := (ps.zip vs).foldl (fun acc (p, v) => acc.add v p.borrow) caller
    (∀ l, r.owned.count l = caller.owned.count l + (taken ps vs).count l) ∧
      ∀ l ∈ caller.borrowed, l ∈ r.borrowed := by
  induction ps generalizing vs caller with
  | nil => exact ⟨fun _ => rfl, fun _ => id⟩
  | cons p ps ih =>
    cases vs with
    | nil => exact ⟨fun _ => rfl, fun _ => id⟩
    | cons v vs =>
      obtain ⟨owned, borrowed⟩ := ih (caller.add v p.borrow) vs
      simp only [List.zip_cons_cons, List.foldl_cons]
      refine ⟨fun l => ?_, fun l mem => borrowed l ?_⟩
      · rw [owned l]
        unfold taken
        rw [List.zip_cons_cons]
        cases e : v.loc? <;> cases b : p.borrow <;>
          simp [Roots.add, e, b, List.count_cons] <;> omega
      · unfold Roots.add
        cases v.loc? with
        | none => exact mem
        | some => cases p.borrow <;> simp [mem]

theorem hits_heaps (ls : List Location) (l : Location) :
    hits (ls.map fun l => (.object (.heap l) : Value .bits32)) l = ls.count l := by
  unfold hits
  rw [List.countP_map]
  rfl

theorem requestRoots_eq (caller : Roots) (q : Request .bits32) :
    requestRoots caller q = (q.params.toList.zip q.args.toList).foldl (fun acc (p, v) => acc.add v p.borrow) caller := by
  unfold requestRoots
  rw [← Array.foldl_toList, Array.toList_zip]

/-- What the caller backs stays alive when the call has given up its own shares. -/
theorem CallerOwned.stays {h h₁ k : Heap .bits32} {caller : Roots} {ls : List Location}
    (old : ∀ (l : Location) (c : HeapCell .bits32), h[l]? = some c → h₁[l]? = some c) (dropped : Dropped ls h₁ k)
    {r : Shares} (more : ∀ l ∈ caller.owned, 0 < r l) (acc : Account m k o r) {l : Location}
    (own : CallerOwned h o caller l) : LiveAt k l := by
  induction own with
  | own mem => exact acc.liveAt (Nat.add_pos_left (more _ mem) _)
  | permanent cell alive perm =>
    obtain ⟨d, at_, _, _, _, _, keep⟩ := dropped.cell _ _ (old _ _ cell)
    exact ⟨d, at_, by rw [keep (.inr perm)]; exact alive⟩
  | field _ cell _ edge closed points ih =>
    obtain ⟨d, at_, alive⟩ := ih
    obtain ⟨d', at', object, _⟩ := dropped.cell _ _ (old _ _ cell)
    cases at_.symm.trans at'
    exact acc.liveAt (Nat.add_pos_right _ (edge_count at_ alive (object ▸ edge) closed points))

theorem taken_mem {ps : List Spec.Param} {vs : List (Value .bits32)} {l : Location} (mem : l ∈ taken ps vs) :
    .object (.heap l) ∈ vs := by
  obtain ⟨⟨p, v⟩, inside, eq⟩ := List.mem_filterMap.mp mem
  have : v = .object (.heap l) := by
    simp only at eq
    split at eq
    · cases eq
    · cases v with
      | object r => cases r <;> cases eq; rfl
      | _ => cases eq
  exact this ▸ (List.of_mem_zip inside).2

theorem content_of_mem {h : Heap .bits32} {vs : List (Value .bits32)} {cs : List Content}
    (ok : vs.mapM (content h) = some cs) : ∀ v ∈ vs, ∃ c, content h v = some c := by
  induction vs generalizing cs with
  | nil => intro v mem; cases mem
  | cons x xs ih =>
    intro v mem
    simp only [List.mapM_cons, Option.bind_eq_bind, Option.bind_eq_some_iff] at ok
    obtain ⟨y, hy, ys, hys, _⟩ := ok
    rcases List.mem_cons.mp mem with rfl | mem
    · exact ⟨y, hy⟩
    · exact ih hys v mem

theorem taken_leaves {h : Heap .bits32} {q : Request .bits32} {cs : List Content}
    (read : contents h q.args = some cs) : Leaves h (taken q.params.toList q.args.toList) := by
  intro l mem
  obtain ⟨x, ok⟩ := content_of_mem read _ (taken_mem mem)
  simp only [content, Option.bind_eq_bind, Option.bind_eq_some_iff] at ok
  obtain ⟨c, cell, fine⟩ := ok
  refine ⟨c, cell, ?_⟩
  split at fine
  · next both =>
    rw [Bool.and_eq_true] at both
    generalize c.object = x at both
    cases x <;> first | rfl | (cases both.2)
  · cases fine

theorem build_old {h : Heap .bits32} {l : Location} {c : HeapCell .bits32} (x : Content)
    (cell : h[l]? = some c) : (build h x).1[l]? = some c := by
  have lt := (Array.getElem?_eq_some_iff.mp cell).1
  cases x with
  | leaf => simp only [build, alloc]; rw [Array.getElem?_push_lt lt, ← cell, Array.getElem?_eq_getElem lt]
  | _ => exact cell

theorem build_size {h : Heap .bits32} (x : Content) : h.size ≤ (build h x).1.size := by
  cases x <;> simp [build, alloc]

theorem Leaves.built {h : Heap .bits32} {ls : List Location} (leaves : Leaves h ls) (x : Content) :
    Leaves (build h x).1 ls := fun l mem =>
  let ⟨c, cell, leaf⟩ := leaves l mem
  ⟨c, build_old x cell, leaf⟩

/-- The heap with the result, before the arguments are released. -/
theorem ownership_build {rt : Runtime .bits32} {r : Roots} (ok : Ownership m rt r o) {c : Content}
    (fine : answerable c = true) :
    Ownership m { rt with heap := (build rt.heap c).1 } (r.add (build rt.heap c).2) o := by
  cases c with
  | leaf obj =>
    obtain ⟨wf, none⟩ := answerable_leaf fine m
    exact ownership_push ok wf none
  | _ => exact ok

/-- After the call, the caller has its shares and the result, and the arguments have been paid. -/
theorem releaseAll_call {rt : Runtime .bits32} {caller : Roots} {q : Request .bits32}
    (pre : CallState m rt caller q o) {cs : List Content} (read : contents rt.heap q.args = some cs) {c : Content}
    (fine : answerable c = true) :
    ∃ k, releaseAll (build rt.heap c).1 (taken q.params.toList q.args.toList) = .ok k ∧
      Account m k o (caller.add (build rt.heap c).2).shares := by
  have built := ownership_build pre.owned fine
  obtain ⟨count, _⟩ := requestRoots_shares caller q.params.toList q.args.toList
  rw [← requestRoots_eq] at count
  have add (r : Roots) (v : Value .bits32) (l) : (r.add v).shares l = r.shares l + if v.loc? = some l then 1 else 0 := by
    cases e : v.loc? <;> simp [Roots.add, Roots.shares, e, List.count_cons]
  refine releaseAll_paid ((taken_leaves read).built c) ?_ ?_
  · have := built.account
    refine cast (congrArg (Account m _ o) (funext fun l => ?_)) this
    rw [add, give, hits_heaps, add]
    simp only [Roots.shares, count l]
    omega
  · intro l open_
    have pos := pre.owned.permissions.reserved l open_
    have none : (taken q.params.toList q.args.toList).count l = 0 := by
      rw [List.count_eq_zero]
      intro mem
      exact open_ (pre.closed l (.root (Array.mem_toList_iff.mp (taken_mem mem)) rfl))
    simp only [Roots.shares, count l, none] at pos
    rw [add]
    simp only [Roots.shares]
    omega

theorem owned_preserves (run : List Content → Option Content)
    (rt : Runtime .bits32) (caller : Roots) (q : Request .bits32)
    (pre : CallState m rt caller q o) (v : Value .bits32) (k : Heap .bits32) (w : Nat)
    (r : Option String) (reply : ownedMeaning run q rt.heap rt.world = .ok v k w r) :
    LeafPost m rt caller q o v k w r := by
  obtain ⟨mode, cs, c, read, _, fine, typed, rfl, ran, rfl, rfl⟩ := ownedMeaning_ok reply
  obtain ⟨k', ran', acc⟩ := releaseAll_call pre read fine
  cases ran.symm.trans ran'
  have dropped := releaseAll_dropped ((taken_leaves read).built c) ran
  have built := ownership_build pre.owned fine
  have old : ∀ l d, rt.heap[l]? = some d → (build rt.heap c).1[l]? = some d := fun _ _ => build_old c
  have more : ∀ l ∈ caller.owned, 0 < (caller.add (build rt.heap c).2).shares l := by
    intro l mem
    have : 0 < caller.owned.count l := List.count_pos_iff.mpr mem
    unfold Roots.shares Roots.add
    cases (build rt.heap c).2.loc? <;> simp [List.count_cons] <;> omega
  have stays {l} (own : CallerOwned rt.heap o caller l) : LiveAt k l :=
    CallerOwned.stays old dropped more acc own
  obtain ⟨count, lent⟩ := requestRoots_shares caller q.params.toList q.args.toList
  rw [← requestRoots_eq] at count lent
  have sub : Subgraph (build rt.heap c).1 k := by
    constructor
    · rintro l ⟨x, cell, alive, perm⟩
      obtain ⟨d, at_, _, _, _, _, keep⟩ := dropped.cell l x cell
      have := keep (.inr (.inl perm)); subst this
      exact ⟨d, at_, alive, perm⟩
    · intro l d at_ alive
      obtain ⟨x, cell, object, persistent, _, liv⟩ := dropped.back at_
      exact ⟨x, cell, liv alive, object, persistent⟩
  refine
    { bounds := fun b => by rw [no_bounds read] at b; cases b
      loan := fun b => by rw [mode] at b; cases b
      typed := typed
      monotone := dropped.size ▸ build_size c
      privateWorld := fun _ => rfl
      preserved := ?_
      frame := ?_
      immutable := ?_ }
  · rw [mode, show (ResultMode.owned == ResultMode.borrowed) = false from rfl]
    refine Account.ownership (rt := { rt with heap := k, world := rt.world }) acc (sub.forest built.forest) ⟨?_, ?_⟩
      (Globals.move (rt := { rt with heap := (build rt.heap c).1 }) built.global rfl sub.perm)
    · intro i mem
      have mem : i ∈ caller.borrowed := by
        unfold Roots.add at mem
        cases e : (build rt.heap c).2.loc? <;> simpa [e] using mem
      cases pre.backed i (lent i mem) with
      | own own => exact .inl (List.count_pos_iff.mp (more i own))
      | permanent cell alive perm =>
        obtain ⟨d, at_, _, _, _, _, keep⟩ := dropped.cell _ _ (old _ _ cell)
        have := keep (.inr perm); subst this
        exact .inr (.inr ⟨d, at_, alive, perm⟩)
      | @field l x b v _ own cell _ edge closed points =>
        obtain ⟨d, at_, alive⟩ := stays own
        obtain ⟨d', at', object, _⟩ := dropped.cell _ _ (old _ _ cell)
        cases at_.symm.trans at'
        exact .inr (.inl ⟨l, d, b, v, at_, alive, object ▸ edge, closed, points⟩)
    · intro i j op
      obtain ⟨one, slots, notLent, cells⟩ := built.permissions.openSlot i j op
      have none : (taken q.params.toList q.args.toList).count i = 0 := by
        rw [List.count_eq_zero]
        intro mem
        have := pre.closed i (.root (Array.mem_toList_iff.mp (taken_mem mem)) rfl) j
        rw [this] at op; cases op
      have one' : (caller.add (build rt.heap c).2).owned.count i = 1 := by
        have := count i
        rw [none] at this
        unfold Roots.add at one ⊢
        cases e : (build rt.heap c).2.loc? <;> simp_all [List.count_cons]
      obtain ⟨x, _, cell, unique, _⟩ := built.opened i j op
      have alive : x.live = true := by simp [HeapCell.exclusive] at unique; exact unique.1.1.1
      refine ⟨one', ?_, fun mem => notLent ?_, fun d at_ => ?_⟩
      · obtain ⟨d, at_, _, _, _, _, keep⟩ := dropped.cell i x cell
        have := keep (.inl (List.count_eq_zero.mp none)); subst this
        have before := (built.account.atCell cell alive).2
        have after := (acc.atCell at_ alive).2
        obtain ⟨a, b, _⟩ := cells d cell
        simp only [ValidRC, a, b, Bool.false_eq_true, false_and, and_false, true_and, false_or] at before after
        have before : d.rc = _ := before.2.2
        rw [show ((requestRoots caller q).add (build rt.heap c).2).shares i = 1 from one,
          show slotCount (build rt.heap c).1 o i = 0 from slots] at before
        have after : d.rc = 1 + slotCount k o i := after.2.2.trans (congrArg (· + slotCount k o i) one')
        change slotCount k o i = 0
        omega
      · unfold Roots.add at mem ⊢
        cases e : (build rt.heap c).2.loc? <;> simp only [e, Bool.false_eq_true, ↓reduceIte] at mem ⊢ <;> exact lent i mem
      · obtain ⟨x, cell, object, persistent, frozen, _⟩ := dropped.back at_
        obtain ⟨a, b, y, is, lt⟩ := cells x cell
        exact ⟨persistent.trans a, frozen.trans b, y, object.trans is, lt⟩
  · intro l lt apart
    have here := Array.getElem?_eq_getElem lt
    obtain ⟨d, at_, _, _, _, _, keep⟩ := dropped.cell l _ (old l _ here)
    have := keep (.inl fun mem => apart (.root (Array.mem_toList_iff.mp (taken_mem mem)) rfl))
    rw [at_, this, here]
  · intro l x cell alive prot
    obtain ⟨d, at_, live_⟩ := stays (Protected.owned pre.backed prot)
    obtain ⟨d', at', object, persistent, frozen, _⟩ := dropped.cell l x (old l x cell)
    cases at_.symm.trans at'
    exact ⟨d, at_, live_, object, fun p => persistent.trans p, fun f => .inl (frozen.trans f)⟩

/-! ## Equal calls and renamed calls -/

theorem renamed_set {ρ : Renaming} {h k : Heap .bits32} {i j : Location} {c d c' d' : HeapCell .bits32}
    (heaps : ρ.heap h k) (pair : ρ.pairs i j) (hi : h[i]? = some c) (hj : k[j]? = some d)
    (sc : c'.object = c.object) (sd : d'.object = d.object)
    (head : c'.rc = d'.rc ∧ c'.live = d'.live ∧ c'.persistent = d'.persistent ∧ c'.frozen = d'.frozen) :
    ρ.heap (h.setIfInBounds i c') (k.setIfInBounds j d') := by
  refine ⟨by simpa using heaps.1, by simpa using heaps.2.1, fun x y p => ?_⟩
  obtain ⟨a, b, ha, hb, rest⟩ := heaps.2.2 x y p
  by_cases e : i = x
  · subst e
    cases ρ.unique p pair
    cases hi.symm.trans ha
    cases hj.symm.trans hb
    refine ⟨c', d', by simp [(Array.getElem?_eq_some_iff.mp hi).1], by simp [(Array.getElem?_eq_some_iff.mp hj).1],
      head.1, head.2.1, head.2.2.1, head.2.2.2, ?_⟩
    rw [sc, sd]
    exact rest.2.2.2.2
  · have e' : j ≠ y := by
      rintro rfl
      exact e (ρ.injective pair p)
    exact ⟨a, b, by rw [Array.getElem?_setIfInBounds, ite_eq_right e]; exact ha,
      by rw [Array.getElem?_setIfInBounds, ite_eq_right e']; exact hb, rest⟩

theorem drop_congr {c d : HeapCell .bits32} (rc : c.rc = d.rc) (alive : c.live = d.live)
    (persistent : c.persistent = d.persistent) (frozen : c.frozen = d.frozen) :
    (drop c = none ∧ drop d = none) ∨ ∃ c' d', drop c = some c' ∧ drop d = some d' ∧
      c'.rc = d'.rc ∧ c'.live = d'.live ∧ c'.persistent = d'.persistent ∧ c'.frozen = d'.frozen := by
  unfold drop
  rw [← rc, ← alive, ← persistent, ← frozen]
  split
  · exact .inl ⟨rfl, rfl⟩
  split
  · exact .inr ⟨_, _, rfl, rfl, rc, alive, persistent, frozen⟩
  split
  · exact .inl ⟨rfl, rfl⟩
  split <;> exact .inr ⟨_, _, rfl, rfl, rfl, rfl, rfl, rfl⟩

inductive Both (P : Location → Location → Prop) : List Location → List Location → Prop where
  | nil : Both P [] []
  | cons {i j ls ks} : P i j → Both P ls ks → Both P (i :: ls) (j :: ks)

theorem releaseAll_renamed {ρ : Renaming} {ls ks : List Location} {h k : Heap .bits32} (heaps : ρ.heap h k)
    (pairs : Both ρ.pairs ls ks) (left : Leaves h ls) (right : Leaves k ks) :
    (∃ e e', releaseAll h ls = .error e ∧ releaseAll k ks = .error e') ∨
    ∃ h' k', releaseAll h ls = .ok h' ∧ releaseAll k ks = .ok k' ∧ ρ.heap h' k' := by
  induction pairs generalizing h k with
  | nil => exact .inr ⟨h, k, rfl, rfl, heaps⟩
  | @cons i j ls ks pair _ ih =>
    obtain ⟨c, hi, leaf⟩ := left i List.mem_cons_self
    obtain ⟨d, hj, leaf'⟩ := right j List.mem_cons_self
    obtain ⟨c₀, d₀, hi', hj', rc, alive, persistent, frozen, _⟩ := heaps.2.2 i j pair
    cases hi.symm.trans hi'
    cases hj.symm.trans hj'
    rw [releaseAll_cons hi leaf, releaseAll_cons hj leaf']
    rcases drop_congr rc alive persistent frozen with ⟨a, b⟩ | ⟨c', d', a, b, head⟩
    · rw [a, b]; exact .inl ⟨_, _, rfl, rfl⟩
    · rw [a, b]
      exact ih (renamed_set heaps pair hi hj (drop_same a).1 (drop_same b).1 head)
        (left.step hi (drop_same a).1) (right.step hj (drop_same b).1)

theorem taken_related {R : Value .bits32 → Value .bits32 → Prop} {P : Location → Location → Prop}
    (one : ∀ v w, R v w → (v.loc? = none ∧ w.loc? = none) ∨ ∃ i j, v.loc? = some i ∧ w.loc? = some j ∧ P i j)
    (ps : List Spec.Param) {xs ys : Array (Value .bits32)} (all : TraceRel R xs ys) :
    Both P (taken ps xs.toList) (taken ps ys.toList) := by
  obtain ⟨size, each⟩ := all
  obtain ⟨xs⟩ := xs
  obtain ⟨ys⟩ := ys
  simp only [List.size_toArray, List.getElem_toArray] at size each
  induction xs generalizing ps ys with
  | nil =>
    cases ys with
    | nil => cases ps <;> exact .nil
    | cons => simp at size
  | cons x xs ih =>
    cases ys with
    | nil => simp at size
    | cons y ys =>
      cases ps with
      | nil => exact .nil
      | cons p ps =>
        have rest := ih ps ys (by simpa using size) fun i p q => by
          simpa using each (i + 1) (by simpa using p) (by simpa using q)
        have first := one x y (each 0 (by simp) (by simp))
        unfold taken at rest ⊢
        simp only [List.zip_cons_cons, List.filterMap_cons]
        cases p.borrow with
        | true => simpa using rest
        | false =>
          rcases first with ⟨a, b⟩ | ⟨i, j, a, b, pair⟩
          · simpa [a, b] using rest
          · simpa [a, b] using Both.cons pair rest

/-- Equal contents give the same refusal, or the same new content and a release on both sides. -/
theorem ownedMeaning_agree (run : List Content → Option Content) (q : Request .bits32)
    (ys : Array (Value .bits32)) (h k : Heap .bits32) (w z : Nat) (same : contents h q.args = contents k ys) :
    (∃ s, ownedMeaning run q h w = .refuse s ∧ ownedMeaning run { q with args := ys } k z = .refuse s) ∨
    ∃ c cs, answerable c = true ∧ contents h q.args = some cs ∧ contents k ys = some cs ∧
      (ownedMeaning run q h w = match releaseAll (build h c).1 (taken q.params.toList q.args.toList) with
        | .ok h' => .ok (build h c).2 h' w
        | .error _ => .refuse "unsupported ownership") ∧
      ownedMeaning run { q with args := ys } k z = match releaseAll (build k c).1 (taken q.params.toList ys.toList) with
        | .ok k' => .ok (build k c).2 k' z
        | .error _ => .refuse "unsupported ownership" := by
  have typed (c : Content) : (build h c).2.matchesType q.result = (build k c).2.matchesType q.result := by
    cases c <;> rfl
  unfold ownedMeaning
  simp only [← same]
  split
  · cases read : contents h q.args with
    | none => exact .inl ⟨_, rfl, rfl⟩
    | some cs =>
      simp only [Option.bind_some]
      cases run cs with
      | none => exact .inl ⟨_, rfl, rfl⟩
      | some c =>
        simp only [← typed c]
        split
        · next fine =>
          rw [Bool.and_eq_true] at fine
          exact .inr ⟨c, cs, fine.1, rfl, rfl, rfl, rfl⟩
        · exact .inl ⟨_, rfl, rfl⟩
  · exact .inl ⟨_, rfl, rfl⟩

theorem renamed_build {ρ : Renaming} {h k : Heap .bits32} (heaps : ρ.heap h k) {c : Content}
    (fine : answerable c = true) : ∃ σ : Renaming, (∀ i j, ρ.pairs i j → σ.pairs i j) ∧
      (∀ i j, σ.pairs i j → ρ.pairs i j ∨ (h.size ≤ i ∧ k.size ≤ j)) ∧
      σ.value (build h c).2 (build k c).2 ∧ σ.heap (build h c).1 (build k c).1 := by
  cases c with
  | leaf o => exact renamed_grow heaps o (answerable_isLeaf fine)
  | _ => exact ⟨ρ, fun _ _ => id, fun _ _ => .inl, rfl, heaps⟩

theorem owned_equivariant (run : List Content → Option Content) (ρ : Renaming) (q : Request .bits32)
    (args : Array (Value .bits32)) (h k : Heap .bits32) (w : Nat) (heaps : ρ.heap h k)
    (related : TraceRel ρ.value q.args args) :
    ρ.reply h k (ownedMeaning run q h w) (ownedMeaning run { q with args } k w) := by
  rcases ownedMeaning_agree run q args h k w w (contents_of (fun _ _ => content_renamed heaps) related) with
    ⟨s, a, b⟩ | ⟨c, cs, fine, read, read', a, b⟩
  · rw [a, b]; rfl
  · obtain ⟨σ, wider, fresh, new, all⟩ := renamed_build heaps fine
    have pairs : Both σ.pairs (taken q.params.toList q.args.toList) (taken q.params.toList args.toList) := by
      refine taken_related (fun v u rel => ?_) q.params.toList related
      unfold Renaming.value at rel
      split at rel
      · exact .inr ⟨_, _, rfl, rfl, wider _ _ rel⟩
      · next apart =>
        subst rel
        cases v with
        | object x =>
          cases x with
          | heap i => exact absurd rfl (apart i i rfl)
          | tagged => exact .inl ⟨rfl, rfl⟩
        | _ => exact .inl ⟨rfl, rfl⟩
    have right := taken_leaves (q := { q with args }) read'
    rw [a, b]
    rcases releaseAll_renamed all pairs ((taken_leaves read).built c) (right.built c) with
      ⟨e, e', x, y⟩ | ⟨h', k', x, y, heaps'⟩
    · rw [x, y]; rfl
    · rw [x, y]; exact ⟨rfl, rfl, σ, wider, fresh, new, heaps'⟩

theorem owned_pure (run : List Content → Option Content) (q : Request .bits32)
    (ys : Array (Value .bits32)) {rt rt' : Runtime .bits32} {caller caller' : Roots} {o o' : OpenSlots}
    (call : CallState m rt caller q o) (call' : CallState m rt' caller' { q with args := ys } o')
    (related : TraceRel (Same rt.heap rt'.heap) q.args ys) :
    match ownedMeaning run q rt.heap rt.world, ownedMeaning run { q with args := ys } rt'.heap rt'.world with
    | .ok v h' w' r, .ok u k' z' s => Same h' k' v u ∧ r = s ∧ w' = rt.world ∧ z' = rt'.world
    | .refuse a, .refuse b | .panic a, .panic b => a = b
    | _, _ => False := by
  rcases ownedMeaning_agree run q ys rt.heap rt'.heap rt.world rt'.world
      (contents_of (fun _ _ => content_same) related) with ⟨s, a, b⟩ | ⟨c, cs, fine, read, read', a, b⟩
  · rw [a, b]
  · obtain ⟨h', x, _⟩ := releaseAll_call call read fine
    obtain ⟨k', y, _⟩ := releaseAll_call call' (q := { q with args := ys }) read' fine
    have left := taken_leaves read
    have right := taken_leaves (q := { q with args := ys }) read'
    have dropped := releaseAll_dropped (left.built c) x
    have dropped' := releaseAll_dropped (right.built c) y
    rw [a, b, x]
    simp only at y ⊢
    rw [y]
    refine ⟨?_, rfl, rfl, rfl⟩
    cases c with
    | erased => exact .erased
    | scalar s => exact .scalar s
    | tagged n p => exact .tagged n p p
    | leaf obj =>
      have none := (answerable_leaf fine { program := { decls := #[] }, metaOf := fun _ => {} }).2
      have last {h h' : Heap .bits32} {ls : List Location} (leaves : Leaves h ls)
          (gone : Dropped ls (build h (.leaf obj)).1 h') : h'[h.size]? = some { object := obj } := by
        obtain ⟨d, at_, _, _, _, _, keep⟩ := gone.cell h.size { object := obj } (by simp [build, alloc])
        rw [at_, keep (.inl fun mem => ?_)]
        obtain ⟨_, cell, _⟩ := leaves _ mem
        exact Nat.lt_irrefl _ (Array.getElem?_eq_some_iff.mp cell).1
      refine .heap (c := { object := obj }) (d := { object := obj }) (last left dropped) (last right dropped')
        rfl rfl rfl ?_
      intro n v w e
      simp [none] at e

/-! ## The table -/

/-- The consuming array rows supported by both the source and the host.
Interpret the same operation as the request planner. -/
def consumingArrayWrite (n : Name) : Bool :=
  match writeOp n with
  | some .push => true
  | _ => false

theorem consumingArrayWrite_iff {n : Name} : consumingArrayWrite n = true ↔ n = ``Array.push := by
  constructor
  · intro yes
    unfold consumingArrayWrite writeOp at yes
    split at yes
    · next eq => split at eq <;> cases eq <;> rfl
    · contradiction
  · rintro rfl
    rfl

/-- The source and host choose one route from the same name and ownership
test. The array branch carries the evidence needed for purity and for
running independently of the closure descriptor table. -/
inductive CallRoute (n : Name) where
  | table
  | scalar
  | array (supported : isArrayAlloc n = true ∨ n = ``Array.push)
  | byteArrayEmpty (supported : n = ``ByteArray.emptyWithCapacity)
  | byteArrayPush (supported : n = ``ByteArray.push)

def callRoute (n : Name) (lent : Bool) : CallRoute n :=
  if lent then
    if alloc : isArrayAlloc n then .array (.inl alloc)
    else if ba : n = ``ByteArray.emptyWithCapacity then .byteArrayEmpty ba
    else .table
  else
    if push : consumingArrayWrite n then .array (.inr (consumingArrayWrite_iff.mp push))
    else if baPush : n = ``ByteArray.push then .byteArrayPush baPush
    else .scalar

theorem callRoute_alloc {n : Name} (alloc : isArrayAlloc n = true) :
    callRoute n true = .array (.inl alloc) := by
  simp [callRoute, alloc]

theorem callRoute_byteArrayEmpty {n : Name} (eq : n = ``ByteArray.emptyWithCapacity) :
    callRoute n true = .byteArrayEmpty eq := by
  subst n
  rfl

theorem callRoute_byteArrayPush {n : Name} (eq : n = ``ByteArray.push) :
    callRoute n false = .byteArrayPush eq := by
  subst n
  rfl

theorem callRoute_push {n : Name} (push : n = ``Array.push) :
    callRoute n false = .array (.inr push) := by
  subst n
  rfl

/-- A successful scalar row can never be an array or capacity-preserving byte-array operation. -/
theorem callRoute_scalar {n : Name} {cs : List Content} {c : Content}
    (row : scalarTable n cs = some c) (lent : Bool) :
    callRoute n lent = if lent then .table else .scalar := by
  have other : ¬ (isArrayAlloc n = true ∨ n = ``Array.push ∨
      n = ``ByteArray.emptyWithCapacity ∨ n = ``ByteArray.push) := by
    rw [isArrayAlloc_iff]
    intro array
    have absent : leafTable n = none := by
      rcases array with (rfl | rfl) | rfl | rfl | rfl <;> rfl
    simp [scalarTable, absent] at row
  have noAlloc : ¬ isArrayAlloc n = true := fun a => other (.inl a)
  have noPush : ¬ consumingArrayWrite n = true := fun p => other (.inr (.inl (consumingArrayWrite_iff.mp p)))
  have noBA : n ≠ ``ByteArray.emptyWithCapacity := fun b => other (.inr (.inr (.inl b)))
  have noBAPush : n ≠ ``ByteArray.push := fun b => other (.inr (.inr (.inr b)))
  simp [callRoute, noAlloc, noPush, noBA, noBAPush]

/-- Every answer of the original borrowing table still selects that table. -/
theorem callRoute_table {q : Request .bits32} {h h' : Heap .bits32} {w w' : Nat} {v : Value .bits32}
    {r : Option String} (ok : tablePrimitives.meaning q h w = .ok v h' w' r) :
    allLent q.params q.args = true ∧ callRoute q.name true = .table := by
  cases read : isArrayRead q.name with
  | true =>
    have ok : arrayMeaning q h w = .ok v h' w' r := by
      simp only [tablePrimitives, Contract.Primitives.select, read, ite_true] at ok
      exact ok
    have no : ¬ isArrayAlloc q.name = true := by
      intro alloc
      rcases isArrayAlloc_iff.mp alloc with e | e <;> rw [e] at read <;> cases read
    have noBA : q.name ≠ ``ByteArray.emptyWithCapacity := by
      intro e; rw [e] at read; cases read
    refine ⟨?_, by simp [callRoute, no, noBA]⟩
    unfold arrayMeaning at ok
    split at ok
    · assumption
    · cases ok
  | false =>
    have ok : leafMeaning (scalarTable q.name) q h w = .ok v h' w' r := by
      simp only [tablePrimitives, Contract.Primitives.select, read, Bool.false_eq_true, ite_false] at ok
      exact ok
    obtain ⟨lent, _, _, _, _, row, _⟩ := leafMeaning_ok ok
    exact ⟨lent, callRoute_scalar row true⟩

/-- The array plan handles both borrowed capacities and ownership transfer. -/
def callPrimitives : Primitives where
  meaning q h w :=
    match callRoute q.name (allLent q.params q.args) with
    | .table => tablePrimitives.meaning q h w
    | .scalar => ownedMeaning (scalarTable q.name) q h w
    | .array _ => arrayWriteMeaning q h w
    | .byteArrayEmpty _ => leafMeaning (fn1 ByteArray.emptyWithCapacity) q h w
    | .byteArrayPush _ => ownedMeaning (fn2 ByteArray.push) q h w
  admissible m := by
    constructor
    · intro rt caller q o wf pre v h w r reply
      split at reply
      · exact (tablePrimitives.admissible m).preserves rt caller q o wf pre v h w r reply
      · exact owned_preserves _ rt caller q pre v h w r reply
      · exact arrayWrite_preserves m rt caller q o wf pre.owned pre.closed pre.backed v h w r reply
      · exact leaf_preserves m (fn1 ByteArray.emptyWithCapacity) rt caller q o pre.owned v h w r reply
      · exact owned_preserves _ rt caller q pre v h w r reply
    · intro ρ q args h k w heaps related
      have lent := allLent_congr (R := ρ.value) (fun v w rel => by
        unfold Renaming.value at rel
        split at rel
        · rfl
        · rw [rel]) q.params related
      rw [← lent]
      cases callRoute q.name (allLent q.params q.args) with
      | table => exact (tablePrimitives.admissible m).equivariant ρ q args h k w heaps related
      | scalar => exact owned_equivariant _ ρ q args h k w heaps related
      | array _ => exact arrayWrite_equivariant ρ q args h k w heaps related
      | byteArrayEmpty _ => exact leaf_equivariant (fn1 ByteArray.emptyWithCapacity) ρ q args h k w heaps related
      | byteArrayPush _ => exact owned_equivariant _ ρ q args h k w heaps related
  pure m q ys := fun {rt rt' _ _ _ _} wf wf' call call' related => by
    have lent := allLent_congr (R := Same rt.heap rt'.heap) (fun v w rel => by cases rel <;> rfl) q.params related
    simp only [← lent]
    cases callRoute q.name (allLent q.params q.args) with
    | table => exact tablePrimitives.pure m q ys wf wf' call call' related
    | scalar => exact owned_pure (scalarTable q.name) q ys call call' related
    | array supported =>
      rcases supported with alloc | push
      · have both := arrayAlloc_pure q ys rt.heap rt'.heap rt.world rt'.world related
        simp only [arrayAllocMeaning, alloc, ite_true] at both
        exact both
      · exact arrayWrite_pure_push push wf wf' call call' related
    | byteArrayEmpty _ => exact leaf_pure (fn1 ByteArray.emptyWithCapacity) q ys rt.heap rt'.heap rt.world rt'.world related
    | byteArrayPush _ => exact owned_pure (fn2 ByteArray.push) q ys call call' related

/-- A successful `ByteArray.emptyWithCapacity` call lends its capacity argument. -/
theorem callPrimitives_of_byteArrayEmpty {q : Request .bits32} {h h' : Heap .bits32}
    {w w' : Nat} {v : Value .bits32} {r : Option String}
    (name : q.name = ``ByteArray.emptyWithCapacity)
    (ok : leafMeaning (fn1 ByteArray.emptyWithCapacity) q h w = .ok v h' w' r) :
    allLent q.params q.args = true ∧ callPrimitives.meaning q h w = .ok v h' w' r := by
  obtain ⟨lent, _⟩ := leafMeaning_ok ok
  exact ⟨lent, by simpa only [callPrimitives, lent, callRoute_byteArrayEmpty name] using ok⟩

/-- A `ByteArray.push` call consuming its heap receiver reaches `callPrimitives.meaning`. -/
theorem callPrimitives_of_byteArrayPush {q : Request .bits32} {h h' : Heap .bits32}
    {w w' : Nat} {v : Value .bits32} {r : Option String}
    (name : q.name = ``ByteArray.push) (gives : allLent q.params q.args = false)
    (ok : ownedMeaning (fn2 ByteArray.push) q h w = .ok v h' w' r) :
    callPrimitives.meaning q h w = .ok v h' w' r := by
  simpa only [callPrimitives, gives, callRoute_byteArrayPush name] using ok

/-- The table refuses a call that consumes an object, so its answers are answers of `callPrimitives`. -/
theorem callPrimitives_of_table {q : Request .bits32} {h h' : Heap .bits32} {w w' : Nat} {v : Value .bits32}
    {r : Option String} (ok : tablePrimitives.meaning q h w = .ok v h' w' r) :
    allLent q.params q.args = true ∧ callPrimitives.meaning q h w = .ok v h' w' r := by
  obtain ⟨lent, path⟩ := callRoute_table ok
  exact ⟨lent, by simpa only [callPrimitives, lent, path] using ok⟩

/-- A successful allocation plan lends its two parameters. -/
theorem callPrimitives_of_alloc {q : Request .bits32} {h h' : Heap .bits32} {w w' : Nat}
    {v : Value .bits32} {r : Option String} (ok : arrayAllocMeaning q h w = .ok v h' w' r) :
    allLent q.params q.args = true ∧ callPrimitives.meaning q h w = .ok v h' w' r := by
  unfold arrayAllocMeaning at ok
  split at ok
  · next alloc =>
    obtain ⟨_, op, plan, row, planned, _⟩ := arrayWriteMeaning_ok ok
    obtain ⟨_, _, lends⟩ := planWrite_alloc_lent ((isArrayAlloc_op row).mp alloc) planned
    exact ⟨lends, by simpa only [callPrimitives, lends, callRoute_alloc alloc] using ok⟩
  · cases ok

/-- The parser can only accept an owned heap array as the receiver of a
push. Thus every successful push reaches the write branch of the call table. -/
theorem callPrimitives_of_push {q : Request .bits32} {h h' : Heap .bits32} {w w' : Nat}
    {v : Value .bits32} {r : Option String} (name : q.name = ``Array.push)
    (ok : arrayWriteMeaning q h w = .ok v h' w' r) :
    allLent q.params q.args = false ∧ callPrimitives.meaning q h w = .ok v h' w' r := by
  obtain ⟨_, op, plan, row, planned, _⟩ := arrayWriteMeaning_ok ok
  rw [name, show writeOp ``Array.push = some .push from rfl] at row
  cases row
  obtain ⟨a, y, excl, rfl⟩ := planWrite_of_push planned
  obtain ⟨_, _, _, _, _, _, shape, _, owned, _, _, rd⟩ := planWrite_push planned
  obtain ⟨⟨_, _, _⟩, at_, _⟩ := Option.map_eq_some_iff.mp rd
  obtain ⟨rfl, _⟩ := arrayCellAt_some at_
  have gives : allLent q.params q.args = false := by
    simp [allLent, shape, owned, Value.loc?]
  exact ⟨gives, by simpa only [callPrimitives, gives, callRoute_push name] using ok⟩

end Fir.Compiler.Primitives
