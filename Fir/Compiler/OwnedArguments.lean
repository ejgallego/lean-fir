module

public import Fir.Compiler.ArrayHost
public import Fir.Compiler.ArrayWrites
public import Fir.LeanIR.Spec.Proofs.Liveness
public import Fir.LeanIR.Spec.Ownership.Params
import all Fir.LeanIR.FloatPrimitives

/-!
# Primitives that consume arguments

For a scalar primitive that takes ownership of an argument, the host reads
the contents, builds the result and releases the consumed leaf objects.
`Array.push` can transfer references into the result. Its array plan accounts
for that transfer, including when a shared receiver requires a copy.
Empty-array constructors borrow their capacity and share the array planner.

`CallState` provides the ownership and loan invariants used by both paths.
-/

@[expose] public section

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

/-- The heap has enough reference-count shares to release every owned heap argument
of `q`. Holds unconditionally at every reachable `CallState` (`sharesPaid_of_callState`). -/
def SharesPaid (h : Heap .bits32) (q : Request .bits32) : Prop :=
  ∃ k, releaseAll h (taken q.params.toList q.args.toList) = .ok k

private def liveCount (h : Heap .bits32) : Nat :=
  ((List.range h.size).map fun i => if (h[i]?.map (·.live)).getD false then 1 else 0).sum

private theorem liveCount_le_size (h : Heap .bits32) : liveCount h ≤ h.size := by
  unfold liveCount
  generalize h.size = n
  induction n with
  | zero => simp
  | succ n ih =>
    rw [List.range_succ, List.map_append, List.sum_append]
    simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, Nat.add_zero]
    split <;> omega

private theorem liveCount_replace {h : Heap .bits32} {l : Location} {c d : HeapCell .bits32}
    (cell : h[l]? = some c) :
    liveCount (h.setIfInBounds l d) + (if c.live then 1 else 0) =
      liveCount h + (if d.live then 1 else 0) := by
  have lt := (Array.getElem?_eq_some_iff.mp cell).1
  unfold liveCount
  rw [Array.size_setIfInBounds]
  have eq := sum_replace (f := fun j => if ((h.setIfInBounds l d)[j]?.map (·.live)).getD false then 1 else 0)
    (g := fun j => if (h[j]?.map (·.live)).getD false then 1 else 0) lt (by
      intro j ne
      simp only [Array.getElem?_setIfInBounds, ne, ↓reduceIte])
  simpa only [Array.getElem?_setIfInBounds, cell, lt, ↓reduceIte, Option.map_some, Option.getD_some] using eq

private theorem scalar_not_matchesType_objectField {s : ScalarValue .bits32} {t : ImpureType}
    (obj : t.isObjectField = true) : (Value.scalar s).matchesType t = false := by
  cases t <;> cases s <;> first | rfl | cases obj

private theorem not_scalar_of_checkedValue {v w : Value .bits32} {t : ImpureType}
    (obj : t.isObjectField = true) (ok : checkedValue v t = .ok w) :
    ∀ s, v ≠ .scalar s := by
  intro s hv; subst hv
  unfold checkedValue at ok
  split at ok
  · rw [scalar_not_matchesType_objectField (t := .tobject) rfl] at ok
    simp [ensure, Bind.bind, Except.bind] at ok
  · rw [scalar_not_matchesType_objectField obj] at ok
    simp [ensure, Bind.bind, Except.bind] at ok

private theorem objectWF_fields_not_scalar {obj : HeapObject .bits32} (wf : ObjectWF m obj) :
    ∀ v ∈ obj.fields.toList, ∀ s, v ≠ .scalar s := by
  cases obj with
  | ctor c =>
    intro v hv s eq; subst eq
    have h := wf.2.2.2.2 (.scalar s) (Array.mem_toList_iff.mp hv)
    rw [scalar_not_matchesType_objectField (t := .tobject) rfl] at h
    cases h
  | array xs =>
    intro v hv s eq; subst eq
    have h := wf (.scalar s) (Array.mem_toList_iff.mp hv)
    rw [scalar_not_matchesType_objectField (t := .tobject) rfl] at h
    cases h
  | closure f arity fixed =>
    obtain ⟨d, _, boxed, _, hArity, hLtArity, env, bind⟩ := wf
    obtain ⟨hSz, hPairs⟩ := Spec.RC.bindParams_typed bind
    intro v hv
    simp only [HeapObject.fields] at hv
    obtain ⟨i, hi, rfl⟩ := List.getElem_of_mem hv
    have hiFixed : i < fixed.size := by simpa using hi
    have hiExt : i < (d.params.extract 0 fixed.size).size := by omega
    have hPairMem : ((d.params.extract 0 fixed.size)[i], fixed[i]) ∈
        (d.params.extract 0 fixed.size).toList.zip fixed.toList := by
      refine List.mem_iff_getElem.mpr ⟨i, by simp; omega, ?_⟩
      simp
    obtain ⟨t, w, hTy, hChk⟩ := hPairs _ hPairMem
    have hAll : d.params.all (fun p => !p.borrow && (ImpureType.ofExpr? p.type).any (·.isObjectField)) = true := by
      unfold boxedABI at boxed
      simp only [Bool.and_eq_true] at boxed
      exact boxed.1.2
    have hParamMem : (d.params.extract 0 fixed.size)[i] ∈ d.params := by
      rw [Array.getElem_extract]
      exact Array.getElem_mem (by omega)
    have hP := Array.all_eq_true_iff_forall_mem.mp hAll _ hParamMem
    simp only [Bool.and_eq_true, hTy, Option.any_some] at hP
    exact not_scalar_of_checkedValue hP.2 hChk
  | _ => intro v hv; simp [HeapObject.fields] at hv

private theorem pay_none {r : Shares} {v : Value .bits32} (h : v.loc? = none) : pay r v = r := by
  funext j; simp [pay, h]

private theorem releaseAt_total {depth : Nat} {h : Heap .bits32} {r : Shares} {v : Value .bits32}
    (bound : liveCount h ≤ depth) (notScalar : ∀ s, v ≠ .scalar s)
    (ok : Account m h o (pay r v)) (keep : Reserved o r) :
    ∃ k, releaseAt depth h v = .ok k ∧ Account m k o r ∧ k.size = h.size ∧ liveCount k ≤ liveCount h := by
  induction depth generalizing h r v with
  | zero =>
    cases v with
    | scalar s => exact (notScalar s rfl).elim
    | erased => exact ⟨h, rfl, by rwa [pay_none rfl] at ok, rfl, Nat.le_refl _⟩
    | object ref =>
      cases ref with
      | tagged => exact ⟨h, rfl, by rwa [pay_none rfl] at ok, rfl, Nat.le_refl _⟩
      | heap l =>
        obtain ⟨c, cell, hc⟩ := ok.liveAt (i := l) (by simp [pay, Value.loc?]; omega)
        have hRep := liveCount_replace (d := { c with live := false }) cell
        simp [hc] at hRep
        omega
  | succ n ih =>
    cases v with
    | scalar s => exact (notScalar s rfl).elim
    | erased => exact ⟨h, rfl, by rwa [pay_none rfl] at ok, rfl, Nat.le_refl _⟩
    | object ref =>
      cases ref with
      | tagged => exact ⟨h, rfl, by rwa [pay_none rfl] at ok, rfl, Nat.le_refl _⟩
      | heap l =>
        obtain ⟨c, cell, hc⟩ := ok.liveAt (i := l) (by simp [pay, Value.loc?]; omega)
        have hAt := ok.atCell cell hc
        rw [releaseAt, live_of cell hc]
        simp only [Bind.bind, Except.bind, pure, Except.pure]
        by_cases perm : (c.persistent || c.frozen) = true
        · simp only [perm, ↓reduceIte]
          refine ⟨h, rfl, ?_, rfl, Nat.le_refl _⟩
          intro j
          by_cases hj : l = j
          · subst j
            simp only [Paid, cell, hc, ↓reduceIte]
            refine ⟨hAt.1, ?_⟩
            rcases hAt.2 with a | b | hNorm
            · exact .inl a
            · exact .inr (.inl b)
            · simp [hNorm.1, hNorm.2.1] at perm
          · simpa [pay, Value.loc?, hj] using ok j
        · simp only [perm]
          have hNormal : c.persistent = false ∧ c.frozen = false := by
            cases hp : c.persistent <;> cases hf : c.frozen <;> simp [hp, hf] at perm ⊢
          have hRc := hAt.2
          simp only [ValidRC, hNormal.1, hNormal.2, pay, Value.loc?, ↓reduceIte] at hRc
          rcases hRc with ⟨hBad, _⟩ | ⟨_, hBad, _⟩ | ⟨_, _, hPos, hMax, hEq⟩
          · cases hBad
          · cases hBad
          · simp only [ensure, hPos, decide_true, ↓reduceIte]
            by_cases hGt : c.rc > 1
            · simp only [hGt, ↓reduceIte]
              have hNext : Account m (h.setIfInBounds l { c with rc := c.rc - 1 }) o r := by
                apply ok.header (d := { c with rc := c.rc - 1 }) cell hc hc rfl
                  (by intro j ne; simp [pay, Value.loc?, ne])
                refine .inr (.inr ⟨hNormal.1, hNormal.2, by dsimp only; omega, by dsimp only; omega, by dsimp only; omega⟩)
              have hLC : liveCount (h.setIfInBounds l { c with rc := c.rc - 1 }) = liveCount h := by
                have hRep := liveCount_replace (d := { c with rc := c.rc - 1 }) cell
                dsimp only at hRep
                omega
              exact ⟨_, rfl, hNext, Array.size_setIfInBounds, by omega⟩
            · simp only [hGt, ↓reduceIte]
              have hEx : c.exclusive := by
                simp [HeapCell.exclusive, hc, hNormal.1, hNormal.2]; omega
              let h1 := h.setIfInBounds l { c with live := false, rc := 0 }
              have hDet : Account m h1 o (give r c.object.fields.toList) := ok.detach cell hEx keep
              have hLC1 : liveCount h1 + 1 = liveCount h := by
                have := liveCount_replace (d := { c with live := false, rc := 0 }) cell
                simpa [h1, hc] using this
              have hNotSc := objectWF_fields_not_scalar hAt.1
              rw [← Array.foldlM_toList]
              have hFold : ∀ (xs : List (Value .bits32)) (hCur : Heap .bits32),
                  liveCount hCur ≤ n →
                  (∀ u ∈ xs, ∀ s, u ≠ .scalar s) →
                  Account m hCur o (give r xs) →
                  ∃ k, xs.foldlM (releaseAt n) hCur = .ok k ∧ Account m k o r ∧
                    k.size = hCur.size ∧ liveCount k ≤ liveCount hCur := by
                intro xs
                induction xs with
                | nil =>
                  intro hCur _ _ hAcc
                  exact ⟨hCur, rfl, by simpa using hAcc, rfl, Nat.le_refl _⟩
                | cons u us ihXs =>
                  intro hCur hB hNS hAcc
                  rw [give_cons] at hAcc
                  obtain ⟨hMid, hStep, hAccMid, hSzMid, hLCMid⟩ :=
                    ih hB (hNS u List.mem_cons_self) hAcc keep.give
                  obtain ⟨k, hRest, hAccK, hSzK, hLCK⟩ :=
                    ihXs hMid (Nat.le_trans hLCMid hB)
                      (fun w hw => hNS w (List.mem_cons_of_mem _ hw)) hAccMid
                  exact ⟨k, by rw [List.foldlM_cons, hStep]; exact hRest, hAccK,
                    hSzK.trans hSzMid, Nat.le_trans hLCK hLCMid⟩
              obtain ⟨k, hRun, hAccK, hSzK, hLCK⟩ := hFold c.object.fields.toList h1 (by omega) hNotSc hDet
              exact ⟨k, hRun, hAccK, hSzK.trans Array.size_setIfInBounds, by omega⟩

/-- General share release totality for any object graph (leaves, arrays, byte arrays, closures,
constructors) paid by `Account`. -/
theorem releaseAll_account_total {ls : List Location} {h : Heap .bits32} {r : Shares}
    (ok : Account m h o (give r (ls.map fun l => (.object (.heap l) : Value .bits32))))
    (keep : Reserved o r) :
    ∃ k, releaseAll h ls = .ok k ∧ Account m k o r := by
  induction ls generalizing h with
  | nil => exact ⟨h, rfl, by simpa using ok⟩
  | cons l ls ih =>
    rw [List.map_cons, give_cons] at ok
    obtain ⟨h1, hStep, hAcc1, _, _⟩ :=
      releaseAt_total (liveCount_le_size h) (fun s eq => by cases eq) ok keep.give
    have hRel1 : release h (.object (.heap l)) = .ok h1 := by
      unfold release
      simpa [Bind.bind, Except.bind] using hStep
    obtain ⟨k, hRest, hAccK⟩ := ih hAcc1
    exact ⟨k, by unfold releaseAll; rw [List.foldlM_cons, hRel1]; exact hRest, hAccK⟩

/-- Every reachable `CallState` has paid shares for all owned arguments of `q`. -/
theorem sharesPaid_of_callState {rt : Runtime .bits32} {caller : Roots} {q : Request .bits32}
    (pre : CallState m rt caller q o) : SharesPaid rt.heap q := by
  obtain ⟨count, _⟩ := requestRoots_shares caller q.params.toList q.args.toList
  rw [← requestRoots_eq] at count
  have hAcc : Account m rt.heap o
      (give caller.shares ((taken q.params.toList q.args.toList).map fun l => (.object (.heap l) : Value .bits32))) := by
    have := pre.owned.account
    refine cast (congrArg (Account m _ o) (funext fun l => ?_)) this
    rw [give, hits_heaps]
    simp only [Roots.shares, count l]
  have hRes : Reserved o caller.shares := by
    intro l open_
    have pos := pre.owned.permissions.reserved l open_
    have none : (taken q.params.toList q.args.toList).count l = 0 := by
      rw [List.count_eq_zero]
      intro mem
      exact open_ (pre.closed l (.root (Array.mem_toList_iff.mp (taken_mem mem)) rfl))
    simp only [Roots.shares, count l, none] at pos
    unfold Roots.shares
    omega
  obtain ⟨k, hk, _⟩ := releaseAll_account_total hAcc hRes
  exact ⟨k, hk⟩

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

/-! ## Source semantics for `ByteArray.copySlice` -/

/-- Source semantics of `ByteArray.copySlice`.
Matches Lean's `lean_byte_array_copy_slice` and `ResidentByteArray.copySliceFunctionFor`:
- Releases the three consumed `Nat` arguments (`srcOff`, `destOff`, `len`) first.
- When `src.size < srcOff`, returns `dest` directly (transferring its owned share
  to the return value without copying or releasing `dest`).
- Otherwise allocates a fresh `.byteArray (ByteArray.copySlice src srcOff dst dstOff len (exact != 0))`
  and releases `dest`. -/
def byteArrayCopySliceMeaning (req : Request .bits32) (h : Heap .bits32) (w : Nat) : Reply .bits32 :=
  if req.resultMode == .owned then
    match req.params.toList, req.args.toList with
    | [p0, p1, p2, p3, p4, p5], [_v0, v1, v2, v3, v4, _v5] =>
      if p0.borrow && !p1.borrow && !p2.borrow && !p3.borrow && !p4.borrow && !p5.borrow then
        match contents h req.args with
        | some [c0, c1, c2, c3, c4, c5] =>
          match (Leaf.read c0 : Option ByteArray), (Leaf.read c1 : Option Nat),
                (Leaf.read c2 : Option ByteArray), (Leaf.read c3 : Option Nat),
                (Leaf.read c4 : Option Nat), (Leaf.read c5 : Option UInt8) with
          | some src, some srcOff, some dst, some dstOff, some len, some exact =>
            if v2.matchesType req.result &&
                (build h (.leaf (.byteArray .empty))).2.matchesType req.result then
              match releaseAll h (taken [p1, p3, p4] [v1, v3, v4]) with
              | .error _ => .refuse "unsupported ownership"
              | .ok h1 =>
                if src.size < srcOff then
                  .ok v2 h1 w
                else
                  let b' := ByteArray.copySlice src srcOff dst dstOff len (exact != 0)
                  let (h2, res) := build h1 (.leaf (.byteArray b'))
                  match releaseAll h2 (taken [p2] [v2]) with
                  | .ok h3 => .ok res h3 w
                  | .error _ => .refuse "unsupported ownership"
            else .refuse "unsupported result"
          | _, _, _, _, _, _ => .refuse "unsupported arguments"
        | _ => .refuse "unsupported arguments"
      else .refuse "unsupported ownership"
    | _, _ => .refuse "unsupported arguments"
  else .refuse "unsupported ownership"

theorem byteArrayCopySliceMeaning_ok {q : Request .bits32} {h h' : Heap .bits32}
    {w w' : Nat} {v : Value .bits32} {r : Option String}
    (ok : byteArrayCopySliceMeaning q h w = .ok v h' w' r) :
    q.resultMode = .owned ∧ w' = w ∧ r = none ∧
    ∃ p0 p1 p2 p3 p4 p5 v0 v1 v2 v3 v4 v5 c0 c1 c2 c3 c4 c5,
    ∃ (src : ByteArray) (srcOff : Nat) (dst : ByteArray) (dstOff len : Nat) (exact : UInt8)
      (h1 : Heap .bits32),
      q.params.toList = [p0, p1, p2, p3, p4, p5] ∧
      q.args.toList = [v0, v1, v2, v3, v4, v5] ∧
      p0.borrow = true ∧ p1.borrow = false ∧ p2.borrow = false ∧
      p3.borrow = false ∧ p4.borrow = false ∧ p5.borrow = false ∧
      contents h q.args = some [c0, c1, c2, c3, c4, c5] ∧
      (Leaf.read c0 : Option ByteArray) = some src ∧
      (Leaf.read c1 : Option Nat) = some srcOff ∧
      (Leaf.read c2 : Option ByteArray) = some dst ∧
      (Leaf.read c3 : Option Nat) = some dstOff ∧
      (Leaf.read c4 : Option Nat) = some len ∧
      (Leaf.read c5 : Option UInt8) = some exact ∧
      v2.matchesType q.result = true ∧
      (build h (.leaf (.byteArray .empty))).2.matchesType q.result = true ∧
      releaseAll h (taken [p1, p3, p4] [v1, v3, v4]) = .ok h1 ∧
      ((src.size < srcOff ∧ v = v2 ∧ h' = h1) ∨
       (srcOff ≤ src.size ∧
        (let b' := ByteArray.copySlice src srcOff dst dstOff len (exact != 0)
         let (h2, res) := build h1 (.leaf (.byteArray b'))
         v = res ∧ releaseAll h2 (taken [p2] [v2]) = .ok h'))) := by
  unfold byteArrayCopySliceMeaning at ok
  cases hMode : q.resultMode with
  | borrowed =>
    rw [hMode] at ok
    simp only [show (ResultMode.borrowed == ResultMode.owned) = false from rfl,
      Bool.false_eq_true, ↓reduceIte] at ok
    cases ok
  | owned =>
    rw [hMode] at ok
    simp only [show (ResultMode.owned == ResultMode.owned) = true from rfl, ↓reduceIte] at ok
    cases hPs : q.params.toList with
    | nil => rw [hPs] at ok; cases ok
    | cons p0 ps1 =>
      cases ps1 with
      | nil => rw [hPs] at ok; cases ok
      | cons p1 ps2 =>
        cases ps2 with
        | nil => rw [hPs] at ok; cases ok
        | cons p2 ps3 =>
          cases ps3 with
          | nil => rw [hPs] at ok; cases ok
          | cons p3 ps4 =>
            cases ps4 with
            | nil => rw [hPs] at ok; cases ok
            | cons p4 ps5 =>
              cases ps5 with
              | nil => rw [hPs] at ok; cases ok
              | cons p5 ps6 =>
                cases ps6 with
                | cons _ _ => rw [hPs] at ok; cases ok
                | nil =>
                  cases hVs : q.args.toList with
                  | nil => rw [hPs, hVs] at ok; cases ok
                  | cons v0 vs1 =>
                    cases vs1 with
                    | nil => rw [hPs, hVs] at ok; cases ok
                    | cons v1 vs2 =>
                      cases vs2 with
                      | nil => rw [hPs, hVs] at ok; cases ok
                      | cons v2 vs3 =>
                        cases vs3 with
                        | nil => rw [hPs, hVs] at ok; cases ok
                        | cons v3 vs4 =>
                          cases vs4 with
                          | nil => rw [hPs, hVs] at ok; cases ok
                          | cons v4 vs5 =>
                            cases vs5 with
                            | nil => rw [hPs, hVs] at ok; cases ok
                            | cons v5 vs6 =>
                              cases vs6 with
                              | cons _ _ => rw [hPs, hVs] at ok; cases ok
                              | nil =>
                                rw [hPs, hVs] at ok
                                dsimp only at ok
                                split at ok
                                · next hB =>
                                  simp only [Bool.and_eq_true, Bool.not_eq_true'] at hB
                                  obtain ⟨⟨⟨⟨⟨hb0, hb1⟩, hb2⟩, hb3⟩, hb4⟩, hb5⟩ := hB
                                  cases hCont : contents h q.args with
                                  | none => rw [hCont] at ok; cases ok
                                  | some cs =>
                                    rw [hCont] at ok
                                    cases cs with
                                    | nil => cases ok
                                    | cons c0 cs1 =>
                                      cases cs1 with
                                      | nil => cases ok
                                      | cons c1 cs2 =>
                                        cases cs2 with
                                        | nil => cases ok
                                        | cons c2 cs3 =>
                                          cases cs3 with
                                          | nil => cases ok
                                          | cons c3 cs4 =>
                                            cases cs4 with
                                            | nil => cases ok
                                            | cons c4 cs5 =>
                                              cases cs5 with
                                              | nil => cases ok
                                              | cons c5 cs6 =>
                                                cases cs6 with
                                                | cons _ _ => cases ok
                                                | nil =>
                                                  dsimp only at ok
                                                  cases hr0 : (Leaf.read c0 : Option ByteArray) with
                                                  | none => rw [hr0] at ok; cases ok
                                                  | some src =>
                                                    cases hr1 : (Leaf.read c1 : Option Nat) with
                                                    | none => rw [hr0, hr1] at ok; cases ok
                                                    | some srcOff =>
                                                      cases hr2 : (Leaf.read c2 : Option ByteArray) with
                                                      | none => rw [hr0, hr1, hr2] at ok; cases ok
                                                      | some dst =>
                                                        cases hr3 : (Leaf.read c3 : Option Nat) with
                                                        | none => rw [hr0, hr1, hr2, hr3] at ok; cases ok
                                                        | some dstOff =>
                                                          cases hr4 : (Leaf.read c4 : Option Nat) with
                                                          | none => rw [hr0, hr1, hr2, hr3, hr4] at ok; cases ok
                                                          | some len =>
                                                            cases hr5 : (Leaf.read c5 : Option UInt8) with
                                                            | none => rw [hr0, hr1, hr2, hr3, hr4, hr5] at ok; cases ok
                                                            | some exact =>
                                                              rw [hr0, hr1, hr2, hr3, hr4, hr5] at ok
                                                              dsimp only at ok
                                                              split at ok
                                                              · next hTy =>
                                                                rw [Bool.and_eq_true] at hTy
                                                                cases hRel1 : releaseAll h (taken [p1, p3, p4] [v1, v3, v4]) with
                                                                | error _ => rw [hRel1] at ok; cases ok
                                                                | ok h1 =>
                                                                  rw [hRel1] at ok
                                                                  dsimp only at ok
                                                                  by_cases hOob : src.size < srcOff
                                                                  · rw [ite_eq_left hOob] at ok
                                                                    injection ok with hV hH hW hR
                                                                    exact ⟨rfl, hW.symm, hR.symm,
                                                                      p0, p1, p2, p3, p4, p5, v0, v1, v2, v3, v4, v5,
                                                                      c0, c1, c2, c3, c4, c5, src, srcOff, dst, dstOff, len, exact, h1,
                                                                      rfl, rfl, hb0, hb1, hb2, hb3, hb4, hb5,
                                                                      rfl, hr0, hr1, hr2, hr3, hr4, hr5,
                                                                      hTy.1, hTy.2, hRel1, .inl ⟨hOob, hV.symm, hH.symm⟩⟩
                                                                  · rw [ite_eq_right hOob] at ok
                                                                    cases hRel2 : releaseAll (build h1 (.leaf (.byteArray
                                                                        (ByteArray.copySlice src srcOff dst dstOff len (exact != 0))))).1
                                                                        (taken [p2] [v2]) with
                                                                    | error _ => rw [hRel2] at ok; cases ok
                                                                    | ok h3 =>
                                                                      rw [hRel2] at ok
                                                                      injection ok with hV hH hW hR
                                                                      subst hH
                                                                      exact ⟨rfl, hW.symm, hR.symm,
                                                                        p0, p1, p2, p3, p4, p5, v0, v1, v2, v3, v4, v5,
                                                                        c0, c1, c2, c3, c4, c5, src, srcOff, dst, dstOff, len, exact, h1,
                                                                        rfl, rfl, hb0, hb1, hb2, hb3, hb4, hb5,
                                                                        rfl, hr0, hr1, hr2, hr3, hr4, hr5,
                                                                        hTy.1, hTy.2, hRel1, .inr ⟨Nat.le_of_not_lt hOob, hV.symm, hRel2⟩⟩
                                                              · cases ok
                                · cases ok

private theorem copySlice_value_uint8 {h : Heap .bits32} {v : Value .bits32} {c : Content} {x : UInt8}
    (hc : content h v = some c) (hx : (Leaf.read c : Option UInt8) = some x) :
    v = .scalar (.uint8 x) := by
  have hcEq : c = .scalar (.uint8 x) := by
    cases c with
    | scalar sc => cases sc <;> simp [Leaf.read] at hx; subst hx; rfl
    | _ => simp [Leaf.read] at hx
  subst hcEq
  cases v with
  | scalar sc => simp [content] at hc; subst hc; rfl
  | erased => simp [content] at hc
  | object r =>
    cases r with
    | tagged _ _ => simp [content] at hc
    | heap _ =>
      simp only [content, Option.bind_eq_bind, Option.bind_eq_some_iff] at hc
      obtain ⟨_, _, hOk⟩ := hc
      split at hOk <;> cases hOk

private theorem copySlice_value_byteArray {h : Heap .bits32} {v : Value .bits32} {c : Content} {b : ByteArray}
    (hc : content h v = some c) (hb : (Leaf.read c : Option ByteArray) = some b) :
    ∃ l cell, v = .object (.heap l) ∧ h[l]? = some cell ∧ cell.live = true ∧ cell.object = .byteArray b := by
  have hcEq : c = .leaf (.byteArray b) := by
    cases c with
    | leaf obj => cases obj <;> simp [Leaf.read] at hb; subst hb; rfl
    | _ => simp [Leaf.read] at hb
  subst hcEq
  cases v with
  | erased | scalar _ => simp [content] at hc
  | object r =>
    cases r with
    | tagged _ _ => simp [content] at hc
    | heap l =>
      simp only [content, Option.bind_eq_bind, Option.bind_eq_some_iff] at hc
      obtain ⟨cell, hCell, hOk⟩ := hc
      split at hOk
      · next liveLeaf =>
        have hObj : cell.object = .byteArray b := by
          have h1 := Option.some.inj hOk; injection h1
        exact ⟨l, cell, rfl, hCell, (Bool.and_eq_true_iff.mp liveLeaf).1, hObj⟩
      · cases hOk

private theorem copySlice_value_nat_heap {h : Heap .bits32} {v : Value .bits32} {c : Content} {n : Nat}
    (hc : content h v = some c) (hn : (Leaf.read c : Option Nat) = some n)
    {l : Location} (hl : v.loc? = some l) :
    ∃ cell, h[l]? = some cell ∧ cell.live = true ∧ cell.object = .natural n := by
  have hv : v = .object (.heap l) := by
    cases v with
    | object r => cases r with | heap l' => simp [Value.loc?] at hl; subst hl; rfl | tagged _ _ => simp [Value.loc?] at hl
    | _ => simp [Value.loc?] at hl
  subst hv
  simp only [content, Option.bind_eq_bind, Option.bind_eq_some_iff] at hc
  obtain ⟨cell, hCell, hOk⟩ := hc
  split at hOk
  · next liveLeaf =>
    have hcEq := Option.some.inj hOk
    subst hcEq
    cases hObj : cell.object with
    | natural m =>
      rw [hObj] at hn; simp [Leaf.read] at hn; subst hn
      exact ⟨cell, hCell, (Bool.and_eq_true_iff.mp liveLeaf).1, hObj⟩
    | _ => rw [hObj] at hn; simp [Leaf.read] at hn
  · cases hOk

private theorem copySlice_taken_split {p0 p1 p2 p3 p4 p5 : Spec.Param}
    {v0 v1 v2 v3 v4 v5 : Value .bits32}
    (hb0 : p0.borrow = true) (hb1 : p1.borrow = false) (hb2 : p2.borrow = false)
    (hb3 : p3.borrow = false) (hb4 : p4.borrow = false) (hb5 : p5.borrow = false)
    (hv5 : v5.loc? = none) (l : Location) :
    (taken [p0, p1, p2, p3, p4, p5] [v0, v1, v2, v3, v4, v5]).count l =
      (taken [p1, p3, p4] [v1, v3, v4]).count l + (if v2.loc? = some l then 1 else 0) := by
  have step (o : Option Location) (xs : List Location) :
      (o.toList ++ xs).count l = xs.count l + (if o = some l then 1 else 0) := by
    cases o with
    | none => simp
    | some a =>
      simp only [Option.toList_some, List.singleton_append, List.count_cons, Option.some.injEq]
      by_cases hEq : a = l
      · subst hEq; simp
      · simp [hEq, beq_false_of_ne hEq]
  have h1 : taken [p0, p1, p2, p3, p4, p5] [v0, v1, v2, v3, v4, v5] =
      v1.loc?.toList ++ (v2.loc?.toList ++ (v3.loc?.toList ++ (v4.loc?.toList ++ []))) := by
    simp only [taken, List.zip_cons_cons, List.zip_nil_right, List.filterMap_cons, List.filterMap_nil,
      hb0, hb1, hb2, hb3, hb4, hb5, Bool.false_eq_true, ↓reduceIte, hv5]
    cases v1.loc? <;> cases v2.loc? <;> cases v3.loc? <;> cases v4.loc? <;> rfl
  have h2 : taken [p1, p3, p4] [v1, v3, v4] =
      v1.loc?.toList ++ (v3.loc?.toList ++ (v4.loc?.toList ++ [])) := by
    simp only [taken, List.zip_cons_cons, List.zip_nil_right, List.filterMap_cons, List.filterMap_nil,
      hb1, hb3, hb4, Bool.false_eq_true, ↓reduceIte]
    cases v1.loc? <;> cases v3.loc? <;> cases v4.loc? <;> rfl
  rw [h1, h2, step v1.loc?, step v2.loc?, step v3.loc?, step v4.loc?,
      step v1.loc?, step v3.loc?, step v4.loc?]
  omega

private theorem contents_six {h : Heap .bits32} {vs : Array (Value .bits32)}
    {v0 v1 v2 v3 v4 v5 : Value .bits32} {c0 c1 c2 c3 c4 c5 : Content}
    (hVs : vs.toList = [v0, v1, v2, v3, v4, v5])
    (hCont : contents h vs = some [c0, c1, c2, c3, c4, c5]) :
    content h v0 = some c0 ∧ content h v1 = some c1 ∧ content h v2 = some c2 ∧
    content h v3 = some c3 ∧ content h v4 = some c4 ∧ content h v5 = some c5 := by
  unfold contents at hCont; rw [hVs] at hCont
  cases h0 : content h v0 with
  | none => simp [h0] at hCont
  | some x0 =>
    cases h1 : content h v1 with
    | none => simp [h0, h1] at hCont
    | some x1 =>
      cases h2 : content h v2 with
      | none => simp [h0, h1, h2] at hCont
      | some x2 =>
        cases h3 : content h v3 with
        | none => simp [h0, h1, h2, h3] at hCont
        | some x3 =>
          cases h4 : content h v4 with
          | none => simp [h0, h1, h2, h3, h4] at hCont
          | some x4 =>
            cases h5 : content h v5 with
            | none => simp [h0, h1, h2, h3, h4, h5] at hCont
            | some x5 =>
              simp [h0, h1, h2, h3, h4, h5] at hCont
              rcases hCont with ⟨rfl, rfl, rfl, rfl, rfl, rfl⟩
              exact ⟨rfl, rfl, rfl, rfl, rfl, rfl⟩

private theorem copySlice_natTaken_sub {p0 p1 p2 p3 p4 p5 : Spec.Param}
    {v0 v1 v2 v3 v4 v5 : Value .bits32}
    (hb0 : p0.borrow = true) (hb1 : p1.borrow = false) (hb2 : p2.borrow = false)
    (hb3 : p3.borrow = false) (hb4 : p4.borrow = false) (hb5 : p5.borrow = false)
    (hv5 : v5.loc? = none) {l : Location} :
    l ∈ taken [p1, p3, p4] [v1, v3, v4] → l ∈ taken [p0, p1, p2, p3, p4, p5] [v0, v1, v2, v3, v4, v5] := by
  intro hMem
  have hPos : 0 < (taken [p1, p3, p4] [v1, v3, v4]).count l := List.count_pos_iff.mpr hMem
  rw [← List.count_pos_iff, copySlice_taken_split hb0 hb1 hb2 hb3 hb4 hb5 hv5 l]
  omega

private theorem copySlice_dstTaken_sub {p0 p1 p2 p3 p4 p5 : Spec.Param}
    {v0 v1 v2 v3 v4 v5 : Value .bits32}
    (hb0 : p0.borrow = true) (hb1 : p1.borrow = false) (hb2 : p2.borrow = false)
    (hb3 : p3.borrow = false) (hb4 : p4.borrow = false) (hb5 : p5.borrow = false)
    (hv5 : v5.loc? = none) {l : Location} :
    l ∈ taken [p2] [v2] → l ∈ taken [p0, p1, p2, p3, p4, p5] [v0, v1, v2, v3, v4, v5] := by
  intro hMem
  have hLoc : v2.loc? = some l := by
    simp only [taken, List.zip_cons_cons, List.zip_nil_right, List.filterMap_cons, List.filterMap_nil,
      hb2, Bool.false_eq_true, ↓reduceIte] at hMem
    cases h : v2.loc? with
    | none => rw [h] at hMem; cases hMem
    | some l' => rw [h] at hMem; simp at hMem; rw [hMem]
  rw [← List.count_pos_iff, copySlice_taken_split hb0 hb1 hb2 hb3 hb4 hb5 hv5 l, hLoc]
  simp

private theorem copySlice_step1_account {rt : Runtime .bits32} {caller : Roots} {q : Request .bits32}
    (pre : CallState m rt caller q o)
    {p0 p1 p2 p3 p4 p5 : Spec.Param} {v0 v1 v2 v3 v4 v5 : Value .bits32}
    {cs : List Content}
    (hPs : q.params.toList = [p0, p1, p2, p3, p4, p5])
    (hVs : q.args.toList = [v0, v1, v2, v3, v4, v5])
    (hb0 : p0.borrow = true) (hb1 : p1.borrow = false) (hb2 : p2.borrow = false)
    (hb3 : p3.borrow = false) (hb4 : p4.borrow = false) (hb5 : p5.borrow = false)
    (hv5 : v5.loc? = none)
    (read : contents rt.heap q.args = some cs) :
    ∃ h1, releaseAll rt.heap (taken [p1, p3, p4] [v1, v3, v4]) = .ok h1 ∧
      Account m h1 o (caller.add v2).shares ∧
      Ownership m { rt with heap := h1 } (caller.add v2) o ∧
      Dropped (taken [p1, p3, p4] [v1, v3, v4]) rt.heap h1 := by
  have hSub : ∀ l ∈ taken [p1, p3, p4] [v1, v3, v4], l ∈ taken q.params.toList q.args.toList := by
    intro l hMem; rw [hPs, hVs]
    exact copySlice_natTaken_sub hb0 hb1 hb2 hb3 hb4 hb5 hv5 hMem
  have hLeaves : Leaves rt.heap (taken [p1, p3, p4] [v1, v3, v4]) :=
    fun l hMem => taken_leaves read l (hSub l hMem)
  obtain ⟨count, lent⟩ := requestRoots_shares caller q.params.toList q.args.toList
  rw [← requestRoots_eq] at count lent
  have addShares (r : Roots) (v : Value .bits32) (l) :
      (r.add v).shares l = r.shares l + if v.loc? = some l then 1 else 0 := by
    cases e : v.loc? <;> simp [Roots.add, Roots.shares, e, List.count_cons]
  have hPaid : Account m rt.heap o (give (caller.add v2).shares
      ((taken [p1, p3, p4] [v1, v3, v4]).map fun l => (.object (.heap l) : Value .bits32))) := by
    refine cast (congrArg (Account m rt.heap o) (funext fun l => ?_)) pre.owned.account
    rw [give, hits_heaps, addShares]
    simp only [Roots.shares, count l, hPs, hVs]
    rw [copySlice_taken_split hb0 hb1 hb2 hb3 hb4 hb5 hv5 l]
    omega
  have hKeep : Reserved o (caller.add v2).shares := by
    intro l open_
    have pos := pre.owned.permissions.reserved l open_
    have none_ : (taken q.params.toList q.args.toList).count l = 0 := by
      rw [List.count_eq_zero]
      intro mem
      exact open_ (pre.closed l (.root (Array.mem_toList_iff.mp (taken_mem mem)) rfl))
    have hNatZero : (taken [p1, p3, p4] [v1, v3, v4]).count l = 0 := by
      rw [List.count_eq_zero]; intro mem
      exact (List.count_eq_zero.mp none_) (hSub l mem)
    have hDstNone : v2.loc? ≠ some l := by
      intro hEq
      have : l ∈ taken q.params.toList q.args.toList := by
        rw [hPs, hVs]
        exact copySlice_dstTaken_sub hb0 hb1 hb2 hb3 hb4 hb5 hv5 (by
          simp [taken, hb2, hEq])
      exact (List.count_eq_zero.mp none_) this
    simp only [Roots.shares, count l, none_] at pos
    rw [addShares, ite_eq_right hDstNone]
    simpa [Roots.shares] using pos
  obtain ⟨h1, ran1, acc1⟩ := releaseAll_paid hLeaves hPaid hKeep
  have dropped1 := releaseAll_dropped hLeaves ran1
  have more1 : ∀ l ∈ caller.owned, 0 < (caller.add v2).shares l := by
    intro l mem
    have : 0 < caller.owned.count l := List.count_pos_iff.mpr mem
    rw [addShares]; simp only [Roots.shares]; omega
  have stays1 {l} (own : CallerOwned rt.heap o caller l) : LiveAt h1 l :=
    CallerOwned.stays (fun _ _ => id) dropped1 more1 acc1 own
  have sub1 : Subgraph rt.heap h1 := by
    constructor
    · rintro l ⟨x, cell, alive, perm⟩
      obtain ⟨d, at_, _, _, _, _, keep⟩ := dropped1.cell l x cell
      have := keep (.inr (.inl perm)); subst this
      exact ⟨d, at_, alive, perm⟩
    · intro l d at_ alive
      obtain ⟨x, cell, object, persistent, _, liv⟩ := dropped1.back at_
      exact ⟨x, cell, liv alive, object, persistent⟩
  have own1 : Ownership m { rt with heap := h1 } (caller.add v2) o := by
    refine Account.ownership (rt := { rt with heap := h1 }) acc1 (sub1.forest pre.owned.forest) ⟨?_, ?_⟩
      (Globals.move pre.owned.global rfl sub1.perm)
    · intro i mem
      have mem : i ∈ caller.borrowed := by
        unfold Roots.add at mem
        cases e : v2.loc? <;> simpa [e] using mem
      cases pre.backed i (lent i mem) with
      | own own => exact .inl (List.count_pos_iff.mp (more1 i own))
      | permanent cell alive perm =>
        obtain ⟨d, at_, _, _, _, _, keep⟩ := dropped1.cell _ _ cell
        have := keep (.inr perm); subst this
        exact .inr (.inr ⟨d, at_, alive, perm⟩)
      | @field l x b v _ own cell _ edge closed points =>
        obtain ⟨d, at_, alive⟩ := stays1 own
        obtain ⟨d', at', object, _⟩ := dropped1.cell _ _ cell
        cases at_.symm.trans at'
        exact .inr (.inl ⟨l, d, b, v, at_, alive, object ▸ edge, closed, points⟩)
    · intro i j op
      obtain ⟨one, slots, notLent, cells⟩ := pre.owned.permissions.openSlot i j op
      have noneAll : (taken q.params.toList q.args.toList).count i = 0 := by
        rw [List.count_eq_zero]; intro mem
        have := pre.closed i (.root (Array.mem_toList_iff.mp (taken_mem mem)) rfl) j
        rw [this] at op; cases op
      have noneNat : (taken [p1, p3, p4] [v1, v3, v4]).count i = 0 := by
        rw [List.count_eq_zero]; intro mem
        exact (List.count_eq_zero.mp noneAll) (hSub i mem)
      have hDstNe : v2.loc? ≠ some i := by
        intro hEq
        have : i ∈ taken q.params.toList q.args.toList := by
          rw [hPs, hVs]
          exact copySlice_dstTaken_sub hb0 hb1 hb2 hb3 hb4 hb5 hv5 (by simp [taken, hb2, hEq])
        exact (List.count_eq_zero.mp noneAll) this
      have one' : (caller.add v2).owned.count i = 1 := by
        have hC := count i
        rw [noneAll] at hC
        have hAdd : (caller.add v2).owned.count i = caller.owned.count i := by
          unfold Roots.add; cases h : v2.loc? with
          | none => rfl
          | some l' =>
            have hNe : l' ≠ i := fun hEq => hDstNe (hEq ▸ h)
            simp [List.count_cons, beq_false_of_ne hNe]
        omega
      obtain ⟨x, _, cell, unique, _⟩ := pre.owned.opened i j op
      have alive : x.live = true := by simp [HeapCell.exclusive] at unique; exact unique.1.1.1
      refine ⟨one', ?_, fun mem => notLent ?_, fun d at_ => ?_⟩
      · obtain ⟨d, at_, _, _, _, _, keep⟩ := dropped1.cell i x cell
        have := keep (.inl (List.count_eq_zero.mp noneNat)); subst this
        have before := (pre.owned.account.atCell cell alive).2
        have after := (acc1.atCell at_ alive).2
        obtain ⟨a, b, _⟩ := cells d cell
        simp only [ValidRC, a, b, Bool.false_eq_true, false_and, and_false, true_and, false_or] at before after
        have before : d.rc = _ := before.2.2
        rw [show (requestRoots caller q).shares i = 1 from one,
          show slotCount rt.heap o i = 0 from slots] at before
        have after : d.rc = 1 + slotCount h1 o i := after.2.2.trans (congrArg (· + slotCount h1 o i) one')
        change slotCount h1 o i = 0
        omega
      · unfold Roots.add at mem
        cases e : v2.loc? <;> simp only [e] at mem <;> exact lent i mem
      · obtain ⟨x, cell, object, persistent, frozen, _⟩ := dropped1.back at_
        obtain ⟨a, b, y, is, lt⟩ := cells x cell
        exact ⟨persistent.trans a, frozen.trans b, y, object.trans is, lt⟩
  exact ⟨h1, ran1, acc1, own1, dropped1⟩

theorem byteArrayCopySlice_preserves (rt : Runtime .bits32) (caller : Roots) (q : Request .bits32)
    (pre : CallState m rt caller q o) (v : Value .bits32) (k : Heap .bits32) (w : Nat)
    (r : Option String) (reply : byteArrayCopySliceMeaning q rt.heap rt.world = .ok v k w r) :
    LeafPost m rt caller q o v k w r := by
  obtain ⟨mode, rfl, rfl, p0, p1, p2, p3, p4, p5, v0, v1, v2, v3, v4, v5,
    c0, c1, c2, c3, c4, c5, src, srcOff, dst, dstOff, len, exact, h1,
    hPs, hVs, hb0, hb1, hb2, hb3, hb4, hb5, hCont, hr0, hr1, hr2, hr3, hr4, hr5,
    hTyV2, hTyNew, hRel1, hBranch⟩ := byteArrayCopySliceMeaning_ok reply
  have hv5Eq : v5 = .scalar (.uint8 exact) :=
    copySlice_value_uint8 (contents_six hVs hCont).2.2.2.2.2 hr5
  have hv5None : v5.loc? = none := by rw [hv5Eq]; rfl
  obtain ⟨h1', ran1', acc1, own1, dropped1⟩ :=
    copySlice_step1_account pre hPs hVs hb0 hb1 hb2 hb3 hb4 hb5 hv5None hCont
  cases hRel1.symm.trans ran1'
  have hSubNat : ∀ l ∈ taken [p1, p3, p4] [v1, v3, v4], l ∈ taken q.params.toList q.args.toList := by
    intro l hMem; rw [hPs, hVs]
    exact copySlice_natTaken_sub hb0 hb1 hb2 hb3 hb4 hb5 hv5None hMem
  have hSubDst : ∀ l ∈ taken [p2] [v2], l ∈ taken q.params.toList q.args.toList := by
    intro l hMem; rw [hPs, hVs]
    exact copySlice_dstTaken_sub hb0 hb1 hb2 hb3 hb4 hb5 hv5None hMem
  obtain ⟨count, lent⟩ := requestRoots_shares caller q.params.toList q.args.toList
  rw [← requestRoots_eq] at count lent
  rcases hBranch with ⟨_, hVEq, rfl⟩ | ⟨_, hVRes, hRel2⟩
  · -- Out-of-bounds: returns `v2` in `h1`
    rw [hVEq]
    have more1 : ∀ l ∈ caller.owned, 0 < (caller.add v2).shares l := by
      intro l mem
      have : 0 < caller.owned.count l := List.count_pos_iff.mpr mem
      unfold Roots.shares Roots.add
      cases v2.loc? <;> simp [List.count_cons] <;> omega
    refine
      { bounds := fun b => by rw [no_bounds hCont] at b; cases b
        loan := fun b => by rw [mode] at b; cases b
        typed := hTyV2
        monotone := by rw [dropped1.size]; exact Nat.le_refl _
        privateWorld := fun _ => rfl
        preserved := by
          rw [mode, show (ResultMode.owned == ResultMode.borrowed) = false from rfl]
          exact own1
        frame := fun l lt apart => by
          have here := Array.getElem?_eq_getElem lt
          obtain ⟨d, at_, _, _, _, _, keep⟩ := dropped1.cell l _ here
          have := keep (.inl fun mem => apart (.root (Array.mem_toList_iff.mp (taken_mem (hSubNat l mem))) rfl))
          rw [at_, this, here]
        immutable := fun l x cell alive prot => by
          obtain ⟨d, at_, live_⟩ := CallerOwned.stays (fun _ _ => id) dropped1 more1 acc1 (Protected.owned pre.backed prot)
          obtain ⟨d', at', object, persistent, frozen, _⟩ := dropped1.cell l x cell
          cases at_.symm.trans at'
          exact ⟨d, at_, live_, object, fun p => persistent.trans p, fun f => .inl (frozen.trans f)⟩ }
  · -- In-bounds: allocates fresh `.byteArray b'` in `h1` -> `h2`, releases `v2` -> `k`
    let b' := ByteArray.copySlice src srcOff dst dstOff len (exact != 0)
    let h2 := (build h1 (.leaf (.byteArray b'))).1
    let res := (build h1 (.leaf (.byteArray b'))).2
    have hVIsRes : v = res := hVRes
    subst hVIsRes
    have hFine : answerable (.leaf (.byteArray b')) = true := Leaf.allowed b'
    have built2 : Ownership m { rt with heap := h2 } ((caller.add v2).add res) o :=
      ownership_build own1 hFine
    have hDstLeaves : Leaves h2 (taken [p2] [v2]) := by
      intro l hMem
      obtain ⟨c, hCell, hLeaf⟩ := taken_leaves hCont l (hSubDst l hMem)
      obtain ⟨d, hAt1, hObj1, _⟩ := dropped1.cell l c hCell
      exact ⟨d, build_old _ hAt1, hObj1 ▸ hLeaf⟩
    have addShares (r : Roots) (x : Value .bits32) (l) :
        (r.add x).shares l = r.shares l + if x.loc? = some l then 1 else 0 := by
      cases e : x.loc? <;> simp [Roots.add, Roots.shares, e, List.count_cons]
    have hPaid2 : Account m h2 o (give (caller.add res).shares
        ((taken [p2] [v2]).map fun l => (.object (.heap l) : Value .bits32))) := by
      refine cast (congrArg (Account m h2 o) (funext fun l => ?_)) built2.account
      rw [give, hits_heaps, addShares, addShares, addShares]
      have hCnt : (taken [p2] [v2]).count l = if v2.loc? = some l then 1 else 0 := by
        simp only [taken, List.zip_cons_cons, List.zip_nil_right, List.filterMap_cons,
          List.filterMap_nil, hb2, Bool.false_eq_true, ↓reduceIte]
        cases v2.loc? with
        | none => simp
        | some l' =>
          simp only [List.count_cons, List.count_nil, Option.some.injEq]
          by_cases hEq : l' = l
          · subst hEq; simp
          · simp [hEq, beq_false_of_ne hEq]
      rw [hCnt]; omega
    have hKeep2 : Reserved o (caller.add res).shares := by
      intro l open_
      have pos := pre.owned.permissions.reserved l open_
      have none_ : (taken q.params.toList q.args.toList).count l = 0 := by
        rw [List.count_eq_zero]; intro mem
        exact open_ (pre.closed l (.root (Array.mem_toList_iff.mp (taken_mem mem)) rfl))
      simp only [Roots.shares, count l, none_] at pos
      rw [addShares]; simp only [Roots.shares]; omega
    obtain ⟨k', ran2', acc2⟩ := releaseAll_paid hDstLeaves hPaid2 hKeep2
    cases hRel2.symm.trans ran2'
    have dropped2 := releaseAll_dropped hDstLeaves hRel2
    have old2 : ∀ l d, h1[l]? = some d → h2[l]? = some d := fun _ _ => build_old _
    have more2 : ∀ l ∈ caller.owned, 0 < (caller.add res).shares l := by
      intro l mem
      have : 0 < caller.owned.count l := List.count_pos_iff.mpr mem
      rw [addShares]; simp only [Roots.shares]; omega
    have cellChain : ∀ l c, rt.heap[l]? = some c →
        ∃ d, k[l]? = some d ∧ d.object = c.object ∧ d.persistent = c.persistent ∧ d.frozen = c.frozen ∧
          (d.live = true → c.live = true) ∧
          ((l ∉ taken q.params.toList q.args.toList ∨ c.persistent ∨ c.frozen) → d = c) := by
      intro l c hCell
      obtain ⟨d1, hAt1, hO1, hP1, hF1, hL1, hK1⟩ := dropped1.cell l c hCell
      obtain ⟨d2, hAt2, hO2, hP2, hF2, hL2, hK2⟩ := dropped2.cell l d1 (old2 l d1 hAt1)
      refine ⟨d2, hAt2, hO2.trans hO1, hP2.trans hP1, hF2.trans hF1, fun h => hL1 (hL2 h), fun hWhy => ?_⟩
      rcases hWhy with hNot | hPerm
      · have h1Eq : d1 = c := hK1 (.inl fun hm => hNot (hSubNat l hm))
        have h2Eq : d2 = d1 := hK2 (.inl fun hm => hNot (hSubDst l hm))
        exact h2Eq.trans h1Eq
      · have h1Eq : d1 = c := hK1 (.inr hPerm)
        subst h1Eq
        exact hK2 (.inr hPerm)
    have stays2 {l} (own : CallerOwned rt.heap o caller l) : LiveAt k l := by
      induction own with
      | own mem => exact acc2.liveAt (Nat.add_pos_left (more2 _ mem) _)
      | permanent cell alive perm =>
        obtain ⟨d, at_, _, _, _, _, keep⟩ := cellChain _ _ cell
        exact ⟨d, at_, by rw [keep (.inr perm)]; exact alive⟩
      | field _ cell _ edge closed points ih =>
        obtain ⟨d, at_, alive⟩ := ih
        obtain ⟨d', at', object, _⟩ := cellChain _ _ cell
        cases at_.symm.trans at'
        exact acc2.liveAt (Nat.add_pos_right _ (edge_count at_ alive (object ▸ edge) closed points))
    have sub2 : Subgraph h2 k := by
      constructor
      · rintro l ⟨x, cell, alive, perm⟩
        obtain ⟨d, at_, _, _, _, _, keep⟩ := dropped2.cell l x cell
        have := keep (.inr (.inl perm)); subst this
        exact ⟨d, at_, alive, perm⟩
      · intro l d at_ alive
        obtain ⟨x, cell, object, persistent, _, liv⟩ := dropped2.back at_
        exact ⟨x, cell, liv alive, object, persistent⟩
    have hTyRes : res.matchesType q.result = true := by
      have hEq : res.matchesType q.result =
          (build rt.heap (.leaf (.byteArray .empty))).2.matchesType q.result := by
        cases q.result <;> rfl
      rw [hEq]; exact hTyNew
    refine
      { bounds := fun b => by rw [no_bounds hCont] at b; cases b
        loan := fun b => by rw [mode] at b; cases b
        typed := hTyRes
        monotone := by rw [dropped2.size, ← dropped1.size]; exact build_size _
        privateWorld := fun _ => rfl
        preserved := ?_
        frame := fun l lt apart => by
          have here := Array.getElem?_eq_getElem lt
          obtain ⟨d, at_, _, _, _, _, keep⟩ := cellChain l _ here
          have := keep (.inl fun mem => apart (.root (Array.mem_toList_iff.mp (taken_mem mem)) rfl))
          rw [at_, this, here]
        immutable := fun l x cell alive prot => by
          obtain ⟨d, at_, live_⟩ := stays2 (Protected.owned pre.backed prot)
          obtain ⟨d', at', object, persistent, frozen, _⟩ := cellChain l x cell
          cases at_.symm.trans at'
          exact ⟨d, at_, live_, object, fun p => persistent.trans p, fun f => .inl (frozen.trans f)⟩ }
    rw [mode, show (ResultMode.owned == ResultMode.borrowed) = false from rfl]
    refine Account.ownership (rt := { rt with heap := k }) acc2 (sub2.forest built2.forest) ⟨?_, ?_⟩
      (Globals.move (rt := { rt with heap := h2 }) built2.global rfl sub2.perm)
    · intro i mem
      have mem : i ∈ caller.borrowed := by
        unfold Roots.add at mem
        cases e : res.loc? <;> simpa [e] using mem
      cases pre.backed i (lent i mem) with
      | own own => exact .inl (List.count_pos_iff.mp (more2 i own))
      | permanent cell alive perm =>
        obtain ⟨d, at_, _, _, _, _, keep⟩ := cellChain _ _ cell
        have := keep (.inr perm); subst this
        exact .inr (.inr ⟨d, at_, alive, perm⟩)
      | @field l x b v _ own cell _ edge closed points =>
        obtain ⟨d, at_, alive⟩ := stays2 own
        obtain ⟨d', at', object, _⟩ := cellChain _ _ cell
        cases at_.symm.trans at'
        exact .inr (.inl ⟨l, d, b, v, at_, alive, object ▸ edge, closed, points⟩)
    · intro i j op
      obtain ⟨one, slots, notLent, cells⟩ := built2.permissions.openSlot i j op
      have noneAll : (taken q.params.toList q.args.toList).count i = 0 := by
        rw [List.count_eq_zero]; intro mem
        have := pre.closed i (.root (Array.mem_toList_iff.mp (taken_mem mem)) rfl) j
        rw [this] at op; cases op
      have noneDst : (taken [p2] [v2]).count i = 0 := by
        rw [List.count_eq_zero]; intro mem
        exact (List.count_eq_zero.mp noneAll) (hSubDst i mem)
      have hDstNe : v2.loc? ≠ some i := by
        intro hEq
        exact (List.count_eq_zero.mp noneDst) (by simp [taken, hb2, hEq])
      have one' : (caller.add res).owned.count i = 1 := by
        have hCnt : ((caller.add v2).add res).owned.count i = (caller.add res).owned.count i := by
          unfold Roots.add
          cases hv : v2.loc? with
          | none => rfl
          | some l' =>
            have hNe : l' ≠ i := fun hEq => hDstNe (hEq ▸ hv)
            cases hr : res.loc? <;> simp [List.count_cons, beq_false_of_ne hNe]
        omega
      obtain ⟨x, _, cell, unique, _⟩ := built2.opened i j op
      have alive : x.live = true := by simp [HeapCell.exclusive] at unique; exact unique.1.1.1
      refine ⟨one', ?_, fun mem => notLent ?_, fun d at_ => ?_⟩
      · obtain ⟨d, at_, _, _, _, _, keep⟩ := dropped2.cell i x cell
        have := keep (.inl (List.count_eq_zero.mp noneDst)); subst this
        have before := (built2.account.atCell cell alive).2
        have after := (acc2.atCell at_ alive).2
        obtain ⟨a, b, _⟩ := cells d cell
        simp only [ValidRC, a, b, Bool.false_eq_true, false_and, and_false, true_and, false_or] at before after
        have before : d.rc = _ := before.2.2
        rw [show ((caller.add v2).add res).shares i = 1 from one,
          show slotCount h2 o i = 0 from slots] at before
        have after : d.rc = 1 + slotCount k o i := after.2.2.trans (congrArg (· + slotCount k o i) one')
        change slotCount k o i = 0
        omega
      · have hMemC : i ∈ caller.borrowed := by
          unfold Roots.add at mem
          cases e : res.loc? <;> simp only [e] at mem <;> exact mem
        unfold Roots.add
        cases e : res.loc? <;> cases ev : v2.loc? <;> exact hMemC
      · obtain ⟨x, cell, object, persistent, frozen, _⟩ := dropped2.back at_
        obtain ⟨a, b, y, is, lt⟩ := cells x cell
        exact ⟨persistent.trans a, frozen.trans b, y, object.trans is, lt⟩

private theorem byteArrayCopySliceMeaning_agree (q : Request .bits32) (ys : Array (Value .bits32))
    (h k : Heap .bits32) (w z : Nat) (lenEq : q.args.size = ys.size)
    (same : contents h q.args = contents k ys)
    (ty2 : ∀ v0 v1 v2 v3 v4 v5 u0 u1 u2 u3 u4 u5,
      q.args.toList = [v0, v1, v2, v3, v4, v5] → ys.toList = [u0, u1, u2, u3, u4, u5] →
      v2.matchesType q.result = u2.matchesType q.result) :
    (∃ s, byteArrayCopySliceMeaning q h w = .refuse s ∧
          byteArrayCopySliceMeaning { q with args := ys } k z = .refuse s) ∨
    ∃ p0 p1 p2 p3 p4 p5 v0 v1 v2 v3 v4 v5 u0 u1 u2 u3 u4 u5 c0 c1 c2 c3 c4 c5,
    ∃ (src : ByteArray) (srcOff : Nat) (dst : ByteArray) (dstOff len : Nat) (exact : UInt8),
      q.params.toList = [p0, p1, p2, p3, p4, p5] ∧
      q.args.toList = [v0, v1, v2, v3, v4, v5] ∧
      ys.toList = [u0, u1, u2, u3, u4, u5] ∧
      p0.borrow = true ∧ p1.borrow = false ∧ p2.borrow = false ∧
      p3.borrow = false ∧ p4.borrow = false ∧ p5.borrow = false ∧
      contents h q.args = some [c0, c1, c2, c3, c4, c5] ∧
      contents k ys = some [c0, c1, c2, c3, c4, c5] ∧
      (Leaf.read c0 : Option ByteArray) = some src ∧
      (Leaf.read c1 : Option Nat) = some srcOff ∧
      (Leaf.read c2 : Option ByteArray) = some dst ∧
      (Leaf.read c3 : Option Nat) = some dstOff ∧
      (Leaf.read c4 : Option Nat) = some len ∧
      (Leaf.read c5 : Option UInt8) = some exact ∧
      byteArrayCopySliceMeaning q h w =
        (match releaseAll h (taken [p1, p3, p4] [v1, v3, v4]) with
         | .error _ => .refuse "unsupported ownership"
         | .ok h1 =>
           if src.size < srcOff then .ok v2 h1 w
           else
             let b' := ByteArray.copySlice src srcOff dst dstOff len (exact != 0)
             let (h2, res) := build h1 (.leaf (.byteArray b'))
             match releaseAll h2 (taken [p2] [v2]) with
             | .ok h3 => .ok res h3 w
             | .error _ => .refuse "unsupported ownership") ∧
      byteArrayCopySliceMeaning { q with args := ys } k z =
        (match releaseAll k (taken [p1, p3, p4] [u1, u3, u4]) with
         | .error _ => .refuse "unsupported ownership"
         | .ok k1 =>
           if src.size < srcOff then .ok u2 k1 z
           else
             let b' := ByteArray.copySlice src srcOff dst dstOff len (exact != 0)
             let (k2, res) := build k1 (.leaf (.byteArray b'))
             match releaseAll k2 (taken [p2] [u2]) with
             | .ok k3 => .ok res k3 z
             | .error _ => .refuse "unsupported ownership") := by
  have hLenList : q.args.toList.length = ys.toList.length := by simpa using lenEq
  have list_eq_six {α : Type} {xs : List α} (hl : xs.length = 6) :
      ∃ a0 a1 a2 a3 a4 a5, xs = [a0, a1, a2, a3, a4, a5] := by
    match xs with
    | [a0, a1, a2, a3, a4, a5] => exact ⟨a0, a1, a2, a3, a4, a5, rfl⟩
    | [] | [_] | [_, _] | [_, _, _] | [_, _, _, _] | [_, _, _, _, _] | _ :: _ :: _ :: _ :: _ :: _ :: _ :: _ =>
      simp at hl
  by_cases h6 : q.params.toList.length = 6 ∧ q.args.toList.length = 6
  · obtain ⟨hP6, hV6⟩ := h6
    have hU6 : ys.toList.length = 6 := hLenList.symm.trans hV6
    obtain ⟨p0, p1, p2, p3, p4, p5, hPs⟩ := list_eq_six hP6
    obtain ⟨v0, v1, v2, v3, v4, v5, hVs⟩ := list_eq_six hV6
    obtain ⟨u0, u1, u2, u3, u4, u5, hUs⟩ := list_eq_six hU6
    have hLeft : byteArrayCopySliceMeaning q h w =
        if q.resultMode == .owned then
          if p0.borrow && !p1.borrow && !p2.borrow && !p3.borrow && !p4.borrow && !p5.borrow then
            match contents h q.args with
            | some [c0, c1, c2, c3, c4, c5] =>
              match (Leaf.read c0 : Option ByteArray), (Leaf.read c1 : Option Nat),
                    (Leaf.read c2 : Option ByteArray), (Leaf.read c3 : Option Nat),
                    (Leaf.read c4 : Option Nat), (Leaf.read c5 : Option UInt8) with
              | some src, some srcOff, some dst, some dstOff, some len, some exact =>
                if v2.matchesType q.result &&
                    (build h (.leaf (.byteArray .empty))).2.matchesType q.result then
                  match releaseAll h (taken [p1, p3, p4] [v1, v3, v4]) with
                  | .error _ => .refuse "unsupported ownership"
                  | .ok h1 =>
                    if src.size < srcOff then .ok v2 h1 w
                    else
                      let b' := ByteArray.copySlice src srcOff dst dstOff len (exact != 0)
                      let (h2, res) := build h1 (.leaf (.byteArray b'))
                      match releaseAll h2 (taken [p2] [v2]) with
                      | .ok h3 => .ok res h3 w
                      | .error _ => .refuse "unsupported ownership"
                else .refuse "unsupported result"
              | _, _, _, _, _, _ => .refuse "unsupported arguments"
            | _ => .refuse "unsupported arguments"
          else .refuse "unsupported ownership"
        else .refuse "unsupported ownership" := by
      unfold byteArrayCopySliceMeaning; rw [hPs, hVs]; rfl
    have hRight : byteArrayCopySliceMeaning { q with args := ys } k z =
        if q.resultMode == .owned then
          if p0.borrow && !p1.borrow && !p2.borrow && !p3.borrow && !p4.borrow && !p5.borrow then
            match contents k ys with
            | some [c0, c1, c2, c3, c4, c5] =>
              match (Leaf.read c0 : Option ByteArray), (Leaf.read c1 : Option Nat),
                    (Leaf.read c2 : Option ByteArray), (Leaf.read c3 : Option Nat),
                    (Leaf.read c4 : Option Nat), (Leaf.read c5 : Option UInt8) with
              | some src, some srcOff, some dst, some dstOff, some len, some exact =>
                if u2.matchesType q.result &&
                    (build k (.leaf (.byteArray .empty))).2.matchesType q.result then
                  match releaseAll k (taken [p1, p3, p4] [u1, u3, u4]) with
                  | .error _ => .refuse "unsupported ownership"
                  | .ok k1 =>
                    if src.size < srcOff then .ok u2 k1 z
                    else
                      let b' := ByteArray.copySlice src srcOff dst dstOff len (exact != 0)
                      let (k2, res) := build k1 (.leaf (.byteArray b'))
                      match releaseAll k2 (taken [p2] [u2]) with
                      | .ok k3 => .ok res k3 z
                      | .error _ => .refuse "unsupported ownership"
                else .refuse "unsupported result"
              | _, _, _, _, _, _ => .refuse "unsupported arguments"
            | _ => .refuse "unsupported arguments"
          else .refuse "unsupported ownership"
        else .refuse "unsupported ownership" := by
      unfold byteArrayCopySliceMeaning; dsimp only; rw [hPs, hUs]; rfl
    by_cases hMode : (q.resultMode == .owned) = true
    · rw [ite_eq_left hMode] at hLeft hRight
      by_cases hBor : (p0.borrow && !p1.borrow && !p2.borrow && !p3.borrow && !p4.borrow && !p5.borrow) = true
      · rw [ite_eq_left hBor] at hLeft hRight
        rw [← same] at hRight
        cases hCont : contents h q.args with
        | none => rw [hCont] at hLeft hRight; exact .inl ⟨_, hLeft, hRight⟩
        | some cs =>
          rw [hCont] at hLeft hRight
          match cs with
          | [c0, c1, c2, c3, c4, c5] =>
            dsimp only at hLeft hRight
            cases hr0 : (Leaf.read c0 : Option ByteArray) with
            | none => rw [hr0] at hLeft hRight; exact .inl ⟨_, hLeft, hRight⟩
            | some src =>
              cases hr1 : (Leaf.read c1 : Option Nat) with
              | none => rw [hr0, hr1] at hLeft hRight; exact .inl ⟨_, hLeft, hRight⟩
              | some srcOff =>
                cases hr2 : (Leaf.read c2 : Option ByteArray) with
                | none => rw [hr0, hr1, hr2] at hLeft hRight; exact .inl ⟨_, hLeft, hRight⟩
                | some dst =>
                  cases hr3 : (Leaf.read c3 : Option Nat) with
                  | none => rw [hr0, hr1, hr2, hr3] at hLeft hRight; exact .inl ⟨_, hLeft, hRight⟩
                  | some dstOff =>
                    cases hr4 : (Leaf.read c4 : Option Nat) with
                    | none => rw [hr0, hr1, hr2, hr3, hr4] at hLeft hRight; exact .inl ⟨_, hLeft, hRight⟩
                    | some len =>
                      cases hr5 : (Leaf.read c5 : Option UInt8) with
                      | none => rw [hr0, hr1, hr2, hr3, hr4, hr5] at hLeft hRight; exact .inl ⟨_, hLeft, hRight⟩
                      | some exact =>
                        rw [hr0, hr1, hr2, hr3, hr4, hr5] at hLeft hRight
                        dsimp only at hLeft hRight
                        have hTyEq : v2.matchesType q.result = u2.matchesType q.result :=
                          ty2 v0 v1 v2 v3 v4 v5 u0 u1 u2 u3 u4 u5 hVs hUs
                        have hTyNew : (build h (.leaf (.byteArray .empty))).2.matchesType q.result =
                            (build k (.leaf (.byteArray .empty))).2.matchesType q.result := rfl
                        rw [← hTyEq, ← hTyNew] at hRight
                        by_cases hTy : (v2.matchesType q.result &&
                            (build h (.leaf (.byteArray .empty))).2.matchesType q.result) = true
                        · rw [ite_eq_left hTy] at hLeft hRight
                          simp only [Bool.and_eq_true, Bool.not_eq_true'] at hBor
                          obtain ⟨⟨⟨⟨⟨hb0, hb1⟩, hb2⟩, hb3⟩, hb4⟩, hb5⟩ := hBor
                          exact .inr ⟨p0, p1, p2, p3, p4, p5, v0, v1, v2, v3, v4, v5,
                            u0, u1, u2, u3, u4, u5, c0, c1, c2, c3, c4, c5,
                            src, srcOff, dst, dstOff, len, exact,
                            hPs, hVs, hUs, hb0, hb1, hb2, hb3, hb4, hb5,
                            rfl, same.symm.trans hCont, hr0, hr1, hr2, hr3, hr4, hr5, hLeft, hRight⟩
                        · rw [ite_eq_right hTy] at hLeft hRight; exact .inl ⟨_, hLeft, hRight⟩
          | [] | [_] | [_, _] | [_, _, _] | [_, _, _, _] | [_, _, _, _, _] | _ :: _ :: _ :: _ :: _ :: _ :: _ :: _ =>
            exact .inl ⟨_, hLeft, hRight⟩
      · rw [ite_eq_right hBor] at hLeft hRight; exact .inl ⟨_, hLeft, hRight⟩
    · rw [ite_eq_right hMode] at hLeft hRight; exact .inl ⟨_, hLeft, hRight⟩
  · have hNot : ∀ (qs : Request .bits32) (hh : Heap .bits32) (ww : Nat),
        qs.resultMode = q.resultMode →
        ¬ (qs.params.toList.length = 6 ∧ qs.args.toList.length = 6) →
        byteArrayCopySliceMeaning qs hh ww =
          if q.resultMode == .owned then .refuse "unsupported arguments" else .refuse "unsupported ownership" := by
      intro qs hh ww hM hNe
      unfold byteArrayCopySliceMeaning
      rw [hM]
      by_cases hm : (q.resultMode == .owned) = true
      · rw [ite_eq_left hm, ite_eq_left hm]
        split
        · next p0 p1 p2 p3 p4 p5 v0 v1 v2 v3 v4 v5 hP hV =>
          exact absurd ⟨by simp [hP], by simp [hV]⟩ hNe
        · rfl
      · rw [ite_eq_right hm, ite_eq_right hm]
    have h1 := hNot q h w rfl h6
    have h2 := hNot { q with args := ys } k z rfl (by simpa [hLenList] using h6)
    by_cases hm : (q.resultMode == .owned) = true
    · rw [ite_eq_left hm] at h1 h2; exact .inl ⟨_, h1, h2⟩
    · rw [ite_eq_right hm] at h1 h2; exact .inl ⟨_, h1, h2⟩

theorem byteArrayCopySlice_equivariant (ρ : Renaming) (q : Request .bits32)
    (args : Array (Value .bits32)) (h k : Heap .bits32) (w : Nat) (heaps : ρ.heap h k)
    (related : TraceRel ρ.value q.args args) :
    ρ.reply h k (byteArrayCopySliceMeaning q h w) (byteArrayCopySliceMeaning { q with args } k w) := by
  have hContEq := contents_of (fun _ _ => content_renamed heaps) related
  have hTy2 : ∀ v0 v1 v2 v3 v4 v5 u0 u1 u2 u3 u4 u5,
      q.args.toList = [v0, v1, v2, v3, v4, v5] → args.toList = [u0, u1, u2, u3, u4, u5] →
      v2.matchesType q.result = u2.matchesType q.result := by
    intro v0 v1 v2 v3 v4 v5 u0 u1 u2 u3 u4 u5 hVs hUs
    have hR2 : ρ.value v2 u2 := by
      have := related.2 2 (by simp [← Array.length_toList, hVs]) (by simp [← Array.length_toList, hUs])
      simpa [← Array.getElem_toList, hVs, hUs] using this
    unfold Renaming.value at hR2
    split at hR2
    · rfl
    · rw [hR2]
  rcases byteArrayCopySliceMeaning_agree q args h k w w related.1 hContEq hTy2 with
    ⟨s, a, b⟩ | ⟨p0, p1, p2, p3, p4, p5, v0, v1, v2, v3, v4, v5, u0, u1, u2, u3, u4, u5,
      c0, c1, c2, c3, c4, c5, src, srcOff, dst, dstOff, len, exact,
      hPs, hVs, hUs, hb0, hb1, hb2, hb3, hb4, hb5, hCont, hContK, hr0, hr1, hr2, hr3, hr4, hr5, hEqL, hEqR⟩
  · rw [a, b]; rfl
  · rw [hEqL, hEqR]
    have hRelIdx : ∀ idx (h1 : idx < 6),
        ρ.value (q.args[idx]'(by simp [← Array.length_toList, hVs]; omega))
          (args[idx]'(by simp [← Array.length_toList, hUs]; omega)) :=
      fun idx _ => related.2 idx _ _
    have hR1 : ρ.value v1 u1 := by simpa [← Array.getElem_toList, hVs, hUs] using hRelIdx 1 (by decide)
    have hR2 : ρ.value v2 u2 := by simpa [← Array.getElem_toList, hVs, hUs] using hRelIdx 2 (by decide)
    have hR3 : ρ.value v3 u3 := by simpa [← Array.getElem_toList, hVs, hUs] using hRelIdx 3 (by decide)
    have hR4 : ρ.value v4 u4 := by simpa [← Array.getElem_toList, hVs, hUs] using hRelIdx 4 (by decide)
    have hValLoc : ∀ (τ : Renaming) (a b : Value .bits32), τ.value a b →
        (a.loc? = none ∧ b.loc? = none) ∨ ∃ i j, a.loc? = some i ∧ b.loc? = some j ∧ τ.pairs i j := by
      intro τ a b hab
      unfold Renaming.value at hab
      split at hab
      · exact .inr ⟨_, _, rfl, rfl, hab⟩
      · next apart =>
        subst hab
        cases a with
        | object x =>
          cases x with
          | heap i => exact absurd rfl (apart i i rfl)
          | tagged => exact .inl ⟨rfl, rfl⟩
        | _ => exact .inl ⟨rfl, rfl⟩
    have hNatTrace : TraceRel ρ.value #[v1, v3, v4] #[u1, u3, u4] := by
      refine ⟨rfl, fun i hi1 _ => ?_⟩
      have hCases : i = 0 ∨ i = 1 ∨ i = 2 := by simp at hi1; omega
      rcases hCases with rfl | rfl | rfl
      · simpa using hR1
      · simpa using hR3
      · simpa using hR4
    have hPairsNat := taken_related (hValLoc ρ) [p1, p3, p4] hNatTrace
    have hL5 : v5.loc? = none := by rw [copySlice_value_uint8 (contents_six hVs hCont).2.2.2.2.2 hr5]; rfl
    have hR5 : u5.loc? = none := by rw [copySlice_value_uint8 (contents_six hUs hContK).2.2.2.2.2 hr5]; rfl
    have hLeavesL : Leaves h (taken [p1, p3, p4] [v1, v3, v4]) := fun l hm =>
      taken_leaves hCont l (by rw [hPs, hVs]; exact copySlice_natTaken_sub hb0 hb1 hb2 hb3 hb4 hb5 hL5 hm)
    have hLeavesR : Leaves k (taken [p1, p3, p4] [u1, u3, u4]) := fun l hm =>
      taken_leaves (q := { q with args }) hContK l
        (by simp [hPs, hUs]; exact copySlice_natTaken_sub hb0 hb1 hb2 hb3 hb4 hb5 hR5 hm)
    rcases releaseAll_renamed heaps hPairsNat hLeavesL hLeavesR with
      ⟨e, e', x, y⟩ | ⟨h1, k1, x, y, heaps1⟩
    · rw [x, y]; rfl
    · rw [x, y]; dsimp only
      by_cases hOob : src.size < srcOff
      · rw [ite_eq_left hOob, ite_eq_left hOob]
        exact ⟨rfl, rfl, ρ, fun _ _ => id, fun _ _ => .inl, hR2, heaps1⟩
      · rw [ite_eq_right hOob, ite_eq_right hOob]
        let b' := ByteArray.copySlice src srcOff dst dstOff len (exact != 0)
        obtain ⟨σ, wider, fresh, new, all⟩ := renamed_build heaps1 (Leaf.allowed b')
        have hFreshH : ∀ i j, σ.pairs i j → ρ.pairs i j ∨ (h.size ≤ i ∧ k.size ≤ j) := by
          intro i j hp
          have hSz1 := (releaseAll_dropped hLeavesL x).size
          have hSz2 := (releaseAll_dropped hLeavesR y).size
          simpa [hSz1, hSz2] using fresh i j hp
        have hDstTrace : TraceRel σ.value #[v2] #[u2] := by
          refine ⟨rfl, fun i hi1 _ => ?_⟩
          have hi0 : i = 0 := by simp at hi1; omega
          subst hi0
          change σ.value v2 u2
          unfold Renaming.value at hR2 ⊢
          split at hR2
          · exact wider _ _ hR2
          · exact hR2
        have hPairsDst := taken_related (hValLoc σ) [p2] hDstTrace
        have hDL : Leaves (build h1 (.leaf (.byteArray b'))).1 (taken [p2] [v2]) := by
          intro l hm
          obtain ⟨c, hc, hlf⟩ := taken_leaves hCont l (by rw [hPs, hVs]; exact copySlice_dstTaken_sub hb0 hb1 hb2 hb3 hb4 hb5 hL5 hm)
          obtain ⟨d, hd, ho, _⟩ := (releaseAll_dropped hLeavesL x).cell l c hc
          exact ⟨d, build_old _ hd, ho ▸ hlf⟩
        have hDR : Leaves (build k1 (.leaf (.byteArray b'))).1 (taken [p2] [u2]) := by
          intro l hm
          obtain ⟨c, hc, hlf⟩ := taken_leaves (q := { q with args }) hContK l
            (by simp [hPs, hUs]; exact copySlice_dstTaken_sub hb0 hb1 hb2 hb3 hb4 hb5 hR5 hm)
          obtain ⟨d, hd, ho, _⟩ := (releaseAll_dropped hLeavesR y).cell l c hc
          exact ⟨d, build_old _ hd, ho ▸ hlf⟩
        rcases releaseAll_renamed all hPairsDst hDL hDR with
          ⟨e, e', x2, y2⟩ | ⟨h3, k3, x2, y2, heaps3⟩
        · change releaseAll (build h1 (.leaf (.byteArray b'))).1 (taken [p2] [v2]) = _ at x2
          change releaseAll (build k1 (.leaf (.byteArray b'))).1 (taken [p2] [u2]) = _ at y2
          rw [x2, y2]; rfl
        · change releaseAll (build h1 (.leaf (.byteArray b'))).1 (taken [p2] [v2]) = _ at x2
          change releaseAll (build k1 (.leaf (.byteArray b'))).1 (taken [p2] [u2]) = _ at y2
          rw [x2, y2]; exact ⟨rfl, rfl, σ, wider, hFreshH, new, heaps3⟩

theorem byteArrayCopySlice_pure (q : Request .bits32) (ys : Array (Value .bits32))
    {rt rt' : Runtime .bits32} {caller caller' : Roots} {o o' : OpenSlots}
    (call : CallState m rt caller q o) (call' : CallState m rt' caller' { q with args := ys } o')
    (related : TraceRel (Same rt.heap rt'.heap) q.args ys) :
    match byteArrayCopySliceMeaning q rt.heap rt.world,
          byteArrayCopySliceMeaning { q with args := ys } rt'.heap rt'.world with
    | .ok v h' w' r, .ok u k' z' s => Same h' k' v u ∧ r = s ∧ w' = rt.world ∧ z' = rt'.world
    | .refuse a, .refuse b | .panic a, .panic b => a = b
    | _, _ => False := by
  have hContEq := contents_of (fun _ _ => content_same) related
  have hTy2 : ∀ v0 v1 v2 v3 v4 v5 u0 u1 u2 u3 u4 u5,
      q.args.toList = [v0, v1, v2, v3, v4, v5] → ys.toList = [u0, u1, u2, u3, u4, u5] →
      v2.matchesType q.result = u2.matchesType q.result := by
    intro v0 v1 v2 v3 v4 v5 u0 u1 u2 u3 u4 u5 hVs hUs
    have hSame2 : Same rt.heap rt'.heap v2 u2 := by
      have := related.2 2 (by simp [← Array.length_toList, hVs]) (by simp [← Array.length_toList, hUs])
      simpa [← Array.getElem_toList, hVs, hUs] using this
    cases hSame2 <;> rfl
  rcases byteArrayCopySliceMeaning_agree q ys rt.heap rt'.heap rt.world rt'.world related.1 hContEq hTy2 with
    ⟨s, a, b⟩ | ⟨p0, p1, p2, p3, p4, p5, v0, v1, v2, v3, v4, v5, u0, u1, u2, u3, u4, u5,
      c0, c1, c2, c3, c4, c5, src, srcOff, dst, dstOff, len, exact,
      hPs, hVs, hUs, hb0, hb1, hb2, hb3, hb4, hb5, hCont, hContK, hr0, hr1, hr2, hr3, hr4, hr5, hEqL, hEqR⟩
  · rw [a, b]
  · rw [hEqL, hEqR]
    obtain ⟨_, hc1L, hc2L, hc3L, hc4L, hc5L⟩ := contents_six hVs hCont
    obtain ⟨_, hc1R, hc2R, hc3R, hc4R, hc5R⟩ := contents_six hUs hContK
    have hL5 : v5.loc? = none := by rw [copySlice_value_uint8 hc5L hr5]; rfl
    have hR5 : u5.loc? = none := by rw [copySlice_value_uint8 hc5R hr5]; rfl
    obtain ⟨h1, ran1, _, own1, dropped1⟩ :=
      copySlice_step1_account call hPs hVs hb0 hb1 hb2 hb3 hb4 hb5 hL5 hCont
    obtain ⟨k1, ran1', _, own1', dropped1'⟩ :=
      copySlice_step1_account call' (q := { q with args := ys }) hPs hUs hb0 hb1 hb2 hb3 hb4 hb5 hR5 hContK
    rw [ran1, ran1']; dsimp only
    by_cases hOob : src.size < srcOff
    · rw [ite_eq_left hOob, ite_eq_left hOob]
      refine ⟨?_, rfl, rfl, rfl⟩
      obtain ⟨lDst, cDst, rfl, hCellL, hLiveL, hObjL⟩ := copySlice_value_byteArray hc2L hr2
      obtain ⟨lDst', cDst', rfl, hCellR, hLiveR, hObjR⟩ := copySlice_value_byteArray hc2R hr2
      have hNotNatL : lDst ∉ taken [p1, p3, p4] [v1, v3, v4] := by
        intro hm
        simp only [taken, List.zip_cons_cons, List.zip_nil_right,
          List.filterMap_cons, List.filterMap_nil, hb1, hb3, hb4,
          Bool.false_eq_true, ↓reduceIte] at hm
        have checkNat : ∀ {vv : Value .bits32} {cc : Content} {nn : Nat},
            content rt.heap vv = some cc → (Leaf.read cc : Option Nat) = some nn →
            vv.loc? ≠ some lDst := by
          intro vv cc nn hcv hnv hEq
          obtain ⟨cn, hcn, _, hon⟩ := copySlice_value_nat_heap hcv hnv hEq
          cases hCellL.symm.trans hcn; rw [hObjL] at hon; cases hon
        cases h1' : v1.loc? <;> cases h3' : v3.loc? <;> cases h4' : v4.loc? <;>
          simp only [h1', h3', h4', List.mem_cons, List.not_mem_nil, or_false] at hm
        all_goals first | exact hm | (rcases hm with rfl | rfl | rfl
          <;> first | exact checkNat hc1L hr1 h1' | exact checkNat hc3L hr3 h3' | exact checkNat hc4L hr4 h4')
      have hNotNatR : lDst' ∉ taken [p1, p3, p4] [u1, u3, u4] := by
        intro hm
        simp only [taken, List.zip_cons_cons, List.zip_nil_right,
          List.filterMap_cons, List.filterMap_nil, hb1, hb3, hb4,
          Bool.false_eq_true, ↓reduceIte] at hm
        have checkNat : ∀ {vv : Value .bits32} {cc : Content} {nn : Nat},
            content rt'.heap vv = some cc → (Leaf.read cc : Option Nat) = some nn →
            vv.loc? ≠ some lDst' := by
          intro vv cc nn hcv hnv hEq
          obtain ⟨cn, hcn, _, hon⟩ := copySlice_value_nat_heap hcv hnv hEq
          cases hCellR.symm.trans hcn; rw [hObjR] at hon; cases hon
        cases h1' : u1.loc? <;> cases h3' : u3.loc? <;> cases h4' : u4.loc? <;>
          simp only [h1', h3', h4', List.mem_cons, List.not_mem_nil, or_false] at hm
        all_goals first | exact hm | (rcases hm with rfl | rfl | rfl
          <;> first | exact checkNat hc1R hr1 h1' | exact checkNat hc3R hr3 h3' | exact checkNat hc4R hr4 h4')
      obtain ⟨dL, hAtL, _, _, _, _, hKL⟩ := dropped1.cell lDst cDst hCellL
      obtain ⟨dR, hAtR, _, _, _, _, hKR⟩ := dropped1'.cell lDst' cDst' hCellR
      rw [hKL (.inl hNotNatL)] at hAtL
      rw [hKR (.inl hNotNatR)] at hAtR
      refine .heap hAtL hAtR hLiveL hLiveR (by rw [hObjL, hObjR]) ?_
      intro _ _ _ hEdge; simp [hObjL, HeapObject.fields] at hEdge
    · rw [ite_eq_right hOob, ite_eq_right hOob]
      let b' := ByteArray.copySlice src srcOff dst dstOff len (exact != 0)
      have hBuiltL := ownership_build own1 (Leaf.allowed b')
      have hBuiltR := ownership_build own1' (Leaf.allowed b')
      have hSubDstL : ∀ l ∈ taken [p2] [v2], l ∈ taken q.params.toList q.args.toList := by
        intro l hm; rw [hPs, hVs]; exact copySlice_dstTaken_sub hb0 hb1 hb2 hb3 hb4 hb5 hL5 hm
      have hSubDstR : ∀ l ∈ taken [p2] [u2], l ∈ taken q.params.toList ys.toList := by
        intro l hm; rw [hPs, hUs]; exact copySlice_dstTaken_sub hb0 hb1 hb2 hb3 hb4 hb5 hR5 hm
      have hDL : Leaves (build h1 (.leaf (.byteArray b'))).1 (taken [p2] [v2]) := by
        intro l hm
        obtain ⟨c, hc, hlf⟩ := taken_leaves hCont l (hSubDstL l hm)
        obtain ⟨d, hd, ho, _⟩ := dropped1.cell l c hc
        exact ⟨d, build_old _ hd, ho ▸ hlf⟩
      have hDR : Leaves (build k1 (.leaf (.byteArray b'))).1 (taken [p2] [u2]) := by
        intro l hm
        obtain ⟨c, hc, hlf⟩ := taken_leaves (q := { q with args := ys }) hContK l (hSubDstR l hm)
        obtain ⟨d, hd, ho, _⟩ := dropped1'.cell l c hc
        exact ⟨d, build_old _ hd, ho ▸ hlf⟩
      have paid2 {hh : Heap .bits32} {oo : OpenSlots} {cc : Roots} {vv : Value .bits32}
          {mm : Spec.Module} {rr : Runtime .bits32} {qq : Request .bits32}
          (hCall : CallState mm rr cc qq oo)
          (hSub : ∀ l ∈ taken [p2] [vv], l ∈ taken qq.params.toList qq.args.toList)
          (hOwn : Ownership mm { rr with heap := (build hh (.leaf (.byteArray b'))).1 }
            ((cc.add vv).add (build hh (.leaf (.byteArray b'))).2) oo)
          (hLvs : Leaves (build hh (.leaf (.byteArray b'))).1 (taken [p2] [vv])) :
          ∃ out, releaseAll (build hh (.leaf (.byteArray b'))).1 (taken [p2] [vv]) = .ok out := by
        have addS (r : Roots) (x : Value .bits32) (l) :
            (r.add x).shares l = r.shares l + if x.loc? = some l then 1 else 0 := by
          cases e : x.loc? <;> simp [Roots.add, Roots.shares, e, List.count_cons]
        obtain ⟨cnt, _⟩ := requestRoots_shares cc qq.params.toList qq.args.toList
        rw [← requestRoots_eq] at cnt
        have hP : Account mm (build hh (.leaf (.byteArray b'))).1 oo
            (give (cc.add (build hh (.leaf (.byteArray b'))).2).shares
              ((taken [p2] [vv]).map fun l => (.object (.heap l) : Value .bits32))) := by
          refine cast (congrArg (Account mm _ oo) (funext fun l => ?_)) hOwn.account
          rw [give, hits_heaps, addS, addS, addS]
          have hC : (taken [p2] [vv]).count l = if vv.loc? = some l then 1 else 0 := by
            simp only [taken, List.zip_cons_cons, List.zip_nil_right,
              List.filterMap_cons, List.filterMap_nil, hb2, Bool.false_eq_true, ↓reduceIte]
            cases vv.loc? with
            | none => simp
            | some l' =>
              simp only [List.count_cons, List.count_nil, Option.some.injEq]
              by_cases hEq : l' = l
              · subst hEq; simp
              · simp [hEq, beq_false_of_ne hEq]
          rw [hC]; omega
        have hK : Reserved oo (cc.add (build hh (.leaf (.byteArray b'))).2).shares := by
          intro l op
          have pos := hCall.owned.permissions.reserved l op
          have none_ : (taken qq.params.toList qq.args.toList).count l = 0 := by
            rw [List.count_eq_zero]; intro mem
            exact op (hCall.closed l (.root (Array.mem_toList_iff.mp (taken_mem mem)) rfl))
          simp only [Roots.shares, cnt l, none_] at pos
          rw [addS]; simp only [Roots.shares]; omega
        obtain ⟨out, hOut, _⟩ := releaseAll_paid hLvs hP hK
        exact ⟨out, hOut⟩
      obtain ⟨h3, hRan2L⟩ := paid2 call hSubDstL hBuiltL hDL
      obtain ⟨k3, hRan2R⟩ := paid2 call' hSubDstR hBuiltR hDR
      rw [hRan2L, hRan2R]
      refine ⟨?_, rfl, rfl, rfl⟩
      have hDrop2L := releaseAll_dropped hDL hRan2L
      have hDrop2R := releaseAll_dropped hDR hRan2R
      have last {hh hOut : Heap .bits32} {ls : List Location}
          (hLvs : Leaves hh ls)
          (gone : Dropped ls (build hh (.leaf (.byteArray b'))).1 hOut) :
          hOut[hh.size]? = some { object := .byteArray b' } := by
        obtain ⟨d, at_, _, _, _, _, keep⟩ := gone.cell hh.size { object := .byteArray b' } (by simp [build, alloc])
        rw [at_, keep (.inl fun mem => ?_)]
        obtain ⟨_, cell, _⟩ := hLvs _ mem
        exact Nat.lt_irrefl _ (Array.getElem?_eq_some_iff.mp cell).1
      have hLvs1L : Leaves h1 (taken [p2] [v2]) := fun l hm => by
        obtain ⟨c, hc, hlf⟩ := taken_leaves hCont l (hSubDstL l hm)
        obtain ⟨d, hd, ho, _⟩ := dropped1.cell l c hc
        exact ⟨d, hd, ho ▸ hlf⟩
      have hLvs1R : Leaves k1 (taken [p2] [u2]) := fun l hm => by
        obtain ⟨c, hc, hlf⟩ := taken_leaves (q := { q with args := ys }) hContK l (hSubDstR l hm)
        obtain ⟨d, hd, ho, _⟩ := dropped1'.cell l c hc
        exact ⟨d, hd, ho ▸ hlf⟩
      refine .heap (c := { object := .byteArray b' }) (d := { object := .byteArray b' })
        (last hLvs1L hDrop2L) (last hLvs1R hDrop2R) rfl rfl rfl ?_
      intro _ _ _ hEdge; simp [HeapObject.fields] at hEdge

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
  | byteArrayCopySlice (supported : n = ``ByteArray.copySlice)

def callRoute (n : Name) (lent : Bool) : CallRoute n :=
  if lent then
    if alloc : isArrayAlloc n then .array (.inl alloc)
    else if ba : n = ``ByteArray.emptyWithCapacity then .byteArrayEmpty ba
    else .table
  else
    if push : consumingArrayWrite n then .array (.inr (consumingArrayWrite_iff.mp push))
    else if baPush : n = ``ByteArray.push then .byteArrayPush baPush
    else if baCopy : n = ``ByteArray.copySlice then .byteArrayCopySlice baCopy
    else .scalar

theorem callRoute_alloc {n : Name} (alloc : isArrayAlloc n = true) :
    callRoute n true = .array (.inl alloc) := by
  simp [callRoute, alloc]

theorem callRoute_byteArrayEmpty {n : Name} (eq : n = ``ByteArray.emptyWithCapacity) :
    callRoute n true = .byteArrayEmpty eq := by
  subst n
  have other : isArrayAlloc ``ByteArray.emptyWithCapacity = false := by rfl
  simp [callRoute, other]

theorem callRoute_byteArrayPush {n : Name} (eq : n = ``ByteArray.push) :
    callRoute n false = .byteArrayPush eq := by
  subst n
  have other : consumingArrayWrite ``ByteArray.push = false := by rfl
  simp [callRoute, other]

theorem callRoute_byteArrayCopySlice {n : Name} (eq : n = ``ByteArray.copySlice) :
    callRoute n false = .byteArrayCopySlice eq := by
  subst n
  have other : ¬ consumingArrayWrite ``ByteArray.copySlice = true := by
    intro push; cases push
  have notPush : ¬ ``ByteArray.copySlice = ``ByteArray.push := by
    intro same; exact absurd (Name.str.inj same).2 (by decide)
  unfold callRoute
  rw [if_neg Bool.false_ne_true, dif_neg other, dif_neg notPush, dif_pos rfl]

theorem callRoute_push {n : Name} (push : n = ``Array.push) :
    callRoute n false = .array (.inr push) := by
  subst n
  rfl

/-- A successful scalar row can never be an array or capacity-preserving byte-array operation. -/
theorem callRoute_scalar {n : Name} {cs : List Content} {c : Content}
    (row : scalarTable n cs = some c) (lent : Bool) :
    callRoute n lent = if lent then .table else .scalar := by
  have other : ¬ (isArrayAlloc n = true ∨ n = ``Array.push ∨
      n = ``ByteArray.emptyWithCapacity ∨ n = ``ByteArray.push ∨ n = ``ByteArray.copySlice) := by
    rw [isArrayAlloc_iff]
    intro array
    have absent : leafTable n = none := by
      have noFloat : Fir.LeanIR.FloatPrimitives.find? n = none := by
        rcases array with (rfl | rfl) | rfl | rfl | rfl | rfl <;>
          simp [Fir.LeanIR.FloatPrimitives.find?, Fir.LeanIR.FloatPrimitives.all,
            Fir.LeanIR.FloatPrimitives.Op.entry]
      unfold leafTable
      rw [noFloat]
      rcases array with (rfl | rfl) | rfl | rfl | rfl | rfl <;> rfl
    simp [scalarTable, absent] at row
  have noAlloc : ¬ isArrayAlloc n = true := fun a => other (.inl a)
  have noPush : ¬ consumingArrayWrite n = true := fun p => other (.inr (.inl (consumingArrayWrite_iff.mp p)))
  have noBA : n ≠ ``ByteArray.emptyWithCapacity := fun b => other (.inr (.inr (.inl b)))
  have noBAPush : n ≠ ``ByteArray.push := fun b => other (.inr (.inr (.inr (.inl b))))
  have noBACopy : n ≠ ``ByteArray.copySlice := fun b => other (.inr (.inr (.inr (.inr b))))
  simp [callRoute, noAlloc, noPush, noBA, noBAPush, noBACopy]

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
    | .byteArrayCopySlice _ => byteArrayCopySliceMeaning q h w
  admissible m := by
    constructor
    · intro rt caller q o wf pre v h w r reply
      split at reply
      · exact (tablePrimitives.admissible m).preserves rt caller q o wf pre v h w r reply
      · exact owned_preserves _ rt caller q pre v h w r reply
      · exact arrayWrite_preserves m rt caller q o wf pre.owned pre.closed pre.backed v h w r reply
      · exact leaf_preserves m (fn1 ByteArray.emptyWithCapacity) rt caller q o pre.owned v h w r reply
      · exact owned_preserves _ rt caller q pre v h w r reply
      · exact byteArrayCopySlice_preserves rt caller q pre v h w r reply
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
      | byteArrayCopySlice _ => exact byteArrayCopySlice_equivariant ρ q args h k w heaps related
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
    | byteArrayCopySlice _ => exact byteArrayCopySlice_pure q ys call call' related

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

/-- A `ByteArray.copySlice` call consuming its heap destination reaches `callPrimitives.meaning`. -/
theorem callPrimitives_of_byteArrayCopySlice {q : Request .bits32} {h h' : Heap .bits32}
    {w w' : Nat} {v : Value .bits32} {r : Option String}
    (name : q.name = ``ByteArray.copySlice) (gives : allLent q.params q.args = false)
    (ok : byteArrayCopySliceMeaning q h w = .ok v h' w' r) :
    callPrimitives.meaning q h w = .ok v h' w' r := by
  simpa only [callPrimitives, gives, callRoute_byteArrayCopySlice name] using ok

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
