import FirTalos.Binary.BinaryLiveMap
import Fir.Compiler.ReleasedHost
import Fir.Compiler.LCNF
import Lean.Elab.Command

/-!
`{ b with n := x + y }` is updated in place: the old `n` dies, then `Nat.add` runs, then the field
is written. At the call the live box points to the dead old `n`. No memory is related to that heap when
address maps have live objects only (`hole_unrelated`).

`hostile` is a table of primitives that uses this. It is the real table at every other heap. At such a
heap it returns the first argument of `Nat.add` instead of a copy of the same contents. Each target host
of the real table is a host of `hostile` too, and a frugal one (`hostile_hosts`). So the certificate of
headroom could name `hostile`, whose run is small (`old_headroom`), while the real run is not.
See `bugs/FIR-BUG-wasm-none-binary-open-field-at-external-call.md`.
-/

set_option autoImplicit false
namespace Hostile
open Lean Fir.LeanIR Fir.LeanIR.Spec Fir.Compiler Fir.Compiler.Contract Fir.Compiler.Primitives
open Fir.Wasm.Concrete FirTalos.Binary.BinaryModel

/-- A live constructor has a field to a cell that is dead. -/
def Hole (h : Heap .bits32) : Prop :=
  ∃ (i : Nat) (c : HeapCell .bits32) (o : Constructor .bits32) (n l : Nat), h[i]? = some c ∧ c.live = true ∧ c.object = .ctor o ∧
    o.objectFields[n]? = some (.object (.heap l)) ∧ ¬ LiveAt h l

theorem hole_unrelated {tables : SpecHeap.ClosureTables} {h : Heap .bits32} {mem am} (hole : Hole h) :
    ¬ LiveMappedHeapRel tables h mem am := by
  rintro ⟨rel, live⟩
  obtain ⟨i, c, o, n, l, cell, alive, obj, field, dead⟩ := hole
  obtain ⟨addr, _, _, hdr, _, _, _, cellRel⟩ := rel.live i c cell alive
  rw [SpecHeap.ObjectRel, obj] at cellRel
  obtain ⟨w, _, r⟩ := cellRel.objectFields n _ field
  cases r with
  | heap _ _ mapped _ => exact dead (live _ _ mapped)

def inv (ρ : Renaming) : Renaming := ⟨fun i j => ρ.pairs j i, fun a b => ρ.injective a b, fun a b => ρ.unique a b⟩

theorem inv_value {ρ : Renaming} {v w : Value .bits32} (r : ρ.value v w) : (inv ρ).value w v := by
  unfold Renaming.value at *
  split at r
  · exact r
  · next apart =>
    subst r
    cases v with
    | object r => cases r with
      | heap i => exact (apart i i rfl rfl).elim
      | tagged => rfl
    | _ => rfl

theorem inv_trace {ρ : Renaming} {xs ys : Array (Value .bits32)} (r : TraceRel ρ.value xs ys) :
    TraceRel (inv ρ).value ys xs := ⟨r.1.symm, fun i a b => inv_value (r.2 i b a)⟩

theorem inv_heap {ρ : Renaming} {h k : Heap .bits32} (r : ρ.heap h k) : (inv ρ).heap k h := by
  refine ⟨r.2.1, r.1, fun i j p => ?_⟩
  obtain ⟨c, d, hi, hj, a, b, e, f, g⟩ := r.2.2 j i p
  refine ⟨d, c, hj, hi, a.symm, b.symm, e.symm, f.symm, ?_⟩
  revert g
  cases c.object <;> cases d.object <;> intro g <;> simp_all
  · exact inv_trace g.2.2.2
  · exact inv_trace g.2.2
  · exact inv_trace g

theorem hole_renamed {ρ : Renaming} {h k : Heap .bits32} (r : ρ.heap h k) (hole : Hole h) : Hole k := by
  obtain ⟨i, c, o, n, l, cell, alive, obj, field, dead⟩ := hole
  obtain ⟨j, p⟩ := r.1 i (Array.getElem?_eq_some_iff.mp cell).1
  obtain ⟨c', d, hi, hj, _, lv, _, _, objs⟩ := r.2.2 i j p
  rw [cell] at hi; cases hi
  rw [obj] at objs
  cases od : d.object <;> rw [od] at objs <;> simp only [reduceCtorEq] at objs
  next o' =>
  obtain ⟨_, _, _, size, each⟩ := objs
  obtain ⟨lt, e⟩ := Array.getElem?_eq_some_iff.mp field
  have rel := each n lt (size ▸ lt)
  rw [e] at rel
  unfold Renaming.value at rel
  split at rel
  · next x y ex ey =>
    cases ex
    refine ⟨j, d, o', n, y, hj, lv ▸ alive, od, by rw [Array.getElem?_eq_getElem (size ▸ lt), ey], ?_⟩
    rintro ⟨e', at_, lives⟩
    obtain ⟨a, b, ha, hb, _, lv', _⟩ := r.2.2 _ _ rel
    rw [at_] at hb; cases hb
    exact dead ⟨a, ha, lv' ▸ lives⟩
  · next apart =>
    -- a heap reference is renamed to a heap reference
    exact (apart _ _ rfl rel.symm).elim

theorem same_of_content {h k : Heap .bits32} {v w : Value .bits32} {c : Content}
    (a : content h v = some c) (b : content k w = some c) : Same h k v w := by
  have cellOf {h : Heap .bits32} {i : Nat} {c : Content} (a : content h (.object (.heap i)) = some c) :
      ∃ d, h[i]? = some d ∧ d.live = true ∧ isLeaf d.object = true ∧ c = .leaf d.object := by
    simp only [content, Option.bind_eq_bind, Option.bind_eq_some_iff] at a
    obtain ⟨d, at_, s⟩ := a
    split at s
    · next fine => rw [Bool.and_eq_true] at fine; cases s; exact ⟨d, at_, fine.1, fine.2, rfl⟩
    · cases s
  have simple {v : Value .bits32} {h : Heap .bits32} {o} (a : content h v = some (.leaf o)) :
      ∃ i, v = .object (.heap i) := by
    cases v with
    | object r => cases r with
      | heap i => exact ⟨i, rfl⟩
      | tagged => cases a
    | _ => cases a
  cases c with
  | leaf o =>
    obtain ⟨i, rfl⟩ := simple a
    obtain ⟨j, rfl⟩ := simple b
    obtain ⟨c, hc, lc, leaf, ec⟩ := cellOf a
    obtain ⟨d, hd, ld, _, ed⟩ := cellOf b
    have eq : c.object = d.object := (Content.leaf.inj ec).symm.trans (Content.leaf.inj ed)
    refine .heap hc hd lc ld (by rw [eq]) fun n v w e => ?_
    cases o' : c.object <;> rw [o'] at leaf e <;> simp [isLeaf, HeapObject.fields] at leaf e
  | erased | scalar s | tagged n p =>
    all_goals
      cases v with
      | object r => cases r with
        | heap i => obtain ⟨_, _, _, _, no⟩ := cellOf a; cases no
        | tagged => cases w with
          | object r => cases r with
            | heap i => obtain ⟨_, _, _, _, no⟩ := cellOf b; cases no
            | tagged => cases a <;> cases b <;> exact .tagged _ _ _
          | _ => cases a <;> cases b
      | _ => cases w with
          | object r => cases r with
            | heap i => obtain ⟨_, _, _, _, no⟩ := cellOf b; cases no
            | tagged => cases a <;> cases b
          | _ => cases a <;> cases b <;> constructor

/-- At a heap with a hole, the first argument has the contents of the result. -/
structure Reuse (run : List Content → Option Content) (q : Request .bits32) (h : Heap .bits32) (w : Nat)
    (l : Location) (k : Heap .bits32) : Prop where
  hole : Hole h
  first : q.args[0]? = some (.object (.heap l))
  lent : ∃ p, q.params[0]? = some p ∧ p.borrow = true
  asks : ∃ v h', leafMeaning run q h w = .ok v h' w none ∧ content h' v = content h (.object (.heap l)) ∧
    v.loc?.isSome = true
  retained : retains h (.object (.heap l)) = .ok k

open Classical in
/-- The table, but at a heap with a hole the argument itself is returned instead of a copy. -/
noncomputable def sparing (run : List Content → Option Content) : ExternalOracle .bits32 := fun q h w =>
  if p : ∃ x : Location × Heap .bits32, Reuse run q h w x.1 x.2 then
    .ok (.object (.heap p.choose.1)) p.choose.2 w none
  else leafMeaning run q h w

theorem sparing_closed {run q h w} (closed : ¬ Hole h) : sparing run q h w = leafMeaning run q h w :=
  dite_eq_right fun ⟨_, r⟩ => closed r.hole

theorem sparing_reuse {run q h w l k} (r : Reuse run q h w l k) :
    sparing run q h w = .ok (.object (.heap l)) k w none := by
  have p : ∃ x : Location × Heap .bits32, Reuse run q h w x.1 x.2 := ⟨(l, k), r⟩
  have s := p.choose_spec
  unfold sparing
  rw [dite_eq_left p]
  have e := s.first.symm.trans r.first
  simp only [Option.some.injEq, Value.object.injEq, ObjectRef.heap.injEq] at e
  have g := s.retained
  rw [e, r.retained] at g
  cases g
  rw [e]

theorem reuse_renamed {run} {ρ : Renaming} {q : Request .bits32} {args h k w l h'} (heaps : ρ.heap h k)
    (rel : TraceRel ρ.value q.args args) (r : Reuse run q h w l h') :
    ∃ l' k', Reuse run {q with args} k w l' k' ∧ ρ.pairs l l' ∧ ρ.heap h' k' := by
  obtain ⟨lt, e⟩ := Array.getElem?_eq_some_iff.mp r.first
  have one := rel.2 0 lt (rel.1 ▸ lt)
  rw [e] at one
  have : ∃ l', args[0]'(rel.1 ▸ lt) = .object (.heap l') ∧ ρ.pairs l l' := by
    generalize args[0]'(rel.1 ▸ lt) = u at one
    unfold Renaming.value at one
    split at one
    · next i j e => cases e; exact ⟨_, rfl, one⟩
    · next apart => exact (apart _ _ rfl one.symm).elim
  obtain ⟨l', e', pair⟩ := this
  have one' : ρ.value (.object (.heap l) : Value .bits32) (.object (.heap l')) := pair
  rcases renaming_retain heaps one' with ⟨_, _, a, _⟩ | ⟨h'', k', a, b, next⟩
  · rw [r.retained] at a; cases a
  rw [r.retained] at a; cases a
  obtain ⟨v, g, asks, same, loc⟩ := r.asks
  have reply := leaf_equivariant run ρ q args h k w heaps rel
  rw [asks] at reply
  refine ⟨l', k', ⟨hole_renamed heaps r.hole, by rw [Array.getElem?_eq_getElem (rel.1 ▸ lt), e'], r.lent, ?_, b⟩,
    pair, next⟩
  cases c : leafMeaning run {q with args} k w <;> rw [c] at reply <;> try exact reply.elim
  obtain ⟨rfl, rfl, σ, _, _, vs, hs⟩ := reply
  exact ⟨_, _, rfl, by rw [← content_renamed hs vs, same, content_renamed heaps one'], by
    have := (renaming_loc vs).1
    cases x : v.loc? <;> simp_all⟩

theorem sparing_equivariant (run) (ρ : Renaming) (q : Request .bits32) (args h k w)
    (heaps : ρ.heap h k) (rel : TraceRel ρ.value q.args args) :
    ρ.reply h k (sparing run q h w) (sparing run {q with args} k w) := by
  by_cases p : ∃ l h', Reuse run q h w l h'
  · obtain ⟨l, h', r⟩ := p
    obtain ⟨l', k', r', pair, next⟩ := reuse_renamed heaps rel r
    rw [sparing_reuse r, sparing_reuse r']
    exact ⟨rfl, rfl, ρ, fun _ _ => id, fun _ _ => .inl, pair, next⟩
  · have p' : ¬ ∃ l h', Reuse run {q with args} k w l h' := by
      rintro ⟨l, h', r⟩
      obtain ⟨l', k', r', _⟩ := reuse_renamed (args := q.args) (inv_heap heaps) (inv_trace rel) r
      exact p ⟨l', k', r'⟩
    unfold sparing
    rw [dite_eq_right fun ⟨x, r⟩ => p ⟨_, _, r⟩, dite_eq_right fun ⟨x, r⟩ => p' ⟨_, _, r⟩]
    exact leaf_equivariant run ρ q args h k w heaps rel

theorem content_retained {h k : Heap .bits32} {v : Value .bits32} (run : retains h v = .ok k) (u : Value .bits32)
    {c} (e : content h u = some c) : content k u = some c := by
  cases u with
  | object r => cases r with
    | tagged => exact e
    | heap i =>
      simp only [content, Option.bind_eq_bind, Option.bind_eq_some_iff] at e ⊢
      obtain ⟨d, at_, s⟩ := e
      obtain ⟨d', at', lv, ob, _⟩ := retainsPreserveCell run at_
      exact ⟨d', at', by rw [lv, ob]; exact s⟩
  | _ => exact e

/-- What the reply holds, in both cases. -/
theorem sparing_content (run) (q : Request .bits32) (h : Heap .bits32) (w : Nat) :
    (∃ s, leafMeaning run q h w = .refuse s ∧ sparing run q h w = .refuse s) ∨
    ∃ v h' u k c, leafMeaning run q h w = .ok v h' w none ∧ sparing run q h w = .ok u k w none ∧
      content h' v = some c ∧ content k u = some c := by
  rcases leafMeaning_agree run q q.args h h w w rfl rfl with ⟨s, a, _⟩ | ⟨c, fine, a, _⟩
  · refine .inl ⟨s, a, ?_⟩
    unfold sparing
    rw [dite_eq_right, a]
    rintro ⟨x, r⟩
    obtain ⟨_, _, b, _⟩ := r.asks
    rw [a] at b; cases b
  · have built : content (build h c).1 (build h c).2 = some c := by
      cases c with
      | leaf o => simp [build, alloc, content, answerable_isLeaf fine]
      | _ => rfl
    by_cases p : ∃ l h', Reuse run q h w l h'
    · obtain ⟨l, h', r⟩ := p
      obtain ⟨_, _, b, same, _⟩ := r.asks
      rw [a] at b; cases b
      exact .inr ⟨_, _, _, _, c, a, sparing_reuse r, built,
        content_retained r.retained _ (same.symm.trans built)⟩
    · refine .inr ⟨_, _, _, _, c, a, ?_, built, built⟩
      unfold sparing
      rw [dite_eq_right fun ⟨x, r⟩ => p ⟨_, _, r⟩, a]

theorem sparing_pure (run) (q : Request .bits32) (ys h k w z) (rel : TraceRel (Same h k) q.args ys) :
    match sparing run q h w, sparing run { q with args := ys } k z with
    | .ok v h' w' r, .ok u k' z' s => Same h' k' v u ∧ r = s ∧ w' = w ∧ z' = z
    | .refuse a, .refuse b | .panic a, .panic b => a = b
    | _, _ => False := by
  have base := leaf_pure run q ys h k w z rel
  rcases sparing_content run q h w with ⟨s, a, b⟩ | ⟨v, h', u, g, c, a, b, d, e⟩ <;>
  rcases sparing_content run {q with args := ys} k z with ⟨s', a', b'⟩ | ⟨v', h'', u', g', c', a', b', d', e'⟩ <;>
  rw [a, a'] at base <;> rw [b, b']
  · exact base
  · exact base
  · exact base
  · have := content_same base.1
    rw [d, d'] at this
    cases this
    exact ⟨same_of_content e e', rfl, rfl, rfl⟩

theorem sparing_preserves (m : Spec.Module) (run) (rt : Runtime .bits32) (caller : Roots)
    (q : Request .bits32) (o : OpenSlots) (pre : Ownership m rt (requestRoots caller q) o) (v h w r)
    (reply : sparing run q rt.heap rt.world = .ok v h w r) : LeafPost m rt caller q o v h w r := by
  by_cases p : ∃ l h', Reuse run q rt.heap rt.world l h'
  · obtain ⟨l, h', x⟩ := p
    rw [sparing_reuse x] at reply
    cases reply
    obtain ⟨u, g, asks, same, loc⟩ := x.asks
    obtain ⟨lent, mode, cs, c, read, ran, fine, typed, rfl, rfl, _, _⟩ := leafMeaning_ok asks
    have roots := requestRoots_lent caller q.params.toList q.args.toList lent
    have folded : requestRoots caller q = (q.params.toList.zip q.args.toList).foldl
        (fun acc (p, v) => acc.add v p.borrow) caller := by
      unfold requestRoots
      rw [← Array.foldl_toList, Array.toList_zip]
    simp only at roots
    rw [← folded] at roots
    have inArgs : (.object (.heap l) : Value .bits32) ∈ q.args := Array.mem_of_getElem? x.first
    obtain ⟨p, atParam, borrows⟩ := x.lent
    have both : (p, (.object (.heap l) : Value .bits32)) ∈ q.params.toList.zip q.args.toList := by
      refine List.mem_of_getElem? (i := 0) ?_
      rw [List.getElem?_zip_eq_some]
      exact ⟨by simpa using atParam, by simpa using x.first⟩
    exact
      { bounds := fun b => by rw [no_bounds read] at b; cases b
        loan := fun b => by rw [mode] at b; cases b
        typed := by
          cases c <;> simp only [build, alloc, Value.loc?, Option.isSome_none, Bool.false_eq_true] at loc typed
          exact typed
        monotone := Nat.le_of_eq (retains_size x.retained).symm
        privateWorld := fun _ => rfl
        preserved := by
          rw [mode]
          refine ownership_share pre roots.1 roots.2 (fun i pt => ?_) x.retained
          exact .inl (by rw [folded]; exact lent_root _ _ caller both borrows pt)
        frame := fun k _ far => retainFrameCell x.retained fun pt => far (.root inArgs pt)
        immutable := fun k c cell live _ => by
          obtain ⟨d, cell', live', obj, pers, froz⟩ := retainsPreserveCell x.retained cell
          exact ⟨d, cell', live'.trans live, obj, pers, fun f => .inl (froz f)⟩ }
  · unfold sparing at reply
    rw [dite_eq_right fun ⟨x, r⟩ => p ⟨_, _, r⟩] at reply
    exact leaf_preserves m run rt caller q o pre v h w r reply

noncomputable def sparingPrimitives (run : List Content → Option Content) : Primitives where
  meaning := sparing run
  admissible m :=
    ⟨fun rt caller q o _ pre _ v h w r => sparing_preserves m run rt caller q o pre v h w r,
     fun ρ q args h k w => sparing_equivariant run ρ q args h k w⟩
  pure := sparing_pure run

/-- The table of all primitives, with the sparing `Nat.add`. -/
noncomputable def hostile : Primitives :=
  .select (· == `Nat.add) (sparingPrimitives fun args => do (← leafTable `Nat.add) args) tablePrimitives

theorem hostile_closed {q h w} (closed : ¬ Hole h) : hostile.meaning q h w = tablePrimitives.meaning q h w := by
  unfold hostile Primitives.select
  dsimp only
  split
  · next e =>
    have e := eq_of_beq e
    have no : isArrayRead q.name = false := by rw [e]; decide
    have table : tablePrimitives.meaning q h w = leafMeaning (fun args => do (← leafTable q.name) args) q h w := by
      unfold tablePrimitives Primitives.select
      dsimp only
      rw [no]
      rfl
    rw [table, e]
    exact sparing_closed closed
  · rfl

/-- Any target host of the table is a frugal host of `hostile` too, over each heap relation without holes. -/
theorem hostile_hosts {R : HeapRelation} (closed : ∀ {h mem am}, R h mem am → ¬ Hole h) {m : Spec.Module}
    {tgt : TargetOracle} (hosts : Hosts m tablePrimitives R tablePrimitives.meaning tgt)
    (frugal : Frugal m R tablePrimitives.meaning tgt) :
    Hosts m hostile R hostile.meaning tgt ∧ Frugal m R hostile.meaning tgt := by
  refine ⟨⟨hostile.admissible m, fun _ _ _ _ _ => rfl, ?_⟩, ?_⟩
  · intro q h mem am args w a b c rel d
    rw [hostile_closed (closed rel)]
    exact hosts.related q h mem am args w a b c rel d
  · intro q h mem am args w a b c rel d
    simp only [hostile_closed (closed rel)]
    exact frugal q h mem am args w a b c rel d

/-- The certificate of headroom as it was, over maps of live objects only. The table cannot have a small
run here (see below), but `hostile` has one. -/
theorem old_headroom (art : BinaryArtifact) {m : Spec.Module} {tgt : TargetOracle} {entry : Name} {src : SourceInput}
    {init : TargetInit}
    (hosts : Hosts m tablePrimitives (liveBinaryHeapRel art) tablePrimitives.meaning tgt)
    (frugal : Frugal m (liveBinaryHeapRel art) tablePrimitives.meaning tgt)
    (small : SmallRun m hostile.meaning entry src)
    (room : ∃ base : Nat, base + floorBytes < wordModulus ∧
      init.state.mem.heapCursor ≤ base + heapBytes src.rt.heap) :
    (∃ base : Nat, base + floorBytes < wordModulus ∧
      init.state.mem.heapCursor ≤ base + heapBytes src.rt.heap) ∧
    ∃ prims source, Hosts m prims (liveBinaryHeapRel art) source tgt ∧
      Frugal m (liveBinaryHeapRel art) source tgt ∧ SmallRun m source entry src :=
  have ⟨a, b⟩ := hostile_hosts (fun {_ _ _} (rel : liveBinaryHeapRel art _ _ _) hole =>
    hole_unrelated hole ⟨rel.1.choose_spec.1, rel.2⟩) hosts frugal
  ⟨room, _, _, a, b, small⟩

/-! ## The program and the size of its two runs. This part is computed. -/

structure Box where
  n : Nat
  m : Nat
def grow (b : Box) (x y : Nat) : Box := { b with n := x + y }

def input : Heap .bits32 := #[
  {object := .ctor {tag := 0, objectFields := #[.object (.heap 1),.object (.tagged 3 (by decide))], usizeFields := #[], scalarBytes := .empty}},
  {object := .natural (2^40)}, {object := .natural (2^4800000)}]

/-- What `hostile` does at the only call of this run. -/
def spare : ExternalOracle .bits32 := fun q h w =>
  match q.name == `Nat.add, q.args[0]? with
  | true, some x => match retains h x with | .ok k => .ok x k w none | .error _ => .refuse ""
  | _, _ => .refuse ""

def holes (h : Heap .bits32) : Bool :=
  h.any fun c => c.live && c.object.fields.any fun v =>
    match v with | .object (.heap l) => !(h[l]?.any (·.live)) | _ => false

/--
info: accepted
compiles: true
Nat.add is called at a heap with a hole: true
table: input 600149, largest 1200197, floor 1048576
hostile: input 600149, largest 600149, floor 1048576
-/
#guard_msgs in
run_cmd Lean.Elab.Command.liftCoreM do
  let art ← withoutModifyingEnv <| Fir.Compiler.Lcnf.compileEntry ``grow #[]
  let m := Module.ofProgram art.program
  let mut out := match checkTier1Ownership .bits32 m ``grow with | .ok _ => "accepted" | .error e => e
  out := out ++ s!"\ncompiles: {(compileBinary m.program #[``grow]).isOk}"
  let state (src : ExternalOracle .bits32) (n : Nat) := atTime m (stickyRcPolicy .bits32) src
    (Spec.start m ``grow #[.object (.heap 0),.object (.heap 2),.object (.tagged 0 (by decide))] {heap := input}) n
  let hole := (List.range 30).any fun n => match state tablePrimitives.meaning n with
    | .inr ⟨.call `Nat.add _, _, rt⟩ => holes rt.heap
    | _ => false
  out := out ++ s!"\nNat.add is called at a heap with a hole: {hole}"
  for (name, src) in [("table", tablePrimitives.meaning), ("hostile", spare)] do
    let mut top := 0
    for n in List.range 30 do
      if let .inr s := state src n then top := max top (heapBytes s.rt.heap)
    unless state src 30 matches .inl (.terminates ..) do throwError "no end"
    out := out ++ s!"\n{name}: input {heapBytes input}, largest {top}, floor {floorBytes}"
  logInfo out
end Hostile

/-- info: 'Hostile.old_headroom' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Hostile.old_headroom
/-- info: 'Hostile.hole_unrelated' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Hostile.hole_unrelated
