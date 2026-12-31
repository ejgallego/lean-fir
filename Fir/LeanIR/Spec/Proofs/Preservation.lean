module

public import Fir.LeanIR.Spec.Proofs.Forest

/-! Local ownership rules for the executable machine. Shares are counted
with multiplicity. The owner of a mutable slot may transfer its share, but
new edges must descend in a ranking of the graph that survives the write. -/

@[expose] public section
namespace Fir.LeanIR.Spec

variable {a : WordSize} {m : Module} {h k : Heap a} {o p : OpenSlots}
  {r s : Shares} {i l : Nat} {c d : HeapCell a} {rt : Runtime a}

theorem Globals.move {out : Runtime a} (gl : Globals rt)
    (names : out.globals = rt.globals)
    (keep : ∀ i, Permanent rt.heap i → Permanent out.heap i) : Globals out := by
  intro entry mem l ptr
  rw [names] at mem
  exact keep _ (gl _ mem _ ptr)

theorem Permanent.push {cell : HeapCell a} (old : Permanent h i) :
    Permanent (h.push cell) i := by
  obtain ⟨c,e,lc,per⟩ := old
  have ne := Nat.ne_of_lt (Array.getElem?_eq_some_iff.mp e).choose
  exact ⟨c,by rw [Array.getElem?_push,ite_eq_right ne,e],lc,per⟩

theorem Permanent.setOther {cell : HeapCell a} (old : Permanent h l)
    (e : h[i]? = some c) (ex : c.exclusive) : Permanent (h.setIfInBounds i cell) l := by
  obtain ⟨d,ed,ld,pd⟩ := old
  have ne : i ≠ l := by
    rintro rfl
    rw [e] at ed
    cases ed
    simp [HeapCell.exclusive,pd] at ex
  exact ⟨d,by simp [ne,ed],ld,pd⟩

/-- The part of heap ownership independent of the current liveness map. -/
structure Maintained (m : Module) (h : Heap a) (o : OpenSlots) (r : Shares) : Prop where
  account : Account m h o r
  forest : Forest h o

theorem Ownership.maintained {roots : Roots} (wf : Ownership m rt roots o) :
    Maintained m rt.heap o roots.shares := ⟨wf.account,wf.forest⟩

theorem Maintained.ownership {roots : Roots} (ok : Maintained m rt.heap o roots.shares)
    (perm : Permissions rt.heap o roots) (gl : Globals rt) : Ownership m rt roots o :=
  ok.account.ownership ok.forest perm gl

theorem Maintained.alloc {obj : HeapObject a} (ok : Maintained m h o (give r obj.fields.toList))
    (wf : ObjectWF m obj) (fresh : Closed o h.size) :
    Maintained m (h.push {object := obj}) o (pay r (.object (.heap h.size) : Value a)) := by
  refine ⟨ok.account.alloc wf fresh,?_⟩
  obtain ⟨rank,edges⟩ := ok.forest
  let bound := ((List.range h.size).map rank).max?.getD 0
  let rank' := fun j => if j = h.size then bound+1 else rank j
  have prior (j) (hj : LiveAt h j) : rank' j = rank j ∧ rank j ≤ bound := by
    obtain ⟨cell,e,_⟩ := hj
    have lt := (Array.getElem?_eq_some_iff.mp e).choose
    exact ⟨ite_eq_right (Nat.ne_of_lt lt),
      List.le_max?_getD_of_mem (List.mem_map_of_mem (List.mem_range.mpr lt))⟩
  refine ⟨rank', fun i c j v l e lc ev cl ptr => ?_⟩
  rw [Array.getElem?_push] at e
  split at e
  next eq =>
    cases e
    have mem : v ∈ obj.fields.toList := List.mem_iff_getElem?.mpr ⟨j,by simpa using ev⟩
    have pos : 0 < hits obj.fields.toList l :=
      List.countP_pos_iff.mpr ⟨v,mem,beq_iff_eq.mpr ptr⟩
    have hl := prior l (ok.account.liveAt (Nat.add_pos_left (Nat.add_pos_right (r l) pos) _))
    rw [hl.1,eq]
    exact ⟨by simp [rank']; omega,by simp⟩
  next ne =>
    have hl := prior l (ok.account.liveAt (Nat.add_pos_right _ (edge_count e lc ev cl ptr)))
    rw [hl.1,show rank' i = rank i from ite_eq_right ne]
    obtain ⟨lt,per⟩ := edges i c j v l e lc ev cl ptr
    refine ⟨lt,fun pc => ?_⟩
    obtain ⟨d,ed,ld,pd⟩ := per pc
    have n := Nat.ne_of_lt (Array.getElem?_eq_some_iff.mp ed).choose
    exact ⟨d,by rw [Array.getElem?_push,ite_eq_right n,ed],ld,pd⟩

theorem Maintained.retain {v : Value a} {n check}
    (ok : Maintained m h o r) (run : retains h v n check = .ok k) :
    Maintained m k o (pay r v n) :=
  ⟨ok.account.retain_run run,(Subgraph.retain_run run).forest ok.forest⟩

theorem Maintained.release {v : Value a} {check known}
    (ok : Maintained m h o (pay r v)) (keep : Reserved o r)
    (run : Spec.release h v check known = .ok k) : Maintained m k o r :=
  ⟨ok.account.release_run keep run,(Subgraph.release_run run).forest ok.forest⟩

theorem Maintained.persist {v : Value a} {n : Nat}
    (ok : Maintained m h o r) (run : persistAt n h v = .ok k) :
    Maintained m k o r ∧ ∀ l, pointsTo v l → Permanent k l :=
  ⟨⟨ok.account.persist_at run,(Marked.persist_at run).1.forest ok.forest⟩,
    (Marked.persist_at run).2⟩

theorem Maintained.delete (ok : Maintained m h o (pay r (.object (.heap i) : Value a)))
    (old : h[i]? = some c) (ex : c.exclusive)
    (opened : ∀ j < c.object.fields.size, o i j) :
    Maintained m (h.setIfInBounds i {c with live := false, rc := 0})
      (fun x j => if x == i then false else o x j) r := by
  refine ⟨ok.account.delete old ex opened,?_⟩
  simp [HeapCell.exclusive] at ex
  have sg := Subgraph.set (d := {c with live := false, rc := 0})
    old ex.1.1.1 (by simp [ex.1.1.2]) (by simp)
  obtain ⟨rank,edges⟩ := sg.forest ok.forest
  refine ⟨rank,fun x b j v l e lc ev cl ptr => edges x b j v l e lc ev ?_ ptr⟩
  by_cases eq : x = i
  · subst x; simp [(Array.getElem?_eq_some_iff.mp old).choose] at e; cases e; contradiction
  simpa [eq] using cl

/-- Only newly installed (or re-closed) pointers need an extra rank check.
A scalar-only update reuses any ranking of the original heap. -/
def Attaches (h : Heap a) (o p : OpenSlots) (i : Nat) (obj : HeapObject a) : Prop :=
  ∃ rank, Ordered h o rank ∧ ∀ j v l, obj.fields[j]? = some v → p i j = false →
    pointsTo v l → rank l < rank i

theorem Maintained.row {obj : HeapObject a}
    (ok : Maintained m h o r) (old : h[i]? = some c) (ex : c.exclusive)
    (chg : RowChange m i c {c with object := obj} o p r s) (links : Attaches h o p i obj) :
    Maintained m (h.setIfInBounds i {c with object := obj}) p s := by
  simp [HeapCell.exclusive] at ex
  refine ⟨ok.account.row (d := {c with object := obj}) old ex.1.1.1 chg,?_⟩
  obtain ⟨rank,edges,link⟩ := links
  refine ⟨rank,fun x b j v l e lc ev cl ptr => ?_⟩
  by_cases eq : i = x
  · subst x
    simp [(Array.getElem?_eq_some_iff.mp old).choose] at e
    cases e
    exact ⟨link j v l ev cl ptr,by simp [ex.1.1.2]⟩
  simp [eq] at e
  rw [chg.localOnly x eq] at cl
  obtain ⟨lt,per⟩ := edges x b j v l e lc ev cl ptr
  refine ⟨lt,fun pb => ?_⟩
  obtain ⟨d,ed,ld,pd⟩ := per pb
  by_cases same : i = l
  · subst l; rw [old] at ed; cases ed; simp [ex.1.1.2] at pd
  exact ⟨d,by simp [same,ed],ld,pd⟩

theorem Maintained.modifyCtor {v : Value a} {f : Constructor a → Exec (Constructor a)}
    (ok : Maintained m h o r) (run : Spec.modifyCtor h v f = .ok k)
    (legal : ∀ i c x y, v.loc? = some i → h[i]? = some c → c.exclusive →
      c.object = .ctor x → f x = .ok y →
      RowChange m i c {c with object := .ctor y} o p r s ∧ Attaches h o p i (.ctor y)) :
    Maintained m k p s ∧ (∀ i, Permanent h i → Permanent k i) := by
  unfold Spec.modifyCtor at run
  obtain ⟨i,hi,run⟩ := bind_ok run
  obtain ⟨c,hc,run⟩ := bind_ok run
  obtain ⟨_,ex,run⟩ := bind_ok run
  obtain ⟨old,_⟩ := live_ok hc
  split at run
  next x e =>
    obtain ⟨y,hy,run⟩ := bind_ok run
    cases run
    obtain ⟨chg,links⟩ := legal i c x y (need_ok hi) old (ensure_ok ex) e hy
    exact ⟨ok.row old (ensure_ok ex) chg links,fun _ per => per.setOther old (ensure_ok ex)⟩
  · contradiction

theorem Maintained.handBack {j : Nat} {v : Value a} (ok : Maintained m h o (pay r v))
    (old : h[i]? = some c) (ex : c.exclusive) (op : o i j)
    (field : c.object.fields[j]? = some v) (links : Attaches h o (o.close i j) i c.object) :
    Maintained m h (o.close i j) r := by
  have lc : c.live := by simp [HeapCell.exclusive] at ex; exact ex.1.1.1
  have chg := RowChange.store (d := c) (r := r) lc op field
    (ok.account.atCell old lc).1 rfl (fun _ _ => rfl)
  have eq : h.setIfInBounds i c = h := by
    apply Array.ext_getElem?
    intro k; rw [Array.getElem?_setIfInBounds]
    split
    next he => subst k; rw [old,ite_eq_left (Array.getElem?_eq_some_iff.mp old).choose]
    · rfl
  have paid : Maintained m (h.setIfInBounds i c) (o.close i j) r := ok.row old ex chg links
  rwa [eq] at paid

theorem Maintained.applyClosure {st next : State a} {fn : Value a} {xs : Array (Value a)}
    (ok : Maintained m st.rt.heap o (pay (give r xs.toList) fn))
    (gl : Globals st.rt) (keep : Reserved o r)
    (run : Spec.applyClosure m st fn xs = .ok next) :
    Maintained m next.rt.heap o (applicationShares r st.frames next) ∧ Globals next.rt := by
  unfold Spec.applyClosure at run
  obtain ⟨i,hi,run⟩ := bind_ok run
  obtain ⟨c,hc,run⟩ := bind_ok run
  obtain ⟨old,lc⟩ := live_ok hc
  split at run
  next f arity fixed obj =>
    obtain ⟨d,hd,run⟩ := bind_ok run
    obtain ⟨_,guarded,run⟩ := bind_ok run
    have sig := ensure_ok guarded
    simp only [Bool.and_eq_true,beq_iff_eq,decide_eq_true_eq] at sig
    obtain ⟨⟨⟨⟨_,metaOK⟩,abi⟩,arityEq⟩,_⟩ := sig
    let all := fixed ++ xs
    obtain ⟨env,bound,run⟩ := bind_ok run
    have pull {α β γ : Type} (b : Prop) [Decidable b] (x : Exec α) (y : Exec β)
        (z : β → Exec α) (j : α → Exec γ) :
        (if b then x >>= j else y >>= fun v => z v >>= j) =
        ((if b then x else y >>= z) >>= j) := by split <;> simp [bind_assoc]
    dsimp only at run
    rw [pull] at run
    obtain ⟨h,consume,run⟩ := bind_ok run
    have both : Maintained m h o (give r all.toList) ∧ Subgraph st.rt.heap h := by
      rw [show all.toList = fixed.toList ++ xs.toList from Array.toList_append,give_append]
      split at consume
      next ex =>
        cases consume
        have ptr := need_ok hi
        cases fn with
        | erased | scalar => contradiction
        | object ref =>
          cases ref with
          | tagged => contradiction
          | heap l =>
            simp [Value.loc?] at ptr
            subst l
            have a := ok.account.detach old ex keep.give
            rw [show c.object.fields = fixed by rw [obj]; rfl] at a
            have sg := Subgraph.set (d := {c with live := false, rc := 0}) old lc
              (by simp [HeapCell.exclusive] at ex; simp [ex.1.1.2]) (by simp)
            exact ⟨⟨a,sg.forest ok.forest⟩,sg⟩
      · have paid := ok.account.retainedCaptures keep.give consume
        obtain ⟨k,inc,dec⟩ := bind_ok consume
        have sg : Subgraph st.rt.heap k := fold_ok (P := Subgraph st.rt.heap)
          (fun _ _ _ prev act => prev.trans (Subgraph.retain_run act)) (.refl _) inc
        have sub := sg.trans (Subgraph.release_run dec)
        exact ⟨⟨paid,sub.forest ok.forest⟩,sub⟩
    obtain ⟨after,sub⟩ := both
    split at run
    next under =>
      cases run
      refine ⟨?_,gl.move rfl (fun i old => (sub.perm i old).push)⟩
      apply Maintained.alloc (obj := .closure f arity all) after
      · refine ⟨d,need_ok hd,abi,metaOK,arityEq.symm,under,env,?_⟩
        rw [Array.extract_of_size_lt under, Array.extract_size] at bound
        exact bound
      · refine Classical.byContradiction fun bad => ?_
        obtain ⟨_,e,_⟩ := after.account.liveAt (i := h.size)
          (Nat.add_pos_left (keep.give (xs := all.toList) _ bad) _)
        simp at e
    next full =>
      cases run
      refine ⟨?_,gl.move rfl sub.perm⟩
      simp only [applicationShares]
      split
      next over =>
        simp only [List.length_cons,Nat.lt_add_one_iff,Nat.le_refl,↓reduceIte]
        rw [← Array.toList_append, Array.extract_append_extract, Nat.zero_min,
          Nat.max_eq_right (Nat.le_of_lt over),Array.extract_size]
        exact after
      next notOver =>
        have eq : (fixed ++ xs).size = arity := by omega
        simp only [Nat.lt_irrefl,↓reduceIte,List.append_nil]
        rw [← eq,Array.extract_size]
        exact after
  · contradiction
end Fir.LeanIR.Spec
