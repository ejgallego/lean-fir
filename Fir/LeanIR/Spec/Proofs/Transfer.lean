module

public import Fir.LeanIR.Spec.Proofs.Accounting
import Fir.LeanIR.CoreBodies

@[expose] public section
namespace Fir.LeanIR.Spec
open Lean
variable {a : WordSize} {m : Module} {h k : Heap a} {o p : OpenSlots}
  {r s : Shares} {i l : Nat} {c d : HeapCell a}

theorem need_ok {α : Type} {x : Option α} {v : α} (ok : need x = .ok v) : x = some v := by
  cases x <;> simp_all [need]

theorem ensure_ok {b : Bool} {g : Guard} {u : Unit}
    (ok : ensure g b = .ok u) : b := by
  simp [ensure] at ok; exact ok

theorem Account.delete (ok : Account m h o (pay r (.object (.heap i) : Value a)))
    (old : h[i]? = some c) (ex : c.exclusive)
    (opened : ∀ j < c.object.fields.size, o i j) :
    Account m (h.setIfInBounds i {c with live := false, rc := 0})
      (fun x j => if x == i then false else o x j) r := by
  have empty (l : Nat) : outgoing o i l (some c) = 0 := by
    simp only [outgoing]; split
    · rw [List.countP_eq_zero]
      intro j hj; simp [opened j (List.mem_range.mp hj)]
    · rfl
  simp [HeapCell.exclusive] at ex
  obtain ⟨⟨⟨lc,hp⟩,hf⟩,one⟩ := ex
  have rc := (ok.atCell old lc).2
  simp [ValidRC,hp,hf,one,pay,Value.loc?] at rc
  let p : OpenSlots := fun x j => if x == i then false else o x j
  have same : ∀ j, i ≠ j → p j = o j := by intro j ne; simp [p,Ne.symm ne]
  apply ok.replace old same
  · intro l ne; rw [empty]; simp [pay,Value.loc?,ne,outgoing]
  · have eq := slot_replace (l := i) old {c with live := false, rc := 0} same
    rw [empty] at eq
    simp [outgoing] at eq
    simp [Paid,eq]; omega

/-- A constructor update must be layout-correct, and must move exactly
the shares of this row between the environment and its closed slots.
No condition on the global counts of any target location is assumed. -/
structure RowChange (m : Module) (i : Nat) (c d : HeapCell a)
    (o p : OpenSlots) (r s : Shares) : Prop where
  localOnly : ∀ j, i ≠ j → p j = o j
  layout : ObjectWF m d.object
  transfer : ∀ l, s l + outgoing p i l (some d) = r l + outgoing o i l (some c)

theorem Account.row (ok : Account m h o r) (old : h[i]? = some c) (lc : c.live)
    (chg : RowChange m i c {c with object := d.object} o p r s) :
    Account m (h.setIfInBounds i {c with object := d.object}) p s := by
  apply ok.replace old chg.localOnly (fun l _ => chg.transfer l)
  have eq := slot_replace (l := i) old {c with object := d.object} chg.localOnly
  have := chg.transfer i
  rw [show s i + slotCount (h.setIfInBounds i {c with object := d.object}) p i =
    r i + slotCount h o i by omega]
  simp only [Paid,lc,↓reduceIte]
  exact ⟨chg.layout,(ok.atCell old lc).2⟩

/-- The self-store is paid by returning the local share. The concrete
heap is unchanged, so this also covers EmitC's omitted oset. -/
theorem outgoing_close {j : Nat} {v : Value a} (hc : c.live)
    (op : o i j) (field : c.object.fields[j]? = some v) :
    outgoing (o.close i j) i l (some c) =
      outgoing o i l (some c) + if v.loc? = some l then 1 else 0 := by
  have lt := (Array.getElem?_eq_some_iff.mp field).choose
  simp only [outgoing,hc,↓reduceIte]
  generalize c.object.fields.size = n at lt ⊢
  induction n with
  | zero => omega
  | succ n ih =>
    rw [List.range_succ,List.countP_append,List.countP_append]
    by_cases e : j = n
    · subst j
      have eq (k : Nat) (hk : k ∈ List.range n) : o.close i n i k = o i k := by
        simp [OpenSlots.close,Nat.ne_of_lt (List.mem_range.mp hk)]
      simp only [List.countP_cons,List.countP_nil, Nat.zero_add,op, Bool.not_true,
        Bool.false_and,Bool.false_eq_true,↓reduceIte, Nat.add_zero,field,Option.bind_some]
      have ee : o.close i n i n = false := by simp [OpenSlots.close]
      rw [ee]; simp only [Bool.not_false,Bool.true_and,beq_iff_eq]
      congr 1
      apply List.countP_congr
      intro k hk; rw [eq k hk]
    · have eq : o.close i j i n = o i n := by simp [OpenSlots.close,Ne.symm e]
      rw [ih (by omega)]
      simp only [List.countP_cons,List.countP_nil,eq]; omega

theorem RowChange.store {j : Nat} {v : Value a} (lc : c.live)
    (op : o i j) (field : d.object.fields[j]? = some v)
    (layout : ObjectWF m d.object)
    (size : d.object.fields.size = c.object.fields.size)
    (others : ∀ b, b ≠ j → d.object.fields[b]? = c.object.fields[b]?) :
    RowChange m i c {c with object := d.object} o (o.close i j) (pay r v) r := by
  refine ⟨fun k ne => by funext b; simp [OpenSlots.close,Ne.symm ne],layout,?_⟩
  intro l
  let next := {c with object := d.object}
  have eq : outgoing o i l (some next) = outgoing o i l (some c) := by
    simp only [outgoing,next,lc,↓reduceIte,size]
    apply List.countP_congr
    intro b _
    by_cases e : b = j
    · simp [e,op]
    rw [others b e]
  rw [outgoing_close (c := next) lc op field,eq]
  unfold pay; omega

theorem Account.retainedCaptures {fixed : Array (Value a)} {v : Value a}
    (ok : Account m h o (pay r v)) (keep : Reserved o r)
    (run : (do
      let h' ← fixed.foldlM (fun h x => retains h x) h
      release h' v) = .ok k) : Account m k o (give r fixed.toList) := by
  obtain ⟨_,e,rest⟩ := bind_ok run
  rw [← Array.foldlM_toList] at e
  have acc := ok.retainMany e
  rw [show give (pay r v) fixed.toList = pay (give r fixed.toList) v by
    funext j; simp [give,pay]; omega] at acc
  exact acc.release_run keep.give rest

/-- There are only two destinations for all the captured and supplied
shares. On saturation, extra arguments go to the pending apply frame. -/
def applicationShares (r : Shares) (frames : List (Frame a)) (st : State a) : Shares :=
  match st.control with
  | .ret v _ => pay r v
  | .call _ xs =>
    let extra := if st.frames.length > frames.length then
      match st.frames with | .apply ys :: _ => ys.toList | _ => []
      else []
    give r (xs.toList ++ extra)
  | _ => r

theorem ResetPair.fromPolicy (policy : ExclusivityPolicy a) (old : h[i]? = some c) :
    ResetPair.valid h ⟨i, if policy.choose c then .object (.heap i) else .erased,
      .scalar (.uint8 (if policy.choose c then 0 else 1))⟩ := by
  by_cases e : policy.choose c
  · exact .inl ⟨by simp [e],by simp [e],c,old,policy.sound _ e⟩
  · exact .inr ⟨by simp [e],by simp [e]⟩

theorem ResetPair.afterWrite {pair : ResetPair a} (ok : pair.valid h)
    (old : h[i]? = some c) (obj : HeapObject a) :
    pair.valid (h.setIfInBounds i {c with object := obj}) := by
  rcases ok with ⟨a,b,d,e,ex⟩ | ok
  · refine .inl ⟨a,b,?_⟩
    rw [Array.getElem?_setIfInBounds]
    by_cases eq : i = pair.original
    · subst i; rw [ite_eq_left rfl,ite_eq_left (Array.getElem?_eq_some_iff.mp old).choose]
      have : c = d := Option.some.inj (old.symm.trans e)
      subst d
      exact ⟨_,rfl,ex⟩
    · rw [ite_eq_right eq]; exact ⟨_,e,ex⟩
  · exact .inr ok

/-- The expanded reset join binds token and flag together. The erased
token on the slow branch remains valid even after original is freed. -/
theorem ResetPair.bindJoin {pair : ResetPair a} (ok : pair.valid h)
    (base : Env a) (x b : Param)
    (tokenTy : ImpureType.ofExpr? x.type = some .tobject)
    (flagTy : ImpureType.ofExpr? b.type = some (.scalar .uint8)) :
    bindParams base #[x,b] #[pair.token,pair.shared] =
      .ok ((b.fvarId,pair.shared) :: (x.fvarId,pair.token) :: base) := by
  simp [bindParams,ensure,tokenTy,flagTy,CoreBodies.stream_pair_first,
    CoreBodies.stream_pair_second]
  rcases ok with ⟨v,t,_⟩ | ⟨v,t⟩ <;> rw [v,t] <;> rfl

/-- An actual successful constructor update also preserves any outstanding
reset pair, even when its token denotes the updated location. -/
theorem ResetPair.modifyCtor {pair : ResetPair a} (ok : pair.valid h)
    {v : Value a} {f : Constructor a → Exec (Constructor a)}
    (run : Spec.modifyCtor h v f = .ok k) : pair.valid k := by
  unfold Spec.modifyCtor at run
  obtain ⟨_,_,run⟩ := bind_ok run
  obtain ⟨_,cell,run⟩ := bind_ok run
  obtain ⟨_,_,run⟩ := bind_ok run
  split at run
  · obtain ⟨_,_,run⟩ := bind_ok run
    cases run; exact ResetPair.afterWrite ok (live_ok cell).1 _
  · contradiction

end Fir.LeanIR.Spec
