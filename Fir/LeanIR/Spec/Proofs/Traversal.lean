module

public import Fir.LeanIR.Spec.Proofs.Preservation

/-! Safety of recursive reference counting and snapshots. The machine's
heap walk uses the number of allocated cells as a bound. Renumber any
ranking by the count of smaller labels to get a bound below heap size. -/

@[expose] public section
namespace Fir.LeanIR.Spec
variable {a : WordSize} {m : Module} {h k base : Heap a} {o : OpenSlots}
  {r : Shares} {v : Value a} {i : Nat} {c : HeapCell a}

private theorem count_strict {xs : List Nat} {f g : Nat → Bool}
    (le : ∀ j, f j → g j) (diff : ∃ j ∈ xs, f j = false ∧ g j) :
    xs.countP f < xs.countP g := by
  induction xs with
  | nil => simp at diff
  | cons x xs ih =>
    rw [List.countP_cons,List.countP_cons]
    obtain ⟨j,mem,left,right⟩ := diff
    rcases List.mem_cons.mp mem with rfl | mem
    · have : xs.countP f ≤ xs.countP g := List.countP_mono_left fun i _ => le i
      simp only [left,right,↓reduceIte,Bool.false_eq_true]; omega
    · have := ih ⟨j,mem,left,right⟩
      split
      next e => rw [ite_eq_left (le x e)]; omega
      · split <;> omega

theorem Maintained.bounded (ok : Maintained m h o r) :
    ∃ rank, Ordered h o rank ∧ ∀ i, LiveAt h i → rank i < h.size := by
  obtain ⟨f,ord⟩ := ok.forest
  let rank := fun i => (List.range h.size).countP fun j => decide (f j < f i)
  refine ⟨rank,?_,?_⟩
  · intro i c j v l cell lc field paid ptr
    obtain ⟨lt,per⟩ := ord i c j v l cell lc field paid ptr
    refine ⟨?_,per⟩
    have live := ok.account.liveAt (Nat.add_pos_right _ (edge_count cell lc field paid ptr))
    obtain ⟨_,e,_⟩ := live
    apply count_strict
    · exact fun j hj => decide_eq_true (Nat.lt_trans (of_decide_eq_true hj) lt)
    · exact ⟨l,List.mem_range.mpr (Array.getElem?_eq_some_iff.mp e).choose,by simp,decide_eq_true lt⟩
  · intro i live
    obtain ⟨_,cell,_⟩ := live
    have mem := List.mem_range.mpr (Array.getElem?_eq_some_iff.mp cell).choose
    have bound : rank i < (List.range h.size).countP (fun _ => true) :=
      count_strict (fun _ _ => rfl) ⟨i,mem,by simp,rfl⟩
    simpa using bound

/-- All stored object fields use the object ABI, including captures. -/
def ReferenceFields (h : Heap a) : Prop :=
  ∀ (i : Nat) (c : HeapCell a), h[i]? = some c → c.live → ∀ x ∈ c.object.fields.toList, x.matchesType .tobject

theorem live_of {h : Heap a} (e : h[i]? = some c) (lc : c.live) : live h i = .ok c := by
  unfold live; rw [e]; simp [need,bind,Except.bind,ensure,lc]; rfl

private theorem releaseList {depth : Nat} {P : Value a → Prop}
    (one : ∀ {g : Heap a} {t : Shares} {x : Value a}, Account m g o (pay t x) →
      Reserved o t → Subgraph base g → P x → ∃ k, releaseAt depth g x = .ok k)
    {xs : List (Value a)} (paid : Account m h o (give r xs))
    (keep : Reserved o r) (sg : Subgraph base h) (each : ∀ x ∈ xs, P x) :
    ∃ k, xs.foldlM (releaseAt depth) h = .ok k := by
  induction xs generalizing h with
  | nil => exact ⟨h,rfl⟩
  | cons v xs ih =>
    rw [give_cons] at paid
    obtain ⟨k,act⟩ := one paid keep.give sg (each v (by simp))
    obtain ⟨t,rest⟩ := ih (paid.release_at keep.give act)
      (sg.trans (Subgraph.release_at act)) (fun x hx => each x (by simp [hx]))
    refine ⟨t,?_⟩
    rw [List.foldlM_cons,act]; exact rest

private theorem releaseAt_progress {rank : Nat → Nat} {depth : Nat}
    (ord : Ordered base o rank) (refs : ReferenceFields base)
    (paid : Account m h o (pay r v)) (keep : Reserved o r) (sg : Subgraph base h)
    (repr : v.matchesType .tobject)
    (bound : ∀ l, pointsTo v l → rank l < depth) :
    ∃ k, releaseAt depth h v = .ok k := by
  induction depth generalizing v h r with
  | zero =>
    cases v with
    | erased => exact ⟨_,rfl⟩
    | scalar => contradiction
    | object ref =>
      cases ref with
      | tagged => exact ⟨_,rfl⟩
      | heap l => exact False.elim (Nat.not_lt_zero _ (bound l rfl))
  | succ n ih =>
    cases v with
    | erased => exact ⟨_,rfl⟩
    | scalar => contradiction
    | object ref =>
      cases ref with
      | tagged => exact ⟨_,rfl⟩
      | heap l =>
        obtain ⟨c,old,lc⟩ := paid.liveAt (i := l) (by simp [pay,Value.loc?]; omega)
        have rc := (paid.atCell old lc).2
        rw [releaseAt,live_of old lc]
        simp only [bind,Except.bind]
        split
        · exact ⟨_,rfl⟩
        next normal =>
          simp only [Bool.or_eq_true,not_or,Bool.not_eq_true] at normal
          simp [ValidRC,normal.1,normal.2,pay,Value.loc?] at rc
          simp only [ensure,decide_eq_true_eq,rc.1,↓reduceIte]
          split
          · exact ⟨_,rfl⟩
          next last =>
            have ex : c.exclusive := by simp [HeapCell.exclusive,lc,normal.1,normal.2]; omega
            have closed : Closed o l := by
              apply Classical.byContradiction; intro bad; have := keep l bad; omega
            obtain ⟨d,e,ld,eq,_⟩ := sg.back l c old lc
            have sub := sg.trans (Subgraph.set (d := {c with live := false, rc := 0})
              old lc (by simp [normal.1]) (by simp))
            rw [← Array.foldlM_toList]
            refine releaseList (P := fun x => x.matchesType .tobject ∧
              ∀ i, pointsTo x i → rank i < n)
              (fun ok safe same hv => ih ok safe same hv.1 hv.2)
              (paid.detach old ex keep) keep sub ?_
            intro x mem
            rw [eq] at mem
            refine ⟨refs l d e ld x mem,?_⟩
            obtain ⟨j,field⟩ := List.mem_iff_getElem?.mp mem
            simp only [Array.getElem?_toList] at field
            intro i ptr
            exact Nat.lt_of_lt_of_le (ord l d j x i e ld field (closed j) ptr).1
              (Nat.le_of_lt_succ (bound l rfl))

theorem Maintained.release_progress (ok : Maintained m h o (pay r v))
    (keep : Reserved o r) (refs : ReferenceFields h) (repr : v.matchesType .tobject) :
    ∃ k, Spec.release h v = .ok k := by
  obtain ⟨rank,ord,lt⟩ := ok.bounded
  apply releaseAt_progress (depth := h.size) ord refs ok.account keep (.refl _) repr
  intro i ptr
  apply lt
  apply ok.account.liveAt
  unfold pointsTo at ptr
  simp [pay,ptr]
  omega

def noSlots : OpenSlots := fun _ _ => false

theorem map_progress {α β : Type} {xs : List α} {f : α → Exec β}
    (each : ∀ x ∈ xs, ∃ y, f x = .ok y) : ∃ ys, xs.mapM f = .ok ys := by
  induction xs with
  | nil => exact ⟨[],rfl⟩
  | cons x xs ih =>
    obtain ⟨y,hy⟩ := each x (by simp)
    obtain ⟨ys,hys⟩ := ih fun z hz => each z (by simp [hz])
    exact ⟨y::ys,by rw [List.mapM_cons,hy,hys]; rfl⟩

theorem deepLiveAt {rank : Nat → Nat} {depth : Nat}
    (ok : Maintained m h o r) (ord : Ordered h o rank)
    (sealedEdge : ∀ i, 0 < slotCount h o i → Closed o i)
    (safe : ∀ l, pointsTo v l → LiveAt h l ∧ rank l < depth ∧ Closed o l) :
    deepLive depth h v = true := by
  induction depth generalizing v with
  | zero =>
    cases v with
    | object ref =>
      cases ref with
      | heap l => exact False.elim (Nat.not_lt_zero _ (safe l rfl).2.1)
      | tagged => rfl
    | erased | scalar => rfl
  | succ n ih =>
    cases v with
    | erased | scalar => rfl
    | object ref =>
      cases ref with
      | tagged => rfl
      | heap l =>
        obtain ⟨⟨c,cell,lc⟩,lt,cl⟩ := safe l rfl
        have each : c.object.fields.toList.all (deepLive n h) = true := by
          rw [List.all_eq_true]
          intro x mem
          obtain ⟨j,e⟩ := List.mem_iff_getElem?.mp mem
          simp only [Array.getElem?_toList] at e
          apply ih
          intro i ptr
          have edge := edge_count cell lc e (cl j) ptr
          have live := ok.account.liveAt (Nat.add_pos_right _ edge)
          exact ⟨live,Nat.lt_of_lt_of_le (ord l c j x i cell lc e (cl j) ptr).1 (Nat.le_of_lt_succ lt),sealedEdge _ edge⟩
        simp [deepLive,cell,lc,each]

theorem snapshotAt {rank : Nat → Nat} {depth : Nat}
    (ok : Maintained m h o r) (ord : Ordered h o rank)
    (sealedEdge : ∀ i, 0 < slotCount h o i → Closed o i)
    (safe : ∀ l, pointsTo v l → LiveAt h l ∧ rank l < depth ∧ Closed o l) :
    ∃ result, observeAt depth h v = .ok result := by
  induction depth generalizing v with
  | zero =>
    cases v with
    | object ref =>
      cases ref with
      | heap l => exact False.elim (Nat.not_lt_zero _ (safe l rfl).2.1)
      | tagged => exact ⟨_,rfl⟩
    | erased | scalar => exact ⟨_,rfl⟩
  | succ n ih =>
    cases v with
    | erased | scalar => exact ⟨_,rfl⟩
    | object ref =>
      cases ref with
      | tagged => exact ⟨_,rfl⟩
      | heap l =>
        obtain ⟨⟨c,cell,lc⟩,lt,cl⟩ := safe l rfl
        have each (x : Value a) (mem : x ∈ c.object.fields.toList) :
            ∃ y, observeAt n h x = .ok y := by
          obtain ⟨j,e⟩ := List.mem_iff_getElem?.mp mem
          simp only [Array.getElem?_toList] at e
          apply ih
          intro i ptr
          have edge := edge_count cell lc e (cl j) ptr
          have live := ok.account.liveAt (Nat.add_pos_right _ edge)
          exact ⟨live,Nat.lt_of_lt_of_le (ord l c j x i cell lc e (cl j) ptr).1 (Nat.le_of_lt_succ lt),sealedEdge _ edge⟩
        obtain ⟨ys,children⟩ := map_progress each
        rw [observeAt,live_of cell lc]
        simp only [bind,Except.bind]
        cases obj : c.object <;> try exact ⟨_,rfl⟩
        all_goals rw [obj] at children; simp only [HeapObject.fields] at children
        all_goals simp only [children]; exact ⟨_,rfl⟩

theorem Maintained.deepLive (ok : Maintained m h noSlots r)
    (safe : ∀ l, pointsTo v l → LiveAt h l) : deepLive h.size h v = true := by
  obtain ⟨rank,ord,lt⟩ := ok.bounded
  exact deepLiveAt ok ord (fun _ _ _ => rfl) fun l pt => ⟨safe l pt,lt l (safe l pt),fun _ => rfl⟩

theorem Maintained.observe_progress (ok : Maintained m h noSlots r)
    (safe : ∀ l, pointsTo v l → LiveAt h l) : ∃ y, observe h v = .ok y := by
  obtain ⟨rank,ord,lt⟩ := ok.bounded
  exact snapshotAt (depth := h.size) ok ord (fun _ _ _ => rfl) fun l pt => ⟨safe l pt,lt l (safe l pt),fun _ => rfl⟩

end Fir.LeanIR.Spec
