module

public import Fir.LeanIR.Spec.HeapWF

/-! Ownership bookkeeping independent of syntax. During recursive destruction
the outstanding children temporarily become roots. Counts include all closed
slots, even those of a persistent or frozen parent. A missing or dead location
must have no incoming shares. -/

@[expose] public section
namespace Fir.LeanIR.Spec

abbrev Shares := Location → Nat
variable {a : WordSize} {m : Module} {h k : Heap a} {o p : OpenSlots}
  {r s : Shares} {i l : Nat} {c d : HeapCell a}

def Roots.shares (roots : Roots) : Shares := fun l => roots.owned.count l

def hits (xs : List (Value a)) (l : Location) : Nat :=
  xs.countP (fun v => v.loc? == some l)

def give (r : Shares) (xs : List (Value a)) : Shares := fun l => r l + hits xs l

def pay (r : Shares) (v : Value a) (n := 1) : Shares :=
  fun l => r l + if v.loc? = some l then n else 0

@[simp] theorem give_nil : give r ([] : List (Value a)) = r := by
  funext l; simp [give,hits]

theorem give_cons (v : Value a) (xs : List (Value a)) :
    give r (v::xs) = pay (give r xs) v := by
  funext l; simp [give,hits,pay,List.countP_cons,Nat.add_assoc]

theorem give_append (xs ys : List (Value a)) : give r (xs ++ ys) = give (give r ys) xs := by
  funext l; simp [give,hits,List.countP_append]; omega

theorem outgoing_closed (hc : c.live) (cl : Closed o i) :
    outgoing o i l (some c) = hits c.object.fields.toList l := by
  simp only [outgoing,hc,↓reduceIte,cl _, Bool.not_false, Bool.true_and,hits]
  generalize c.object.fields = xs
  rcases xs with ⟨xs⟩
  simp only [List.size_toArray, List.getElem?_toArray]
  induction xs with
  | nil => simp
  | cons v xs ih =>
    simp only [List.length_cons,List.range_succ_eq_map,List.countP_cons,List.countP_map,
      Function.comp_def,List.getElem?_cons_succ,List.getElem?_cons_zero,Option.bind_some,ih]

theorem sum_replace {f g : Nat → Nat} {n : Nat} (lt : i < n)
    (same : ∀ j, i ≠ j → f j = g j) :
    ((List.range n).map f).sum + g i = ((List.range n).map g).sum + f i := by
  induction n with
  | zero => omega
  | succ n ih =>
    rw [List.range_succ,List.map_append,List.map_append,List.sum_append,List.sum_append]
    simp only [List.map_cons,List.map_nil,List.sum_cons,List.sum_nil,Nat.add_zero]
    by_cases e : i = n
    · subst i
      have : (List.range n).map f = (List.range n).map g :=
        List.map_congr_left fun j hj => same j (Nat.ne_of_gt (List.mem_range.mp hj))
      rw [this]; omega
    · have := ih (by omega)
      rw [same _ e]; omega

theorem slot_replace (old : h[i]? = some c) (d : HeapCell a)
    (same : ∀ j, i ≠ j → p j = o j) :
    slotCount (h.setIfInBounds i d) p l + outgoing o i l (some c) =
      slotCount h o l + outgoing p i l (some d) := by
  have lt := (Array.getElem?_eq_some_iff.mp old).choose
  unfold slotCount
  rw [Array.size_setIfInBounds]
  have eq := sum_replace (f := fun j => outgoing p j l (h.setIfInBounds i d)[j]?)
    (g := fun j => outgoing o j l h[j]?) lt (by
      intro j ne
      simp only [Array.getElem?_setIfInBounds,ne,↓reduceIte]
      unfold outgoing
      rw [same j ne])
  simpa only [Array.getElem?_setIfInBounds,old,lt,↓reduceIte] using eq

def ValidRC (c : HeapCell a) (n : Nat) : Prop :=
  (c.persistent = true ∧ c.frozen = false ∧ c.rc = 0) ∨
  (c.persistent = false ∧ c.frozen = true ∧ c.rc = maxExactRC + 1) ∨
  (c.persistent = false ∧ c.frozen = false ∧ 0 < c.rc ∧ c.rc ≤ maxExactRC ∧ c.rc = n)

def Paid (m : Module) (cell : Option (HeapCell a)) (n : Nat) : Prop :=
  match cell with
  | none => n = 0
  | some c => if c.live then ObjectWF m c.object ∧ ValidRC c n else n = 0

def Account (m : Module) (h : Heap a) (o : OpenSlots) (r : Shares) : Prop :=
  ∀ l, Paid m h[l]? (r l + slotCount h o l)

theorem Account.liveAt (ok : Account m h o r) (pos : 0 < r i + slotCount h o i) :
    LiveAt h i := by
  have hi := ok i
  cases e : h[i]? with
  | none => simp [e,Paid] at hi; omega
  | some c =>
    refine ⟨c,e,?_⟩
    by_cases hc : c.live
    · exact hc
    · simp [e,Paid,hc] at hi; omega

theorem Account.atCell (ok : Account m h o r) (old : h[i]? = some c) (hc : c.live) :
    ObjectWF m c.object ∧ ValidRC c (r i + slotCount h o i) := by
  simpa [Paid,old,hc] using ok i

theorem Ownership.account {rt : Runtime a} {roots : Roots} (wf : Ownership m rt roots o) :
    Account m rt.heap o roots.shares := by
  intro l
  by_cases lv : LiveAt rt.heap l
  · obtain ⟨c,eq,hc⟩ := lv
    simpa [Paid,eq,hc,ValidRC,Roots.shares] using wf.coherent l c eq hc
  have hr : roots.shares l = 0 := Nat.eq_zero_of_not_pos fun h =>
    lv (wf.rootsLive l (List.mem_append_left _ (List.count_pos_iff.mp h)))
  have outgoingZero (i : Nat) : outgoing o i l rt.heap[i]? = 0 := by
    unfold outgoing
    split
    · rfl
    next c e =>
      split
      next hc =>
        rw [List.countP_eq_zero]
        intro j _ hj
        simp only [Bool.and_eq_true,Bool.not_eq_true',beq_iff_eq] at hj
        obtain ⟨cl,hh⟩ := hj
        cases ev : c.object.fields[j]? with
        | none => simp [ev] at hh
        | some v =>
          obtain ⟨_,graph⟩ := wf.graph
          obtain ⟨d,hd,live,_⟩ := graph i c j v l e hc ev cl (by simpa [ev,pointsTo] using hh)
          exact lv ⟨d,hd,live⟩
      · rfl
  have hs : slotCount rt.heap o l = 0 := by
    simp only [slotCount,outgoingZero]
    generalize List.range _ = xs
    induction xs <;> simp_all
  rw [hr,hs,Nat.zero_add]
  cases e : rt.heap[l]? with
  | none => rfl
  | some c =>
    have hc : ¬ c.live := fun live => lv ⟨c,e,live⟩
    simp [Paid,hc]

/-- A single row changes. The flow side condition charges only that row's
outgoing references. No information about the rest of the heap is needed. -/
theorem Account.replace (ok : Account m h o r) (old : h[i]? = some c)
    (same : ∀ j, i ≠ j → p j = o j)
    (flow : ∀ l, i ≠ l → s l + outgoing p i l (some d) = r l + outgoing o i l (some c))
    (here : Paid m (some d) (s i + slotCount (h.setIfInBounds i d) p i)) :
    Account m (h.setIfInBounds i d) p s := by
  intro l
  have lt := (Array.getElem?_eq_some_iff.mp old).choose
  rw [Array.getElem?_setIfInBounds]
  by_cases e : i = l
  · subst l; simpa [lt] using here
  rw [ite_eq_right e]
  have eq := slot_replace (l := l) old d same
  have := flow l e
  rw [show s l + slotCount (h.setIfInBounds i d) p l = r l + slotCount h o l by omega]
  exact ok l

theorem Account.header (ok : Account m h o r) (old : h[i]? = some c) (hc : c.live)
    (hd : d.live) (obj : d.object = c.object)
    (same : ∀ l, i ≠ l → s l = r l)
    (here : ValidRC d (s i + slotCount h o i)) :
    Account m (h.setIfInBounds i d) o s := by
  have eq (l : Nat) : outgoing o i l (some d) = outgoing o i l (some c) := by
    simp [outgoing,hd,hc,obj]
  apply ok.replace old (fun _ _ => rfl) (fun l ne => by rw [same l ne,eq])
  have hh := slot_replace (l := i) (p := o) old d (fun _ _ => rfl)
  rw [eq] at hh
  simp only [Paid,hd,↓reduceIte,obj,Nat.add_right_cancel hh]
  exact ⟨(ok.atCell old hc).1,here⟩

theorem Account.retain (ok : Account m h o r) (old : h[i]? = some c) (hc : c.live) (n : Nat) :
    Account m (h.setIfInBounds i (c.retain n)) o (pay r (.object (.heap i) : Value a) n) := by
  obtain ⟨_,rc⟩ := ok.atCell old hc
  unfold HeapCell.retain
  simp only [hc,Bool.not_true,Bool.false_or]
  split
  next perm =>
    apply ok.header old hc hc rfl (by intro l ne; simp [pay,Value.loc?,ne])
    unfold ValidRC at *
    rcases rc with a | b | c
    · exact .inl a
    · exact .inr (.inl b)
    · simp [c.1,c.2.1] at perm
  next hp =>
    simp only [Bool.or_eq_true,not_or,Bool.not_eq_true] at hp
    split
    · apply ok.header (d := { c with live := true, frozen := true, rc := maxExactRC + 1 }) old hc rfl rfl (by intro l ne; simp [pay,Value.loc?,ne])
      exact .inr (.inl ⟨hp.2,rfl,rfl⟩)
    next le =>
      apply ok.header (d := { c with live := true, rc := c.rc + n }) old hc rfl rfl (by intro l ne; simp [pay,Value.loc?,ne])
      simp [ValidRC,hp.1,hp.2,pay,Value.loc?] at rc ⊢
      omega

theorem Account.retain_run {v : Value a} {n : Nat} {check : Bool} (ok : Account m h o r)
    (run : retains h v n check = .ok k) : Account m k o (pay r v n) := by
  unfold retains at run
  cases v with
  | scalar s => simp [ensure,bind,Except.bind] at run; split at run <;> contradiction
  | erased =>
    simp [ensure,bind,Except.bind,pure,Except.pure] at run
    split at run <;> try contradiction
    split at run <;> try contradiction
    cases run; exact ok
  | object ref =>
    cases ref with
    | tagged =>
      simp [ensure,bind,Except.bind,pure,Except.pure] at run
      split at run <;> try contradiction
      split at run <;> try contradiction
      cases run; exact ok
    | heap l =>
      cases e : h[l]? with
      | none => simp [live,need,ensure,e,bind,Except.bind] at run; split at run <;> contradiction
      | some c =>
        simp [live,need,ensure,e,bind,Except.bind,pure,Except.pure] at run
        split at run <;> try contradiction
        split at run <;> try contradiction
        next lc => split at lc <;> simp_all; subst k; exact ok.retain e (by assumption) n

def Reserved (o : OpenSlots) (r : Shares) : Prop := ∀ i, ¬ Closed o i → 0 < r i

theorem Reserved.give {xs : List (Value a)} (hr : Reserved o r) :
    Reserved o (give r xs) := fun i ne => Nat.add_pos_left (hr i ne) _

/-- Take the outgoing shares as temporary roots when destroying the header. -/
theorem Account.detach (ok : Account m h o (pay r (.object (.heap i) : Value a)))
    (old : h[i]? = some c) (ex : c.exclusive) (keep : Reserved o r) :
    Account m (h.setIfInBounds i { c with live := false, rc := 0 }) o
      (give r c.object.fields.toList) := by
  simp [HeapCell.exclusive] at ex
  obtain ⟨⟨⟨lc,hp⟩,hf⟩,one⟩ := ex
  have rc := (ok.atCell old lc).2
  simp [ValidRC,hp,hf,one,pay,Value.loc?] at rc
  have cl : Closed o i := Classical.byContradiction fun bad => by have := keep i bad; omega
  apply ok.replace old (fun _ _ => rfl)
  · intro l ne
    rw [outgoing_closed lc cl]
    simp [outgoing,give,pay,Value.loc?,ne]
  · have eq := slot_replace (l := i) (p := o) old { c with live := false, rc := 0 }
      (fun _ _ => rfl)
    rw [outgoing_closed lc cl] at eq
    simp only [outgoing,Bool.false_eq_true,↓reduceIte] at eq
    simp [Paid,give]; omega

theorem bind_ok {α β : Type} {x : Exec α} {f : α → Exec β} {y : β}
    (ok : x >>= f = .ok y) : ∃ z, x = .ok z ∧ f z = .ok y := by
  cases x with
  | error => contradiction
  | ok v => exact ⟨v,rfl,ok⟩

theorem live_ok {h : Heap a} {l : Nat} (eq : live h l = .ok c) :
    h[l]? = some c ∧ c.live := by
  unfold live at eq
  obtain ⟨cell,e,k⟩ := bind_ok eq
  obtain ⟨_,good,k⟩ := bind_ok k
  cases k
  cases eh : h[l]? <;> simp [need,eh] at e
  subst_vars; simp [ensure] at good; exact ⟨rfl,good⟩

theorem Account.releaseMany {f : Heap a → Value a → Exec (Heap a)}
    (one : ∀ {h k r v}, Account m h o (pay r v) → Reserved o r →
      f h v = .ok k → Account m k o r) {xs : List (Value a)}
    (ok : Account m h o (give r xs)) (keep : Reserved o r) (run : xs.foldlM f h = .ok k) :
    Account m k o r := by
  induction xs generalizing h with
  | nil => simp at ok; cases run; exact ok
  | cons x xs ih =>
    rw [give_cons] at ok
    rw [List.foldlM_cons] at run
    obtain ⟨_,e,rest⟩ := bind_ok run
    exact ih (one ok keep.give e) rest

theorem Account.release_at {v : Value a} {depth : Nat} (ok : Account m h o (pay r v))
    (keep : Reserved o r) (run : releaseAt depth h v = .ok k) : Account m k o r := by
  induction depth generalizing v h k r with
  | zero =>
    cases v with
    | erased => cases run; exact ok
    | scalar => contradiction
    | object ref => cases ref <;> first | contradiction | (cases run; exact ok)
  | succ n ih =>
    cases v with
    | erased => cases run; exact ok
    | scalar => contradiction
    | object ref =>
      cases ref with
      | tagged => cases run; exact ok
      | heap l =>
        rw [releaseAt] at run
        obtain ⟨c,e,run⟩ := bind_ok run
        obtain ⟨old,hc⟩ := live_ok e
        have rc := (ok.atCell old hc).2
        dsimp only at run
        split at run
        next perm =>
          cases run
          intro j
          by_cases hj : l = j
          · subst j
            simp only [Paid,old,hc,↓reduceIte]
            refine ⟨(ok.atCell old hc).1,?_⟩
            rcases rc with a | b | c
            · exact .inl a
            · exact .inr (.inl b)
            · simp [c.1,c.2.1] at perm
          · simpa [pay,Value.loc?,hj] using ok j
        next normal =>
          obtain ⟨_,_,run⟩ := bind_ok run
          simp only [Bool.or_eq_true,not_or,Bool.not_eq_true] at normal
          simp [ValidRC,normal.1,normal.2,pay,Value.loc?] at rc
          split at run
          next gt =>
            cases run
            apply ok.header (d := { c with rc := c.rc - 1 }) old hc hc rfl
              (by intro j ne; simp [pay,Value.loc?,ne])
            simp [ValidRC,normal.1,normal.2]; omega
          next le =>
            have ex : c.exclusive := by simp [HeapCell.exclusive,hc,normal.1,normal.2]; omega
            rw [← Array.foldlM_toList] at run
            exact releaseMany (fun ok kr e => ih ok kr e) (ok.detach old ex keep) keep run

theorem Account.release_run {v : Value a} {check : Bool} {known : Option Nat}
    (ok : Account m h o (pay r v)) (keep : Reserved o r)
    (run : release h v check known = .ok k) : Account m k o r := by
  unfold release at run
  dsimp only at run
  split at run
  · obtain ⟨_,_,eq⟩ := bind_ok run
    obtain ⟨_,_,eq⟩ := bind_ok eq
    split at eq
    · exact ok.release_at keep (bind_ok eq).choose_spec.2
    · contradiction
  · split at run
    · exact ok.release_at keep (bind_ok run).choose_spec.2
    · exact ok.release_at keep run

theorem fold_ok {α β : Type} {f : α → β → Exec α} {P : α → Prop}
    (one : ∀ x v y, P x → f x v = .ok y → P y)
    {x y : α} {xs : Array β} (init : P x) (run : xs.foldlM f x = .ok y) : P y := by
  rw [← Array.foldlM_toList] at run
  generalize xs.toList = vs at run
  induction vs generalizing x with
  | nil => cases run; exact init
  | cons v vs ih =>
    rw [List.foldlM_cons] at run
    obtain ⟨z,step,rest⟩ := bind_ok run
    exact ih (one x v z init step) rest

theorem Account.persist_at {v : Value a} {depth : Nat} (ok : Account m h o r)
    (run : persistAt depth h v = .ok k) : Account m k o r := by
  induction depth generalizing v h k with
  | zero =>
    cases v with
    | object ref => cases ref <;> first | contradiction | (cases run; exact ok)
    | _ => cases run; exact ok
  | succ n ih =>
    cases v with
    | erased | scalar => cases run; exact ok
    | object ref =>
      cases ref with
      | tagged => cases run; exact ok
      | heap i =>
        rw [persistAt] at run
        obtain ⟨c,e,run⟩ := bind_ok run
        obtain ⟨old,hc⟩ := live_ok e
        dsimp only at run
        split at run
        · cases run; exact ok
        · exact fold_ok (P := fun h => Account m h o r) (fun _ _ _ p q => ih p q)
            (ok.header (d := {c with persistent := true, rc := 0, frozen := false})
              old hc hc rfl (fun _ _ => rfl) (.inl ⟨rfl,rfl,rfl⟩)) run

theorem Account.alloc {obj : HeapObject a} (ok : Account m h o (give r obj.fields.toList))
    (wf : ObjectWF m obj) (fresh : Closed o h.size) :
    Account m (h.push {object := obj}) o (pay r (.object (.heap h.size) : Value a)) := by
  intro l
  have eq : slotCount (h.push {object := obj}) o l =
      slotCount h o l + hits obj.fields.toList l := by
    simp only [slotCount,Array.size_push,List.range_succ,List.map_append,List.sum_append,
      List.map_cons,List.map_nil,List.sum_cons,List.sum_nil,Nat.add_zero]
    congr 1
    · congr 1
      apply List.map_congr_left
      intro j hj
      rw [Array.getElem?_push,ite_eq_right (Nat.ne_of_lt (List.mem_range.mp hj))]
    · rw [Array.getElem?_push,ite_eq_left rfl]
      exact outgoing_closed rfl fresh
  have prev := ok l
  rw [eq,Array.getElem?_push]
  by_cases e : l = h.size
  · subst l
    rw [Array.getElem?_eq_none (Nat.le_refl _)] at prev
    simp [Paid,give] at prev
    simp [pay,Value.loc?,Paid,ValidRC,wf,maxExactRC]; omega
  · rw [ite_eq_right e]
    simpa [give,pay,Value.loc?,Ne.symm e,Nat.add_assoc,Nat.add_comm,Nat.add_left_comm] using prev

theorem Account.retainMany {xs : List (Value a)} (ok : Account m h o r)
    (run : xs.foldlM (fun h x => retains h x) h = .ok k) :
    Account m k o (give r xs) := by
  induction xs generalizing h r with
  | nil => cases run; simpa
  | cons x xs ih =>
    rw [List.foldlM_cons] at run
    obtain ⟨_,e,rest⟩ := bind_ok run
    rw [give_cons,show pay (give r xs) x = give (pay r x) xs by
      funext l; simp [give,pay]; omega]
    exact ih (ok.retain_run e) rest
end Fir.LeanIR.Spec
