module

public import Fir.LeanIR.Spec.Proofs.Liveness

/-!
# Objects that a frame below holds open

An object with open slots belongs to a frame below the running body. It has one owner and no loan. A step of the body
keeps this: the exact counts give that no field refers to the object, as long as its owner stays.
-/

@[expose] public section

set_option autoImplicit false

namespace Fir.LeanIR.Spec
variable {a : WordSize} {m : Module} {h k : Heap a} {o : OpenSlots} {r s : Roots}

/-- The step freezes no cell. -/
def Thaws (h k : Heap a) : Prop :=
  ∀ (i : Nat) (d : HeapCell a), k[i]? = some d → d.frozen → ∃ c : HeapCell a, h[i]? = some c ∧ c.frozen

theorem Thaws.refl (h : Heap a) : Thaws h h := fun _ d e f => ⟨d,e,f⟩

theorem Thaws.trans {t : Heap a} (x : Thaws h k) (y : Thaws k t) : Thaws h t := fun i d e f => by
  obtain ⟨_,e',f'⟩ := y i d e f
  exact x i _ e' f'

theorem Thaws.set {i : Nat} {c d : HeapCell a} (old : h[i]? = some c) (same : d.frozen → c.frozen) :
    Thaws h (h.setIfInBounds i d) := by
  intro j e at_ f
  rw [Array.getElem?_setIfInBounds] at at_
  split at at_
  · next eq =>
    subst eq
    split at at_
    · cases at_; exact ⟨c,old,same f⟩
    · contradiction
  · exact ⟨e,at_,f⟩

theorem Thaws.release_at {v : Value a} {depth : Nat} (run : releaseAt depth h v = .ok k) : Thaws h k := by
  induction depth generalizing v h k with
  | zero =>
    cases v with
    | object ref => cases ref <;> first | contradiction | (cases run; exact .refl h)
    | _ => first | contradiction | (cases run; exact .refl h)
  | succ n ih =>
    cases v with
    | erased => cases run; exact .refl h
    | scalar => contradiction
    | object ref =>
      cases ref with
      | tagged => cases run; exact .refl h
      | heap i =>
        rw [releaseAt] at run
        obtain ⟨c,e,run⟩ := bind_ok run
        obtain ⟨old,_⟩ := live_ok e
        dsimp only at run
        split at run
        · cases run; exact .refl h
        · obtain ⟨_,_,run⟩ := bind_ok run
          split at run
          · cases run
            exact Thaws.set old (by simp)
          · exact fold_ok (P := Thaws h) (fun _ _ _ sg step => sg.trans (ih step)) (Thaws.set old (by simp)) run

theorem Thaws.release_run {v : Value a} {check : Bool} {known : Option Nat}
    (run : release h v check known = .ok k) : Thaws h k := by
  unfold release at run
  dsimp only at run
  split at run
  · obtain ⟨_,_,eq⟩ := bind_ok run
    obtain ⟨_,_,eq⟩ := bind_ok eq
    split at eq
    · exact release_at (bind_ok eq).choose_spec.2
    · contradiction
  · split at run
    · exact release_at (bind_ok run).choose_spec.2
    · exact release_at run

/-- With exact counts, a loan of a live cell has a sponsor. -/
theorem Maintained.sponsored (ok : Maintained m k o s.shares) {i : Location} (live : LiveAt k i) :
    i ∈ s.owned ∨ (∃ j c b v, k[j]? = some c ∧ c.live ∧ c.object.fields[b]? = some v ∧
      o j b = false ∧ pointsTo v i) ∨ ∃ c, k[i]? = some c ∧ c.live ∧ (c.persistent ∨ c.frozen) := by
  obtain ⟨c,e,lc⟩ := live
  rcases (ok.account.atCell e lc).2 with per | fr | ⟨_,_,pos,_,eq⟩
  · exact .inr (.inr ⟨c,e,lc,.inl per.1⟩)
  · exact .inr (.inr ⟨c,e,lc,.inr fr.2.1⟩)
  · by_cases own : i ∈ s.owned
    · exact .inl own
    · have : s.shares i = 0 := List.count_eq_zero.mpr own
      exact .inr (.inl (sponsor (by omega)))

/-- A step that leaves the open cells alone keeps their permissions. -/
theorem Maintained.rightsKept (ok : Maintained m k o s.shares) (before : Maintained m h o r.shares)
    (pre : Permissions h o r) (live : ∀ i ∈ s.borrowed, LiveAt k i)
    (same : ∀ i j, o i j → k[i]? = h[i]?) (own : ∀ i j, o i j → s.owned.count i = 1)
    (away : ∀ i ∈ s.borrowed, Closed o i) : Permissions k o s := by
  refine ⟨fun i mem => ok.sponsored (live i mem),fun i j opened => ?_⟩
  obtain ⟨one,zero,_,shape⟩ := pre.openSlot i j opened
  obtain ⟨c,e,lc⟩ := before.account.liveAt (i := i) (Nat.add_pos_left (by simp [Roots.shares,one]) _)
  obtain ⟨per,fr,_⟩ := shape c e
  have rc := (before.account.atCell e lc).2
  have rc' := (ok.account.atCell ((same i j opened).trans e) lc).2
  simp [ValidRC,per,fr,Roots.shares,one,zero] at rc
  simp [ValidRC,per,fr,Roots.shares,own i j opened] at rc'
  refine ⟨own i j opened,by omega,fun mem => ?_,fun d ed => shape d ((same i j opened).symm.trans ed)⟩
  have := away i mem j
  simp [this] at opened

/-- Cells that are never freed stay live, and live cells keep their contents. -/
structure Steady (h k : Heap a) : Prop where
  fixed : ∀ (i : Nat) (c : HeapCell a), h[i]? = some c → c.live → (c.persistent ∨ c.frozen) →
    ∃ d : HeapCell a, k[i]? = some d ∧ d.live ∧ (d.persistent ∨ d.frozen)
  shape : ∀ (i : Nat) (c d : HeapCell a), h[i]? = some c → k[i]? = some d → d.live → d.object = c.object

theorem Steady.refl (h : Heap a) : Steady h h :=
  ⟨fun _ c e lc fx => ⟨c,e,lc,fx⟩,fun _ _ _ e e' _ => by rw [e] at e'; cases e'; rfl⟩

theorem Steady.push (h : Heap a) (c : HeapCell a) : Steady h (h.push c) := by
  have old {i : Nat} {d : HeapCell a} (e : h[i]? = some d) : (h.push c)[i]? = some d := by
    have lt := (Array.getElem?_eq_some_iff.mp e).choose
    rw [Array.getElem?_push_lt lt]; simpa [Array.getElem?_eq_getElem lt] using e
  exact ⟨fun _ d e lc fx => ⟨d,old e,lc,fx⟩,fun _ _ _ e e' _ => by rw [old e] at e'; cases e'; rfl⟩

/-- A loan that starts at a remaining owner stays live. -/
theorem CallerOwned.survives {i : Location} (b : CallerOwned h o s i) (st : Steady h k)
    (ok : Maintained m k o s.shares) : LiveAt k i := by
  induction b with
  | own mem => exact ok.account.liveAt (Nat.add_pos_left (List.count_pos_iff.mpr mem) _)
  | permanent e lc fx => obtain ⟨d,e',ld,_⟩ := st.fixed _ _ e lc fx; exact ⟨d,e',ld⟩
  | field _ old _ ev closed pt ih =>
    obtain ⟨d,e,ld⟩ := ih
    exact ok.account.liveAt (Nat.add_pos_right _ (edge_count e ld ((st.shape _ _ _ old e ld) ▸ ev) closed pt))

theorem CallerOwned.mono {ω : OpenSlots} {h : Heap a} {r s : Roots} {i : Location}
    (b : CallerOwned h ω r i) (sub : ∀ l ∈ r.owned, l ∈ s.owned) : CallerOwned h ω s i := by
  induction b with
  | own mem => exact .own (sub _ mem)
  | permanent e lc fx => exact .permanent e lc fx
  | field _ e lc ev closed pt ih => exact .field ih e lc ev closed pt

theorem Steady.set {i : Nat} {c d : HeapCell a} (old : h[i]? = some c) (loose : ¬ (c.persistent ∨ c.frozen))
    (same : d.live → d.object = c.object) : Steady h (h.setIfInBounds i d) := by
  constructor
  · intro j e at_ lc fx
    refine ⟨e,?_,lc,fx⟩
    rw [Array.getElem?_setIfInBounds]
    split
    · next eq => subst eq; rw [old] at at_; cases at_; exact (loose fx).elim
    · exact at_
  · intro j e f at_ at' lf
    rw [Array.getElem?_setIfInBounds] at at'
    split at at'
    · next eq =>
      subst eq
      rw [old] at at_; cases at_
      split at at'
      · cases at'; exact same lf
      · contradiction
    · rw [at_] at at'; cases at'; rfl

theorem Steady.trans {t : Heap a} (x : Steady h k) (sg : Subgraph k t) (y : Steady k t) : Steady h t := by
  constructor
  · intro i c e lc fx
    obtain ⟨d,e',ld,fx'⟩ := x.fixed i c e lc fx
    exact y.fixed i d e' ld fx'
  · intro i c d e e' ld
    obtain ⟨b,eb,lb,obj,_⟩ := sg.back i d e' ld
    exact obj.trans (x.shape i c b e eb lb)

theorem Steady.release_at {v : Value a} {depth : Nat} (run : releaseAt depth h v = .ok k) : Steady h k := by
  induction depth generalizing v h k with
  | zero =>
    cases v with
    | object ref => cases ref <;> first | contradiction | (cases run; exact .refl h)
    | _ => first | contradiction | (cases run; exact .refl h)
  | succ n ih =>
    cases v with
    | erased => cases run; exact .refl h
    | scalar => contradiction
    | object ref =>
      cases ref with
      | tagged => cases run; exact .refl h
      | heap i =>
        rw [releaseAt] at run
        obtain ⟨c,e,run⟩ := bind_ok run
        obtain ⟨old,_⟩ := live_ok e
        dsimp only at run
        split at run
        · cases run; exact .refl h
        next normal =>
          obtain ⟨_,_,run⟩ := bind_ok run
          have loose : ¬ (c.persistent ∨ c.frozen) := by simpa using normal
          split at run
          · cases run
            exact Steady.set old loose (fun _ => rfl)
          · exact fold_ok (P := Steady h)
              (fun _ _ _ sg step => sg.trans (Subgraph.release_at step) (ih step))
              (Steady.set old loose (by simp)) run

theorem Steady.release_run {v : Value a} {check : Bool} {known : Option Nat}
    (run : release h v check known = .ok k) : Steady h k := by
  unfold release at run
  dsimp only at run
  split at run
  · obtain ⟨_,_,eq⟩ := bind_ok run
    obtain ⟨_,_,eq⟩ := bind_ok eq
    split at eq
    · exact release_at (bind_ok eq).choose_spec.2
    · contradiction
  · split at run
    · exact release_at (bind_ok run).choose_spec.2
    · exact release_at run

/-- Each cell keeps its fields and stays a constructor. -/
def SameFields (h g : Heap a) : Prop :=
  ∀ (i : Nat) (c : HeapCell a), h[i]? = some c → ∃ d : HeapCell a, g[i]? = some d ∧
    d.object.fields = c.object.fields ∧ ((∃ b, c.object = .ctor b) → ∃ b, d.object = .ctor b)

variable {g l : Heap a}

theorem SameFields.refl (h : Heap a) : SameFields h h := fun _ c old => ⟨c,old,rfl,id⟩

theorem SameFields.trans (first : SameFields h g) (second : SameFields g l) : SameFields h l := by
  intro i c old
  obtain ⟨d,mid,eq,shape⟩ := first i c old
  obtain ⟨e,last,eq',shape'⟩ := second i d mid
  exact ⟨e,last,eq'.trans eq,fun is => shape' (shape is)⟩

theorem SameFields.set {i : Nat} {c d : HeapCell a} (old : h[i]? = some c)
    (eq : d.object.fields = c.object.fields) (shape : (∃ b, c.object = .ctor b) → ∃ b, d.object = .ctor b) :
    SameFields h (h.setIfInBounds i d) := by
  intro j e at_
  by_cases same : j = i
  · subst same
    rw [old] at at_; cases at_
    exact ⟨d,by simp [(Array.getElem?_eq_some_iff.mp old).choose],eq,shape⟩
  · exact ⟨e,by simpa [Array.getElem?_setIfInBounds,Ne.symm same] using at_,rfl,id⟩

theorem SameFields.setSame {i : Nat} {c d : HeapCell a} (old : h[i]? = some c) (eq : d.object = c.object) :
    SameFields h (h.setIfInBounds i d) := .set old (by rw [eq]) (by rw [eq]; exact id)

theorem SameFields.push (h : Heap a) (c : HeapCell a) : SameFields h (h.push c) := by
  intro i d old
  have ne := Nat.ne_of_lt (Array.getElem?_eq_some_iff.mp old).choose
  exact ⟨d,by rw [Array.getElem?_push]; simp [ne,old],rfl,id⟩

theorem SameFields.retain_run {v : Value a} {n : Nat} {check : Bool} (run : retains h v n check = .ok g) :
    SameFields h g := by
  unfold retains at run
  obtain ⟨_,_,run⟩ := bind_ok run
  cases v with
  | scalar => contradiction
  | erased => obtain ⟨_,_,eq⟩ := bind_ok run; cases eq; exact .refl h
  | object ref =>
    cases ref with
    | tagged => obtain ⟨_,_,eq⟩ := bind_ok run; cases eq; exact .refl h
    | heap i =>
      obtain ⟨c,e,run⟩ := bind_ok run
      obtain ⟨old,_⟩ := live_ok e
      cases run
      refine .setSame old ?_
      unfold HeapCell.retain
      split <;> first | rfl | (split <;> rfl)

theorem SameFields.release_at {v : Value a} {depth : Nat} (run : releaseAt depth h v = .ok g) : SameFields h g := by
  induction depth generalizing v h g with
  | zero =>
    cases v with
    | object ref => cases ref <;> first | contradiction | (cases run; exact .refl h)
    | _ => first | contradiction | (cases run; exact .refl h)
  | succ n ih =>
    cases v with
    | erased => cases run; exact .refl h
    | scalar => contradiction
    | object ref =>
      cases ref with
      | tagged => cases run; exact .refl h
      | heap i =>
        rw [releaseAt] at run
        obtain ⟨c,e,run⟩ := bind_ok run
        obtain ⟨old,_⟩ := live_ok e
        dsimp only at run
        split at run
        · cases run; exact .refl h
        · obtain ⟨_,_,run⟩ := bind_ok run
          split at run
          · cases run; exact .setSame old rfl
          · exact fold_ok (P := SameFields h) (fun _ _ _ before step => before.trans (ih step))
              (.setSame (d := {c with live := false, rc := 0}) old rfl) run

theorem SameFields.release_run {v : Value a} {check : Bool} {known : Option Nat}
    (run : release h v check known = .ok g) : SameFields h g := by
  unfold release at run
  dsimp only at run
  split at run
  · obtain ⟨_,_,eq⟩ := bind_ok run
    obtain ⟨_,_,eq⟩ := bind_ok eq
    split at eq
    · exact release_at (bind_ok eq).choose_spec.2
    · contradiction
  · split at run
    · exact release_at (bind_ok run).choose_spec.2
    · exact release_at run

theorem SameFields.persist {v : Value a} {n : Nat} (run : persistAt n h v = .ok g) : SameFields h g := by
  induction n generalizing v h g with
  | zero =>
    cases v with
    | object ref => cases ref <;> first | contradiction | (cases run; exact .refl h)
    | _ => cases run; exact .refl h
  | succ n ih =>
    cases v with
    | erased | scalar => cases run; exact .refl h
    | object ref =>
      cases ref with
      | tagged => cases run; exact .refl h
      | heap i =>
        rw [persistAt] at run
        obtain ⟨c,e,run⟩ := bind_ok run
        obtain ⟨old,_⟩ := live_ok e
        dsimp only at run
        split at run
        · cases run; exact .refl h
        · exact fold_ok (P := SameFields h) (fun _ _ _ before step => before.trans (ih step))
            (.setSame (d := {c with persistent := true, rc := 0, frozen := false}) old rfl) run

/-- A step that keeps the cells, and then an allocation. -/
theorem Steady.grow (firm : Steady h k) (same : SameFields h k) (c : HeapCell a) : Steady h (k.push c) := by
  constructor
  · intro i d e ld fx
    obtain ⟨d',e',rest⟩ := firm.fixed i d e ld fx
    have ne := Nat.ne_of_lt (Array.getElem?_eq_some_iff.mp e').choose
    exact ⟨d',by rw [Array.getElem?_push]; simp [ne,e'],rest⟩
  · intro i d f e at_ lf
    obtain ⟨d',e',_⟩ := same i d e
    have ne := Nat.ne_of_lt (Array.getElem?_eq_some_iff.mp e').choose
    rw [Array.getElem?_push] at at_
    exact firm.shape i d f e (by simpa [ne] using at_) lf

/-- What a step must leave as it is for the frames below: they keep the open objects, and no loan needs an open slot. -/
structure Framed (h : Heap a) (o : OpenSlots) (s : Roots) : Prop where
  owned : ∀ i j, o i j → s.owned.count i = 1
  away : ∀ i ∈ s.borrowed, Closed o i
  loans : ∀ i ∈ s.borrowed, CallerOwned h o s i

/-- A retain changes one cell, and that cell stays live with its contents. -/
theorem retained_cell {v : Value a} {n : Nat} {check : Bool} (run : retains h v n check = .ok k) :
    Steady h k ∧ ∀ i, v.loc? ≠ some i → k[i]? = h[i]? := by
  unfold retains at run
  obtain ⟨_,_,run⟩ := bind_ok run
  cases v with
  | scalar => contradiction
  | erased => obtain ⟨_,_,e⟩ := bind_ok run; cases e; exact ⟨.refl h,fun _ _ => rfl⟩
  | object ref =>
    cases ref with
    | tagged => obtain ⟨_,_,e⟩ := bind_ok run; cases e; exact ⟨.refl h,fun _ _ => rfl⟩
    | heap l =>
      obtain ⟨c,e,endEq⟩ := bind_ok run
      obtain ⟨old,lc⟩ := live_ok e
      cases endEq
      constructor
      · constructor
        · intro j d at_ ld fx
          rw [Array.getElem?_setIfInBounds]
          split
          · next eq =>
            subst eq
            rw [old] at at_; cases at_
            have lt := (Array.getElem?_eq_some_iff.mp old).choose
            simp only [lt,↓reduceIte,Option.some.injEq,exists_eq_left']
            unfold HeapCell.retain
            rcases fx with p | f <;> simp_all
          · exact ⟨d,at_,ld,fx⟩
        · intro j d f at_ at' _
          rw [Array.getElem?_setIfInBounds] at at'
          split at at'
          · next eq =>
            subst eq
            rw [old] at at_; cases at_
            split at at'
            · cases at'; unfold HeapCell.retain; split <;> first | rfl | (split <;> rfl)
            · contradiction
          · rw [at_] at at'; cases at'; rfl
      · intro i ne
        rw [Array.getElem?_setIfInBounds,if_neg (fun eq => ne (by rw [eq]; rfl))]

/-! ### Open cells

What `Permissions.openSlot` says about the heap: no closed field refers to an open object, and it is an unshared
constructor. Freeing, retaining other cells and allocation keep this. -/

def OpenCells (h : Heap a) (o : OpenSlots) : Prop := ∀ i j, o i j → slotCount h o i = 0 ∧
  ∀ c : HeapCell a, h[i]? = some c → c.live → c.persistent = false ∧ c.frozen = false ∧
    ∃ x, c.object = .ctor x ∧ Openable x j

theorem Permissions.cells (pre : Permissions h o r) : OpenCells h o := fun i j opened =>
  let ⟨_,zero,_,shape⟩ := pre.openSlot i j opened
  ⟨zero,fun c e _ => shape c e⟩

/-- Edges disappear, and the open cells are not frozen. -/
theorem OpenCells.shrink (cells : OpenCells h o) (sg : Subgraph h k)
    (thaw : ∀ i j, o i j → ∀ d : HeapCell a, k[i]? = some d → d.frozen → ∃ c : HeapCell a, h[i]? = some c ∧ c.frozen) :
    OpenCells k o := by
  intro i j opened
  obtain ⟨zero,shape⟩ := cells i j opened
  constructor
  · refine Nat.eq_zero_of_not_pos fun pos => ?_
    obtain ⟨q,d,b,v,eq,ld,field,closed,points⟩ := sponsor pos
    obtain ⟨c,ec,lc,obj,_⟩ := sg.back q d eq ld
    have := edge_count ec lc (obj ▸ field) closed points
    omega
  · intro d ed ld
    obtain ⟨c,ec,lc,obj,per⟩ := sg.back i d ed ld
    obtain ⟨p,f,x,hx,lt⟩ := shape c ec lc
    refine ⟨per.trans p,Bool.eq_false_iff.mpr fun cold => ?_,x,obj.trans hx,lt⟩
    obtain ⟨c',ec',fc⟩ := thaw i j opened d ed cold
    rw [ec] at ec'; cases ec'
    rw [f] at fc; contradiction

theorem OpenCells.release {v : Value a} {check : Bool} {known : Option Nat} (cells : OpenCells h o)
    (run : release h v check known = .ok k) : OpenCells k o :=
  cells.shrink (.release_run run) fun i _ _ d e f => Thaws.release_run run i d e f

theorem OpenCells.retain {v : Value a} {n : Nat} {check : Bool} (cells : OpenCells h o)
    (run : retains h v n check = .ok k) (away : ∀ i j, o i j → v.loc? ≠ some i) : OpenCells k o :=
  cells.shrink (.retain_run run) fun i j opened d e f =>
    ⟨d,((retained_cell run).2 i (away i j opened)).symm.trans e,f⟩

theorem OpenCells.retainMany {vs : List (Value a)} (cells : OpenCells h o)
    (run : vs.foldlM (fun h x => retains h x) h = .ok k)
    (away : ∀ v ∈ vs, ∀ i j, o i j → v.loc? ≠ some i) : OpenCells k o := by
  induction vs generalizing h with
  | nil => cases run; exact cells
  | cons v vs ih =>
    rw [List.foldlM_cons] at run
    obtain ⟨g,one,run⟩ := bind_ok run
    exact ih (cells.retain one (away v List.mem_cons_self)) run fun w mem => away w (List.mem_cons_of_mem _ mem)

theorem OpenCells.push {c : HeapCell a} (cells : OpenCells h o) (inside : ∀ i j, o i j → i < h.size)
    (away : ∀ v ∈ c.object.fields, ∀ i j, o i j → v.loc? ≠ some i) : OpenCells (h.push c) o := by
  intro i j opened
  obtain ⟨zero,shape⟩ := cells i j opened
  have old {n : Nat} (lt : n < h.size) : (h.push c)[n]? = h[n]? := by
    rw [Array.getElem?_push_lt lt,Array.getElem?_eq_getElem lt]
  constructor
  · refine Nat.eq_zero_of_not_pos fun pos => ?_
    obtain ⟨q,d,b,v,eq,ld,field,closed,points⟩ := sponsor pos
    by_cases lt : q < h.size
    · have := edge_count ((old lt).symm.trans eq) ld field closed points
      omega
    · have top : q = h.size := by
        have := (Array.getElem?_eq_some_iff.mp eq).choose
        rw [Array.size_push] at this
        exact Nat.le_antisymm (Nat.le_of_lt_succ this) (Nat.le_of_not_lt lt)
      subst top
      simp at eq; subst eq
      exact away v (Array.mem_of_getElem? field) i j opened points
  · intro d ed
    exact shape d ((old (inside i j opened)).symm.trans ed)

/-- Cells keep their contents, and an open cell stays as it is. -/
theorem OpenCells.same (cells : OpenCells h o)
    (back : ∀ (i : Nat) (d : HeapCell a), k[i]? = some d → d.live →
      ∃ c : HeapCell a, h[i]? = some c ∧ c.live ∧ d.object = c.object)
    (keep : ∀ i j, o i j → k[i]? = h[i]?) : OpenCells k o := by
  intro i j opened
  obtain ⟨zero,shape⟩ := cells i j opened
  refine ⟨Nat.eq_zero_of_not_pos fun pos => ?_,fun d ed => shape d ((keep i j opened).symm.trans ed)⟩
  obtain ⟨q,d,b,v,eq,ld,field,closed,points⟩ := sponsor pos
  obtain ⟨c,ec,lc,obj⟩ := back q d eq ld
  have := edge_count ec lc (obj ▸ field) closed points
  omega

/-- Making a value permanent does not reach an open cell. -/
theorem OpenCells.persist {n : Nat} {v : Value a} (cells : OpenCells h o) (run : persistAt n h v = .ok k)
    (away : ∀ i j, o i j → v.loc? ≠ some i) : OpenCells k o := by
  induction n generalizing v h k with
  | zero =>
    cases v with
    | object ref => cases ref <;> first | contradiction | (cases run; exact cells)
    | _ => cases run; exact cells
  | succ n ih =>
    cases v with
    | erased | scalar => cases run; exact cells
    | object ref =>
      cases ref with
      | tagged => cases run; exact cells
      | heap i =>
        rw [persistAt] at run
        obtain ⟨c,e,run⟩ := bind_ok run
        obtain ⟨old,lc⟩ := live_ok e
        dsimp only at run
        split at run
        · cases run; exact cells
        have lt := (Array.getElem?_eq_some_iff.mp old).choose
        have other {q j : Nat} (opened : o q j) : i ≠ q := fun eq => away q j opened (by rw [← eq]; rfl)
        have start : OpenCells (h.setIfInBounds i { c with persistent := true, rc := 0, frozen := false }) o := by
          refine cells.same (fun q d eq ld => ?_) fun q j opened => by
            rw [Array.getElem?_setIfInBounds,if_neg (other opened)]
          rw [Array.getElem?_setIfInBounds] at eq
          split at eq
          · next same => subst same; cases eq; exact ⟨c,old,lc,rfl⟩
          · exact ⟨d,eq,ld,rfl⟩
        have free : ∀ w ∈ c.object.fields.toList, ∀ q j, o q j → w.loc? ≠ some q := by
          intro w mem q j opened pt
          obtain ⟨b,at_⟩ := List.mem_iff_getElem?.mp mem
          have shut : o i b = false := Bool.eq_false_iff.mpr fun h => other h rfl
          have := edge_count old lc (by simpa using at_) shut pt
          exact Nat.lt_irrefl 0 ((cells q j opened).1 ▸ this)
        rw [← Array.foldlM_toList] at run
        generalize c.object.fields.toList = vs at run free
        generalize h.setIfInBounds i { c with persistent := true, rc := 0, frozen := false } = g at run start
        induction vs generalizing g with
        | nil => cases run; exact start
        | cons w vs next =>
          rw [List.foldlM_cons] at run
          obtain ⟨g',one,run⟩ := bind_ok run
          exact next (fun x mem => free x (List.mem_cons_of_mem _ mem)) g' run
            (ih start one (free w List.mem_cons_self))

/-- A store to the scalar area or the tag of a constructor. -/
theorem Permissions.write {i : Nat} {c : HeapCell a} {b d : Constructor a} (pre : Permissions h o r)
    (old : h[i]? = some c) (obj : c.object = .ctor b) (fields : d.objectFields = b.objectFields) :
    Permissions (h.setIfInBounds i {c with object := .ctor d}) o r := by
  have lt := (Array.getElem?_eq_some_iff.mp old).choose
  have cell {q : Nat} {e : HeapCell a} (at_ : (h.setIfInBounds i {c with object := .ctor d})[q]? = some e) :
      q = i ∧ e = {c with object := .ctor d} ∨ h[q]? = some e := by
    rw [Array.getElem?_setIfInBounds] at at_
    split at at_
    · next eq => simp only [eq ▸ lt,↓reduceIte,Option.some.injEq] at at_; exact .inl ⟨eq.symm,at_.symm⟩
    · exact .inr at_
  have kept {q : Nat} {e : HeapCell a} (at_ : h[q]? = some e) :
      ∃ f : HeapCell a, (h.setIfInBounds i {c with object := .ctor d})[q]? = some f ∧ f.live = e.live ∧
        f.object.fields = e.object.fields ∧ f.persistent = e.persistent ∧ f.frozen = e.frozen := by
    by_cases eq : i = q
    · subst eq
      rw [old] at at_; cases at_
      exact ⟨{c with object := .ctor d},by simp [lt],rfl,by simp [obj,HeapObject.fields,fields],rfl,rfl⟩
    · exact ⟨e,by simpa [Array.getElem?_setIfInBounds,eq] using at_,rfl,rfl,rfl,rfl⟩
  refine ⟨fun i mem => ?_,fun q j opened => ?_⟩
  · rcases pre.borrow i mem with own | ⟨j,e,b,v,at_,le,field,rest⟩ | ⟨e,at_,le,fixed⟩
    · exact .inl own
    · obtain ⟨f,new,lf,same,_⟩ := kept at_
      exact .inr (.inl ⟨j,f,b,v,new,lf.trans le,same ▸ field,rest⟩)
    · obtain ⟨f,new,lf,_,p,q⟩ := kept at_
      exact .inr (.inr ⟨f,new,lf.trans le,by rw [p,q]; exact fixed⟩)
  obtain ⟨one,zero,free,shape⟩ := pre.openSlot q j opened
  refine ⟨one,Nat.eq_zero_of_not_pos fun pos => ?_,free,fun e at_ => ?_⟩
  · obtain ⟨p,e,n,v,at_,le,field,closed,points⟩ := sponsor pos
    have : 0 < slotCount h o q := by
      rcases cell at_ with ⟨rfl,rfl⟩ | at_
      · exact edge_count old le (by simpa [obj,HeapObject.fields,fields] using field) closed points
      · exact edge_count at_ le field closed points
    omega
  · rcases cell at_ with ⟨rfl,rfl⟩ | at_
    · obtain ⟨per,fr,x,ctor,lt⟩ := shape c old
      rw [obj] at ctor; cases ctor
      exact ⟨per,fr,d,rfl,by unfold Openable; rw [fields]; exact lt⟩
    · exact shape e at_

/-- Shares of permanent cells may change. An open cell is not permanent. -/
theorem Permissions.relabel (pre : Permissions h o r) (same : SameShares h r.shares s.shares)
    (ok : Maintained m h o s.shares) (live : ∀ i ∈ s.borrowed, LiveAt h i)
    (sub : ∀ i ∈ s.borrowed, i ∈ r.borrowed) : Permissions h o s := by
  refine ⟨fun i mem => ok.sponsored (live i mem),fun i j opened => ?_⟩
  obtain ⟨one,zero,free,shape⟩ := pre.openSlot i j opened
  refine ⟨?_,zero,fun mem => free (sub i mem),shape⟩
  rcases same i with eq | ⟨c,e,_,perm⟩
  · exact eq.symm.trans one
  · obtain ⟨p,f,_⟩ := shape c e
    rcases perm with h | h
    · rw [p] at h; contradiction
    · rw [f] at h; contradiction

/-- Permissions from the counts, the backing of the loans and the open cells. -/
theorem Maintained.rightsOpen (ok : Maintained m k o s.shares) (cells : OpenCells k o)
    (live : ∀ i ∈ s.borrowed, LiveAt k i) (own : ∀ i j, o i j → s.owned.count i = 1)
    (away : ∀ i ∈ s.borrowed, Closed o i) : Permissions k o s := by
  refine ⟨fun i mem => ok.sponsored (live i mem),fun i j opened => ?_⟩
  obtain ⟨zero,shape⟩ := cells i j opened
  refine ⟨own i j opened,zero,fun mem => ?_,fun d ed => ?_⟩
  · have := away i mem j
    simp [this] at opened
  · obtain ⟨d',ed',ld⟩ := ok.account.liveAt (i := i) (Nat.add_pos_left (by simp [Roots.shares,own i j opened]) _)
    rw [ed] at ed'; cases ed'
    exact shape d ed ld

end Fir.LeanIR.Spec
