module

public import Fir.LeanIR.Spec.Proofs.Transfer

@[expose] public section
namespace Fir.LeanIR.Spec
variable {a : WordSize} {m : Module} {h k t : Heap a} {o p : OpenSlots}
  {r : Roots} {i l : Nat} {c d : HeapCell a} {rt : Runtime a}

def Permanent (h : Heap a) (i : Location) : Prop :=
  ∃ c, h[i]? = some c ∧ c.live ∧ c.persistent

def Ordered (h : Heap a) (o : OpenSlots) (rank : Nat → Nat) : Prop :=
  ∀ i c j v l, h[i]? = some c → c.live → c.object.fields[j]? = some v →
    o i j = false → pointsTo v l → rank l < rank i ∧ (c.persistent → Permanent h l)

def Forest (h : Heap a) (o : OpenSlots) : Prop := ∃ rank, Ordered h o rank

theorem Ownership.forest (wf : Ownership m rt r o) : Forest rt.heap o := by
  obtain ⟨rank,edges⟩ := wf.graph
  refine ⟨rank,fun i c j v l old lc ev cl ptr => ?_⟩
  obtain ⟨d,e,ld,lt,per⟩ := edges i c j v l old lc ev cl ptr
  exact ⟨lt,fun pc => ⟨d,e,ld,per pc⟩⟩

theorem edge_count (old : h[i]? = some c) (lc : c.live)
    {j : Nat} {v : Value a} (ev : c.object.fields[j]? = some v)
    (cl : o i j = false) (ptr : pointsTo v l) : 0 < slotCount h o l := by
  have pos : 0 < outgoing o i l h[i]? := by
    simp only [outgoing,old,lc,↓reduceIte,List.countP_pos_iff]
    exact ⟨j,List.mem_range.mpr (Array.getElem?_eq_some_iff.mp ev).choose,
      by simp [cl,ev,show v.loc? = some l from ptr]⟩
  have mem := List.mem_range.mpr (Array.getElem?_eq_some_iff.mp old).choose
  unfold slotCount
  generalize List.range h.size = xs at *
  induction xs with
  | nil => contradiction
  | cons x xs ih =>
    simp only [List.map_cons,List.sum_cons]
    rcases List.mem_cons.mp mem with rfl | rest
    · omega
    · have := ih rest; omega

/-- Dynamic cut information supplied by ownership typing. A borrow carries
its actual sponsor. An open slot needs a sole mutable root, with no incoming
edges, and enough room for the slot. Neither clause inspects an RC. -/
structure Permissions (h : Heap a) (o : OpenSlots) (r : Roots) : Prop where
  borrow : ∀ i ∈ r.borrowed,
    i ∈ r.owned ∨ (∃ j c b v, h[j]? = some c ∧ c.live ∧ c.object.fields[b]? = some v ∧
      o j b = false ∧ pointsTo v i) ∨
      ∃ c, h[i]? = some c ∧ c.live ∧ (c.persistent ∨ c.frozen)
  openSlot : ∀ i j, o i j → r.owned.count i = 1 ∧ slotCount h o i = 0 ∧
    i ∉ r.borrowed ∧ ∀ c, h[i]? = some c → c.persistent = false ∧ c.frozen = false ∧
      ∃ x, c.object = .ctor x ∧ Openable x j

theorem Permissions.reserved (perm : Permissions h o r) : Reserved o r.shares := by
  intro i ne
  apply Classical.byContradiction; intro z
  apply ne; intro j
  by_cases e : o i j
  · have := (perm.openSlot i j e).1
    simp [Roots.shares,this] at z
  · simp_all

def Globals (rt : Runtime a) : Prop :=
  ∀ p ∈ rt.globals, ∀ l, pointsTo p.2 l → Permanent rt.heap l

theorem Account.ownership (acc : Account m rt.heap o r.shares) (fo : Forest rt.heap o)
    (rights : Permissions rt.heap o r) (gl : Globals rt) : Ownership m rt r o := by
  have owned : ∀ i ∈ r.owned, LiveAt rt.heap i := fun i mem =>
    acc.liveAt (Nat.add_pos_left (List.count_pos_iff.mpr mem) _)
  have loan (i) (hi : i ∈ r.borrowed) : ∃ c, rt.heap[i]? = some c ∧ c.live ∧
      (i ∈ r.owned ∨ slotCount rt.heap o i > 0 ∨ c.persistent ∨ c.frozen) := by
    rcases rights.borrow i hi with mem | ⟨j,c,b,v,e,lc,ev,cl,ptr⟩ | ⟨c,e,lc,per⟩
    · obtain ⟨c,e,lc⟩ := owned i mem; exact ⟨c,e,lc,.inl mem⟩
    · have pos := edge_count e lc ev cl ptr
      obtain ⟨d,ed,ld⟩ := acc.liveAt (Nat.add_pos_right _ pos)
      exact ⟨d,ed,ld,.inr (.inl pos)⟩
    · exact ⟨c,e,lc,.inr (.inr per)⟩
  refine ⟨?_,?_,gl,fun _ _ e lc => acc.atCell e lc,?_,?_⟩
  · intro i hi
    rcases List.mem_append.mp hi with hm | hb
    · exact owned i hm
    obtain ⟨c,e,lc,_⟩ := loan i hb; exact ⟨c,e,lc⟩
  · intro i hi; obtain ⟨c,e,_,back⟩ := loan i hi; exact ⟨c,e,back⟩
  · intro i j atSlot
    obtain ⟨one,zero,unloaned,slot⟩ := rights.openSlot i j atSlot
    have mem := List.count_pos_iff.mp (show 0 < r.owned.count i by omega)
    obtain ⟨c,e,lc⟩ := owned i mem
    obtain ⟨hp,hf,x,obj,bound⟩ := slot c e
    have rc := (acc.atCell e lc).2
    simp [ValidRC,hp,hf,Roots.shares,one,zero] at rc
    exact ⟨c,x,e,by simp [HeapCell.exclusive,lc,hp,hf,rc],unloaned,mem,obj,bound⟩
  · obtain ⟨rank,edges⟩ := fo
    refine ⟨rank,fun i c j v l e lc ev cl ptr => ?_⟩
    obtain ⟨d,ed,ld⟩ := acc.liveAt (Nat.add_pos_right _ (edge_count e lc ev cl ptr))
    obtain ⟨lt,per⟩ := edges i c j v l e lc ev cl ptr
    refine ⟨d,ed,ld,lt,fun pc => ?_⟩
    obtain ⟨x,ex,_,px⟩ := per pc
    rw [ed] at ex; cases ex; exact px

/-- Structural subgraph for operations that keep or remove existing edges.
A surviving location has unchanged contents. Global edges cannot disappear. -/
structure Subgraph (h k : Heap a) : Prop where
  perm : ∀ l, Permanent h l → Permanent k l
  back : ∀ (i : Nat) (d : HeapCell a), k[i]? = some d → d.live →
    ∃ c : HeapCell a, h[i]? = some c ∧ c.live ∧ d.object = c.object ∧ d.persistent = c.persistent

theorem Subgraph.refl (h : Heap a) : Subgraph h h :=
  ⟨fun _ e => e,fun _ c e lc => ⟨c,e,lc,rfl,rfl⟩⟩

theorem Subgraph.trans (x : Subgraph h k) (y : Subgraph k t) : Subgraph h t := by
  refine ⟨fun l e => y.perm l (x.perm l e),fun i c e lc => ?_⟩
  obtain ⟨d,ed,ld,obj,pe⟩ := y.back i c e lc
  obtain ⟨b,eb,lb,ob,pb⟩ := x.back i d ed ld
  exact ⟨b,eb,lb,obj.trans ob,pe.trans pb⟩

theorem Subgraph.forest (sg : Subgraph h k) (fo : Forest h o) : Forest k o := by
  obtain ⟨rank,edges⟩ := fo
  refine ⟨rank,fun i c j v l e lc ev cl ptr => ?_⟩
  obtain ⟨d,ed,ld,ob,pe⟩ := sg.back i c e lc
  rw [ob] at ev
  obtain ⟨lt,p⟩ := edges i d j v l ed ld ev cl ptr
  exact ⟨lt,fun pc => sg.perm l (p (pe ▸ pc))⟩

theorem Subgraph.set (old : h[i]? = some c) (lc : c.live)
    (preserve : c.persistent → d.persistent ∧ d.live)
    (same : d.live → d.object = c.object ∧ d.persistent = c.persistent) :
    Subgraph h (h.setIfInBounds i d) := by
  have lt := (Array.getElem?_eq_some_iff.mp old).choose
  constructor
  · intro l perm
    obtain ⟨b,e,lb,pb⟩ := perm
    by_cases eq : i = l
    · subst l; rw [old] at e; cases e
      exact ⟨d,by simp [lt],(preserve pb).2,(preserve pb).1⟩
    exact ⟨b,by simpa [Array.getElem?_setIfInBounds,eq],lb,pb⟩
  · intro l b e lb
    rw [Array.getElem?_setIfInBounds] at e
    split at e
    next eq =>
      subst l; cases e
      exact ⟨c,old,lc,same lb⟩
    · exact ⟨b,e,lb,rfl,rfl⟩

theorem Subgraph.retain_run {v : Value a} {n check} (run : retains h v n check = .ok k) :
    Subgraph h k := by
  unfold retains at run
  obtain ⟨_,_,run⟩ := bind_ok run
  cases v with
  | scalar => contradiction
  | erased => obtain ⟨_,_,e⟩ := bind_ok run; cases e; exact .refl h
  | object ref =>
    cases ref with
    | tagged => obtain ⟨_,_,e⟩ := bind_ok run; cases e; exact .refl h
    | heap i =>
      obtain ⟨c,e,endEq⟩ := bind_ok run
      obtain ⟨old,lc⟩ := live_ok e
      cases endEq
      apply Subgraph.set old lc <;> unfold HeapCell.retain <;> split <;>
        first | (solve | simp [lc]) | (split <;> simp [lc])

theorem Subgraph.release_at {v : Value a} {depth : Nat} (run : releaseAt depth h v = .ok k) :
    Subgraph h k := by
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
        obtain ⟨old,lc⟩ := live_ok e
        dsimp only at run
        split at run
        · cases run; exact .refl h
        next normal =>
          obtain ⟨_,_,run⟩ := bind_ok run
          simp only [Bool.or_eq_true,not_or,Bool.not_eq_true] at normal
          split at run
          · cases run
            apply Subgraph.set old lc <;> simp [lc]
          · exact fold_ok (P := Subgraph h) (fun _ _ _ sg step => sg.trans (ih step))
              (Subgraph.set old lc (by simp [normal.1]) (by simp)) run

theorem Subgraph.release_run {v : Value a} {check : Bool} {known : Option Nat}
    (run : release h v check known = .ok k) : Subgraph h k := by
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

def Sealed (h : Heap a) (c : HeapCell a) : Prop :=
  ∀ v ∈ c.object.fields.toList, ∀ l, pointsTo v l → Permanent h l

/-- Newly permanent cells have permanent children. Marking the parent
before visiting children handles sharing without traversing it twice. -/
structure Marked (h k : Heap a) : Prop where
  perm : ∀ i, Permanent h i → Permanent k i
  back : ∀ (i : Nat) (d : HeapCell a), k[i]? = some d → d.live →
    ∃ c : HeapCell a, h[i]? = some c ∧ c.live ∧ d.object = c.object ∧
      (d.persistent → c.persistent ∨ Sealed k d)

theorem Marked.refl (h : Heap a) : Marked h h :=
  ⟨fun _ e => e,fun _ c e lc => ⟨c,e,lc,rfl,fun p => .inl p⟩⟩

theorem Marked.trans (x : Marked h k) (y : Marked k t) : Marked h t := by
  refine ⟨fun l e => y.perm l (x.perm l e),fun i c e lc => ?_⟩
  obtain ⟨d,ed,ld,obj,pe⟩ := y.back i c e lc
  obtain ⟨b,eb,lb,ob,pb⟩ := x.back i d ed ld
  refine ⟨b,eb,lb,obj.trans ob,fun pc => ?_⟩
  rcases pe pc with pd | done
  · rcases pb pd with prev | children
    · exact .inl prev
    exact .inr fun v mem l ptr => y.perm l (children v (obj ▸ mem) l ptr)
  · exact .inr done

theorem Marked.forest (mark : Marked h k) (fo : Forest h o) : Forest k o := by
  obtain ⟨rank,edges⟩ := fo
  refine ⟨rank,fun i c j v l e lc ev cl ptr => ?_⟩
  obtain ⟨d,ed,ld,ob,pe⟩ := mark.back i c e lc
  obtain ⟨lt,p⟩ := edges i d j v l ed ld (ob ▸ ev) cl ptr
  refine ⟨lt,fun pc => ?_⟩
  rcases pe pc with prev | done
  · exact mark.perm l (p prev)
  · exact done v (List.mem_iff_getElem?.mpr ⟨j,by simpa⟩) l ptr

theorem Marked.persist_at {v : Value a} {depth : Nat} (run : persistAt depth h v = .ok k) :
    Marked h k ∧ ∀ l, pointsTo v l → Permanent k l := by
  induction depth generalizing v h k with
  | zero =>
    cases v with
    | object ref => cases ref <;> first | contradiction | (cases run; exact ⟨.refl h,by simp [pointsTo,Value.loc?]⟩)
    | _ => cases run; exact ⟨.refl h,by simp [pointsTo,Value.loc?]⟩
  | succ n ih =>
    cases v with
    | erased | scalar => cases run; exact ⟨.refl h,by simp [pointsTo,Value.loc?]⟩
    | object ref =>
      cases ref with
      | tagged => cases run; exact ⟨.refl h,by simp [pointsTo,Value.loc?]⟩
      | heap i =>
        rw [persistAt] at run
        obtain ⟨c,e,run⟩ := bind_ok run
        obtain ⟨old,lc⟩ := live_ok e
        dsimp only at run
        split at run
        next perm =>
          cases run
          refine ⟨.refl h,fun j pt => ?_⟩
          simp [pointsTo,Value.loc?] at pt; subst j; exact ⟨_,old,lc,perm⟩
        next notPerm =>
          let d := { c with persistent := true, rc := 0, frozen := false }
          let start := h.setIfInBounds i d
          have lt := (Array.getElem?_eq_some_iff.mp old).choose
          have children {h' k' : Heap a} {xs : List (Value a)}
              (work : xs.foldlM (persistAt n) h' = .ok k') :
              Marked h' k' ∧ ∀ w ∈ xs, ∀ j, pointsTo w j → Permanent k' j := by
            induction xs generalizing h' with
            | nil => cases work; exact ⟨.refl _,by simp⟩
            | cons x xs rest =>
              rw [List.foldlM_cons] at work
              obtain ⟨_,first,tail⟩ := bind_ok work
              obtain ⟨m1,p1⟩ := ih first
              obtain ⟨m2,p2⟩ := rest tail
              refine ⟨m1.trans m2,fun w mem j pt => ?_⟩
              rcases List.mem_cons.mp mem with rfl | member
              · exact m2.perm _ (p1 _ pt)
              exact p2 _ member _ pt
          rw [← Array.foldlM_toList] at run
          obtain ⟨mark,sealed⟩ := children (h' := start) run
          have root : Permanent k i := mark.perm i ⟨d,by simp [start,lt],lc,rfl⟩
          refine ⟨⟨?_,?_⟩,fun j pt => ?_⟩
          · intro j perm
            by_cases eq : i = j
            · exact eq ▸ root
            obtain ⟨b,eb,lb,pb⟩ := perm
            exact mark.perm j ⟨b,by simp [start,eq,eb],lb,pb⟩
          · intro j b eb lb
            obtain ⟨z,ez,lz,obj,pe⟩ := mark.back j b eb lb
            change (h.setIfInBounds i d)[j]? = some z at ez
            by_cases eq : i = j
            · subst j
              simp [lt] at ez
              subst z
              refine ⟨c,old,lc,obj,fun _ => .inr ?_⟩
              unfold Sealed; rw [obj]; exact sealed
            simp [eq] at ez
            exact ⟨z,ez,lz,obj,pe⟩
          · simp [pointsTo,Value.loc?] at pt; exact pt ▸ root
end Fir.LeanIR.Spec
