module

public import Fir.LeanIR.Spec.Ownership.Args
public import Fir.LeanIR.Spec.Proofs.OpenCells

/-!
# Kept cells and the anchors of loans

A body and the frames below it list cells with their fields. A step may change the counts of these cells but not their
fields. A loan is justified by a path from an owner through closed fields of listed cells. So the reason for a loan does
not mention the heap, and it survives each step that keeps the owner.
-/

@[expose] public section

set_option autoImplicit false

namespace Fir.LeanIR.Spec.RC
open Lean Lean.Compiler
variable {a : WordSize} {m : Module} {h g l : Heap a} {o : OpenSlots}

structure Cell (a : WordSize) where
  loc : Location
  fields : Array (Value a)
  ctor : Bool

abbrev Cells (a : WordSize) := List (Cell a)

def Cell.At (h : Heap a) (c : Cell a) : Prop :=
  ∃ d : HeapCell a, h[c.loc]? = some d ∧ d.object.fields = c.fields ∧ (c.ctor = true → ∃ b, d.object = .ctor b)

def Kept (h : Heap a) (F : Cells a) : Prop := ∀ c ∈ F, c.At h

theorem Kept.move {F : Cells a} (kept : Kept h F) (same : SameFields h g) : Kept g F := by
  intro c mem
  obtain ⟨d,old,fields,ctor⟩ := kept c mem
  obtain ⟨e,new,eq,shape⟩ := same _ d old
  exact ⟨e,new,eq.trans fields,fun is => shape (ctor is)⟩

/-- A path from an owner through closed fields of listed cells. -/
inductive Anchored (F : Cells a) (O : List Location) (o : OpenSlots) : Location → Prop where
  | own {i} : i ∈ O → Anchored F O o i
  | field {c b v i} : c ∈ F → Anchored F O o c.loc → c.fields[b]? = some v → o c.loc b = false →
      pointsTo v i → Anchored F O o i

variable {F G : Cells a} {O P : List Location} {i : Location}

theorem Anchored.mono (path : Anchored F O o i) (cells : ∀ c ∈ F, c ∈ G) (own : ∀ i ∈ O, i ∈ P) :
    Anchored G P o i := by
  induction path with
  | own mem => exact .own (own _ mem)
  | field mem _ field shut pt ih => exact .field (cells _ mem) ih field shut pt

/-- With exact counts an anchored cell is live, and each path is one of the heap. -/
theorem Anchored.caller {r : Shares} {s : Roots} (path : Anchored F O o i) (ok : Maintained m h o r) (kept : Kept h F)
    (live : ∀ i ∈ O, LiveAt h i) (sub : ∀ i ∈ O, i ∈ s.owned) :
    CallerOwned h o s i ∧ Backed h s i ∧ LiveAt h i := by
  induction path with
  | own mem => exact ⟨.own (sub _ mem),.own (sub _ mem),live _ mem⟩
  | field mem _ field shut pt ih =>
    obtain ⟨one,two,d,e,ld⟩ := ih
    obtain ⟨d',e',eq,_⟩ := kept _ mem
    rw [e] at e'; cases e'
    rw [← eq] at field
    exact ⟨.field one e ld field shut pt,.field two e ld field pt,
      ok.account.liveAt (Nat.add_pos_right _ (edge_count e ld field shut pt))⟩

open Classical in
/-- The cells that the owners reach. Only these are kept across a call. -/
noncomputable def trim (F : Cells a) (O : List Location) (o : OpenSlots) : Cells a :=
  F.filter fun c => decide (Anchored F O o c.loc)

theorem trim_sub : ∀ c ∈ trim F O o, c ∈ F := fun _ mem => (List.mem_filter.mp mem).1

theorem Anchored.trim (path : Anchored F O o i) : Anchored (trim F O o) O o i := by
  induction path with
  | own mem => exact .own mem
  | field mem path field shut pt ih =>
    exact .field (List.mem_filter.mpr ⟨mem,by simpa using path⟩) ih field shut pt

theorem trim_anchored : ∀ c ∈ trim F O o, Anchored (trim F O o) O o c.loc := fun _ mem =>
  Anchored.trim (by simpa using (List.mem_filter.mp mem).2)

/-! ### Facts

Why a name may be a loan, in terms of the names of the body. -/

local instance : DecidableEq FVarId := fun x y => decidable_of_iff (x == y) beq_iff_eq

inductive Origin where
  /-- The caller lent it. -/
  | frame
  /-- The value of another name. -/
  | alias (parent : FVarId)
  | slot (parent : FVarId) (j : Nat)
  /-- Some element of an array, or the default of the read. -/
  | element (parent : FVarId) (fallback : Option FVarId)
  /-- The value of another name, which is a constructor on the heap. The number of its fields may be known. -/
  | built (parent : FVarId) (size : Option Nat)
  deriving DecidableEq

/-- The names that must be readable for the loan. -/
def Origin.needs : Origin → List FVarId
  | .frame => []
  | .alias p | .slot p _ | .built p _ => [p]
  | .element p d => p :: d.toList

structure Fact where
  name : FVarId
  origin : Origin
  deriving DecidableEq

abbrev Facts := List Fact

def Origin.Holds (F : Cells a) (low : Location → Prop) (E : Env a) (w : Value a) : Origin → Prop
  | .frame => ∀ i, pointsTo w i → low i
  | .alias p => E.lookup p = some w
  | .slot p j => ∃ c ∈ F, E.lookup p = some (.object (.heap c.loc)) ∧ c.ctor = true ∧ c.fields[j]? = some w
  | .element p d => w.loc? = none ∨ (∃ y, d = some y ∧ E.lookup y = some w) ∨
      ∃ c ∈ F, ∃ j : Nat, E.lookup p = some (.object (.heap c.loc)) ∧ c.fields[j]? = some w
  | .built p size => ∃ c ∈ F, E.lookup p = some w ∧ w = .object (.heap c.loc) ∧ c.ctor = true ∧
      ∀ n ∈ size, c.fields.size = n

def Facts.Hold (F : Cells a) (low : Location → Prop) (E : Env a) (fs : Facts) : Prop :=
  ∀ f ∈ fs, ∃ w, E.lookup f.name = some w ∧ f.origin.Holds F low E w

/-- The facts that do not mention `z`. -/
def prune (fs : Facts) (z : FVarId) : Facts := fs.filter fun f => f.name != z && !f.origin.needs.contains z

theorem mem_prune {fs : Facts} {z : FVarId} {f : Fact} :
    f ∈ prune fs z ↔ f ∈ fs ∧ f.name ≠ z ∧ ∀ p ∈ f.origin.needs, p ≠ z := by
  simp only [prune,List.mem_filter,Bool.and_eq_true,bne_iff_ne,ne_eq,Bool.not_eq_true',List.contains_eq_mem,
    decide_eq_false_iff_not]
  exact ⟨fun ⟨x,y,w⟩ => ⟨x,y,fun p mem eq => w (eq ▸ mem)⟩,fun ⟨x,y,w⟩ => ⟨x,y,fun mem => w _ mem rfl⟩⟩

variable {low : Location → Prop} {E E' : Env a} {fs : Facts}

theorem Origin.Holds.env {q : Origin} {w : Value a} (holds : q.Holds F low E w)
    (look : ∀ p ∈ q.needs, ∀ u, E.lookup p = some u → E'.lookup p = some u) : q.Holds F low E' w := by
  cases q with
  | frame => exact holds
  | alias p => exact look p (by simp [Origin.needs]) _ holds
  | slot p j =>
    obtain ⟨c,mem,par,rest⟩ := holds
    exact ⟨c,mem,look p (by simp [Origin.needs]) _ par,rest⟩
  | element p d =>
    rcases holds with none | ⟨y,rfl,get⟩ | ⟨c,mem,j,par,rest⟩
    · exact .inl none
    · exact .inr (.inl ⟨y,rfl,look y (by simp [Origin.needs]) _ get⟩)
    · exact .inr (.inr ⟨c,mem,j,look p (by simp [Origin.needs]) _ par,rest⟩)
  | built p size =>
    obtain ⟨c,mem,par,rest⟩ := holds
    exact ⟨c,mem,look p (by simp [Origin.needs]) _ par,rest⟩

theorem Facts.Hold.cells (facts : fs.Hold F low E) (sub : ∀ c ∈ F, c ∈ G) : fs.Hold G low E := by
  intro f mem
  obtain ⟨w,name,holds⟩ := facts f mem
  refine ⟨w,name,?_⟩
  revert holds
  cases f.origin with
  | frame | alias => exact id
  | slot | built => exact fun ⟨c,mem,rest⟩ => ⟨c,sub c mem,rest⟩
  | element => exact .imp_right (.imp_right fun ⟨c,mem,rest⟩ => ⟨c,sub c mem,rest⟩)

theorem Facts.Hold.sub {gs : Facts} (facts : fs.Hold F low E) (sub : ∀ f ∈ gs, f ∈ fs) : gs.Hold F low E :=
  fun f mem => facts f (sub f mem)

theorem lookup_ne {z y : FVarId} {v : Value a} (ne : y ≠ z) : List.lookup y ((z,v) :: E) = E.lookup y := by
  simp [List.lookup,beq_eq_false_iff_ne.mpr ne]

theorem Facts.Hold.push (facts : fs.Hold F low E) (z : FVarId) (v : Value a) :
    (prune fs z).Hold F low ((z,v) :: E) := by
  intro f mem
  obtain ⟨mem,name,needs⟩ := mem_prune.mp mem
  obtain ⟨w,look,holds⟩ := facts f mem
  exact ⟨w,(lookup_ne name).trans look,holds.env fun p mem u get => (lookup_ne (needs p mem)).trans get⟩

theorem Facts.Hold.pop {z : FVarId} {v : Value a} (facts : fs.Hold F low ((z,v) :: E)) :
    (prune fs z).Hold F low E := by
  intro f mem
  obtain ⟨mem,name,needs⟩ := mem_prune.mp mem
  obtain ⟨w,look,holds⟩ := facts f mem
  exact ⟨w,(lookup_ne name).symm.trans look,holds.env fun p mem u get => (lookup_ne (needs p mem)).symm.trans get⟩

/-- `y` is another name than `z` and can be read. -/
def readable (z : FVarId) (Γ : Context) (y : FVarId) : Bool := y != z && (access .read y Γ).isSome

def lentBy (fs : Facts) (z : FVarId) (Γ : Context) : Bool :=
  fs.any fun f => f.name == z && f.origin.needs.all (readable z Γ)

/-- Each loan still has a reason in the older bindings. -/
def steady (fs : Facts) : Context → Bool
  | [] => true
  | b :: Γ => steady (prune fs b.name) Γ && match b.role with
    | .loan _ => lentBy fs b.name Γ
    | _ => true

def lapse : Role → Role
  | .loan 0 => .moved
  | .loan (n+1) => .own n
  | r => r

/-- End the loans without a reason. The check compares the result with `steady`. -/
def refresh (fs : Facts) : Context → Context
  | [] => []
  | b :: Γ =>
    let rest := refresh (prune fs b.name) Γ
    (if lentBy fs b.name rest then b else {b with role := lapse b.role}) :: rest

/-- Only the owners that a name can reach count here: not those of the caller, and no open object. -/
theorem steady_strict {base frame : List Location} {Γ : Context} {γ : Locals a} (model : Models base Γ γ)
    (ok : steady fs Γ) (facts : fs.Hold F low (env γ))
    (sub : ∀ i, frame.count i + hollows γ i < (locals γ frame).owned.count i → i ∈ O)
    (shut : ∀ f ∈ fs, ∀ p ∈ f.origin.needs, ∀ u, Reads p u γ → ∀ i, pointsTo u i → Anchored F O o i → Closed o i)
    (below : ∀ i, low i → Anchored F O o i) : ∀ i ∈ (locals γ frame).borrowed, Anchored F O o i := by
  induction model generalizing fs with
  | nil => simp [locals]
  | @cons z v t r Γ γ ty grant model ih =>
    simp only [steady,Bool.and_eq_true] at ok
    have old := ih ok.1 facts.pop
      (fun i more => sub i (by
        rw [show (⟨z,v,r⟩ :: γ : Locals a) = [⟨z,v,r⟩] ++ γ from rfl,hollows_append]
        have := countLocals [⟨z,v,r⟩] (locals γ frame).owned i
        rw [show (locals ([⟨z,v,r⟩] ++ γ) frame).owned = (locals [⟨z,v,r⟩] (locals γ frame).owned).owned from by
          cases r <;> cases e : v.loc? <;> simp [locals,e]]
        omega))
      (fun f mem p need u read => by
        obtain ⟨mem,_,needs⟩ := mem_prune.mp mem
        exact shut f mem p need u (.there (Ne.symm (needs p need)) read))
    intro i mem
    have split : i ∈ (locals γ frame).borrowed ∨ (∃ n, r = .loan n) ∧ pointsTo v i := by
      cases r with
      | loan n =>
        cases e : v.loc? <;> simp only [locals,e] at mem
        · exact .inl mem
        · rcases List.mem_cons.mp mem with rfl | mem
          · exact .inr ⟨⟨n,rfl⟩,e⟩
          · exact .inl mem
      | _ => left; cases e : v.loc? <;> simpa [locals,e] using mem
    rcases split with mem | ⟨⟨n,rfl⟩,pt⟩
    · exact old i mem
    simp only [lentBy,List.any_eq_true,Bool.and_eq_true,beq_iff_eq,List.all_eq_true] at ok
    clear mem
    obtain ⟨_,f,mem,name,needs⟩ := ok
    obtain ⟨w,look,holds⟩ := facts f mem
    have val : w = v := by
      rw [name] at look; simpa [env,List.lookup] using look.symm
    subst val
    have seen : ∀ p ∈ f.origin.needs, ∀ u, List.lookup p (env (⟨z,w,.loan n⟩ :: γ)) = some u →
        ∀ j, pointsTo u j → Anchored F O o j ∧ Closed o j := by
      intro p need u get j pt
      have here := needs p need
      simp only [readable,Bool.and_eq_true,bne_iff_ne,ne_eq] at here
      obtain ⟨⟨q,E⟩,use⟩ := Option.isSome_iff_exists.mp here.2
      obtain ⟨u',_,read,_⟩ := access_sound model use
      have same := (lookup_ne here.1).symm.trans get
      have value : List.lookup p (env γ) = some u' := lookup read
      cases value.symm.trans same
      suffices path : Anchored F O o j from ⟨path,shut f mem p need _ (.there (Ne.symm here.1) read) j pt path⟩
      rcases reads_root (l := frame) read pt with loan | more
      · exact old j loan
      · refine .own (sub j ?_)
        rw [show (⟨z,w,.loan n⟩ :: γ : Locals a) = [⟨z,w,.loan n⟩] ++ γ from rfl,hollows_append]
        have := countLocals [⟨z,w,.loan n⟩] (locals γ frame).owned j
        rw [show (locals ([⟨z,w,.loan n⟩] ++ γ) frame).owned = (locals [⟨z,w,.loan n⟩] (locals γ frame).owned).owned from by
          cases e : w.loc? <;> simp [locals,e]]
        omega
    generalize f.origin = q at holds seen
    cases q with
    | frame => exact below i (holds i pt)
    | alias p => exact (seen p (by simp [Origin.needs]) _ holds i pt).1
    | slot p j =>
      obtain ⟨c,cell,par,_,field⟩ := holds
      obtain ⟨path,closed⟩ := seen p (by simp [Origin.needs]) _ par c.loc rfl
      exact .field cell path field (closed j) pt
    | element p d =>
      rcases holds with none | ⟨y,rfl,get⟩ | ⟨c,cell,j,par,field⟩
      · rw [show w.loc? = some i from pt] at none; contradiction
      · exact (seen y (by simp [Origin.needs]) _ get i pt).1
      · obtain ⟨path,closed⟩ := seen p (by simp [Origin.needs]) _ par c.loc rfl
        exact .field cell path field (closed j) pt
    | built p size =>
      obtain ⟨_,_,get,_⟩ := holds
      exact (seen p (by simp [Origin.needs]) _ get i pt).1

theorem steady_anchored {base frame : List Location} {Γ : Context} {γ : Locals a} (model : Models base Γ γ)
    (ok : steady fs Γ) (facts : fs.Hold F low (env γ)) (sub : ∀ i ∈ (locals γ frame).owned, i ∈ O)
    (shut : ∀ f ∈ fs, ∀ p ∈ f.origin.needs, ∀ u, Reads p u γ → ∀ i, pointsTo u i → Closed o i)
    (below : ∀ i, low i → Anchored F O o i) : ∀ i ∈ (locals γ frame).borrowed, Anchored F O o i :=
  steady_strict model ok facts (fun i more => sub i (List.count_pos_iff.mp (by omega)))
    (fun f mem p need u read i pt _ => shut f mem p need u read i pt) below

/-- The caller lent the values of borrowed parameters. -/
def paramFacts (ps : List Param) (fs : Facts := []) : Facts :=
  ps.foldl (fun fs p => (if p.borrow then [⟨p.fvarId,.frame⟩] else []) ++ prune fs p.fvarId) fs

theorem actuals_borrowed {ps : List Param} {vs : List (Value a)} {r : Roots} {i : Location}
    (mem : i ∈ r.borrowed) : i ∈ (actuals ps vs r).borrowed := by
  unfold actuals
  generalize ps.zip vs = xs
  induction xs generalizing r with
  | nil => exact mem
  | cons h xs ih =>
    apply ih
    cases e : h.2.loc? <;> cases br : h.1.borrow <;> simp [Roots.add,e,br,mem]

theorem Inputs.facts {ps : List Param} {vs : List (Value a)} (ok : Inputs ps vs) (facts : fs.Hold F low E)
    {r : Roots} (back : ∀ i ∈ (actuals ps vs r).borrowed, low i) :
    (paramFacts ps fs).Hold F low ((pairs ps vs).reverse ++ E) := by
  induction ok generalizing fs E r with
  | nil => exact facts
  | @cons p v t ps vs ty val tail ih =>
    have next : ((if p.borrow then [⟨p.fvarId,.frame⟩] else []) ++ prune fs p.fvarId : Facts).Hold F low
        ((p.fvarId,v) :: E) := by
      intro f mem
      rcases List.mem_append.mp mem with here | old
      · cases br : p.borrow <;> simp [br] at here
        subst here
        refine ⟨v,by simp,fun i pt => back i ?_⟩
        exact actuals_borrowed (r := r.add v p.borrow) (by simp [Roots.add,br,show v.loc? = some i from pt])
      · exact facts.push _ _ f old
    have := ih next (r := r.add v p.borrow) back
    simpa [pairs,paramFacts] using this

/-- The name is bound and not moved. An object with open slots is present. -/
def present (Γ : Context) (x : FVarId) : Bool :=
  match Γ.find? (·.name == x) with
  | some b => b.role != .moved
  | none => false

theorem present_root {base frame : List Location} {Γ : Context} {γ : Locals a} {x : FVarId} (model : Models base Γ γ)
    (here : present Γ x) : ∃ v, (env γ).lookup x = some v ∧
      ∀ i, pointsTo v i → i ∈ (locals γ frame).owned ++ (locals γ frame).borrowed := by
  induction model with
  | nil => simp [present] at here
  | @cons z v t r Γ γ ty grant model ih =>
    by_cases same : z = x
    · subst same
      refine ⟨v,by simp [env],fun i pt => ?_⟩
      simp [present] at here
      cases r <;> simp [locals,show v.loc? = some i from pt] at here ⊢
    · obtain ⟨w,look,root⟩ := ih (by simpa [present,List.find?,beq_eq_false_iff_ne.mpr same] using here)
      refine ⟨w,(lookup_ne (Ne.symm same)).trans look,fun i pt => ?_⟩
      have := root i pt
      cases r <;> cases e : v.loc? <;> simp [locals,e] at this ⊢ <;> grind

/-- The facts whose names still hold their values after a call. -/
def survive (Γ : Context) (fs : Facts) : Facts := fs.filter fun f => f.origin.needs.all (present Γ)

theorem Facts.Hold.trim {base frame : List Location} {Γ : Context} {γ : Locals a} (model : Models base Γ γ)
    (facts : fs.Hold F low (env γ))
    (path : ∀ i ∈ (locals γ frame).owned ++ (locals γ frame).borrowed, Anchored F O o i) :
    (survive Γ fs).Hold (RC.trim F O o) low (env γ) := by
  intro f mem
  obtain ⟨mem,needs⟩ := List.mem_filter.mp mem
  obtain ⟨w,look,holds⟩ := facts f mem
  refine ⟨w,look,?_⟩
  have keep : ∀ c ∈ F, ∀ p ∈ f.origin.needs, (env γ).lookup p = some (.object (.heap c.loc)) →
      c ∈ RC.trim F O o := by
    intro c mem p need get
    obtain ⟨v,at_,root⟩ := present_root (frame := frame) model (List.all_eq_true.mp needs p need)
    rw [at_] at get; cases get
    exact List.mem_filter.mpr ⟨mem,by simpa using path _ (root c.loc rfl)⟩
  revert holds keep
  cases f.origin with
  | frame | alias => exact fun holds _ => holds
  | slot => exact fun ⟨c,mem,get,rest⟩ keep => ⟨c,keep c mem _ (by simp [Origin.needs]) get,get,rest⟩
  | built => exact fun ⟨c,mem,get,eq,rest⟩ keep => ⟨c,keep c mem _ (by simp [Origin.needs]) (eq ▸ get),get,eq,rest⟩
  | element =>
    exact fun holds keep => holds.imp_right (.imp_right fun ⟨c,mem,j,get,rest⟩ =>
      ⟨c,keep c mem _ (by simp [Origin.needs]) get,j,get,rest⟩)

/-- The type of a name that nothing reads any more. -/
def fadeType (t : ImpureType) : ImpureType := if t.isObjectField then .tobject else t

/-- End a loan, or put a name that nothing reads any more into its normal form. This changes no count. -/
def Reg.fade (b : Reg) : Reg :=
  match b.role with
  | .loan (n+1) => {b with role := .own n}
  | .loan 0 | .moved => ⟨b.name,fadeType b.type,.moved⟩
  | .flag _ => {b with role := .own 0}
  | .own 0 => if b.type = .erased then ⟨b.name,.tobject,.moved⟩ else b
  | _ => b

def forget : List Bool → Context → Context
  | true :: bs, b :: Γ => b.fade :: forget bs Γ
  | false :: bs, b :: Γ => b :: forget bs Γ
  | _, Γ => Γ

theorem fade_type {v : Value a} {t : ImpureType} (ty : HasType v t) : HasType v (fadeType t) := by
  unfold fadeType
  split
  next h => exact ty.widen (.inr ⟨rfl,h⟩)
  · exact ty

theorem HasType.erased_eq {v : Value a} {t : ImpureType} (ok : HasType v t) (ty : t = .erased ∨ t = .void) :
    v = .erased := by
  unfold HasType checkedValue at ok
  split at ok
  · obtain ⟨_,_,eq⟩ := bind_ok ok
    cases eq; rfl
  · rcases ty with rfl | rfl <;> contradiction

theorem Reg.fade_ok {base : List Location} {z : FVarId} {t : ImpureType} {r : Role} {v : Value a} (ty : HasType v t)
    (grant : Grant base v r) : ∃ u s, Reg.fade ⟨z,t,r⟩ = ⟨z,u,s⟩ ∧ HasType v u ∧ Grant base v s ∧
      (∀ γ : Locals a, holes (⟨z,v,s⟩ :: γ) = holes (⟨z,v,r⟩ :: γ)) ∧
      ∀ (γ : Locals a) frame, (locals (⟨z,v,s⟩ :: γ) frame).owned = (locals (⟨z,v,r⟩ :: γ) frame).owned ∧
        ∀ i ∈ (locals (⟨z,v,s⟩ :: γ) frame).borrowed, i ∈ (locals (⟨z,v,r⟩ :: γ) frame).borrowed := by
  rcases r with _ | (_|n) | (_|n) | js | f
  · exact ⟨_,_,rfl,fade_type ty,trivial,fun _ => rfl,fun _ _ => ⟨rfl,fun _ h => h⟩⟩
  · refine ⟨_,_,rfl,fade_type ty,trivial,fun _ => rfl,fun _ _ => ?_⟩
    cases e : v.loc? <;> simp [locals,e]
    exact fun _ h => .inr h
  · refine ⟨_,_,rfl,ty,trivial,fun _ => rfl,fun _ _ => ?_⟩
    cases e : v.loc? <;> simp [locals,e]
    exact fun _ h => .inr h
  · by_cases er : t = .erased
    · subst er
      obtain rfl := HasType.erased_eq ty (.inl rfl)
      exact ⟨.tobject,.moved,rfl,rfl,trivial,fun _ => rfl,fun _ _ => ⟨rfl,fun _ h => h⟩⟩
    · exact ⟨t,.own 0,by simp [Reg.fade,er],ty,trivial,fun _ => rfl,fun _ _ => ⟨rfl,fun _ h => h⟩⟩
  · exact ⟨_,_,rfl,ty,trivial,fun _ => rfl,fun _ _ => ⟨rfl,fun _ h => h⟩⟩
  · exact ⟨_,_,rfl,ty,grant,fun _ => rfl,fun _ _ => ⟨rfl,fun _ h => h⟩⟩
  · obtain rfl : v = shareFlag f := grant
    exact ⟨_,_,rfl,ty,trivial,fun _ => rfl,fun _ _ => ⟨rfl,fun _ h => h⟩⟩

theorem Models.forget {base : List Location} {Γ : Context} {γ : Locals a} (model : Models base Γ γ) (bs : List Bool) :
    ∃ δ, Models base (forget bs Γ) δ ∧ env δ = env γ ∧ holes δ = holes γ ∧
      ∀ frame, (locals δ frame).owned = (locals γ frame).owned ∧
        ∀ i ∈ (locals δ frame).borrowed, i ∈ (locals γ frame).borrowed := by
  induction model generalizing bs with
  | nil => cases bs with
    | nil => exact ⟨_,.nil,rfl,rfl,fun _ => ⟨rfl,fun _ h => h⟩⟩
    | cons b => cases b <;> exact ⟨_,.nil,rfl,rfl,fun _ => ⟨rfl,fun _ h => h⟩⟩
  | @cons z v t r Γ γ ty grant model ih =>
    match bs with
    | [] => exact ⟨_,.cons ty grant model,rfl,rfl,fun _ => ⟨rfl,fun _ h => h⟩⟩
    | b :: bs =>
      obtain ⟨δ,post,eq,still,roots⟩ := ih bs
      have same : holes (⟨z,v,r⟩ :: δ) = holes (⟨z,v,r⟩ :: γ) := by
        funext i j
        have := congrFun (congrFun still i) j
        unfold holes at this ⊢
        rw [List.any_cons,List.any_cons,this]
      have both : ∀ frame, (locals (⟨z,v,r⟩ :: δ) frame).owned = (locals (⟨z,v,r⟩ :: γ) frame).owned ∧
          ∀ i ∈ (locals (⟨z,v,r⟩ :: δ) frame).borrowed, i ∈ (locals (⟨z,v,r⟩ :: γ) frame).borrowed := by
        intro frame
        obtain ⟨own,loan⟩ := roots frame
        constructor
        · cases r <;> cases e : v.loc? <;> simp [locals,e,own]
        · intro i mem
          cases r <;> cases e : v.loc? <;> simp [locals,e] at mem ⊢ <;> grind
      cases b with
      | false => exact ⟨_,.cons ty grant post,congrArg ((z,v) :: ·) eq,same,both⟩
      | true =>
        obtain ⟨u,s,e,ty',grant',hol,rts⟩ := Reg.fade_ok (z := z) ty grant
        refine ⟨⟨z,v,s⟩ :: δ,?_,congrArg ((z,v) :: ·) eq,(hol δ).trans same,fun frame => ?_⟩
        · rw [RC.forget,e]; exact .cons ty' grant' post
        · exact ⟨(rts δ frame).1.trans (both frame).1,fun i mem => (both frame).2 i ((rts δ frame).2 i mem)⟩

end Fir.LeanIR.Spec.RC
