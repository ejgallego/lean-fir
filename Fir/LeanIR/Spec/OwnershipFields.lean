import Fir.LeanIR.Spec.OwnershipReuse

/-! A projected register carries a loan and zero or more retained shares.
The index of possible loans is separate from the actual reference counts.
Each path through the heap starts from a remaining share. At a boundary we
can forget the loans while keeping exactly the retained shares. -/
namespace Fir.LeanIR.Spec.RC.Fields
open Lean Lean.Compiler
variable {a : WordSize} {m : Module} {tier clo lax : Bool} {R : Assumptions a tier clo lax} {hold : List Location}
  {J : Sites} {d : LCNF.FunDecl .impure} {e : LCNF.LetDecl .impure}
  {x y : FVarId} {t u result : ImpureType} {k : Code} {Γ Δ : Context}
  {base fund frame : List Location} {γ δ σ : Locals a} {fr : List (Frame a)}
  {sc : Scope a} {rt : Runtime a} {cs : LCNF.Cases .impure}
  {fast : Bool} {tok flag : Param} {v : Value a} {h g : Heap a} {i : Nat}

def settle : Role → Role
  | .loan 0 => .moved
  | .loan (n+1) => .own n
  | r => r

theorem eq_of_model (model : Models fund Γ γ) (post : Models frame Γ δ) (eq : env δ = env γ) :
    δ = γ := by
  induction model generalizing δ with
  | nil => cases post; rfl
  | cons _ _ _ ih =>
    cases post with
    | cons _ _ more =>
      simp only [env,List.map_cons,List.cons.injEq,Prod.mk.injEq] at eq
      rw [ih more eq.2,eq.1.2]

/-- Only the prefix introduced by this segment borrows from local paths.
The suffix still has its original frame backing, even after a retain. -/
def Stable (frame : List Location) (n : Nat) (Γ : Context) (γ : Locals a) :=
  Models frame (Γ.drop n) (γ.drop n)

theorem Stable.accessed {n : Nat} {act : Action} (base : Stable frame n Γ γ)
    (model : Models fund Γ γ) (use : access act x Γ = some (t,Δ))
    (post : Models fund Δ δ) (same : env δ = env γ) : Stable frame n Δ δ := by
  induction model generalizing n Δ δ with
  | nil => contradiction
  | @cons y v u r Γ γ ty loan model ih =>
    cases n with
    | zero =>
      obtain ⟨_,_,_,_,out,eq,_⟩ := access_sound (show Models frame _ _ from base) use
      have sameOut := eq_of_model post out (eq.trans same.symm)
      subst_vars
      exact out
    | succ n =>
      by_cases h : x = y
      · subst y
        cases adj : adjust act u r with
        | none => simp [access,adj] at use
        | some s =>
          simp [access,adj] at use; obtain ⟨rfl,rfl⟩ := use
          cases post with
          | cons _ _ post =>
            simp only [env,List.map_cons,List.cons.injEq] at same
            simp only [Stable,List.drop_succ_cons,eq_of_model model post same.2]
            exact base
      · cases rest : access act x Γ with
        | none => simp [access,h,rest] at use
        | some pair =>
          obtain ⟨w,E⟩ := pair
          simp [access,h,rest] at use; obtain ⟨rfl,rfl⟩ := use
          cases post with
          | cons _ _ post =>
            simp only [env,List.map_cons,List.cons.injEq] at same
            exact ih (n := n) base rest post same.2

def close : Nat → Context → Context
  | 0, Γ => Γ
  | _+1, [] => []
  | n+1, b :: Γ => {b with role := settle b.role} :: close n Γ

theorem discharge {n : Nat} (model : Models fund Γ γ) (stable : Stable frame n Γ γ) :
    ∃ δ, Models frame (close n Γ) δ ∧ env δ = env γ ∧ Subreads γ δ ∧
      (locals δ frame).owned = (locals γ frame).owned := by
  induction model generalizing n with
  | nil => cases n <;> exact ⟨[],.nil,rfl,fun _ _ h => h,rfl⟩
  | @cons x v t r Γ γ ty _ _ ih =>
    cases n with
    | zero => exact ⟨_,stable,rfl,fun _ _ h => h,rfl⟩
    | succ n =>
      obtain ⟨δ,post,eq,sub,owned⟩ := ih (n := n) stable
      refine ⟨⟨x,v,settle r⟩::δ,.cons ty ?_ post,congrArg ((x,v)::·) eq,?_,?_⟩
      · rcases r with _ | (_|n) | n <;> exact fun h => h.elim
      · intro z w read
        cases read with
        | here live => exact .here (fun e => live (by rw [e]; rfl))
        | there ne prev => exact .there ne (sub _ _ prev)
      · rcases r with _ | (_|n) | n <;> cases e : v.loc? <;> simp [settle,locals,e,owned]

def Backing (h : Heap a) (roots fund : List Location) : Prop :=
  ∀ i ∈ fund, Backed h {owned := roots} i

/-- Heap object representations agree at every source slot. -/
def SameObjects (h g : Heap a) : Prop :=
  ∀ (i : Nat) {c : HeapCell a}, h[i]? = some c → ∃ d : HeapCell a, g[i]? = some d ∧ d.object = c.object

/-- Preserve object shape only along a protected caller graph. The target
also carries the same root path, so this relation composes across calls. -/
def RootFrame (h g : Heap a) (roots : List Location) : Prop :=
  ∀ (i : Location) {c : HeapCell a}, h[i]? = some c → Backed h {owned := roots} i →
    ∃ d : HeapCell a, g[i]? = some d ∧ d.object = c.object ∧ Backed g {owned := roots} i

/-- Calls made while a field store is pending may only receive values that
cannot reach the protected receiver through its open slots. -/
def NoOpenReceiver (h : Heap a) (o : OpenSlots) (xs : Array (Value a)) : Prop :=
  ∀ i, (∃ j, o i j) → ∀ l, Reachable h xs l → l ≠ i

theorem RootFrame.refl (h : Heap a) (roots : List Location) : RootFrame h h roots :=
  by intro i c old backed; exact ⟨c,old,rfl,backed⟩

theorem RootFrame.trans (first : RootFrame h g roots) (second : RootFrame g l roots) :
    RootFrame h l roots := by
  intro i c old backed
  obtain ⟨d,mid,shape,backedMid⟩ := first i old backed
  obtain ⟨e,last,shape',backedLast⟩ := second i mid backedMid
  exact ⟨e,last,shape'.trans shape,backedLast⟩

theorem RootFrame.push (h : Heap a) (fresh : HeapCell a) (roots : List Location) :
    RootFrame h (h.push fresh) roots := by
  intro i c old backed
  have keep {j : Location} {cell : HeapCell a} (get : h[j]? = some cell) :
      (h.push fresh)[j]? = some cell := by
    have ne := Nat.ne_of_lt (Array.getElem?_eq_some_iff.mp get).choose
    rw [Array.getElem?_push]; simp [ne,get]
  have shape : (h.push fresh)[i]? = some c := keep old
  have preserve : ∀ {j}, Backed h {owned := roots} j → Backed (h.push fresh) {owned := roots} j := by
    intro j path
    induction path with
    | own mem => exact .own mem
    | permanent per =>
      obtain ⟨cell,get,lc,persist⟩ := per
      exact .permanent ⟨cell,keep get,lc,persist⟩
    | field parent oldCell live edge points ih => exact .field ih (keep oldCell) live edge points
  have backed' := preserve backed
  exact ⟨c,shape,rfl,backed'⟩

theorem widen {r s : Roots} (sub : ∀ i ∈ r.owned, i ∈ s.owned)
    (b : Backed h r i) : Backed h s i := by
  induction b with
  | own mem => exact .own (sub _ mem)
  | permanent per => exact .permanent per
  | field _ get lc field pt ih => exact .field ih get lc field pt

theorem nextBacked {r s : Roots} (sg : Subgraph h g)
    (sub : ∀ i ∈ r.owned, i ∈ s.owned)
    (b : Backed h r i) (ok : ∀ i, Backed h s i → LiveAt g i) : Backed g s i := by
  induction b with
  | own mem => exact .own (sub _ mem)
  | permanent per => exact .permanent (sg.perm _ per)
  | @field j i slot c v prior old _ field pt ih =>
    obtain ⟨d,e,ld⟩ := ok j (widen sub prior)
    obtain ⟨c',old',_,obj,_⟩ := sg.back j d e ld
    rw [old] at old'; cases old'
    exact .field ih e ld (obj ▸ field) pt

/-- A checked graph update preserves the caller's anchored frame when its
target ownership keeps every caller root live. -/
theorem RootFrame.ofSubgraph (same : SameObjects h g) (sg : Subgraph h g)
    (live : ∀ i, Backed h {owned := roots} i → LiveAt g i) : RootFrame h g roots := by
  intro i c old backed
  obtain ⟨d,newGet,shape⟩ := same i old
  have backed' : Backed g {owned := roots} i := nextBacked sg (fun _ mem => mem) backed live
  exact ⟨d,newGet,shape,backed'⟩

theorem loans (model : Models fund Γ γ) :
    ∀ i ∈ (locals γ frame).borrowed, i ∈ fund := by
  suffices (locals γ frame).borrowed = (locals γ fund).borrowed by rw [this]; exact model.loans
  induction model with
  | nil => rfl
  | @cons x v t r Γ γ _ _ _ ih => cases r <;> cases e : v.loc? <;> simp [locals,e,ih]

theorem destination (stack : Stack m base fr σ (held := hold)) (model : Models fund Γ γ)
    (eq : sc.env = env γ) (back : Backing h (locals γ (locals σ base).owned).owned fund) :
    Destination m base h sc fr (γ ++ σ) := by
  refine ⟨fun _ => stack.align eq,fun i mem => ?_⟩
  rw [codeRoots,stack.saved,(splitRoots γ σ base).2] at mem
  rcases List.mem_append.mp mem with here | saved
  · exact widen (s := codeRoots m fr (γ ++ σ) base) (by rw [stack.owners]; exact fun _ h => List.mem_append_right _ h)
      (back _ (loans model _ here))
  · apply Backed.own
    rw [stack.owners]
    refine List.mem_append_right _ ?_
    have kept := stack.loans _ saved
    clear model eq back
    induction γ with
    | nil => exact kept
    | cons b γ ih =>
      rcases b with ⟨x,v,r⟩
      cases r <;> cases e : v.loc? <;> simp [locals,e] <;> grind

theorem extendFund (model : Models fund Γ γ) (ls : List Location) :
    Models (ls ++ fund) Γ γ := by
  induction model with
  | nil => exact .nil
  | cons ty held _ ih => exact .cons ty (fun h i pt => List.mem_append_right _ (held h i pt)) ih

/-- Where a read value comes from: a fixed field of a constructor object, or
some element of an array. A read with a default may return the default. -/
inductive Origin where
  | slot (i : Nat)
  | element (fallback : Option FVarId)

def Origin.isSlot (j : Nat) : Origin → Bool
  | .slot i => i == j
  | .element _ => false

theorem Origin.slot_of {j : Nat} {o : Origin} (h : o.isSlot j = true) : o = .slot j := by
  cases o with
  | slot i => simpa [Origin.isSlot] using h
  | element => contradiction

/-- The variable besides the parent that the value may come from. -/
def Origin.fallback : Origin → Option FVarId
  | .slot _ => none
  | .element d => d

/-- A lexical witness for an object field or an array element, independent of
the number of shares already held in the projected binding. -/
structure Field where
  parent : FVarId
  origin : Origin
  name : FVarId

abbrev Facts := List Field

def prune (fs : Facts) (z : FVarId) : Facts :=
  fs.filter fun f => f.name != z && f.parent != z && f.origin.fallback.all (· != z)

/-- The value of a recorded read is held by the parent. An array element may
instead be the default, or hold no pointer. -/
def Origin.Holds (h : Heap a) (sc : Scope a) (x : FVarId) (w : Value a) : Origin → Prop
  | .slot j => ∃ (i : Nat) (c : HeapCell a), sc.get x = .ok (.object (.heap i)) ∧
      h[i]? = some c ∧ c.object.fields[j]? = some w ∧ ∃ b, c.object = .ctor b
  | .element d => w.loc? = none ∨ (∃ y, d = some y ∧ sc.get y = .ok w) ∨
      ∃ (i : Nat) (c : HeapCell a) (j : Nat), sc.get x = .ok (.object (.heap i)) ∧ h[i]? = some c ∧ c.object.fields[j]? = some w

def Known (h : Heap a) (sc : Scope a) (fs : Facts) : Prop :=
  ∀ f ∈ fs, ∃ w, sc.get f.name = .ok w ∧ f.origin.Holds h sc f.parent w

/-- The cell of the parent may change as long as it keeps its object. -/
theorem Origin.Holds.move {o : Origin} {x : FVarId} {w : Value a} (holds : o.Holds h sc x w)
    (keep : ∀ i c, sc.get x = .ok (.object (.heap i)) → h[i]? = some c →
      ∃ d : HeapCell a, g[i]? = some d ∧ d.object = c.object) : o.Holds g sc x w := by
  cases o with
  | slot j =>
    obtain ⟨i,c,par,old,field,b,shape⟩ := holds
    obtain ⟨d,new,obj⟩ := keep i c par old
    exact ⟨i,d,par,new,obj ▸ field,b,obj.trans shape⟩
  | element d =>
    rcases holds with none | dflt | ⟨i,c,j,par,old,field⟩
    · exact .inl none
    · exact .inr (.inl dflt)
    · obtain ⟨d,new,obj⟩ := keep i c par old
      exact .inr (.inr ⟨i,d,j,par,new,obj ▸ field⟩)

theorem Origin.Holds.push {o : Origin} {x z : FVarId} {v w : Value a} (holds : o.Holds h sc x w)
    (ne : x ≠ z) (other : o.fallback.all (· != z) = true) :
    o.Holds h (boundScope sc z v) x w := by
  have look : ∀ {y u}, y ≠ z → sc.get y = .ok u → (boundScope sc z v).get y = .ok u := by
    intro y u ne get
    simpa [boundScope,Scope.get,List.lookup,beq_eq_false_iff_ne.mpr ne] using get
  cases o with
  | slot j =>
    obtain ⟨i,c,par,rest⟩ := holds
    exact ⟨i,c,look ne par,rest⟩
  | element d =>
    rcases holds with none | ⟨y,rfl,get⟩ | ⟨i,c,j,par,rest⟩
    · exact .inl none
    · exact .inr (.inl ⟨y,rfl,look (by simpa [Origin.fallback] using other) get⟩)
    · exact .inr (.inr ⟨i,c,j,look ne par,rest⟩)

/-- A callee may adjust counts or liveness on old cells, but it must keep
their object representation. This is the heap frame needed by field loans. -/
theorem Known.sameObjects {fs : Facts} (known : Known h sc fs) (same : SameObjects h g) :
    Known g sc fs := by
  intro f mem
  obtain ⟨w,name,holds⟩ := known f mem
  exact ⟨w,name,holds.move fun i _ _ old => same i old⟩

theorem SameObjects.refl (h : Heap a) : SameObjects h h :=
  fun _ _ old => ⟨_,old,rfl⟩

theorem SameObjects.trans (first : SameObjects h g) (second : SameObjects g l) :
    SameObjects h l := by
  intro i c old
  obtain ⟨d,mid,shape⟩ := first i old
  obtain ⟨e,last,shape'⟩ := second i mid
  exact ⟨e,last,shape'.trans shape⟩

theorem SameObjects.set {i : Nat} {c newCell : HeapCell a}
    (old : h[i]? = some c) (shape : newCell.object = c.object) :
    SameObjects h (h.setIfInBounds i newCell) := by
  intro l b before
  by_cases eq : l = i
  · subst l
    rw [old] at before
    cases before
    exact ⟨newCell,by simp [(Array.getElem?_eq_some_iff.mp old).choose],shape⟩
  · exact ⟨b,by simpa [Array.getElem?_setIfInBounds,ne_comm.mp eq] using before,rfl⟩

theorem SameObjects.push (h : Heap a) (c : HeapCell a) : SameObjects h (h.push c) := by
  intro i oldCell before
  have ne := Nat.ne_of_lt (Array.getElem?_eq_some_iff.mp before).choose
  exact ⟨oldCell,by rw [Array.getElem?_push]; simp [ne,before],rfl⟩

theorem SameObjects.retain_run {v : Value a} {n check} (run : retains h v n check = .ok g) :
    SameObjects h g := by
  unfold retains at run
  obtain ⟨_,_,run⟩ := bind_ok run
  cases v with
  | scalar => contradiction
  | erased => obtain ⟨_,_,eq⟩ := bind_ok run; cases eq; exact .refl h
  | object ref =>
    cases ref with
    | tagged => obtain ⟨_,_,eq⟩ := bind_ok run; cases eq; exact .refl h
    | heap i =>
      obtain ⟨c,cellGet,run⟩ := bind_ok run
      obtain ⟨old,_⟩ := live_ok cellGet
      cases run
      apply SameObjects.set old
      unfold HeapCell.retain
      split <;> first | rfl | (split <;> rfl)

private theorem SameObjects.release_at {v : Value a} {depth : Nat}
    (run : releaseAt depth h v = .ok g) : SameObjects h g := by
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
        obtain ⟨c,old,run⟩ := bind_ok run
        obtain ⟨cellGet,live⟩ := live_ok old
        dsimp only at run
        split at run
        · cases run; exact .refl h
        next normal =>
          obtain ⟨_,_,run⟩ := bind_ok run
          simp only [Bool.or_eq_true,not_or,Bool.not_eq_true] at normal
          split at run
          · cases run
            apply SameObjects.set cellGet
            rfl
          · have start : SameObjects h (h.setIfInBounds i {c with live := false, rc := 0}) :=
              SameObjects.set cellGet rfl
            exact fold_ok (P := SameObjects h)
              (fun _ _ _ before step => before.trans (ih step)) start run

theorem SameObjects.release_run {v : Value a} {check : Bool} {known : Option Nat}
    (run : release h v check known = .ok g) : SameObjects h g := by
  unfold release at run
  dsimp only at run
  split at run
  · obtain ⟨_,_,eq⟩ := bind_ok run
    obtain ⟨_,_,eq⟩ := bind_ok eq
    split at eq
    · exact SameObjects.release_at (bind_ok eq).choose_spec.2
    · contradiction
  · split at run
    · exact SameObjects.release_at (bind_ok run).choose_spec.2
    · exact SameObjects.release_at run

theorem Known.push {fs : Facts} (known : Known h sc fs) (z : FVarId) (v : Value a) :
    Known h (boundScope sc z v) (prune fs z) := by
  intro f hf
  simp only [prune,List.mem_filter,Bool.and_eq_true,bne_iff_ne,ne_eq] at hf
  obtain ⟨mem,⟨name,parent⟩,other⟩ := hf
  obtain ⟨w,look,holds⟩ := known _ mem
  exact ⟨w,by simpa [boundScope,Scope.get,List.lookup,beq_eq_false_iff_ne.mpr name] using look,
    holds.push parent other⟩

/-- Retaining, including saturation, leaves every field value unchanged. -/
theorem Known.retain {fs : Facts} {n check} (known : Known h sc fs)
    (run : retains h v n check = .ok g) : Known g sc fs :=
  known.sameObjects (SameObjects.retain_run run)

/-- Each projection records a checked path to a register. The depth counts
new bindings, so invalidating a path never invalidates a parameter loan. -/
structure LoanState where
  depth : Nat := 0
  facts : Facts := []

def LoanState.push (ls : LoanState) (z : FVarId) : LoanState :=
  ⟨ls.depth+1,prune ls.facts z⟩

def LoanState.project (ls : LoanState) (x : FVarId) (i : Nat) (z : FVarId) : LoanState :=
  ⟨ls.depth+1,⟨x,.slot i,z⟩ :: prune ls.facts z⟩

def LoanState.forget (ls : LoanState) : LoanState := ⟨ls.depth,[]⟩

variable {ls : LoanState}

def Segment (R : Assumptions a tier clo lax) (m : Module) (result : ImpureType)
    (J : Sites) (Γ : Context) (k : Code) (ls : LoanState := {}) : Prop :=
  ∀ {base fr σ hold}, Stack m base fr σ (held := hold) → Returns R m base fr σ result →
    ∀ (rt : Runtime a) (sc : Scope a) (γ : Locals a) (fund : List Location),
      Models fund Γ γ → sc.env = env γ → sc.result = some result → Captured J sc.joins sc.env →
      Backing rt.heap (locals γ (locals σ base).owned).owned fund →
      Stable (locals σ base).owned ls.depth Γ γ → Known rt.heap sc ls.facts → Ready R m base ⟨.code sc k,fr,rt⟩ (cut (γ ++ σ))

theorem enter (tail : Segment R m result J Γ k) : Body R m result Γ k J := by
  intro base fr σ hold stack cont rt sc γ model eq res js
  exact tail stack cont rt sc γ _ model eq res js (fun _ mem => .own (model.kept _ mem)) model (by simp [Known])

theorem project (soft : tier = true) (rhs : e.value = .oproj i x)
    (ty : ImpureType.ofExpr? e.type = some t) (small : t ≠ .erased ∧ t ≠ .void)
    (use : access .read x Γ = some (u,Δ))
    (ne : e.fvarId ≠ x)
    (tail : Segment R m result J (⟨e.fvarId,t,.loan⟩::Γ) k
      (ls.project x i e.fvarId)) :
    Segment R m result J Γ (.let e k) ls := by
  intro base fr σ hold stack cont rt sc γ fund model eq res js back stable known
  obtain ⟨v,_,read,_⟩ := access_sound model use
  apply projectAt soft rhs ty small stack eq read
  intro w val fact
  apply tail stack cont rt (boundScope sc e.fvarId w) _ (tokens w ++ fund)
    (.cons val ?_ (extendFund model _)) (congrArg ((e.fvarId,w) :: ·) eq) res js.push
  · have same : (locals (⟨e.fvarId,w,.loan⟩::γ) (locals σ base).owned).owned =
        (locals γ (locals σ base).owned).owned := by cases h : w.loc? <;> simp [locals,h]
    rw [same]
    intro j mem
    rcases List.mem_append.mp mem with now | prev
    · obtain ⟨l,c,ptr,old,lc,field,_⟩ := fact
      have hit : pointsTo w j := by simpa [pointsTo,tokens] using now
      refine .field ?_ old lc field hit
      rcases List.mem_append.mp (read.root (base := (locals σ base).owned) ptr) with own | loan
      · exact .own own
      · exact back l (loans model _ loan)
    · exact back j prev
  · exact stable
  · intro f mem
    rcases List.mem_cons.mp mem with rfl | mem
    · obtain ⟨l,c,ptr,old,_,field,shape⟩ := fact
      have ptrEq : v = .object (.heap l) := by
        cases v with
        | object r => cases r <;> first | contradiction | cases ptr; rfl
        | _ => contradiction
      have par := (operand read eq).lookup
      rw [ptrEq] at par
      refine ⟨w,by simp [boundScope,Scope.get,need],l,c,?_,old,field,shape⟩
      simpa [boundScope,Scope.get,List.lookup,beq_eq_false_iff_ne.mpr (Ne.symm ne)] using par
    · exact known.push _ _ f mem
  · intro _ j pt; simp [tokens,show w.loc? = some j from pt]

theorem scalar {stp : ScalarType} (soft : tier = true) (rhs : ScalarRead e x)
    (ty : ImpureType.ofExpr? e.type = some (.scalar stp))
    (accessed : access .read x Γ = some (u,Δ))
    (tail : Segment R m result J (bind Γ e (.scalar stp)) k (ls.push e.fvarId)) :
    Segment R m result J Γ (.let e k) ls := by
  intro base fr σ hold stack cont rt sc γ fund model eq res js back stable known
  obtain ⟨v,_,read,_⟩ := access_sound model accessed
  have op := operand read eq
  apply readyWith
  refine ⟨keptProducer_of_type ty (by simp) rhs.direct,?_⟩
  intro pre p
  by_cases ok : ReadShape rt.heap v (.scalar stp) e.value
  · obtain ⟨w,val,run⟩ := scalar_run (m := m) (p := p) (fr := fr) (k := k) rhs ty op.lookup ok
    have align : (boundScope sc e.fvarId w).env = env (⟨e.fvarId,w,.own 0⟩ :: γ) :=
      congrArg ((e.fvarId,w) :: ·) eq
    have post := model.own e.fvarId val
    apply readOnly run (stack.align align) _ (tail stack cont _ _ _ _ post align res js.push ?_ stable (known.push _ _)) soft pre
    · simp only [codeRoots,stack.saved,List.cons_append,locals,val.noLoc rfl]
      exact ⟨.refl _,fun _ mem => .inl mem⟩
    · simpa [locals,val.noLoc rfl] using back
  · refine stopped soft (.read op.lookup (fun _ pt => pre.live (extend read _) pt)
      (.inr (rhs.imp_right fun h => h.imp_right Or.inl)) ty ok) ?_
    exact fun o next h => ok (scalar_inv rhs ty op.lookup (code_step h)).1

theorem retainAt {n check} (stack : Stack m base fr σ (held := hold))
    (model : Models fund Γ γ) (eq : sc.env = env γ)
    (back : Backing rt.heap (locals γ (locals σ base).owned).owned fund)
    (use : access (.inc n) x Γ = some (t,Δ)) (valid : rcType t check)
    (tail : ∀ (rt' : Runtime a) δ, Models fund Δ δ → env δ = env γ →
      (∃ v, retains rt.heap v (n+1) check = .ok rt'.heap) →
      Backing rt'.heap (locals δ (locals σ base).owned).owned fund →
      Ready R m base ⟨.code sc k,fr,rt'⟩ (cut (δ ++ σ))) :
    Ready R m base ⟨.code sc (.inc x (n+1) check false k),fr,rt⟩ (cut (γ ++ σ)) := by
  obtain ⟨v,δ,read,ty,post,same,_,move⟩ := access_frame (locals σ base).owned model use
  obtain ⟨obj,guard⟩ := rc_repr ty valid
  have op := operand read eq
  have align := eq.trans same.symm
  let r := codeRoots m fr (γ ++ σ) base
  let s := codeRoots m fr (δ ++ σ) base
  have paid : s.owned.Perm (tokens v (n+1) ++ r.owned) := by
    unfold s r; exact stack.under move
  have inner : ∀ i ∈ (locals γ (locals σ base).owned).owned,
      i ∈ (locals δ (locals σ base).owned).owned :=
    fun _ mem => (List.Perm.mem_iff (show List.Perm _ (tokens v (n+1) ++ _) from move)).mpr
      (List.mem_append_right _ mem)
  have outer : ∀ i ∈ (locals δ (locals σ base).owned).owned, i ∈ s.owned := by
    unfold s; rw [stack.owners]; exact fun _ mem => List.mem_append_right _ mem
  have keeps : Backing rt.heap (locals δ (locals σ base).owned).owned fund :=
    fun _ mem => widen (r := {owned := (locals γ (locals σ base).owned).owned})
      (s := {owned := (locals δ (locals σ base).owned).owned}) inner (back _ mem)
  apply ready
  intro pre p
  refine ⟨cut (δ ++ σ),.data (.inc ⟨op.lookup,extend read _⟩ obj (Nat.succ_pos _) guard
    (destination stack post align keeps) paid),?_⟩
  intro o _ next stepEq
  have run := code_step stepEq
  simp only [runCode,op.lookup,Bind.bind,Except.bind] at run
  cases act : retains rt.heap v (n+1) check <;> rw [act] at run
  · contradiction
  · cases run
    apply tail _ _ post same ⟨v,act⟩
    rename_i heap
    have ok : Maintained m heap noSlots s.shares := by
      rw [tokenShares paid]; exact pre.heap.maintained.retain act
    have sg := Subgraph.retain_run act
    exact fun _ mem => nextBacked (r := {owned := (locals γ (locals σ base).owned).owned})
      (s := {owned := (locals δ (locals σ base).owned).owned}) sg inner (back _ mem)
      fun _ b => (widen (r := {owned := (locals δ (locals σ base).owned).owned}) (s := s)
        outer b).live sg ok

theorem retain {n check} (use : access (.inc n) x Γ = some (t,Δ)) (valid : rcType t check)
    (tail : Segment R m result J Δ k ls) : Segment R m result J Γ (.inc x (n+1) check false k) ls := by
  intro base fr σ hold stack cont rt sc γ fund model eq res js back stable known
  exact retainAt stack model eq back use valid fun rt' δ post same ⟨_,act⟩ keeps =>
    tail stack cont rt' sc δ fund post (eq.trans same.symm) res js keeps
      (stable.accessed model use post same) (known.retain act)

open Reset

/-- A sharing test preserves all field loans. Each edge computes its own
residual context. Only an exclusive edge can obtain a mutable token. -/
def Edge (R : Assumptions a tier clo lax) (m : Module) (result : ImpureType) (J : Sites)
    (Γ : Context) (d : LCNF.FunDecl .impure) (x y : FVarId) (fast : Bool) (k : Code) (ls : LoanState := {}) : Prop :=
  ∀ {base fr σ hold}, Stack m base fr σ (held := hold) → Returns R m base fr σ result →
    ∀ (rt : Runtime a) (sc : Scope a) (γ : Locals a) (fund : List Location),
      Models fund Γ γ → sc.env = env γ → sc.result = some result → Captured J sc.joins sc.env →
      Backing rt.heap (locals γ (locals σ base).owned).owned fund →
      Stable (locals σ base).owned ls.depth Γ γ → Known rt.heap sc ls.facts → (fast → Unique rt sc x) →
      Ready R m base ⟨.code (boundScope (extendJoin sc d) y (shareFlag fast)) k,fr,rt⟩
        (cut ((⟨y,shareFlag fast,.own 0⟩::γ) ++ σ))

theorem split {b c : Code} (soft : tier = true)
    (rhs : e.value = .isShared x) (ty : ImpureType.ofExpr? e.type = some (.scalar .uint8))
    (name : cs.discr = e.fvarId) (use : access .read x Γ = some (t,Δ))
    (yes : Pick cs true b) (no : Pick cs false c)
    (left : Edge R m result J Γ d x e.fvarId true b ls)
    (right : Edge R m result J Γ d x e.fvarId false c ls.forget) :
    Segment R m result J Γ (.jp d (.let e (.cases cs))) ls := by
  intro base fr σ hold stack cont rt sc γ fund model eq res js back stable known
  apply ready
  intro _ p
  refine ⟨cut (γ ++ σ),.control (.jp ⟨stack.align (sc := extendJoin sc d) eq,
    .refl _,fun _ mem => .inl mem⟩),?_⟩
  intro o _ next ev
  have run := code_step ev
  cases run
  apply sharedAt soft rhs ty stack model (sc := extendJoin sc d) eq use
  intro fast ex
  let w := shareFlag (a := a) fast
  let scope := boundScope (extendJoin sc d) e.fvarId w
  have align : scope.env = env (⟨e.fvarId,w,.own 0⟩ :: γ) := congrArg ((e.fvarId,w) :: ·) eq
  have disc : Operand (⟨e.fvarId,w,.own 0⟩ :: γ) scope cs.discr (shareFlag fast) := by
    rw [name]; exact ⟨by simp [scope,boundScope,Scope.get,need,w],.here (by decide)⟩
  cases fast
  · exact select stack align disc no (right stack cont rt sc γ fund model eq res js back stable (by simp [Known,LoanState.forget]) ex)
  · exact select stack align disc yes (left stack cont rt sc γ fund model eq res js back stable known ex)

theorem pay {z : FVarId} {n check} (ne : y ≠ z) (use : access (.inc n) z Γ = some (t,Δ))
    (valid : rcType t check) (tail : Edge R m result J Δ d x y false k ls.forget) :
    Edge R m result J Γ d x y false (.inc z (n+1) check false k) ls := by
  intro base fr σ hold stack cont rt sc γ fund model eq res js back stable _ _
  let w := shareFlag (a := a) false
  let scope := boundScope (extendJoin sc d) y w
  have align : scope.env = env (⟨y,w,.own 0⟩ :: γ) := congrArg ((y,w) :: ·) eq
  let flag : Reg := ⟨y,.scalar .uint8,.own 0⟩
  have act : access (.inc n) z (flag::Γ) = some (t,flag::Δ) := by
    simp [flag,access,Ne.symm ne,use]
  apply retainAt stack (model.own y (show HasType w (.scalar .uint8) from rfl)) align back act valid
  intro out δ post same _ keeps
  unfold flag at post
  cases post with
  | cons _ _ post =>
    simp only [env,List.map_cons,List.cons.injEq,Prod.mk.injEq] at same
    obtain ⟨⟨_,rfl⟩,same⟩ := same
    exact tail stack cont out sc _ fund post (eq.trans same.symm) res js keeps (stable.accessed model use post same) (by simp [Known,LoanState.forget]) (by simp)

theorem exclusive (params : d.params = #[tok,flag])
    (tokenTy : ImpureType.ofExpr? tok.type = some .tobject)
    (flagTy : ImpureType.ofExpr? flag.type = some (.scalar .uint8))
    (diff : y ≠ x) (use : access .spend x (close ls.depth Γ) = some (.object,Δ))
    (tail : Consumer R m result J Δ tok flag true d.value) :
    Edge R m result J Γ d x y true (Reset.send d.fvarId x y true) ls := by
  intro base fr σ hold stack cont rt sc γ fund model eq res js _ stable _ ex
  obtain ⟨γ',plain,sameEnv,sub,paid⟩ := discharge model stable
  obtain ⟨v,δ,seen,val,post,same,_,move⟩ := access_sound plain use
  have al := eq.trans (same.trans sameEnv).symm
  have read := sub _ _ seen
  have op := operand read eq
  change (locals γ' _).owned.Perm (tokens v ++ (locals δ _).owned) at move
  rw [paid] at move
  let w := shareFlag (a := a) true
  let scope := boundScope (extendJoin sc d) y w
  have look : scope.get x = .ok v := by
    simpa [scope,boundScope,extendJoin,Scope.get,List.lookup,beq_eq_false_iff_ne.mpr (Ne.symm diff)] using op.lookup
  have test : scope.get y = .ok w := by simp [scope,boundScope,Scope.get,need]
  have source : Reads x v (⟨y,w,.own 0⟩ :: γ) := .there diff read
  refine jumpPair (y := y) (v := v) params tokenTy flagTy stack cont post al res js
    val ?_ ?_ move tail
  · intro ok
    obtain ⟨i,c,get,old,owner⟩ := ex ok
    change sc.get x = _ at get
    rw [op.lookup] at get; exact ⟨i,c,Except.ok.inj get,old,owner⟩
  · change Operands _ scope _ _
    refine ⟨?_,?_⟩
    · rw [Array.mapM_eq_mapM_toList]
      simp [Scope.arg,look,test,w,List.mapM_cons,Bind.bind,Except.bind,pure,Except.pure]; rfl
    · intro a mem
      simp at mem; rcases mem with rfl | rfl
      · exact ⟨_,source⟩
      · exact ⟨_,.here (by decide)⟩

theorem release {check : Bool} (params : d.params = #[tok,flag])
    (tokenTy : ImpureType.ofExpr? tok.type = some .tobject)
    (flagTy : ImpureType.ofExpr? flag.type = some (.scalar .uint8))
    (diff : y ≠ x) (use : access .spend x (close ls.depth Γ) = some (.object,Δ))
    (tail : Consumer R m result J Δ tok flag false d.value) :
    Edge R m result J Γ d x y false (.dec x 1 check false none (Reset.send d.fvarId x y false)) ls := by
  intro base fr σ hold stack cont rt sc γ fund model eq res js _ stable _ ex
  obtain ⟨γ',plain,sameEnv,sub,paid⟩ := discharge model stable
  obtain ⟨v,δ,seen,val,post,same,_,move⟩ := access_sound plain use
  have al := eq.trans (same.trans sameEnv).symm
  have read := sub _ _ seen
  have op := operand read eq
  change (locals γ' _).owned.Perm (tokens v ++ (locals δ _).owned) at move
  rw [paid] at move
  let w := shareFlag (a := a) false
  let scope := boundScope (extendJoin sc d) y w
  have look : scope.get x = .ok v := by
    simpa [scope,boundScope,extendJoin,Scope.get,List.lookup,beq_eq_false_iff_ne.mpr (Ne.symm diff)] using op.lookup
  have test : scope.get y = .ok w := by simp [scope,boundScope,Scope.get,need]
  have source : Reads x v (⟨y,w,.own 0⟩ :: γ) := .there diff read
  have repr := rc_repr val (check := check) (by cases check <;> decide)
  have model' := post.own y (show HasType w (.scalar .uint8) from rfl)
  have al' : scope.env = env (⟨y,w,.own 0⟩::δ) := congrArg ((y,w) :: ·) al
  apply ready
  intro pre p
  refine ⟨cut ((⟨y,w,.own 0⟩::δ) ++ σ),.data (.dec ⟨look,extend source _⟩
    repr.1 repr.2 (referenceFields pre.heap) (stack.dest model' al') ?_),?_⟩
  · exact stack.under move
  · intro o _ next ev
    have run := code_step ev
    change runCode _ _ _ scope _ = _ at run
    simp only [runCode,look,Bind.bind,Except.bind,ensure,beq_self_eq_true,↓reduceIte] at run
    cases h : Spec.release rt.heap v check none <;> rw [h] at run
    · contradiction
    · cases run
      refine jumpPair (y := y) (v := .erased) params tokenTy flagTy stack cont post al res js
        rfl (by simp) ?_ (.refl _) tail
      change Operands _ scope _ _
      refine ⟨?_,?_⟩
      · rw [Array.mapM_eq_mapM_toList]
        simp [Scope.arg,test,w,List.mapM_cons,Bind.bind,Except.bind,pure,Except.pure]; rfl
      · intro a mem; simp at mem; subst a; exact ⟨_,.here (by decide)⟩

end Fir.LeanIR.Spec.RC.Fields
