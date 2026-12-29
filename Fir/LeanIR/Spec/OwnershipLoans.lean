import Fir.LeanIR.Spec.OwnershipWalk
import Fir.LeanIR.Spec.OwnershipFlow

/-! Field loans that last as long as their parents. After every step that
spends shares, the loans of the segment are computed again from the recorded
field reads: a loan stays only when its parent can still be read. So the loans
of a parent that was released, and those read from them, end together. -/
namespace Fir.LeanIR.Spec.RC.Fields
open Lean Lean.Compiler
variable {a : WordSize} {m : Module} {tier clo lax : Bool} {R : Assumptions a tier clo lax} {hold : List Location}
  {J : Sites} {e : LCNF.LetDecl .impure} {x : FVarId} {t u result : ImpureType} {k : Code} {Γ Δ : Context}
  {base fund frame anchor : List Location} {γ δ σ : Locals a} {fr : List (Frame a)}
  {sc : Scope a} {rt : Runtime a} {v : Value a} {h g : Heap a} {ls : LoanState} {fs : Facts}

/-- A variable that is not shadowed by `z` and can still be read. -/
def readable (z : FVarId) (Γ : Context) (y : FVarId) : Bool :=
  y != z && (access .read y Γ).isSome

/-- A recorded read of this name whose parent can still be read. If the read
had a default, that can still be read too. -/
def lentBy (fs : Facts) (z : FVarId) (Γ : Context) : Bool :=
  fs.any fun f => f.name == z && readable z Γ f.parent && f.origin.fallback.all (readable z Γ)

/-- End the loans of the first `n` bindings that have no parent left. The
older bindings borrow from the frame and stay. -/
def refresh : Nat → Facts → Context → Context
  | 0, _, Γ => Γ
  | _+1, _, [] => []
  | n+1, fs, b :: Γ =>
    let rest := refresh n (prune fs b.name) Γ
    (if lentBy fs b.name rest then b else {b with role := settle b.role}) :: rest

/-- The recorded reads, in terms of the environment. -/
def Edges (h : Heap a) (E : Env a) (fs : Facts) : Prop :=
  ∀ f ∈ fs, ∃ w, E.lookup f.name = some w ∧ (w.loc? = none ∨
    (∃ y, f.origin.fallback = some y ∧ E.lookup y = some w) ∨
    ∃ (i : Nat) (c : HeapCell a) (j : Nat), E.lookup f.parent = some (.object (.heap i)) ∧ h[i]? = some c ∧
      c.object.fields[j]? = some w)

theorem Known.edges (known : Known h sc fs) : Edges h sc.env fs := by
  intro f mem
  obtain ⟨w,name,holds⟩ := known f mem
  refine ⟨w,need_ok name,?_⟩
  cases e : f.origin with
  | slot j =>
    rw [e] at holds
    obtain ⟨i,c,par,old,field,_⟩ := holds
    exact .inr (.inr ⟨i,c,j,need_ok par,old,field⟩)
  | element d =>
    rw [e] at holds
    rcases holds with none | ⟨y,eq,get⟩ | ⟨i,c,j,par,old,field⟩
    · exact .inl none
    · exact .inr (.inl ⟨y,eq,need_ok get⟩)
    · exact .inr (.inr ⟨i,c,j,need_ok par,old,field⟩)

theorem Edges.tail {E : Env a} {z : FVarId} (edges : Edges h ((z,v) :: E) fs) :
    Edges h E (prune fs z) := by
  intro f mem
  simp only [prune,List.mem_filter,Bool.and_eq_true,bne_iff_ne,ne_eq] at mem
  obtain ⟨mem,⟨name,parent⟩,other⟩ := mem
  have look : ∀ {y u}, y ≠ z → List.lookup y ((z,v) :: E) = some u → E.lookup y = some u := by
    intro y u ne get
    simpa [List.lookup,beq_eq_false_iff_ne.mpr ne] using get
  obtain ⟨w,get,holds⟩ := edges f mem
  refine ⟨w,look name get,?_⟩
  rcases holds with none | ⟨y,eq,get⟩ | ⟨i,c,j,par,rest⟩
  · exact .inl none
  · exact .inr (.inl ⟨y,eq,look (by simpa [eq] using other) get⟩)
  · exact .inr (.inr ⟨i,c,j,look parent par,rest⟩)

theorem frameKept (γ : Locals a) (frame : List Location) :
    ∀ i ∈ frame, i ∈ (locals γ frame).owned := by
  rw [(Walk.changeBase γ frame).1]
  exact fun _ h => List.mem_append_right _ h

/-- What is left after `refresh` is backed by the shares that are left. -/
theorem refreshed {n : Nat} (model : Models fund Γ γ) (stable : Stable frame n Γ γ)
    (edges : Edges h (env γ) fs)
    (live : ∀ f ∈ fs, ∀ v, Reads f.parent v γ → ∀ i, pointsTo v i → LiveAt h i) :
    ∃ δ fund', Models fund' (refresh n fs Γ) δ ∧ env δ = env γ ∧ Subreads γ δ ∧
      (locals δ frame).owned = (locals γ frame).owned ∧
      (∀ i ∈ (locals δ frame).borrowed, i ∈ (locals γ frame).borrowed) ∧
      Stable frame n (refresh n fs Γ) δ ∧ Backing h (locals δ frame).owned fund' := by
  induction model generalizing n fs with
  | nil =>
    have : refresh n fs [] = [] := by cases n <;> rfl
    rw [this]
    exact ⟨[],[],.nil,rfl,fun _ _ h => h,rfl,fun _ h => h,by cases n <;> exact .nil,by simp [Backing]⟩
  | @cons z v t r Γ γ ty loan model ih =>
    cases n with
    | zero =>
      exact ⟨_,frame,stable,rfl,fun _ _ h => h,rfl,fun _ h => h,stable,
        fun i mem => .own (frameKept _ _ i mem)⟩
    | succ n =>
      obtain ⟨δ,fund',post,eq,sub,owned,borrowed,stay,back⟩ := ih (n := n) stable
        (Edges.tail (z := z) (v := v) edges) (fun f mem v read => by
          simp only [prune,List.mem_filter,Bool.and_eq_true,bne_iff_ne,ne_eq] at mem
          exact live f mem.1 v (.there (Ne.symm mem.2.1.2) read))
      have wide : ∀ (s : Role), ∀ i ∈ (locals δ frame).owned, i ∈ (locals (⟨z,v,s⟩ :: δ) frame).owned := by
        intro s i mem
        cases s <;> cases e : v.loc? <;> simp [locals,e,mem]
      have settled : ∃ (δ' : Locals a) (fund' : List Location),
          Models fund' (⟨z,t,settle r⟩ :: refresh n (prune fs z) Γ) δ' ∧ env δ' = env (⟨z,v,r⟩ :: γ) ∧
          Subreads (⟨z,v,r⟩ :: γ) δ' ∧
          (locals δ' frame).owned = (locals (⟨z,v,r⟩ :: γ) frame).owned ∧
          (∀ i ∈ (locals δ' frame).borrowed, i ∈ (locals (⟨z,v,r⟩ :: γ) frame).borrowed) ∧
          Stable frame (n+1) (⟨z,t,settle r⟩ :: refresh n (prune fs z) Γ) δ' ∧
          Backing h (locals δ' frame).owned fund' := by
        refine ⟨⟨z,v,settle r⟩ :: δ,fund',.cons ty ?_ post,congrArg ((z,v) :: ·) eq,?_,?_,?_,stay,
          fun i mem => widen (r := {owned := (locals δ frame).owned}) (wide _) (back i mem)⟩
        · rcases r with _ | (_|n) | n <;> exact fun h => h.elim
        · intro y w read
          cases read with
          | here alive => exact .here (fun e => alive (by rw [e]; rfl))
          | there ne prev => exact .there ne (sub _ _ prev)
        · rcases r with _ | (_|n) | n <;> cases e : v.loc? <;> simp [settle,locals,e,owned]
        · intro i mem
          rcases r with _ | (_|n) | n <;> cases e : v.loc? <;> simp [settle,locals,e] at mem ⊢ <;>
            first | exact borrowed i mem | exact .inr (borrowed i mem)
      simp only [refresh]
      split
      next lent =>
        cases r with
        | moved => exact settled
        | own k => exact settled
        | loan k =>
          simp only [lentBy,List.any_eq_true,Bool.and_eq_true,beq_iff_eq] at lent
          obtain ⟨f,mem,⟨rfl,here⟩,other⟩ := lent
          -- a readable variable has its value in the old environment and is backed
          have seen : ∀ {y u}, readable f.name (refresh n (prune fs f.name) Γ) y = true →
              List.lookup y (env (⟨f.name,v,.loan k⟩ :: γ)) = some u →
              Reads y u (⟨f.name,v,.loan k⟩ :: γ) ∧
              ∀ i, pointsTo u i → Backed h {owned := (locals δ frame).owned} i := by
            intro y u ok get
            simp only [readable,Bool.and_eq_true,bne_iff_ne,ne_eq] at ok
            obtain ⟨ne,here⟩ := ok
            obtain ⟨⟨p,E⟩,use⟩ := Option.isSome_iff_exists.mp here
            obtain ⟨w,_,read,_⟩ := access_sound post use
            have old' := sub _ _ read
            have same : w = u := by
              have := lookup old'
              simp only [env,List.map_cons,List.lookup,beq_eq_false_iff_ne.mpr ne] at get
              rw [show (γ.map fun b => (b.name,b.value)) = env γ from rfl,this] at get
              exact Option.some.inj get
            subst same
            exact ⟨.there (Ne.symm ne) old',fun i pt =>
              (List.mem_append.mp (read.root (base := frame) pt)).elim (fun own => .own own)
                fun loan => back i (loans post i loan)⟩
          obtain ⟨w',name,holds⟩ := edges f mem
          have val : w' = v := by simpa [env,List.lookup] using name.symm
          subst val
          have held : ∀ j, pointsTo w' j → Backed h {owned := (locals δ frame).owned} j := by
            intro j pt
            rcases holds with none | ⟨y,eq,get⟩ | ⟨i,c,s,par,old,field⟩
            · rw [show w'.loc? = some j from pt] at none; contradiction
            · exact (seen (by simpa [eq] using other) get).2 j pt
            · obtain ⟨read,parent⟩ := seen here par
              obtain ⟨c',cell,lc⟩ := live f mem _ read i rfl
              rw [old] at cell; cases cell
              exact .field (parent i rfl) old lc field pt
          refine ⟨⟨f.name,w',.loan k⟩ :: δ,tokens w' ++ fund',
            .cons ty (fun _ i pt => by simp [tokens,show w'.loc? = some i from pt]) (extendFund post _),
            congrArg ((f.name,w') :: ·) eq,?_,?_,?_,stay,?_⟩
          · intro y w read
            cases read with
            | here alive => exact .here alive
            | there ne prev => exact .there ne (sub _ _ prev)
          · cases e : w'.loc? <;> simp [locals,e,owned]
          · intro i mem
            cases e : w'.loc? <;> simp [locals,e] at mem ⊢
            · exact borrowed i mem
            · exact mem.imp_right (borrowed i)
          · intro j mem
            refine widen (r := {owned := (locals δ frame).owned}) (wide _) ?_
            rcases List.mem_append.mp mem with now | prev
            · exact held j (by simpa [pointsTo,tokens] using now)
            · exact back j prev
      next => exact settled

/-- The live cells of a segment at an instruction. -/
theorem liveReads {o : OpenSlots} {k : Code} (pre : Owned m ⟨.code sc k,fr,rt⟩ (γ ++ σ) o base)
    (sub : Subreads γ δ) (fs : Facts) :
    ∀ f ∈ fs, ∀ v, Reads f.parent v δ → ∀ i, pointsTo v i → LiveAt rt.heap i :=
  fun _ _ _ read _ pt => pre.live (extend (sub _ _ read) σ) pt

theorem Stable.narrowed {n : Nat} {ref : Bool} {q : Nat} (base : Stable frame n Γ γ) (read : Reads x v γ)
    (tag : discriminator h v = .ok q) (rep : v.loc?.isSome = ref) (model : Models fund Γ γ) :
    Stable frame n (narrow x ref Γ) γ := by
  induction model generalizing n with
  | nil => cases read
  | @cons z w t r Γ γ ty loan model ih =>
    cases n with
    | zero => exact Models.narrow base read tag rep
    | succ n =>
      cases read with
      | here => simpa [Stable,RC.narrow] using base
      | there ne read =>
        have other := beq_eq_false_iff_ne.mpr (Ne.symm ne)
        simpa [Stable,RC.narrow,other] using ih base read

/-- A case distinction keeps the loans. The arms know the representation. -/
theorem distinguish {cs : LCNF.Cases .impure} (soft : tier = true)
    (get : access .read cs.discr Γ = some (t,Δ))
    (arms : ∀ alt ∈ cs.alts.toList, Segment R m result J (Γ.arm cs.discr alt) alt.getCode ls) :
    Segment R m result J Γ (.cases cs) ls := by
  intro base fr σ hold stack cont rt sc γ fund model eq res js back stable known
  obtain ⟨v,_,read,ty,_⟩ := access_sound model get
  refine branchWith stack eq read ty (.inl soft) fun n alt mem tag ready =>
    arms alt mem stack cont rt sc γ fund (model.arm read tag ready) eq res js back ?_ known
  cases alt with
  | ctorAlt i k => exact stable.narrowed read tag ready model
  | default => exact stable
  | alt => contradiction

/-- A literal, an immediate or a boxed scalar keeps the loans. -/
theorem produce (ty : ImpureType.ofExpr? e.type = some u) (fit : fits t u)
    (rhs : Atomic a m Γ e t) (tail : Segment R m result J (bind Γ e t) k (ls.push e.fvarId)) :
    Segment R m result J Γ (.let e k) ls := by
  intro base fr σ hold stack cont rt sc γ fund model eq res js back stable known
  obtain ⟨g,v,rule,effect,val⟩ := rhs rt.heap sc γ σ model eq
  have ck := fits_sound fit val
  have post := model.own e.fvarId val
  have align : (boundScope sc e.fvarId v).env = env (⟨e.fvarId,v,.own 0⟩ :: γ) :=
    congrArg ((e.fvarId,v) :: ·) eq
  have more : Backing g (locals (⟨e.fvarId,v,.own 0⟩ :: γ) (locals σ base).owned).owned fund := by
    have old : Backing g (locals γ (locals σ base).owned).owned fund := by
      cases effect
      · exact back
      · exact Walk.push _ back
    intro i mem
    refine widen (r := {owned := (locals γ (locals σ base).owned).owned}) ?_ (old i mem)
    rw [ownTokens]; exact fun _ h => List.mem_append_right _ h
  have same : SameObjects rt.heap g := by
    cases effect
    · exact .refl _
    · exact .push _ _
  apply ready
  refine ⟨keptProducer_of_leaf rule ty ck,?_⟩
  intro _ p
  refine ⟨cut ((⟨e.fvarId,v,.own 0⟩ :: γ) ++ σ),.data (.leaf rule ty ck effect
    (destination stack post align more) (stack.bound _ _ _)),?_⟩
  intro o _ next act
  have run := code_step act
  rw [rule.run ty ck] at run
  cases run
  exact tail stack cont _ _ _ _ post align res js.push more stable ((known.sameObjects same).push _ _)

/-- An RC operation on a persistent value does nothing. -/
theorem idle {body : Code} (soft : tier = true)
    (form : (∃ x n check, body = .inc x n check true k) ∨
      (∃ x check count, body = .dec x 1 check true count k))
    (tail : Segment R m result J Γ k ls) : Segment R m result J Γ body ls := by
  intro base fr σ hold stack cont rt sc γ fund model eq res js back stable known
  apply readyWith
  refine withCheck_iff.mpr ⟨?_,?_⟩
  · rcases form with ⟨_,_,_,rfl⟩ | ⟨_,_,_,rfl⟩ <;> exact True.intro
  intro pre p
  refine advanceTo (dst := cut (γ ++ σ)) (next := ⟨.code sc k,fr,rt⟩) soft ?_
    (stack.align eq) ?_ (tail stack cont rt sc γ fund model eq res js back stable known)
  · rcases form with ⟨_,_,_,rfl⟩ | ⟨_,_,_,rfl⟩ <;> intro o <;> rfl
  · refine ⟨⟨_,_,_,_,.refl,?_,.refl⟩,pre.heap.permissions⟩
    rcases form with ⟨_,_,_,rfl⟩ | ⟨_,_,_,rfl⟩ <;> exact ⟨rfl,rfl⟩

/-- A release ends the loans that have no parent left. -/
theorem spend {check : Bool} {count : Option Nat} (soft : tier = true)
    (get : access .spend x Γ = some (t,Δ)) (valid : rcType t check)
    (tail : Segment R m result J (refresh ls.depth ls.facts Δ) k ls) :
    Segment R m result J Γ (.dec x 1 check false count k) ls := by
  intro base fr σ hold stack cont rt sc γ fund model eq res js back stable known
  obtain ⟨v,δ,read,ty,post,same,sub,move⟩ := access_frame (locals σ base).owned model get
  obtain ⟨obj,guard⟩ := rc_repr ty valid
  have op := operand read eq
  have align := eq.trans same.symm
  have calm := stable.accessed model get post same
  apply readyWith
  refine withCheck_iff.mpr ⟨True.intro,?_⟩
  intro pre p
  by_cases form : ReleaseForm rt.heap v check count
  · obtain ⟨ε,fund',post,same',_,owned,_,calm,back⟩ := refreshed post calm (align ▸ known.edges)
      (liveReads pre sub ls.facts)
    have align := align.trans same'.symm
    let r := codeRoots m fr (ε ++ σ) base
    have paid : (codeRoots m fr (γ ++ σ) base).owned.Perm (tokens v ++ r.owned) := by
      refine stack.under ?_
      rw [owned]; exact move
    have anchors : ∀ i ∈ (locals ε (locals σ base).owned).owned, i ∈ r.owned := by
      unfold r; rw [stack.owners]; exact fun _ h => List.mem_append_right _ h
    refine ⟨cut (ε ++ σ),.inl (.data (.dec ⟨op.lookup,extend read _⟩ obj form
      (referenceFields pre.heap) (destination stack post align back) paid)),?_⟩
    intro o _ next stepEq
    have run := code_step stepEq
    simp only [runCode,op.lookup,Bind.bind,Except.bind,ensure,beq_self_eq_true,↓reduceIte] at run
    cases act : Spec.release rt.heap v check count <;> rw [act] at run
    · contradiction
    · cases run
      have before : Maintained m rt.heap noSlots (Spec.pay r.shares v) := by
        rw [← tokenShares paid]; exact pre.heap.maintained
      have after := before.release (by simp [Reserved,Closed,noSlots]) act
      exact tail stack cont _ sc ε _ post align res js
        (Walk.afterRC (Subgraph.release_run act) anchors after back) calm
        (known.sameObjects (SameObjects.release_run act))
  · refine stopped soft ?_ ?_
    · cases count with
      | none => exact (form guard).elim
      | some n => exact .sized op.lookup (fun _ pt => pre.live (extend read _) pt) form
    intro o next e
    cases count with
    | none => exact form guard
    | some n =>
      have run := code_step e
      simp only [runCode,op.lookup] at run
      obtain ⟨_,_,run⟩ := bind_ok run
      obtain ⟨_,rfl',run⟩ := bind_ok run
      cases rfl'
      obtain ⟨_,rel,_⟩ := bind_ok run
      unfold Spec.release at rel
      obtain ⟨i,ptr,rel⟩ := bind_ok rel
      obtain ⟨_,act,rel⟩ := bind_ok rel
      obtain ⟨old,lc⟩ := live_ok act
      split at rel
      · rename_i obj shape
        obtain ⟨_,test,_⟩ := bind_ok rel
        exact form ⟨i,_,obj,need_ok ptr,old,lc,shape,beq_iff_eq.mp (ensure_ok test)⟩
      · contradiction

/-- Passing arguments changes the old bindings as an access does, and adds no loan. -/
theorem passedFrame {n : Nat} {ts : List Expected} {xs : List Arg} (model : Models fund Γ γ)
    (ev : arguments Γ ts xs = some Δ) (post : Models fund Δ δ) (same : env δ = env γ)
    (stable : Stable frame n Γ γ) :
    Stable frame n Δ δ ∧ (∀ i ∈ (locals δ frame).borrowed, i ∈ (locals γ frame).borrowed) ∧
      Subreads γ δ := by
  induction xs generalizing Γ γ ts with
  | nil =>
    cases ts with
    | nil =>
      cases ev
      cases eq_of_model model post same
      exact ⟨stable,fun _ h => h,fun _ _ h => h⟩
    | cons head => cases head with | mk t b => cases t <;> contradiction
  | cons arg xs ih =>
    match ts with
    | [] => contradiction
    | (none,_) :: _ => contradiction
    | (some t,b) :: ts =>
      cases one : argument Γ t b arg with
      | none => simp [arguments,one] at ev
      | some E =>
        simp [arguments,one] at ev
        cases arg with
        | type => contradiction
        | erased =>
          simp [argument] at one
          obtain ⟨_,rfl⟩ := one
          exact ih model ev same stable
        | fvar x =>
          cases use : access (if b then .read else .spend) x Γ with
          | none => simp [argument,use] at one
          | some pair =>
            obtain ⟨u,E'⟩ := pair
            simp [argument,use] at one
            obtain ⟨_,rfl⟩ := one
            obtain ⟨v,ε,_,_,mid,eq,sub,_⟩ := access_sound model use
            obtain ⟨calm,less,rest⟩ := ih mid ev (same.trans eq.symm) (stable.accessed model use mid eq)
            exact ⟨calm,fun i mem => borrowSubset model use mid eq i (less i mem),
              fun y w read => sub y w (rest y w read)⟩

/-- A borrowed argument is held by a variable that can still be read. -/
theorem lentRoots {ps : List Param} {xs : List Arg} {vs : List (Value a)}
    (model : Models fund Γ γ) (align : sc.env = env γ)
    (act : xs.mapM sc.arg = .ok vs) (kept : held Γ ps xs) (r : Roots) :
    ∀ i ∈ (actuals ps vs r).borrowed,
      i ∈ r.borrowed ∨ i ∈ (locals γ frame).owned ++ (locals γ frame).borrowed := by
  induction ps generalizing r xs vs with
  | nil => exact fun i mem => .inl mem
  | cons p ps ih =>
    cases xs with
    | nil => cases act; exact fun i mem => .inl mem
    | cons x xs =>
      rw [List.mapM_cons] at act
      obtain ⟨v,get,act⟩ := bind_ok act
      obtain ⟨vs,rest,act⟩ := bind_ok act
      cases act
      simp only [held,List.zip_cons_cons,List.all_cons,Bool.and_eq_true] at kept
      intro i mem
      rcases ih rest kept.2 (r.add v p.borrow) i mem with prev | own
      · cases b : p.borrow <;> cases e : v.loc? <;>
          simp [Roots.add,e,b] at prev <;> try exact .inl prev
        rcases prev with rfl | prev
        · cases x with
          | type => contradiction
          | erased => cases get; contradiction
          | fvar y =>
            have someAccess : (access .read y Γ).isSome := by simpa [b] using kept.1
            obtain ⟨⟨t,Δ⟩,use⟩ := Option.isSome_iff_exists.mp someAccess
            obtain ⟨w,_,read,_⟩ := access_sound model use
            have same : sc.arg (.fvar y) = .ok w := (operand read align).lookup
            rw [same] at get; cases get
            exact .inr (read.root (base := frame) e)
        · exact .inl prev
      · exact .inr own

/-- Only the reads whose parent the caller still holds are known after a call. -/
def LoanState.keep (ls : LoanState) (Γ : Context) : LoanState :=
  ⟨ls.depth,ls.facts.filter fun f => (access .read f.parent Γ).isSome⟩

theorem Known.keep (known : Known h sc fs) (model : Models fund Γ γ) (align : sc.env = env γ)
    (back : Backing h anchor fund) (own : anchor = (locals γ frame).owned)
    (kept : RootFrame h g anchor) :
    Known g sc (fs.filter fun f => (access .read f.parent Γ).isSome) := by
  intro f mem
  obtain ⟨mem,here⟩ := List.mem_filter.mp mem
  obtain ⟨w,name,holds⟩ := known f mem
  refine ⟨w,name,holds.move fun i c par old => ?_⟩
  obtain ⟨⟨t,Δ⟩,use⟩ := Option.isSome_iff_exists.mp here
  obtain ⟨v,_,read,_⟩ := access_sound model use
  have same := (operand read align).lookup
  rw [par] at same; cases same
  have backed : Backed h {owned := anchor} i := by
    rcases List.mem_append.mp (read.root (base := frame) (i := i) rfl) with here | loan
    · exact .own (own ▸ here)
    · exact back i (loans model i loan)
  obtain ⟨d,new,obj,_⟩ := kept i old backed
  exact ⟨d,new,obj⟩

/-- An import runs while the caller holds its paths. The reply keeps them. -/
theorem hostReply {f : Name} {d : Decl} {attr : ExternAttrData} (found : m.program.findDecl? f = some d)
    (reg : (m.metaOf f).initClass = .regular) (ne : d.params.isEmpty = false)
    (ty : ImpureType.ofExpr? d.type = some t) (kind : d.value = .extern attr)
    (unique : (d.params.toList.map (·.fvarId)).Nodup)
    (leaf : isPanicCore f attr = false) (value : (t == .erased || t == .void) = false)
    (mode : (m.metaOf f).resultMode = .owned)
    (free : (tier || unconditioned a f (m.metaOf f).publicIO) = true)
    (stack : Stack m base fr σ fund hold) (root : ∀ i ∈ anchor, i ∈ (locals σ base).owned)
    (xs : Array (Value a)) (rt : Runtime a) (ok : Inputs d.params.toList xs.toList)
    (back : Backing rt.heap anchor fund)
    (seen : ∀ i ∈ (actuals d.params.toList xs.toList (locals σ base)).borrowed,
      i ∈ (locals σ base).borrowed ∨ i ∈ anchor)
    (cont : ∀ v (out : Runtime a), HasType v t → Backing out.heap anchor fund →
      RootFrame rt.heap out.heap anchor → Ready R m base ⟨.ret v,fr,out⟩ (cut σ)) :
    Ready R m base ⟨.call f xs,fr,rt⟩ (cut σ) := by
  let q : Request a := ⟨f,d.params,t,xs,(m.metaOf f).publicIO,attr,.owned⟩
  have len : d.params.size = xs.size := by simpa using ok.length
  have host : HostRule m q :=
    ⟨reg,by simpa [q,Array.isEmpty,len] using ne,
      ⟨rfl,d,found,kind,rfl,ty,rfl,mode,_,ok.bind,ok.dispatch unique⟩,leaf,value⟩
  apply readyWith
  intro pre p
  have backed := stack.callerBacked (q := q) fun i mem => (seen i mem).elim
    (fun loan => widen (r := {owned := anchor}) root (back i (stack.loans i loan)))
    (fun own => .own (root i own))
  refine hosted host free backed ?_
  rw [codeRoots,stack.saved] at backed
  intro o adm next act
  change step m p o ⟨.call q.name q.args,fr,rt⟩ = _ at act
  rw [step,host.advance_eq] at act
  cases reply : external o q rt with
  | error fault => rw [reply] at act; cases fault <;> contradiction
  | ok pair =>
    obtain ⟨out,v⟩ := pair
    rw [reply] at act; cases act
    have init : Ownership m rt (requestRoots
        {locals σ base with owned := hold ++ (locals σ base).owned} q) noSlots := by
      have initial := pre.heap
      simp only [State.roots,stack.saved,Roots.arguments,found] at initial
      exact initial
    obtain ⟨backOut,frame⟩ := Walk.hostBacking adm host ⟨init,fun _ _ _ => rfl,backed⟩
      (fun i mem => List.mem_append_right _ (root i mem)) back reply
    exact cont v out (host_type host reply) backOut frame

/-- A call of an import. Loans may be passed at borrowed parameters, and those
whose parents the caller still holds after the arguments are paid go on. -/
theorem ask {f : Name} {d : Decl} {attr : ExternAttrData} {args : Array Arg}
    (found : m.program.findDecl? f = some d)
    (reg : (m.metaOf f).initClass = .regular) (ne : d.params.isEmpty = false)
    (res : ImpureType.ofExpr? d.type = some t) (kind : d.value = .extern attr)
    (unique : (d.params.toList.map (·.fvarId)).Nodup)
    (leaf : isPanicCore f attr = false) (value : (t == .erased || t == .void) = false)
    (mode : (m.metaOf f).resultMode = .owned)
    (free : (tier || unconditioned a f (m.metaOf f).publicIO) = true)
    (rhs : e.value = .fap f args) (ty : ImpureType.ofExpr? e.type = some u) (fit : edgeFits tier t u)
    (pass : arguments Γ (callSignature tier d.params.toList) args.toList = some Δ)
    (kept : held (refresh ls.depth ls.facts Δ) d.params.toList args.toList)
    (tail : Segment R m result J (bind (refresh ls.depth ls.facts Δ) e (boundType t u)) k
      ((ls.keep (refresh ls.depth ls.facts Δ)).push e.fvarId)) :
    Segment R m result J Γ (.let e k) ls := by
  intro base fr σ hold stack cont rt sc γ fund model eq res' js back stable known
  obtain ⟨vs,δ,used,ops,paid,post,same,move⟩ := arguments_sound model eq pass
  obtain ⟨calm,less,sub⟩ := passedFrame model pass post same stable
  have move : (locals γ (locals σ base).owned).owned.Perm
      (used ++ (locals δ (locals σ base).owned).owned) := by
    rw [(Walk.changeBase γ fund).1,(Walk.changeBase δ fund).1,← List.append_assoc] at move
    rw [(Walk.changeBase γ _).1,(Walk.changeBase δ _).1,← List.append_assoc]
    exact ((List.perm_append_right_iff _).mp move).append_right _
  have align := eq.trans same.symm
  apply soon
  refine ⟨keptProducer_call rhs found ne ops.1 paid,?_⟩
  intro pre p
  obtain ⟨ε,fund',post,same',sub',owned,less',calm,back⟩ := refreshed post calm (align ▸ known.edges)
    (liveReads pre sub ls.facts)
  have align := align.trans same'.symm
  let anchor := (locals ε (locals σ base).owned).owned
  let lent := (locals σ base).owned ++ fund'
  have model' : Models lent (refresh ls.depth ls.facts Δ) ε := extendFund post _
  have back' : Backing rt.heap anchor lent := fun i mem =>
    (List.mem_append.mp mem).elim (fun own => .own (frameKept _ _ i own)) (back i)
  have saved : Stack m base (.bind sc e.fvarId u k :: fr) (ε ++ σ) lent hold := by
    refine ⟨stack.align (k := k) align,stack.saved,?_⟩
    rw [(splitRoots ε σ base).2]
    exact fun i mem => (List.mem_append.mp mem).elim (loans model' i)
      (fun loan => List.mem_append_left _ (stack.loans i loan))
  let q := locals (ε ++ σ) base
  have root : ∀ i ∈ anchor, i ∈ q.owned := by
    unfold q; rw [(splitRoots ε σ base).1]; exact fun _ h => h
  obtain ⟨inputs,perm⟩ := paid.edge q
  have seen : ∀ i ∈ (actuals d.params.toList vs.toList q).borrowed,
      i ∈ q.borrowed ∨ i ∈ anchor := by
    have act := ops.1
    rw [Array.mapM_eq_mapM_toList] at act
    cases run : args.toList.mapM sc.arg with
    | error => rw [run] at act; contradiction
    | ok vals =>
      rw [run] at act; cases act
      rw [List.toList_toArray]
      intro i mem
      rcases lentRoots (frame := (locals σ base).owned) post align run kept q i mem with old | new
      · exact .inl old
      · refine (List.mem_append.mp new).elim .inr fun loan => .inl ?_
        unfold q; rw [(splitRoots ε σ base).2]; exact List.mem_append_left _ loan
  refine ⟨cut (ε ++ σ),.control (.send rhs ty (extendArgs ops σ) ⟨saved.aligned,?_⟩),?_⟩
  · simp only [atCut,State.roots,saved.saved,actual_roots found]
    obtain ⟨own,lend⟩ := heldArgs d.params.toList vs.toList q hold
    refine ⟨?_,?_⟩
    · rw [stack.owners]
      refine own.trans (List.Perm.append_left hold (perm.trans ?_))
      unfold q; rw [(splitRoots ε σ base).1,owned]
      exact move.symm
    · intro i mem
      rcases seen i (by rw [← lend]; exact mem) with old | new
      · refine .inl ?_
        rw [stack.lenders]
        unfold q at old; rw [(splitRoots ε σ base).2] at old
        exact List.mem_append.mpr ((List.mem_append.mp old).imp_left fun h => less i (less' i h))
      · exact .inr ⟨own.mem_iff.mpr (List.mem_append_right _ (perm.mem_iff.mpr
          (List.mem_append_right _ (root i new)))),fun _ => rfl⟩
  · intro o _ next act
    have run := code_step act
    simp [runCode,evalLet,rhs,ty,need,ops.1,Bind.bind,Except.bind,pure,Except.pure] at run
    subst next
    left
    rcases inputs with good | ⟨soft,bad⟩
    · refine hostReply found reg ne res kind unique leaf value mode free saved root vs rt good back' seen ?_
      intro v out val back'' kept'
      obtain ck | ⟨soft,_,_,bad⟩ := edge_type val fit
      case inr =>
        apply readyWith
        intro _ _
        exact stopped soft (.bind bad) fun o next h => by
          simp [step,advance,continueLet,bad,Bind.bind,Except.bind] at h
      have repr : HasType v (boundType t u) := by unfold boundType; split <;> assumption
      have final := model'.own e.fvarId repr
      have eq' : (boundScope sc e.fvarId v).env = env (⟨e.fvarId,v,.own 0⟩ :: ε) :=
        congrArg ((e.fvarId,v) :: ·) align
      unfold HasType at ck
      apply ready
      intro _ p
      refine ⟨cut ((⟨e.fvarId,v,.own 0⟩ :: ε) ++ σ),.control (.resume ck
        ⟨stack.align eq',?_,?_⟩),?_⟩
      · change (codeRoots m fr ((⟨e.fvarId,v,.own 0⟩ :: ε) ++ σ) base).owned.Perm
          ((codeRoots m fr (ε ++ σ) base).add v false).owned
        refine (stack.bound _ v _).trans ?_
        cases h : v.loc? <;> simp [tokens,h,Roots.add]
      · intro i mem
        left
        change i ∈ ((codeRoots m fr (ε ++ σ) base).add v false).borrowed
        cases h : v.loc? <;> simp [atCut,State.roots,codeRoots,locals,Roots.add,h,stack.saved] at mem ⊢ <;> exact mem
      · intro o _ next act
        simp [step,advance,continueLet,ck,Bind.bind,Except.bind,pure,Except.pure] at act
        subst next
        refine tail stack cont out _ _ lent final eq' res' js.push ?_ calm
          ((known.keep model' align back' rfl kept').push _ _)
        intro i mem
        refine widen (r := {owned := anchor}) ?_ (back'' i mem)
        rw [ownTokens]; exact fun _ h => List.mem_append_right _ h
    · apply readyWith
      intro _ _
      refine stopped soft (.argument found bad) (closed := .mismatch found bad) fun o next h => by
        simp [step,advance,invoke,found,need,bad.bindAt [],Bind.bind,Except.bind] at h

end Fir.LeanIR.Spec.RC.Fields
