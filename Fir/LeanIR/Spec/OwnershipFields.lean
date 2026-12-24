import Fir.LeanIR.Spec.OwnershipReuse

/-! A projected register carries a loan and zero or more retained shares.
The index of possible loans is separate from the actual reference counts.
Each path through the heap starts from a remaining share. At a boundary we
can forget the loans while keeping exactly the retained shares. -/
namespace Fir.LeanIR.Spec.RC.Fields
open Lean Lean.Compiler
variable {a : WordSize} {m : Module} {tier : Bool} {R : Assumptions a tier}
  {J : Sites} {d : LCNF.FunDecl .impure} {e : LCNF.LetDecl .impure}
  {x y : FVarId} {t u result : ImpureType} {k : Code} {Γ Δ : Context}
  {base fund frame : List Location} {γ δ σ : Locals a} {fr : List (Frame a)}
  {sc : Scope a} {rt : Runtime a} {cs : LCNF.Cases .impure}
  {fast : Bool} {tok flag : Param} {v : Value a} {h g : Heap a} {i : Nat}

def settle : Role → Role
  | .loan 0 => .moved
  | .loan (n+1) => .own n
  | r => r

def close (Γ : Context) := Γ.map fun b => {b with role := settle b.role}

theorem discharge (model : Models fund Γ γ) (frame : List Location) :
    ∃ δ, Models frame (close Γ) δ ∧ env δ = env γ ∧ Subreads γ δ ∧
      (locals δ frame).owned = (locals γ frame).owned := by
  induction model with
  | nil => exact ⟨[],.nil,rfl,fun _ _ h => h,rfl⟩
  | @cons x v t r Γ γ ty _ _ ih =>
    obtain ⟨δ,post,eq,sub,owned⟩ := ih
    refine ⟨⟨x,v,settle r⟩::δ,.cons ty ?_ post,congrArg ((x,v)::·) eq,?_,?_⟩
    · rcases r with _ | (_|n) | n <;> exact fun h => h.elim
    · intro z w read
      cases read with
      | here live => exact .here (fun e => live (by rw [e]; rfl))
      | there ne prev => exact .there ne (sub _ _ prev)
    · rcases r with _ | (_|n) | n <;> cases e : v.loc? <;> simp [settle,locals,e,owned]

def Backing (h : Heap a) (roots fund : List Location) : Prop :=
  ∀ i ∈ fund, Backed h {owned := roots} i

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

theorem loans (model : Models fund Γ γ) :
    ∀ i ∈ (locals γ frame).borrowed, i ∈ fund := by
  suffices (locals γ frame).borrowed = (locals γ fund).borrowed by rw [this]; exact model.loans
  induction model with
  | nil => rfl
  | @cons x v t r Γ γ _ _ _ ih => cases r <;> cases e : v.loc? <;> simp [locals,e,ih]

theorem destination (stack : Stack m base fr σ) (model : Models fund Γ γ)
    (eq : sc.env = env γ) (back : Backing h (locals γ (locals σ base).owned).owned fund) :
    Destination m base h sc fr (γ ++ σ) := by
  refine ⟨fun _ => stack.align eq,fun i mem => ?_⟩
  rw [codeRoots,stack.saved,(splitRoots γ σ base).2] at mem
  rcases List.mem_append.mp mem with here | saved
  · exact widen (s := codeRoots m fr (γ ++ σ) base) (by rw [stack.owners]; exact fun _ h => h)
      (back _ (loans model _ here))
  · apply Backed.own
    rw [stack.owners]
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

/-- A lexical witness for an object field, independent of the number
of shares already held in the projected binding. -/
structure Field where
  parent : FVarId
  slot : Nat
  name : FVarId

abbrev Facts := List Field

def prune (fs : Facts) (z : FVarId) : Facts :=
  fs.filter fun f => f.name != z && f.parent != z

def Known (h : Heap a) (sc : Scope a) (fs : Facts) : Prop :=
  ∀ f ∈ fs, ∃ i c w, sc.get f.parent = .ok (.object (.heap i)) ∧
    h[i]? = some c ∧ sc.get f.name = .ok w ∧ c.object.fields[f.slot]? = some w ∧ ∃ b, c.object = .ctor b

theorem Known.push {fs : Facts} (known : Known h sc fs) (z : FVarId) (v : Value a) :
    Known h (boundScope sc z v) (prune fs z) := by
  intro f hf
  simp [prune] at hf
  obtain ⟨i,c,w,old,cell,look,field⟩ := known _ hf.1
  exact ⟨i,c,w,by simpa [boundScope,Scope.get,List.lookup,beq_eq_false_iff_ne.mpr hf.2.2] using old,
    cell,by simpa [boundScope,Scope.get,List.lookup,beq_eq_false_iff_ne.mpr hf.2.1] using look,field⟩

variable {fs : Facts}

def Segment (R : Assumptions a tier) (m : Module) (result : ImpureType)
    (J : Sites) (Γ : Context) (k : Code) (fs : Facts := []) : Prop :=
  ∀ {base fr σ}, Stack m base fr σ → Returns R m base fr σ result →
    ∀ (rt : Runtime a) (sc : Scope a) (γ : Locals a) (fund : List Location),
      Models fund Γ γ → sc.env = env γ → sc.result = some result → Captured J sc.joins sc.env →
      Backing rt.heap (locals γ (locals σ base).owned).owned fund →
      Known rt.heap sc fs → Ready R m base ⟨.code sc k,fr,rt⟩ (cut (γ ++ σ))

theorem enter (tail : Segment R m result J Γ k) : Body R m result Γ k J := by
  intro base fr σ stack cont rt sc γ model eq res js
  exact tail stack cont rt sc γ _ model eq res js (fun _ mem => .own (model.kept _ mem)) (by simp [Known])

theorem project (soft : tier = true) (rhs : e.value = .oproj i x)
    (ty : ImpureType.ofExpr? e.type = some t) (small : t ≠ .erased ∧ t ≠ .void)
    (use : access .read x Γ = some (u,Δ))
    (ne : e.fvarId ≠ x)
    (tail : Segment R m result J (⟨e.fvarId,t,.loan⟩::Γ) k
      (⟨x,i,e.fvarId⟩ :: prune fs e.fvarId)) :
    Segment R m result J Γ (.let e k) fs := by
  intro base fr σ stack cont rt sc γ fund model eq res js back known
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
  · intro f mem
    rcases List.mem_cons.mp mem with rfl | mem
    · obtain ⟨l,c,ptr,old,_,field,shape⟩ := fact
      have ptrEq : v = .object (.heap l) := by
        cases v with
        | object r => cases r <;> first | contradiction | cases ptr; rfl
        | _ => contradiction
      have par := (operand read eq).lookup
      rw [ptrEq] at par
      refine ⟨l,c,w,?_,old,by simp [boundScope,Scope.get,need],field,shape⟩
      simpa [boundScope,Scope.get,List.lookup,beq_eq_false_iff_ne.mpr (Ne.symm ne)] using par
    · exact known.push _ _ f mem
  · intro _ j pt; simp [tokens,show w.loc? = some j from pt]

theorem scalar {stp : ScalarType} (soft : tier = true) (rhs : ScalarRead e x)
    (ty : ImpureType.ofExpr? e.type = some (.scalar stp))
    (accessed : access .read x Γ = some (u,Δ))
    (tail : Segment R m result J (bind Γ e (.scalar stp)) k (prune fs e.fvarId)) :
    Segment R m result J Γ (.let e k) fs := by
  intro base fr σ stack cont rt sc γ fund model eq res js back known
  obtain ⟨v,_,read,_⟩ := access_sound model accessed
  have op := operand read eq
  apply readyWith
  intro pre p
  by_cases ok : ReadShape rt.heap v (.scalar stp) e.value
  · obtain ⟨w,val,run⟩ := scalar_run (m := m) (p := p) (fr := fr) (k := k) rhs ty op.lookup ok
    have align : (boundScope sc e.fvarId w).env = env (⟨e.fvarId,w,.own 0⟩ :: γ) :=
      congrArg ((e.fvarId,w) :: ·) eq
    have post := model.own e.fvarId val
    apply readOnly run (stack.align align) _ (tail stack cont _ _ _ _ post align res js.push ?_ (known.push _ _)) soft pre
    · simp only [codeRoots,stack.saved,List.cons_append,locals,val.noLoc rfl]
      exact ⟨.refl _,fun _ mem => .inl mem⟩
    · simpa [locals,val.noLoc rfl] using back
  · refine stopped soft (.read op.lookup (fun _ pt => pre.live (extend read _) pt)
      (.inr (rhs.imp_right fun h => h.imp_right Or.inl)) ty ok) ?_
    exact fun o next h => ok (scalar_inv rhs ty op.lookup (code_step h)).1

theorem retainAt {n check} (stack : Stack m base fr σ)
    (model : Models fund Γ γ) (eq : sc.env = env γ)
    (back : Backing rt.heap (locals γ (locals σ base).owned).owned fund)
    (use : access (.inc n) x Γ = some (t,Δ)) (valid : rcType t check)
    (tail : ∀ (rt' : Runtime a) δ, Models fund Δ δ → env δ = env γ →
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
    unfold s r; rw [stack.owners,stack.owners]; exact move
  have sub : ∀ i ∈ (locals γ (locals σ base).owned).owned, i ∈ s.owned := by
    rw [← stack.owners]; exact fun _ mem => paid.mem_iff.mpr (List.mem_append_right _ mem)
  have keeps : Backing rt.heap (locals δ (locals σ base).owned).owned fund := by
    rw [← stack.owners]; exact fun _ mem => widen (r := {owned := (locals γ (locals σ base).owned).owned}) sub (back _ mem)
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
    apply tail _ _ post same
    rename_i heap
    have ok : Maintained m heap noSlots s.shares := by
      rw [tokenShares paid]; exact pre.heap.maintained.retain act
    have sg := Subgraph.retain_run act
    rw [← stack.owners]
    exact fun _ mem => nextBacked (r := {owned := (locals γ (locals σ base).owned).owned}) sg sub (back _ mem) fun _ b => b.live sg ok

theorem retain {n check} (use : access (.inc n) x Γ = some (t,Δ)) (valid : rcType t check)
    (tail : Segment R m result J Δ k) : Segment R m result J Γ (.inc x (n+1) check false k) fs := by
  intro base fr σ stack cont rt sc γ fund model eq res js back known
  exact retainAt stack model eq back use valid fun rt' δ post same keeps =>
    tail stack cont rt' sc δ fund post (eq.trans same.symm) res js keeps (by simp [Known])

open Reset

/-- A sharing test preserves all field loans. Each edge computes its own
residual context. Only an exclusive edge can obtain a mutable token. -/
def Edge (R : Assumptions a tier) (m : Module) (result : ImpureType) (J : Sites)
    (Γ : Context) (d : LCNF.FunDecl .impure) (x y : FVarId) (fast : Bool) (k : Code) (fs : Facts := []) : Prop :=
  ∀ {base fr σ}, Stack m base fr σ → Returns R m base fr σ result →
    ∀ (rt : Runtime a) (sc : Scope a) (γ : Locals a) (fund : List Location),
      Models fund Γ γ → sc.env = env γ → sc.result = some result → Captured J sc.joins sc.env →
      Backing rt.heap (locals γ (locals σ base).owned).owned fund →
      Known rt.heap sc fs → (fast → Unique rt sc x) →
      Ready R m base ⟨.code (boundScope (extendJoin sc d) y (shareFlag fast)) k,fr,rt⟩
        (cut ((⟨y,shareFlag fast,.own 0⟩::γ) ++ σ))

theorem split {b c : Code} (soft : tier = true)
    (rhs : e.value = .isShared x) (ty : ImpureType.ofExpr? e.type = some (.scalar .uint8))
    (name : cs.discr = e.fvarId) (use : access .read x Γ = some (t,Δ))
    (yes : Pick cs true b) (no : Pick cs false c)
    (left : Edge R m result J Γ d x e.fvarId true b fs)
    (right : Edge R m result J Γ d x e.fvarId false c) :
    Segment R m result J Γ (.jp d (.let e (.cases cs))) fs := by
  intro base fr σ stack cont rt sc γ fund model eq res js back known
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
  · exact select stack align disc no (right stack cont rt sc γ fund model eq res js back (by simp [Known]) ex)
  · exact select stack align disc yes (left stack cont rt sc γ fund model eq res js back known ex)

theorem pay {z : FVarId} {n check} (ne : y ≠ z) (use : access (.inc n) z Γ = some (t,Δ))
    (valid : rcType t check) (tail : Edge R m result J Δ d x y false k) :
    Edge R m result J Γ d x y false (.inc z (n+1) check false k) := by
  intro base fr σ stack cont rt sc γ fund model eq res js back _ _
  let w := shareFlag (a := a) false
  let scope := boundScope (extendJoin sc d) y w
  have align : scope.env = env (⟨y,w,.own 0⟩ :: γ) := congrArg ((y,w) :: ·) eq
  let flag : Reg := ⟨y,.scalar .uint8,.own 0⟩
  have act : access (.inc n) z (flag::Γ) = some (t,flag::Δ) := by
    simp [flag,access,Ne.symm ne,use]
  apply retainAt stack (model.own y (show HasType w (.scalar .uint8) from rfl)) align back act valid
  intro out δ post same keeps
  unfold flag at post
  cases post with
  | cons _ _ post =>
    simp only [env,List.map_cons,List.cons.injEq,Prod.mk.injEq] at same
    obtain ⟨⟨_,rfl⟩,same⟩ := same
    exact tail stack cont out sc _ fund post (eq.trans same.symm) res js keeps (by simp [Known]) (by simp)

theorem exclusive (params : d.params = #[tok,flag])
    (tokenTy : ImpureType.ofExpr? tok.type = some .tobject)
    (flagTy : ImpureType.ofExpr? flag.type = some (.scalar .uint8))
    (diff : y ≠ x) (use : access .spend x (close Γ) = some (.object,Δ))
    (tail : Consumer R m result J Δ tok flag true d.value) :
    Edge R m result J Γ d x y true (Reset.send d.fvarId x y true) fs := by
  intro base fr σ stack cont rt sc γ fund model eq res js _ _ ex
  obtain ⟨γ',plain,sameEnv,sub,paid⟩ := discharge model (locals σ base).owned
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
    (diff : y ≠ x) (use : access .spend x (close Γ) = some (.object,Δ))
    (tail : Consumer R m result J Δ tok flag false d.value) :
    Edge R m result J Γ d x y false (.dec x 1 check false none (Reset.send d.fvarId x y false)) := by
  intro base fr σ stack cont rt sc γ fund model eq res js _ _ ex
  obtain ⟨γ',plain,sameEnv,sub,paid⟩ := discharge model (locals σ base).owned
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
  · rw [stack.owners,stack.owners]; exact move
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
