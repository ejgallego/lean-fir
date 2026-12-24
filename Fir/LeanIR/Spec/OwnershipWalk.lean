import Fir.LeanIR.Spec.OwnershipRead

/-! A read-only traversal may forward loans along arbitrary paths in the
heap. No share is spent and no host call or mutation intervenes. Every
recursive edge forwards actual loans from the current cut. The terminal
retain discards the other loans and pays for the returned reference. -/
namespace Fir.LeanIR.Spec.RC.Walk
open Lean Lean.Compiler
variable {a : WordSize} {m : Module} {tier : Bool} {R : Assumptions a tier}
  {f : Name} {d : Decl} {t u result : ImpureType} {k : Code} {x : FVarId}
  {base fund : List Location} {γ σ : Locals a} {Γ Δ : Context} {v : Value a}
  {rt : Runtime a} {fr : List (Frame a)} {sc : Scope a}

def again (R : Assumptions a tier) (m : Module) (f : Name) (d : Decl) (result : ImpureType) :
    Assumptions a tier := ⟨fun b s c => R b s c ∨
  ∃ (xs : Array (Value a)), ∃ fr rt σ, s = ⟨.call f xs,fr,rt⟩ ∧ c = cut σ ∧
    Stack m b fr σ ∧ Returns R m b fr σ result ∧ Inputs d.params.toList xs.toList⟩

/-- The model's loan index is only used for operand lookup here. The real
roots are the cut, and every heap step still requires the ordinary rules. -/
def Segment (R : Assumptions a tier) (m : Module) (f : Name) (d : Decl) (result : ImpureType)
    (Γ : Context) (k : Code) : Prop :=
  ∀ {base fr σ}, Stack m base fr σ → Returns R m base fr σ result →
    ∀ (rt : Runtime a) (sc : Scope a) (γ : Locals a) (fund : List Location),
      Models fund Γ γ → sc.env = env γ → sc.result = some result → sc.joins = [] →
      (locals γ (locals σ base).owned).owned = (locals σ base).owned →
      Ready (again R m f d result) m base ⟨.code sc k,fr,rt⟩ (cut (γ ++ σ))

theorem choose {cs : LCNF.Cases .impure} (soft : tier = true)
    (get : access .read cs.discr Γ = some (t,Δ))
    (arms : ∀ alt ∈ cs.alts.toList, Segment R m f d result Γ alt.getCode) :
    Segment R m f d result Γ (.cases cs) := by
  intro base fr σ stack cont rt sc γ fund model eq res joins empty
  obtain ⟨v,_,read,ty,_⟩ := access_sound model get
  exact branchAt stack eq read ty (.inl soft) fun alt mem =>
    arms alt mem stack cont rt sc γ fund model eq res joins empty

private theorem widen (model : Models fund Γ γ) (ls : List Location) :
    Models (ls ++ fund) Γ γ := by
  induction model with
  | nil => exact .nil
  | cons ty held _ ih => exact .cons ty (fun h i pt => List.mem_append_right _ (held h i pt)) ih

theorem field {e : LCNF.LetDecl .impure} {i : Nat}
    (soft : tier = true) (rhs : e.value = .oproj i x) (ty : ImpureType.ofExpr? e.type = some t)
    (small : t ≠ .erased ∧ t ≠ .void) (use : access .read x Γ = some (u,Δ))
    (tail : Segment R m f d result (⟨e.fvarId,t,.loan⟩ :: Γ) k) :
    Segment R m f d result Γ (.let e k) := by
  intro base fr σ stack cont rt sc γ fund model eq res joins empty
  obtain ⟨v,_,read,_⟩ := access_sound model use
  apply projectAt soft rhs ty small stack eq read
  intro w val _
  apply tail stack cont rt (boundScope sc e.fvarId w) _ (tokens w ++ fund) (.cons val ?_ (widen model _))
    (congrArg ((e.fvarId,w) :: ·) eq) res joins
  · cases h : w.loc? <;> simp [locals,h,empty]
  · intro _ i pt; simp [tokens,show w.loc? = some i from pt]

private theorem discard (model : Models fund Γ γ) (b : List Location) :
    ∃ Δ δ, Models b Δ δ ∧ env δ = env γ ∧ spent Δ ∧ (locals δ b).owned = b := by
  induction model with
  | nil => exact ⟨_,_,.nil,rfl,rfl,rfl⟩
  | @cons x v t r Γ γ ty _ _ ih =>
    obtain ⟨Δ,δ,post,eq,done,empty⟩ := ih
    exact ⟨⟨x,t,.moved⟩::Δ,_,.cons ty (fun h => h.elim) post,congrArg ((x,v) :: ·) eq,
      by simpa [spent] using done,empty⟩

private theorem claim (model : Models fund Γ γ) (read : Reads x v γ) (ty : HasType v t)
    (b : List Location) :
    ∃ Θ δ E, Models b Θ δ ∧ env δ = env γ ∧ (locals δ b).owned = tokens v ++ b ∧
      access .spend x Θ = some (t,E) ∧ spent E := by
  induction read generalizing Γ with
  | here =>
    cases model with
    | cons _ _ post =>
      obtain ⟨Δ,δ,post,eq,done,empty⟩ := discard post b
      refine ⟨⟨x,t,.own 0⟩::Δ,_,⟨x,t,if Check.mayHeap t then .moved else .own 0⟩::Δ,
        post.own x ty,congrArg ((x,v) :: ·) eq,by rw [ownTokens,empty],?_,?_⟩
      · simp [access,adjust]
      · cases ht : Check.mayHeap t <;> simpa [spent,ht] using done
  | @there bnd rest ne _ ih =>
    cases model with
    | @cons y w s r Γ γ val _ post =>
      obtain ⟨Θ,δ,E,good,eq,paid,use,done⟩ := ih post
      refine ⟨⟨y,s,.moved⟩::Θ,_,⟨y,s,.moved⟩::E,.cons val (fun h => h.elim) good,
        congrArg ((y,w) :: ·) eq,paid,?_,by simpa [spent] using done⟩
      have diff : x ≠ y := Ne.symm ne
      simp [access,diff,use]

theorem finishLoan {check : Bool} (get : access .read x Γ = some (t,Δ))
    (valid : rcType t check) (fit : fits t result) :
    Segment R m f d result Γ (.inc x 1 check false (.return x)) := by
  intro base fr σ stack cont rt sc γ fund model eq res joins empty
  obtain ⟨v,_,read,ty,_⟩ := access_sound model get
  obtain ⟨Θ,δ,E,good,same,paid,use,done⟩ := claim model read ty (locals σ base).owned
  have op := operand read eq
  have al := eq.trans same.symm
  apply ready
  intro _ p
  refine ⟨cut (δ ++ σ),.data (.inc ⟨op.lookup,extend read _⟩ (rc_repr ty valid).1 (by decide)
    (rc_repr ty valid).2 (stack.dest good al) ?_),?_⟩
  · rw [stack.owners,stack.owners,paid,empty]
  · intro o _ next stepEq
    have run := code_step stepEq
    simp only [runCode,op.lookup,Bind.bind,Except.bind] at run
    cases e : retains rt.heap v 1 check <;> rw [e] at run
    · contradiction
    · cases run
      exact (ret use (by simp [edgeFits,fit]) done stack cont _ sc δ good al res (J := []) (by rw [joins]; exact .nil)).mono fun _ _ _ => Or.inl

private theorem borrowedOnly (ps : List Param) (vs : List (Value a)) (r : Roots)
    (all : ps.all (·.borrow)) :
    actuals ps vs r = ⟨r.owned,(actuals ps vs ({} : Roots)).borrowed ++ r.borrowed⟩ := by
  suffices ∀ q : Roots, (actuals ps vs q).owned = q.owned ∧
      (actuals ps vs q).borrowed = (actuals ps vs ({} : Roots)).borrowed ++ q.borrowed by
    rw [← (this r).1,← (this r).2]
  induction ps generalizing vs with
  | nil => intro; exact ⟨rfl,rfl⟩
  | cons p ps ih =>
    cases vs with
    | nil => intro; exact ⟨rfl,rfl⟩
    | cons v vs =>
      simp only [List.all_cons,Bool.and_eq_true] at all
      specialize ih vs all.2
      intro q
      change (actuals ps vs (q.add v p.borrow)).owned = q.owned ∧
        (actuals ps vs (q.add v p.borrow)).borrowed =
          (actuals ps vs (Roots.add {} v p.borrow)).borrowed ++ q.borrowed
      rw [(ih _).1,(ih _).2,(ih (Roots.add {} v p.borrow)).2]
      cases e : v.loc? <;> simp [Roots.add,all.1,e]

private theorem loans {ps : List Param} {args : List Arg} {vs : List (Value a)}
    (act : args.mapM sc.arg = .ok vs)
    (reads : ∀ x, .fvar x ∈ args → ∃ v, Reads x v γ) (eq : sc.env = env γ)
    (empty : (locals γ base).owned = base) :
    ∀ i ∈ (actuals ps vs {}).borrowed, i ∈ base ∨ i ∈ (locals γ base).borrowed := by
  suffices ∀ (q : Roots) (i), i ∈ (actuals ps vs q).borrowed →
      i ∈ q.borrowed ∨ i ∈ base ∨ i ∈ (locals γ base).borrowed by
    simpa using this {}
  induction args generalizing vs ps with
  | nil => cases act; cases ps <;> exact fun _ _ mem => .inl mem
  | cons arg args ih =>
    rw [List.mapM_cons] at act
    obtain ⟨w,look,act⟩ := bind_ok act
    obtain ⟨ws,rest,act⟩ := bind_ok act
    cases act
    cases ps with
    | nil => exact fun _ _ mem => .inl mem
    | cons p ps =>
      intro q i mem
      rcases ih (ps := ps) rest (fun _ h => reads _ (List.mem_cons_of_mem _ h))
          (q.add w p.borrow) i mem with prev | kept
      · cases b : p.borrow <;> cases e : w.loc? <;> simp [Roots.add,e,b] at prev <;>
          try exact .inl prev
        rcases prev with rfl | h
        · right
          cases arg with
          | type => contradiction
          | erased => cases look; contradiction
          | fvar y =>
            obtain ⟨v,rd⟩ := reads y List.mem_cons_self
            have l : sc.arg (.fvar y) = .ok v := (operand rd eq).lookup
            rw [l] at look; cases look
            simpa [empty] using rd.root (base := base) e
        · exact .inl h
      · exact .inr kept

theorem recur {e : LCNF.LetDecl .impure} {args : Array Arg}
    (found : m.program.findDecl? f = some d) (all : d.params.toList.all (·.borrow))
    (rhs : e.value = .fap f args) (ty : ImpureType.ofExpr? e.type = some result)
    (arg : arguments Γ (signature d.params.toList) args.toList = some Δ) :
    Segment R m f d result Γ (.let e (.return e.fvarId)) := by
  intro base fr σ stack cont rt sc γ fund model eq res joins empty
  obtain ⟨vs,_,_,ops,pass,_⟩ := arguments_sound model eq arg
  obtain ⟨Θ,δ,post,same,done,paid⟩ := discard model (locals σ base).owned
  have al := eq.trans same.symm
  have saved := suspend (decl := e) (t := result) (k := .return e.fvarId) stack post al
  have inputs := (pass.call ({} : Roots)).1
  have back : ∀ i ∈ (actuals d.params.toList vs.toList {}).borrowed,
      i ∈ (locals σ base).owned ∨ i ∈ (locals γ (locals σ base).owned).borrowed := by
    have act := ops.1
    rw [Array.mapM_eq_mapM_toList] at act
    cases h : args.toList.mapM sc.arg with
    | error => rw [h] at act; contradiction
    | ok vals =>
      rw [h] at act; cases act
      rw [List.toList_toArray]
      exact loans h (by simpa using ops.2) eq empty
  have after : Body R m result (bind Θ e result) (.return e.fvarId) := by
    refine ret (t := result) (Δ := ⟨e.fvarId,result,
      if Check.mayHeap result then .moved else .own 0⟩::Θ) ?_ (by simp [edgeFits,fits]) ?_
    · simp [bind,access,adjust]
    · cases h : Check.mayHeap result <;> simpa [spent,h] using done
  have resumeAt := resume (decl := e) (k := .return e.fvarId) stack cont post al res
    (show Captured [] sc.joins sc.env by rw [joins]; exact .nil)
    (show edgeFits tier result result by simp [edgeFits,fits]) (by rw [show boundType result result = result from by simp [boundType]]; exact after)
  apply soon
  intro _ p
  refine ⟨cut (δ ++ σ),.control (.send rhs ty (extendArgs ops σ) ⟨saved.aligned,?_⟩),?_⟩
  · simp only [atCut,State.roots,saved.saved,stack.saved,actual_roots found]
    rw [borrowedOnly _ _ _ all,(splitRoots δ σ base).1,paid]
    refine ⟨by rw [(splitRoots γ σ base).1,empty],?_⟩
    intro i mem
    rcases List.mem_append.mp mem with sent | suspended
    · rcases back i sent with owner | old
      · exact .inr ⟨owner,fun _ => rfl⟩
      · left; rw [(splitRoots γ σ base).2]; exact List.mem_append_left _ old
    · have own := saved.loans i suspended
      rw [(splitRoots δ σ base).1,paid] at own
      exact .inr ⟨own,fun _ => rfl⟩
  · intro o _ next e'
    have run := code_step e'
    simp [runCode,evalLet,rhs,ty,need,ops.1,Bind.bind,Except.bind,pure,Except.pure] at run
    subst next
    exact .inr (.inr ⟨vs,_,_,_,rfl,rfl,saved,resumeAt,inputs⟩)

private theorem enter (found : m.program.findDecl? f = some d)
    (reg : (m.metaOf f).initClass = .regular) (ne : d.params.isEmpty = false)
    (ty : ImpureType.ofExpr? d.type = some result) (body : d.value = .code k)
    (all : d.params.toList.all (·.borrow))
    (proof : Segment R m f d result (parameters d.params.toList) k)
    (stack : Stack m base fr σ) (cont : Returns R m base fr σ result)
    {xs : Array (Value a)} (ok : Inputs d.params.toList xs.toList) :
    Ready (again R m f d result) m base ⟨.call f xs,fr,rt⟩ (cut σ) := by
  let fund := (actuals d.params.toList xs.toList {}).borrowed
  obtain ⟨γ,model,eq,localsEq⟩ := ok.enter (Γ := []) (base := fund) .nil
    (by rw [borrowedOnly _ _ _ all]; simp [locals,fund])
  rw [borrowedOnly _ _ _ all] at localsEq
  have changeBase (γ : Locals a) (b : List Location) :
      (locals γ b).owned = (locals γ []).owned ++ b ∧
      (locals γ b).borrowed = (locals γ []).borrowed := by
    induction γ with
    | nil => exact ⟨rfl,rfl⟩
    | cons bnd γ ih =>
      cases bnd with
      | mk x v r => cases r <;> cases e : v.loc? <;> simp [locals,e,ih.1,ih.2]
  have nodue := congrArg Roots.owned localsEq
  have lns := congrArg Roots.borrowed localsEq
  simp only [locals,(changeBase γ fund).1,(changeBase γ fund).2,List.append_nil] at nodue lns
  have nil : (locals γ []).owned = [] := List.append_cancel_right (nodue.trans (List.nil_append _).symm)
  have empty := (changeBase γ (locals σ base).owned).1
  rw [nil,List.nil_append] at empty
  let sc : Scope a := {env := (pairs d.params.toList xs.toList).reverse,result := some result}
  have al : sc.env = env γ := by simpa [env,sc] using eq.symm
  have len : d.params.size = xs.size := by simpa using ok.length
  have size : xs.isEmpty = false := by simpa [Array.isEmpty,len] using ne
  apply ready
  intro _ p
  refine ⟨cut (γ ++ σ),.control (.enter ⟨found,reg,size,ty,ok.bind⟩ body
    ⟨stack.align al,?_⟩),?_⟩
  · simp only [atCut,State.roots,stack.saved,actual_roots found]
    rw [borrowedOnly _ _ _ all]
    refine ⟨by rw [(splitRoots γ σ base).1,empty],?_⟩
    rw [(splitRoots γ σ base).2,(changeBase γ _).2,lns]
    exact fun i mem => .inl mem
  · intro o _ next e
    simp [step,advance,invoke,found,ok.bind,ty,reg,size,need,ensure,body,Bind.bind,
      Except.bind,pure,Except.pure] at e
    subst next; exact proof stack cont rt sc γ fund model al rfl rfl empty

theorem sound (found : m.program.findDecl? f = some d)
    (reg : (m.metaOf f).initClass = .regular) (ne : d.params.isEmpty = false)
    (ty : ImpureType.ofExpr? d.type = some result) (body : d.value = .code k)
    (all : d.params.toList.all (·.borrow))
    (proof : Segment R m f d result (parameters d.params.toList) k) :
    Enters R m f d.params result := by
  intro base fr σ stack cont xs rt ok _
  have first := enter (rt := rt) found reg ne ty body all proof stack
    (fun v r h => cont v r (by simpa [ne] using h)) ok
  refine ⟨Ready (again R m f d result) m base,?_,first⟩
  intro s c here pre p
  obtain ⟨dst,rule,tail⟩ := ready_step here pre p
  refine ⟨dst,rule,?_⟩
  intro o adm next e
  rcases tail o adm next e with ready | ordinary | ⟨_,_,_,_,rfl,rfl,stack,cont,inputs⟩
  · exact .inl ready
  · exact .inr ordinary
  · exact .inl (enter found reg ne ty body all proof stack cont inputs)

end Fir.LeanIR.Spec.RC.Walk
