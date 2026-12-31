module

public import Fir.LeanIR.Spec.Ownership.Store

/-! The answer of `isShared` is known in each arm. A binding with the role `flag` remembers it, so that a later `cases` on
the same name has one arm. A jump can hand over an open object together with the answer. -/

@[expose] public section
namespace Fir.LeanIR.Spec.RC
open Lean Lean.Compiler
variable {a : WordSize} {m : Module} {tier clo lax : Bool} {R : Assumptions a tier clo lax} {J L : Sites}
  {F G : Cells a} {Φ Ψ : Facts} {Γ Δ Θ : Context} {result t u : ImpureType} {k : Code} {x y j : FVarId}
  {γ δ σ : Locals a} {base hold fund : List Location} {fr : List (Frame a)} {sc : Scope a} {rt : Runtime a} {h : Heap a}
  {v w : Value a} {i l : Location} {js : List Nat} {n : Nat}

theorem sharedSplit {d : LCNF.LetDecl .impure} (soft : tier = true) (rhs : d.value = .isShared x)
    (ty : ImpureType.ofExpr? d.type = some (.scalar .uint8)) (new : x ≠ d.fvarId)
    (accessed : access .read x Γ = some (t,Δ))
    (fast : Excl R m result (⟨d.fvarId,.scalar .uint8,.flag true⟩ :: Γ) x k J (prune Φ d.fvarId))
    (slow : Body R m result (⟨d.fvarId,.scalar .uint8,.flag false⟩ :: Γ) k J (prune Φ d.fvarId)) :
    Body R m result Γ (.let d k) J Φ := by
  intro base fr σ F hold stack cont rt sc γ G here
  obtain ⟨v,_,read,_⟩ := access_sound here.model accessed
  have op := operand read here.names
  have next (b : Bool) : Here J result (prune Φ d.fvarId) F base σ rt.heap (boundScope sc d.fvarId (shareFlag b))
      (⟨d.fvarId,.scalar .uint8,.flag b⟩ :: Γ) (⟨d.fvarId,shareFlag b,.flag b⟩ :: γ) G :=
    ⟨.cons rfl rfl here.model,congrArg ((d.fvarId,shareFlag b) :: ·) here.names,here.res,here.joins.push,here.more,
      here.kept,here.facts.push _ _,here.loans⟩
  apply readyWith
  refine ⟨keptProducer_of_type ty (by simp) (by rw [rhs]; trivial),?_⟩
  intro pre p
  cases loc : v.loc? with
  | none =>
    refine stopped soft (.read op.lookup (fun _ pt => pre.live (extend read _) pt)
      (.inr (.inr (.inr (.inr rhs)))) ty (by simp [rhs,ReadShape,loc])) ?_
    intro o next e
    have run := code_step e
    simp [runCode,evalLet,rhs,ty,op.lookup,loc,need,Bind.bind,Except.bind] at run
  | some i =>
    obtain ⟨c,old,live⟩ := pre.live (extend read _) loc
    have act : runCode m p ⟨.code sc (.let d k),fr,rt⟩ sc (.let d k) =
        .ok ⟨.code (boundScope sc d.fvarId (shareFlag (p.choose c))) k,fr,rt⟩ := by
      simp [runCode,evalLet,rhs,ty,op.lookup,loc,need,live_of old live,Bind.bind,Except.bind,pure,Except.pure]
      cases p.choose c <;> rfl
    refine readOnly (γ := γ ++ σ) act (stack.align (next (p.choose c)).names) ⟨.refl _,fun _ mem => .inl mem⟩ ?_ soft pre
    have there := next (p.choose c)
    change Ready R m base _ (cut ((⟨d.fvarId,shareFlag (p.choose c),.flag (p.choose c)⟩ :: γ) ++ σ))
    cases b : p.choose c with
    | false => rw [b] at there; exact slow stack cont rt _ _ G there
    | true =>
      rw [b] at there
      refine fast stack cont rt _ _ G there ⟨i,c,?_,old,p.sound c b⟩
      have hv : v = .object (.heap i) := by
        cases v with
        | object q => cases q <;> first | contradiction | (cases loc; rfl)
        | _ => contradiction
      subst hv
      refine get_iff.mpr ?_
      change List.lookup x ((d.fvarId,_) :: sc.env) = _
      rw [lookup_ne new]; exact get_iff.mp op.lookup

/-! ### One arm -/

def tagOf (fast : Bool) : Nat := if fast then 0 else 1

def plainAlt : LCNF.Alt .impure → Bool
  | .ctorAlt i _ => !i.isRef
  | .default _ => true
  | _ => false

theorem pickAt {cs : LCNF.Cases .impure} {alt : LCNF.Alt .impure} {fast : Bool} {F : Cells a}
    (stack : Stack m base fr σ F hold) (names : sc.env = env γ) (look : roleOf cs.discr Γ = some (t,.flag fast))
    (model : Models fund Γ γ) (found : cs.alts.find? (chooses (tagOf fast)) = some alt) (plain : plainAlt alt)
    (tail : Ready R m base ⟨.code sc alt.getCode,fr,rt⟩ (cut (γ ++ σ))) :
    Ready R m base ⟨.code sc (.cases cs),fr,rt⟩ (cut (γ ++ σ)) := by
  obtain ⟨v,_,get,_,grant,_,read,_⟩ := model.focus look
  obtain rfl : v = shareFlag fast := grant
  have op := operand (read rfl) names
  have discr : discriminator rt.heap (shareFlag fast) = .ok (tagOf fast) := by cases fast <;> rfl
  have av : AltReady (a := a) (shareFlag fast) alt := by
    cases alt with
    | alt => contradiction
    | ctorAlt i _ =>
      change false = i.isRef
      simpa [plainAlt] using plain
    | default => trivial
  apply ready
  intro _ p
  refine ⟨cut (γ ++ σ),controlStep rfl (.branch ⟨op.lookup,extend op.live _⟩ discr found av
    ⟨stack.align names,.refl _,fun _ mem => .inl mem⟩),?_⟩
  intro o _ next stepEq
  obtain ⟨n,alt',act,picked,_,rfl⟩ := branch_run op.lookup (code_step stepEq)
  rw [discr] at act; cases act
  rw [found] at picked; cases picked
  exact tail

theorem pick {cs : LCNF.Cases .impure} {alt : LCNF.Alt .impure} {fast : Bool} (look : roleOf cs.discr Γ = some (t,.flag fast))
    (found : cs.alts.find? (chooses (tagOf fast)) = some alt) (plain : plainAlt alt)
    (tail : Body R m result Γ alt.getCode J Φ) : Body R m result Γ (.cases cs) J Φ :=
  fun stack cont rt sc γ G here => pickAt stack here.names look here.model found plain (tail stack cont rt sc γ G here)

theorem pickExcl {cs : LCNF.Cases .impure} {alt : LCNF.Alt .impure} {fast : Bool} (look : roleOf cs.discr Γ = some (t,.flag fast))
    (found : cs.alts.find? (chooses (tagOf fast)) = some alt) (plain : plainAlt alt)
    (tail : Excl R m result Γ x alt.getCode J Φ) : Excl R m result Γ x (.cases cs) J Φ :=
  fun stack cont rt sc γ G here only =>
    pickAt stack here.names look here.model found plain (tail stack cont rt sc γ G here only)

/-! ### A jump that keeps the roles -/

theorem land {args : Array Arg} {vs : Array (Value a)} {d : LCNF.FunDecl .impure} {b : Env a} {old : Joins a} {out : Locals a}
    (stack : Stack m base fr σ F hold) (here : Here J result Φ F base σ rt.heap sc Γ γ G)
    (whereAt : sc.joins.lookup j = some ⟨d,b,old⟩) (saved : Captured L old b)
    (act : args.mapM sc.arg = .ok vs) (inputs : Inputs d.params.toList vs.toList)
    (new : Models (locals σ base).owned Θ out) (al : env out = (pairs d.params.toList vs.toList).reverse ++ b)
    (still : holes out = holes γ)
    (owners : (locals out (locals σ base).owned).owned.Perm (locals γ (locals σ base).owned).owned)
    (less : ∀ i ∈ (locals out (locals σ base).owned).borrowed, i ∈ (locals γ (locals σ base).owned).borrowed)
    (facts : Ψ.Hold G (Anchored F (locals σ base).owned (holes σ)) (env out))
    (tail : Here L result Ψ F base σ rt.heap ⟨(pairs d.params.toList vs.toList).reverse ++ b,old,sc.result⟩ Θ out G →
      Ready R m base ⟨.code ⟨(pairs d.params.toList vs.toList).reverse ++ b,old,sc.result⟩ d.value,fr,rt⟩ (cut (out ++ σ))) :
    Ready R m base ⟨.code sc (.jmp j args),fr,rt⟩ (cut (γ ++ σ)) := by
  have bound := inputs.bindAt b
  have there : Here L result Ψ F base σ rt.heap ⟨(pairs d.params.toList vs.toList).reverse ++ b,old,sc.result⟩ Θ out G := by
    refine ⟨new,al.symm,here.res,saved.prepend _,here.more,here.kept,al ▸ facts,fun i mem => ?_⟩
    rw [holes_under still]
    refine (here.loans i ?_).mono (fun _ h => h) fun l mem => ?_
    · rw [(splitRoots _ _ _).2] at mem ⊢
      exact List.mem_append.mpr ((List.mem_append.mp mem).imp_left (less i))
    · rw [(splitRoots _ _ _).1] at mem ⊢
      exact owners.mem_iff.mpr mem
  apply ready
  refine ⟨jumpInputs_of_check whereAt act (.inl inputs),?_⟩
  intro pre p
  refine ⟨cut (out ++ σ),controlStep still (.jump whereAt act bound
    ⟨stack.align there.names,stack.same owners,fun i mem => .inl (by
      change i ∈ (codeRoots m fr (out ++ σ) base).borrowed at mem
      rw [stack.lenders] at mem ⊢
      exact List.mem_append.mpr ((List.mem_append.mp mem).imp_left (less i)))⟩),?_⟩
  intro o _ next e
  have run := code_step e
  simp [runCode,whereAt,need,act,bound,Bind.bind,Except.bind,pure,Except.pure] at run
  subst next
  exact tail there

/-- The jumps of an expanded reset. The fast arm passes the object with its open fields, and the slow arm passes nothing.
Both pass the answer of `isShared`. -/
inductive Token (Γ : Context) : Arg → ImpureType → Role → Context → Prop where
  | hollow {x : FVarId} {u : ImpureType} {js : List Nat} : roleOf x Γ = some (u,.hollow js) → Token Γ (.fvar x) .object (.hollow js) (setRole x .moved Γ)
  | none : Token Γ .erased .erased (.own 0) Γ
  | move {x : FVarId} {t : ImpureType} {Δ : Context} : access .spend x Γ = some (t,Δ) → t.isObjectField →
      Token Γ (.fvar x) t (.own 0) Δ

/-- The token takes the share and the open fields of its argument. -/
theorem Token.sound {arg : Arg} {r : Role} (token : Token Γ arg t r Δ) (model : Models fund Γ γ) (names : sc.env = env γ) :
    ∃ v δ, sc.arg arg = .ok v ∧ HasType v .tobject ∧ HasType v t ∧ Grant fund v r ∧ Models fund Δ δ ∧ env δ = env γ ∧
      (∀ q i, (locals (⟨q,v,r⟩ :: δ) fund).owned.count i = (locals γ fund).owned.count i) ∧
      (∀ q, ∀ i ∈ (locals (⟨q,v,r⟩ :: δ) fund).borrowed, i ∈ (locals γ fund).borrowed) ∧
      ∀ q i k, holes (⟨q,v,r⟩ :: δ) i k ↔ holes γ i k := by
  cases token with
  | none => exact ⟨.erased,γ,rfl,rfl,rfl,trivial,model,rfl,fun _ _ => rfl,fun _ _ h => h,fun _ i k => by simp [holes]⟩
  | @hollow x u js look =>
    obtain ⟨v,ρ,get,_,grant,xs,_,next⟩ := model.focus look
    obtain ⟨δ,post,same,ys,_,_⟩ := next .moved trivial
    obtain ⟨l,rfl⟩ : ∃ l, v = .object (.heap l) := by
      cases v with
      | object q => cases q <;> first | exact ⟨_,rfl⟩ | contradiction
      | _ => contradiction
    have top := fun q => Focus.at ([] : Locals a) δ q (.object (.heap l)) (.hollow js)
    refine ⟨.object (.heap l),δ,get_iff.mpr (names ▸ get),(show HasType (.object (.heap l)) .tobject from rfl),
      (show HasType (.object (.heap l)) .object from rfl),grant,post,same,fun q i => ?_,fun q i mem => ?_,fun q i k => ?_⟩
    · have := (top q).count fund i
      simp only [List.nil_append] at this
      rw [this,xs.count,ys.count]; simp [Role.shares]
    · have := ((top q).loans fund i).mp mem
      simp only [Role.lends,Bool.false_eq_true,false_and,false_or,List.nil_append,ys.loans] at this
      exact (xs.loans _ i).mpr (.inr this)
    · have := (top q).opened i k
      simp only [List.nil_append] at this
      rw [this,xs.opened,ys.opened]; simp [Role.opens]
  | @move x t Δ use ref =>
    obtain ⟨v,δ,read,ty,post,same,_,move⟩ := access_sound model use
    refine ⟨v,δ,(operand read names).lookup,ty.widen (.inr ⟨rfl,ref⟩),ty,trivial,post,same,fun q i => ?_,fun q i mem => ?_,
      fun q i k => ?_⟩
    · rw [ownTokens]; exact (move.count_eq i).symm
    · exact borrowSubset model use post same i (by cases e : v.loc? <;> simpa [locals,e] using mem)
    · rw [← access_holes model use post same]; simp [holes]

theorem passToken {d : LCNF.FunDecl .impure} {arg : Arg} {c : FVarId} {tok flag : Param} {r : Role} {fast : Bool}
    {Φ' : Facts} (ev : site j J = some (d,n,L)) (params : d.params = #[tok,flag])
    (tokTy : ImpureType.ofExpr? tok.type = some .tobject) (flagTy : ImpureType.ofExpr? flag.type = some (.scalar .uint8))
    (token : Token Γ arg t r Δ) (known : roleOf c Γ = some (u,.flag fast)) (drop : spent (Δ.take (Δ.length - n)))
    (after : Φ' = jumpFacts ((Δ.take (Δ.length - n)).map (·.name)) d.params.toList [arg,.fvar c] Φ)
    (tail : Body R m result
      (⟨flag.fvarId,.scalar .uint8,.flag fast⟩ :: ⟨tok.fvarId,t,r⟩ :: Δ.drop (Δ.length - n)) d.value L Φ') :
    Body R m result Γ (.jmp j #[arg,.fvar c]) J Φ := by
  intro base fr σ F hold stack cont rt sc γ G here
  obtain ⟨b,old,front,whereAt,len,decomp,saved⟩ := here.joins.find ev
  obtain ⟨f,_,getF,_,grantF,_,_,_⟩ := here.model.focus known
  obtain rfl : f = shareFlag fast := grantF
  obtain ⟨v,δ,get,val,ty,grant,post,same,owners,less,still⟩ := token.sound here.model here.names
  obtain ⟨valid,align,paid⟩ := post.discard _ drop
  have parts : env δ = front ++ b := same.trans (here.names.symm.trans decomp)
  have size := post.length
  rw [parts,List.length_append,len] at size
  have len' : Δ.length - n = front.length := by omega
  rw [parts,len',List.drop_left] at align
  have frontNames : front.map (·.1) = (Δ.take (Δ.length - n)).map (·.name) := by
    rw [List.map_take,← post.names,parts,List.map_append,len',← List.length_map (f := (·.1)),List.take_left]
  have act : [arg,.fvar c].mapM sc.arg = .ok [v,shareFlag fast] := by
    have : sc.arg (.fvar c) = .ok (shareFlag fast) := get_iff.mpr (here.names ▸ getF)
    simp [List.mapM_cons,get,this,Bind.bind,Except.bind,pure,Except.pure]
  let out : Locals a := ⟨flag.fvarId,shareFlag fast,.flag fast⟩ :: ⟨tok.fvarId,v,r⟩ :: δ.drop (Δ.length - n)
  have inputs : Inputs d.params.toList (#[v,shareFlag fast] : Array (Value a)).toList := by
    rw [params]; exact .cons tokTy val (.cons flagTy rfl .nil)
  have names : env out = (pairs d.params.toList (#[v,shareFlag fast] : Array (Value a)).toList).reverse ++ b := by
    change (flag.fvarId,_) :: (tok.fvarId,_) :: env (δ.drop _) = _
    rw [len',align,params]; rfl
  have facts : Φ'.Hold G (Anchored F (locals σ base).owned (holes σ)) (env out) := by
    rw [names,after]
    exact jumpFacts_hold act decomp frontNames here.facts
  have flagNone : (shareFlag (a := a) fast).loc? = none := by cases fast <;> rfl
  have same' : ∀ base, locals out base = locals (⟨tok.fvarId,v,r⟩ :: δ.drop (Δ.length - n)) base := fun base => by
    simp [out,locals,flagNone]
  have tops := fun ξ : Locals a => Focus.at ([] : Locals a) ξ tok.fvarId v r
  refine land stack here whereAt saved (by rw [Array.mapM_eq_mapM_toList]; simp only [act]; rfl) inputs
    (.cons (show HasType (shareFlag fast) (.scalar .uint8) from rfl)
      (show Grant _ (shareFlag fast) (.flag fast) from rfl) (.cons ty grant valid)) names ?_ ?_ ?_ facts (fun there => tail stack cont rt _ out G there)
  · have eq := post.holesDrop _ drop
    funext i k
    rw [Bool.eq_iff_iff,← still tok.fvarId i k]
    have e1 := (tops (δ.drop (Δ.length - n))).opened i k
    have e2 := (tops δ).opened i k
    simp only [List.nil_append,eq] at e1 e2
    rw [e2,← e1]; simp [out,holes]
  · rw [same',List.perm_iff_count]
    intro i
    rw [← owners tok.fvarId i]
    have e1 := (tops (δ.drop (Δ.length - n))).count (locals σ base).owned i
    have e2 := (tops δ).count (locals σ base).owned i
    simp only [List.nil_append,paid] at e1 e2
    rw [e1,e2]
  · intro i mem
    rw [same'] at mem
    refine less tok.fvarId i ?_
    have e1 := (tops (δ.drop (Δ.length - n))).loans (locals σ base).owned i
    have e2 := (tops δ).loans (locals σ base).owned i
    simp only [List.nil_append] at e1 e2
    exact e2.mpr ((e1.mp mem).imp_right (borrowedDrop _ _ _ i))

/-- A join whose body writes to its only parameter. The object stays exclusive. -/
theorem passExcl {d : LCNF.FunDecl .impure} {p : Param} {Φ' : Facts} (ev : site j J = some (d,n,L))
    (params : d.params = #[p]) (ty : ImpureType.ofExpr? p.type = some .object)
    (use : access .spend x Γ = some (.object,Δ)) (drop : spent (Δ.take (Δ.length - n)))
    (after : Φ' = jumpFacts ((Δ.take (Δ.length - n)).map (·.name)) d.params.toList [.fvar x] Φ)
    (tail : Excl R m result (⟨p.fvarId,.object,.own 0⟩ :: Δ.drop (Δ.length - n)) p.fvarId d.value L Φ') :
    Excl R m result Γ x (.jmp j #[.fvar x]) J Φ := by
  intro base fr σ F hold stack cont rt sc γ G here only
  obtain ⟨l,c,at_,cell,ex⟩ := only
  obtain ⟨b,old,front,whereAt,len,decomp,saved⟩ := here.joins.find ev
  obtain ⟨v,δ,get,_,val,_,post,same,owners,less,still⟩ := (Token.move use rfl).sound here.model here.names
  obtain rfl : v = .object (.heap l) := Except.ok.inj (get.symm.trans at_)
  obtain ⟨valid,align,paid⟩ := post.discard _ drop
  have parts : env δ = front ++ b := same.trans (here.names.symm.trans decomp)
  have size := post.length
  rw [parts,List.length_append,len] at size
  have len' : Δ.length - n = front.length := by omega
  rw [parts,len',List.drop_left] at align
  have frontNames : front.map (·.1) = (Δ.take (Δ.length - n)).map (·.name) := by
    rw [List.map_take,← post.names,parts,List.map_append,len',← List.length_map (f := (·.1)),List.take_left]
  let v : Value a := .object (.heap l)
  have act : [(.fvar x : Arg)].mapM sc.arg = .ok [v] := by
    simp [List.mapM_cons,get,Bind.bind,Except.bind,pure,Except.pure,v]
  let out : Locals a := ⟨p.fvarId,v,.own 0⟩ :: δ.drop (Δ.length - n)
  have inputs : Inputs d.params.toList (#[v] : Array (Value a)).toList := by rw [params]; exact .cons ty val .nil
  have names : env out = (pairs d.params.toList (#[v] : Array (Value a)).toList).reverse ++ b := by
    change (p.fvarId,_) :: env (δ.drop _) = _
    rw [len',align,params]; rfl
  have facts : Φ'.Hold G (Anchored F (locals σ base).owned (holes σ)) (env out) := by
    rw [names,after]
    exact jumpFacts_hold act decomp frontNames here.facts
  refine land stack here whereAt saved (by rw [Array.mapM_eq_mapM_toList]; simp only [act]; rfl) inputs
    (.cons val (show Grant _ v (.own 0) from trivial) valid) names ?_ ?_ ?_ facts (fun there => tail stack cont rt _ out G there ⟨l,c,?_,cell,ex⟩)
  · have eq := post.holesDrop _ drop
    funext i k
    rw [Bool.eq_iff_iff,← still p.fvarId i k]
    have := congrFun (congrFun eq i) k
    unfold holes at this
    simp only [out,holes,List.any_cons,Bool.false_or]
    rw [this]
  · rw [List.perm_iff_count]
    intro i
    rw [← owners p.fvarId i,ownTokens,ownTokens,List.count_append,List.count_append,paid]
  · intro i mem
    refine less p.fvarId i ?_
    simp only [out,locals,v,Value.loc?] at mem ⊢
    exact borrowedDrop _ _ _ i mem
  · refine get_iff.mpr ?_
    change List.lookup p.fvarId ((pairs d.params.toList (#[v] : Array (Value a)).toList).reverse ++ b) = _
    rw [← names]; simp [out,env,v]

end Fir.LeanIR.Spec.RC
