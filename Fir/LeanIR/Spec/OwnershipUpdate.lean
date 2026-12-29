import Fir.LeanIR.Spec.OwnershipMove

/-! A reset successor keeps the flag and a reservation for every field
moved into a register. The receiver remains unavailable to a callee. -/
namespace Fir.LeanIR.Spec.RC.Fields
open Lean Lean.Compiler Reset
variable {a : WordSize} {m : Module} {tier clo lax : Bool} {R : Assumptions a tier clo lax} {hold : List Location}
  {J : Sites} {d : LCNF.FunDecl .impure} {e : LCNF.LetDecl .impure}
  {x y z : FVarId} {t u result : ImpureType} {k : Code} {Γ Δ Θ : Context}
  {base fund : List Location} {γ δ σ : Locals a} {fr : List (Frame a)}
  {sc : Scope a} {rt : Runtime a} {tok flag : Param} {h : Heap a} {i j : Nat}
  {c : HeapCell a} {js : List Nat} {fast : Bool} {cs : LCNF.Cases .impure}
  {f : Name} {decl : Decl} {args : Array Arg} {v : Value a}

/-- The sharing flag selects the path. The same invariant handles an empty
reservation and any number of moved object fields. For an empty reservation
exclusivity comes from the test. An open slot supplies it through ownership. -/
def Update (R : Assumptions a tier clo lax) (m : Module) (result : ImpureType) (J : Sites)
    (Γ : Context) (x y : FVarId) (fast : Bool) (js : List Nat) (k : Code) : Prop :=
  ∀ {base fr σ hold}, Stack m base fr σ (held := hold) → Returns R m base fr σ result →
    ∀ (rt : Runtime a) (sc : Scope a) (γ : Locals a),
      Models (locals σ base).owned Γ γ → sc.env = env γ → sc.result = some result →
      Captured J sc.joins sc.env → ∀ i, (fast → sc.get x = .ok (.object (.heap i))) →
      sc.get y = .ok (shareFlag fast) → (js ≠ [] → fast) →
      (fast → js = [] → Unique rt sc x) →
      Ready R m base ⟨.code sc k,fr,rt⟩ ⟨γ ++ σ,mask i js⟩

theorem openToken (needed : js ≠ []) (ne : flag.fvarId ≠ tok.fvarId)
    (body : Update R m result J (ctx tok flag true Δ) tok.fvarId flag.fvarId true js k) :
    PendingStore R m result J Δ tok flag js k := by
  intro base fr σ hold stack cont rt sc δ i model eq res captured
  let v := Value.object (a := a) (.heap i)
  let scope := boundScope (boundScope sc tok.fvarId v) flag.fvarId (shareFlag true)
  let dst : Locals a := ⟨flag.fvarId,shareFlag true,.own 0⟩ :: ⟨tok.fvarId,v,.own 0⟩ :: δ
  have post : Models (locals σ base).owned (ctx tok flag true Δ) dst :=
    (model.own tok.fvarId (show HasType v .object from rfl)).own _ rfl
  have al : scope.env = env dst := by simp [scope,boundScope,eq,env,dst]
  apply body stack cont rt scope dst post al res captured.push.push i _ _ (by simp) (fun _ eq => (needed eq).elim)
  · intro _
    simp [scope,boundScope,Scope.get,List.lookup,need,beq_eq_false_iff_ne.mpr (Ne.symm ne),v]
  · simp [scope,boundScope,Scope.get,need]

theorem closedToken (ne : flag.fvarId ≠ tok.fvarId)
    (body : Update R m result J (ctx tok flag fast Δ) tok.fvarId flag.fvarId fast [] k) :
    Consumer R m result J Δ tok flag fast k := by
  intro base fr σ hold stack cont rt sc δ v model eq res captured ty ex
  let scope := boundScope (boundScope sc tok.fvarId v) flag.fvarId (shareFlag fast)
  let dst : Locals a := ⟨flag.fvarId,shareFlag fast,.own 0⟩ :: ⟨tok.fvarId,v,.own 0⟩ :: δ
  have post : Models (locals σ base).owned (ctx tok flag fast Δ) dst := (model.own _ ty).own _ rfl
  have al : scope.env = env dst := by simp [scope,boundScope,eq,env,dst]
  have one : ∃ i, fast → scope.get tok.fvarId = .ok (.object (.heap i)) ∧ Unique rt scope tok.fvarId := by
    by_cases b : fast
    · obtain ⟨i,c,rfl,old,owner⟩ := ex b
      have look : scope.get tok.fvarId = .ok (.object (.heap i)) := by
        simp [scope,boundScope,Scope.get,List.lookup,need,beq_eq_false_iff_ne.mpr (Ne.symm ne)]
      exact ⟨i,fun _ => ⟨look,i,c,look,old,owner⟩⟩
    · exact ⟨0,fun h => (b h).elim⟩
  obtain ⟨i,one⟩ := one
  have ok := body stack cont rt scope dst post al res captured.push.push i (fun h => (one h).1)
    (by simp [scope,boundScope,Scope.get,need]) (by simp) (fun h _ => (one h).2)
  rw [mask_empty] at ok; exact ok

theorem declare (tail : Update R m result ((d,Γ.length)::J) Γ x y fast js k) :
    Update R m result J Γ x y fast js (.jp d k) := by
  intro base fr σ hold stack cont rt sc γ model eq res captured i token flag ok unique
  apply ready
  intro _ p
  refine ⟨⟨γ ++ σ,mask i js⟩,.control (.jp ⟨stack.align (sc := extendJoin sc d) eq,
    .refl _,fun _ mem => .inl mem⟩),?_⟩
  intro o _ next ev
  have run := code_step ev
  cases run
  apply tail stack cont rt (extendJoin sc d) γ model eq res _ i token flag ok unique
  have len : sc.env.length = Γ.length := by rw [eq,model.length]
  rw [← len]
  exact .cons d [] captured

theorem choose (name : cs.discr = y) (use : access .read y Γ = some (t,Δ))
    (pick : Pick cs fast k)
    (a1 : fast → Opened R m result J Γ x js k)
    (a2 : fast = false → Body R m result Γ k J) :
    Update R m result J Γ x y fast js (.cases cs) := by
  intro base fr σ hold stack cont rt sc γ model eq res captured i token flag ok unique
  obtain ⟨v,_,r,_⟩ := access_sound model use
  rw [(operand r eq).lookup] at flag
  cases flag
  have op : Operand γ sc cs.discr (shareFlag fast) := by rw [name]; exact operand r eq
  apply select stack eq op pick
  cases fast
  · have nil : js = [] := by apply Classical.byContradiction; intro h; cases ok h
    rw [nil,mask_empty]; exact a2 rfl stack cont rt sc γ model eq res captured
  · exact a1 rfl stack cont rt sc γ model eq res captured i (token rfl) (unique rfl)

theorem extendToken {w : Value a} (ne : e.fvarId ≠ x) (get : sc.get x = .ok v) :
    (boundScope sc e.fvarId w).get x = .ok v := by
  simpa [boundScope,Scope.get,List.lookup,beq_eq_false_iff_ne.mpr (Ne.symm ne)] using get

theorem immediate (soft : tier = true)
    (ty : ImpureType.ofExpr? e.type = some u) (fit : fits t u)
    (rhs : Atomic a m Γ e t) (small : Check.mayHeap t = false)
    (nx : e.fvarId ≠ x) (ny : e.fvarId ≠ y)
    (tail : Update R m result J (bind Γ e t) x y fast js k) :
    Update R m result J Γ x y fast js (.let e k) := by
  intro base fr σ hold stack cont rt sc γ model eq res captured i token flag ok unique
  obtain ⟨g,v,rule,effect,val⟩ := rhs rt.heap sc γ σ model eq
  have imm := val.noLoc small
  have same : g = rt.heap := by cases effect <;> first | rfl | contradiction
  subst g
  have ck := fits_sound fit val
  have post := model.own e.fvarId val
  have align : (boundScope sc e.fvarId v).env = env (⟨e.fvarId,v,.own 0⟩ :: γ) :=
    congrArg ((e.fvarId,v) :: ·) eq
  apply readyWith
  refine ⟨keptProducer_of_leaf rule ty ck,?_⟩
  intro pre p
  refine advanceTo (dst := ⟨(⟨e.fvarId,v,.own 0⟩ :: γ) ++ σ,mask i js⟩)
    (next := ⟨.code (boundScope sc e.fvarId v) k,fr,rt⟩) soft ?_ (stack.align align) ?_
    (tail stack cont rt _ _ post align res captured.push i (fun b => extendToken nx (token b))
      (extendToken ny flag) ok (by
        intro go nil
        obtain ⟨l,c,look,get,ex⟩ := unique go nil
        exact ⟨l,c,extendToken nx look,get,ex⟩))
  · intro o; simp only [step,advance,rule.run ty ck]; rfl
  · simp only [List.cons_append,locals,imm]
    refine ⟨⟨_,_,_,_,.refl,⟨rfl,fun _ i => .inl rfl,?_⟩,.refl⟩,pre.heap.permissions⟩
    intro obj bad
    have e : rt.heap = rt.heap.push {object := obj} := bad
    have := congrArg Array.size e; simp at this

theorem owner (stack : Stack m base fr σ (held := hold)) (model : Models (locals σ base).owned Γ γ)
    (eq : sc.env = env γ) (get : sc.get x = .ok (.object (.heap i)))
    (use : access .spend x Γ = some (t,Δ)) :
    ∃ δ, Models (locals σ base).owned Δ δ ∧ sc.env = env δ ∧
      (codeRoots m fr (γ ++ σ) base).owned.Perm
        (i :: (hold ++ (locals δ (locals σ base).owned).owned)) := by
  obtain ⟨_,δ,read,_,post,same,_,move⟩ := access_sound model use
  rw [(operand read eq).lookup] at get; cases get
  refine ⟨δ,post,eq.trans same.symm,?_⟩
  rw [stack.owners]
  have lexical : (locals γ (locals σ base).owned).owned.Perm
      (i :: (locals δ (locals σ base).owned).owned) := by
    simpa [Change,tokens,Value.loc?] using move
  exact (lexical.append_left hold).trans List.perm_middle

theorem isolate (stack : Stack m base fr σ (held := hold)) (model : Models (locals σ base).owned Γ γ)
    (eq : sc.env = env γ) (get : js ≠ [] → sc.get x = .ok (.object (.heap i)))
    (accessed : (if js == [] then some Γ else (access .spend x Γ).map Prod.snd) = some Δ)
    (one : js ≠ [] → (codeRoots m fr (γ ++ σ) base).owned.count i ≤ 1) :
    Reserved (mask i js) (codeRoots m fr (γ ++ σ) base).shares ∧
    ∃ δ, Models (locals σ base).owned Δ δ ∧ sc.env = env δ ∧
      ∀ l ∈ (locals δ (locals σ base).owned).owned,
        l ∈ (locals γ (locals σ base).owned).owned ∧ Closed (mask i js) l := by
  by_cases nil : js = []
  · simp [nil] at accessed
    subst Δ
    rw [nil,mask_empty]
    exact ⟨by simp [Reserved,Closed,noSlots],γ,model,eq,fun _ h => ⟨h,fun _ => rfl⟩⟩
  simp [nil] at accessed
  obtain ⟨t,use⟩ := accessed
  obtain ⟨δ,post,align,move⟩ := owner stack model eq (get nil) use
  have lexical : (locals γ (locals σ base).owned).owned.Perm
      (i :: (locals δ (locals σ base).owned).owned) := by
    have all := move
    rw [stack.owners] at all
    exact (List.perm_append_left_iff (l := hold)).mp (all.trans List.perm_middle.symm)
  have count := one nil
  rw [move.count_eq] at count
  simp at count
  refine ⟨?_,δ,post,align,?_⟩
  · intro l ne
    by_cases h : l = i
    · subst l; exact List.count_pos_iff.mpr (move.mem_iff.mpr List.mem_cons_self)
    · exact (ne (by simp [Closed,mask,beq_eq_false_iff_ne.mpr h])).elim
  · intro l mem
    have ne : l ≠ i := by
      intro e; subst l
      have := List.count_pos_iff.mpr mem
      omega
    exact ⟨lexical.mem_iff.mpr (List.mem_cons_of_mem _ mem),by simp [Closed,mask,beq_eq_false_iff_ne.mpr ne]⟩

theorem releaseValue {check : Bool} {r : Roots}
    (pre : Maintained m rt.heap (mask i js) (Spec.pay r.shares v))
    (shape : ∀ n ∈ js, ∃ c b, rt.heap[i]? = some c ∧ c.exclusive ∧
      c.object = .ctor b ∧ n < b.objectFields.size)
    (owner : js ≠ [] → 0 < r.shares i) (noLoan : js ≠ [] → i ∉ r.borrowed)
    (back : ∀ l ∈ r.borrowed, l ∈ r.owned)
    (repr : v.matchesType .tobject) (guard : check || v.loc?.isSome)
    (refs : ReferenceFields rt.heap) :
    ∃ g, Spec.release rt.heap v check none = .ok g ∧ Reserved (mask i js) r.shares ∧
      Permissions g (mask i js) r := by
  have keep : Reserved (mask i js) r.shares := by
    intro l ne
    by_cases same : l = i
    · subst l; exact owner fun e => ne (by simp [Closed,e,mask])
    · exact False.elim (ne (by simp [Closed,mask,beq_eq_false_iff_ne.mpr same]))
  obtain ⟨g,run⟩ := pre.release_progress keep refs repr
  have act : releaseAt rt.heap.size rt.heap v = .ok g := run
  have actual : Spec.release rt.heap v check none = .ok g := by
    cases check
    · simp at guard; simpa [Spec.release,ensure,guard,Bind.bind,Except.bind] using act
    · exact run
  have post := pre.release keep actual
  refine ⟨g,actual,keep,fun l mem => .inl (back _ mem),?_⟩
  intro l n op
  simp [mask] at op
  obtain ⟨rfl,mem⟩ := op
  obtain ⟨c,b,old,ex,obj,lt⟩ := shape n mem
  have ne : js ≠ [] := List.ne_nil_of_mem mem
  have pos := owner ne
  obtain ⟨d,atL,shape',per,frozen,rc⟩ := releaseBound (c := c) ⟨c,old,rfl,rfl,rfl,Nat.le_refl _⟩ act
  obtain ⟨d',found,lc⟩ := post.account.liveAt (Nat.add_pos_left pos _)
  rw [atL] at found; cases found
  have counts := (post.account.atCell atL lc).2
  simp [HeapCell.exclusive] at ex
  simp [ValidRC,per,frozen,ex.1.1.2,ex.1.2] at counts
  have num : r.shares l = 1 ∧ slotCount g (mask l js) l = 0 := by omega
  refine ⟨num.1,num.2,noLoan ne,fun cell found => ?_⟩
  rw [atL] at found; cases found
  exact ⟨per.trans ex.1.1.2,frozen.trans ex.1.2,b,shape'.trans obj,lt⟩

theorem drop {check : Bool} (soft : tier = true) (hasSlots : fast → js ≠ [])
    (get : access .spend z Γ = some (t,Δ)) (valid : rcType t check)
    (keep : js ≠ [] → ∃ t Θ, access .spend x Δ = some (t,Θ))
    (tail : Update R m result J Δ x y fast js k) :
    Update R m result J Γ x y fast js (.dec z 1 check false none k) := by
  intro base fr σ hold stack cont rt sc γ model eq res captured i token flag ok unique
  obtain ⟨v,δ,read,val,post,same,_,move⟩ := access_sound model get
  obtain ⟨repr,guard⟩ := rc_repr val valid
  have look := (operand read eq).lookup
  have al := eq.trans same.symm
  apply readyWith
  intro pre p
  let r := codeRoots m fr (δ ++ σ) base
  have paid : (codeRoots m fr (γ ++ σ) base).shares = Spec.pay r.shares v :=
    tokenShares (by unfold r; exact stack.under move)
  have reserve : js ≠ [] → 0 < r.shares i := by
    intro h
    obtain ⟨_,_,used⟩ := keep h
    obtain ⟨_,_,_,perm⟩ := owner stack post al (token (ok h)) used
    exact List.count_pos_iff.mpr (perm.mem_iff.mpr List.mem_cons_self)
  have noLoan : js ≠ [] → i ∉ r.borrowed := by
    intro h mem
    obtain ⟨n,mem'⟩ := List.exists_mem_of_ne_nil js h
    apply (pre.heap.opened i n (by simp [mask,mem'])).choose_spec.choose_spec.2.2.1
    change i ∈ (codeRoots m fr (γ ++ σ) base).borrowed
    rw [codeRoots,stack.saved,(splitRoots γ σ base).2]
    unfold r at mem
    rw [codeRoots,stack.saved,(splitRoots δ σ base).2] at mem
    exact List.mem_append.mpr ((List.mem_append.mp mem).imp_left (borrowSubset model get post same i))
  have maint : Maintained m rt.heap (mask i js) (Spec.pay r.shares v) := by
    rw [← paid]; exact pre.heap.maintained
  obtain ⟨g,act,safe,perm⟩ := releaseValue maint (fun n mem => by
    obtain ⟨c,b,old,ex,_,_,obj,lt⟩ := pre.heap.opened i n (by simp [mask,mem])
    exact ⟨c,b,old,ex,obj,lt⟩) reserve noLoan (stack.backed post) repr guard (referenceFields pre.heap)
  refine advanceTo (dst := ⟨δ ++ σ,mask i js⟩)
    (next := ⟨.code sc k,fr,{rt with heap := g}⟩) soft ?_ (stack.align al) ?_
    (tail stack cont _ sc δ post al res captured i token flag ok (fun h eq => (hasSlots h eq).elim))
  · intro o; simp [step,advance,runCode,look,act,ensure,Bind.bind,Except.bind,pure,Except.pure]
  · refine ⟨⟨_,_,_,_,.refl,⟨rfl,safe,fun w h => ?_⟩,.refl⟩,perm⟩
    rw [look] at h; cases h; exact paid

theorem resume (stack : Stack m base fr σ (held := hold)) (cont : Returns R m base fr σ result)
    (model : Models (locals σ base).owned Δ δ) (align : sc.env = env δ) (res : sc.result = some result)
    (captured : Captured J sc.joins sc.env) (token : fast → sc.get x = .ok (.object (.heap i)))
    (flag : sc.get y = .ok (shareFlag fast)) (ok : js ≠ [] → fast) (hasSlots : fast → js ≠ [])
    (fit : edgeFits tier t u) (nx : e.fvarId ≠ x) (ny : e.fvarId ≠ y)
    (tail : Update R m result J (bind Δ e (boundType t u)) x y fast js k) (val : HasType v t) :
    Ready R m base ⟨.ret v,.bind sc e.fvarId u k :: fr,rt⟩ ⟨δ ++ σ,mask i js⟩ := by
  obtain ck | ⟨soft,_,_,bad⟩ := edge_type val fit
  case inr =>
    apply readyWith
    intro _ _
    exact stopped soft (.bind bad) fun o next h => by
      simp [step,advance,continueLet,bad,Bind.bind,Except.bind] at h
  have repr : HasType v (boundType t u) := by unfold boundType; split <;> assumption
  have post := model.own e.fvarId repr
  have eq : (boundScope sc e.fvarId v).env = env (⟨e.fvarId,v,.own 0⟩ :: δ) :=
    congrArg ((e.fvarId,v) :: ·) align
  unfold HasType at ck
  apply ready
  intro _ p
  refine ⟨⟨(⟨e.fvarId,v,.own 0⟩ :: δ) ++ σ,mask i js⟩,.control (.resume ck
    ⟨stack.align eq,?_,?_⟩),?_⟩
  · change (codeRoots m fr ((⟨e.fvarId,v,.own 0⟩ :: δ) ++ σ) base).owned.Perm
      ((codeRoots m fr (δ ++ σ) base).add v false).owned
    refine (stack.bound _ v _).trans ?_
    cases h : v.loc? <;> simp [tokens,h,Roots.add]
  · intro l mem
    left
    change l ∈ ((codeRoots m fr (δ ++ σ) base).add v false).borrowed
    cases h : v.loc? <;> simp [atCut,State.roots,codeRoots,locals,Roots.add,h,stack.saved] at mem ⊢ <;> exact mem
  · intro o _ next act
    simp [step,advance,continueLet,ck,Bind.bind,Except.bind,pure,Except.pure] at act
    subst next
    exact tail stack cont _ _ _ post eq res captured.push i (fun h => extendToken nx (token h))
      (extendToken ny flag) ok (fun h eq => (hasSlots h eq).elim)

theorem host {q : Request a} (soft : tier = true) (rule : HostRule m q) (mode : q.resultMode = .owned)
    (keep : Reserved (mask i js) (codeRoots m fr γ base).shares)
    (back : CallerBacked rt.heap (mask i js) (codeRoots m fr γ base) q)
    (tail : ∀ (v : Value a) rt, HasType v q.result →
      Ready R m base ⟨.ret v,fr,rt⟩ ⟨γ,mask i js⟩) :
    Ready R m base ⟨.call q.name q.args,fr,rt⟩ ⟨γ,mask i js⟩ := by
  apply readyWith
  intro pre p
  refine ⟨⟨γ,mask i js⟩,.inr ⟨soft,.of_host rule (rule.closed keep pre) back,fun o adm wf => ?_⟩,?_⟩
  · cases typed : q.typed rt.heap with
    | false =>
      have stop := rule.untyped_stop (p := p) (fr := fr) typed o
      exact ⟨fun _ h => by rw [stop] at h; contradiction,fun _ _ => .domain q rule typed⟩
    | true =>
    have progress := rule.progressReserved (policy := p) wf adm typed keep back pre
    refine ⟨?_,fun tr h => (progress.safe tr h).elim⟩
    intro next act
    cases progress with
    | done e => rw [e] at act; contradiction
    | more e use post => rw [e] at act; cases act; exact ⟨post.aligned,use⟩
  · intro o _ next act
    rw [step,rule.advance_eq] at act
    cases reply : external o q rt with
    | error fault => rw [reply] at act; cases fault <;> contradiction
    | ok pair =>
      obtain ⟨out,v⟩ := pair
      rw [reply] at act; cases act
      rw [mode]
      exact tail v out (host_type rule reply)

structure Import (m : Module) (f : Name) (decl : Decl) (t : ImpureType) : Prop where
  found : m.program.findDecl? f = some decl
  reg : (m.metaOf f).initClass = .regular
  ne : decl.params.isEmpty = false
  ty : ImpureType.ofExpr? decl.type = some t
  external : ∃ attr, decl.value = .extern attr ∧ isPanicCore f attr = false
  unique : (decl.params.toList.map (·.fvarId)).Nodup
  value : (t == .erased || t == .void) = false
  mode : (m.metaOf f).resultMode = .owned

theorem send {survivors : Context} (soft : tier = true) (hasSlots : fast → js ≠ [])
    (rhs : e.value = .fap f args) (ty : ImpureType.ofExpr? e.type = some u)
    (leaf : Import m f decl t) (fit : edgeFits tier t u)
    (pass : arguments Γ (callSignature tier decl.params.toList) args.toList = some Δ)
    (protect : (if js == [] then some Δ else (access .spend x Δ).map Prod.snd) = some survivors)
    (kept : held survivors decl.params.toList args.toList)
    (nx : e.fvarId ≠ x) (ny : e.fvarId ≠ y)
    (tail : Update R m result J (bind Δ e (boundType t u)) x y fast js k) :
    Update R m result J Γ x y fast js (.let e k) := by
  intro base fr σ hold stack cont rt sc γ model eq res captured i token flag ok unique
  obtain ⟨vs,δ,ls,ops,paid,post,same,move⟩ := arguments_sound model eq pass
  have align := eq.trans same.symm
  let r := locals (δ ++ σ) base
  have saved := suspend (decl := e) (t := u) (k := k) stack post align
  obtain ⟨inputs,perm⟩ := paid.edge r
  have full : (actuals decl.params.toList vs.toList r).owned.Perm
      (locals γ (locals σ base).owned).owned := by
    unfold r at perm ⊢
    rw [(splitRoots δ σ base).1] at perm
    exact perm.trans move.symm
  apply ready
  refine ⟨keptProducer_call rhs leaf.found leaf.ne ops.1 paid,?_⟩
  intro pre p
  have one (ne : js ≠ []) : (codeRoots m fr (δ ++ σ) base).owned.count i ≤ 1 := by
    obtain ⟨n,mem⟩ := List.exists_mem_of_ne_nil js ne
    have count : (codeRoots m fr (γ ++ σ) base).owned.count i = 1 :=
      (pre.heap.permissions.openSlot i n (by simp [mask,mem])).1
    rw [stack.owners,List.count_append,← full.count_eq,perm.count_eq,List.count_append] at count
    rw [stack.owners,List.count_append,← (splitRoots δ σ base).1]; unfold r at count; omega
  obtain ⟨safe,ε,heldModel,al,sponsors⟩ :=
    isolate stack post align (fun h => token (ok h)) protect one
  have loan : ∀ l ∈ r.borrowed, Closed (mask i js) l := by
    intro l mem
    unfold r at mem
    rw [(splitRoots δ σ base).2] at mem
    exact (sponsors l (heldModel.kept l ((List.mem_append.mp mem).elim (post.loans l) (stack.loans l)))).2
  have back : ∀ l ∈ (actuals decl.params.toList vs.toList r).borrowed,
      l ∈ r.owned ∧ Closed (mask i js) l := by
    have act := ops.1
    rw [Array.mapM_eq_mapM_toList] at act
    cases ev : args.toList.mapM sc.arg with
    | error => rw [ev] at act; contradiction
    | ok vals =>
      rw [ev] at act; cases act
      rw [List.toList_toArray]
      intro l mem
      rcases held_spec heldModel al ev kept r l mem with old | own
      · exact ⟨saved.loans _ old,loan _ old⟩
      · unfold r; rw [(splitRoots δ σ base).1]; exact sponsors l own
  refine ⟨⟨δ ++ σ,mask i js⟩,.control (.send rhs ty (extendArgs ops σ)
    ⟨saved.aligned,?_⟩),?_⟩
  · simp only [atCut,State.roots,saved.saved,actual_roots leaf.found]
    obtain ⟨own,lend⟩ := heldArgs decl.params.toList vs.toList r hold
    refine ⟨?_,fun l mem => ?_⟩
    · rw [stack.owners]; exact own.trans (full.append_left hold)
    · have b := back l (by rw [← lend]; exact mem)
      exact .inr ⟨own.mem_iff.mpr (List.mem_append_right _ (perm.mem_iff.mpr
        (List.mem_append_right _ b.1))),b.2⟩
  · intro o _ next ev
    have run := code_step ev
    simp [runCode,evalLet,rhs,ty,need,ops.1,Bind.bind,Except.bind,pure,Except.pure] at run
    subst next
    rcases inputs with good | ⟨_,bad⟩
    · obtain ⟨attr,kind,leafOk⟩ := leaf.external
      let q : Request a := ⟨f,decl.params,t,vs,(m.metaOf f).publicIO,attr,.owned⟩
      have len : decl.params.size = vs.size := by simpa using good.length
      have rule : HostRule m q :=
        ⟨leaf.reg,by simpa [q,Array.isEmpty,len] using leaf.ne,
          ⟨rfl,decl,leaf.found,kind,rfl,leaf.ty,rfl,leaf.mode,_,good.bind,good.dispatch leaf.unique⟩,
          leafOk,leaf.value⟩
      have lent : CallerBacked rt.heap (mask i js) (codeRoots m (.bind sc e.fvarId u k :: fr)
          (δ ++ σ) base) q := by
        rw [codeRoots,saved.saved]
        intro l mem
        simp only [requestRoots,← Array.foldl_toList,Array.toList_zip] at mem
        exact .own (List.mem_append_right _ (back l ((heldArgs _ _ _ hold).2 ▸ mem)).1)
      exact host soft rule rfl safe lent (fun _ _ val =>
        resume stack cont post align res captured token flag ok hasSlots fit nx ny tail val)
    · apply readyWith
      intro _ _
      refine stopped soft (.argument leaf.found bad) (closed := .mismatch leaf.found bad) fun o next h => by
        simp [step,advance,invoke,leaf.found,need,bad.bindAt [],Bind.bind,Except.bind] at h

end Fir.LeanIR.Spec.RC.Fields
