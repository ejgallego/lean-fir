import Fir.LeanIR.Spec.OwnershipSlots

/-! Open the slots demanded by the exclusive successor. A field in the
read set confers no share by itself. Moving it requires the exact parent,
the matching index and an exclusive cell, and reserves the index once. -/
namespace Fir.LeanIR.Spec.RC.Fields
open Lean Lean.Compiler Reset
variable {a : WordSize} {m : Module} {tier clo lax : Bool} {R : Assumptions a tier clo lax} {hold : List Location}
  {J : Sites} {d : LCNF.FunDecl .impure} {e : LCNF.LetDecl .impure}
  {x y z : FVarId} {t u result : ImpureType} {k : Code} {Γ Δ Θ : Context}
  {base fund : List Location} {γ δ σ : Locals a} {fr : List (Frame a)}
  {sc : Scope a} {rt : Runtime a} {tok flag : Param} {h : Heap a} {i j : Nat}
  {c : HeapCell a} {js : List Nat} {fs : Facts}

inductive Take (fs : Facts) (x : FVarId) : List Nat → Context → Context → Prop where
  | nil {Γ : Context} : Take fs x [] Γ Γ
  | cons {js j Γ Δ Θ t z : _} : Take fs x js Γ Δ → j ∉ js → (⟨x,.slot j,z⟩ : Field) ∈ fs →
      access (.inc 0) z Δ = some (t,Θ) → Take fs x (j::js) Γ Θ

theorem Take.run {n : Nat} (plan : Take fs x js Γ Δ) (stack : Stack m base fr σ (held := hold))
    (model : Models fund Γ γ) (eq : sc.env = env γ) (known : Known rt.heap sc fs)
    (stable : Stable (locals σ base).owned n Γ γ)
    (look : sc.get x = .ok (.object (.heap i))) (old : rt.heap[i]? = some c) (ex : c.exclusive) :
    ∃ δ, Models fund Δ δ ∧ env δ = env γ ∧ Stable (locals σ base).owned n Δ δ ∧
      Ghost rt.heap noSlots (codeRoots m fr (γ ++ σ) base).shares (mask i js)
        (codeRoots m fr (δ ++ σ) base).shares ∧
      ∀ n ∈ js, ∃ b, c.object = .ctor b ∧ n < b.objectFields.size := by
  induction plan with
  | nil => rw [mask_empty]; exact ⟨_,model,rfl,stable,.refl,by simp⟩
  | @cons js j Γ Δ Θ t z tail fresh mem use ih =>
    obtain ⟨δ,post,same,stable',ghost,slots⟩ := ih model stable
    obtain ⟨w,read,l,cell,src,atL,field,b,shape⟩ := known _ mem
    change sc.get x = _ at src
    rw [look] at src; cases src
    rw [old] at atL; cases atL
    obtain ⟨v,ε,seen,_,next,eq',_,move⟩ := access_frame (locals σ base).owned post use
    change sc.get z = _ at read
    rw [(operand seen (eq.trans same.symm)).lookup] at read; cases read
    change c.object.fields[j]? = some w at field
    refine ⟨ε,next,eq'.trans same,stable'.accessed post use next eq',?_,?_⟩
    · have paid : (codeRoots m fr (ε ++ σ) base).shares =
          Spec.pay (codeRoots m fr (δ ++ σ) base).shares w :=
        tokenShares (stack.under move)
      rw [paid]
      apply ghost.trans
      have act := Ghost.take (p := mask i (j::js)) (j := j)
        (r := (codeRoots m fr (δ ++ σ) base).shares) old ex (by simp [mask]) field
      rw [mask_close fresh] at act; exact act
    · intro n h
      rcases List.mem_cons.mp h with rfl | h
      · rw [shape] at field
        exact ⟨b,shape,(Array.getElem?_eq_some_iff.mp field).choose⟩
      · exact slots n h

/-- Reassign the shares before the current instruction. The source and
machine step are unchanged. A ghost move changes only the proof cut. -/
theorem before {s : State a} {src dst : Cut a} (soft : tier = true)
    (code : ∃ sc k, s.control = .code sc k)
    (ghost : Ghost s.rt.heap src.slots (s.roots m (locals src.vars base)).shares
      dst.slots (s.roots m (locals dst.vars base)).shares)
    (align : Aligned dst.vars s.control s.frames)
    (perm : Maintained m s.rt.heap dst.slots (s.roots m (locals dst.vars base)).shares →
      Permissions s.rt.heap dst.slots (s.roots m (locals dst.vars base)))
    (tail : Ready R m base s dst) : Ready R m base s src := by
  apply soonWith
  refine withCheck_iff.mpr ⟨tail.represented,?_⟩
  intro pre p
  have maint := ghost.preserves pre.heap.maintained
  have mid : Owned m s dst.vars dst.slots base :=
    ⟨align,maint.ownership (perm maint) pre.heap.global⟩
  obtain ⟨cut',rule,more⟩ := ready_step tail mid p
  refine ⟨cut',.inr ⟨soft,.of_code (by obtain ⟨_,_,e⟩ := code; simp [e])
    (by obtain ⟨_,_,e⟩ := code; intro _ _ h; rw [e] at h; cases h),fun oracle adm wf => ?_⟩,more⟩
  have check : (∀ next, step m p oracle s = .inr next →
      Aligned cut'.vars next.control next.frames ∧
      StepUse m s next dst.slots cut'.slots (locals dst.vars base) (locals cut'.vars base)) ∧
      (∀ tr, step m p oracle s = .inl (.goesWrong tr) → ShapeGuard m s) := by
    rcases rule with rule | gate
    · have progress := rule.progress (policy := p) wf adm mid
      refine ⟨?_,fun tr h => (progress.safe tr h).elim⟩
      intro next act
      cases progress with
      | done e => rw [e] at act; contradiction
      | more e use post => rw [e] at act; cases act; exact ⟨post.aligned,use⟩
    · exact gate.2.2 oracle adm wf
  refine ⟨fun next act => ?_,check.2⟩
  obtain ⟨al,⟨_,_,_,_,first,step,last⟩,rights⟩ := check.1 next act
  exact ⟨al,⟨_,_,_,_,ghost.trans first,step,last⟩,rights⟩

/-- On leaving the projection segment, forget unpaid field loans. This
changes no counts and keeps both retained shares and frame loans. -/
theorem finish {ls : LoanState} (soft : tier = true)
    (tail : Body R m result (close ls.depth Γ) k J) :
    Segment R m result J Γ k ls := by
  intro base fr σ hold stack cont rt sc γ fund model eq res captured _ stable _
  obtain ⟨δ,plain,same,_,shares⟩ := discharge model stable
  have al := eq.trans same.symm
  apply before (dst := cut (δ ++ σ)) soft ⟨_,_,rfl⟩ _ (stack.align al) _
    (tail stack cont rt sc δ plain al res captured)
  · change Ghost rt.heap noSlots (codeRoots m fr (γ ++ σ) base).shares
      noSlots (codeRoots m fr (δ ++ σ) base).shares
    unfold Roots.shares
    rw [stack.owners,stack.owners,shares]
    exact .refl
  · exact fun _ => ⟨fun i mem => .inl (stack.backed plain i mem),by simp [noSlots]⟩

theorem transfer {ls : LoanState} (soft : tier = true) (params : d.params = #[tok,flag])
    (tokenTy : ImpureType.ofExpr? tok.type = some .tobject)
    (flagTy : ImpureType.ofExpr? flag.type = some (.scalar .uint8))
    (diff : y ≠ x) (plan : Take ls.facts x js Γ Δ) (nonempty : js ≠ [])
    (use : access .spend x (close ls.depth Δ) = some (t,Θ))
    (tail : PendingStore R m result J Θ tok flag js d.value) :
    Edge R m result J Γ d x y true (Reset.send d.fvarId x y true) ls := by
  intro base fr σ hold stack cont rt sc γ fund model eq res captured _ stable known ex
  obtain ⟨i,c,get,old,exclusive⟩ := ex rfl
  obtain ⟨δ,post,same,stablePost,ghost,slots⟩ := plan.run stack model eq known stable get old exclusive
  obtain ⟨ε,plain,align,_,shares⟩ := discharge post stablePost
  have al := eq.trans (align.trans same).symm
  obtain ⟨v,η,read,_,final,same',_,move⟩ := access_sound plain use
  have look := (operand read al).lookup
  rw [get] at look; cases look
  let v := Value.object (a := a) (.heap i)
  let w := shareFlag (a := a) true
  let scope := boundScope (extendJoin sc d) y w
  let dst := ⟨y,w,Role.own 0⟩::ε
  have al' : scope.env = env dst := congrArg ((y,w)::·) al
  have model' := plain.own y (show HasType w (.scalar .uint8) from rfl)
  have held : (codeRoots m fr (dst ++ σ) base).owned.Perm
      (i :: (hold ++ (locals η (locals σ base).owned).owned)) := by
    have lexical : (locals dst (locals σ base).owned).owned.Perm
        ([i] ++ (locals η (locals σ base).owned).owned) := by
      change (locals ε (locals σ base).owned).owned.Perm _
      simpa [Change,tokens,Value.loc?] using move
    have all := stack.under lexical
    rw [stack.owners η] at all
    exact all
  let r := codeRoots m fr (dst ++ σ) base
  have count : r.owned.count i =
      hold.count i + (locals η (locals σ base).owned).owned.count i + 1 := by
    unfold r; rw [held.count_eq]; simp
  have positive : 0 < r.shares i := by simp [Roots.shares,count]
  obtain ⟨j,mem⟩ := List.exists_mem_of_ne_nil js nonempty
  obtain ⟨b,obj,_⟩ := slots j mem
  have valid (n) (mem : n ∈ js) : n < b.objectFields.size := by
    obtain ⟨d,e,lt⟩ := slots n mem
    rw [obj] at e; cases e; exact lt
  have matchShares : r.shares = (codeRoots m fr (δ ++ σ) base).shares := by
    unfold r Roots.shares
    rw [stack.owners,stack.owners]
    exact congrArg (fun xs => fun l => List.count l (hold ++ xs)) shares
  have prep : Ghost rt.heap noSlots
      (codeRoots m fr ((⟨y,w,.own 0⟩ :: γ) ++ σ) base).shares (mask i js) r.shares := by
    rw [matchShares]; exact ghost
  have separate (ok : Maintained m rt.heap (mask i js) r.shares) : i ∉ (locals σ base).owned := by
    intro atBase
    have more := List.count_pos_iff.mpr (final.kept _ atBase)
    have h := exclusive
    simp [HeapCell.exclusive] at h
    have rc := (ok.account.atCell old h.1.1.1).2
    simp [ValidRC,h.1.1.2,h.1.2,h.2,Roots.shares,count] at rc
    omega
  have rx : Reads x v dst := .there diff read
  have ry : Reads y w dst := .here (by decide)
  have ops : Operands dst scope #[.fvar x,.fvar y] #[v,w] := by
    refine ⟨?_,?_⟩
    · rw [Array.mapM_eq_mapM_toList]
      simp [Scope.arg,(operand rx al').lookup,(operand ry al').lookup,w,List.mapM_cons,
        Bind.bind,Except.bind,pure,Except.pure]; rfl
    · intro a mem; simp at mem; rcases mem with rfl | rfl
      · exact ⟨_,rx⟩
      · exact ⟨_,ry⟩
  have hit : scope.joins.lookup d.fvarId = some ⟨d,sc.env,sc.joins⟩ := by
    simp [scope,boundScope,extendJoin]
  have pair : Inputs d.params.toList [v,w] := by
    rw [params]
    exact .cons tokenTy rfl (.cons flagTy rfl .nil)
  apply soonWith
  refine ⟨jumpInputs_of_check hit ops.1 (.inl pair),?_⟩
  intro pre p
  have maint := prep.preserves pre.heap.maintained
  have absent := separate maint
  have noLoan : i ∉ r.borrowed := by
    unfold r
    rw [codeRoots,stack.saved,(splitRoots dst σ base).2]
    exact fun mem => absent ((List.mem_append.mp mem).elim (model'.loans i) (stack.loans i))
  refine ready_step (before (m := m) (base := base) (s := ⟨.code scope (Reset.send d.fvarId x y true),fr,rt⟩) (src := cut ((⟨y,w,.own 0⟩::γ) ++ σ))
    (dst := ⟨dst ++ σ,mask i js⟩) soft ⟨_,_,rfl⟩ prep (stack.align al')
    (fun ok => rights ok old exclusive obj valid positive noLoan (stack.backed model'))
    (jumpPairAt (scope := scope) (fast := true) (v := v) params tokenTy flagTy stack final (al.trans same'.symm)
      rfl hit ?_ rfl ops move
      (tail stack cont rt sc η i final (al.trans same'.symm) res captured))) pre p
  · intro l mem n
    have ne : l ≠ i := by intro eq; subst l; contradiction
    simp [mask,beq_eq_false_iff_ne.mpr ne]

end Fir.LeanIR.Spec.RC.Fields
