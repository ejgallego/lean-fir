import Fir.LeanIR.Spec.OwnershipWrite

/-! The two jumps of an expanded reset consume the same share, once
by moving it into the token and once by releasing it. Preserve the
correlation between the token and the flag across the lexical jump. -/
namespace Fir.LeanIR.Spec.RC.Reset
open Lean Lean.Compiler
variable {a : WordSize} {m : Module} {tier clo lax : Bool} {R : Assumptions a tier clo lax} {hold : List Location}
  {J : Sites} {d : LCNF.FunDecl .impure} {e : LCNF.LetDecl .impure}
  {x y : FVarId} {t result : ImpureType} {k : Code} {Γ Δ : Context}
  {base : List Location} {γ δ σ : Locals a} {fr : List (Frame a)}
  {sc : Scope a} {rt : Runtime a} {cs : LCNF.Cases .impure}
  {fast : Bool} {tok flag : Param} {v : Value a}

def tag (fast : Bool) := if fast then 0 else 1
def simple : LCNF.Alt .impure → Bool
  | .ctorAlt i _ => !i.isRef
  | .default _ => true

structure Pick (cs : LCNF.Cases .impure) (fast : Bool) (k : Code) : Prop where
  arm : ∃ alt, cs.alts.find? (chooses (tag fast)) = some alt ∧ simple alt ∧ alt.getCode = k

theorem select {o : OpenSlots} (stack : Stack m base fr σ (held := hold))
    (align : sc.env = env γ) (op : Operand γ sc cs.discr (shareFlag fast))
    (pick : Pick cs fast k) (tail : Ready R m base ⟨.code sc k,fr,rt⟩ ⟨γ ++ σ,o⟩) :
    Ready R m base ⟨.code sc (.cases cs),fr,rt⟩ ⟨γ ++ σ,o⟩ := by
  obtain ⟨alt,found,ordinary,rfl⟩ := pick.arm
  have discr : discriminator rt.heap (shareFlag fast) = .ok (tag fast) := by cases fast <;> rfl
  have av : AltReady (a := a) (shareFlag fast) alt := by
    cases alt with
    | alt => contradiction
    | ctorAlt i _ =>
      change false = i.isRef
      simpa [simple] using ordinary
    | default => trivial
  apply ready
  intro _ p
  refine ⟨⟨γ ++ σ,o⟩,.control (.branch ⟨op.lookup,extend op.live _⟩ discr found av
    ⟨stack.align align,.refl _,fun _ mem => .inl mem⟩),?_⟩
  intro o _ next stepEq
  obtain ⟨n,alt',act,picked,_,rfl⟩ := branch_run op.lookup (code_step stepEq)
  rw [discr] at act; cases act
  rw [found] at picked; cases picked
  exact tail

def ctx (tok flag : Param) (fast : Bool) (Δ : Context) : Context :=
  ⟨flag.fvarId,.scalar .uint8,.own 0⟩ ::
  ⟨tok.fvarId,if fast then .object else .erased,.own 0⟩ :: Δ

def Consumer (R : Assumptions a tier clo lax) (m : Module) (result : ImpureType) (J : Sites)
    (Δ : Context) (tok flag : Param) (fast : Bool) (k : Code) : Prop :=
  ∀ {base fr σ hold}, Stack m base fr σ (held := hold) → Returns R m base fr σ result →
    ∀ (rt : Runtime a) (sc : Scope a) (δ : Locals a) (v : Value a),
      Models (locals σ base).owned Δ δ → sc.env = env δ → sc.result = some result →
      Captured J sc.joins sc.env → HasType v (if fast then .object else .erased) →
      (fast → ∃ i c, v = .object (.heap i) ∧ rt.heap[i]? = some c ∧ c.exclusive) →
      Ready R m base ⟨.code (boundScope (boundScope sc tok.fvarId v) flag.fvarId (shareFlag fast)) k,fr,rt⟩
        (cut ((⟨flag.fvarId,shareFlag fast,.own 0⟩ :: ⟨tok.fvarId,v,.own 0⟩ :: δ) ++ σ))

theorem consume (name : cs.discr = flag.fvarId) (pick : Pick cs fast k)
    (tail : Body R m result (ctx tok flag fast Δ) k J) :
    Consumer R m result J Δ tok flag fast (.cases cs) := by
  intro base fr σ hold stack cont rt sc δ v model eq res js val _
  let scope := boundScope (boundScope sc tok.fvarId v) flag.fvarId (shareFlag fast)
  let dst : Locals a := ⟨flag.fvarId,shareFlag fast,.own 0⟩ :: ⟨tok.fvarId,v,.own 0⟩ :: δ
  have al : scope.env = env dst := by simp [scope,boundScope,eq,env,dst]
  apply select stack al _ pick
  · exact tail stack cont rt scope dst ((model.own _ val).own _ rfl) al res js.push.push
  · rw [name]; exact ⟨by simp [scope,boundScope,Scope.get,need],.here (by decide)⟩

theorem jumpPairAt {args : Array Arg} {scope : Scope a} {o : OpenSlots}
    (params : d.params = #[tok,flag]) (tokenTy : ImpureType.ofExpr? tok.type = some .tobject)
    (flagTy : ImpureType.ofExpr? flag.type = some (.scalar .uint8))
    (stack : Stack m base fr σ (held := hold))
    (model : Models (locals σ base).owned Δ δ)
    (eq : sc.env = env δ) (res : scope.result = sc.result)
    (hit : scope.joins.lookup d.fvarId = some ⟨d,sc.env,sc.joins⟩)
    (closed : ∀ i ∈ (locals σ base).owned, Closed o i)
    (val : HasType v (if fast then .object else .erased))
    (ops : Operands γ scope args #[v,shareFlag fast])
    (move : (locals γ (locals σ base).owned).owned.Perm
      (tokens v ++ (locals δ (locals σ base).owned).owned))
    (tail : Ready R m base
      ⟨.code (boundScope (boundScope sc tok.fvarId v) flag.fvarId (shareFlag fast)) d.value,fr,rt⟩
      ⟨(⟨flag.fvarId,shareFlag fast,.own 0⟩ :: ⟨tok.fvarId,v,.own 0⟩ :: δ) ++ σ,o⟩) :
    Ready R m base ⟨.code scope (.jmp d.fvarId args),fr,rt⟩ ⟨γ ++ σ,o⟩ := by
  let target := boundScope (boundScope sc tok.fvarId v) flag.fvarId (shareFlag fast)
  let dst : Locals a := ⟨flag.fvarId,shareFlag fast,.own 0⟩ :: ⟨tok.fvarId,v,.own 0⟩ :: δ
  have al : target.env = env dst := by simp [target,boundScope,eq,env,dst]
  have post : Models (locals σ base).owned (ctx tok flag fast Δ) dst :=
    (model.own _ val).own _ rfl
  have pair : Inputs d.params.toList [v,shareFlag fast] := by
    rw [params]
    exact .cons tokenTy (val.widen (.inr ⟨rfl,by cases fast <;> rfl⟩)) (.cons flagTy rfl .nil)
  have bound : bindParams sc.env d.params #[v,shareFlag fast] = .ok target.env := by
    rw [Inputs.bindAt sc.env (vs := #[v,shareFlag fast]) pair,params]; rfl
  have saved : ∀ i ∈ (codeRoots m fr (dst ++ σ) base).borrowed, Closed o i := by
    rw [codeRoots,stack.saved,(splitRoots dst σ base).2]
    intro i mem
    exact closed i ((List.mem_append.mp mem).elim (post.loans i) (stack.loans i))
  have align : Aligned (dst ++ σ) (.code ⟨target.env, sc.joins, scope.result⟩ d.value) fr := by
    rw [res]; exact stack.align (sc := target) al
  apply ready
  refine ⟨jumpInputs_of_check hit ops.1 (.inl pair),?_⟩
  intro _ p
  refine ⟨⟨dst ++ σ,o⟩,.control (.jump hit (extendArgs ops σ) bound
    ⟨align,?_,fun i mem => .inr ⟨stack.backed post i mem,saved i mem⟩⟩),?_⟩
  · change (codeRoots m fr (dst ++ σ) base).owned.Perm (codeRoots m fr (γ ++ σ) base).owned
    refine stack.same ?_
    change (locals (⟨tok.fvarId,v,.own 0⟩ :: δ) _).owned.Perm _
    rw [ownTokens]; exact move.symm
  · intro o _ next e
    have run := code_step e
    change runCode _ _ _ scope _ = _ at run
    have act : args.mapM scope.arg = .ok #[v,shareFlag fast] := ops.1
    simp only [runCode,hit,need,act,bound,Bind.bind,Except.bind,pure,Except.pure] at run
    rw [res] at run
    cases run; exact tail

theorem jumpPair {args : Array Arg}
    (params : d.params = #[tok,flag]) (tokenTy : ImpureType.ofExpr? tok.type = some .tobject)
    (flagTy : ImpureType.ofExpr? flag.type = some (.scalar .uint8))
    (stack : Stack m base fr σ (held := hold)) (cont : Returns R m base fr σ result)
    (model : Models (locals σ base).owned Δ δ)
    (eq : sc.env = env δ) (res : sc.result = some result) (js : Captured J sc.joins sc.env)
    (val : HasType v (if fast then .object else .erased))
    (ex : fast → ∃ i c, v = .object (.heap i) ∧ rt.heap[i]? = some c ∧ c.exclusive)
    (ops : Operands γ (boundScope (extendJoin sc d) y (shareFlag fast)) args #[v,shareFlag fast])
    (move : (locals γ (locals σ base).owned).owned.Perm
      (tokens v ++ (locals δ (locals σ base).owned).owned))
    (tail : Consumer R m result J Δ tok flag fast d.value) :
    Ready R m base ⟨.code (boundScope (extendJoin sc d) y (shareFlag fast)) (.jmp d.fvarId args),
      fr,rt⟩ (cut (γ ++ σ)) := by
  exact jumpPairAt params tokenTy flagTy stack model eq rfl
    (by simp [boundScope,extendJoin]) (fun _ _ _ => rfl) val ops move
    (tail stack cont rt sc δ v model eq res js val ex)

def send (j x flag : FVarId) (fast : Bool) : Code :=
  .jmp j #[if fast then .fvar x else .erased,.fvar flag]

end Fir.LeanIR.Spec.RC.Reset
