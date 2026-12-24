import Fir.LeanIR.Spec.OwnershipReset

/-! An exclusive reset token and a fresh allocation may feed the same
reuse join. The receiver is exclusive on both paths. Erased input data
still has to provide the requested word slot. -/
namespace Fir.LeanIR.Spec.RC
open Lean Lean.Compiler
variable {a : WordSize} {m : Module} {tier : Bool} {R : Assumptions a tier}
  {J L : Sites} {d : LCNF.FunDecl .impure} {e : LCNF.LetDecl .impure}
  {x y j z : FVarId} {t result : ImpureType} {k : Code} {Γ Δ : Context}
  {base : List Location} {γ σ : Locals a} {fr : List (Frame a)}
  {sc : Scope a} {rt : Runtime a} {cs : LCNF.Cases .impure}
  {fast : Bool} {tok flag : Param} {n : Nat}

def Unique (rt : Runtime a) (sc : Scope a) (x : FVarId) :=
  ∃ i c, sc.get x = .ok (.object (.heap i)) ∧ rt.heap[i]? = some c ∧ c.exclusive

def Reusing (R : Assumptions a tier) (m : Module) (result : ImpureType)
    (J : Sites) (Γ : Context) (x : FVarId) (k : Code) : Prop :=
  ∀ {base fr σ}, Stack m base fr σ → Returns R m base fr σ result →
    ∀ (rt : Runtime a) (sc : Scope a) (γ : Locals a),
      Models (locals σ base).owned Γ γ → sc.env = env γ → sc.result = some result →
      Captured J sc.joins sc.env → Unique rt sc x →
      Ready R m base ⟨.code sc k,fr,rt⟩ (cut (γ ++ σ))

theorem reuseFresh {l} (proof : Reusing R m result J Γ x k) :
    Initializing R m result J Γ x l k :=
  fun stack cont rt sc γ model eq res js i c _ get old ex _ _ =>
    proof stack cont rt sc γ model eq res js ⟨i,c,get,old,ex⟩

theorem reuseWord {slot} (soft : tier = true)
    (read : access .read y Γ = some (.scalar .usize,Δ)) (tail : Body R m result Γ k J) :
    Reusing R m result J Γ x (.uset x slot y k) := by
  intro base fr σ stack cont rt sc γ model eq res js h
  obtain ⟨i,c,get,old,ex⟩ := h
  by_cases ok : ∃ obj : Constructor a, c.object = .ctor obj ∧ obj.layout.numObjs ≤ slot ∧
        slot < obj.layout.numObjs + obj.layout.numUSizes
  · obtain ⟨obj,shape,fits⟩ := ok
    exact fill soft (.inl ⟨_,_,_,rfl⟩) (fillWord read fits) (initialized tail)
      stack cont rt sc γ model eq res js i c obj get old ex shape rfl
  · apply readyWith
    intro _ p
    apply stopped soft (.word get old ex ok)
    intro o next act
    have live : c.live := by simp [HeapCell.exclusive] at ex; exact ex.1.1.1
    obtain ⟨w,look,ty⟩ := getScalar model eq read
    cases w <;> try contradiction
    have run := code_step act
    simp only [runCode,look,get,modifyCtor,Value.loc?,need,live_of old live,ensure,ex,
      ↓reduceIte,Bind.bind,Except.bind,pure,Except.pure] at run
    cases shape : c.object <;> rw [shape] at run <;> try contradiction
    rename_i obj
    obtain ⟨_,edit,_⟩ := bind_ok run
    obtain ⟨_,index,_⟩ := bind_ok edit
    unfold Constructor.usizeIndex at index
    obtain ⟨_,stepIx,_⟩ := bind_ok index
    obtain ⟨_,test,_⟩ := bind_ok stepIx
    exact ok ⟨obj,shape,by simpa [Constructor.layout] using ensure_ok test⟩

theorem reuseScalar {slot off st e} (soft : tier = true)
    (read : access .read y Γ = some (.scalar st,Δ))
    (ty : ImpureType.ofExpr? e = some (.scalar st)) (scalar : st ≠ .usize)
    (tail : Body R m result Γ k J) :
    Reusing R m result J Γ x (.sset x slot off y e k) := by
  intro base fr σ stack cont rt sc γ model eq res js h
  obtain ⟨i,c,get,old,ex⟩ := h
  by_cases ok : ∃ obj : Constructor a, c.object = .ctor obj ∧
      slot = obj.layout.numObjs + obj.layout.numUSizes ∧ off + st.byteWidth a ≤ obj.layout.scalarBytes
  · obtain ⟨obj,shape,fits⟩ := ok
    exact fill soft (.inr (.inl ⟨_,_,_,_,_,rfl⟩)) (fillScalar read ty ⟨scalar,fits⟩) (initialized tail)
      stack cont rt sc γ model eq res js i c obj get old ex shape rfl
  · apply readyWith
    intro _ p
    apply stopped soft (.scalarSlot get old ex ty scalar ok)
    intro o next act
    have live : c.live := by simp [HeapCell.exclusive] at ex; exact ex.1.1.1
    obtain ⟨w,look,rfl⟩ := getScalar model eq read
    have run := code_step act
    have be : (ImpureType.scalar w.type == ImpureType.scalar w.type) = true := by cases w <;> rfl
    simp only [runCode,look,ty,Option.some_beq_some,be,get,modifyCtor,Value.loc?,need,live_of old live,
      ensure,ex,↓reduceIte,Bind.bind,Except.bind,pure,Except.pure] at run
    cases shape : c.object <;> rw [shape] at run <;> try contradiction
    rename_i obj
    obtain ⟨_,edit,_⟩ := bind_ok run
    unfold Constructor.write at edit
    obtain ⟨_,body,_⟩ := bind_ok edit
    obtain ⟨_,width,_⟩ := bind_ok body
    unfold Constructor.width at width
    obtain ⟨_,test,_⟩ := bind_ok width
    have fits := ensure_ok test
    simp only [Bool.and_eq_true,beq_iff_eq,decide_eq_true_eq] at fits
    exact ok ⟨obj,shape,fits.1.2,fits.2⟩

def receiver (p : Param) (Δ : Context) (n : Nat) : Context :=
  ⟨p.fvarId,.object,.own 0⟩ :: Δ.drop (Δ.length - n)

/-- A one-argument join inherits exclusivity from the actual receiver,
even when its caller discards additional lexical bindings. -/
theorem reuseJump {p : Param} (ev : site j J = some (d,n,L))
    (param : d.params = #[p]) (ty : ImpureType.ofExpr? p.type = some .object)
    (use : access .spend x Γ = some (.object,Δ))
    (drop : spent (Δ.take (Δ.length - n)))
    (tail : Reusing R m result L (receiver p Δ n) p.fvarId d.value) :
    Reusing R m result J Γ x (.jmp j #[.fvar x]) := by
  intro base fr σ stack cont rt sc γ model eq res js ex
  obtain ⟨i,c,get,old,owner⟩ := ex
  obtain ⟨v,δ,read,val,post,same,_,move⟩ := access_sound model use
  rw [(operand read eq).lookup] at get
  cases get
  obtain ⟨b,oldJs,front,whereAt,len,decomp,saved⟩ := js.find ev
  obtain ⟨valid,align,paid⟩ := post.discard _ drop
  have split : env δ = front ++ b := same.trans (eq.symm.trans decomp)
  have size := post.length
  rw [split,List.length_append,len] at size
  rw [split,show Δ.length - n = front.length by omega,List.drop_left] at align
  let w : Value a := .object (.heap i)
  let out := ⟨p.fvarId,w,Role.own 0⟩ :: δ.drop (Δ.length - n)
  let scope : Scope a := ⟨(p.fvarId,w)::b,oldJs,sc.result⟩
  have al : scope.env = env out := by
    unfold out; rw [show Δ.length - n = front.length by omega]
    exact congrArg ((p.fvarId,w) :: ·) align.symm
  have new : Models (locals σ base).owned (receiver p Δ n) out := valid.own _ val
  have inputs : Inputs d.params.toList [w] := by rw [param]; exact .cons ty val .nil
  have bound : bindParams b d.params #[w] = .ok scope.env := by
    rw [Inputs.bindAt b (vs := #[w]) inputs,param]; rfl
  have ops : Operands γ sc #[.fvar x] #[w] := by
    constructor
    · rw [Array.mapM_eq_mapM_toList]
      simp [Scope.arg,(operand read eq).lookup]; rfl
    · intro a h; simp at h; subst a; exact ⟨_,read⟩
  apply ready
  intro _ pol
  refine ⟨cut (out ++ σ),.control (.jump whereAt (extendArgs ops σ) bound
    ⟨stack.align (sc := scope) al,?_,fun i mem => .inr ⟨stack.backed new i mem,fun _ => rfl⟩⟩),?_⟩
  · change (codeRoots m fr (out ++ σ) base).owned.Perm (codeRoots m fr (γ ++ σ) base).owned
    rw [stack.owners,stack.owners]
    unfold out; rw [ownTokens,paid]; exact List.Perm.symm move
  · intro o _ next act
    have run := code_step act
    simp [runCode,whereAt,need,ops.1,bound,Bind.bind,Except.bind,pure,Except.pure] at run
    subst next
    exact tail stack cont rt scope out new al res saved.push
      ⟨i,c,by simp [scope,Scope.get,need,w],old,owner⟩

namespace Reset

def Active (R : Assumptions a tier) (m : Module) (result : ImpureType) (J : Sites)
    (Γ : Context) (x y : FVarId) (fast : Bool) (k : Code) : Prop :=
  ∀ {base fr σ}, Stack m base fr σ → Returns R m base fr σ result →
    ∀ (rt : Runtime a) (sc : Scope a) (γ : Locals a),
      Models (locals σ base).owned Γ γ → sc.env = env γ → sc.result = some result →
      Captured J sc.joins sc.env → Operand γ sc y (shareFlag fast) →
      (fast → Unique rt sc x) →
      Ready R m base ⟨.code sc k,fr,rt⟩ (cut (γ ++ σ))

theorem activate (ne : flag.fvarId ≠ tok.fvarId)
    (tail : Active R m result J (ctx tok flag fast Δ) tok.fvarId flag.fvarId fast k) :
    Consumer R m result J Δ tok flag fast k := by
  intro base fr σ stack cont rt sc δ v model eq res js val ex
  let scope := boundScope (boundScope sc tok.fvarId v) flag.fvarId (shareFlag fast)
  let dst : Locals a := ⟨flag.fvarId,shareFlag fast,.own 0⟩ :: ⟨tok.fvarId,v,.own 0⟩ :: δ
  have al : scope.env = env dst := by simp [scope,boundScope,eq,env,dst]
  apply tail stack cont rt scope dst ((model.own _ val).own _ rfl) al res js.push.push
    ⟨by simp [scope,boundScope,Scope.get,need],.here (by decide)⟩
  intro h
  obtain ⟨i,c,rfl,old,owner⟩ := ex h
  exact ⟨i,c,by simp [scope,boundScope,Scope.get,List.lookup,need,beq_eq_false_iff_ne.mpr (Ne.symm ne)],
    old,owner⟩

theorem activeJoin (tail : Active R m result ((d,Γ.length)::J) Γ x y fast k) :
    Active R m result J Γ x y fast (.jp d k) := by
  intro base fr σ stack cont rt sc γ model eq res js op owner
  apply ready
  intro _ p
  refine ⟨cut (γ ++ σ),.control (.jp ⟨stack.align (sc := extendJoin sc d) eq,
    .refl _,fun _ mem => .inl mem⟩),?_⟩
  intro o _ next ev
  have run := code_step ev
  cases run
  apply tail stack cont rt (extendJoin sc d) γ model eq res _ ⟨op.lookup,op.live⟩ owner
  have len : sc.env.length = Γ.length := by rw [eq,model.length]
  rw [← len]
  exact .cons d [] js

theorem activeWord {u} (rhs : e.value = .lit (.usize u))
    (ty : ImpureType.ofExpr? e.type = some (.scalar .usize))
    (nx : e.fvarId ≠ x) (ny : e.fvarId ≠ y)
    (tail : Active R m result J (bind Γ e (.scalar .usize)) x y fast k) :
    Active R m result J Γ x y fast (.let e k) := by
  intro base fr σ stack cont rt sc γ model eq res js op owner
  let v : Value a := .scalar (.usize (BitVec.ofNat _ u.toNat))
  have rule : Leaf rt.heap sc (γ ++ σ) e.value rt.heap v := by rw [rhs]; exact .lit rfl
  have ck : HasType v (.scalar .usize) := rfl
  have post := model.own e.fvarId ck
  have al : (boundScope sc e.fvarId v).env = env (⟨e.fvarId,v,.own 0⟩ :: γ) :=
    congrArg ((e.fvarId,v) :: ·) eq
  apply ready
  intro _ p
  refine ⟨cut ((⟨e.fvarId,v,.own 0⟩ :: γ) ++ σ),.data (.leaf rule ty ck (.immediate rfl)
    (stack.dest post al) ?_),?_⟩
  · rw [stack.owners,stack.owners,ownTokens]
  · intro o _ next act
    have run := code_step act
    rw [rule.run ty ck] at run
    cases run
    apply tail stack cont rt _ _ post al res js.push (operand (.there ny op.live) al)
    intro h
    obtain ⟨i,c,get,old,ex⟩ := owner h
    exact ⟨i,c,by simpa [boundScope,Scope.get,List.lookup,beq_eq_false_iff_ne.mpr (Ne.symm nx)]
      using get,old,ex⟩

theorem activeFast (name : cs.discr = y) (pick : Pick cs true k)
    (tail : Reusing R m result J Γ x k) :
    Active R m result J Γ x y true (.cases cs) := by
  intro base fr σ stack cont rt sc γ model eq res js op owner
  exact select stack eq (name ▸ op) pick (tail stack cont rt sc γ model eq res js (owner rfl))

theorem activeSlow (name : cs.discr = y) (pick : Pick cs false k)
    (tail : Body R m result Γ k J) :
    Active R m result J Γ x y false (.cases cs) := by
  intro base fr σ stack cont rt sc γ model eq res js op _
  exact select stack eq (name ▸ op) pick (tail stack cont rt sc γ model eq res js)

end Reset
end Fir.LeanIR.Spec.RC
