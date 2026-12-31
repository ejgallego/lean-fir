module

public import Fir.LeanIR.Spec.Proofs.Instructions
public import Fir.LeanIR.Spec.Proofs.Closure

/-! Control transfers can carry open slots. Binding maps are checked on both
lexical scopes, including the saved caller. Jumps use the environment that
was captured at the join definition, never a dynamically scoped substitute. -/

@[expose] public section
namespace Fir.LeanIR.Spec
open Lean Lean.Compiler
variable {a : WordSize} {base : List Location} {m : Module} {rt : Runtime a} {o : OpenSlots}
  {sc : Scope a} {γ δ : Locals a} {fr : List (Frame a)} {st : State a}
  {policy : ExclusivityPolicy a} {oracle : ExternalOracle a} {ctrl : Control a}

def extendJoin (sc : Scope a) (d : LCNF.FunDecl .impure) : Scope a :=
  {sc with joins := (d.fvarId,⟨d,sc.env,sc.joins⟩) :: sc.joins}

def chooses (n : Nat) : LCNF.Alt .impure → Bool
  | .ctorAlt i _ => i.cidx == n
  | .default _ => true

def AltReady (v : Value a) : LCNF.Alt .impure → Prop
  | .ctorAlt i _ => v.loc?.isSome = i.isRef
  | .default _ => True

structure RegularArgs (m : Module) (f : Name) (xs : Array (Value a)) (d : Decl)
    (env : Env a) (t : ImpureType) : Prop where
  found : m.program.findDecl? f = some d
  regular : (m.metaOf f).initClass = .regular
  nonempty : xs.isEmpty = false
  result : ImpureType.ofExpr? d.type = some t
  binds : bindParams [] d.params xs = .ok env

inductive ControlRule (m : Module) (base : List Location) (rt : Runtime a) (γ δ : Locals a) (o : OpenSlots) :
    Control a → List (Frame a) → Prop where
  | entry {f xs fr : _} :
      Rebind m base (atCut m (.initialize [] f xs) fr γ base) o (.call f xs) fr δ →
      ControlRule m base rt γ δ o (.initialize [] f xs) fr
  | jp {sc d k fr : _} :
      Rebind m base (codeRoots m fr γ base) o (.code (extendJoin sc d) k) fr δ →
      ControlRule m base rt γ δ o (.code sc (.jp d k)) fr
  | jump {sc : Scope a} {j args fr vs env : _} {jc : Join a} :
      sc.joins.lookup j = some jc → args.mapM sc.arg = .ok vs →
      bindParams jc.env jc.decl.params vs = .ok env →
      Rebind m base (codeRoots m fr γ base) o (.code ⟨env,jc.joins,sc.result⟩ jc.decl.value) fr δ →
      ControlRule m base rt γ δ o (.code sc (.jmp j args)) fr
  | branch {cs : LCNF.Cases .impure} {sc v n alt fr : _} :
      Operand γ sc cs.discr v → discriminator rt.heap v = .ok n →
      cs.alts.find? (chooses n) = some alt → AltReady v alt →
      Rebind m base (codeRoots m fr γ base) o (.code sc alt.getCode) fr δ →
      ControlRule m base rt γ δ o (.code sc (.cases cs)) fr
  | send {d : LCNF.LetDecl .impure} {sc f args t k vs fr : _} :
      d.value = .fap f args → ImpureType.ofExpr? d.type = some t → Operands γ sc args vs →
      Rebind m base (codeRoots m fr γ base) o (.call f vs) (.bind sc d.fvarId t k :: fr) δ →
      ControlRule m base rt γ δ o (.code sc (.let d k)) fr
  | enter {f xs env t k fr : _} {d : Decl} :
      RegularArgs m f xs d env t → d.value = .code k →
      Rebind m base (atCut m (.call f xs) fr γ base) o (.code {env,result := some t} k) fr δ →
      ControlRule m base rt γ δ o (.call f xs) fr
  | result {sc : Scope a} {x v w fr : _} :
      Operand γ sc x v →
      (match sc.result with | some t => checkedValue v t | none => pure v) = .ok w →
      Rebind m base (codeRoots m fr γ base) o (.ret w) fr δ →
      ControlRule m base rt γ δ o (.code sc (.return x)) fr
  | resume {sc x t k v mode w fr : _} :
      checkedValue v t = .ok w →
      Rebind m base (atCut m (.ret v mode) (.bind sc x t k :: fr) γ base) o
        (.code (boundScope sc x w) k) fr δ →
      ControlRule m base rt γ δ o (.ret v mode) (.bind sc x t k :: fr)
  /-- Applying a local value suspends the body, as a call does. -/
  | applyTo {d : LCNF.LetDecl .impure} {sc x args t k fn vs fr : _} :
      d.value = .fvar x args → ImpureType.ofExpr? d.type = some t →
      Operand γ sc x fn → Operands γ sc args vs →
      Rebind m base (codeRoots m fr γ base) o (.apply fn vs) (.bind sc d.fvarId t k :: fr) δ →
      ControlRule m base rt γ δ o (.code sc (.let d k)) fr
  /-- The application itself. The cut stays: closure and arguments belong to
  the control. Loans of the saved frames start at an owner there, because
  the applied cell may be freed. -/
  | apply {fn xs fr : _} :
      δ = γ → Reserved o (savedRoots m fr (locals γ base)).shares → xs.isEmpty = false → ApplyShape m rt.heap fn xs →
      ReferenceFields rt.heap →
      (∀ i ∈ (savedRoots m fr (locals γ base)).borrowed,
        CallerOwned rt.heap o (savedRoots m fr (locals γ base)) i) →
      ControlRule m base rt γ δ o (.apply fn xs) fr
  /-- An owned result meets the arguments left over by an excess application. -/
  | reapply {v xs fr : _} :
      Rebind m base (atCut m (.ret v .owned) (.apply xs :: fr) γ base) o (.apply v xs) fr δ →
      ControlRule m base rt γ δ o (.ret v .owned) (.apply xs :: fr)

private theorem control_progress {target : Control a} {fs : List (Frame a)}
    (wf : m.WF a) (adm : ExternalOracle.Admissible m oracle)
    (ok : Owned m ⟨ctrl,fr,rt⟩ γ o base)
    (plan : Rebind m base (atCut m ctrl fr γ base) o target fs δ)
    (run : advance m policy oracle ⟨ctrl,fr,rt⟩ = .ok (.inr ⟨target,fs,rt⟩))
    (legal : Transfer m ⟨ctrl,fr,rt⟩ ⟨target,fs,rt⟩ o o
      (atCut m ctrl fr γ base).shares (atCut m target fs δ base).shares) :
    Progress m base policy oracle ⟨ctrl,fr,rt⟩ γ δ o o :=
  progress_more wf adm ok run plan.aligned legal (plan.move.rights ok.heap)


theorem ControlRule.progress (wf : m.WF a) (adm : ExternalOracle.Admissible m oracle)
    (ok : Owned m ⟨ctrl,fr,rt⟩ γ o base) (rule : ControlRule m base rt γ δ o ctrl fr) :
    Progress m base policy oracle ⟨ctrl,fr,rt⟩ γ δ o o := by
  cases rule with
  | entry plan => exact control_progress wf adm ok plan rfl ⟨rfl,plan.move.shares⟩
  | jp plan => exact control_progress wf adm ok plan rfl ⟨rfl,plan.move.shares⟩
  | jump locate args bindOk plan =>
    refine control_progress wf adm ok plan ?_ ⟨rfl,plan.move.shares⟩
    simp [advance,runCode,locate,need,args,bindOk,bind,Except.bind]; rfl
  | @branch cs sc v n alt fr op tag sel ready plan =>
    refine control_progress wf adm ok plan ?_ ⟨rfl,plan.move.shares⟩
    simp only [advance,runCode,op.lookup,bind,Except.bind,tag]
    erw [sel]
    cases alt with
    | alt => contradiction
    | default => rfl
    | ctorAlt info _ =>
      have shape : v.loc?.isSome = info.isRef := ready
      simp [ensure,shape,need]; rfl
  | send rhs ty args plan =>
    refine control_progress wf adm ok plan ?_
      ⟨rfl,fun _ i => .inl (congrFun plan.move.shares i).symm,fun obj eq => ?_⟩
    · simp [advance,runCode,evalLet,ty,need,rhs,args.1,bind,Except.bind]; rfl
    · have e : rt.heap = rt.heap.push {object := obj} := eq
      have := congrArg Array.size e; simp at this
  | enter params body plan =>
    refine control_progress wf adm ok plan ?_ ⟨rfl,fun _ => plan.move.shares,?_⟩
    · simp [advance,invoke,params.found,params.binds,params.result,params.regular,
        params.nonempty,need,ensure,body,bind,Except.bind]; rfl
    · intro q v disp ret; cases ret
  | @result sc x v w fr op repr plan =>
    refine control_progress wf adm ok plan ?_ ⟨rfl,plan.move.shares⟩
    cases e : sc.result <;> simp only [e] at repr <;>
      simp only [advance,runCode,bind,Except.bind,op.lookup,e,repr] <;> rfl
  | resume checked plan =>
    refine control_progress wf adm ok plan ?_ ⟨rfl,plan.move.shares⟩
    simp only [advance,continueLet,bind,Except.bind,checked]; rfl
  | applyTo rhs ty op args plan =>
    refine control_progress wf adm ok plan ?_
      ⟨rfl,fun _ i => .inl (congrFun plan.move.shares i).symm,fun obj eq => ?_⟩
    · simp [advance,runCode,evalLet,ty,need,rhs,op.lookup,args.1,bind,Except.bind]; rfl
    · have e : rt.heap = rt.heap.push {object := obj} := eq
      have := congrArg Array.size e; simp at this
  | apply same keep ne shape refs backed =>
    subst same
    exact apply_progress wf adm ok ne shape refs backed keep
  | reapply plan => exact control_progress wf adm ok plan rfl ⟨rfl,plan.move.shares⟩

theorem Roots.add_live {r : Roots} {v : Value a} {b : Bool} {i : Nat}
    (pt : pointsTo v i) : i ∈ (r.add v b).owned ++ (r.add v b).borrowed := by
  unfold pointsTo at pt
  cases b <;> simp [Roots.add,pt]

theorem final_progress {v : Value a} {mode : ResultMode}
    (ok : Owned m ⟨.ret v mode,[],rt⟩ γ noSlots base) :
    Progress m base policy oracle ⟨.ret v mode,[],rt⟩ γ δ noSlots noSlots := by
  have safe (l) (ptr : pointsTo v l) : LiveAt rt.heap l :=
    ok.heap.rootsLive l (Roots.add_live ptr)
  obtain ⟨obs,act⟩ := ok.heap.maintained.observe_progress safe
  refine .done (b := .terminates rt.trace rt.world obs) ?_ trivial
  have whole := ok.heap.maintained.deepLive safe
  simp only [step,advance,ensure,whole,act]; rfl

end Fir.LeanIR.Spec
