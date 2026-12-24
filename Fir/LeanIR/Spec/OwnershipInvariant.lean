import Fir.LeanIR.Spec.OwnershipTier

/-! Composition of local ownership proofs. A continuation accounts for the
suspended caller. The active context is checked without access to its
bindings, and may borrow only from shares retained by the caller. -/
namespace Fir.LeanIR.Spec.RC
open Lean Lean.Compiler
variable {a : WordSize} {m : Module} {base : List Location} {s : State a} {c : Cut a}
  {γ δ σ : Locals a} {fr : List (Frame a)} {Γ Δ : Context} {sc : Scope a}
  {t u result : ImpureType} {x : FVarId} {k : Code} {rt : Runtime a}
  {tier : Bool} {R : Assumptions a tier} {J : Sites}

/-- One checked instruction, landing in a later set. -/
def Steps (tier : Bool) (m : Module) (base : List Location) (later : State a → Cut a → Prop)
    (s : State a) (c : Cut a) : Prop :=
  Owned m s c.vars c.slots base → ∀ p : ExclusivityPolicy a, ∃ dst, Permitted tier m base p s c dst ∧
    ∀ o : ExternalOracle a, ExternalOracle.Admissible m o →
      ∀ next, step m p o s = .inr next → later next dst

/-- States that are safe assuming R after at least one step. With R empty
this is membership in a WellOwned invariant. Assumptions close recursion. -/
def Ready (R : Assumptions a tier) (m : Module) (base : List Location)
    (s : State a) (c : Cut a) : Prop :=
  ∃ inv : State a → Cut a → Prop,
    (∀ s c, inv s c → Steps tier m base (fun t d => inv t d ∨ R base t d) s c) ∧ inv s c

abbrev Soon (R : Assumptions a tier) (m : Module) (base : List Location)
    (s : State a) (c : Cut a) : Prop := Ready R m base s c ∨ R base s c

theorem ready_step (here : Ready R m base s c) : Steps tier m base (Soon R m base) s c := by
  obtain ⟨inv,rules,here⟩ := here
  intro pre p
  obtain ⟨dst,rule,more⟩ := rules s c here pre p
  exact ⟨dst,rule,fun o adm next e => (more o adm next e).imp (fun h => ⟨inv,rules,h⟩) id⟩

theorem soonWith (h : Steps tier m base (Soon R m base) s c) : Ready R m base s c := by
  refine ⟨fun st src => (st = s ∧ src = c) ∨ Ready R m base st src,?_,.inl ⟨rfl,rfl⟩⟩
  intro st src here pre p
  have plan : Steps tier m base (Soon R m base) st src := by
    rcases here with ⟨rfl,rfl⟩ | valid
    · exact h
    · exact ready_step valid
  obtain ⟨dst,rule,next⟩ := plan pre p
  exact ⟨dst,rule,fun o adm st e => (next o adm st e).imp .inr id⟩

theorem readyWith (h : Steps tier m base (Ready R m base) s c) : Ready R m base s c :=
  soonWith fun pre p => let ⟨d,rule,next⟩ := h pre p; ⟨d,rule,fun o adm st e => .inl (next o adm st e)⟩

def Plain (m : Module) (base : List Location) (later : State a → Cut a → Prop)
    (s : State a) (c : Cut a) : Prop :=
  Owned m s c.vars c.slots base → ∀ p : ExclusivityPolicy a, ∃ dst, Instruction m base s c dst ∧
    ∀ o : ExternalOracle a, ExternalOracle.Admissible m o →
      ∀ next, step m p o s = .inr next → later next dst

theorem soon (h : Plain m base (Soon R m base) s c) : Ready R m base s c :=
  soonWith fun pre p => let ⟨d,rule,next⟩ := h pre p; ⟨d,.inl rule,next⟩

theorem ready (h : Plain m base (Ready R m base) s c) : Ready R m base s c :=
  readyWith fun pre p => let ⟨d,rule,next⟩ := h pre p; ⟨d,.inl rule,next⟩

theorem Ready.mono {S : Assumptions a tier}
    (sub : ∀ b s c, R b s c → S b s c) (h : Ready R m base s c) : Ready S m base s c := by
  obtain ⟨inv,rules,here⟩ := h
  refine ⟨inv,fun s c h pre p => ?_,here⟩
  obtain ⟨d,rule,next⟩ := rules s c h pre p
  exact ⟨d,rule,fun o adm st e => (next o adm st e).imp id (sub _ _ _)⟩

/-- Assumptions that are themselves Ready can be discharged. -/
theorem collapse (all : ∀ s c, R base s c → Ready R m base s c) :
    Rules tier m (Ready R m base) base := by
  intro s c here pre p
  obtain ⟨d,rule,next⟩ := ready_step here pre p
  exact ⟨d,rule,fun o adm st e => (next o adm st e).elim id (all _ _)⟩

abbrev cut (γ : Locals a) : Cut a := ⟨γ,noSlots⟩

structure Stack (m : Module) (base : List Location) (fr : List (Frame a))
    (σ : Locals a) (fund : List Location := (locals σ base).owned) : Prop where
  aligned : env σ = bindings (.ret .erased) fr
  saved : ∀ r, savedRoots m fr r = r
  loans : ∀ i ∈ (locals σ base).borrowed, i ∈ fund

def Returns (R : Assumptions a tier) (m : Module) (base : List Location) (fr : List (Frame a)) (σ : Locals a)
    (t : ImpureType) : Prop :=
  ∀ v rt, HasType v t → Ready R m base ⟨.ret v,fr,rt⟩ (cut σ)

def Body {a : WordSize} {tier : Bool} (R : Assumptions a tier) (m : Module) (result : ImpureType) (Γ : Context) (k : Code) (J : Sites := []) : Prop :=
  ∀ {base fr σ}, Stack m base fr σ → Returns R m base fr σ result →
    ∀ (rt : Runtime a) (sc : Scope a) (γ : Locals a),
      Models (locals σ base).owned Γ γ → sc.env = env γ → sc.result = some result → Captured J sc.joins sc.env →
      Ready R m base ⟨.code sc k,fr,rt⟩ (cut (γ ++ σ))

theorem splitRoots (γ σ : Locals a) (base : List Location) :
    (locals (γ ++ σ) base).owned = (locals γ (locals σ base).owned).owned ∧
    (locals (γ ++ σ) base).borrowed =
      (locals γ (locals σ base).owned).borrowed ++ (locals σ base).borrowed := by
  induction γ with
  | nil => exact ⟨rfl,rfl⟩
  | cons b γ ih =>
    cases b with
    | mk x v r => cases r <;> cases e : v.loc? <;> simp [locals,e,ih.1,ih.2]

theorem Stack.align {fund} (stack : Stack m base fr σ fund) (eq : sc.env = env γ) :
    Aligned (γ ++ σ) (.code sc k) fr := by
  change env (γ ++ σ) = sc.env ++ bindings (.ret .erased) fr
  rw [eq,← stack.aligned]; exact List.map_append

theorem Stack.owners {fund} (stack : Stack m base fr σ fund) (γ : Locals a) :
    (codeRoots m fr (γ ++ σ) base).owned = (locals γ (locals σ base).owned).owned := by
  rw [codeRoots,stack.saved]; exact (splitRoots γ σ base).1

theorem Stack.backed (stack : Stack m base fr σ)
    (model : Models (locals σ base).owned Γ γ) :
    ∀ i ∈ (codeRoots m fr (γ ++ σ) base).borrowed,
      i ∈ (codeRoots m fr (γ ++ σ) base).owned := by
  rw [stack.owners,codeRoots,stack.saved,(splitRoots γ σ base).2]
  intro i mem
  exact model.kept i ((List.mem_append.mp mem).elim (model.loans i) (stack.loans i))

theorem Stack.dest {h : Heap a} (stack : Stack m base fr σ)
    (model : Models (locals σ base).owned Γ γ) (eq : sc.env = env γ) :
    Destination m base h sc fr (γ ++ σ) :=
  ⟨fun _ => stack.align eq,fun i mem => .own (stack.backed model i mem)⟩

theorem extend {v : Value a} (read : Reads x v γ) (σ : Locals a) : Reads x v (γ ++ σ) := by
  induction read with
  | here ne => exact .here ne
  | there ne _ ih => exact .there ne ih

theorem extendArgs {args : Array Arg} {vs : Array (Value a)}
    (ops : Operands γ sc args vs) (σ : Locals a) : Operands (γ ++ σ) sc args vs := by
  refine ⟨ops.1,fun x h => ?_⟩
  obtain ⟨v,read⟩ := ops.2 x h
  exact ⟨_,extend read _⟩

theorem finish (v : Value a) (rt : Runtime a) : Ready R m base ⟨.ret v,[],rt⟩ (cut []) := by
  apply ready
  intro _ p
  refine ⟨cut [],.finish,?_⟩
  intro o _ next e
  simp only [step,advance] at e
  cases obs : observe rt.heap v with
  | ok => rw [obs] at e; contradiction
  | error fault => rw [obs] at e; cases fault <;> contradiction

theorem stopped {p : ExclusivityPolicy a} (soft : tier = true) (guard : ShapeGuard m s)
    (stop : ∀ (o : ExternalOracle a) next, step m p o s ≠ .inr next) :
    ∃ dst, Permitted tier m base p s c dst ∧
      ∀ o : ExternalOracle a, ExternalOracle.Admissible m o →
        ∀ next, step m p o s = .inr next → Ready R m base next dst :=
  ⟨c,.inr ⟨soft,fun o _ _ => ⟨fun t e => (stop o t e).elim,fun _ _ => guard⟩⟩,
    fun o _ t e => (stop o t e).elim⟩

theorem ret (get : access .spend x Γ = some (t,Δ)) (fit : edgeFits tier t result)
    (done : spent Δ) : Body R m result Γ (.return x) J := by
  intro base fr σ stack cont rt sc γ model eq res js
  obtain ⟨v,δ,read,ty,post,_,_,move⟩ := access_sound model get
  have op := operand read eq
  obtain val | ⟨soft,kind,orig,bad⟩ := edge_type ty fit
  case inr =>
    apply readyWith
    intro pre p
    exact stopped soft (.result op.lookup (fun _ pt => pre.live (extend read _) pt) res kind orig bad)
      fun o next h => by
        simp [step,advance,runCode,op.lookup,res,bad,Bind.bind,Except.bind] at h
  have check : checkedValue v result = .ok v := val
  apply ready
  intro _ p
  refine ⟨cut σ,.control (.result (v := v) (w := v) ⟨op.lookup,extend read _⟩
    (by rw [res]; exact check) ⟨stack.aligned,?_⟩),?_⟩
  · change (locals γ (locals σ base).owned).owned.Perm
      (tokens v ++ (locals δ (locals σ base).owned).owned) at move
    rw [post.allSpent done] at move
    simp only [atCut,State.roots,codeRoots,stack.saved]
    constructor
    · rw [(splitRoots γ σ base).1]
      change ((locals σ base).add v false).owned.Perm _
      cases e : v.loc? <;> simpa [Roots.add,tokens,e] using move.symm
    · intro i mem
      right
      refine ⟨?_,fun _ => rfl⟩
      change i ∈ ((locals σ base).add v false).borrowed at mem
      change i ∈ ((locals σ base).add v false).owned
      cases e : v.loc? <;> simp [Roots.add,e] at mem ⊢
      · exact stack.loans i mem
      · exact .inr (stack.loans i mem)
  · intro o _ next e
    simp [step,advance,runCode,op.lookup,res,check,Bind.bind,Except.bind,pure,Except.pure] at e
    subst next; exact cont _ _ val

theorem code_step {body : Code} {p : ExclusivityPolicy a} {o : ExternalOracle a}
    {next : State a} (stepEq : step m p o ⟨.code sc body,fr,rt⟩ = .inr next) :
    runCode m p ⟨.code sc body,fr,rt⟩ sc body = .ok next := by
  simp only [step,advance] at stepEq
  cases e : runCode m p ⟨.code sc body,fr,rt⟩ sc body with
  | error fault => rw [e] at stepEq; cases fault <;> contradiction
  | ok out => rw [e] at stepEq; cases stepEq; rfl

def rcType (t : ImpureType) (check : Bool) : Bool :=
  t.isObjectField && (check || decide (t = .object))

theorem rc_repr {v : Value a} {check : Bool} (ty : HasType v t) (valid : rcType t check) :
    v.matchesType .tobject ∧ (check || v.loc?.isSome) := by
  simp [rcType] at valid
  refine ⟨(ty.widen (.inr ⟨rfl,valid.1⟩)).matches,?_⟩
  rcases valid.2 with rfl | rfl
  · rfl
  have h := ty.matches
  cases v with
  | object ref => cases ref <;> first | contradiction | simp [Value.loc?]
  | _ => contradiction

theorem inc {n : Nat} {check : Bool}
    (get : access (.inc n) x Γ = some (t,Δ)) (valid : rcType t check)
    (tail : Body R m result Δ k J) : Body R m result Γ (.inc x (n+1) check false k) J := by
  intro base fr σ stack cont rt sc γ model eq res js
  obtain ⟨v,δ,read,ty,post,same,_,move⟩ := access_sound model get
  obtain ⟨obj,guard⟩ := rc_repr ty valid
  have op := operand read eq
  have align := eq.trans same.symm
  apply ready
  intro _ p
  refine ⟨cut (δ ++ σ),.data (.inc ⟨op.lookup,extend read _⟩ obj (Nat.succ_pos _) guard
    (stack.dest post align) ?_),?_⟩
  · rw [stack.owners,stack.owners]; exact move
  · intro o _ next stepEq
    have run := code_step stepEq
    simp only [runCode,op.lookup,Bind.bind,Except.bind] at run
    cases e : retains rt.heap v (n+1) check <;> rw [e] at run
    · contradiction
    · cases run; exact tail stack cont _ sc δ post align res js

theorem dec {check : Bool}
    (get : access .spend x Γ = some (t,Δ)) (valid : rcType t check)
    (tail : Body R m result Δ k J) : Body R m result Γ (.dec x 1 check false none k) J := by
  intro base fr σ stack cont rt sc γ model eq res js
  obtain ⟨v,δ,read,ty,post,same,_,move⟩ := access_sound model get
  obtain ⟨obj,guard⟩ := rc_repr ty valid
  have op := operand read eq
  have align := eq.trans same.symm
  apply ready
  intro pre p
  refine ⟨cut (δ ++ σ),.data (.dec ⟨op.lookup,extend read _⟩ obj guard
    (referenceFields pre.heap) (stack.dest post align) ?_),?_⟩
  · rw [stack.owners,stack.owners]; exact move
  · intro o _ next stepEq
    have run := code_step stepEq
    simp only [runCode,op.lookup,Bind.bind,Except.bind,ensure,beq_self_eq_true,↓reduceIte] at run
    cases e : release rt.heap v check none <;> rw [e] at run
    · contradiction
    · cases run; exact tail stack cont _ sc δ post align res js

end Fir.LeanIR.Spec.RC
