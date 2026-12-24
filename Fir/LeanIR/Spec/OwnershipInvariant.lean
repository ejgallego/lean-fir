import Fir.LeanIR.Spec.OwnershipArgs

/-! Composition of local ownership proofs. A continuation accounts for the
suspended caller. The active context is checked without access to its
bindings, and may borrow only from shares retained by the caller. -/
namespace Fir.LeanIR.Spec.RC
open Lean Lean.Compiler
variable {a : WordSize} {m : Module} {base : List Location} {s : State a} {c : Cut a}
  {γ δ σ : Locals a} {fr : List (Frame a)} {Γ Δ : Context} {sc : Scope a}
  {t u result : ImpureType} {x : FVarId} {k : Code} {rt : Runtime a}

/-- The union of all locally closed invariants. A checker success proves
membership starting at the actual entry cut. -/
def Ready (m : Module) (base : List Location) (s : State a) (c : Cut a) : Prop :=
  ∃ inv, WellOwned m inv base ∧ inv s c

theorem ready_rules : WellOwned m (Ready (a := a) m base) base := by
  rintro s c ⟨inv,rules,here⟩ pre p
  obtain ⟨dst,rule,more⟩ := rules s c here pre p
  exact ⟨dst,rule,fun o adm next e => ⟨inv,rules,more o adm next e⟩⟩

theorem ready (h : Owned m s c.vars c.slots base →
    ∀ p : ExclusivityPolicy a, ∃ dst, Instruction m base s c dst ∧
      ∀ o : ExternalOracle a, ExternalOracle.Admissible m o →
        ∀ next, step m p o s = .inr next → Ready m base next dst) :
    Ready m base s c := by
  refine ⟨fun st src => (st = s ∧ src = c) ∨ Ready m base st src,?_,.inl ⟨rfl,rfl⟩⟩
  rintro st src here pre p
  have plan : ∃ dst, Instruction m base st src dst ∧
      ∀ o : ExternalOracle a, ExternalOracle.Admissible m o →
        ∀ next, step m p o st = .inr next → Ready m base next dst := by
    rcases here with ⟨rfl,rfl⟩ | valid
    · exact h pre p
    · exact ready_rules _ _ valid pre p
  obtain ⟨dst,rule,next⟩ := plan
  exact ⟨dst,rule,fun o adm st e => .inr (next o adm st e)⟩

abbrev cut (γ : Locals a) : Cut a := ⟨γ,noSlots⟩

structure Stack (m : Module) (base : List Location) (fr : List (Frame a))
    (σ : Locals a) : Prop where
  aligned : env σ = bindings (.ret .erased) fr
  saved : ∀ r, savedRoots m fr r = r
  loans : ∀ i ∈ (locals σ base).borrowed, i ∈ (locals σ base).owned

def Returns (m : Module) (base : List Location) (fr : List (Frame a)) (σ : Locals a)
    (t : ImpureType) : Prop :=
  ∀ v rt, HasType v t → Ready m base ⟨.ret v,fr,rt⟩ (cut σ)

def Body (a : WordSize) (m : Module) (result : ImpureType) (Γ : Context) (k : Code) : Prop :=
  ∀ {base fr σ}, Stack m base fr σ → Returns m base fr σ result →
    ∀ (rt : Runtime a) (sc : Scope a) (γ : Locals a),
      Models (locals σ base).owned Γ γ → sc.env = env γ → sc.result = some result →
      Ready m base ⟨.code sc k,fr,rt⟩ (cut (γ ++ σ))

theorem splitRoots (γ σ : Locals a) (base : List Location) :
    (locals (γ ++ σ) base).owned = (locals γ (locals σ base).owned).owned ∧
    (locals (γ ++ σ) base).borrowed =
      (locals γ (locals σ base).owned).borrowed ++ (locals σ base).borrowed := by
  induction γ with
  | nil => exact ⟨rfl,rfl⟩
  | cons b γ ih =>
    cases b with
    | mk x v r => cases r <;> cases e : v.loc? <;> simp [locals,e,ih.1,ih.2]

theorem Stack.align (stack : Stack m base fr σ) (eq : sc.env = env γ) :
    Aligned (γ ++ σ) (.code sc k) fr := by
  change env (γ ++ σ) = sc.env ++ bindings (.ret .erased) fr
  rw [eq,← stack.aligned]; exact List.map_append

theorem Stack.owners (stack : Stack m base fr σ) (γ : Locals a) :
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

theorem finish (v : Value a) (rt : Runtime a) : Ready m base ⟨.ret v,[],rt⟩ (cut []) := by
  apply ready
  intro _ p
  refine ⟨cut [],.finish,?_⟩
  intro o _ next e
  simp only [step,advance] at e
  cases obs : observe rt.heap v with
  | ok => rw [obs] at e; contradiction
  | error fault => rw [obs] at e; cases fault <;> contradiction

theorem ret (get : access .spend x Γ = some (t,Δ)) (fit : fits t result)
    (done : spent Δ) : Body a m result Γ (.return x) := by
  intro base fr σ stack cont rt sc γ model eq res
  obtain ⟨v,δ,read,ty,post,_,_,move⟩ := access_sound model get
  have op := operand read eq
  have val := fits_sound fit ty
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
    (tail : Body a m result Δ k) : Body a m result Γ (.inc x (n+1) check false k) := by
  intro base fr σ stack cont rt sc γ model eq res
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
    · cases run; exact tail stack cont _ sc δ post align res

theorem dec {check : Bool}
    (get : access .spend x Γ = some (t,Δ)) (valid : rcType t check)
    (tail : Body a m result Δ k) : Body a m result Γ (.dec x 1 check false none k) := by
  intro base fr σ stack cont rt sc γ model eq res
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
    · cases run; exact tail stack cont _ sc δ post align res

end Fir.LeanIR.Spec.RC
