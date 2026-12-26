import Fir.LeanIR.Spec.OwnershipParams

/-! Abstract lexical bindings, aligned with the actual environment in stack
order. Base loans are backed by the fixed embedder frame. An owned binding
carries one plus its extra retained shares. Spending the last one leaves a
moved binding in place, so shadowing never revives an older binding. -/
namespace Fir.LeanIR.Spec.RC
open Lean Lean.Compiler
structure Reg where
  name : FVarId
  type : ImpureType
  role : Role

abbrev Context := List Reg
variable {a : WordSize} {base : List Location} {Γ Δ : Context} {γ δ : Locals a}
  {v : Value a} {x : FVarId} {t : ImpureType} {r : Role}

def env (γ : Locals a) := γ.map fun b => (b.name,b.value)

def _root_.Fir.LeanIR.Spec.Role.borrows : Role → Prop
  | .loan _ => True
  | _ => False

inductive Models (base : List Location) : Context → Locals a → Prop where
  | nil : Models base [] []
  | cons {x v t r Γ γ : _} : HasType v t →
      (r.borrows → ∀ i, pointsTo v i → i ∈ base) →
      Models base Γ γ → Models base (⟨x,t,r⟩ :: Γ) (⟨x,v,r⟩ :: γ)

theorem Models.own (ok : Models base Γ γ) (x : FVarId) (ty : HasType v t) :
    Models base (⟨x,t,.own 0⟩ :: Γ) (⟨x,v,.own 0⟩ :: γ) :=
  .cons ty (by intro h; exact h.elim) ok

theorem Models.kept (ok : Models base Γ γ) :
    ∀ i ∈ base, i ∈ (locals γ base).owned := by
  induction ok with
  | nil => exact fun _ h => h
  | @cons x v t r Γ γ _ _ _ ih =>
    intro i mem
    specialize ih i mem
    cases r <;> cases e : v.loc? <;> simp [locals,e,ih]

theorem Models.loans (ok : Models base Γ γ) :
    ∀ i ∈ (locals γ base).borrowed, i ∈ base := by
  induction ok with
  | nil => simp [locals]
  | @cons x v t r Γ γ _ loan _ ih =>
    intro i mem
    cases r <;> cases e : v.loc? <;> simp [locals,e] at mem <;> try exact ih i mem
    rcases mem with rfl | m
    · exact loan trivial _ e
    · exact ih i m

def spent (Γ : Context) : Bool := Γ.all fun b =>
  !(Check.mayHeap b.type) || match b.role with | .own _ | .loan (_+1) => false | _ => true

theorem Models.allSpent (ok : Models base Γ γ) (done : spent Γ) :
    (locals γ base).owned = base := by
  induction ok with
  | nil => rfl
  | @cons x v t r Γ γ ty _ _ ih =>
    change (_ && spent Γ) = true at done
    obtain ⟨small,rest⟩ := Bool.and_eq_true_iff.mp done
    rcases r with _ | (_ | n) | n <;> cases e : v.loc? <;> simp [locals,e,ih rest] <;>
      (simp at small; rw [ty.noLoc small] at e; contradiction)

theorem lookup (read : Reads x v γ) : (env γ).lookup x = some v := by
  induction read with
  | here => simp [env]
  | @there b rest ne _ ih =>
    change List.lookup x ((b.name,b.value) :: env rest) = some v
    simp [List.lookup,beq_eq_false_iff_ne.mpr (Ne.symm ne),ih]

theorem operand {sc : Scope a} (read : Reads x v γ) (eq : sc.env = env γ) :
    Operand γ sc x v :=
  ⟨by simp [Scope.get,eq,lookup read,need],read⟩

inductive Action where
  | read
  | spend
  | inc (extra : Nat)

def adjust (act : Action) (t : ImpureType) : Role → Option Role
  | .moved => none
  | .loan n => match act with
    | .read => some (.loan n)
    | .spend => match n with
      | 0 => if Check.mayHeap t then none else some .loan
      | k+1 => some (.loan k)
    | .inc k => some (.loan (k+1+n))
  | .own n => some (match act with
    | .read => .own n
    | .spend => match n with | 0 => if Check.mayHeap t then .moved else .own 0 | k+1 => .own k
    | .inc k => .own (k+1+n))

def access (act : Action) (x : FVarId) : Context → Option (ImpureType × Context)
  | [] => none
  | b :: bs => do
    if x == b.name then
      return (b.type, {b with role := ← adjust act b.type b.role} :: bs)
    let (t, rest) ← access act x bs
    return (t,b :: rest)

def Change (v : Value a) (before after : List Location) : Action → Prop
  | .read => before.Perm after
  | .spend => before.Perm (tokens v ++ after)
  | .inc n => after.Perm (tokens v (n+1) ++ before)

theorem Change.frame {xs ys : List Location} {act : Action}
    (move : Change v xs ys act) (front : List Location) :
    Change v (front ++ xs) (front ++ ys) act := by
  have swap (l r : List Location) : (front ++ (l ++ r)).Perm (l ++ (front ++ r)) := by
    rw [← List.append_assoc,← List.append_assoc]
    exact List.perm_append_comm.append_right _
  cases act <;> simp only [Change] at *
  · exact move.append_left _
  · exact (move.append_left _).trans (swap _ _)
  · exact (move.append_left _).trans (swap _ _)

private theorem single (frame : List Location) {act : Action} {s : Role} (ty : HasType v t)
    (loan : r.borrows → ∀ i, pointsTo v i → i ∈ base)
    (e : adjust act t r = some s) (γ : Locals a) (x : FVarId) :
    r ≠ .moved ∧ (s.borrows → ∀ i, pointsTo v i → i ∈ base) ∧
    Change v (locals (⟨x,v,r⟩ :: γ) frame).owned
      (locals (⟨x,v,s⟩ :: γ) frame).owned act := by
  cases r with
  | moved => contradiction
  | loan n =>
    cases act with
    | read => cases e; exact ⟨by simp,loan,.refl _⟩
    | spend =>
      cases n with
      | zero =>
        simp [adjust] at e
        obtain ⟨small,rfl⟩ := e
        exact ⟨by simp,loan,by simp [Change,tokens,ty.noLoc small]⟩
      | succ k =>
        cases e
        refine ⟨by simp,loan,?_⟩
        cases eq : v.loc? <;> simp [Change,locals,tokens,eq,List.replicate_succ]
    | inc k =>
      cases e
      refine ⟨by simp,loan,?_⟩
      cases eq : v.loc? <;> simp [Change,locals,tokens,eq,← List.append_assoc]
  | own n =>
    cases act with
    | read => cases e; exact ⟨by simp,fun h => h.elim,.refl _⟩
    | spend =>
      cases n with
      | zero =>
        cases small : Check.mayHeap t <;> simp [adjust,small] at e <;> subst s
        · exact ⟨by simp,fun h => h.elim,by simp [Change,tokens,ty.noLoc small]⟩
        · refine ⟨by simp,fun h => h.elim,?_⟩
          cases eq : v.loc? <;> simp [Change,locals,tokens,eq]
      | succ n =>
        cases e
        refine ⟨by simp,fun h => h.elim,?_⟩
        cases eq : v.loc? <;> simp [Change,locals,tokens,eq,List.replicate_succ]
    | inc k =>
      cases e
      refine ⟨by simp,fun h => h.elim,?_⟩
      cases eq : v.loc? <;> simp [Change,locals,tokens,eq,Nat.add_assoc,← List.append_assoc]

def Subreads (γ δ : Locals a) := ∀ y w, Reads y w δ → Reads y w γ

theorem access_frame (frame : List Location) {act : Action} (ok : Models base Γ γ)
    (e : access act x Γ = some (t,Δ)) :
    ∃ v δ, Reads x v γ ∧ HasType v t ∧ Models base Δ δ ∧ env δ = env γ ∧
      Subreads γ δ ∧ Change v (locals γ frame).owned (locals δ frame).owned act := by
  induction ok generalizing Δ with
  | nil => contradiction
  | @cons y w u r Γ γ ty loan tail ih =>
    by_cases same : x = y
    · subst y
      cases changeRole : adjust act u r with
      | none => simp [access,changeRole] at e
      | some s =>
        simp [access,changeRole] at e
        obtain ⟨rfl,rfl⟩ := e
        obtain ⟨live,loan',move⟩ := single frame ty loan changeRole γ x
        refine ⟨w,_,.here live,ty,.cons ty loan' tail,rfl,?_,move⟩
        intro z v h
        cases h with
        | here => exact .here live
        | there ne read => exact .there ne read
    · cases rest : access act x Γ with
      | none => simp [access,same,rest] at e
      | some pair =>
        obtain ⟨u',Δ'⟩ := pair
        simp [access,same,rest] at e
        obtain ⟨rfl,rfl⟩ := e
        obtain ⟨v,δ,read,val,post,eq,sub,move⟩ := ih rest
        refine ⟨v,_,.there (Ne.symm same) read,val,.cons ty loan post,?_,?_,?_⟩
        · exact congrArg ((y,w) :: ·) eq
        · intro z q h
          cases h with
          | here live => exact .here live
          | there ne read => exact .there ne (sub _ _ read)
        · cases r <;> cases el : w.loc? <;> simp only [locals,el] <;> first | exact move | exact move.frame _

theorem access_sound {act : Action} (ok : Models base Γ γ)
    (e : access act x Γ = some (t,Δ)) :
    ∃ v δ, Reads x v γ ∧ HasType v t ∧ Models base Δ δ ∧ env δ = env γ ∧
      Subreads γ δ ∧ Change v (locals γ base).owned (locals δ base).owned act := by
  exact access_frame base ok e

/-- Give the variable the type of its representation. Only the binding that
the name refers to changes. -/
def narrow (x : FVarId) (ref : Bool) : Context → Context
  | [] => []
  | b :: bs => if x == b.name then {b with type := narrowType b.type ref} :: bs
               else b :: narrow x ref bs

theorem Models.narrow {h : Heap a} {n : Nat} {ref : Bool} (ok : Models base Γ γ)
    (read : Reads x v γ) (tag : discriminator h v = .ok n) (rep : v.loc?.isSome = ref) :
    Models base (narrow x ref Γ) γ := by
  induction ok with
  | nil => cases read
  | cons ty loan rest ih =>
    cases read with
    | here => simpa [RC.narrow] using Models.cons (ty.narrow tag rep) loan rest
    | there ne read =>
      have other := beq_eq_false_iff_ne.mpr (Ne.symm ne)
      simpa [RC.narrow,other] using Models.cons ty loan (ih read)

def parameters (ps : List Param) (Γ : Context := []) : Context :=
  ps.foldl (fun g p =>
    ⟨p.fvarId,(ImpureType.ofExpr? p.type).getD .erased,if p.borrow then .loan else .own 0⟩ :: g) Γ

def actuals (ps : List Param) (vs : List (Value a)) (r : Roots) : Roots :=
  (ps.zip vs).foldl (fun r arg => r.add arg.2 arg.1.borrow) r

/-- The canonical values of a binding have the roots of the arguments. -/
theorem Canons.actuals {vs ws : List (Value a)} (same : Canons vs ws) (ps : List Param)
    (r : Roots) : actuals ps ws r = actuals ps vs r := by
  induction same generalizing ps r with
  | nil => cases ps <;> rfl
  | @cons v w vs ws c _ ih =>
    cases ps with
    | nil => rfl
    | cons p ps =>
      have add : r.add w p.borrow = r.add v p.borrow := by
        simp only [Roots.add,c.loc]
      show RC.actuals ps ws (r.add w p.borrow) = RC.actuals ps vs (r.add v p.borrow)
      rw [add]; exact ih ps _

/-- Owned parameters add no loan. -/
theorem actuals_owned (ps : List Param) (vs : List (Value a)) (r : Roots)
    (all : ∀ p ∈ ps, p.borrow = false) : (actuals ps vs r).borrowed = r.borrowed := by
  induction ps generalizing vs r with
  | nil => rfl
  | cons p ps ih =>
    cases vs with
    | nil => rfl
    | cons v vs =>
      have step : actuals (p :: ps) (v :: vs) r = actuals ps vs (r.add v p.borrow) := rfl
      rw [step,ih vs _ (fun q mem => all q (by simp [mem])),all p (by simp)]
      cases e : v.loc? <;> simp [Roots.add,e]

/-- Shares below the arguments stay below them, up to their order. -/
theorem heldActuals (ps : List Param) (vs : List (Value a)) {hold : List Location}
    {r r' : Roots} (own : r'.owned.Perm (hold ++ r.owned)) (loan : r'.borrowed = r.borrowed) :
    (actuals ps vs r').owned.Perm (hold ++ (actuals ps vs r).owned) ∧
    (actuals ps vs r').borrowed = (actuals ps vs r).borrowed := by
  unfold actuals
  generalize ps.zip vs = xs
  induction xs generalizing r r' with
  | nil => exact ⟨own,loan⟩
  | cons p xs ih =>
    simp only [List.foldl_cons]
    apply ih
    · cases e : p.2.loc? <;> cases b : p.1.borrow <;> simp [Roots.add,e,own]
      exact (own.cons _).trans List.perm_middle.symm
    · cases e : p.2.loc? <;> cases b : p.1.borrow <;> simp [Roots.add,e,loan]

theorem heldArgs (ps : List Param) (vs : List (Value a)) (r : Roots) (hold : List Location) :
    (actuals ps vs {r with owned := hold ++ r.owned}).owned.Perm
      (hold ++ (actuals ps vs r).owned) ∧
    (actuals ps vs {r with owned := hold ++ r.owned}).borrowed = (actuals ps vs r).borrowed :=
  heldActuals ps vs (.refl _) rfl

theorem Inputs.enter {ps : List Param} {vs : List (Value a)} (ok : Inputs ps vs)
    (model : Models base Γ γ)
    (back : ∀ i ∈ (actuals ps vs (locals γ base)).borrowed, i ∈ base) :
    ∃ δ, Models base (parameters ps Γ) δ ∧
      env δ = (pairs ps vs).reverse ++ env γ ∧
      locals δ base = actuals ps vs (locals γ base) := by
  induction ok generalizing Γ γ with
  | nil => exact ⟨_,model,rfl,rfl⟩
  | @cons p v t ps vs ty val tail ih =>
    let r := if p.borrow then Role.loan 0 else .own 0
    let b : Binding a := ⟨p.fvarId,v,r⟩
    have eq : locals (b :: γ) base = (locals γ base).add v p.borrow := by
      cases e : v.loc? <;> cases br : p.borrow <;> simp [b,r,locals,br,e,Roots.add]
    change ∀ i ∈ (actuals ps vs ((locals γ base).add v p.borrow)).borrowed, i ∈ base at back
    rw [← eq] at back
    have next : Models base (⟨p.fvarId,t,r⟩ :: Γ) (b :: γ) := by
      refine .cons val ?_ model
      intro isLoan i pt
      apply back
      have mem : i ∈ (locals (b :: γ) base).borrowed := by
        cases br : p.borrow <;> simp [r,br,Role.borrows] at isLoan
        simp [b,r,br,locals,show v.loc? = some i from pt]
      unfold actuals
      generalize locals (b :: γ) base = roots at *
      clear ih eq back
      generalize ps.zip vs = xs
      induction xs generalizing roots with
      | nil => exact mem
      | cons h xs ih =>
        apply ih
        cases e : h.2.loc? <;> cases br : h.1.borrow <;> simp [Roots.add,e,br,mem]
    obtain ⟨δ,post,envEq,roots⟩ := ih next back
    refine ⟨δ,?_,?_,?_⟩
    · simpa [parameters,ty,r] using post
    · simpa [pairs,env,b] using envEq
    · rw [eq] at roots; exact roots

end Fir.LeanIR.Spec.RC
