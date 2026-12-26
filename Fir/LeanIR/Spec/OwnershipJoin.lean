import Fir.LeanIR.Spec.OwnershipFlow

/-! Check a lexical join at each jump using the residual ownership of
its captures. The body of a join can only jump to earlier declarations. -/
namespace Fir.LeanIR.Spec.RC
open Lean Lean.Compiler
variable {a : WordSize} {m : Module} {tier clo lax : Bool} {R : Assumptions a tier clo lax} {hold : List Location}
  {base : List Location} {γ : Locals a} {J L : Sites} {Γ Δ : Context}
  {result : ImpureType} {j : FVarId} {k : Code} {d : LCNF.FunDecl .impure} {n : Nat}

def site (x : FVarId) : Sites → Option (LCNF.FunDecl .impure × Nat × Sites)
  | [] => none
  | (f,len) :: js => if x == f.fvarId then some (f,len,js) else site x js

theorem Captured.find {js e} (cap : Captured (a := a) J js e)
    (ev : site j J = some (d,n,L)) :
    ∃ b old front, js.lookup j = some ⟨d,b,old⟩ ∧ b.length = n ∧ e = front ++ b ∧
      Captured L old b := by
  induction cap with
  | nil => contradiction
  | @cons J js b f front saved ih =>
    by_cases eq : j = f.fvarId
    · subst j
      simp [site] at ev
      obtain ⟨rfl,rfl,rfl⟩ := ev
      exact ⟨b,js,front,by simp,rfl,rfl,saved⟩
    · simp [site,eq] at ev
      obtain ⟨e,old,pre,whereAt,len,decomp,ok⟩ := ih ev
      exact ⟨e,old,front ++ pre,by simp only [List.lookup,beq_eq_false_iff_ne.mpr eq,whereAt],len,
        by rw [List.append_assoc,← decomp],ok⟩

theorem Models.length (ok : Models base Γ γ) : (env γ).length = Γ.length := by
  induction ok <;> simp_all [env]

theorem Models.discard (ok : Models base Γ γ) (n : Nat) (done : spent (Γ.take n)) :
    Models base (Γ.drop n) (γ.drop n) ∧ env (γ.drop n) = (env γ).drop n ∧
      (locals (γ.drop n) base).owned = (locals γ base).owned := by
  induction ok generalizing n with
  | nil => simp [env,Models.nil]
  | @cons x v t r Γ γ ty loan tail ih =>
    cases n with
    | zero => exact ⟨.cons ty loan tail,rfl,rfl⟩
    | succ n =>
      rw [List.take_succ_cons] at done
      change (_ && spent (Γ.take n)) = true at done
      obtain ⟨small,rest⟩ := Bool.and_eq_true_iff.mp done
      obtain ⟨valid,eq,same⟩ := ih n rest
      refine ⟨valid,eq,?_⟩
      rw [List.drop_succ_cons,same]
      rcases r with _ | (_ | k) | k <;> cases h : v.loc? <;> simp [locals,h] <;>
        (simp at small; rw [ty.noLoc small] at h; contradiction)

theorem declareJoin (tail : Body R m result Γ k ((d,Γ.length) :: J)) :
    Body R m result Γ (.jp d k) J := by
  intro base fr σ hold stack cont rt sc γ model eq res js
  apply ready
  intro _ p
  refine ⟨cut (γ ++ σ),.control (.jp ⟨stack.align (sc := extendJoin sc d) eq,
    .refl _,fun _ mem => .inl mem⟩),?_⟩
  intro o _ next e
  have run := code_step e
  cases run
  apply tail stack cont rt (extendJoin sc d) γ model eq res
  have len : sc.env.length = Γ.length := by rw [eq,model.length]
  rw [← len]
  exact .cons d [] js

def unborrowed (ps : List Param) := ps.all (fun p => !p.borrow)

theorem noNewLoans {ps : List Param} {vs : List (Value a)} (ok : unborrowed ps) (r : Roots) :
    (actuals ps vs r).borrowed = r.borrowed := by
  induction ps generalizing r vs with
  | nil => rfl
  | cons p ps ih =>
    cases vs with
    | nil => rfl
    | cons v vs =>
      simp [unborrowed] at ok
      rw [show actuals (p::ps) (v::vs) r = actuals ps vs (r.add v p.borrow) from rfl,
        ih (by simpa [unborrowed] using ok.2)]
      cases h : v.loc? <;> simp [Roots.add,h,ok.1]


/-- A tobj join parameter can receive an explicitly erased argument.
Keep that precision for this invocation, including at an outer jump. -/
def specializeParams : List Param → List Arg → List Param
  | p :: ps, .erased :: xs =>
    (if ImpureType.ofExpr? p.type = some .tobject then
      {p with type := LCNF.ImpureType.erased} else p) :: specializeParams ps xs
  | p :: ps, _ :: xs => p :: specializeParams ps xs
  | ps, _ => ps

private theorem specialize_sound {ps : List Param} {xs : List Arg} {vs : List (Value a)}
    (inputs : Inputs (specializeParams ps xs) vs) :
    Inputs ps vs ∧ pairs ps vs = pairs (specializeParams ps xs) vs := by
  induction ps generalizing xs vs with
  | nil => cases xs <;> exact ⟨inputs,rfl⟩
  | cons p ps ih =>
    cases xs with
    | nil => exact ⟨inputs,rfl⟩
    | cons x xs =>
      have keep (ok : Inputs (p :: specializeParams ps xs) vs) :
          Inputs (p :: ps) vs ∧ pairs (p :: ps) vs = pairs (p :: specializeParams ps xs) vs := by
        cases ok with
        | cons ty val rest =>
          obtain ⟨next,same⟩ := ih rest
          exact ⟨.cons ty val next,by simpa [pairs] using same⟩
      cases x with
      | type => contradiction
      | fvar => exact keep inputs
      | erased =>
        by_cases tagged : ImpureType.ofExpr? p.type = some .tobject
        · simp only [specializeParams,tagged,↓reduceIte] at inputs ⊢
          cases inputs with
          | @cons _ v t _ vs ty val rest =>
            obtain ⟨next,same⟩ := ih rest
            have e : some ImpureType.erased = some t := ty
            cases e
            exact ⟨.cons tagged (val.widen (.inr ⟨rfl,rfl⟩)) next,by simpa [pairs] using same⟩
        · simp only [specializeParams,tagged,↓reduceIte] at inputs ⊢
          exact keep inputs

private theorem specialize_mismatch {ps : List Param} {xs : List Arg} {vs : List (Value a)}
    {used : List Location} (pass : Passed (callSignature tier (specializeParams ps xs)) vs used)
    (bad : Mismatch (specializeParams ps xs) vs) : Mismatch ps vs := by
  induction ps generalizing xs vs used with
  | nil => cases xs <;> exact bad
  | cons p ps ih =>
    cases xs with
    | nil => exact bad
    | cons x xs =>
      have keep (pass : Passed (callSignature tier (p :: specializeParams ps xs)) vs used)
          (h : Mismatch (p :: specializeParams ps xs) vs) : Mismatch (p :: ps) vs := by
        cases h with
        | here ty kind orig wrong => exact .here ty kind orig wrong
        | there ty val fail => exact .there ty val (ih pass.head.2.choose_spec fail)
      cases x with
      | type => contradiction
      | fvar => exact keep pass bad
      | erased =>
        by_cases tagged : ImpureType.ofExpr? p.type = some .tobject
        · simp only [specializeParams,tagged,↓reduceIte] at bad pass
          cases bad with
          | @here _ v t _ _ ty kind _ wrong =>
            have val : HasType v .erased := by
              have h := pass.head.1 .erased rfl
              cases tier <;> exact h
            have e : some ImpureType.erased = some t := ty
            cases e; unfold HasType at val; rw [val] at wrong; cases wrong
          | @there _ v _ t _ _ ty val fail =>
            have val : HasType v .erased := by
              have h := pass.head.1 .erased rfl
              cases tier <;> exact h
            exact .there tagged (val.widen (.inr ⟨rfl,rfl⟩)) (ih pass.head.2.choose_spec fail)
        · simp only [specializeParams,tagged,↓reduceIte] at bad pass
          exact keep pass bad

theorem jump {args : Array Arg} (ev : site j J = some (d,n,L))
    (unique : unborrowed (specializeParams d.params.toList args.toList))
    (arg : arguments Γ (callSignature tier (specializeParams d.params.toList args.toList)) args.toList = some Δ)
    (drop : spent (Δ.take (Δ.length - n)))
    (tail : Body R m result (parameters (specializeParams d.params.toList args.toList) (Δ.drop (Δ.length - n))) d.value L) :
    Body R m result Γ (.jmp j args) J := by
  intro base fr σ hold stack cont rt sc γ model eq res js
  obtain ⟨b,old,front,whereAt,len,decomp,saved⟩ := js.find ev
  obtain ⟨vs,δ,ls,ops,pass,post,same,move⟩ := arguments_sound model eq arg
  obtain ⟨valid,align,paid⟩ := post.discard _ drop
  have split : env δ = front ++ b := same.trans (eq.symm.trans decomp)
  have size := post.length
  rw [split,List.length_append,len] at size
  rw [split,show Δ.length - n = front.length by omega,List.drop_left] at align
  obtain ⟨inputs,perm⟩ := pass.edge (locals (δ.drop (Δ.length - n)) (locals σ base).owned)
  obtain inputs | ⟨soft,bad⟩ := inputs
  case inr =>
    have mismatch := specialize_mismatch pass bad
    apply readyWith
    refine ⟨jumpInputs_of_check whereAt ops.1 (.inr mismatch),?_⟩
    intro _ _
    exact stopped soft (.jump whereAt ops.1 mismatch) fun o next h => by
      have e := code_step h
      simp [runCode,whereAt,need,ops.1,mismatch.bindAt b,Bind.bind,Except.bind] at e
  obtain ⟨out,new,envEq,roots⟩ := inputs.enter valid
    (by rw [noNewLoans unique]; exact valid.loans)
  let scope : Scope a := ⟨(pairs (specializeParams d.params.toList args.toList) vs.toList).reverse ++ b,old,sc.result⟩
  obtain ⟨original,sameArgs⟩ := specialize_sound inputs
  have bound := original.bindAt b
  rw [sameArgs] at bound
  have al : scope.env = env out := by rw [envEq,show Δ.length - n = front.length by omega,align]
  apply ready
  refine ⟨jumpInputs_of_check whereAt ops.1 (.inl original),?_⟩
  intro _ p
  refine ⟨cut (out ++ σ),.control (.jump whereAt (extendArgs ops σ) bound
    ⟨stack.align (sc := scope) al,?_,fun i mem => .inr ⟨stack.backed new i mem,fun _ => rfl⟩⟩),?_⟩
  · change (codeRoots m fr (out ++ σ) base).owned.Perm (codeRoots m fr (γ ++ σ) base).owned
    refine stack.same ?_
    rw [roots]
    rw [paid] at perm
    exact perm.trans move.symm
  · intro o _ next e
    have run := code_step e
    simp [runCode,whereAt,need,ops.1,bound,Bind.bind,Except.bind,pure,Except.pure] at run
    subst next
    exact tail stack cont rt scope out new al res (saved.prepend _)

end Fir.LeanIR.Spec.RC
