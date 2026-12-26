import Fir.LeanIR.Spec.OwnershipEntry

/-! The strict judgment requires total branching. Tier 1 also permits
data-dependent coverage failure. Both check every available arm. -/
namespace Fir.LeanIR.Spec.RC
open Lean Lean.Compiler
variable {a : WordSize} {m : Module} {tier clo lax : Bool} {R : Assumptions a tier clo lax} {hold : List Location}
  {base : List Location} {s : State a} {c : Cut a} {p : ExclusivityPolicy a}
  {J : Sites} {Γ Δ : Context} {t result : ImpureType} {x : FVarId} {k : Code}
  {rt : Runtime a} {sc : Scope a} {fr : List (Frame a)} {v : Value a}

theorem unreachable_ok {e} (soft : tier = true) : Body R m result Γ (.unreach e) J := by
  intro base fr σ hold stack cont rt sc γ model eq res js
  apply readyWith
  intro _ p
  exact stopped soft .unreach fun _ _ h => by have := code_step h; contradiction

def covers (t : ImpureType) (alts : Array (LCNF.Alt .impure)) : Bool :=
  (match t with | .scalar .uint8 | .scalar .uint16 | .scalar .uint32 => true | _ => false) &&
  alts.any (fun | .default _ => true | _ => false) &&
  alts.all (fun | .ctorAlt i _ => !i.isRef | _ => true)

def Selected (h : Heap a) (v : Value a) (cs : LCNF.Cases .impure) : Prop :=
  ∃ n alt, discriminator h v = .ok n ∧ cs.alts.find? (chooses n) = some alt ∧ AltReady v alt

theorem covered {cs : LCNF.Cases .impure} (ty : HasType v t) (ok : covers t cs.alts)
    (h : Heap a) : Selected h v cs := by
  simp only [covers,Bool.and_eq_true,Array.any_eq_true,Array.all_eq_true_iff_forall_mem] at ok
  obtain ⟨⟨discr,alt,mem,deflt⟩,all⟩ := ok
  have found : ∃ n, discriminator h v = .ok n := by
    have mt := ty.matches
    cases t with
    | scalar st =>
      cases st <;> try contradiction
      all_goals cases v with
        | scalar u => cases u <;> first | contradiction | exact ⟨_,rfl⟩
        | object u => cases u <;> contradiction
        | erased => contradiction
    | _ => contradiction
  obtain ⟨n,d⟩ := found
  cases pick : cs.alts.find? (chooses n) with
  | none =>
    have := Array.find?_eq_none.mp pick cs.alts[alt] (by simp)
    cases av : cs.alts[alt] <;> rw [av] at deflt this <;> first | contradiction | exact False.elim (this rfl)
  | some arm =>
    refine ⟨n,arm,d,pick,?_⟩
    have := all arm (Array.mem_of_find?_eq_some pick)
    cases arm with
    | alt => contradiction
    | ctorAlt i _ =>
      have immediate : v.loc?.isSome = false := by
        have mt := ty.matches
        cases v with
        | scalar | erased => rfl
        | object u => cases t <;> cases u <;> first | rfl | contradiction
      change v.loc?.isSome = i.isRef
      rw [immediate]; simpa using this
    | default => trivial

theorem branch_run {cs : LCNF.Cases .impure} {st : State a}
    (get : sc.get cs.discr = .ok v)
    (act : runCode m p st sc (.cases cs) = .ok s) :
    ∃ n alt, discriminator st.rt.heap v = .ok n ∧ cs.alts.find? (chooses n) = some alt ∧
      AltReady v alt ∧ s = {st with control := .code sc alt.getCode} := by
  simp only [runCode,get,Bind.bind,Except.bind] at act
  cases d : discriminator st.rt.heap v with
  | error => rw [d] at act; contradiction
  | ok n =>
    simp only [d] at act
    cases pick : cs.alts.find? (chooses n) with
    | none => erw [pick] at act; contradiction
    | some arm =>
      erw [pick] at act
      refine ⟨n,arm,rfl,pick,?_⟩
      cases arm with
      | alt => contradiction
      | default => cases act; exact ⟨trivial,rfl⟩
      | ctorAlt i k =>
        by_cases shape : v.loc?.isSome = i.isRef
        · simp [need,shape,ensure] at act
          cases act; exact ⟨shape,rfl⟩
        · simp [need,shape,ensure] at act

/-- The context of an arm. The arm of a constructor tells whether the value is
a cell. The default arm tells nothing. -/
def Context.arm (Γ : Context) (x : FVarId) : LCNF.Alt .impure → Context
  | .ctorAlt i _ => narrow x i.isRef Γ
  | .default _ => Γ

theorem Models.arm {h : Heap a} {n : Nat} {alt : LCNF.Alt .impure} {γ : Locals a}
    (ok : Models base Γ γ) (read : Reads x v γ) (tag : discriminator h v = .ok n)
    (ready : AltReady v alt) : Models base (Γ.arm x alt) γ := by
  cases alt with
  | ctorAlt i k => exact ok.narrow read tag ready
  | default => exact ok
  | alt => contradiction

/-- A case distinction, with what a chosen arm knows about the value. -/
theorem branchWith {fund} {cs : LCNF.Cases .impure} {γ σ : Locals a}
    (stack : Stack m base fr σ fund hold) (eq : sc.env = env γ) (read : Reads cs.discr v γ)
    (ty : HasType v t) (total : tier = true ∨ covers t cs.alts)
    (arms : ∀ n, ∀ alt ∈ cs.alts.toList, discriminator rt.heap v = .ok n → AltReady v alt →
      Ready R m base ⟨.code sc alt.getCode,fr,rt⟩ (cut (γ ++ σ))) :
    Ready R m base ⟨.code sc (.cases cs),fr,rt⟩ (cut (γ ++ σ)) := by
  have op := operand read eq
  apply readyWith
  intro pre p
  by_cases chosen : Selected rt.heap v cs
  · obtain ⟨n,alt,d,pick,valid⟩ := chosen
    refine ⟨cut (γ ++ σ),.inl (.control (.branch ⟨op.lookup,extend read _⟩ d pick valid
      ⟨stack.align eq,.refl _,fun _ mem => .inl mem⟩)),?_⟩
    intro o _ next e
    obtain ⟨n',alt',d',pick',valid',rfl⟩ := branch_run op.lookup (code_step e)
    exact arms n' _ (by simpa using Array.mem_of_find?_eq_some pick') d' valid'
  · have soft := total.resolve_right fun cover => chosen (covered ty cover _)
    refine stopped soft (.cases op.lookup (fun _ pt => pre.live (extend read _) pt) chosen) ?_
    intro o next e
    obtain ⟨n,alt,d,pick,valid,_⟩ := branch_run op.lookup (code_step e)
    exact chosen ⟨n,alt,d,pick,valid⟩

theorem branchAt {fund} {cs : LCNF.Cases .impure} {γ σ : Locals a}
    (stack : Stack m base fr σ fund hold) (eq : sc.env = env γ) (read : Reads cs.discr v γ)
    (ty : HasType v t) (total : tier = true ∨ covers t cs.alts)
    (arms : ∀ alt ∈ cs.alts.toList, Ready R m base ⟨.code sc alt.getCode,fr,rt⟩ (cut (γ ++ σ))) :
    Ready R m base ⟨.code sc (.cases cs),fr,rt⟩ (cut (γ ++ σ)) :=
  branchWith stack eq read ty total fun _ alt mem _ _ => arms alt mem

theorem branch {cs : LCNF.Cases .impure}
    (get : access .read cs.discr Γ = some (t,Δ)) (total : tier = true ∨ covers t cs.alts)
    (arms : ∀ alt ∈ cs.alts.toList, Body R m result Γ alt.getCode J) :
    Body R m result Γ (.cases cs) J := by
  intro base fr σ hold stack cont rt sc γ model eq res js
  obtain ⟨v,_,read,ty,_⟩ := access_sound model get
  exact branchAt stack eq read ty total fun alt mem =>
    arms alt mem stack cont rt sc γ model eq res js

/-- As `branch`, where every arm is checked with the representation of the value. -/
theorem branchNarrow {cs : LCNF.Cases .impure}
    (get : access .read cs.discr Γ = some (t,Δ)) (total : tier = true ∨ covers t cs.alts)
    (arms : ∀ alt ∈ cs.alts.toList, Body R m result (Γ.arm cs.discr alt) alt.getCode J) :
    Body R m result Γ (.cases cs) J := by
  intro base fr σ hold stack cont rt sc γ model eq res js
  obtain ⟨v,_,read,ty,_⟩ := access_sound model get
  exact branchWith stack eq read ty total fun n alt mem tag ready =>
    arms alt mem stack cont rt sc γ (model.arm read tag ready) eq res js

theorem sized {check : Bool} {n : Nat} (soft : tier = true)
    (get : access .spend x Γ = some (t,Δ)) (valid : rcType t check)
    (tail : Body R m result Δ k J) : Body R m result Γ (.dec x 1 check false (some n) k) J := by
  intro base fr σ hold stack cont rt sc γ model eq res js
  obtain ⟨v,δ,read,ty,post,same,_,move⟩ := access_sound model get
  have op := operand read eq
  have align := eq.trans same.symm
  apply readyWith
  intro pre p
  by_cases form : ReleaseForm rt.heap v check (some n)
  · refine ⟨cut (δ ++ σ),.inl (.data (.dec ⟨op.lookup,extend read _⟩ (rc_repr ty valid).1 form
      (referenceFields pre.heap) (stack.dest post align) ?_)),?_⟩
    · exact stack.under move
    · intro o _ next e
      have run := code_step e
      simp only [runCode,op.lookup,Bind.bind,Except.bind,ensure,beq_self_eq_true,↓reduceIte] at run
      cases h : release rt.heap v check (some n) <;> rw [h] at run
      · contradiction
      · cases run; exact tail stack cont _ sc δ post align res js
  · refine stopped soft (.sized op.lookup (fun _ pt => pre.live (extend read _) pt) form) ?_
    intro o next e
    have run := code_step e
    simp only [runCode,op.lookup] at run
    obtain ⟨_,_,run⟩ := bind_ok run
    obtain ⟨_,rfl',run⟩ := bind_ok run
    cases rfl'
    obtain ⟨_,rel,_⟩ := bind_ok run
    unfold release at rel
    obtain ⟨i,ptr,rel⟩ := bind_ok rel
    obtain ⟨_,act,rel⟩ := bind_ok rel
    obtain ⟨old,lc⟩ := live_ok act
    split at rel
    · rename_i obj shape
      obtain ⟨_,test,_⟩ := bind_ok rel
      exact form ⟨i,_,obj,need_ok ptr,old,lc,shape,beq_iff_eq.mp (ensure_ok test)⟩
    · contradiction

end Fir.LeanIR.Spec.RC
