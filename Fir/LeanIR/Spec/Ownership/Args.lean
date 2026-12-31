module

public import Fir.LeanIR.Spec.Ownership.Roles

/-! Call arguments and constructor fields are checked in order, so using
one variable twice requires two shares unless it is borrowed or immediate. -/

@[expose] public section
namespace Fir.LeanIR.Spec.RC
open Lean Lean.Compiler
variable {a : WordSize} {base : List Location} {Γ Δ : Context} {γ δ : Locals a}
  {ps : List Param} {xs : List Arg} {vs : List (Value a)} {used : List Location}
  {v : Value a} {t u : ImpureType} {sc : Scope a}

def fits (t u : ImpureType) : Bool := decide (u = t) || (decide (u = .tobject) && t.isObjectField)

theorem fits_sound (h : fits t u) (ty : HasType v t) : HasType v u :=
  ty.widen (by simpa [fits] using h)

abbrev Expected := Option ImpureType × Bool

def signature (ps : List Param) : List Expected :=
  ps.map fun p => (ImpureType.ofExpr? p.type,p.borrow)

def fields (xs : List Arg) : List Expected := xs.map fun _ => (some .tobject,false)

def argument (Γ : Context) (t : ImpureType) (borrow : Bool) : Arg → Option Context
  | .erased => if fits .erased t || decide (t = .void) then some Γ else none
  | .fvar x => do
    let (u,Δ) ← access (if borrow then .read else .spend) x Γ
    if fits u t then some Δ else none

def arguments (Γ : Context) : List Expected → List Arg → Option Context
  | [], [] => some Γ
  | (some t,b) :: rest, x :: xs => do arguments (← argument Γ t b x) rest xs
  | _, _ => none

def cost (v : Value a) (b : Bool) := if b then [] else tokens v

inductive Passed : List Expected → List (Value a) → List Location → Prop where
  | nil : Passed [] [] []
  | cons {v t b ts vs ls : _} : HasType v t → Passed ts vs ls →
      Passed ((some t,b) :: ts) (v :: vs) (cost v b ++ ls)

theorem Passed.fields_ok (args : Passed (fields xs) vs used) :
    used = vs.filterMap Value.loc? ∧ ∀ v ∈ vs, v.matchesType .tobject := by
  induction xs generalizing vs used with
  | nil => cases args; simp
  | cons x xs ih =>
    cases args with
    | @cons v _ _ _ _ _ ty rest =>
      obtain ⟨rfl,all⟩ := ih rest
      cases e : v.loc? <;> simp [cost,tokens,e,ty.matches] <;> exact all

theorem Passed.call (args : Passed (signature ps) vs used) (r : Roots) :
    Inputs ps vs ∧ (actuals ps vs r).owned.Perm (used ++ r.owned) := by
  induction ps generalizing r vs used with
  | nil =>
    cases args
    exact ⟨.nil,.refl _⟩
  | cons p ps ih =>
    simp only [signature,List.map_cons] at args
    cases ty : ImpureType.ofExpr? p.type <;> rw [ty] at args
    · cases args
    cases args with
    | @cons v _ _ _ vs ls val rest =>
      obtain ⟨tail,perm⟩ := ih rest (r.add v p.borrow)
      refine ⟨.cons ty val tail,perm.trans ?_⟩
      · cases b : p.borrow <;> cases e : v.loc? <;>
          simp [Roots.add,cost,tokens,e] <;> exact List.perm_middle

private theorem argument_sound {b : Bool} {arg : Arg}
    (ok : Models base Γ γ) (eq : sc.env = env γ) (ev : argument Γ t b arg = some Δ) :
    ∃ v δ, sc.arg arg = .ok v ∧ (∀ x, arg = .fvar x → Reads x v γ) ∧ HasType v t ∧
      Models base Δ δ ∧ env δ = env γ ∧ Subreads γ δ ∧
      (locals γ base).owned.Perm (cost v b ++ (locals δ base).owned) := by
  cases arg with
  | type => contradiction
  | erased =>
    simp [argument] at ev
    obtain ⟨ty,rfl⟩ := ev
    refine ⟨.erased,γ,rfl,by intros; contradiction,?_,ok,rfl,fun _ _ h => h,?_⟩
    · cases t <;> first | rfl | contradiction | simp [fits] at ty
    · cases b <;> exact .refl _
  | fvar x =>
    cases e : access (if b then .read else .spend) x Γ with
    | none => simp [argument,e] at ev
    | some pair =>
      obtain ⟨u,g⟩ := pair
      simp [argument,e] at ev
      obtain ⟨fit,rfl⟩ := ev
      obtain ⟨v,δ,read,ty,post,envEq,sub,move⟩ := access_sound ok e
      refine ⟨v,δ,(operand read eq).lookup,fun y h => ?_,fits_sound fit ty,post,envEq,sub,?_⟩
      · cases h; exact read
      · cases b <;> exact move

private theorem args_sound {ts : List Expected}
    (ok : Models base Γ γ) (eq : sc.env = env γ) (ev : arguments Γ ts xs = some Δ) :
    ∃ vs δ used, xs.mapM sc.arg = .ok vs ∧ (∀ x, .fvar x ∈ xs → ∃ v, Reads x v γ) ∧
      Passed ts vs used ∧ Models base Δ δ ∧ env δ = env γ ∧
      (locals γ base).owned.Perm (used ++ (locals δ base).owned) := by
  induction xs generalizing Γ γ ts with
  | nil =>
    cases ts with
    | nil =>
      cases ev
      exact ⟨[],γ,[],rfl,by simp,.nil,ok,rfl,.refl _⟩
    | cons head => cases head with | mk t b => cases t <;> contradiction
  | cons arg xs ih =>
    match ts with
    | [] => contradiction
    | (none,_) :: _ => contradiction
    | (some t,b) :: ts =>
      cases e : argument Γ t b arg with
      | none => simp [arguments,e] at ev
      | some g =>
        simp [arguments,e] at ev
        obtain ⟨v,δ,act,read,ty,post,envEq,sub,move⟩ := argument_sound ok eq e
        obtain ⟨vs,δ',ls,acts,reads,pass,result,envEq',move'⟩ :=
          ih post (eq.trans envEq.symm) ev
        refine ⟨v :: vs,δ',_,?_,?_,.cons ty pass,result,envEq'.trans envEq,?_⟩
        · rw [List.mapM_cons,act,acts]; rfl
        · intro x mem
          rcases List.mem_cons.mp mem with h | mem
          · exact ⟨v,read x h.symm⟩
          · obtain ⟨w,r⟩ := reads x mem; exact ⟨_,sub _ _ r⟩
        · rw [List.append_assoc]; exact move.trans (move'.append_left _)

theorem arguments_sound {ts : List Expected} {args : Array Arg}
    (ok : Models base Γ γ) (eq : sc.env = env γ) (ev : arguments Γ ts args.toList = some Δ) :
    ∃ (vs : Array (Value a)), ∃ δ used, Operands γ sc args vs ∧
      Passed ts vs.toList used ∧ Models base Δ δ ∧ env δ = env γ ∧
      (locals γ base).owned.Perm (used ++ (locals δ base).owned) := by
  obtain ⟨vs,δ,ls,run,read,pass,post,envEq,move⟩ := args_sound ok eq ev
  refine ⟨vs.toArray,δ,ls,⟨?_,by simpa using read⟩,by simpa using pass,post,envEq,move⟩
  rw [Array.mapM_eq_mapM_toList,run]; rfl


/-- Passing arguments makes no new loan. -/
theorem arguments_loans {frame : List Location} {ts : List Expected} {xs : List Arg} (ok : Models base Γ γ)
    (ev : arguments Γ ts xs = some Δ) (post : Models base Δ δ) (same : env δ = env γ) :
    ∀ i ∈ (locals δ frame).borrowed, i ∈ (locals γ frame).borrowed := by
  induction xs generalizing Γ γ ts with
  | nil =>
    cases ts with
    | nil => cases ev; rw [eq_of_model ok post same]; exact fun _ h => h
    | cons head => cases head with | mk t b => cases t <;> contradiction
  | cons arg xs ih =>
    match ts with
    | [] => contradiction
    | (none,_) :: _ => contradiction
    | (some t,b) :: ts =>
      cases e : argument Γ t b arg with
      | none => simp [arguments,e] at ev
      | some g =>
        simp [arguments,e] at ev
        cases arg with
        | type => contradiction
        | erased =>
          simp [argument] at e
          obtain ⟨_,rfl⟩ := e
          exact ih ok ev same
        | fvar x =>
          cases use : access (if b then .read else .spend) x Γ with
          | none => simp [argument,use] at e
          | some pair =>
            obtain ⟨u,g'⟩ := pair
            simp [argument,use] at e
            obtain ⟨_,rfl⟩ := e
            obtain ⟨_,δ',_,_,mid,envEq,_,_⟩ := access_sound ok use
            exact fun i mem => borrowSubset ok use mid envEq i (ih mid ev (same.trans envEq.symm) i mem)

/-- Passing arguments leaves the open slots alone. -/
theorem arguments_holes {ts : List Expected} {xs : List Arg} (ok : Models base Γ γ)
    (ev : arguments Γ ts xs = some Δ) (post : Models base Δ δ) (same : env δ = env γ) :
    holes δ = holes γ := by
  induction xs generalizing Γ γ ts with
  | nil =>
    cases ts with
    | nil => cases ev; rw [eq_of_model ok post same]
    | cons head => cases head with | mk t b => cases t <;> contradiction
  | cons arg xs ih =>
    match ts with
    | [] => contradiction
    | (none,_) :: _ => contradiction
    | (some t,b) :: ts =>
      cases e : argument Γ t b arg with
      | none => simp [arguments,e] at ev
      | some g =>
        simp [arguments,e] at ev
        cases arg with
        | type => contradiction
        | erased =>
          simp [argument] at e
          obtain ⟨_,rfl⟩ := e
          exact ih ok ev same
        | fvar x =>
          cases use : access (if b then .read else .spend) x Γ with
          | none => simp [argument,use] at e
          | some pair =>
            obtain ⟨u,g'⟩ := pair
            simp [argument,use] at e
            obtain ⟨_,rfl⟩ := e
            obtain ⟨_,δ',_,_,mid,envEq,_,_⟩ := access_sound ok use
            exact (ih mid ev (same.trans envEq.symm)).trans (access_holes ok use mid envEq)

/-- The bindings that are left were there before. -/
theorem arguments_sub {ts : List Expected} {xs : List Arg} (ok : Models base Γ γ)
    (ev : arguments Γ ts xs = some Δ) (post : Models base Δ δ) (same : env δ = env γ) :
    Subreads γ δ := by
  induction xs generalizing Γ γ ts with
  | nil =>
    cases ts with
    | nil => cases ev; rw [eq_of_model ok post same]; exact fun _ _ h => h
    | cons head => cases head with | mk t b => cases t <;> contradiction
  | cons arg xs ih =>
    match ts with
    | [] => contradiction
    | (none,_) :: _ => contradiction
    | (some t,b) :: ts =>
      cases e : argument Γ t b arg with
      | none => simp [arguments,e] at ev
      | some g =>
        simp [arguments,e] at ev
        cases arg with
        | type => contradiction
        | erased =>
          simp [argument] at e
          obtain ⟨_,rfl⟩ := e
          exact ih ok ev same
        | fvar x =>
          cases use : access (if b then .read else .spend) x Γ with
          | none => simp [argument,use] at e
          | some pair =>
            obtain ⟨u,g'⟩ := pair
            simp [argument,use] at e
            obtain ⟨_,rfl⟩ := e
            obtain ⟨_,δ',_,_,mid,envEq,sub,_⟩ := access_sound ok use
            exact fun y w read => sub y w (ih mid ev (same.trans envEq.symm) y w read)

/-- Only the erased object-word edges have a dynamic representation test.
Arity and payment of actual arguments use the original signature. -/
def edgeFits (tier : Bool) (t u : ImpureType) := fits t u || (tier && Check.narrows t u)

def expected (tier : Bool) (t : ImpureType) : ImpureType :=
  if tier && Check.narrows .tobject t then .tobject else t

def callSignature (tier : Bool) (ps : List Param) : List Expected :=
  ps.map fun p => ((ImpureType.ofExpr? p.type).map (expected tier),p.borrow)

theorem expected_type {tier : Bool} (ty : HasType v (expected tier t)) :
    HasType v t ∨ tier = true ∧ (t = .object ∨ t = .tagged) ∧ HasType v .tobject ∧
      checkedValue v t = .error .invalid := by
  unfold expected at ty
  split at ty
  · rename_i h
    obtain ⟨soft,test⟩ := Bool.and_eq_true_iff.mp h
    have kind : t = .object ∨ t = .tagged := by cases t <;> first | contradiction | simp
    by_cases ok : HasType v t
    · exact .inl ok
    refine .inr ⟨soft,kind,ty,?_⟩
    have mt := ty.matches
    rcases kind with rfl | rfl <;> cases v with
    | object q => cases q <;> first | rfl | exact (ok rfl).elim
    | erased => first | rfl | exact (ok rfl).elim
    | scalar => contradiction
  · exact .inl ty

theorem edge_type {tier : Bool} (ty : HasType v t) (fit : edgeFits tier t u) :
    HasType v u ∨ tier = true ∧ (u = .object ∨ u = .tagged) ∧ HasType v .tobject ∧
      checkedValue v u = .error .invalid := by
  rcases Bool.or_eq_true_iff.mp fit with ok | narrow
  · exact .inl (fits_sound ok ty)
  apply expected_type
  obtain ⟨soft,repr⟩ := Bool.and_eq_true_iff.mp narrow
  have eq : t = .tobject := by cases t <;> first | rfl | contradiction
  subst t; simpa [expected,soft,repr] using ty

theorem Passed.head {tier : Bool} {p : Param}
    (args : Passed (callSignature tier (p :: ps)) (v :: vs) used) :
    (∀ t, ImpureType.ofExpr? p.type = some t → HasType v (expected tier t)) ∧
      ∃ rest, Passed (callSignature tier ps) vs rest := by
  simp only [callSignature,List.map_cons] at args
  cases ty : ImpureType.ofExpr? p.type <;> rw [ty] at args
  · cases args
  simp only [Option.map_some] at args
  cases args with
  | cons val rest => exact ⟨fun t e => by cases e; exact val,_,rest⟩

theorem Passed.edge {tier : Bool} (args : Passed (callSignature tier ps) vs used) (r : Roots) :
    (Inputs ps vs ∨ tier = true ∧ Mismatch ps vs) ∧
    (actuals ps vs r).owned.Perm (used ++ r.owned) := by
  induction ps generalizing r vs used with
  | nil =>
    cases args
    exact ⟨.inl .nil,.refl _⟩
  | cons p ps ih =>
    simp only [callSignature,List.map_cons] at args
    cases ty : ImpureType.ofExpr? p.type <;> rw [ty] at args
    · cases args
    simp only [Option.map_some] at args
    cases args with
    | @cons v _ _ _ vs ls val rest =>
      obtain ⟨tail,perm⟩ := ih rest (r.add v p.borrow)
      refine ⟨?_,perm.trans ?_⟩
      · rcases expected_type val with good | ⟨soft,kind,orig,fail⟩
        · rcases tail with ok | ⟨soft,bad⟩
          · exact .inl (.cons ty good ok)
          · exact .inr ⟨soft,.there ty good bad⟩
        · exact .inr ⟨soft,.here ty (kind.imp id .inl) orig fail⟩
      · cases b : p.borrow <;> cases e : v.loc? <;>
          simp [Roots.add,cost,tokens,e] <;> exact List.perm_middle

/-! ## Local values at erased parameters

Lean's boxed wrappers pass every argument on, also those that the callee
declares erased. The machine binds such an argument only when it holds no
reference, and otherwise the run goes wrong. So the argument is spent as an
object word, and no share is lost by a run that continues. -/

/-- The type an argument needs. An erased or void parameter takes any object word. -/
def laxExpected (tier : Bool) (t : ImpureType) : ImpureType :=
  if t == .erased || t == .void then .tobject else expected tier t

private theorem sink_cases (sink : (t == .erased || t == .void) = true) : t = .erased ∨ t = .void := by
  cases t <;> first | exact .inl rfl | exact .inr rfl | contradiction

def laxSignature (tier : Bool) (ps : List Param) : List Expected :=
  ps.map fun p => ((ImpureType.ofExpr? p.type).map (laxExpected tier),p.borrow)

def signatureFor (lax tier : Bool) (ps : List Param) : List Expected :=
  match lax with
  | false => callSignature tier ps
  | true => laxSignature tier ps

theorem HasType.lax {tier : Bool} (ty : HasType v (expected tier t)) :
    HasType v (laxExpected tier t) := by
  unfold laxExpected
  split
  next sink =>
    have sinks := sink_cases sink
    rcases sinks with rfl | rfl <;> cases tier <;> cases v with
    | object o => cases o <;> first | contradiction | cases ty
    | erased => rfl
    | scalar => contradiction
  next => exact ty

theorem Passed.lax {tier : Bool} (args : Passed (callSignature tier ps) vs used) :
    Passed (laxSignature tier ps) vs used := by
  induction ps generalizing vs used with
  | nil => exact args
  | cons p ps ih =>
    simp only [callSignature,laxSignature,List.map_cons] at args ⊢
    cases ty : ImpureType.ofExpr? p.type <;> rw [ty] at args
    · cases args
    simp only [Option.map_some] at args ⊢
    cases args with
    | cons val rest => exact .cons val.lax (ih rest)

theorem Passed.relax {loose lax tier : Bool} (le : loose = true → lax = true)
    (args : Passed (signatureFor loose tier ps) vs used) :
    Passed (signatureFor lax tier ps) vs used := by
  cases loose <;> cases lax
  · exact args
  · exact args.lax
  · cases le rfl
  · exact args

/-- A value of the expected type binds, or it is a witness that the run stops. -/
theorem lax_type {tier : Bool} (ty : HasType v (laxExpected tier t)) :
    (∃ w, checkedValue v t = .ok w) ∨
      (t = .object ∨ t = .tagged ∨ t = .erased ∨ t = .void) ∧ HasType v .tobject ∧
        checkedValue v t = .error .invalid := by
  unfold laxExpected at ty
  split at ty
  next sink =>
    have sinks := sink_cases sink
    rcases sinks with rfl | rfl <;> cases v with
    | object o =>
      cases o with
      | tagged => exact .inl ⟨.erased,rfl⟩
      | heap => exact .inr ⟨by simp,ty,rfl⟩
    | erased => exact .inl ⟨.erased,rfl⟩
    | scalar => contradiction
  next =>
    rcases expected_type ty with ok | ⟨_,kind,orig,fail⟩
    · exact .inl ⟨v,ok⟩
    · exact .inr ⟨kind.imp id .inl,orig,fail⟩

/-- As `Passed.edge`, for arguments that bind instead of having the declared types. -/
theorem Passed.binds {tier : Bool} (args : Passed (laxSignature tier ps) vs used) (r : Roots) :
    ((∃ ws, Binds ps vs ws) ∨ Mismatch ps vs) ∧
    (actuals ps vs r).owned.Perm (used ++ r.owned) := by
  induction ps generalizing r vs used with
  | nil =>
    cases args
    exact ⟨.inl ⟨[],.nil⟩,.refl _⟩
  | cons p ps ih =>
    simp only [laxSignature,List.map_cons] at args
    cases ty : ImpureType.ofExpr? p.type <;> rw [ty] at args
    · cases args
    simp only [Option.map_some] at args
    cases args with
    | @cons v _ _ _ vs ls val rest =>
      obtain ⟨tail,perm⟩ := ih rest (r.add v p.borrow)
      refine ⟨?_,perm.trans ?_⟩
      · rcases lax_type val with ⟨w,good⟩ | ⟨kind,orig,fail⟩
        · rcases tail with ⟨ws,ok⟩ | bad
          · exact .inl ⟨w :: ws,.cons ty good ok⟩
          · exact .inr (.there ty good bad)
        · exact .inr (.here ty kind orig fail)
      · cases b : p.borrow <;> cases e : v.loc? <;>
          simp [Roots.add,cost,tokens,e] <;> exact List.perm_middle

end Fir.LeanIR.Spec.RC
