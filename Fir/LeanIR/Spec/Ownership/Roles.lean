module

public import Fir.LeanIR.Spec.Ownership.Params

/-! Abstract lexical bindings, aligned with the actual environment in stack
order. Base loans are backed by the fixed embedder frame. An owned binding
carries one plus its extra retained shares. Spending the last one leaves a
moved binding in place, so shadowing never revives an older binding. -/

@[expose] public section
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

/-- The value of `isShared` that a role `flag` knows. -/
def shareFlag (fast : Bool) : Value a := .scalar (.uint8 (if fast then 0 else 1))

def _root_.Fir.LeanIR.Spec.Role.borrows : Role → Prop
  | .loan _ => True
  | _ => False

/-- What a role says about its value: an
object with moved fields is a heap reference, and a flag has its value. -/
def Grant (_base : List Location) (v : Value a) : Role → Prop
  | .hollow _ => v.loc?.isSome
  | .flag fast => v = shareFlag fast
  | _ => True

inductive Models (base : List Location) : Context → Locals a → Prop where
  | nil : Models base [] []
  | cons {x v t r Γ γ : _} : HasType v t →
      Grant base v r →
      Models base Γ γ → Models base (⟨x,t,r⟩ :: Γ) (⟨x,v,r⟩ :: γ)

theorem Models.own (ok : Models base Γ γ) (x : FVarId) (ty : HasType v t) :
    Models base (⟨x,t,.own 0⟩ :: Γ) (⟨x,v,.own 0⟩ :: γ) :=
  .cons ty trivial ok

theorem Models.kept (ok : Models base Γ γ) :
    ∀ i ∈ base, i ∈ (locals γ base).owned := by
  induction ok with
  | nil => exact fun _ h => h
  | @cons x v t r Γ γ _ _ _ ih =>
    intro i mem
    specialize ih i mem
    cases r <;> cases e : v.loc? <;> simp [locals,e,ih]

def spent (Γ : Context) : Bool := Γ.all fun b =>
  !(Check.mayHeap b.type) || match b.role with | .own _ | .loan (_+1) | .hollow _ => false | _ => true

theorem Models.allSpent (ok : Models base Γ γ) (done : spent Γ) :
    (locals γ base).owned = base := by
  induction ok with
  | nil => rfl
  | @cons x v t r Γ γ ty grant _ ih =>
    change (_ && spent Γ) = true at done
    obtain ⟨small,rest⟩ := Bool.and_eq_true_iff.mp done
    rcases r with _ | (_ | n) | n | js | f
    case flag => obtain rfl : v = shareFlag f := grant; simpa [locals,shareFlag,Value.loc?] using ih rest
    all_goals cases e : v.loc? <;> simp [locals,e,ih rest] <;>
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
  | .moved | .hollow _ => none
  | .flag fast => if Check.mayHeap t then none else some (.flag fast)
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
    (loan : Grant base v r)
    (e : adjust act t r = some s) (γ : Locals a) (x : FVarId) :
    r.readable ∧ Grant base v s ∧
    Change v (locals (⟨x,v,r⟩ :: γ) frame).owned
      (locals (⟨x,v,s⟩ :: γ) frame).owned act := by
  cases r with
  | moved | hollow => contradiction
  | flag fast =>
    simp [adjust] at e
    obtain ⟨small,rfl⟩ := e
    have none := ty.noLoc small
    exact ⟨rfl,loan,by cases act <;> simp [Change,locals,tokens,none]⟩
  | loan n =>
    cases act with
    | read => cases e; exact ⟨rfl,loan,.refl _⟩
    | spend =>
      cases n with
      | zero =>
        simp [adjust] at e
        obtain ⟨small,rfl⟩ := e
        exact ⟨rfl,loan,by simp [Change,tokens,ty.noLoc small]⟩
      | succ k =>
        cases e
        refine ⟨rfl,loan,?_⟩
        cases eq : v.loc? <;> simp [Change,locals,tokens,eq,List.replicate_succ]
    | inc k =>
      cases e
      refine ⟨rfl,loan,?_⟩
      cases eq : v.loc? <;> simp [Change,locals,tokens,eq,← List.append_assoc]
  | own n =>
    cases act with
    | read => cases e; exact ⟨rfl,trivial,.refl _⟩
    | spend =>
      cases n with
      | zero =>
        cases small : Check.mayHeap t <;> simp [adjust,small] at e <;> subst s
        · exact ⟨rfl,trivial,by simp [Change,tokens,ty.noLoc small]⟩
        · refine ⟨rfl,trivial,?_⟩
          cases eq : v.loc? <;> simp [Change,locals,tokens,eq]
      | succ n =>
        cases e
        refine ⟨rfl,trivial,?_⟩
        cases eq : v.loc? <;> simp [Change,locals,tokens,eq,List.replicate_succ]
    | inc k =>
      cases e
      refine ⟨rfl,trivial,?_⟩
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
        · cases r <;> cases el : w.loc? <;> simp only [locals,el] <;> first | exact move | exact move.frame _ | exact move.frame [_]

theorem access_sound {act : Action} (ok : Models base Γ γ)
    (e : access act x Γ = some (t,Δ)) :
    ∃ v δ, Reads x v γ ∧ HasType v t ∧ Models base Δ δ ∧ env δ = env γ ∧
      Subreads γ δ ∧ Change v (locals γ base).owned (locals δ base).owned act := by
  exact access_frame base ok e

/-- The context and the names fix the bindings. -/
theorem eq_of_model {fund frame : List Location} (model : Models fund Γ γ) (post : Models frame Γ δ) (eq : env δ = env γ) :
    δ = γ := by
  induction model generalizing δ with
  | nil => cases post; rfl
  | cons _ _ _ ih =>
    cases post with
    | cons _ _ more =>
      simp only [env,List.map_cons,List.cons.injEq,Prod.mk.injEq] at eq
      rw [ih more eq.2,eq.1.2]

/-- An access makes no new loan. -/
theorem borrowSubset {act : Action} {u : ImpureType} {fund frame : List Location} (model : Models fund Γ γ)
    (use : access act x Γ = some (u,Δ)) (post : Models fund Δ δ) (same : env δ = env γ) :
    ∀ i, i ∈ (locals δ frame).borrowed → i ∈ (locals γ frame).borrowed := by
  induction model generalizing Δ δ with
  | nil => contradiction
  | @cons y v t r Γ γ ty loan model ih =>
    by_cases h : x = y
    · subst y
      cases adj : adjust act t r with
      | none => simp [access,adj] at use
      | some s =>
        simp [access,adj] at use; obtain ⟨rfl,rfl⟩ := use
        cases post with
        | cons _ _ post =>
          simp only [env,List.map_cons,List.cons.injEq,Prod.mk.injEq] at same
          have eq := eq_of_model model post same.2
          rw [same.1.2,eq]
          have imp : s.borrows → r.borrows := by
            rcases r with _ | n | (_|n) | js | f
            · contradiction
            · exact fun _ => trivial
            · cases act <;> cases h : Check.mayHeap t <;> simp [adjust,h] at adj <;> subst s <;> simp [Role.borrows]
            · cases act <;> simp [adjust] at adj <;> subst s <;> simp [Role.borrows]
            · contradiction
            · simp [adjust] at adj; obtain ⟨_,rfl⟩ := adj; exact id
          intro i mem
          cases r <;> cases s <;> cases e : v.loc? <;>
            simp [locals,e,Role.borrows] at imp mem ⊢ <;> grind
    · cases rest : access act x Γ with
      | none => simp [access,h,rest] at use
      | some pair =>
        obtain ⟨w,E⟩ := pair
        simp [access,h,rest] at use; obtain ⟨rfl,rfl⟩ := use
        cases post with
        | cons _ _ post =>
          simp only [env,List.map_cons,List.cons.injEq,Prod.mk.injEq] at same
          rw [same.1.2]
          intro i mem
          have sub := ih rest post same.2 i
          cases r <;> cases e : v.loc? <;> simp [locals,e] at mem ⊢ <;> grind

/-! ### Open slots

The slots that the bindings hold open. They are a function of the bindings, so
they change exactly when a role does. -/

def holes (γ : Locals a) : OpenSlots := fun i j => γ.any fun b =>
  match b.role with
  | .hollow js => b.value.loc? == some i && js.contains j
  | _ => false

/-- The shares that open objects take from the owners of a location. -/
def hollows (γ : Locals a) (i : Location) : Nat := γ.countP fun b =>
  match b.role with
  | .hollow _ => b.value.loc? == some i
  | _ => false

def solid (Γ : Context) : Bool := Γ.all fun b => match b.role with | .hollow _ => false | _ => true

@[simp] theorem holes_nil : holes ([] : Locals a) = noSlots := rfl

theorem holes_append (γ δ : Locals a) (i : Location) (j : Nat) :
    holes (γ ++ δ) i j = (holes γ i j || holes δ i j) := by simp [holes]

theorem hollows_append (γ δ : Locals a) (i : Location) : hollows (γ ++ δ) i = hollows γ i + hollows δ i := by
  simp [hollows]

theorem holes_hollows {i : Location} {j : Nat} (opened : holes γ i j) : 0 < hollows γ i := by
  simp only [holes,List.any_eq_true] at opened
  obtain ⟨b,mem,at_⟩ := opened
  refine List.countP_pos_iff.mpr ⟨b,mem,?_⟩
  cases r : b.role <;> simp [r] at at_ ⊢
  exact at_.1

/-- Every share of the caller and of an open object is still there. -/
theorem countLocals (γ : Locals a) (l : List Location) (i : Location) :
    l.count i + hollows γ i ≤ (locals γ l).owned.count i := by
  induction γ with
  | nil => exact Nat.le_refl _
  | cons b γ ih =>
    obtain ⟨y,w,r⟩ := b
    unfold hollows at ih ⊢
    rw [List.countP_cons]
    cases r <;> cases e : w.loc? <;> simp [locals,e,List.count_append,List.count_cons] <;> omega

/-- A readable name has a loan or a share of its own. -/
theorem reads_root {l : List Location} {i : Location} (read : Reads x v γ) (e : v.loc? = some i) :
    i ∈ (locals γ l).borrowed ∨ l.count i + hollows γ i < (locals γ l).owned.count i := by
  induction read with
  | @here r γ ne =>
    have := countLocals γ l i
    unfold hollows at this ⊢
    rw [List.countP_cons]
    cases r with
    | moved | hollow => contradiction
    | loan n => left; simp [locals,e]
    | own n => right; simp [locals,e,List.count_append]; omega
    | flag => right; simp [locals,e]; omega
  | @there b γ ne _ ih =>
    obtain ⟨y,w,r⟩ := b
    unfold hollows at ih ⊢
    rw [List.countP_cons]
    rcases ih with loan | more
    · left; cases r <;> cases ew : w.loc? <;> simp [locals,ew,loan]
    · right; cases r <;> cases ew : w.loc? <;> simp [locals,ew,List.count_append,List.count_cons] <;> omega

/-- An access leaves the open slots alone. -/
theorem access_holes {act : Action} {u : ImpureType} {fund : List Location} (model : Models fund Γ γ)
    (use : access act x Γ = some (u,Δ)) (post : Models fund Δ δ) (same : env δ = env γ) :
    holes δ = holes γ := by
  induction model generalizing Δ δ with
  | nil => contradiction
  | @cons y v t r Γ γ ty loan model ih =>
    by_cases h : x = y
    · subst y
      cases adj : adjust act t r with
      | none => simp [access,adj] at use
      | some s =>
        simp [access,adj] at use; obtain ⟨rfl,rfl⟩ := use
        cases post with
        | cons _ _ post =>
          simp only [env,List.map_cons,List.cons.injEq,Prod.mk.injEq] at same
          rw [same.1.2,eq_of_model model post same.2]
          funext i j
          unfold holes
          rw [List.any_cons,List.any_cons]
          congr 1
          cases r with
          | moved | hollow => contradiction
          | flag f => simp [adjust] at adj; obtain ⟨_,rfl⟩ := adj; rfl
          | loan n =>
            cases act <;> cases n <;> simp [adjust] at adj <;>
              first | (subst s; rfl) | (obtain ⟨_,rfl⟩ := adj; rfl)
          | own n =>
            cases act <;> cases n <;> cases heap : Check.mayHeap t <;>
              simp [adjust,heap] at adj <;> subst s <;> rfl
    · cases rest : access act x Γ with
      | none => simp [access,h,rest] at use
      | some pair =>
        obtain ⟨w,E⟩ := pair
        simp [access,h,rest] at use; obtain ⟨rfl,rfl⟩ := use
        cases post with
        | cons _ _ post =>
          simp only [env,List.map_cons,List.cons.injEq,Prod.mk.injEq] at same
          have := ih rest post same.2
          rw [same.1.2]
          funext i j
          have at_ := congrFun (congrFun this i) j
          unfold holes at at_ ⊢
          rw [List.any_cons,List.any_cons,at_]

theorem Models.holeless (ok : Models base Γ γ) (done : solid Γ) : holes γ = noSlots := by
  induction ok with
  | nil => rfl
  | @cons x v t r Γ γ _ _ _ ih =>
    simp only [solid,List.all_cons,Bool.and_eq_true] at done
    funext i j
    have at_ := congrFun (congrFun (ih done.2) i) j
    unfold holes at at_ ⊢
    rw [List.any_cons,at_]
    cases r <;> first | rfl | (simp at done)

theorem spent_solid (done : spent Γ) (ok : Models (a := a) base Γ γ) : solid Γ := by
  induction ok with
  | nil => rfl
  | @cons x v t r Γ γ ty grant _ ih =>
    change (_ && spent Γ) = true at done
    obtain ⟨small,rest⟩ := Bool.and_eq_true_iff.mp done
    simp only [solid,List.all_cons,Bool.and_eq_true]
    refine ⟨?_,ih rest⟩
    cases r <;> try rfl
    simp at small
    have none := ty.noLoc small
    simp [Grant,none] at grant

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

/-- The list of owners does not matter for the bindings. -/
theorem Models.any {b : List Location} (ok : Models base Γ γ) : Models b Γ γ := by
  induction ok with
  | nil => exact .nil
  | @cons z v t r Γ γ ty grant _ ih => exact .cons ty (by cases r <;> exact grant) ih

theorem Models.length (ok : Models base Γ γ) : (env γ).length = Γ.length := by
  induction ok <;> simp_all [env]

theorem Models.parts {Ψ : Context} (ok : Models base (Ψ ++ Γ) γ) :
    ∃ front rest, γ = front ++ rest ∧ front.length = Ψ.length ∧ Models base Ψ front ∧ Models base Γ rest := by
  induction Ψ generalizing γ with
  | nil => exact ⟨[],γ,rfl,rfl,.nil,ok⟩
  | cons b Ψ ih =>
    cases ok with
    | cons ty grant ok =>
      obtain ⟨front,rest,rfl,len,one,two⟩ := ih ok
      exact ⟨_::front,rest,rfl,congrArg (·+1) len,.cons ty grant one,two⟩

/-- Bindings that hold no slot open may be put on top. -/
theorem Models.holesUnder {Ψ : Context} {xs : Env a} (ok : Models base (Ψ ++ Γ) δ) (done : solid Ψ)
    (old : Models base Γ γ) (same : env δ = xs ++ env γ) : holes δ = holes γ := by
  obtain ⟨front,rest,rfl,_,one,two⟩ := ok.parts
  have eq : env rest = env γ := by
    have len := two.length.trans old.length.symm
    rw [show env (front ++ rest) = env front ++ env rest from List.map_append] at same
    exact (List.append_inj' same len).2
  rw [eq_of_model old two eq]
  funext i j
  rw [holes_append,one.holeless done]; rfl

theorem Models.holesDrop (ok : Models base Γ γ) (n : Nat) (done : spent (Γ.take n)) :
    holes (γ.drop n) = holes γ := by
  rw [← List.take_append_drop n Γ] at ok
  obtain ⟨front,rest,rfl,len,one,two⟩ := ok.parts
  have some : (front ++ rest).drop n = rest ∨ rest = [] ∧ (front ++ rest).drop n = [] := by
    rw [List.length_take] at len
    by_cases h : n ≤ Γ.length
    · exact .inl (List.drop_left' (by omega))
    · have r := two.length
      have : rest = [] := List.eq_nil_of_length_eq_zero (by simp [env] at r; omega)
      exact .inr ⟨this,List.drop_eq_nil_of_le (by simp [this]; omega)⟩
  have eq : (front ++ rest).drop n = rest := some.elim id fun h => h.2.trans h.1.symm
  rw [eq]; funext i j
  rw [holes_append,one.holeless (spent_solid done one)]; rfl

theorem parameters_front (ps : List Param) (Γ : Context) : ∃ Ψ, parameters ps Γ = Ψ ++ Γ ∧ solid Ψ := by
  unfold parameters
  induction ps generalizing Γ with
  | nil => exact ⟨[],rfl,rfl⟩
  | cons p ps ih =>
    obtain ⟨Ψ,eq,ok⟩ := ih (⟨p.fvarId,(ImpureType.ofExpr? p.type).getD .erased,if p.borrow then .loan else .own 0⟩ :: Γ)
    refine ⟨Ψ ++ [_],by rw [List.foldl_cons,eq,List.append_assoc]; rfl,?_⟩
    simp only [solid,List.all_append,Bool.and_eq_true] at ok ⊢
    exact ⟨ok,by cases p.borrow <;> rfl⟩

theorem parameters_solid (ps : List Param) {Γ : Context} (ok : solid Γ) : solid (parameters ps Γ) := by
  unfold parameters
  induction ps generalizing Γ with
  | nil => exact ok
  | cons p ps ih =>
    refine ih ?_
    simp only [solid,List.all_cons,Bool.and_eq_true]
    exact ⟨by cases p.borrow <;> rfl,ok⟩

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
    (model : Models base Γ γ) :
    ∃ δ, Models base (parameters ps Γ) δ ∧
      env δ = (pairs ps vs).reverse ++ env γ ∧
      ∀ frame, locals δ frame = actuals ps vs (locals γ frame) := by
  induction ok generalizing Γ γ with
  | nil => exact ⟨_,model,rfl,fun _ => rfl⟩
  | @cons p v t ps vs ty val tail ih =>
    let r := if p.borrow then Role.loan 0 else .own 0
    let b : Binding a := ⟨p.fvarId,v,r⟩
    have eq frame : locals (b :: γ) frame = (locals γ frame).add v p.borrow := by
      cases e : v.loc? <;> cases br : p.borrow <;> simp [b,r,locals,br,e,Roots.add]
    have next : Models base (⟨p.fvarId,t,r⟩ :: Γ) (b :: γ) :=
      .cons val (by unfold r; split <;> exact trivial) model
    obtain ⟨δ,post,envEq,roots⟩ := ih next
    refine ⟨δ,?_,?_,fun frame => ?_⟩
    · simpa [parameters,ty,r] using post
    · simpa [pairs,env,b] using envEq
    · rw [roots,eq]; rfl

end Fir.LeanIR.Spec.RC
