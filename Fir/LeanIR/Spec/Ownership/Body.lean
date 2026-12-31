module

public import Fir.LeanIR.Spec.Ownership.Boost
public import Fir.LeanIR.Spec.Ownership.Lend
public import Fir.LeanIR.Spec.Ownership.Closure
import Fir.LeanIR.CoreBodies

/-! The ownership check of one body. It follows the code once for each context and set of facts, and it returns a proof.
Compilation erases the proofs. A failure names the first instruction without a rule.

The check chooses which loans end, which names live on in a join and which fields to open. These choices are not trusted:
the rules check what they need. -/

@[expose] public section
namespace Fir.LeanIR.Spec.RC
open Lean Lean.Compiler

-- Lean 4.37-rc2 requires the legacy do elaborator for these dependent binds.
set_option backward.do.legacy true

structure Cert (P : Prop) : Type where
  down : P

abbrev CheckResult (P : Prop) := Except String (Cert P)

def require (P : Prop) [Decidable P] (reason : String) : CheckResult P :=
  if h : P then .ok ⟨h⟩ else .error reason

def get {α : Type} (o : Option α) (reason : String) :
    Except String {x // o = some x} :=
  match o with
  | some x => .ok ⟨x,rfl⟩
  | none => .error reason

/-- What a body may contain besides the instructions of the present checks:
bindings that build a closure, and applications of local values. `wide`
admits an erased value bound at type `tagged`. `lax` admits a local object word as the argument
of an erased or void parameter. `narrow` lets an arm of a case distinction use
the representation of the value. `constants` binds a constant with more shares than a
count can hold, and drops the rest at the end. -/
class Mode where
  closures : Bool
  applications : Bool
  wide : Bool := false
  lax : Bool := false
  narrow : Bool := false
  constants : Bool := false

instance (priority := low) Mode.plain : Mode := ⟨false,false,false,false,false,false⟩

/-- The declarations to be checked, each once. Bodies may call any of them. -/
def Listed (m : Module) (names : List Name) (f : Name) (d : Decl) (t : ImpureType) : Prop :=
  f ∈ names ∧ m.program.findDecl? f = some d ∧ ImpureType.ofExpr? d.type = some t

/-- The source of each callable signature also certifies the body and
initialization class when the declaration is nullary. A certificate with
applications may also assume every pending application. -/
def CallRules {a : WordSize} {tier clo lax : Bool} (R : Assumptions a tier clo lax) (m : Module)
    (names : List Name) (app : Bool := false) : Prop :=
  (∀ f d t, Listed m names f d t →
    Callable R m f d.params t ∧ (d.params.isEmpty = true → ConstantBody m f)) ∧
  (app = true → ∀ b s c, Applied m R b s c → R b s c)

local instance : DecidableEq FVarId := fun x y => decidable_of_iff (x == y) beq_iff_eq

deriving instance DecidableEq for Reg

section
variable {a : WordSize} {m : Module} {tier clo lax : Bool} {R : Assumptions a tier clo lax} {result : ImpureType}
  {Φ Ψ : Facts} {Γ Δ : Context} {k : Code} {J : Sites} {x : FVarId}

/-- The body, where the object of `own` is known to be exclusive. -/
def Holds (own : Option FVarId) (R : Assumptions a tier clo lax) (m : Module) (result : ImpureType) (J : Sites)
    (Φ : Facts) (Γ : Context) (k : Code) : Prop :=
  match own with
  | none => Body R m result Γ k J Φ
  | some x => Excl R m result Γ x k J Φ

theorem Holds.of {own : Option FVarId} (tail : Body R m result Γ k J Φ) : Holds own R m result J Φ Γ k := by
  cases own <;> first | exact tail | exact tail.excl

theorem Holds.weaken {own : Option FVarId} (sub : ∀ f ∈ Ψ, f ∈ Φ) (tail : Holds own R m result J Ψ Γ k) :
    Holds own R m result J Φ Γ k := by
  cases own with
  | none => exact Body.weaken sub tail
  | some x => exact fun stack cont rt sc γ G here only => tail stack cont rt sc γ G (here.weaken sub) only

theorem Holds.forget {own : Option FVarId} (soft : tier = true) (bs : List Bool)
    (tail : Holds own R m result J Φ (forget bs Γ) k) : Holds own R m result J Φ Γ k := by
  cases own with
  | none => exact forgetLoans soft bs tail
  | some x => exact fun stack cont rt sc _ G here only =>
      forgetAt soft bs stack here fun δ next => tail stack cont rt sc δ G next only

/-- `Δ` is `Γ` where some loans have ended. -/
def Eased (tier : Bool) (Γ Δ : Context) : Prop := (tier = true ∧ ∃ bs, Δ = forget bs Γ) ∨ Δ = Γ

theorem Eased.holds {own : Option FVarId} (ok : Eased tier Γ Δ) (tail : Holds own R m result J Φ Δ k) :
    Holds own R m result J Φ Γ k := by
  rcases ok with ⟨soft,bs,rfl⟩ | rfl
  · exact tail.forget soft bs
  · exact tail

def ease (tier : Bool) (bs : List Bool) (Γ : Context) : {Δ // Eased tier Γ Δ} :=
  if ok : tier = true ∧ bs.any id then ⟨_,.inl ⟨ok.1,bs,rfl⟩⟩ else ⟨Γ,.inr rfl⟩

/-- The loans that have no reason after a step end before it. -/
def anchorless (Φ : Facts) (Δ : Context) : List Bool :=
  if Δ.any (·.role.lends) then List.zipWith (fun b r => b.role.lends && !r.role.lends) Δ (refresh Φ Δ) else []

def easeFor (tier : Bool) (Φ : Facts) (Γ : Context) (step : Context → Option Context) : {Δ // Eased tier Γ Δ} :=
  match step Γ with
  | some Δ => ease tier (anchorless Φ Δ) Γ
  | none => ⟨Γ,.inr rfl⟩

/-- The rule for an exclusive object also applies when a name holds it with open fields. -/
def exclusive (own : Option FVarId) (Γ : Context) (x : FVarId) : Except String (Cert
    (∀ {a tier clo lax m result J Φ k} {R : Assumptions a tier clo lax}, Excl R m result Γ x k J Φ →
      Holds own R m result J Φ Γ k)) :=
  if same : own = some x then .ok ⟨fun tail => by subst same; exact tail⟩
  else match role : roleOf x Γ with
    | some (_,.hollow (_ :: _)) => .ok ⟨fun tail => .of (Body.ofOpen role tail)⟩
    | _ => .error "update of a shared object"

/-- Does the straight code release `u`? -/
def releases (u : FVarId) : Code → Bool
  | .let _ k => releases u k
  | .dec (fvarId := y) (k := k) .. => y == u || releases u k
  | .inc (fvarId := y) (k := k) .. => y != u && releases u k
  | _ => false

/-- Does the start of the code free `x` without its fields? -/
def frees (x : FVarId) : Code → Bool
  | .let _ k | .inc (k := k) .. | .dec (k := k) .. => frees x k
  | .del y _ => y == x
  | _ => false

/-- Does the start of the code store into field `j` of `x`, with no new read of the field before? -/
def stores (x : FVarId) (j : Nat) : Code → Bool
  | .let d k => match d.value with
    | .oproj i y => !(y == x && i == j) && stores x j k
    | _ => stores x j k
  | .inc (k := k) .. | .dec (k := k) .. | .uset (k := k) .. | .sset (k := k) .. | .setTag (k := k) .. => stores x j k
  | .oset y i _ k => y == x && i == j || stores x j k
  | _ => false

/-- The code after a read takes field `j` out of `x`: it releases the field, frees the object, or stores another value. -/
def takes (u x : FVarId) (j : Nat) (k : Code) : Bool := releases u k || frees x k || stores x j k

/-- The names that the first instruction uses as operands. A name whose owner is exclusive stays aside until then. -/
def operands (Γ : Context) : Code → List FVarId
  | .let d k => match d.value with
    | .oproj j x => if releases d.fvarId k || stores x j k then [] else [x]
    | .uproj _ x | .sproj _ _ x | .unbox x | .box _ x => [x]
    | .fap _ xs | .pap _ xs | .ctor _ xs => names xs
    | .fvar x xs => x :: names xs
    | _ => []
  | .cases cs => [cs.discr]
  | .return x | .inc (fvarId := x) .. | .dec (fvarId := x) .. => [x]
  | .oset (y := .fvar y) .. => [y]
  | .jmp _ xs => match xs.toList with
    | [_] => []
    | [_,.fvar c] => if (roleOf c Γ).any fun (_,r) => match r with | .flag _ => true | _ => false then [] else names xs
    | _ => names xs
  | _ => []
where names (xs : Array Arg) : List FVarId := xs.toList.filterMap fun | .fvar x => some x | _ => none

mutual
/-- Does the code write to `x`, or hand it to a join? -/
def writes (x : FVarId) : Code → Bool
  | .let _ k | .inc (k := k) .. | .dec (k := k) .. => writes x k
  | .uset (fvarId := y) (k := k) .. | .sset (fvarId := y) (k := k) .. | .setTag (fvarId := y) (k := k) .. |
    .oset (fvarId := y) (k := k) .. | .del (fvarId := y) (k := k) .. => y == x || writes x k
  | .jp d k => writes x d.value || writes x k
  | .jmp _ xs => xs.any fun | .fvar y => y == x | _ => false
  | .cases cs => armsWrite x cs.alts.toList
  | _ => false
termination_by k => sizeOf k
decreasing_by
  all_goals simp_all <;> try omega
  all_goals first
    | cases d; simp_all [Fir.LeanIR.CoreBodies.funDecl_value_mk] <;> omega
    | rcases cs with ⟨_,_,_,⟨alts⟩⟩; simp_all [Fir.LeanIR.CoreBodies.cases_alts_mk]; omega

def armsWrite (x : FVarId) : List (LCNF.Alt .impure) → Bool
  | [] => false
  | alt :: rest => writes x alt.getCode || armsWrite x rest
termination_by xs => sizeOf xs
decreasing_by all_goals first
  | omega
  | (have := Fir.LeanIR.CoreBodies.alt_getCode_size alt; simp; omega)
end

/-- Does the first instruction itself keep `x` exclusive? -/
def staysExclusive (x : FVarId) : Code → Bool
  | .uset y .. | .sset y .. => y == x
  | .cases _ => true
  | .jmp _ xs => xs.size == 1
  | .let d k => match d.value with
    | .oproj j y => y == x && takes d.fvarId x j k
    | _ => false
  | _ => false

/-- What may change before an instruction: an exclusive object is set aside, or it becomes an operand again. -/
abbrev Prepared (tier : Bool) (own : Option FVarId) (Φ : Facts) (Γ : Context) :=
  {p : Option FVarId × Context // ∀ {a clo lax m result J k} {R : Assumptions a tier clo lax},
    Holds p.1 R m result J Φ p.2 k → Holds own R m result J Φ Γ k}

theorem restoreOne {t : ImpureType} (soft : tier = true) (xr : roleOf x Γ = some (t,.hollow [reserved]))
    (tail : Excl R m result (setRole x (.own 0) Γ) x k J Φ) : Body R m result Γ k J Φ := by
  refine Body.ofOpen xr (Excl.unreserve soft xr (by simp) ?_)
  rw [show hollowOf ([reserved].filter (· != reserved)) = .own 0 by simp [hollowOf]]
  exact tail

def restore (soft : tier = true) (Φ : Facts) (xs : List FVarId) (own : Option FVarId) (Γ : Context) : Prepared tier own Φ Γ :=
  match xs with
  | [] => ⟨(own,Γ),id⟩
  | x :: xs =>
    match xr : roleOf x Γ with
    | some (_,.hollow [j]) =>
      if at_ : j = reserved then
        let ⟨p,ok⟩ := restore soft Φ xs (some x) (setRole x (.own 0) Γ)
        ⟨p,fun tail => .of (restoreOne soft (at_ ▸ xr) (ok tail))⟩
      else restore soft Φ xs own Γ
    | _ => restore soft Φ xs own Γ

/-- Set the exclusive object aside when the code writes to it only later. -/
def setAside (soft : tier = true) (own : Option FVarId) (Φ : Facts) (Γ : Context) (k : Code) : Option (Prepared tier own Φ Γ) :=
  match own with
  | some x =>
    match xr : roleOf x Γ with
    | some (_,.own 0) =>
      if staysExclusive x k || (operands Γ k).contains x then none else
      if ok : isBuilt Φ x = true ∧ writes x k = true ∧ steady Φ (setRole x (.hollow [reserved]) Γ) = true then
        some ⟨(none,setRole x (.hollow [reserved]) Γ),fun tail => Excl.reserve soft xr ok.1 ok.2.2 tail⟩
      else none
    | _ => none
  | none => none

def prepare (tier : Bool) (own : Option FVarId) (Φ : Facts) (Γ : Context) (k : Code) : Prepared tier own Φ Γ :=
  if soft : tier = true then
    let ⟨(own,Γ),first⟩ := (setAside soft own Φ Γ k).getD ⟨(own,Γ),id⟩
    if Γ.any (·.role == .hollow [reserved]) then
      let ⟨p,ok⟩ := restore soft Φ (operands Γ k) own Γ
      ⟨p,fun tail => first (ok tail)⟩
    else ⟨(own,Γ),first⟩
  else ⟨(own,Γ),id⟩

/-- A name with a share of field `j` of the object that `x` holds open. -/
def filler (Φ : Facts) (x : FVarId) (j : Nat) (Γ : Context) : Option (FVarId × FVarId) :=
  Φ.findSome? fun f => match f.origin with
    | .slot z i => if i == j && sameName Φ x z && (match roleOf f.name Γ with | some (_,.own _) => true | _ => false)
      then some (f.name,z) else none
    | _ => none

/-- Lean omits the store of a field into the object that it came from. Close these fields. -/
def closeNames {a : WordSize} {tier : Bool} (soft : tier = true) (Φ : Facts) (x : FVarId) :
    (js : List Nat) → (Γ : Context) → Except String {Δ // ∀ {clo lax m result J k} {R : Assumptions a tier clo lax},
      Excl R m result Δ x k J Φ → Excl R m result Γ x k J Φ}
  | [], Γ => .ok ⟨Γ,id⟩
  | j :: rest, Γ => do
    if j = reserved then
      match xr : roleOf x Γ with
      | some (_,.hollow js) =>
        let mem ← require (js.contains reserved) "field closed twice"
        let ⟨Δ,more⟩ ← closeNames soft Φ x rest (setRole x (hollowOf (js.filter (· != reserved))) Γ)
        return ⟨Δ,fun tail => Excl.unreserve soft xr mem.down (more tail)⟩
      | _ => throw "open field"
    else
    let ⟨(y,z),_⟩ ← get (filler Φ x j Γ) "open field"
    match xr : roleOf x Γ, yr : roleOf y Γ with
    | some (t,.hollow js), some (_,.own n) =>
      let mem ← require (js.contains j) "field closed twice"
      let known ← require ((⟨y,.slot z j⟩ : Fact) ∈ Φ) "unknown field"
      let same ← require (sameName Φ x z) "field of another object"
      let still ← require (roleOf x (setRole y (lessOwn n) Γ) = some (t,.hollow js)) "object stored in itself"
      let ⟨Δ,more⟩ ← closeNames soft Φ x rest
        (setRole x (hollowOf (js.filter (· != j))) (setRole y (lessOwn n) Γ))
      return ⟨Δ,fun tail => closeName soft xr mem.down yr known.down same.down still.down (more tail)⟩
    | _, _ => throw "open field"

/-- The fields with a name whose share the fast arm of a reset takes from the object. -/
def named (Φ : Facts) (x : FVarId) (skip : List Nat) (Γ : Context) : List (FVarId × Nat) :=
  (Φ.foldl (fun (ys,seen) f => match f.origin with
    | .slot z j =>
      if z == x && !seen.contains j && (match roleOf f.name Γ with | some (_,.loan _) => true | _ => false)
      then ((f.name,j) :: ys,j :: seen) else (ys,seen)
    | _ => (ys,seen)) (([] : List (FVarId × Nat)),skip)).1

/-- The fields that the start of the code takes out of `x`. -/
def taken (x : FVarId) : Code → List Nat
  | .let d k => match d.value with
    | .oproj j y => if y == x then j :: taken x k else taken x k
    | _ => taken x k
  | .dec (k := k) .. | .inc (k := k) .. => taken x k
  | _ => []

/-- A body that starts with a store of a scalar into `x`. -/
def startsStore (x : FVarId) : Code → Bool
  | .uset y .. | .sset y .. => y == x
  | _ => false

/-- A value without a heap object needs no owner. -/
theorem Body.immediate {t : ImpureType} {r : Role} (xr : roleOf x Γ = some (t,r)) (plain : Check.mayHeap t = false)
    (tail : Body R m result Γ k J (⟨x,.frame⟩ :: Φ)) : Body R m result Γ k J Φ := by
  intro base fr σ F hold stack cont rt sc γ G here
  obtain ⟨v,_,look,ty,_⟩ := here.model.focus xr
  refine tail stack cont rt sc γ G {here with facts := fun f mem => ?_}
  rcases List.mem_cons.mp mem with rfl | mem
  · refine ⟨v,here.names ▸ look,fun i pt => ?_⟩
    have := ty.noLoc plain
    simp [pointsTo,this] at pt
  · exact here.facts f mem

/-- The facts for the arguments that a join borrows and that are no heap objects. -/
def immediates (tier : Bool) (Γ : Context) (Φ : Facts) : List (Arg × Param) →
    {Ψ : Facts // ∀ {clo lax m result J k} {R : Assumptions a tier clo lax}, Body R m result Γ k J Ψ → Body R m result Γ k J Φ}
  | [] => ⟨Φ,id⟩
  | (.fvar x,p) :: rest =>
    let ⟨Ψ,ok⟩ := immediates tier Γ Φ rest
    if p.borrow then
      match xr : roleOf x Γ with
      | some (t,_) => if plain : Check.mayHeap t = false then ⟨⟨x,.frame⟩ :: Ψ,fun tail => ok (Body.immediate xr plain tail)⟩ else ⟨Ψ,ok⟩
      | none => ⟨Ψ,ok⟩
    else ⟨Ψ,ok⟩
  | _ :: rest => immediates tier Γ Φ rest

/-! ### Names that a join still uses -/

/-- Lists, so that the kernel can evaluate the check. They hold only names that are in scope at the join. -/
abbrev Names := List FVarId

def Names.insert (acc scope : Names) (x : FVarId) : Names :=
  if !scope.contains x || acc.contains x then acc else x :: acc

def argNames (scope acc : Names) (xs : List Arg) : Names := xs.foldl (init := acc) fun acc x =>
  match x with | .fvar y => acc.insert scope y | _ => acc

def valueNames (scope acc : Names) : LCNF.LetValue .impure → Names
  | .oproj _ x | .uproj _ x | .sproj _ _ x | .unbox x | .box _ x | .isShared x => acc.insert scope x
  | .fap _ xs | .pap _ xs | .ctor _ xs => argNames scope acc xs.toList
  | .fvar x xs => argNames scope (acc.insert scope x) xs.toList
  | _ => acc

mutual
/-- The names that the code reads, also through the joins that it reaches. -/
def codeNames (live : FVarId → Names) (scope acc : Names) : Code → Names
  | .let d k => codeNames live scope (valueNames scope acc d.value) k
  | .jp d k => codeNames live scope (codeNames live scope acc d.value) k
  | .jmp j xs => (live j).foldl (·.insert scope ·) (argNames scope acc xs.toList)
  | .cases cs => armNames live scope (acc.insert scope cs.discr) cs.alts.toList
  | .return x => acc.insert scope x
  | .unreach _ => acc
  | .inc (fvarId := x) (k := k) .. | .dec (fvarId := x) (k := k) .. | .setTag (fvarId := x) (k := k) .. |
    .del (fvarId := x) (k := k) .. => codeNames live scope (acc.insert scope x) k
  | .oset (fvarId := x) (y := y) (k := k) .. => codeNames live scope (argNames scope (acc.insert scope x) [y]) k
  | .uset (fvarId := x) (y := y) (k := k) .. | .sset (fvarId := x) (y := y) (k := k) .. =>
    codeNames live scope ((acc.insert scope x).insert scope y) k
termination_by k => sizeOf k
decreasing_by
  all_goals simp_all <;> try omega
  all_goals first
    | cases d; simp_all [Fir.LeanIR.CoreBodies.funDecl_value_mk] <;> omega
    | rcases cs with ⟨_,_,_,⟨alts⟩⟩; simp_all [Fir.LeanIR.CoreBodies.cases_alts_mk]; omega

def armNames (live : FVarId → Names) (scope acc : Names) : List (LCNF.Alt .impure) → Names
  | [] => acc
  | alt :: rest => armNames live scope (codeNames live scope acc alt.getCode) rest
termination_by xs => sizeOf xs
decreasing_by all_goals first
  | omega
  | (have := Fir.LeanIR.CoreBodies.alt_getCode_size alt; simp; omega)
end

/-- The names that a join needs: those that it uses, and the parents of its loans. -/
def needed (names : Names) (Φ : Facts) : Names :=
  let pass := fun names => Φ.foldl (init := names) fun acc f =>
    if acc.contains f.name then f.origin.needs.foldl (fun acc x => if acc.contains x then acc else x :: acc) acc else acc
  pass (pass (pass names))

/-- What a join keeps: the bindings to put into normal form before the jump, and the facts. `Θ` is the context of the
join, `n` the number of captured bindings. -/
def tidy (names : Names) (n : Nat) (Θ : Context) (Ψ : Facts) : List Bool × Facts :=
  let keep := needed names Ψ
  let Ψ := Ψ.filter fun f => keep.contains f.name && f.origin != .alias f.name
  let fades := (refresh Ψ Θ).map (·.role.lends)
  let mask := List.zipWith (fun b stays => if b.role.lends then !stays || !keep.contains b.name else !keep.contains b.name)
    Θ fades
  (mask.drop (Θ.length - n),Ψ)

def tidyJump (tier : Bool) (names : Names) (n : Nat) (Θ : Context) (Ψ : Facts) (Γ : Context) :
    {Δ // Eased tier Γ Δ} × {Ψ' : Facts // ∀ f ∈ Ψ', f ∈ Ψ} :=
  if tier && Γ.any (fun b => b.role != .own 0) || !Ψ.isEmpty then
    let (mask,keep) := tidy names n Θ Ψ
    (ease tier (List.replicate (Γ.length - n) false ++ mask) Γ,⟨Ψ.filter keep.contains,fun _ mem => (List.mem_filter.mp mem).1⟩)
  else (⟨Γ,.inr rfl⟩,⟨Ψ,fun _ h => h⟩)

/-- The first argument of a jump out of a reset. -/
def tokenOf (Γ : Context) (x : Arg) : Except String {p : ImpureType × Role × Context // Token Γ x p.1 p.2.1 p.2.2} :=
  match x with
  | .erased => .ok ⟨(_,_,_),.none⟩
  | .fvar x =>
    match role : roleOf x Γ with
    | some (_,.hollow _) => .ok ⟨(_,_,_),.hollow role⟩
    | _ => do
      let ⟨(t,Δ),use⟩ ← get (access .spend x Γ) "token without ownership"
      let ref ← require t.isObjectField "token representation"
      return ⟨(t,.own 0,Δ),.move use ref.down⟩
  | _ => .error "reset token"

/-- The open fields of an object that can lose one more. -/
def openSlots : Role → Option (List Nat)
  | .own 0 => some []
  | .hollow js => some js
  | _ => none

theorem openSlots_opens {r : Role} {js : List Nat} (ok : openSlots r = some js) (i j : Nat) :
    (i :: js).contains j = (r.opens j || j == i) := by
  rcases r with _ | (_|n) | (_|n) | is | f <;> cases ok <;> by_cases e : j = i <;> simp [Role.opens,e]
end

/-- A body is checked against the declarations it may call. -/
def Checked (tier : Bool) [mode : Mode] (a : WordSize) (m : Module) (names : List Name) (result : ImpureType)
    (J : Sites) (own : Option FVarId) (Φ : Facts) (Γ : Context) (k : Code) : Prop :=
  ∀ R : Assumptions a tier mode.closures mode.lax,
    CallRules R m names mode.applications → Holds own R m result J Φ Γ k

abbrev Key := Option FVarId × Facts × Context

/-- Each lexical join owns a table of previously certified entry contexts.
The dependent index fixes the code, enclosing scope and declaration set.
Only the context and the facts remain to compare at runtime. -/
def Cache (tier : Bool) [mode : Mode] (a : WordSize) (m : Module) (names : List Name)
    (result : ImpureType) : Sites → Type
  | [] => Unit
  | (f,_) :: J =>
    List {key : Key // Checked tier a m names result J key.1 key.2.1 key.2.2 f.value} × Cache tier a m names result J

abbrev Memo (σ : Type) (P : Prop) := StateT σ (Except String) (Cert P)

/-- The first check decides. Only when it fails is the second one tried, and
when both fail the first error is reported. -/
private def orElse (first second : Memo σ P) : Memo σ P := fun s =>
  match first s with
  | .ok done => .ok done
  | .error why =>
    match second s with
    | .ok done => .ok done
    | .error _ => .error why

private def scopedJoin {P : Prop} {α σ : Type} (run : Memo (List α × σ) P) : Memo σ P := fun s => do
  let (pr,_,s') ← run ([],s)
  return (pr,s')

def Filling (tier : Bool) [mode : Mode] (a : WordSize) (m : Module) (names : List Name) (result : ImpureType)
    (J : Sites) (Φ : Facts) (Γ : Context) (x : FVarId) (l : ConstructorLayout) (k : Code) : Prop :=
  ∀ R : Assumptions a tier mode.closures mode.lax,
    CallRules R m names mode.applications → Initializing R m result J Γ x l k Φ

/-- The writes that complete a new object. Its layout is known. -/
def checkPrefix {σ : Type} (tier : Bool) [mode : Mode] (a : WordSize) (m : Module) (names : List Name) (result : ImpureType)
    (J : Sites) (Φ : Facts) (Γ : Context) (x : FVarId) (l : ConstructorLayout) (k : Code)
    (finish : ∀ b, sizeOf b ≤ sizeOf k → Memo σ (Checked tier a m names result J (some x) (⟨x,.built x l.numObjs⟩ :: Φ) Γ b)) :
    Memo σ (Filling tier a m names result J Φ Γ x l k) := do
  match k with
  | .uset z i y rest =>
    let soft ← require (tier = true) "destructive update"
    let same ← require (z = x) "unproved receiver"
    let ⟨(t,Δ),use⟩ ← get (access .read y Γ) "word after move"
    let ty ← require (t = .scalar .usize) "word representation"
    let fits ← require (l.numObjs ≤ i ∧ i < l.numObjs + l.numUSizes) "word slot"
    let tail ← checkPrefix tier a m names result J Φ Γ x l rest (fun b h => finish b (by simp; omega))
    return ⟨fun R calls => by
      rw [same.down]
      exact fill soft.down (.inl ⟨_,_,_,rfl⟩) (fillWord (ty.down ▸ use) fits.down) (tail.down R calls)⟩
  | .sset z i off y e rest =>
    let soft ← require (tier = true) "destructive update"
    let same ← require (z = x) "unproved receiver"
    let ⟨(t,Δ),use⟩ ← get (access .read y Γ) "scalar after move"
    match ht : t with
    | .scalar st =>
      let ty ← require (ImpureType.ofExpr? e = some (.scalar st)) "scalar representation"
      let fits ← require (st ≠ .usize ∧ i = l.numObjs + l.numUSizes ∧
        off + st.byteWidth a ≤ l.scalarBytes) "scalar slot"
      let tail ← checkPrefix tier a m names result J Φ Γ x l rest (fun b h => finish b (by simp; omega))
      return ⟨fun R calls => by
        rw [same.down]
        exact fill soft.down (.inr (.inl ⟨_,_,_,_,_,rfl⟩))
          (fillScalar use ty.down fits.down) (tail.down R calls)⟩
    | _ => throw "scalar type"
  | .setTag z n rest =>
    let soft ← require (tier = true) "destructive update"
    let same ← require (z = x) "unproved receiver"
    let valid ← require (n ≤ ObjectLayoutLimits.leanC.maxHeapCtorTag) "tag bound"
    let tail ← checkPrefix tier a m names result J Φ Γ x l rest (fun b h => finish b (by simp; omega))
    return ⟨fun R calls => by
      rw [same.down]
      exact fill soft.down (.inr (.inr ⟨_,_,rfl⟩)) (fillTag valid.down) (tail.down R calls)⟩
  | b =>
    let tail ← finish b (Nat.le_refl _)
    return ⟨fun R calls => Excl.freshBuilt (tail.down R calls)⟩

/-- The rule `atom` for an erased value whose binding is declared at type
`tagged`. The context keeps the type `erased`, which says more. -/
private theorem erasedAtTagged {a : WordSize} {m : Module} {tier clo lax : Bool}
    {R : Assumptions a tier clo lax} {result : ImpureType} {Γ : Context} {k : Code} {J : Sites} {Φ : Facts}
    {d : LCNF.LetDecl .impure} (ty : ImpureType.ofExpr? d.type = some .tagged)
    (rhs : d.value = .erased) (tail : Body R m result (bind Γ d .erased) k J (prune Φ d.fvarId)) :
    Body R m result Γ (.let d k) J Φ := by
  intro base fr σ F hold stack cont rt sc γ G here
  obtain ⟨g,v,rule,effect,val⟩ := erased_ok (a := a) (m := m) (Γ := Γ) rhs rt.heap sc γ σ here.model here.names
  have ck : HasType v .tagged := by
    cases val.erased_eq (.inl rfl); rfl
  apply ready
  refine ⟨keptProducer_of_leaf rule ty ck,?_⟩
  intro pre p
  obtain ⟨back,framed⟩ := here.still stack pre.heap
  refine ⟨cut ((⟨d.fvarId,v,.own 0⟩ :: γ) ++ σ),framedStep rfl (.leaf rule ty ck effect
    (stack.bindTo _ _ here.names effect.grow back) (stack.bound _ _ _))
    (stack.fresh framed (effect.away fun _ _ => pre.heap.permissions.inside pre.heap.maintained)),?_⟩
  · intro o _ next e
    have run := code_step e
    rw [rule.run ty ck] at run
    cases run; exact tail stack cont _ _ _ G (here.bind d.fvarId val (here.kept.grow effect.grow))

/-- The closure rules for a certificate whose flag is a variable. -/
private theorem papOn {a : WordSize} {m : Module} {tier clo lax : Bool} {R : Assumptions a tier clo lax}
    {result u : ImpureType} {Γ Δ : Context} {k : Code} {J : Sites} {f : Name} {Φ : Facts}
    {d : LCNF.LetDecl .impure} {args : Array Arg} {decl : Decl} (on : clo = true)
    (rhs : d.value = .pap f args) (ty : ImpureType.ofExpr? d.type = some u)
    (fit : fits .object u)
    (found : m.program.findDecl? f = some decl) (abi : boxedABI decl = true)
    (flag : (m.metaOf f).boxedABI = true) (under : args.size < decl.params.size)
    {loose : Bool} (allowed : loose = true → lax = true ∧ tier = true ∧ ∃ k, decl.value = .code k)
    (argsOk : arguments Γ (signatureFor loose tier (decl.params.toList.take args.size))
      args.toList = some Δ) (firm : steady Φ Δ)
    (tail : Body R m result (bind Δ d .object) k J (prune Φ d.fvarId)) : Body R m result Γ (.let d k) J Φ := by
  subst on
  exact papWith loose rhs ty fit found abi flag under
    (fun on => ⟨(allowed on).1,(allowed on).2.1⟩) argsOk firm tail

private theorem applyOn {a : WordSize} {m : Module} {tier clo lax : Bool} {R : Assumptions a tier clo lax}
    {result t u : ImpureType} {Γ Γ' Δ : Context} {k : Code} {J : Sites} {x : FVarId} {Φ : Facts}
    {d : LCNF.LetDecl .impure} {args : Array Arg} (on : clo = true)
    (rhs : d.value = .fvar x args) (ty : ImpureType.ofExpr? d.type = some u)
    (ne : args.isEmpty = false)
    (fn : access .spend x Γ = some (t,Γ'))
    (argsOk : arguments Γ' (fields args.toList) args.toList = some Δ) (firm : steady Φ Δ)
    (fit : edgeFits tier .tobject u)
    (call : ∀ b s c, Applied m R b s c → R b s c)
    (tail : Body R m result (bind Δ d (boundType .tobject u)) k J (prune (survive Δ Φ) d.fvarId)) :
    Body R m result Γ (.let d k) J Φ := by
  subst on
  exact applyVar rhs ty ne fn argsOk firm fit call tail

private theorem erasedTagged {a : WordSize} {m : Module} {Γ : Context}
    {d : LCNF.LetDecl .impure} (rhs : d.value = .erased) : Atomic a m Γ d .tagged := by
  intro base h sc γ σ _ _
  rw [rhs]; exact ⟨_,_,.erased,.immediate rfl,rfl⟩

/-- No local of type `object` stands at an erased or void parameter. Such a
value is always a heap reference, so that call would never continue. -/
def wordsAtErased (Γ : Context) (ps : List Param) (xs : List Arg) : Bool :=
  (ps.zip xs).all fun (p,x) =>
    !((ImpureType.ofExpr? p.type).any fun t => t == .erased || t == .void) ||
    match x with
    | .fvar y => (access .read y Γ).all fun (t,_) => t != .object
    | _ => true

/-- May the arguments at erased parameters be spent as object words? Only
when the argument types do not fit without that, and only for a callee with a
body: an import receives the values that the machine binds, which are then not
the ones that the caller holds. -/
def looseCall (tier lax : Bool) (Γ : Context) (d : Decl) (ps : List Param) (xs : List Arg) :
    {loose : Bool // loose = true → lax = true ∧ tier = true ∧ ∃ k, d.value = .code k} :=
  if on : lax = true ∧ tier = true then
    match d.value with
    | .code k =>
      if (arguments Γ (callSignature tier ps) xs).isNone && wordsAtErased Γ ps xs then
        ⟨true,fun _ => ⟨on.1,on.2,k,rfl⟩⟩
      else ⟨false,nofun⟩
    | .extern _ => ⟨false,nofun⟩
  else ⟨false,nofun⟩

/-- What the call rule asks of an import with a borrowed result. -/
structure Lending (m : Module) (f : Name) (d : Decl) (attr : ExternAttrData) (t : ImpureType) : Prop where
  found : m.program.findDecl? f = some d
  kind : d.value = .extern attr
  regular : (m.metaOf f).initClass = .regular
  nonempty : d.params.isEmpty = false
  result : ImpureType.ofExpr? d.type = some t
  unique : (d.params.toList.map (·.fvarId)).Nodup
  leaf : isPanicCore f attr = false
  value : (t == .erased || t == .void) = false
  mode : (m.metaOf f).resultMode = .borrowed

def checkLending (m : Module) (f : Name) :
    Except String {x : Decl × ExternAttrData × ImpureType // Lending m f x.1 x.2.1 x.2.2} := do
  let ⟨d,found⟩ ← get (m.program.findDecl? f) "unknown callee"
  let ⟨t,result⟩ ← get (ImpureType.ofExpr? d.type) "callee type"
  match kind : d.value with
  | .code _ => throw "borrowed result of a function"
  | .extern attr =>
    let regular ← require ((m.metaOf f).initClass = .regular) "initializer"
    let nonempty ← require (d.params.isEmpty = false) "nullary import"
    let unique ← require (d.params.toList.map (·.fvarId)).Nodup "duplicate parameter"
    let leaf ← require (isPanicCore f attr = false) "panicCore"
    let value ← require ((t == .erased || t == .void) = false) "void import"
    let mode ← require ((m.metaOf f).resultMode = .borrowed) "owned import result"
    return ⟨(d,attr,t),⟨found,kind,regular.down,nonempty.down,result,unique.down,leaf.down,
      value.down,mode.down⟩⟩

private def checkLet {σ : Type} (tier : Bool) [mode : Mode] (a : WordSize) (m : Module) (names : List Name) (result : ImpureType)
    (J : Sites) (own : Option FVarId) (Φ : Facts) (Γ : Context) (d : LCNF.LetDecl .impure) (k : Code)
    (after : ∀ own Φ Δ rest, sizeOf rest ≤ sizeOf k → Memo σ (Checked tier a m names result J own Φ Δ rest)) :
    Memo σ (Checked tier a m names result J own Φ Γ (.let d k)) := do
  let next := fun Φ Δ => after none (prune Φ d.fvarId) Δ k (Nat.le_refl _)
  let ⟨u,ty⟩ ← get (ImpureType.ofExpr? d.type) "let type"
  let leaf := fun t (rule : Atomic a m Γ d t) => do
    let fit ← require (fits t u) "let representation"
    let tail ← next Φ (bind Γ d t)
    pure (Cert.mk fun R calls => .of (atom ty fit.down rule (tail.down R calls)))
  let scalarView := fun x (view : ScalarRead d x)
      (area : Option (Cert ((∃ i, d.value = .uproj i x) ∨ (∃ i off, d.value = .sproj i off x)))) => do
    let soft ← require (tier = true) "scalar read"
    let ⟨(_, _),use⟩ ← get (access .read x Γ) "read after move"
    match ht : u with
    | .scalar st =>
      if new : x ≠ d.fvarId ∧ isBuilt Φ x = false ∧ (roleOf x Γ).any (·.2.shares == 1) then
        if let some area := area then
          let tail ← after none (⟨x,.built x none⟩ :: prune Φ d.fvarId) (bind Γ d (.scalar st)) k (Nat.le_refl _)
          return Cert.mk fun R calls => .of (scalarBuilt soft.down area.down (ht ▸ ty) new.1 use (tail.down R calls))
      let tail ← next Φ (bind Γ d (.scalar st))
      return Cert.mk fun R calls => .of (scalar soft.down view (ht ▸ ty) use (tail.down R calls))
    | _ => throw "scalar result"
  match rhs : d.value with
  | .lit l => leaf (literalType a l) (literal_ok rhs)
  | .erased =>
    if wide : mode.wide = true ∧ u = .tagged then
      orElse (do
        let tail ← next Φ (bind Γ d .erased)
        pure (Cert.mk fun R calls => .of (erasedAtTagged (wide.2 ▸ ty) rhs (tail.down R calls))))
        (leaf .tagged (erasedTagged rhs))
    else leaf .erased (erased_ok rhs)
  | .ctor info args =>
    let layout ← require (layoutFits a .leanC info) "constructor layout"
    let size ← require (args.size = info.size) "constructor size"
    if ref : info.isRef then
      let obj ← require (ImpureType.ofExpr? d.type = some .object) "constructor type"
      let ⟨Γ,eased⟩ := easeFor tier Φ Γ fun Γ => arguments Γ (fields args.toList) args.toList
      let ⟨Δ,ev⟩ ← get (arguments Γ (fields args.toList) args.toList) "constructor arguments"
      let firm ← require (steady Φ Δ) "loan across a constructor"
      let tail ← checkPrefix tier a m names result J (prune Φ d.fvarId) (bind Δ d .object) d.fvarId
        ⟨info.size,info.usize,info.ssize⟩ k (after _ _ _)
      return ⟨fun R calls => eased.holds (.of
        (constructor_ok obj.down rhs ref layout.down size.down ev firm.down (tail.down R calls)))⟩
    else
      leaf .tagged (enum_ok rhs (Bool.eq_false_iff.mpr ref) layout.down size.down)
  | .box e x =>
    let ⟨(v,_Δ),ev⟩ ← get (access .read x Γ) "box operand"
    match v with
    | .scalar st =>
      let repr ← require (ImpureType.ofExpr? e = some (.scalar st)) "box representation"
      leaf (boxType a st) (box_ok rhs repr.down ev)
    | _ => throw "box type"
  | .fap f args =>
    if (m.metaOf f).resultMode == .borrowed then
      let soft ← require (tier = true) "borrowed import result"
      let ⟨(d',_,t),ok⟩ ← checkLending m f
      let same ← require (t = u) "import result"
      let ⟨Γ,eased⟩ := easeFor tier Φ Γ some
      let pass ← require (arguments Γ (callSignature tier d'.params.toList) args.toList = some Γ) "owned argument of a lending import"
      let kept ← require (held Γ d'.params.toList args.toList) "loan across move"
      let firm ← require (steady Φ Γ) "loan across a call"
      let tail ← after none (lentFrom f args d.fvarId ++ prune (survive Γ Φ) d.fvarId) (⟨d.fvarId,t,.loan⟩ :: Γ) k (Nat.le_refl _)
      return ⟨fun R calls => eased.holds (.of (lend soft.down rhs (same.down ▸ ty) ok.found ok.kind ok.regular ok.nonempty
        ok.result ok.unique ok.leaf ok.value ok.mode pass.down kept.down firm.down (tail.down R calls)))⟩
    else
    let ⟨d',found⟩ ← get (m.program.findDecl? f) "unknown callee"
    let ⟨t,repr⟩ ← get (ImpureType.ofExpr? d'.type) "callee type"
    let listed ← require (f ∈ names) "unchecked callee"
    if empty : d'.params.isEmpty then
      let soft ← require (tier = true) "nullary call"
      let zero ← require (args.isEmpty = true) "constant arguments"
      let valid ← require (u ≠ .erased ∧ u ≠ .void) "constant representation"
      let extra := match k with
        | .inc y (n+1) _ true _ => if y == d.fvarId then n else 0
        | _ => 0
      have nil : args = #[] := by simpa [Array.isEmpty] using zero.down
      let shares := fun (n : Nat) => do
        let tail ← next (survive Γ Φ) (⟨d.fvarId,u,.own n⟩::Γ)
        return Cert.mk fun R calls =>
          let callee := calls.1 f d' t ⟨listed.down,found,repr⟩
          .of (sendConstant soft.down (nil ▸ rhs) ty found
          (by simpa [Array.isEmpty] using empty) callee.1 (callee.2 empty) valid.down
          (tail.down R calls))
      shares (if mode.constants then plenty else extra)
    else
      let fit ← require (edgeFits tier t u) "call representation"
      let ps := d'.params.toList
      let ⟨Γ,eased⟩ := easeFor tier Φ Γ fun Γ =>
        arguments Γ (signatureFor (looseCall tier mode.lax Γ d' ps args.toList).1 tier ps) args.toList
      let ⟨loose,allowed⟩ := looseCall tier mode.lax Γ d' ps args.toList
      let ⟨Δ,ev⟩ ← get (arguments Γ (signatureFor loose tier ps) args.toList) "call arguments"
      let kept ← require (held Δ ps args.toList) "loan across move"
      let firm ← require (steady Φ Δ) "loan across a call"
      let tail ← next (survive Δ Φ) (bind Δ d (boundType t u))
      return ⟨fun R calls => eased.holds (.of (sendWith loose rhs ty found (calls.1 f d' t ⟨listed.down,found,repr⟩).1
        (Bool.eq_false_iff.mpr empty) fit.down allowed ev kept.down firm.down (tail.down R calls)))⟩
  | .oproj i x =>
    let soft ← require (tier = true) "object projection"
    let small ← require (u ≠ .erased ∧ u ≠ .void) "erased field"
    let open_ := if takes d.fvarId x i k then exclusive own Γ x else .error ""
    match open_ with
    | .ok lift =>
      -- the fast arm of a reset, or the code before a delete, takes the field out of the object
      let ⟨(t,r),xr⟩ ← get (roleOf x Γ) "unknown object"
      let new ← require (x ≠ d.fvarId) "shadowed object"
      let one ← require (r.shares = 1 ∧ r.lends = false ∧ r.opens i = false) "field taken twice"
      let ⟨is,slots⟩ ← get (openSlots r) "field of a shared object"
      let js := i :: is
      let step := fun (Γ : Context) => setRole d.fvarId (.own 0) (setRole x (.hollow js) (⟨d.fvarId,u,.moved⟩ :: Γ))
      let ⟨Γ',eased⟩ := easeFor tier (prune Φ d.fvarId) Γ fun Γ => some (step Γ |>.drop 1)
      let xr ← require (roleOf x Γ' = some (t,r)) "unknown object"
      let dr ← require (roleOf d.fvarId (setRole x (.hollow js) (⟨d.fvarId,u,.moved⟩ :: Γ')) = some (u,.moved)) "field name"
      let xr' ← require (roleOf x (step Γ') = some (t,.hollow js)) "field name"
      let firm ← require (steady (prune Φ d.fvarId) (step Γ')) "loan across a reset"
      let tail ← after none (prune Φ d.fvarId) (step Γ') k (Nat.le_refl _)
      return ⟨fun R calls => lift.down (eased.holds (own := some x) (openField soft.down rhs ty small.down new.down xr.down
        one.down.1 one.down.2.1 one.down.2.2 (openSlots_opens slots i)
        rfl dr.down xr'.down firm.down (tail.down R calls)))⟩
    | .error _ =>
      let ⟨(_, _),use⟩ ← get (access .read x Γ) "projection after move"
      let tail ← after none (slotFact d x i ++ prune Φ d.fvarId) (⟨d.fvarId,u,.loan⟩ :: Γ) k (Nat.le_refl _)
      return ⟨fun R calls => .of (project soft.down rhs ty small.down use (tail.down R calls))⟩
  | .uproj i x => scalarView x (.inl ⟨i,rhs⟩) (some ⟨.inl ⟨i,rhs⟩⟩)
  | .sproj i off x => scalarView x (.inr (.inl ⟨i,off,rhs⟩)) (some ⟨.inr ⟨i,off,rhs⟩⟩)
  | .unbox x => scalarView x (.inr (.inr rhs)) none
  | .pap f args =>
    let on ← require (mode.closures = true) "closure"
    let ⟨decl,found⟩ ← get (m.program.findDecl? f) "unknown closure target"
    let abi ← require (boxedABI decl = true) "closure target signature"
    let flag ← require ((m.metaOf f).boxedABI = true) "closure target flag"
    let under ← require (args.size < decl.params.size) "closure arity"
    let fit ← require (fits .object u) "closure representation"
    let ps := decl.params.toList.take args.size
    let ⟨Γ,eased⟩ := easeFor tier Φ Γ fun Γ =>
      arguments Γ (signatureFor (looseCall tier mode.lax Γ decl ps args.toList).1 tier ps) args.toList
    let ⟨loose,allowed⟩ := looseCall tier mode.lax Γ decl ps args.toList
    let ⟨Δ,ev⟩ ← get (arguments Γ (signatureFor loose tier ps)
      args.toList) "closure captures"
    let firm ← require (steady Φ Δ) "loan across a closure"
    let tail ← next Φ (bind Δ d .object)
    return ⟨fun R calls => eased.holds (.of
      (papOn on.down rhs ty fit.down found abi.down flag.down under.down allowed ev firm.down (tail.down R calls)))⟩
  | .fvar x args =>
    let on ← require (mode.closures = true) "closure"
    let licensed ← require (mode.applications = true) "closure application"
    let some ← require (args.isEmpty = false) "application without arguments"
    let ⟨Γ,eased⟩ := easeFor tier Φ Γ fun Γ => do arguments (← access .spend x Γ).2 (fields args.toList) args.toList
    let ⟨(t,Γ'),fn⟩ ← get (access .spend x Γ) "applied value without ownership"
    let _ ← require (Check.mayHeap t = true) "applied value is not a closure"
    let ⟨Δ,ev⟩ ← get (arguments Γ' (fields args.toList) args.toList) "application arguments"
    let firm ← require (steady Φ Δ) "loan across an application"
    let fit ← require (edgeFits tier .tobject u) "application representation"
    let tail ← next (survive Δ Φ) (bind Δ d (boundType .tobject u))
    return ⟨fun R calls => eased.holds (.of
      (applyOn on.down rhs ty some.down fn ev firm.down fit.down (calls.2 licensed.down) (tail.down R calls)))⟩
  | .isShared x =>
    let soft ← require (tier = true) "sharing guard"
    let valid ← require (u = .scalar .uint8) "sharing result"
    let guards : Bool := match k with
      | .cases cs => cs.discr == d.fvarId
      | _ => false
    -- a loan with a share of its own ends here, so that the arms can use the share
    let ⟨Γ,eased⟩ := ease tier (match roleOf x Γ with
      | some (_,.loan 1) => if guards then Γ.map (·.name == x) else []
      | _ => []) Γ
    let ⟨(_, _),use⟩ ← get (access .read x Γ) "sharing after move"
    let splits := guards && (roleOf x Γ).any (·.2 == .own 0)
    if splits then
      let new ← require (x ≠ d.fvarId) "shadowed object"
      let fast ← after (some x) (prune Φ d.fvarId) (⟨d.fvarId,.scalar .uint8,.flag true⟩ :: Γ) k (Nat.le_refl _)
      let slow ← after none (prune Φ d.fvarId) (⟨d.fvarId,.scalar .uint8,.flag false⟩ :: Γ) k (Nat.le_refl _)
      return ⟨fun R calls => eased.holds (.of
        (sharedSplit soft.down rhs (valid.down ▸ ty) new.down use (fast.down R calls) (slow.down R calls)))⟩
    let tail ← next Φ (bind Γ d (.scalar .uint8))
    return ⟨fun R calls => eased.holds (.of (shared soft.down rhs (valid.down ▸ ty) use (tail.down R calls)))⟩
  | .reset .. | .reuse .. => throw "unexpanded reset"

/-- A jump invokes the target with its residual captures. Newer tables
are saved and restored while checking an older lexical continuation. -/
def Plans (tier : Bool) [mode : Mode] (a : WordSize) (m : Module) (names : List Name) (result : ImpureType)
    (J : Sites) :=
  ∀ j d n L, site j J = some (d,n,L) → ∀ own Φ Γ, Memo (Cache tier a m names result J)
    (Checked tier a m names result L own Φ Γ d.value)

def noPlans [mode : Mode] : Plans tier a m names result [] :=
  fun _ _ _ _ ev => by contradiction

private def hit {P : Key → Prop} (key : Key) :
    List {Δ // P Δ} → Option (Cert (P key))
  | [] => none
  | ⟨Δ,checked⟩ :: rest =>
    if eq : key = Δ then some ⟨eq.symm ▸ checked⟩ else hit key rest

@[no_expose] def addPlan [mode : Mode] (rest : Plans tier a m names result J) (f : LCNF.FunDecl .impure) (len : Nat)
    (body : ∀ own Φ Γ, Memo (Cache tier a m names result J) (Checked tier a m names result J own Φ Γ f.value)) :
    Plans tier a m names result ((f,len)::J) := by
  intro j d n L ev own Φ Γ
  by_cases same : j = f.fvarId
  · simp [site,same] at ev
    obtain ⟨rfl,rfl,rfl⟩ := ev
    exact fun (table,s) => do
      if let some proof := hit (own,Φ,Γ) table then return (proof,table,s)
      let (proof,s') ← body own Φ Γ s
      return (proof,⟨(own,Φ,Γ),proof.down⟩ :: table,s')
  · exact fun (table,s) => do
      let (proof,s') ← rest j d n L (by simpa [site,same] using ev) own Φ Γ s
      return (proof,table,s')

private theorem asList {α : Type} (xs : Array α) : xs = xs.toList.toArray := Array.toArray_toList.symm

private theorem armSize {cs : LCNF.Cases .impure} {alt : LCNF.Alt .impure} (mem : alt ∈ cs.alts.toList) :
    sizeOf alt.getCode < sizeOf (LCNF.Code.cases cs) := by
  have sm := List.sizeOf_lt_of_mem mem
  have lt : sizeOf alt.getCode < sizeOf alt :=
    Fir.LeanIR.CoreBodies.alt_getCode_size alt
  rcases cs with ⟨_,_,_,⟨alts⟩⟩; simp_all [Fir.LeanIR.CoreBodies.cases_alts_mk] <;> omega

/-- A jump with the answer of `isShared` and the object, with its open fields. -/
private def checkToken (tier : Bool) [mode : Mode] (a : WordSize) (m : Module) (names : List Name) (result : ImpureType)
    (J : Sites) (plans : Plans tier a m names result J) (live : FVarId → Names) (own : Option FVarId)
    (Φ : Facts) (Γ : Context) (j : FVarId) (x : Arg) (c : FVarId) :
    Memo (Cache tier a m names result J) (Checked tier a m names result J own Φ Γ (.jmp j #[x,.fvar c])) := do
  let ⟨(d,n,L),ev⟩ ← get (site j J) "jump target"
  match ps : d.params.toList with
  | [tok,flag] =>
    let tokTy ← require (ImpureType.ofExpr? tok.type = some .tobject) "reset token"
    let flagTy ← require (ImpureType.ofExpr? flag.type = some (.scalar .uint8)) "reset flag"
    let ctx := fun (t : ImpureType) (r : Role) (fast : Bool) (Δ : Context) =>
      (⟨flag.fvarId,.scalar .uint8,.flag fast⟩ :: ⟨tok.fvarId,t,r⟩ :: Δ.drop (Δ.length - n) : Context)
    let facts := fun (Δ : Context) =>
      jumpFacts ((Δ.take (Δ.length - n)).map (·.name)) d.params.toList [x,.fvar c] Φ
    let ⟨(t,r,Δ),_⟩ ← tokenOf Γ x
    let (⟨Γ',eased⟩,⟨Ψ,sub⟩) := tidyJump tier (live j) n (ctx t r true Δ) (facts Δ) Γ
    let ⟨(t,r,Δ'),token⟩ ← tokenOf Γ' x
    match known : roleOf c Γ' with
    | some (_,.flag fast) =>
      let same ← require (facts Δ' = facts Δ) "jump facts"
      let drop ← require (spent (Δ'.take (Δ'.length - n))) "leaked jump locals"
      let proof ← plans j d n L ev none Ψ (ctx t r fast Δ')
      return ⟨fun R calls => eased.holds (.of (passToken ev (by rw [asList d.params,ps]) tokTy.down flagTy.down token known
        drop.down same.down.symm (Body.weaken sub (proof.down R calls))))⟩
    | _ => throw "reset flag"
  | _ => throw "reset parameters"

/-- A jump with an exclusive object to a join that writes to it. -/
private def checkReceiver (tier : Bool) [mode : Mode] (a : WordSize) (m : Module) (names : List Name) (result : ImpureType)
    (J : Sites) (plans : Plans tier a m names result J) (live : FVarId → Names)
    (Φ : Facts) (Γ : Context) (j x : FVarId) :
    Memo (Cache tier a m names result J) (Checked tier a m names result J (some x) Φ Γ (.jmp j #[.fvar x])) := do
  let ⟨(d,n,L),ev⟩ ← get (site j J) "jump target"
  match ps : d.params.toList with
  | [p] =>
    let ty ← require (ImpureType.ofExpr? p.type = some .object) "reuse parameter"
    let ctx := fun (Δ : Context) => (⟨p.fvarId,.object,.own 0⟩ :: Δ.drop (Δ.length - n) : Context)
    let facts := fun (Δ : Context) => jumpFacts ((Δ.take (Δ.length - n)).map (·.name)) d.params.toList [.fvar x] Φ
    let ⟨(_,Δ),_⟩ ← get (access .spend x Γ) "reuse without ownership"
    let (⟨Γ',eased⟩,⟨Ψ,sub⟩) := tidyJump tier (live j) n (ctx Δ) (facts Δ) Γ
    let ⟨(t,Δ'),use⟩ ← get (access .spend x Γ') "reuse without ownership"
    let obj ← require (t = .object) "reuse representation"
    let same ← require (facts Δ' = facts Δ) "jump facts"
    let drop ← require (spent (Δ'.take (Δ'.length - n))) "leaked jump locals"
    let proof ← plans j d n L ev (some p.fvarId) Ψ (ctx Δ')
    return ⟨fun R calls => eased.holds (own := some x) (passExcl ev (by rw [asList d.params,ps]) ty.down (obj.down ▸ use)
      drop.down same.down.symm (Holds.weaken (own := some p.fvarId) sub (proof.down R calls)))⟩
  | _ => throw "reuse parameters"

private def checkJump (tier : Bool) [mode : Mode] (a : WordSize) (m : Module) (names : List Name) (result : ImpureType)
    (J : Sites) (plans : Plans tier a m names result J) (live : FVarId → Names)
    (Φ : Facts) (Γ : Context) (j : FVarId) (args : Array Arg) :
    Memo (Cache tier a m names result J) (Checked tier a m names result J none Φ Γ (.jmp j args)) := do
  let ⟨(d,n,L),ev⟩ ← get (site j J) "jump target"
  let ps := specializeParams d.params.toList args.toList
  let sig := callSignature tier ps
  let ctx := fun (Δ : Context) => parameters ps (Δ.drop (Δ.length - n))
  let facts := fun (Δ : Context) => jumpFacts ((Δ.take (Δ.length - n)).map (·.name)) ps args.toList Φ
  -- the shares of constants that are left over end first, and with them the loans that they back
  let drops := fun Γ => (settled tier mode.constants args.toList (Γ.length - n) Γ).1
  let ⟨Γ,first⟩ := easeFor tier Φ Γ fun Γ => some (drops Γ)
  let ⟨Γ,ends⟩ := settled tier mode.constants args.toList (Γ.length - n) Γ
  let ⟨Δ,_⟩ ← get (arguments Γ sig args.toList) "jump arguments"
  let (⟨Γ',eased⟩,⟨Ψ,sub⟩) := tidyJump tier (live j) n (ctx Δ) (facts Δ) Γ
  let ⟨Δ',pass⟩ ← get (arguments Γ' sig args.toList) "jump arguments"
  let same ← require (facts Δ' = facts Δ) "jump facts"
  let lent ← require (held Δ' ps args.toList) "loan across a jump"
  let drop ← require (spent (Δ'.take (Δ'.length - n))) "leaked jump locals"
  let good ← require (steady (facts Δ') (ctx Δ')) "loan into a join"
  let proof ← plans j d n L ev none Ψ (ctx Δ')
  let firm ← require (steady Φ Γ) "loan of a constant"
  return ⟨fun R calls => first.holds (own := none) (ends.body firm.down (eased.holds (own := none)
    (jump ev pass lent.down drop.down rfl same.down.symm (same.down ▸ good.down)
      (Body.weaken sub (proof.down R calls)))))⟩

/-- The binding has spare shares: it is a constant. -/
def isSpare (Γ : Context) (x : FVarId) : Bool :=
  match roleOf x Γ with
  | some (_,.own s) => maxExactRC ≤ s
  | _ => false

/-- The wanted parameters that get a constant. -/
def spareArgs (want : List FVarId) (Γ : Context) : (l : List (FVarId × Param)) → {xs : List FVarId //
    ∀ x ∈ xs, ∃ y q t s, (y,q) ∈ l ∧ q.fvarId = x ∧ roleOf y Γ = some (t,.own s) ∧ maxExactRC ≤ s}
  | [] => ⟨[],nofun⟩
  | (y,q) :: l =>
    let ⟨xs,ok⟩ := spareArgs want Γ l
    have more : ∀ x ∈ xs, ∃ y' q' t s, (y',q') ∈ (y,q) :: l ∧ q'.fvarId = x ∧ roleOf y' Γ = some (t,.own s) ∧ maxExactRC ≤ s :=
      fun x mem => let ⟨y,q,t,s,here,rest⟩ := ok x mem; ⟨y,q,t,s,List.mem_cons_of_mem _ here,rest⟩
    if want.contains q.fvarId then
      match look : roleOf y Γ with
      | some (t,.own s) =>
        if big : maxExactRC ≤ s then ⟨q.fvarId :: xs,fun x mem => by
          rcases List.mem_cons.mp mem with rfl | mem
          · exact ⟨y,q,t,s,List.mem_cons_self,rfl,look,big⟩
          · exact more x mem⟩
        else ⟨xs,more⟩
      | _ => ⟨xs,more⟩
    else ⟨xs,more⟩

/-- A jump that lends a constant. The parameter becomes an owner with spare shares. -/
private def checkConstantJump (tier : Bool) [mode : Mode] (a : WordSize) (m : Module) (names : List Name) (result : ImpureType)
    (J : Sites) (plans : Plans tier a m names result J) (live : FVarId → Names)
    (Φ : Facts) (Γ : Context) (j : FVarId) (args : Array Arg) :
    Memo (Cache tier a m names result J) (Checked tier a m names result J none Φ Γ (.jmp j args)) := do
  let soft ← require (tier = true) "constant of a join"
  let ⟨(d,n,L),ev⟩ ← get (site j J) "jump target"
  let plain := specializeParams d.params.toList args.toList
  let ps := takeParams (isSpare Γ) plain args.toList
  let want := ((passes plain args.toList).filter fun (y,q) => q.borrow && isSpare Γ y).map (·.2.fvarId)
  let sig := callSignature tier ps
  let ctx := fun (Γ Δ : Context) => boost (spareArgs want Γ (passes ps args.toList)).1 (parameters ps (Δ.drop (Δ.length - n)))
  let facts := fun (Δ : Context) => jumpFacts ((Δ.take (Δ.length - n)).map (·.name)) ps args.toList Φ
  let ⟨Γ,first⟩ := easeFor tier Φ Γ fun Γ => some (settle args.toList (Γ.length - n) Γ).1
  let ⟨Δ,_⟩ ← get (arguments (settle args.toList (Γ.length - n) Γ).1 sig args.toList) "jump arguments"
  let (⟨Γ',eased⟩,⟨Ψ,sub⟩) := tidyJump tier (live j) n (ctx Γ Δ) (facts Δ) Γ
  let ⟨Γ'',ends⟩ := settle args.toList (Γ'.length - n) Γ'
  let ⟨Δ',pass⟩ ← get (arguments Γ'' sig args.toList) "jump arguments"
  let same ← require (facts Δ' = facts Δ) "jump facts"
  let lent ← require (held Δ' ps args.toList) "loan across a jump"
  let drop ← require (spent (Δ'.take (Δ'.length - n))) "leaked jump locals"
  let good ← require (steady (facts Δ') (parameters ps (Δ'.drop (Δ'.length - n)))) "loan into a join"
  let once ← require (distinct (ps.map (·.fvarId))) "duplicate parameter"
  let firm ← require (steady Φ Γ'') "loan of a constant"
  let ⟨xs,many⟩ := spareArgs want Γ' (passes ps args.toList)
  let proof ← plans j d n L ev none Ψ (boost xs (parameters ps (Δ'.drop (Δ'.length - n))))
  return ⟨fun R calls => first.holds (own := none) (eased.holds (own := none)
    (jumpConstant soft.down ends firm.down ev rfl pass lent.down drop.down rfl same.down.symm (same.down ▸ good.down) once.down many
      (Body.weaken sub (proof.down R calls))))⟩

section
variable (tier : Bool) [mode : Mode] (a : WordSize) (m : Module) (names : List Name) (result : ImpureType)

mutual
@[no_expose] def checkCode (J : Sites) (plans : Plans tier a m names result J) (live : FVarId → Names)
    (own : Option FVarId) (Φ : Facts) (Γ : Context) (k : Code) :
    Memo (Cache tier a m names result J) (Checked tier a m names result J own Φ Γ k) := do
  let ⟨(own',Γ'),before⟩ := prepare tier own Φ Γ k
  let proof ← checkStep J plans live own' Φ Γ' k
  return ⟨fun R calls => before (proof.down R calls)⟩
termination_by 2 * sizeOf k + 1
decreasing_by omega

@[no_expose] def checkStep (J : Sites) (plans : Plans tier a m names result J) (live : FVarId → Names)
    (own : Option FVarId) (Φ : Facts) (Γ : Context) :
    (k : Code) → Memo (Cache tier a m names result J) (Checked tier a m names result J own Φ Γ k)
  | .let d k => checkLet tier a m names result J own Φ Γ d k
      (fun own Φ Δ rest _ => checkCode J plans live own Φ Δ rest)
  | .return x => do
    let ⟨Γ,first⟩ := easeFor tier Φ Γ fun Γ => some (settled tier mode.constants [.fvar x] Γ.length Γ).1
    let ⟨Δ,ends⟩ := settled tier mode.constants [.fvar x] Γ.length Γ
    let firm ← require (Δ = Γ ∨ steady Φ Δ) "loan of a constant"
    let ⟨(t,Θ),use⟩ ← get (access .spend x Δ) "return without ownership"
    let fit ← require (edgeFits tier t result) "return type"
    let done ← require (spent Θ) "outstanding shares"
    return ⟨fun _ _ => first.holds (.of (firm.down.elim (fun e => e ▸ ret use fit.down done.down)
      fun firm => ends.body firm (ret use fit.down done.down)))⟩
  | .inc x (n+1) check false k => do
    let ⟨(t,Δ),use⟩ ← get (access (.inc n) x Γ) "retain after move"
    let valid ← require (rcType t check) "retain representation"
    let tail ← checkCode J plans live none Φ Δ k
    return ⟨fun R calls => .of (inc use valid.down (tail.down R calls))⟩
  | .dec x 1 check false count k => do
    let ⟨Γ,eased⟩ := easeFor tier Φ Γ fun Γ => (access .spend x Γ).map (·.2)
    let ⟨(t,Δ),use⟩ ← get (access .spend x Γ) "release without ownership"
    let valid ← require (rcType t check) "release representation"
    let firm ← require (steady Φ Δ) "loan across a release"
    match count with
    | none =>
      let tail ← checkCode J plans live none Φ Δ k
      return ⟨fun R calls => eased.holds (.of (dec use valid.down firm.down (tail.down R calls)))⟩
    | some _ =>
      let soft ← require (tier = true) "sized release"
      let tail ← checkCode J plans live none Φ Δ k
      return ⟨fun R calls => eased.holds (.of (sized soft.down use valid.down firm.down (tail.down R calls)))⟩
  | .inc x n check true k => do
    let soft ← require (tier = true) "persistent RC"
    let tail ← checkCode J plans live none Φ Γ k
    return ⟨fun R calls => .of (skipped soft.down (.inl ⟨x,n,check,rfl⟩) (tail.down R calls))⟩
  | .dec x 1 check true count k => do
    let soft ← require (tier = true) "persistent RC"
    let tail ← checkCode J plans live none Φ Γ k
    return ⟨fun R calls => .of (skipped soft.down (.inr ⟨x,check,count,rfl⟩) (tail.down R calls))⟩
  | .inc .. | .dec .. => throw "RC count"
  | .jp d k => do
    let more := addPlan plans d Γ.length fun own Φ Δ => checkCode J plans live own Φ Δ d.value
    let names := codeNames live (d.params.toList.map (·.fvarId) ++ Γ.map (·.name)) [] d.value
    let tail ← scopedJoin (checkCode ((d,Γ.length)::J) more (fun j => if j == d.fvarId then names else live j) none Φ Γ k)
    return ⟨fun R calls => .of (declareJoin (tail.down R calls))⟩
  | .jmp j args => do
    let plain := do
      let ps := match site j J with | some (d,_) => d.params.toList | none => []
      let ⟨Ψ,known⟩ := immediates tier Γ Φ (args.toList.zip ps)
      let lends := mode.constants && (passes ps args.toList).any fun (y,q) => q.borrow && isSpare Γ y
      let proof ← (if lends then checkConstantJump else checkJump) tier a m names result J plans live Ψ Γ j args
      return Cert.mk fun R calls => .of (known (proof.down R calls))
    match vs : args.toList with
    | [x,.fvar c] =>
      if (roleOf c Γ).any fun (_,r) => match r with | .flag _ => true | _ => false then
        let proof ← checkToken tier a m names result J plans live own Φ Γ j x c
        return ⟨by rw [asList args,vs]; exact proof.down⟩
      else plain
    | [.fvar x] =>
      let writes := (site j J).any fun (d,_) => d.params.toList.any fun p => startsStore p.fvarId d.value
      match role : roleOf x Γ with
      | some (_,.hollow js) =>
        let soft ← require (tier = true) "open object"
        let lift ← exclusive own Γ x
        let ⟨Δ,closed⟩ ← closeNames (a := a) soft.down Φ x js Γ
        if writes then
          let proof ← checkReceiver tier a m names result J plans live Φ Δ j x
          return ⟨fun R calls => lift.down (closed (by rw [asList args,vs]; exact proof.down R calls))⟩
        else
          let proof ← checkJump tier a m names result J plans live Φ Δ j args
          return ⟨fun R calls => lift.down (closed (Body.excl (proof.down R calls)))⟩
      | _ =>
        if mine : own = some x ∧ writes then
          let proof ← checkReceiver tier a m names result J plans live Φ Γ j x
          return ⟨by rw [asList args,vs,mine.1]; exact proof.down⟩
        else plain
    | _ => plain
  | .cases cs => do
    match look : roleOf cs.discr Γ with
    | some (_,.flag fast) =>
      let ⟨alt,found⟩ ← get (cs.alts.find? (chooses (tagOf fast))) "reset arm"
      let plain ← require (plainAlt alt) "reference flag"
      match own with
      | none =>
        let tail ← checkCode J plans live none Φ Γ alt.getCode
        return ⟨fun R calls => pick look found plain.down (tail.down R calls)⟩
      | some x =>
        -- the fast arm of a reset: the names of the fields take the shares of the object
        let ys := if fast then Fir.LeanIR.Spec.RC.named Φ x (taken x alt.getCode) Γ else []
        match ys, role : roleOf x Γ with
        | y :: ys, some (_,.own 0) =>
          let soft ← require (tier = true) "destructive update"
          let step := fun Γ => openNames x Φ (y :: ys) (setRole x (.hollow []) Γ)
          let ⟨Γ',eased⟩ := easeFor tier Φ Γ step
          let ⟨Δ,run⟩ ← get (step Γ') "fields of a reset"
          match one : roleOf x Γ', open_ : roleOf x Δ with
          | some (_,.own 0), some (_,.hollow _) =>
            let firm ← require (steady Φ Δ) "loan across a reset"
            let tail ← checkCode J plans live (some x) Φ Δ alt.getCode
            return ⟨fun R calls => pickExcl look found plain.down (eased.holds (own := some x)
              (openRead soft.down one run open_ firm.down (tail.down R calls)))⟩
          | _, _ => throw "fields of a reset"
        | _, _ =>
          let tail ← checkCode J plans live (some x) Φ Γ alt.getCode
          return ⟨fun R calls => pickExcl look found plain.down (tail.down R calls)⟩
    | _ =>
      let ⟨(t,_),use⟩ ← get (access .read cs.discr Γ) "branch after move"
      let cover ← require (tier = true ∨ covers t cs.alts) "data-dependent cases"
      if mode.narrow then
        let arms ← checkNarrowed J plans live Φ Γ cs.discr t cs.alts.toList
        return ⟨fun R calls => .of (branchNarrow use cover.down (fun alt mem can => arms.down alt mem can R calls))⟩
      let arms ← checkArms J plans live Φ Γ cs.alts.toList
      return ⟨fun R calls => .of (branch use cover.down (fun alt mem => arms.down alt mem R calls))⟩
  | .unreach _ => do
    let soft ← require (tier = true) "unreachable"
    return ⟨fun _ _ => .of (unreachable_ok soft.down)⟩
  | .oset x j arg k => do
    let soft ← require (tier = true) "destructive update"
    match xr : roleOf x Γ with
    | some (t,.hollow js) =>
      let mem ← require (js.contains j) "store into a closed field"
      let real ← require (j < ObjectLayoutLimits.leanC.maxObjectFields) "store into a reserved field"
      let ⟨Δ,use⟩ ← get (spendArg arg Γ) "store without ownership"
      let xr' ← require (roleOf x Δ = some (t,.hollow js)) "object stored in itself"
      let tail ← checkCode J plans live (some x) (unwritten x j Δ Φ) (setRole x (hollowOf (js.filter (· != j))) Δ) k
      return ⟨fun R calls => .of (storeField soft.down real.down xr mem.down use xr'.down (tail.down R calls))⟩
    | _ => throw "store into a shared object"
  | .setTag x n k => do
    let soft ← require (tier = true) "destructive update"
    let valid ← require (n ≤ ObjectLayoutLimits.leanC.maxHeapCtorTag) "tag bound"
    match xr : roleOf x Γ with
    | some (_,.hollow (_ :: _)) =>
      let tail ← checkCode J plans live (some x) Φ Γ k
      return ⟨fun R calls => .of (storeTag soft.down xr valid.down (tail.down R calls))⟩
    | _ => throw "tag of a shared object"
  | .uset x i y k => do
    let soft ← require (tier = true) "destructive update"
    let lift ← exclusive own Γ x
    let ⟨(t,Δ),use⟩ ← get (access .read y Γ) "word after move"
    let ty ← require (t = .scalar .usize) "word representation"
    let tail ← checkCode J plans live (some x) Φ Γ k
    return ⟨fun R calls => lift.down (storeWord soft.down (ty.down ▸ use) (tail.down R calls))⟩
  | .sset x i off y e k => do
    let soft ← require (tier = true) "destructive update"
    let lift ← exclusive own Γ x
    let ⟨(t,Δ),use⟩ ← get (access .read y Γ) "scalar after move"
    match ht : t with
    | .scalar st =>
      let ty ← require (ImpureType.ofExpr? e = some (.scalar st)) "scalar representation"
      let valid ← require (st ≠ .usize) "scalar slot"
      let tail ← checkCode J plans live (some x) Φ Γ k
      return ⟨fun R calls => lift.down (storeScalar soft.down use ty.down valid.down (tail.down R calls))⟩
    | _ => throw "scalar type"
  | .del x k => do
    let soft ← require (tier = true) "destructive update"
    match xr : roleOf x Γ with
    | some (_,.hollow (j :: js)) =>
      let ⟨n,known⟩ ← get (sizeOf? Φ x) "object freed without its size"
      let all ← require (∀ i < n, (j :: js).contains i) "object freed with a field"
      let tail ← checkCode J plans live none Φ (setRole x .moved Γ) k
      return ⟨fun R calls => .of (delete soft.down xr known all.down (tail.down R calls))⟩
    | _ => throw "object freed without its size"
termination_by k => 2 * sizeOf k
decreasing_by
  all_goals first
    | (simp_all <;> omega)
    | (cases d; simp_all [Fir.LeanIR.CoreBodies.funDecl_value_mk] <;> omega)
    | (have := armSize (by simpa using Array.mem_of_find?_eq_some found); omega)
    | (rcases cs with ⟨_,_,_,⟨alts⟩⟩; simp_all [Fir.LeanIR.CoreBodies.cases_alts_mk]; omega)

@[no_expose] def checkArms (J : Sites) (plans : Plans tier a m names result J) (live : FVarId → Names)
    (Φ : Facts) (Γ : Context) : (alts : List (LCNF.Alt .impure)) →
    Memo (Cache tier a m names result J) (∀ alt ∈ alts, Checked tier a m names result J none Φ Γ alt.getCode)
  | [] => pure ⟨by simp⟩
  | alt :: rest => do
    let here ← checkCode J plans live none Φ Γ alt.getCode
    let more ← checkArms J plans live Φ Γ rest
    return ⟨by
      intro arm mem
      rcases List.mem_cons.mp mem with rfl | mem
      · exact here.down
      · exact more.down arm mem⟩
termination_by xs => 2 * sizeOf xs
decreasing_by
  all_goals first
    | omega
    | (have := Fir.LeanIR.CoreBodies.alt_getCode_size alt; simp; omega)

/-- As `checkArms`, in the context that each arm gives. -/
@[no_expose] def checkNarrowed (J : Sites) (plans : Plans tier a m names result J) (live : FVarId → Names)
    (Φ : Facts) (Γ : Context) (x : FVarId) (t : ImpureType) : (alts : List (LCNF.Alt .impure)) →
    Memo (Cache tier a m names result J) (∀ alt ∈ alts, reaches t alt = true → Checked tier a m names result J none Φ (Γ.arm x alt) alt.getCode)
  | [] => pure ⟨by simp⟩
  | alt :: rest => do
    let here ← if can : reaches t alt = true then do
        let here ← checkCode J plans live none Φ (Γ.arm x alt) alt.getCode
        pure (Cert.mk (P := reaches t alt = true → Checked tier a m names result J none Φ (Γ.arm x alt) alt.getCode) fun _ => here.down)
      else pure ⟨fun yes => absurd yes can⟩
    let more ← checkNarrowed J plans live Φ Γ x t rest
    return ⟨by
      intro arm mem
      rcases List.mem_cons.mp mem with rfl | mem
      · exact here.down
      · exact more.down arm mem⟩
termination_by xs => 2 * sizeOf xs
decreasing_by
  all_goals first
    | omega
    | (have := Fir.LeanIR.CoreBodies.alt_getCode_size alt; simp; omega)
end
end

/-- The check of a whole body. `Φ` says which parameters the caller lent. -/
def runCodeCheck (tier : Bool) [mode : Mode] (a : WordSize) (m : Module) (names : List Name) (result : ImpureType)
    (Γ : Context) (k : Code) (Φ : Facts := []) : CheckResult (Checked tier a m names result [] none Φ Γ k) :=
  (checkCode tier a m names result [] noPlans (fun _ => []) none Φ Γ k).run' ()

end Fir.LeanIR.Spec.RC
