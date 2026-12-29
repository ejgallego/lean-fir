import Fir.LeanIR.Spec.OwnershipUpdate
import Fir.LeanIR.Spec.OwnershipWalk
import Fir.LeanIR.Spec.OwnershipLend
import Fir.LeanIR.Spec.OwnershipFrame
import Fir.LeanIR.Spec.OwnershipClosure

/-! Total, proof-producing ownership checker for Final Impure LCNF.
The structural module check and the ownership analysis are separate
obligations. Every successful path constructs a proof. Compilation erases
the proof fields. Failure names the first unsupported or unsafe operation. -/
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
admits two shapes of Lean's output that the present checks reject: an erased
value bound at type `tagged`, and a constant whose persistent retains do not
follow its binding directly. `lax` admits a local object word as the argument
of an erased or void parameter. `narrow` lets an arm of a case distinction use
the representation of the value. `loans` lets a field that was read stay
borrowed as long as its parent is held. `reads` allows calls of imports with a
borrowed result. `joins` lets an object that was built in place, or its copy,
enter a join with any body. `constants` binds a constant with more shares than a
count can hold, and drops the rest at the end. A check that says nothing has none
of these, so the present checks keep their text. -/
class Mode where
  closures : Bool
  applications : Bool
  wide : Bool := false
  lax : Bool := false
  narrow : Bool := false
  loans : Bool := false
  reads : Bool := false
  joins : Bool := false
  constants : Bool := false

instance (priority := low) Mode.plain : Mode := ⟨false,false,false,false,false,false,false,false,false⟩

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

/-- A body is checked against the declarations it may call. -/
def Checked (tier : Bool) [mode : Mode] (a : WordSize) (m : Module) (names : List Name) (result : ImpureType)
    (J : Sites) (Γ : Context) (k : Code) : Prop :=
  ∀ R : Assumptions a tier mode.closures mode.lax,
    CallRules R m names mode.applications → Body R m result Γ k J

local instance : DecidableEq FVarId := fun x y => decidable_of_iff (x == y) beq_iff_eq

deriving instance DecidableEq for Reg

/-- Each lexical join owns a table of previously certified entry contexts.
The dependent index fixes the code, enclosing scope and declaration set.
Only the context remains to compare at runtime. -/
def Cache (tier : Bool) [mode : Mode] (a : WordSize) (m : Module) (names : List Name)
    (result : ImpureType) : Sites → Type
  | [] => Unit
  | (f,_) :: J =>
    List {Γ // Checked tier a m names result J Γ f.value} × Cache tier a m names result J

abbrev Memo (σ : Type) (P : Prop) := StateT σ (Except String) (Cert P)

private def attempt (run : Memo σ P) : StateT σ (Except String) (Option (Cert P)) := fun s =>
  match run s with
  | .ok (proof,s') => .ok (some proof,s')
  | .error _ => .ok (none,s)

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

private def SimpleWalking (tier : Bool) [mode : Mode] (a : WordSize) (m : Module) (result : ImpureType)
    (Γ : Context) (k : Code) : Prop :=
  ∀ o : OpenSlots, ∀ R : Assumptions a tier mode.closures mode.lax, Walk.SimpleSegment R m result Γ k o

private def checkSimpleWalk (tier : Bool) [mode : Mode] (a : WordSize) (m : Module) (result : ImpureType)
    (Γ : Context) : (k : Code) → CheckResult (SimpleWalking tier a m result Γ k)
  | .return x => do
    let ⟨(t,Δ),use⟩ ← get (access .spend x Γ) "callee return without ownership"
    let fit ← require (edgeFits tier t result) "callee return type"
    let done ← require (spent Δ) "callee outstanding shares"
    return ⟨fun o R => Walk.retSimple use fit.down done.down o⟩
  | .inc x (n+1) check false k => do
    let ⟨(t,Δ),use⟩ ← get (access (.inc n) x Γ) "callee retain after move"
    let valid ← require (rcType t check) "callee retain representation"
    let source ← require (Walk.lent x Γ = true) "callee retain source is not borrowed"
    let tail ← checkSimpleWalk tier a m result Δ k
    return ⟨fun o R => Walk.retainSimple use valid.down source.down (tail.down o R)⟩
  | _ => throw "callee frame"
termination_by k => sizeOf k
decreasing_by all_goals simp <;> omega

def Filling (tier : Bool) [mode : Mode] (a : WordSize) (m : Module) (names : List Name) (result : ImpureType)
    (J : Sites) (Γ : Context) (x : FVarId) (l : ConstructorLayout) (k : Code) : Prop :=
  ∀ R : Assumptions a tier mode.closures mode.lax,
    CallRules R m names mode.applications →
      Initializing R m result J Γ x l k

/-- Thread the layout and exclusive receiver through the write sequence.
Any ordinary instruction ends this construction phase. -/
def checkPrefix {σ : Type} (tier : Bool) [mode : Mode] (a : WordSize) (m : Module) (names : List Name) (result : ImpureType)
    (J : Sites) (Γ : Context) (x : FVarId) (l : ConstructorLayout) (k : Code)
    (resume : ∀ Δ b, sizeOf b ≤ sizeOf k → Memo σ (Checked tier a m names result J Δ b))
    (finish : ∀ b, sizeOf b ≤ sizeOf k → Memo σ (Filling tier a m names result J Γ x l b)) :
    Memo σ (Filling tier a m names result J Γ x l k) := do
  match k with
  | .uset z i y rest =>
    let soft ← require (tier = true) "destructive update"
    let same ← require (z = x) "unproved receiver"
    let ⟨(t,Δ),use⟩ ← get (access .read y Γ) "word after move"
    let ty ← require (t = .scalar .usize) "word representation"
    let fits ← require (l.numObjs ≤ i ∧ i < l.numObjs + l.numUSizes) "word slot"
    let tail ← checkPrefix tier a m names result J Γ x l rest (fun Δ b h => resume Δ b (by simp; omega))
        (fun b h => finish b (by simp; omega))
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
      let tail ← checkPrefix tier a m names result J Γ x l rest (fun Δ b h => resume Δ b (by simp; omega))
        (fun b h => finish b (by simp; omega))
      return ⟨fun R calls => by
        rw [same.down]
        exact fill soft.down (.inr (.inl ⟨_,_,_,_,_,rfl⟩))
          (fillScalar use ty.down fits.down) (tail.down R calls)⟩
    | _ => throw "scalar type"
  | .setTag z n rest =>
    let soft ← require (tier = true) "destructive update"
    let same ← require (z = x) "unproved receiver"
    let valid ← require (n ≤ ObjectLayoutLimits.leanC.maxHeapCtorTag) "tag bound"
    let tail ← checkPrefix tier a m names result J Γ x l rest (fun Δ b h => resume Δ b (by simp; omega))
        (fun b h => finish b (by simp; omega))
    return ⟨fun R calls => by
      rw [same.down]
      exact fill soft.down (.inr (.inr ⟨_,_,rfl⟩)) (fillTag valid.down) (tail.down R calls)⟩
  | .del z rest =>
    let soft ← require (tier = true) "destructive update"
    let same ← require (z = x) "unproved receiver"
    let empty ← require (l.numObjs = 0) "unpaid deletion"
    let ⟨(_,Δ),use⟩ ← get (access .spend x Γ) "deletion without ownership"
    let tail ← resume Δ rest (by simp)
    return ⟨fun R calls => by
      rw [same.down]
      exact deleteEmpty soft.down empty.down use (tail.down R calls)⟩
  | .let d (.del z rest) =>
    let soft ← require (tier = true) "destructive update"
    let same ← require (z = x) "unproved receiver"
    let diff ← require (x ≠ d.fvarId) "shadowed receiver"
    let one ← require (l.numObjs = 1) "unpaid deletion"
    let ⟨(u,Δ),use⟩ ← get (access .spend x Γ) "deletion without ownership"
    let ⟨t,ty⟩ ← get (ImpureType.ofExpr? d.type) "field type"
    let small ← require (t ≠ .erased ∧ t ≠ .void) "erased field"
    match rhs : d.value with
    | .oproj j q =>
      let slot ← require (j = 0) "projection slot"
      let source ← require (q = x) "projection owner"
      let tail ← resume (⟨d.fvarId,t,.own 0⟩::Δ) rest (by simp; omega)
      return ⟨fun R calls => by
        rw [same.down]
        exact exposeField soft.down (by rw [rhs,slot.down,source.down]) ty small.down
          (deleteOne soft.down diff.down one.down use (tail.down R calls))⟩
    | _ => throw "unpaid deletion"
  | .let d (.oset z j (.fvar y) rest) =>
    let soft ← require (tier = true) "destructive update"
    let same ← require (z = x) "unproved receiver"
    let diff ← require (x ≠ d.fvarId) "shadowed receiver"
    let arg ← require (y ≠ d.fvarId) "self store"
    let ⟨(u,Δ),use⟩ ← get (access .spend y Γ) "stored without ownership"
    let valid ← require u.isObjectField "stored scalar"
    let ⟨(_, _),keep⟩ ← get (access .read x Δ) "receiver spent"
    let ⟨t,ty⟩ ← get (ImpureType.ofExpr? d.type) "field type"
    let small ← require (t ≠ .erased ∧ t ≠ .void) "erased field"
    match rhs : d.value with
    | .oproj b q =>
      let slot ← require (b = j) "open slot mismatch"
      let source ← require (q = x) "projection owner"
      let tail ← resume (⟨d.fvarId,t,.own 0⟩::Δ) rest (by simp; omega)
      return ⟨fun R calls => by
        rw [same.down]
        exact exposeField soft.down (by rw [rhs,slot.down,source.down]) ty small.down
          (exchangeField soft.down diff.down arg.down use valid.down keep (tail.down R calls))⟩
    | _ => throw "unpaid store"
  | b => finish b (Nat.le_refl _)

mutual
/-- The persistent retains of `x` on the paths of the code, when all paths
agree. Not trusted: it only proposes the shares of a constant, and the body
is then checked with them. -/
def retained (x : FVarId) (joins : List (FVarId × Option Nat)) : Code → Option Nat
  | .let _ k => retained x joins k
  | .inc y n _ true k => (retained x joins k).map fun rest => if y == x then rest + n else rest
  | .inc (k:=k) .. | .dec (k:=k) .. | .oset (k:=k) .. | .uset (k:=k) .. |
    .sset (k:=k) .. | .setTag (k:=k) .. | .del (k:=k) .. => retained x joins k
  | .jp d k => retained x ((d.fvarId,retained x joins d.value) :: joins) k
  | .jmp j _ => (joins.lookup j).join
  | .cases cs => armsRetained x joins cs.alts.toList
  | _ => some 0
termination_by k => sizeOf k
decreasing_by
  all_goals simp_all <;> try omega
  all_goals first
    | cases d; simp_all [LCNF.FunDecl.value] <;> omega
    | rcases cs with ⟨_,_,_,⟨alts⟩⟩; simp_all [LCNF.Cases.alts]; omega

def armsRetained (x : FVarId) (joins : List (FVarId × Option Nat)) :
    List (LCNF.Alt .impure) → Option Nat
  | [] => some 0
  | [alt] => retained x joins alt.getCode
  | alt :: rest =>
    match retained x joins alt.getCode, armsRetained x joins rest with
    | some n, some k => if n = k then some n else none
    | _, _ => none
termination_by xs => sizeOf xs
decreasing_by all_goals first | omega | cases alt <;> simp [LCNF.Alt.getCode] <;> omega
end

/-- An erased value is also a value of type `tagged`: the machine binds it
there, since `checkedValue` only asks that the value matches the type. -/
private theorem erasedTagged {a : WordSize} {m : Module} {Γ : Context}
    {d : LCNF.LetDecl .impure} (rhs : d.value = .erased) : Atomic a m Γ d .tagged := by
  intro base h sc γ σ _ _
  rw [rhs]; exact ⟨_,_,.erased,.immediate rfl,rfl⟩

/-- The rule `atom` for an erased value whose binding is declared at type
`tagged`. The context keeps the type `erased`, which says more. -/
private theorem erasedAtTagged {a : WordSize} {m : Module} {tier clo lax : Bool}
    {R : Assumptions a tier clo lax} {result : ImpureType} {Γ : Context} {k : Code} {J : Sites}
    {d : LCNF.LetDecl .impure} (ty : ImpureType.ofExpr? d.type = some .tagged)
    (rhs : d.value = .erased) (tail : Body R m result (bind Γ d .erased) k J) :
    Body R m result Γ (.let d k) J := by
  intro base fr σ hold stack cont rt sc γ model eq res js
  obtain ⟨g,v,rule,effect,val⟩ := erased_ok (a := a) (m := m) (Γ := Γ) rhs rt.heap sc γ σ model eq
  have ck : HasType v .tagged := by
    cases val.erased_eq (.inl rfl); rfl
  have post := model.own d.fvarId val
  have align : (boundScope sc d.fvarId v).env = env (⟨d.fvarId,v,.own 0⟩ :: γ) :=
    congrArg ((d.fvarId,v) :: ·) eq
  apply ready
  refine ⟨keptProducer_of_leaf rule ty ck,?_⟩
  intro _ p
  refine ⟨cut ((⟨d.fvarId,v,.own 0⟩ :: γ) ++ σ),.data (.leaf rule ty ck effect
    (stack.dest post align) ?_),?_⟩
  · exact stack.bound _ _ _
  · intro o _ next e
    have run := code_step e
    rw [rule.run ty ck] at run
    cases run; exact tail stack cont _ _ _ post align res js.push

/-- The closure rules for a certificate whose flag is a variable. -/
private theorem papOn {a : WordSize} {m : Module} {tier clo lax : Bool} {R : Assumptions a tier clo lax}
    {result u : ImpureType} {Γ Δ : Context} {k : Code} {J : Sites} {f : Name}
    {d : LCNF.LetDecl .impure} {args : Array Arg} {decl : Decl} (on : clo = true)
    (rhs : d.value = .pap f args) (ty : ImpureType.ofExpr? d.type = some u)
    (fit : fits .object u)
    (found : m.program.findDecl? f = some decl) (abi : boxedABI decl = true)
    (flag : (m.metaOf f).boxedABI = true) (under : args.size < decl.params.size)
    {loose : Bool} (allowed : loose = true → lax = true ∧ tier = true ∧ ∃ k, decl.value = .code k)
    (argsOk : arguments Γ (signatureFor loose tier (decl.params.toList.take args.size))
      args.toList = some Δ)
    (tail : Body R m result (bind Δ d .object) k J) : Body R m result Γ (.let d k) J := by
  subst on
  exact papWith loose rhs ty fit found abi flag under
    (fun on => ⟨(allowed on).1,(allowed on).2.1⟩) argsOk tail

private theorem applyOn {a : WordSize} {m : Module} {tier clo lax : Bool} {R : Assumptions a tier clo lax}
    {result t u : ImpureType} {Γ Γ' Δ : Context} {k : Code} {J : Sites} {x : FVarId}
    {d : LCNF.LetDecl .impure} {args : Array Arg} (on : clo = true)
    (rhs : d.value = .fvar x args) (ty : ImpureType.ofExpr? d.type = some u)
    (ne : args.isEmpty = false)
    (fn : access .spend x Γ = some (t,Γ'))
    (argsOk : arguments Γ' (fields args.toList) args.toList = some Δ)
    (fit : edgeFits tier .tobject u)
    (call : ∀ b s c, Applied m R b s c → R b s c)
    (tail : Body R m result (bind Δ d (boundType .tobject u)) k J) :
    Body R m result Γ (.let d k) J := by
  subst on
  exact applyVar rhs ty ne fn argsOk fit call tail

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

private def checkLet {σ : Type} (tier : Bool) [mode : Mode] (a : WordSize) (m : Module) (names : List Name) (result : ImpureType)
    (J : Sites) (Γ : Context) (d : LCNF.LetDecl .impure) (k : Code)
    (after : ∀ Δ rest, sizeOf rest ≤ sizeOf k →
      Memo σ (Checked tier a m names result J Δ rest)) :
    Memo σ (Checked tier a m names result J Γ (.let d k)) := do
  let next := fun Δ => after Δ k (Nat.le_refl _)
  let ⟨u,ty⟩ ← get (ImpureType.ofExpr? d.type) "let type"
  let leaf := fun t (rule : Atomic a m Γ d t) => do
    let fit ← require (fits t u) "let representation"
    let tail ← next (bind Γ d t)
    pure (Cert.mk fun R calls => atom ty fit.down rule (tail.down R calls))
  let scalarView := fun x (view : ScalarRead d x) => do
    let soft ← require (tier = true) "scalar read"
    let ⟨(_, _),use⟩ ← get (access .read x Γ) "read after move"
    match ht : u with
    | .scalar st =>
      let tail ← next (bind Γ d (.scalar st))
      return Cert.mk fun R calls => scalar soft.down view (ht ▸ ty) use (tail.down R calls)
    | _ => throw "scalar result"
  match rhs : d.value with
  | .lit l => leaf (literalType a l) (literal_ok rhs)
  | .erased =>
    if wide : mode.wide = true ∧ u = .tagged then
      orElse (do
        let tail ← next (bind Γ d .erased)
        pure (Cert.mk fun R calls => erasedAtTagged (wide.2 ▸ ty) rhs (tail.down R calls)))
        (leaf .tagged (erasedTagged rhs))
    else leaf .erased (erased_ok rhs)
  | .ctor info args =>
    let layout ← require (layoutFits a .leanC info) "constructor layout"
    let size ← require (args.size = info.size) "constructor size"
    if ref : info.isRef then
      let obj ← require (ImpureType.ofExpr? d.type = some .object) "constructor type"
      let ⟨Δ,ev⟩ ← get (arguments Γ (fields args.toList) args.toList) "constructor arguments"
      let tail ← checkPrefix tier a m names result J (bind Δ d .object) d.fvarId
        ⟨info.size,info.usize,info.ssize⟩ k after (fun b h => do
          let proof ← after (bind Δ d .object) b h
          return ⟨fun R calls => initialized (proof.down R calls)⟩)
      return ⟨fun R calls => constructor_ok obj.down rhs ref layout.down size.down ev (tail.down R calls)⟩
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
        let tail ← next (⟨d.fvarId,u,.own n⟩::Γ)
        return Cert.mk fun R calls =>
          let callee := calls.1 f d' t ⟨listed.down,found,repr⟩
          sendConstant soft.down (nil ▸ rhs) ty found
          (by simpa [Array.isEmpty] using empty) callee.1 (callee.2 empty) valid.down
          (tail.down R calls)
      if mode.constants then shares plenty else
      match (if mode.wide then retained d.fvarId [] k else none) with
      | some (later+1) => orElse (shares extra) (shares later)
      | _ => shares extra
    else
      let fit ← require (edgeFits tier t u) "call representation"
      let ps := d'.params.toList
      let ⟨loose,allowed⟩ := looseCall tier mode.lax Γ d' ps args.toList
      let ⟨Δ,ev⟩ ← get (arguments Γ (signatureFor loose tier ps) args.toList) "call arguments"
      let kept ← require (held Δ ps args.toList) "loan across move"
      let tail ← next (bind Δ d (boundType t u))
      return ⟨fun R calls => sendWith loose rhs ty found (calls.1 f d' t ⟨listed.down,found,repr⟩).1 (Bool.eq_false_iff.mpr empty) fit.down allowed ev kept.down (tail.down R calls)⟩
  | .oproj .. => throw "object projection"
  | .uproj i x => scalarView x (.inl ⟨i,rhs⟩)
  | .sproj i off x => scalarView x (.inr (.inl ⟨i,off,rhs⟩))
  | .unbox x => scalarView x (.inr (.inr rhs))
  | .pap f args =>
    let on ← require (mode.closures = true) "closure"
    let ⟨decl,found⟩ ← get (m.program.findDecl? f) "unknown closure target"
    let abi ← require (boxedABI decl = true) "closure target signature"
    let flag ← require ((m.metaOf f).boxedABI = true) "closure target flag"
    let under ← require (args.size < decl.params.size) "closure arity"
    let fit ← require (fits .object u) "closure representation"
    let ps := decl.params.toList.take args.size
    let ⟨loose,allowed⟩ := looseCall tier mode.lax Γ decl ps args.toList
    let ⟨Δ,ev⟩ ← get (arguments Γ (signatureFor loose tier ps)
      args.toList) "closure captures"
    let tail ← next (bind Δ d .object)
    return ⟨fun R calls =>
      papOn on.down rhs ty fit.down found abi.down flag.down under.down allowed ev (tail.down R calls)⟩
  | .fvar x args =>
    let on ← require (mode.closures = true) "closure"
    let licensed ← require (mode.applications = true) "closure application"
    let some ← require (args.isEmpty = false) "application without arguments"
    let ⟨(t,Γ'),fn⟩ ← get (access .spend x Γ) "applied value without ownership"
    let _ ← require (Check.mayHeap t = true) "applied value is not a closure"
    let ⟨Δ,ev⟩ ← get (arguments Γ' (fields args.toList) args.toList) "application arguments"
    let fit ← require (edgeFits tier .tobject u) "application representation"
    let tail ← next (bind Δ d (boundType .tobject u))
    return ⟨fun R calls =>
      applyOn on.down rhs ty some.down fn ev fit.down (calls.2 licensed.down) (tail.down R calls)⟩
  | .isShared x =>
    let soft ← require (tier = true) "sharing guard"
    let valid ← require (u = .scalar .uint8) "sharing result"
    let ⟨(_, _),use⟩ ← get (access .read x Γ) "sharing after move"
    let tail ← next (bind Γ d (.scalar .uint8))
    return ⟨fun R calls => shared soft.down rhs (valid.down ▸ ty) use (tail.down R calls)⟩
  | .reset .. | .reuse .. => throw "unexpanded reset"

/-- A jump invokes the target with its residual captures. Newer tables
are saved and restored while checking an older lexical continuation. -/
def Plans (tier : Bool) [mode : Mode] (a : WordSize) (m : Module) (names : List Name) (result : ImpureType)
    (J : Sites) :=
  ∀ j d n L, site j J = some (d,n,L) → ∀ Γ, Memo (Cache tier a m names result J)
    (Checked tier a m names result L Γ d.value)

def noPlans [mode : Mode] : Plans tier a m names result [] :=
  fun _ _ _ _ ev => by contradiction

private def hit {P : Context → Prop} (Γ : Context) :
    List {Δ // P Δ} → Option (Cert (P Γ))
  | [] => none
  | ⟨Δ,checked⟩ :: rest =>
    if eq : Γ = Δ then some ⟨eq.symm ▸ checked⟩ else hit Γ rest

def addPlan [mode : Mode] (rest : Plans tier a m names result J) (f : LCNF.FunDecl .impure) (len : Nat)
    (body : ∀ Γ, Memo (Cache tier a m names result J) (Checked tier a m names result J Γ f.value)) :
    Plans tier a m names result ((f,len)::J) := by
  intro j d n L ev Γ
  by_cases same : j = f.fvarId
  · simp [site,same] at ev
    obtain ⟨rfl,rfl,rfl⟩ := ev
    exact fun (table,s) => do
      if let some proof := hit Γ table then return (proof,table,s)
      let (proof,s') ← body Γ s
      return (proof,⟨Γ,proof.down⟩ :: table,s')
  · exact fun (table,s) => do
      let (proof,s') ← rest j d n L (by simpa [site,same] using ev) Γ s
      return (proof,table,s')

private def arm (cs : LCNF.Cases .impure) (fast : Bool) :
    Except String {k : Code // Reset.Pick cs fast k ∧ sizeOf k < sizeOf (LCNF.Code.cases cs)} := do
  let ⟨alt,found⟩ ← get (cs.alts.find? (chooses (Reset.tag fast))) "reset arm"
  let ordinary ← require (Reset.simple alt) "reference flag"
  return ⟨alt.getCode,⟨⟨alt,found,ordinary.down,rfl⟩⟩,by
    have mem := Array.mem_of_find?_eq_some found
    have sm := List.sizeOf_lt_of_mem (show alt ∈ cs.alts.toList by simpa using mem)
    have lt : sizeOf alt.getCode < sizeOf alt := by cases alt <;> simp [LCNF.Alt.getCode] <;> omega
    rcases cs with ⟨_,_,_,⟨alts⟩⟩; simp_all [LCNF.Cases.alts] <;> omega⟩

private theorem asList {α : Type} (xs : Array α) : xs = xs.toList.toArray := Array.toArray_toList.symm

private def matchJump (j x flag : FVarId) (fast : Bool) (k : Code) :
    CheckResult (k = Reset.send j x flag fast) := do
  match k with
  | .jmp l args =>
    let same ← require (l = j) "reset target"
    match fast, vals : args.toList with
    | true, [.fvar z,.fvar v] =>
      let matchArgs ← require (z = x ∧ v = flag) "fast arguments"
      return ⟨by
        rw [same.down,asList args,vals,matchArgs.down.1,matchArgs.down.2]; rfl⟩
    | false, [.erased,.fvar v] =>
      let matchArgs ← require (v = flag) "slow arguments"
      return ⟨by rw [same.down,asList args,vals,matchArgs.down]; rfl⟩
    | _, _ => throw "reset arguments"
  | _ => throw "reset jump"

private def matchSlow (j x flag : FVarId) (k : Code) :
    Except String {check : Bool // k = .dec x 1 check false none (Reset.send j x flag false)} := do
  match k with
  | .dec z 1 check false none k =>
    let same ← require (z = x) "slow release"
    let jump ← matchJump j x flag false k
    return ⟨check,by rw [same.down,jump.down]⟩
  | _ => throw "slow release"


private def HasReceiver (tier : Bool) [mode : Mode] (a : WordSize) (m : Module) (names : List Name)
    (result : ImpureType) (J : Sites) (Γ : Context) (x : FVarId) (k : Code) : Prop :=
  ∀ R : Assumptions a tier mode.closures mode.lax,
    CallRules R m names mode.applications →
      Reusing R m result J Γ x k

private def reuseBody {σ : Type} (tier : Bool) [mode : Mode] (a : WordSize) (m : Module) (names : List Name)
    (result : ImpureType) (J : Sites) (Γ : Context) (x : FVarId) (k : Code)
    (resume : ∀ Θ b, sizeOf b ≤ sizeOf k → Memo σ (Checked tier a m names result J Θ b)) :
    Memo σ (HasReceiver tier a m names result J Γ x k) := do
  match k with
  | .uset z slot y rest =>
    let soft ← require (tier = true) "destructive update"
    let same ← require (z = x) "reuse owner"
    let ⟨(t,_),read⟩ ← get (access .read y Γ) "reuse operand"
    let ty ← require (t = .scalar .usize) "word representation"
    let tail ← resume Γ rest (by simp <;> omega)
    return ⟨fun R calls => by
      rw [same.down]; exact reuseWord soft.down (ty.down ▸ read) (tail.down R calls)⟩
  | .sset z i off y e rest =>
    let soft ← require (tier = true) "destructive update"
    let same ← require (z = x) "reuse owner"
    let ⟨(t,_),read⟩ ← get (access .read y Γ) "reuse operand"
    match ht : t with
    | .scalar st =>
      let ty ← require (ImpureType.ofExpr? e = some (.scalar st)) "scalar representation"
      let valid ← require (st ≠ .usize) "scalar slot"
      let tail ← resume Γ rest (by simp <;> omega)
      return ⟨fun R calls => by
        rw [same.down]; exact reuseScalar soft.down read ty.down valid.down (tail.down R calls)⟩
    | _ => throw "scalar type"
  | .return z =>
    let ⟨Γ,ends⟩ := settled tier mode.constants [.fvar z] Γ.length Γ
    let ⟨(t,Δ),use⟩ ← get (access .spend z Γ) "return without ownership"
    let fit ← require (edgeFits tier t result) "return type"
    let done ← require (spent Δ) "outstanding shares"
    return ⟨fun _ _ => by
      intro base fr σ hold stack cont rt sc γ model eq res js _
      exact ends.body (ret use fit.down done.down) stack cont rt sc γ model eq res js⟩
  | k =>
    let _ ← require (mode.joins = true) "reuse body"
    let tail ← resume Γ k (Nat.le_refl _)
    return ⟨fun R calls => reuseAny (tail.down R calls)⟩

/-- Check the reuse continuation against the actual residual captures. -/
private def reuseEdge {σ : Type} (tier : Bool) [mode : Mode] (a : WordSize) (m : Module) (names : List Name)
    (result : ImpureType) (J : Sites) (d : LCNF.FunDecl .impure) (n : Nat)
    (resume : ∀ Θ b, sizeOf b ≤ sizeOf d.value → Memo σ (Checked tier a m names result J Θ b))
    (Γ : Context) (x : FVarId) (k : Code) :
    Memo σ (HasReceiver tier a m names result ((d,n)::J) Γ x k) := do
  match k, ps : d.params.toList with
  | .jmp j args, [p] =>
    let jump ← require (j = d.fvarId) "reuse jump"
    let ty ← require (ImpureType.ofExpr? p.type = some .object) "reuse parameter"
    match vs : args.toList with
    | [.fvar y] =>
      let same ← require (y = x) "reuse source"
      let ⟨(t,Δ),use⟩ ← get (access .spend x Γ) "unowned reuse"
      let obj ← require (t = .object) "reuse representation"
      let drop ← require (spent (Δ.take (Δ.length - n))) "reuse locals"
      let tail ← reuseBody tier a m names result J (receiver p Δ n) p.fvarId d.value resume
      have param : d.params = #[p] := by rw [asList d.params,ps]
      return ⟨fun R calls => by
        rw [asList args,vs,same.down,jump.down]
        exact reuseJump (by simp [site]) param ty.down (obj.down ▸ use) drop.down (tail.down R calls)⟩
    | _ => throw "reuse arguments"
  | _, _ => throw "reuse edge"

private def freshEdge {σ : Type} (tier : Bool) [mode : Mode] (a : WordSize) (m : Module) (names : List Name)
    (result : ImpureType) (J : Sites) (d : LCNF.FunDecl .impure)
    (resume : ∀ Θ b, sizeOf b ≤ sizeOf d.value → Memo σ (Checked tier a m names result J Θ b))
    (Γ : Context) (k : Code) :
    Memo σ (Checked tier a m names result ((d,Γ.length)::J) Γ k) := do
  match k with
  | .let e rest =>
    match rhs : e.value with
    | .ctor info args =>
      let ty ← require (ImpureType.ofExpr? e.type = some .object) "fresh receiver"
      let ref ← require info.isRef "fresh enum"
      let fits ← require (layoutFits a .leanC info) "fresh layout"
      let size ← require (args.size = info.size) "fresh arity"
      let ⟨Δ,pass⟩ ← get (arguments Γ (fields args.toList) args.toList) "fresh fields"
      let tail ← checkPrefix tier a m names result ((d,Γ.length)::J) (bind Δ e .object)
        e.fvarId ⟨info.size,info.usize,info.ssize⟩ rest (fun _ _ _ => throw "lost receiver")
        (fun b _ => do
          let jump ← reuseEdge tier a m names result J d Γ.length resume (bind Δ e .object) e.fvarId b
          return ⟨fun R calls => reuseFresh (jump.down R calls)⟩)
      return ⟨fun R calls => constructor_ok ty.down rhs ref.down fits.down size.down pass (tail.down R calls)⟩
    | _ => throw "reuse allocation"
  | _ => throw "reuse allocation"

private def OnEdge (tier : Bool) [mode : Mode] (a : WordSize) (m : Module) (names : List Name)
    (result : ImpureType) (J : Sites) (Γ : Context) (d : LCNF.FunDecl .impure)
    (x y : FVarId) (fast : Bool) (k : Code) (ls : Fields.LoanState) : Prop :=
  ∀ R : Assumptions a tier mode.closures mode.lax, CallRules R m names mode.applications →
    Fields.Edge R m result J Γ d x y fast k ls

private def demand : Code → List Nat
  | .oset _ j _ k => j :: demand k
  | _ => []

private def takeFields (fs : Fields.Facts) (x : FVarId) (Γ : Context) :
    (js : List Nat) → Except String {Δ // Fields.Take fs x js Γ Δ}
  | [] => pure ⟨Γ,.nil⟩
  | j :: rest => do
    let ⟨Δ,prev⟩ ← takeFields fs x Γ rest
    let fresh ← require (j ∉ rest) "slot opened twice"
    let ⟨f,hit⟩ ← get (fs.find? fun f => f.parent == x && f.origin.isSlot j) "unprojected slot"
    have mem := List.mem_of_find?_eq_some hit
    have hitEq : f.parent = x ∧ f.origin = .slot j := by
      have found := List.find?_some hit
      simp only [Bool.and_eq_true,beq_iff_eq] at found
      exact ⟨found.1,Fields.Origin.slot_of found.2⟩
    let ⟨(_,Θ),use⟩ ← get (access (.inc 0) f.name Δ) "moved field"
    return ⟨Θ,.cons prev fresh.down (by rw [← hitEq.1,← hitEq.2]; exact mem) use⟩

private def stores {σ : Type} (tier : Bool) [mode : Mode] (a : WordSize) (m : Module) (names : List Name)
    (result : ImpureType) (J : Sites) (d : LCNF.FunDecl .impure) (n : Nat)
    (resume : ∀ Θ b, sizeOf b ≤ sizeOf d.value → Memo σ (Checked tier a m names result J Θ b))
    (Γ : Context) (x : FVarId) (slots : List Nat) (k : Code) :
    Memo σ (∀ R : Assumptions a tier mode.closures mode.lax, CallRules R m names mode.applications →
      Fields.Opened R m result ((d,n)::J) Γ x slots k) := do
  match slots with
  | [] =>
    let edge ← reuseEdge tier a m names result J d n resume Γ x k
    return ⟨fun R calls => Fields.filled (edge.down R calls)⟩
  | j::js =>
    match k with
    | .oset y slot (.fvar z) rest =>
      let soft ← require (tier = true) "object update"
      let hit ← require (y = x ∧ slot = j) "unmatched open slot"
      let distinct ← require (j ∉ js) "duplicate open slot"
      let ⟨(u,after),use⟩ ← get (access .spend z Γ) "unowned object field"
      let ref ← require u.isObjectField "object representation"
      let ⟨(_, _),keep⟩ ← get (access .read x after) "lost open owner"
      let edge ← stores tier a m names result J d n resume after x js rest
      return ⟨fun R calls => by
        rw [hit.down.1,hit.down.2]
        exact Fields.fillSlot soft.down use ref.down keep distinct.down (edge.down R calls)⟩
    | _ => throw "open slot not filled"
termination_by slots

private def reserved : Code → List Nat
  | .let _ k | .dec (k := k) .. => reserved k
  | .jp _ (.cases cs) =>
    match cs.alts.find? (chooses (Reset.tag true)) with
    | some alt => demand alt.getCode
    | none => []
  | _ => []

private def checkUpdate {σ : Type} (tier : Bool) [mode : Mode] (a : WordSize) (m : Module) (names : List Name)
    (result : ImpureType) (J : Sites) (Γ : Context) (x y : FVarId) (fast : Bool) (slots : List Nat)
    (k : Code) (resume : ∀ Θ b, sizeOf b < sizeOf k → Memo σ (Checked tier a m names result J Θ b)) :
    Memo σ (∀ R : Assumptions a tier mode.closures mode.lax, CallRules R m names mode.applications →
      Fields.Update R m result J Γ x y fast slots k) := do
  let soft ← require (tier = true) "slot update"
  match k with
  | .let e rest =>
    let ⟨u,ty⟩ ← get (ImpureType.ofExpr? e.type) "update result"
    let nx ← require (e.fvarId ≠ x) "shadowed token"
    let ny ← require (e.fvarId ≠ y) "shadowed flag"
    let next := fun Δ => checkUpdate tier a m names result J Δ x y fast slots rest
      (fun Θ b _ => resume Θ b (by simp; omega))
    match rhs : e.value with
    | .lit l =>
      let fit ← require (fits (literalType a l) u) "literal representation"
      let small ← require (Check.mayHeap (literalType a l) = false) "heap literal"
      let tail ← next (bind Γ e (literalType a l))
      return ⟨fun R calls => Fields.immediate soft.down ty fit.down (literal_ok rhs) small.down
        nx.down ny.down (tail.down R calls)⟩
    | .fap f args =>
      let ⟨decl,hit⟩ ← get (m.program.findDecl? f) "unknown callee"
      let ⟨t,repr⟩ ← get (ImpureType.ofExpr? decl.type) "import type"
      let reg ← require ((m.metaOf f).initClass = .regular) "initializer"
      let ne ← require (decl.params.isEmpty = false) "nullary import"
      let unique ← require (decl.params.toList.map (·.fvarId)).Nodup "duplicate parameter"
      let value ← require ((t == .erased || t == .void) = false) "void import"
      let mode ← require ((m.metaOf f).resultMode = .owned) "borrowed import result"
      let fit ← require (edgeFits tier t u) "import result"
      let ⟨Δ,pass⟩ ← get (arguments Γ (callSignature tier decl.params.toList) args.toList)
        "import arguments"
      let hold ← require (fast → slots ≠ []) "call with an unreserved token"
      let ⟨survivors,protect⟩ ← get (if slots == [] then some Δ else (access .spend x Δ).map Prod.snd)
        "open receiver passed to callee"
      let kept ← require (held survivors decl.params.toList args.toList) "borrowed open field"
      match kind : decl.value with
      | .extern attr =>
        let leaf ← require (isPanicCore f attr = false) "panicCore"
        let tail ← next (bind Δ e (boundType t u))
        return ⟨fun R calls => Fields.send soft.down hold.down rhs ty
          ⟨hit,reg.down,ne.down,repr,⟨_,kind,leaf.down⟩,unique.down,value.down,mode.down⟩
          fit.down pass protect kept.down nx.down ny.down (tail.down R calls)⟩
      | .code body =>
        let all ← require (decl.params.toList.all (·.borrow)) "owned helper parameters"
        let proof ← checkSimpleWalk tier a m t (parameters decl.params.toList) body
        let tail ← next (bind Δ e (boundType t u))
        return ⟨fun R calls => Fields.sendAt soft.down hold.down rhs ty hit
          (fun i => Walk.simpleFrameInvokeAt (Fields.mask i slots) hit reg.down ne.down repr kind
            all.down (proof.down (Fields.mask i slots) R))
          ne.down all.down fit.down pass protect kept.down nx.down ny.down (tail.down R calls)⟩
    | _ => throw "update effect"
  | .dec z 1 check false none rest =>
    let ⟨(t,Δ),use⟩ ← get (access .spend z Γ) "release without ownership"
    let valid ← require (rcType t check) "release representation"
    let hold ← require (fast → slots ≠ []) "release with an unreserved token"
    let keep ← require (slots = [] ∨ (access .spend x Δ).isSome) "open receiver released"
    let tail ← checkUpdate tier a m names result J Δ x y fast slots rest
      (fun Θ b _ => resume Θ b (by simp; omega))
    return ⟨fun R calls => Fields.drop soft.down hold.down use valid.down (by
      intro h
      obtain ⟨⟨_,_⟩,ev⟩ := Option.isSome_iff_exists.mp (keep.down.resolve_left h)
      exact ⟨_,_,ev⟩) (tail.down R calls)⟩
  | .jp d (.cases cs) =>
    let same ← require (cs.discr = y) "reuse discriminator"
    let ⟨(_, _),use⟩ ← get (access .read y Γ) "missing flag"
    have lt : sizeOf d.value < sizeOf (LCNF.Code.jp d (.cases cs)) := by
      cases d; simp [LCNF.FunDecl.value]; omega
    let more := fun Θ b h => resume Θ b (Nat.lt_of_le_of_lt h lt)
    match fast with
    | true =>
      let ⟨b,pick,_⟩ ← arm cs true
      let proof ← stores tier a m names result J d Γ.length more Γ x slots b
      return ⟨fun R calls => Fields.declare (Fields.choose same.down use pick
        (fun _ => proof.down R calls) (by simp))⟩
    | false =>
      let ⟨b,pick,_⟩ ← arm cs false
      let proof ← freshEdge tier a m names result J d more Γ b
      return ⟨fun R calls => Fields.declare (Fields.choose same.down use pick
        (by simp) (fun _ => proof.down R calls))⟩
  | _ => throw "open slot escape"
termination_by sizeOf k
decreasing_by all_goals simp <;> omega

private def resetArm {σ : Type} (tier : Bool) [mode : Mode] (a : WordSize) (m : Module) (names : List Name)
    (result : ImpureType) (J : Sites) (Δ : Context) (tok flag : Param) (fast : Bool) (k : Code)
    (resume : ∀ Θ b, sizeOf b < sizeOf k → Memo σ (Checked tier a m names result J Θ b)) :
    Memo σ (∀ R : Assumptions a tier mode.closures mode.lax,
      CallRules R m names mode.applications →
        Reset.Consumer R m result J Δ tok flag fast k) := do
  match k with
  | .cases cs =>
    let same ← require (cs.discr = flag.fvarId) "reset consumer flag"
    let ⟨b,pick,lt⟩ ← arm cs fast
    let here ← resume (Reset.ctx tok flag fast Δ) b lt
    return ⟨fun R calls => Reset.consume same.down pick (here.down R calls)⟩
  | b =>
    let ne ← require (flag.fvarId ≠ tok.fvarId) "duplicate reset parameter"
    let proof ← checkUpdate tier a m names result J (Reset.ctx tok flag fast Δ)
      tok.fvarId flag.fvarId fast [] b resume
    return ⟨fun R calls => Fields.closedToken ne.down (proof.down R calls)⟩

private def slowEdge {σ : Type} (tier : Bool) [mode : Mode] (a : WordSize) (m : Module) (names : List Name)
    (result : ImpureType) (J : Sites) (Γ : Context) (d : LCNF.FunDecl .impure)
    (x y : FVarId) (tok flag : Param) (params : d.params = #[tok,flag])
    (tokenTy : ImpureType.ofExpr? tok.type = some .tobject)
    (flagTy : ImpureType.ofExpr? flag.type = some (.scalar .uint8)) (diff : y ≠ x)
    (resume : ∀ Θ b, sizeOf b < sizeOf d.value → Memo σ (Checked tier a m names result J Θ b))
    (ls : Fields.LoanState) (k : Code) : Memo σ (OnEdge tier a m names result J Γ d x y false k ls) := do
  match k with
  | .inc z (n+1) check false rest =>
    let ne ← require (y ≠ z) "shadowed field"
    let ⟨(t,Δ),use⟩ ← get (access (.inc n) z Γ) "retain after move"
    let valid ← require (rcType t check) "field retain representation"
    let tail ← slowEdge tier a m names result J Δ d x y tok flag params tokenTy flagTy diff resume ls.forget rest
    return ⟨fun R calls => Fields.pay ne.down use valid.down (tail.down R calls)⟩
  | b =>
    let ⟨check,slow⟩ ← matchSlow d.fvarId x y b
    let ⟨(t,Δ),use⟩ ← get (access .spend x (Fields.close ls.depth Γ)) "unowned reset"
    let obj ← require (t = .object) "reset representation"
    let tail ← resetArm tier a m names result J Δ tok flag false d.value resume
    return ⟨fun R calls => by
      rw [slow]
      exact Fields.release params tokenTy flagTy diff (obj.down ▸ use) (tail.down R calls)⟩

private def pendingStore {σ : Type} (tier : Bool) [mode : Mode] (a : WordSize) (m : Module) (names : List Name)
    (result : ImpureType) (J : Sites) (Δ : Context) (tok flag : Param) (slots : List Nat) (k : Code)
    (resume : ∀ Θ b, sizeOf b < sizeOf k → Memo σ (Checked tier a m names result J Θ b)) :
    Memo σ (∀ R : Assumptions a tier mode.closures mode.lax, CallRules R m names mode.applications →
      Fields.PendingStore R m result J Δ tok flag slots k) := do
  let occupied ← require (slots ≠ []) "empty reservation"
  let ne ← require (flag.fvarId ≠ tok.fvarId) "shadowed token"
  let proof ← checkUpdate tier a m names result J (Reset.ctx tok flag true Δ)
    tok.fvarId flag.fvarId true slots k resume
  return ⟨fun R calls => Fields.openToken occupied.down ne.down (proof.down R calls)⟩

private def fastEdge {σ : Type} (tier : Bool) [mode : Mode] (a : WordSize) (m : Module) (names : List Name)
    (result : ImpureType) (J : Sites) (Γ : Context) (d : LCNF.FunDecl .impure)
    (x y : FVarId) (tok flag : Param) (params : d.params = #[tok,flag])
    (tokenTy : ImpureType.ofExpr? tok.type = some .tobject)
    (flagTy : ImpureType.ofExpr? flag.type = some (.scalar .uint8)) (diff : y ≠ x)
    (resume : ∀ Θ b, sizeOf b < sizeOf d.value → Memo σ (Checked tier a m names result J Θ b))
    (ls : Fields.LoanState) (k : Code) : Memo σ (OnEdge tier a m names result J Γ d x y true k ls) := do
  let ⟨(t,Δ),use⟩ ← get (access .spend x (Fields.close ls.depth Γ)) "unowned reset"
  let obj ← require (t = .object) "reset representation"
  match k with
  | .let e (.dec z 1 check false none rest) =>
    match rhs : e.value with
    | .oproj j src =>
      let soft ← require (tier = true) "slot release"
      let same ← require (src = x ∧ z = e.fvarId) "unmatched release"
      let nx ← require (e.fvarId ≠ x) "shadowed token"
      let ny ← require (e.fvarId ≠ y) "shadowed flag"
      let ⟨u,ty⟩ ← get (ImpureType.ofExpr? e.type) "field type"
      let small ← require (u ≠ .erased ∧ u ≠ .void) "erased projection"
      let valid ← require (rcType u check) "field release representation"
      let jump ← matchJump d.fvarId x y true rest
      let tail ← pendingStore tier a m names result J Δ tok flag [j] d.value resume
      return ⟨fun R calls => by
        rw [same.down.2,jump.down]
        exact Fields.replace soft.down params tokenTy flagTy diff (obj.down ▸ use)
          (same.down.1 ▸ rhs) ty small.down valid.down nx.down ny.down (tail.down R calls)⟩
    | _ => throw "open field"
  | b =>
    let fast ← matchJump d.fvarId x y true b
    let slots := reserved d.value
    if needed : slots ≠ [] then
      let ⟨taken,plan⟩ ← takeFields ls.facts x Γ slots
      let ⟨(_,after),spend⟩ ← get (access .spend x (Fields.close ls.depth taken)) "unowned receiver"
      let soft ← require (tier = true) "transfer"
      let body ← pendingStore tier a m names result J after tok flag slots d.value resume
      return ⟨fun R calls => by
        rw [fast.down]
        exact Fields.transfer soft.down params tokenTy flagTy diff plan needed spend (body.down R calls)⟩
    let tail ← resetArm tier a m names result J Δ tok flag true d.value resume
    return ⟨fun R calls => by
      rw [fast.down]
      exact Fields.exclusive params tokenTy flagTy diff (obj.down ▸ use) (tail.down R calls)⟩

private def WithFields (tier : Bool) [mode : Mode] (a : WordSize) (m : Module) (names : List Name)
    (result : ImpureType) (J : Sites) (Γ : Context) (ls : Fields.LoanState) (k : Code) : Prop :=
  ∀ R : Assumptions a tier mode.closures mode.lax, CallRules R m names mode.applications →
    Fields.Segment R m result J Γ k ls

private def loanStep : Code → Bool
  | .let e _ =>
    match e.value with
    | .oproj .. | .uproj .. | .sproj .. | .unbox .. => true
    | _ => false
  | .inc _ (_+1) _ false _ => true
  | _ => false

/-- An import that runs to its reply and lends nothing. -/
private def leafImport (m : Module) (f : Name) : Bool :=
  match m.program.findDecl? f with
  | some d => !d.params.isEmpty && (m.metaOf f).initClass = .regular && (m.metaOf f).resultMode = .owned &&
    (match d.value with | .extern attr => !isPanicCore f attr | _ => false) &&
    (ImpureType.ofExpr? d.type).any fun t => !(t == .erased || t == .void)
  | none => false

/-- A call of an import that lends its result. -/
private def lendingStep (m : Module) : Code → Bool
  | .let e _ =>
    match e.value with
    | .fap f _ => (m.metaOf f).resultMode == .borrowed
    | _ => false
  | _ => false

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

/-- Further steps that keep the loans whose parents are still held. -/
private def longStep (m : Module) : Code → Bool
  | .let e _ =>
    match e.value with
    | .lit _ | .box .. => true
    | .erased => ImpureType.ofExpr? e.type != some .tagged
    | .ctor info _ => !info.isRef
    | .fap f _ => leafImport m f
    | _ => false
  | .cases _ => true
  | .dec _ 1 _ _ _ _ => true
  | .inc _ _ _ true _ => true
  | _ => false

private theorem armSize {cs : LCNF.Cases .impure} {alt : LCNF.Alt .impure} (mem : alt ∈ cs.alts.toList) :
    sizeOf alt.getCode < sizeOf (LCNF.Code.cases cs) := by
  have sm := List.sizeOf_lt_of_mem mem
  have lt : sizeOf alt.getCode < sizeOf alt := by cases alt <;> simp [LCNF.Alt.getCode] <;> omega
  rcases cs with ⟨_,_,_,⟨alts⟩⟩; simp_all [LCNF.Cases.alts] <;> omega

private def eachArm {σ : Type} {P : LCNF.Alt .impure → Prop} : (alts : List (LCNF.Alt .impure)) →
    (∀ alt ∈ alts, Memo σ (P alt)) → Memo σ (∀ alt ∈ alts, P alt)
  | [], _ => pure ⟨by simp⟩
  | alt :: rest, check => do
    let here ← check alt (by simp)
    let more ← eachArm rest fun arm mem => check arm (by simp [mem])
    return ⟨by
      intro arm mem
      rcases List.mem_cons.mp mem with rfl | mem
      · exact here.down
      · exact more.down arm mem⟩

/-- Follow a full sequence of field reads and retains, and with `loans` also
the steps that keep what the parents of the loans still hold. At a reset, try
the correlated successors before falling back to the ordinary join rules. -/
private def continueFields {σ : Type} (tier : Bool) [mode : Mode] (a : WordSize) (m : Module) (names : List Name)
    (result : ImpureType) (J : Sites) (Γ : Context) (ls : Fields.LoanState) (k : Code)
    (soft : tier = true)
    (keep : Unit → Memo σ (WithFields tier a m names result J Γ ls k))
    (resume : Unit → Memo σ (Checked tier a m names result J (Fields.close ls.depth Γ) k)) :
    Memo σ (WithFields tier a m names result J Γ ls k) := do
  if loanStep k || mode.loans && longStep m k || mode.reads && lendingStep m k then return ← keep ()
  if k matches .jp .. then
    if let some proof ← attempt (keep ()) then return proof
  let tail ← resume ()
  return Cert.mk (fun R calls => Fields.finish (ls := ls) soft (tail.down R calls))

private def checkFields {σ : Type} (tier : Bool) [mode : Mode] (a : WordSize) (m : Module) (names : List Name)
    (result : ImpureType) (J : Sites) (Γ : Context) (ls : Fields.LoanState) (k : Code)
    (resume : ∀ Θ b, sizeOf b < sizeOf k → Memo σ (Checked tier a m names result J Θ b)) :
    Memo σ (WithFields tier a m names result J Γ ls k) := do
  let soft ← require (tier = true) "field loan"
  match k with
  | .let e rest =>
    let ⟨t,ty⟩ ← get (ImpureType.ofExpr? e.type) "field type"
    let next := fun Δ loans => continueFields tier a m names result J Δ loans rest soft.down
      (fun _ => checkFields tier a m names result J Δ loans rest
        (fun Θ b _ => resume Θ b (by simp; omega)))
      (fun _ => resume _ rest (by simp <;> omega))
    let scalarView := fun (x : FVarId) (rhs : ScalarRead e x) => do
      let ⟨(_, _),use⟩ ← get (access .read x Γ) "read after move"
      match ht : t with
      | .scalar st =>
        let tail ← next (bind Γ e (.scalar st)) (ls.push e.fvarId)
        pure (⟨fun R calls => Fields.scalar soft.down rhs (ht ▸ ty) use (tail.down R calls)⟩ :
          Cert (WithFields tier a m names result J Γ ls (.let e rest)))
      | _ => throw "scalar field"
    match rhs : e.value with
    | .oproj i x =>
      let valid ← require (t ≠ .erased ∧ t ≠ .void) "erased projection"
      let ⟨(_, _),use⟩ ← get (access .read x Γ) "projection after move"
      let fresh ← require (e.fvarId ≠ x) "shadowed parent"
      let tail ← next (⟨e.fvarId,t,.loan⟩::Γ) (ls.project x i e.fvarId)
      return ⟨fun R calls => Fields.project soft.down rhs ty valid.down use fresh.down (tail.down R calls)⟩
    | .uproj i x => scalarView x (.inl ⟨i,rhs⟩)
    | .sproj i off x => scalarView x (.inr (.inl ⟨i,off,rhs⟩))
    | .unbox x => scalarView x (.inr (.inr rhs))
    | .lit l =>
      let fit ← require (fits (literalType a l) t) "let representation"
      let tail ← next (bind Γ e (literalType a l)) (ls.push e.fvarId)
      return ⟨fun R calls => Fields.produce ty fit.down (literal_ok rhs) (tail.down R calls)⟩
    | .erased =>
      let fit ← require (fits .erased t) "let representation"
      let tail ← next (bind Γ e .erased) (ls.push e.fvarId)
      return ⟨fun R calls => Fields.produce ty fit.down (erased_ok rhs) (tail.down R calls)⟩
    | .ctor info args =>
      let ref ← require (info.isRef = false) "field effect"
      let layout ← require (layoutFits a .leanC info) "constructor layout"
      let size ← require (args.size = info.size) "constructor size"
      let fit ← require (fits .tagged t) "let representation"
      let tail ← next (bind Γ e .tagged) (ls.push e.fvarId)
      return ⟨fun R calls => Fields.produce ty fit.down (enum_ok rhs ref.down layout.down size.down)
        (tail.down R calls)⟩
    | .box b x =>
      let ⟨(v,_Δ),ev⟩ ← get (access .read x Γ) "box operand"
      match v with
      | .scalar st =>
        let repr ← require (ImpureType.ofExpr? b = some (.scalar st)) "box representation"
        let fit ← require (fits (boxType a st) t) "let representation"
        let tail ← next (bind Γ e (boxType a st)) (ls.push e.fvarId)
        return ⟨fun R calls => Fields.produce ty fit.down (box_ok rhs repr.down ev) (tail.down R calls)⟩
      | _ => throw "box type"
    | .fap f args =>
      if mode.reads && (m.metaOf f).resultMode == .borrowed then
        let ⟨(d,_,r),lending⟩ ← checkLending m f
        let same ← require (r = t) "import result"
        let ⟨Δ,paid⟩ ← get (arguments Γ (callSignature tier d.params.toList) args.toList) "call arguments"
        let calm ← require (Δ = Γ) "owned argument of a borrowing read"
        let fresh ← require (Fields.unshadowed args e.fvarId = true) "shadowed parent"
        let tail ← next (⟨e.fvarId,t,.loan⟩::Γ) (ls.lend Γ f args e.fvarId)
        return ⟨fun R calls => Fields.lend soft.down rhs ty lending.found lending.kind lending.regular
          lending.nonempty (same.down ▸ lending.result) lending.unique lending.leaf
          (same.down ▸ lending.value) lending.mode (calm.down ▸ paid) fresh.down (tail.down R calls)⟩
      let ⟨d,found⟩ ← get (m.program.findDecl? f) "unknown callee"
      let ⟨r,repr⟩ ← get (ImpureType.ofExpr? d.type) "callee type"
      match kind : d.value with
      | .code _ => throw "field effect"
      | .extern attr =>
        let _ ← require (f ∈ names) "unchecked callee"
        let reg ← require ((m.metaOf f).initClass = .regular) "initializer"
        let ne ← require (d.params.isEmpty = false) "nullary import"
        let unique ← require (d.params.toList.map (·.fvarId)).Nodup "duplicate parameter"
        let leaf ← require (isPanicCore f attr = false) "panicCore"
        let value ← require ((r == .erased || r == .void) = false) "void import"
        let own ← require ((m.metaOf f).resultMode = .owned) "borrowed import result"
        let free ← require ((tier || unconditioned a f (m.metaOf f).publicIO) = true) "typed primitive"
        let fit ← require (edgeFits tier r t) "call representation"
        let ⟨Δ,pass⟩ ← get (arguments Γ (callSignature tier d.params.toList) args.toList) "call arguments"
        let Θ := Fields.refresh ls.depth ls.facts Δ
        let kept ← require (held Θ d.params.toList args.toList) "loan across move"
        let tail ← next (bind Θ e (boundType r t)) ((ls.keep Θ).push e.fvarId)
        return ⟨fun R calls => Fields.ask found reg.down ne.down repr kind unique.down leaf.down value.down
          own.down free.down rhs ty fit.down pass kept.down (tail.down R calls)⟩
    | _ => throw "field effect"
  | .inc x (n+1) check false rest =>
    let ⟨(t,Δ),use⟩ ← get (access (.inc n) x Γ) "retain after move"
    let valid ← require (rcType t check) "retain representation"
    let tail ← continueFields tier a m names result J Δ ls rest soft.down
      (fun _ => checkFields tier a m names result J Δ ls rest
        (fun Θ b _ => resume Θ b (by simp; omega)))
      (fun _ => resume _ rest (by simp))
    return ⟨fun R calls => Fields.retain use valid.down (tail.down R calls)⟩
  | .dec x 1 check false count rest =>
    let ⟨(t,Δ),use⟩ ← get (access .spend x Γ) "release without ownership"
    let valid ← require (rcType t check) "release representation"
    let Θ := Fields.refresh ls.depth ls.facts Δ
    let tail ← continueFields tier a m names result J Θ ls rest soft.down
      (fun _ => checkFields tier a m names result J Θ ls rest
        (fun Ξ b _ => resume Ξ b (by simp; omega)))
      (fun _ => resume _ rest (by simp <;> omega))
    return ⟨fun R calls => Fields.spend soft.down use valid.down (tail.down R calls)⟩
  | .inc x n check true rest =>
    let tail ← continueFields tier a m names result J Γ ls rest soft.down
      (fun _ => checkFields tier a m names result J Γ ls rest
        (fun Θ b _ => resume Θ b (by simp; omega)))
      (fun _ => resume _ rest (by simp <;> omega))
    return ⟨fun R calls => Fields.idle soft.down (.inl ⟨x,n,check,rfl⟩) (tail.down R calls)⟩
  | .dec x 1 check true count rest =>
    let tail ← continueFields tier a m names result J Γ ls rest soft.down
      (fun _ => checkFields tier a m names result J Γ ls rest
        (fun Θ b _ => resume Θ b (by simp; omega)))
      (fun _ => resume _ rest (by simp <;> omega))
    return ⟨fun R calls => Fields.idle soft.down (.inr ⟨x,check,count,rfl⟩) (tail.down R calls)⟩
  | .cases cs =>
    let ⟨(_, _),use⟩ ← get (access .read cs.discr Γ) "branch after move"
    let arms ← eachArm cs.alts.toList fun alt mem =>
      have lt : sizeOf alt.getCode < sizeOf (LCNF.Code.cases cs) := armSize mem
      continueFields tier a m names result J (Γ.arm cs.discr alt) ls alt.getCode soft.down
        (fun _ => checkFields tier a m names result J (Γ.arm cs.discr alt) ls alt.getCode
          (fun Θ b h => resume Θ b (Nat.lt_trans h lt)))
        (fun _ => resume _ alt.getCode lt)
    return ⟨fun R calls => Fields.distinguish soft.down use fun alt mem => arms.down alt mem R calls⟩
  | .jp d (.let e (.cases cs)) =>
    have lt : sizeOf d.value < sizeOf (LCNF.Code.jp d (.let e (.cases cs))) := by
      cases d; simp [LCNF.FunDecl.value]; omega
    let cont := fun Θ b h => resume Θ b (Nat.lt_trans h lt)
    match ps : d.params.toList, rhs : e.value with
    | [tok,flag], .isShared x =>
      let tokenTy ← require (ImpureType.ofExpr? tok.type = some .tobject) "reset token"
      let flagTy ← require (ImpureType.ofExpr? flag.type = some (.scalar .uint8)) "reset flag"
      let ty ← require (ImpureType.ofExpr? e.type = some (.scalar .uint8)) "sharing result"
      let diff ← require (e.fvarId ≠ x) "shadowed reset owner"
      let name ← require (cs.discr = e.fvarId) "reset discriminator"
      let ⟨b,yes,_⟩ ← arm cs true
      let ⟨c,no,_⟩ ← arm cs false
      let ⟨(_, _),read⟩ ← get (access .read x Γ) "reset after move"
      have pair : d.params = #[tok,flag] := by rw [asList d.params,ps]
      let left ← fastEdge tier a m names result J Γ d x e.fvarId tok flag pair
        tokenTy.down flagTy.down diff.down cont ls b
      let right ← slowEdge tier a m names result J Γ d x e.fvarId tok flag pair
        tokenTy.down flagTy.down diff.down cont ls.forget c
      return ⟨fun R calls => Fields.split soft.down rhs ty.down name.down read yes no
        (left.down R calls) (right.down R calls)⟩
    | _, _ => throw "reset signature"
  | _ => throw "field loan"
termination_by sizeOf k
decreasing_by all_goals first | exact lt | (simp <;> omega)

mutual
def checkCode (tier : Bool) [mode : Mode] (a : WordSize) (m : Module) (names : List Name) (result : ImpureType)
    (J : Sites) (plans : Plans tier a m names result J) (Γ : Context) : (k : Code) → Memo (Cache tier a m names result J) (Checked tier a m names result J Γ k)
  | .let d k => do
    if let .oproj .. := d.value then
      let _ ← require (tier = true) "object projection"
      let proof ← checkFields tier a m names result J Γ {} (.let d k)
        (fun Δ rest _ => checkCode tier a m names result J plans Δ rest)
      return ⟨fun R calls => Fields.enter (proof.down R calls)⟩
    if mode.reads && lendingStep m (.let d k) then
      let proof ← checkFields tier a m names result J Γ {} (.let d k)
        (fun Δ rest _ => checkCode tier a m names result J plans Δ rest)
      return ⟨fun R calls => Fields.enter (proof.down R calls)⟩
    checkLet tier a m names result J Γ d k
      (fun Δ rest _ => checkCode tier a m names result J plans Δ rest)
  | .return x => do
    let ⟨Γ,ends⟩ := settled tier mode.constants [.fvar x] Γ.length Γ
    let ⟨(t,Δ),use⟩ ← get (access .spend x Γ) "return without ownership"
    let fit ← require (edgeFits tier t result) "return type"
    let done ← require (spent Δ) "outstanding shares"
    return ⟨fun _ _ => ends.body (ret use fit.down done.down)⟩
  | .inc x (n+1) check false k => do
    let ⟨(t,Δ),use⟩ ← get (access (.inc n) x Γ) "retain after move"
    let valid ← require (rcType t check) "retain representation"
    let tail ← checkCode tier a m names result J plans Δ k
    return ⟨fun R calls => inc use valid.down (tail.down R calls)⟩
  | .dec x 1 check false none k => do
    let ⟨(t,Δ),use⟩ ← get (access .spend x Γ) "release without ownership"
    let valid ← require (rcType t check) "release representation"
    let tail ← checkCode tier a m names result J plans Δ k
    return ⟨fun R calls => dec use valid.down (tail.down R calls)⟩
  | .dec x 1 check false (some n) k => do
    let soft ← require (tier = true) "sized release"
    let ⟨(t,Δ),use⟩ ← get (access .spend x Γ) "release without ownership"
    let valid ← require (rcType t check) "release representation"
    let tail ← checkCode tier a m names result J plans Δ k
    return ⟨fun R calls => sized soft.down use valid.down (tail.down R calls)⟩
  | .inc x n check true k => do
    let soft ← require (tier = true) "persistent RC"
    let tail ← checkCode tier a m names result J plans Γ k
    return ⟨fun R calls => skipped soft.down (.inl ⟨x,n,check,rfl⟩) (tail.down R calls)⟩
  | .dec x 1 check true count k => do
    let soft ← require (tier = true) "persistent RC"
    let tail ← checkCode tier a m names result J plans Γ k
    return ⟨fun R calls => skipped soft.down (.inr ⟨x,check,count,rfl⟩) (tail.down R calls)⟩
  | .inc .. | .dec .. => throw "RC count"
  | .jp d k => do
    if let some proof ← attempt (checkFields tier a m names result J Γ {} (.jp d k)
        (fun Δ rest _ => checkCode tier a m names result J plans Δ rest)) then
      return ⟨fun R calls => Fields.enter (proof.down R calls)⟩
    let more := addPlan plans d Γ.length fun Δ => checkCode tier a m names result J plans Δ d.value
    let tail ← scopedJoin (checkCode tier a m names result ((d,Γ.length)::J) more Γ k)
    return ⟨fun R calls => declareJoin (tail.down R calls)⟩
  | .jmp j args => do
    let ⟨(d,n,L),ev⟩ ← get (site j J) "jump target"
    let ⟨Γ,ends⟩ := settled tier mode.constants args.toList (Γ.length - n) Γ
    let ps := specializeParams d.params.toList args.toList
    let owned ← require (unborrowed ps) "borrowed join parameter"
    let ⟨Δ,pass⟩ ← get (arguments Γ (callSignature tier ps) args.toList) "jump arguments"
    let drop ← require (spent (Δ.take (Δ.length - n))) "leaked jump locals"
    let proof ← plans j d n L ev (parameters ps (Δ.drop (Δ.length - n)))
    return ⟨fun R calls => ends.body (jump ev owned.down pass drop.down (proof.down R calls))⟩
  | .cases cs => do
    let ⟨(t,_),use⟩ ← get (access .read cs.discr Γ) "branch after move"
    let cover ← require (tier = true ∨ covers t cs.alts) "data-dependent cases"
    if mode.narrow then
      let arms ← checkNarrowed tier a m names result J plans Γ cs.discr cs.alts.toList
      return ⟨fun R calls => branchNarrow use cover.down (fun alt mem => arms.down alt mem R calls)⟩
    let arms ← checkArms tier a m names result J plans Γ cs.alts.toList
    return ⟨fun R calls => branch use cover.down (fun alt mem => arms.down alt mem R calls)⟩
  | .unreach _ => do
    let soft ← require (tier = true) "unreachable"
    return ⟨fun _ _ => unreachable_ok soft.down⟩
  | .oset .. | .uset .. | .sset .. | .del .. | .setTag .. => throw "destructive update"

termination_by k => sizeOf k
decreasing_by
  all_goals simp_all <;> try omega
  all_goals first
    | cases d; simp_all [LCNF.FunDecl.value] <;> omega
    | rcases cs with ⟨_,_,_,⟨alts⟩⟩; simp_all [LCNF.Cases.alts]; omega

def checkArms (tier : Bool) [mode : Mode] (a : WordSize) (m : Module) (names : List Name) (result : ImpureType)
    (J : Sites) (plans : Plans tier a m names result J) (Γ : Context) :
    (alts : List (LCNF.Alt .impure)) →
    Memo (Cache tier a m names result J) (∀ alt ∈ alts, Checked tier a m names result J Γ alt.getCode)
  | [] => pure ⟨by simp⟩
  | alt :: rest => do
    let here ← checkCode tier a m names result J plans Γ alt.getCode
    let more ← checkArms tier a m names result J plans Γ rest
    return ⟨by
      intro arm mem
      rcases List.mem_cons.mp mem with rfl | mem
      · exact here.down
      · exact more.down arm mem⟩
termination_by xs => sizeOf xs
decreasing_by
  all_goals first | omega | cases alt <;> simp [LCNF.Alt.getCode] <;> omega

/-- As `checkArms`, in the context that each arm gives. -/
def checkNarrowed (tier : Bool) [mode : Mode] (a : WordSize) (m : Module) (names : List Name) (result : ImpureType)
    (J : Sites) (plans : Plans tier a m names result J) (Γ : Context) (x : FVarId) :
    (alts : List (LCNF.Alt .impure)) →
    Memo (Cache tier a m names result J) (∀ alt ∈ alts, Checked tier a m names result J (Γ.arm x alt) alt.getCode)
  | [] => pure ⟨by simp⟩
  | alt :: rest => do
    let here ← checkCode tier a m names result J plans (Γ.arm x alt) alt.getCode
    let more ← checkNarrowed tier a m names result J plans Γ x rest
    return ⟨by
      intro arm mem
      rcases List.mem_cons.mp mem with rfl | mem
      · exact here.down
      · exact more.down arm mem⟩
termination_by xs => sizeOf xs
decreasing_by
  all_goals first | omega | cases alt <;> simp [LCNF.Alt.getCode] <;> omega
end



def runCodeCheck (tier : Bool) [mode : Mode] (a : WordSize) (m : Module) (names : List Name) (result : ImpureType)
    (Γ : Context) (k : Code) : CheckResult (Checked tier a m names result [] Γ k) :=
  (checkCode tier a m names result [] noPlans Γ k).run' ()

/-- Check a body for a certificate with closures. The wider rules are tried
first without the representation of case scrutinees and then with it. A narrower
type can reject a body, so the first attempt keeps what it accepted. The further
attempts also let an object built in place enter any join body. The third
attempt also keeps the loans of fields beyond a sequence of reads, and the next
one also reads through imports with a borrowed result. The last one also binds
constants with spare shares. -/
def runClosures (app wide lax : Bool) (a : WordSize) (m : Module) (names : List Name)
    (result : ImpureType) (Γ : Context) (k : Code) :
    CheckResult (Checked (mode := ⟨true,app,wide,lax,false,false,false,false,false⟩) true a m names result [] Γ k) :=
  match runCodeCheck (mode := ⟨true,app,wide,lax,false,false,false,false,false⟩) true a m names result Γ k with
  | .ok proof => .ok proof
  | .error why =>
    if wide then
      match runCodeCheck (mode := ⟨true,app,wide,lax,true,false,false,true,false⟩) true a m names result Γ k with
      | .ok proof => .ok ⟨proof.down⟩
      | .error _ =>
        match runCodeCheck (mode := ⟨true,app,wide,lax,true,true,false,true,false⟩) true a m names result Γ k with
        | .ok proof => .ok ⟨proof.down⟩
        | .error _ =>
          match runCodeCheck (mode := ⟨true,app,wide,lax,true,true,true,true,false⟩) true a m names result Γ k with
          | .ok proof => .ok ⟨proof.down⟩
          | .error _ =>
            match runCodeCheck (mode := ⟨true,app,wide,lax,true,true,true,true,true⟩) true a m names result Γ k with
            | .ok proof => .ok ⟨proof.down⟩
            | .error why => .error why
    else .error why

/-- The further attempts lose no body. -/
theorem runClosures_of_plain {a : WordSize} {m : Module} {app wide lax : Bool} {names : List Name} {result : ImpureType}
    {Γ : Context} {k : Code} {proof}
    (plain : runCodeCheck (mode := ⟨true,app,wide,lax,false,false,false,false,false⟩) true a m names result Γ k = .ok proof) :
    runClosures app wide lax a m names result Γ k = .ok proof := by
  simp [runClosures,plain]

/-- Without the wider rules there is no further attempt. -/
theorem runClosures_plain {a : WordSize} {m : Module} {app lax : Bool} {names : List Name} {result : ImpureType}
    {Γ : Context} {k : Code} :
    runClosures app false lax a m names result Γ k =
      runCodeCheck (mode := ⟨true,app,false,lax,false,false,false,false,false⟩) true a m names result Γ k := by
  unfold runClosures
  split <;> simp_all

/-- Traversals preserve the sponsoring paths of borrowed fields across
self calls, leaf imports and releases of independently owned results. -/
def Walking (tier : Bool) [mode : Mode] (a : WordSize) (m : Module) (f : Name) (d : Decl) (result : ImpureType)
    (Γ : Context) (k : Code) : Prop :=
  ∀ R : Assumptions a tier mode.closures mode.lax, Walk.Segment R m f d result Γ k

mutual
def checkWalk (tier : Bool) [mode : Mode] (a : WordSize) (m : Module) (f : Name) (d : Decl) (result : ImpureType)
    (found : m.program.findDecl? f = some d) (all : d.params.toList.all (·.borrow))
    (nonempty : d.params.isEmpty = false) (soft : tier = true) (Γ : Context) :
    (k : Code) → CheckResult (Walking tier a m f d result Γ k)
  | .cases cs => do
    let ⟨(_, _),use⟩ ← get (access .read cs.discr Γ) "branch after move"
    let arms ← walkArms tier a m f d result found all nonempty soft Γ cs.alts.toList
    return ⟨fun R => Walk.choose soft use fun alt mem => arms.down alt mem R⟩
  | .let e k => do
    let ⟨u,ty⟩ ← get (ImpureType.ofExpr? e.type) "traversal let type"
    let next := fun Δ => checkWalk tier a m f d result found all nonempty soft Δ k
    let scalarView := fun (x : FVarId) (rhs : ScalarRead e x) => do
      let ⟨(_, _),use⟩ ← get (access .read x Γ) "read after move"
      match ht : u with
      | .scalar st =>
        let tail ← next (bind Γ e (.scalar st))
        pure (⟨fun R => Walk.scalar soft rhs (ht ▸ ty) use (tail.down R)⟩ :
          Cert (Walking tier a m f d result Γ (.let e k)))
      | _ => throw "scalar field"
    match rhs : e.value with
    | .oproj i x =>
      let ⟨(t,_),read⟩ ← get (access .read x Γ) "projection after move"
      let small ← require (u ≠ .erased ∧ u ≠ .void) "erased field"
      let src ← require (Walk.lent x Γ) "temporary parent"
      let tail ← next (⟨e.fvarId,u,.loan⟩::Γ)
      return ⟨fun R => Walk.field soft rhs ty small.down read src.down (tail.down R)⟩
    | .uproj i x => scalarView x (.inl ⟨i,rhs⟩)
    | .sproj i off x => scalarView x (.inr (.inl ⟨i,off,rhs⟩))
    | .unbox x => scalarView x (.inr (.inr rhs))
    | .lit l =>
      let fit ← require (fits (literalType a l) u) "literal representation"
      let tail ← next (bind Γ e (literalType a l))
      return ⟨fun R => Walk.atom ty fit.down (literal_ok rhs) (tail.down R)⟩
    | .fap g args =>
      if self : g = f then
        let fit ← require (edgeFits tier result u) "recursive result"
        let pass ← require (arguments Γ (callSignature tier d.params.toList) args.toList = some Γ)
          "recursive arguments"
        let src ← require (Walk.lentArgs Γ args) "unbacked recursion"
        let tail ← next (bind Γ e (boundType result u))
        return ⟨fun R => Walk.send found (self ▸ rhs) ty fit.down nonempty pass.down (fun _ => src.down)
          Walk.self (tail.down R)⟩
      else
        let ⟨decl,hit⟩ ← get (m.program.findDecl? g) "unknown import"
        let ⟨t,repr⟩ ← get (ImpureType.ofExpr? decl.type) "import type"
        let reg ← require ((m.metaOf g).initClass = .regular) "initializer"
        let ne ← require (decl.params.isEmpty = false) "nullary import"
        let unique ← require (decl.params.toList.map (·.fvarId)).Nodup "duplicate parameter"
        let value ← require ((t == .erased || t == .void) = false) "void import"
        let mode ← require ((m.metaOf g).resultMode = .owned) "borrowed import result"
        let fit ← require (edgeFits tier t u) "import result"
        let pass ← require (arguments Γ (callSignature tier decl.params.toList) args.toList = some Γ)
          "import arguments"
        match kind : decl.value with
        | .extern attr =>
          let leaf ← require (isPanicCore g attr = false) "panicCore"
          let free ← require ((tier || unconditioned a g (m.metaOf g).publicIO) = true) "typed primitive"
          let tail ← next (bind Γ e (boundType t u))
          return ⟨fun R => Walk.send hit rhs ty fit.down ne.down pass.down (by simp)
            (fun _ => Walk.foreign hit reg.down ne.down repr kind unique.down leaf.down value.down mode.down free.down)
            (tail.down R)⟩
        | .code body => do
          let all ← require (decl.params.toList.all (·.borrow)) "owned helper parameters"
          let src ← require (Walk.lentArgs Γ args) "unbacked helper call"
          let proof ← checkSimpleWalk tier a m t (parameters decl.params.toList) body
          let tail ← next (bind Γ e (boundType t u))
          return ⟨fun R => Walk.send hit rhs ty fit.down ne.down pass.down (fun _ => src.down)
            (fun _ => Walk.simpleInvoke hit reg.down ne.down repr kind all.down (proof.down noSlots R))
            (tail.down R)⟩
    | _ => throw "traversal effect"
  | .inc x (n+1) check false k => do
    let ⟨(t,Δ),use⟩ ← get (access (.inc n) x Γ) "retain after move"
    let valid ← require (rcType t check) "retain representation"
    let tail ← checkWalk tier a m f d result found all nonempty soft Δ k
    return ⟨fun R => Walk.retain use valid.down (tail.down R)⟩
  | .dec x 1 check false none k => do
    let ⟨(t,Δ),use⟩ ← get (access .spend x Γ) "release without ownership"
    let valid ← require (rcType t check) "release representation"
    let tail ← checkWalk tier a m f d result found all nonempty soft Δ k
    return ⟨fun R => Walk.release use valid.down (tail.down R)⟩
  | .return x => do
    let ⟨(t,Δ),use⟩ ← get (access .spend x Γ) "return without ownership"
    let fit ← require (edgeFits tier t result) "return type"
    let done ← require (spent Δ) "outstanding shares"
    return ⟨fun _ => Walk.ret use fit.down done.down⟩
  | _ => .error "traversal effect"
termination_by k => sizeOf k
decreasing_by
  all_goals simp_all <;> try omega
  all_goals rcases cs with ⟨_,_,_,⟨alts⟩⟩; simp_all [LCNF.Cases.alts]; omega

def walkArms (tier : Bool) [mode : Mode] (a : WordSize) (m : Module) (f : Name) (d : Decl) (result : ImpureType)
    (found : m.program.findDecl? f = some d) (all : d.params.toList.all (·.borrow))
    (nonempty : d.params.isEmpty = false) (soft : tier = true) (Γ : Context) :
    (alts : List (LCNF.Alt .impure)) → CheckResult (∀ alt ∈ alts, Walking tier a m f d result Γ alt.getCode)
  | [] => .ok ⟨by simp⟩
  | alt :: rest => do
    let here ← checkWalk tier a m f d result found all nonempty soft Γ alt.getCode
    let more ← walkArms tier a m f d result found all nonempty soft Γ rest
    return ⟨by
      intro arm mem
      rcases List.mem_cons.mp mem with rfl | mem
      · exact here.down
      · exact more.down arm mem⟩
termination_by xs => sizeOf xs
decreasing_by all_goals first | omega | cases alt <;> simp [LCNF.Alt.getCode] <;> omega
end

/-- A declaration body or import, assuming only the listed signatures. -/
def Good (tier : Bool) (a : WordSize) (m : Module) (names : List Name) (f : Name) : Prop :=
  ∀ d t, m.program.findDecl? f = some d → ImpureType.ofExpr? d.type = some t →
    (d.params.isEmpty = true → ConstantBody m f) ∧
    ∀ R : Assumptions a tier, CallRules R m names → Enters R m f d.params t

def checkDecl (tier : Bool) (a : WordSize) (m : Module) (names : List Name) (f : Name) :
    CheckResult (Good tier a m names f) := do
  let ⟨d,found⟩ ← get (m.program.findDecl? f) "unknown callee"
  let ⟨t,ty⟩ ← get (ImpureType.ofExpr? d.type) "callee type"
  if empty : d.params.isEmpty then
    let soft ← require (tier = true) "nullary or initializer"
    let init ← require ((m.metaOf f).initClass = .simpleGround ∨
      (m.metaOf f).initClass = .closedLazy ∧ (m.metaOf f).eager = false) "initializer"
    match kind : d.value with
    | .extern _ => throw "nullary import"
    | .code k =>
      let proof ← runCodeCheck tier a m names t [] k
      return ⟨by
        intro d' t' found' ty'
        rw [found] at found'; cases found'
        rw [ty] at ty'; cases ty'
        refine ⟨fun _ => ⟨d,k,found,kind,init.down⟩,?_⟩
        intro R calls
        exact enterConstant soft.down found (by simpa [Array.isEmpty] using empty) ty kind
          (proof.down R calls) init.down⟩
  let reg ← require ((m.metaOf f).initClass = .regular) "nullary or initializer"
  let ne ← require (d.params.isEmpty = false) "nullary call"
  match kind : d.value with
  | .code k =>
    if soft : tier = true then
      if all : d.params.toList.all (·.borrow) then
        if let .ok proof := checkWalk tier a m f d t found all ne.down soft (parameters d.params.toList) k then
          return ⟨by
            intro d' t' found' ty'
            rw [found] at found'; cases found'
            rw [ty] at ty'; cases ty'
            refine ⟨fun e => by rw [ne.down] at e; contradiction,?_⟩
            intro R _
            exact Walk.sound found reg.down ne.down ty kind all proof.down⟩
    let proof ← runCodeCheck tier a m names t (parameters d.params.toList) k
    return ⟨by
      intro d' t' found' ty'
      rw [found] at found'; cases found'
      rw [ty] at ty'; cases ty'
      refine ⟨fun e => by rw [ne.down] at e; contradiction,?_⟩
      intro R calls
      exact regular found reg.down ne.down ty kind (proof.down R calls)⟩
  | .extern attr =>
    let unique ← require (d.params.toList.map (·.fvarId)).Nodup "duplicate parameter"
    let leaf ← require (isPanicCore f attr = false) "panicCore"
    let value ← require ((t == .erased || t == .void) = false) "void import"
    let mode ← require ((m.metaOf f).resultMode = .owned) "borrowed import result"
    let free ← require ((tier || unconditioned a f (m.metaOf f).publicIO) = true) "typed primitive"
    return ⟨by
      intro d' t' found' ty'
      rw [found] at found'; cases found'
      rw [ty] at ty'; cases ty'
      refine ⟨fun e => by rw [ne.down] at e; contradiction,?_⟩
      intro R _
      exact foreign found reg.down ne.down ty kind unique.down leaf.down value.down mode.down free.down⟩

def checkAll (tier : Bool) (a : WordSize) (m : Module) (names : List Name) :
    (fs : List Name) → CheckResult (∀ f ∈ fs, Good tier a m names f)
  | [] => .ok ⟨by simp⟩
  | f :: fs => do
    let here ← checkDecl tier a m names f
    let rest ← checkAll tier a m names fs
    return ⟨by
      intro g mem
      rcases List.mem_cons.mp mem with rfl | mem
      · exact here.down
      · exact rest.down g mem⟩

/-! Finding the callees is not trusted: a missing name rejects the entry. -/
mutual
def callees : Code → List Name
  | .let d k => match d.value with
    | .fap f _ => f :: callees k
    | _ => callees k
  | .jp d k => callees d.value ++ callees k
  | .cases cs => armCallees cs.alts.toList
  | .inc (k:=k) .. | .dec (k:=k) .. | .oset (k:=k) .. | .uset (k:=k) .. |
    .sset (k:=k) .. | .setTag (k:=k) .. | .del (k:=k) .. => callees k
  | _ => []
termination_by k => sizeOf k
decreasing_by
  all_goals simp_all <;> try omega
  all_goals first
    | cases d; simp_all [LCNF.FunDecl.value] <;> omega
    | rcases cs with ⟨_,_,_,⟨alts⟩⟩; simp_all [LCNF.Cases.alts]; omega

def armCallees : List (LCNF.Alt .impure) → List Name
  | [] => []
  | alt :: rest => callees alt.getCode ++ armCallees rest
termination_by xs => sizeOf xs
decreasing_by all_goals first | omega | cases alt <;> simp [LCNF.Alt.getCode] <;> omega
end

def bodyCallees (m : Module) (f : Name) : List Name :=
  match m.program.findDecl? f with
  | some {value := .code k, ..} => callees k
  | _ => []

def reach (m : Module) : Nat → (todo seen : List Name) → List Name
  | 0, _, seen => seen
  | fuel+1, todo, seen =>
    let next := (todo.flatMap (bodyCallees m)).eraseDups.filter (!seen.contains ·)
    if next.isEmpty then seen else reach m fuel next (next ++ seen)

theorem callRules_of_good {tier : Bool} {names : List Name} {R : Assumptions a tier}
    (good : ∀ f ∈ names, Good tier a m names f)
    (calls : ∀ f d t, Listed m names f d t → Callable R m f d.params t) :
    CallRules R m names :=
  ⟨fun f d t p => ⟨calls f d t p,(good f p.1 d t p.2.1 p.2.2).1⟩,nofun⟩

theorem listed_rules {tier : Bool} {names : List Name} (good : ∀ f ∈ names, Good tier a m names f) {base : List Location} :
    Rules tier m (Ready (a := a) (Pending (tier := tier) (clo := false) (lax := false) (Listed m names) m) m base) base :=
  pending_rules fun f d t p => (good f p.1 d t p.2.1 p.2.2).2 _
    (callRules_of_good good fun _ _ _ => assumed)

/-- One invariant for the selected entry and everything it calls. -/
structure Certified (tier : Bool) (a : WordSize) (m : Module) (entry : Name) : Prop where
  init : m.initOrder = []
  target : ∃ d, ∃ R : Assumptions a tier,
    m.program.findDecl? entry = some d ∧ Target R m entry d.params ∧
    ∀ base, Rules tier m (Ready R m base) base

def certify (tier : Bool) (a : WordSize) (m : Module) (entry : Name) : CheckResult (Certified tier a m entry) := do
  let init ← require (m.initOrder = []) "initialization"
  let ⟨d,found⟩ ← get (m.program.findDecl? entry) "unknown entry"
  let ⟨t,ty⟩ ← get (ImpureType.ofExpr? d.type) "entry type"
  let size := m.program.decls.size + 1
  if empty : d.params.isEmpty then
    let kind ← require ((m.metaOf entry).initClass = .simpleGround ∨
      (m.metaOf entry).initClass = .closedLazy ∧ (m.metaOf entry).eager = false) "initializer"
    match body : d.value with
    | .extern _ => throw "nullary import"
    | .code k =>
      let first := (callees k).eraseDups
      let names := reach m size first first
      let good ← checkAll tier a m names names
      let proof ← runCodeCheck tier a m names t [] k
      return ⟨⟨init.down,d,_,found,
        constant found (by simpa [Array.isEmpty] using empty) ty body
          (proof.down _ (callRules_of_good good.down fun _ _ _ => assumed)) kind.down,fun _ => listed_rules good.down⟩⟩
  else
    let names := reach m size [entry] [entry]
    let good ← checkAll tier a m names names
    let here ← require (entry ∈ names) "entry"
    return ⟨⟨init.down,d,_,found,
      Enters.target ((good.down entry here.down d t found ty).2 _
        (callRules_of_good good.down fun _ _ _ => assumed)),
      fun _ => listed_rules good.down⟩⟩

/-! ## Certificates with closures

The declaration checker above stays as it is. This one checks bodies with
the closure rules, enters a closure target from any binding of its
parameters, and closes the recursion over calls and applications. -/

mutual
/-- What a body names: `some f` for a call or capture of `f`, `none` for an
application of a local value. Not trusted: the body checker asks for every
callee in the list and for the license to apply. -/
def uses : Code → List (Option Name)
  | .let d k => match d.value with
    | .fap f _ | .pap f _ => some f :: uses k
    | .fvar .. => none :: uses k
    | _ => uses k
  | .jp d k => uses d.value ++ uses k
  | .cases cs => armUses cs.alts.toList
  | .inc (k:=k) .. | .dec (k:=k) .. | .oset (k:=k) .. | .uset (k:=k) .. |
    .sset (k:=k) .. | .setTag (k:=k) .. | .del (k:=k) .. => uses k
  | _ => []
termination_by k => sizeOf k
decreasing_by
  all_goals simp_all <;> try omega
  all_goals first
    | cases d; simp_all [LCNF.FunDecl.value] <;> omega
    | rcases cs with ⟨_,_,_,⟨alts⟩⟩; simp_all [LCNF.Cases.alts]; omega

def armUses : List (LCNF.Alt .impure) → List (Option Name)
  | [] => []
  | alt :: rest => uses alt.getCode ++ armUses rest
termination_by xs => sizeOf xs
decreasing_by all_goals first | omega | cases alt <;> simp [LCNF.Alt.getCode] <;> omega
end

def bodyUses (m : Module) (f : Name) : List (Option Name) :=
  match m.program.findDecl? f with
  | some {value := .code k, ..} => uses k
  | _ => []

/-- As `reach`, also through captured functions. -/
def reachClosures (m : Module) : Nat → (todo seen : List Name) → List Name
  | 0, _, seen => seen
  | fuel+1, todo, seen =>
    let next := ((todo.flatMap (bodyUses m)).filterMap id).eraseDups.filter (!seen.contains ·)
    if next.isEmpty then seen else reachClosures m fuel next (next ++ seen)

/-- Does one of the bodies apply a local value? -/
def applies (m : Module) (names : List Name) : Bool :=
  names.any fun f => (bodyUses m f).contains none

/-- Every declaration that a well-formed closure can name. -/
def capable (m : Module) : List Name :=
  (m.program.decls.toList.filter fun d => boxedABI d && (m.metaOf d.name).boxedABI).map (·.name)

/-- The declarations to check from the seeds. When a reached body applies a
value, or `first` says that the entry body does, these include every closure
target and what it reaches. -/
def closureNames (m : Module) (first : Bool) (seeds : List Name) : Bool × List Name :=
  let size := m.program.decls.size + 1
  let direct := reachClosures m size seeds seeds
  if first || applies m direct then
    let all := (direct ++ capable m).eraseDups
    (true,reachClosures m size all all)
  else (false,direct)

/-- A declaration body or import for a certificate with closures. When values
are applied, a closure target is also entered from any binding of its
parameters. Without applications nothing enters it that way. -/
def GoodClosures (app : Bool) (a : WordSize) (m : Module) (names : List Name) (f : Name)
    (lax : Bool := false) : Prop :=
  ∀ d t, m.program.findDecl? f = some d → ImpureType.ofExpr? d.type = some t →
    (d.params.isEmpty = true → ConstantBody m f) ∧
    ∀ R : Assumptions a true true lax, CallRules R m names app →
      Enters R m f d.params t ∧
      (app = true → boxedABI d = true → (m.metaOf f).boxedABI = true →
        EntersBoxed R m f d.params t)

private theorem boxed_nonempty {d : Decl} (abi : boxedABI d = true) : d.params.isEmpty = false := by
  simp only [boxedABI,Bool.and_eq_true] at abi
  simpa using abi.1.1.1.1

private theorem borrowed_plain {d : Decl} (ne : d.params.isEmpty = false)
    (all : d.params.toList.all (·.borrow) = true) : boxedABI d = false := by
  cases abi : boxedABI d with
  | false => rfl
  | true =>
    have owned := boxedABI_owned abi
    cases e : d.params.toList with
    | nil => simp [Array.isEmpty,← Array.length_toList,e] at ne
    | cons p ps =>
      have lent := List.all_eq_true.mp all p (by simp [e])
      have kept := owned p (by simp [e])
      simp [kept] at lent

/-- An import is no closure target. -/
private theorem import_plain {d : Decl} {attr : ExternAttrData} (kind : d.value = .extern attr) :
    boxedABI d = false := by
  simp [boxedABI,kind]

def checkDeclClosures (wide app : Bool) (a : WordSize) (m : Module) (names : List Name) (f : Name)
    (lax : Bool := false) : CheckResult (GoodClosures app a m names f lax) := do
  let ⟨d,found⟩ ← get (m.program.findDecl? f) "unknown callee"
  let ⟨t,ty⟩ ← get (ImpureType.ofExpr? d.type) "callee type"
  if empty : d.params.isEmpty then
    let init ← require ((m.metaOf f).initClass = .simpleGround ∨
      (m.metaOf f).initClass = .closedLazy ∧ (m.metaOf f).eager = false) "initializer"
    match kind : d.value with
    | .extern _ => throw "nullary import"
    | .code k =>
      let proof ← runClosures app wide lax a m names t [] k
      return ⟨by
        intro d' t' found' ty'
        rw [found] at found'; cases found'
        rw [ty] at ty'; cases ty'
        refine ⟨fun _ => ⟨d,k,found,kind,init.down⟩,?_⟩
        intro R calls
        refine ⟨enterConstant rfl found (by simpa [Array.isEmpty] using empty) ty kind
          (proof.down R calls) init.down,fun _ abi => ?_⟩
        rw [boxed_nonempty abi] at empty; contradiction⟩
  let reg ← require ((m.metaOf f).initClass = .regular) "nullary or initializer"
  let ne ← require (d.params.isEmpty = false) "nullary call"
  match kind : d.value with
  | .code k =>
    if all : d.params.toList.all (·.borrow) then
      if let .ok proof := checkWalk (mode := ⟨true,app,wide,lax,false,false,false,false,false⟩) true a m f d t found all ne.down rfl (parameters d.params.toList) k then
        return ⟨by
          intro d' t' found' ty'
          rw [found] at found'; cases found'
          rw [ty] at ty'; cases ty'
          refine ⟨fun e => by rw [ne.down] at e; contradiction,?_⟩
          intro R _
          refine ⟨Walk.sound found reg.down ne.down ty kind all proof.down,fun _ abi => ?_⟩
          rw [borrowed_plain ne.down all] at abi; contradiction⟩
    let proof ← runClosures app wide lax a m names t (parameters d.params.toList) k
    return ⟨by
      intro d' t' found' ty'
      rw [found] at found'; cases found'
      rw [ty] at ty'; cases ty'
      refine ⟨fun e => by rw [ne.down] at e; contradiction,?_⟩
      intro R calls
      exact ⟨regular found reg.down ne.down ty kind (proof.down R calls),fun _ abi _ =>
        regularBoxed found reg.down ne.down ty kind (boxedABI_owned abi) (proof.down R calls)⟩⟩
  | .extern attr =>
    let unique ← require (d.params.toList.map (·.fvarId)).Nodup "duplicate parameter"
    let leaf ← require (isPanicCore f attr = false) "panicCore"
    let value ← require ((t == .erased || t == .void) = false) "void import"
    let mode ← require ((m.metaOf f).resultMode = .owned) "borrowed import result"
    let free ← require ((true || unconditioned a f (m.metaOf f).publicIO) = true) "typed primitive"
    return ⟨by
      intro d' t' found' ty'
      rw [found] at found'; cases found'
      rw [ty] at ty'; cases ty'
      refine ⟨fun e => by rw [ne.down] at e; contradiction,?_⟩
      intro R _
      exact ⟨foreign found reg.down ne.down ty kind unique.down leaf.down value.down mode.down free.down,
        fun _ abi => by rw [import_plain kind] at abi; contradiction⟩⟩

def checkAllClosures (wide app : Bool) (a : WordSize) (m : Module) (names : List Name)
    (lax : Bool := false) :
    (fs : List Name) → CheckResult (∀ f ∈ fs, GoodClosures app a m names f lax)
  | [] => .ok ⟨by simp⟩
  | f :: fs => do
    let here ← checkDeclClosures wide app a m names f lax
    let rest ← checkAllClosures wide app a m names lax fs
    return ⟨by
      intro g mem
      rcases List.mem_cons.mp mem with rfl | mem
      · exact here.down
      · exact rest.down g mem⟩

/-- The closure targets are among the checked declarations. -/
def Covered (m : Module) (names : List Name) : Prop :=
  ∀ f ∈ capable m, f ∈ names

instance {m : Module} {names : List Name} : Decidable (Covered m names) := by
  unfold Covered; infer_instance

private theorem covered_listed {names : List Name} (cover : Covered m names) {f : Name} {d : Decl}
    (found : m.program.findDecl? f = some d) (abi : boxedABI d = true)
    (flag : (m.metaOf f).boxedABI = true) : f ∈ names := by
  apply cover
  have name : d.name = f := by
    have h := Array.find?_some found
    simpa using h
  have mem : d ∈ m.program.decls := Array.mem_of_find?_eq_some found
  simp only [capable,List.mem_map,List.mem_filter,Array.mem_toList_iff,Bool.and_eq_true]
  exact ⟨d,⟨mem,abi,name ▸ flag⟩,name⟩

/-- The invariant of a certificate with closures. Without applications the
calls to listed declarations suffice. With them every closure target is
listed, and the pending applications join the recursion. -/
theorem closure_certificate {app lax : Bool} {names : List Name}
    (good : ∀ f ∈ names, GoodClosures app a m names f lax) (cover : app = true → Covered m names) :
    ∃ R : Assumptions a true true lax, CallRules R m names app ∧
      ∀ base, Rules true m (Ready R m base) base := by
  cases app with
  | false =>
    have calls : CallRules (Pending (a := a) (tier := true) (clo := true) (lax := lax) (Listed m names) m)
        m names false :=
      ⟨fun f d t p => ⟨assumed p,(good f p.1 d t p.2.1 p.2.2).1⟩,nofun⟩
    exact ⟨_,calls,fun _ => pending_rules fun f d t p => ((good f p.1 d t p.2.1 p.2.2).2 _ calls).1⟩
  | true =>
    have calls : CallRules (PendingClosures (a := a) (tier := true) (lax := lax) (Listed m names) m)
        m names true :=
      ⟨fun f d t p => ⟨assumedCall p,(good f p.1 d t p.2.1 p.2.2).1⟩,fun _ _ _ _ => assumedApplied⟩
    refine ⟨_,calls,fun _ => closure_rules rfl
      (fun f d t p => ((good f p.1 d t p.2.1 p.2.2).2 _ calls).1) ?_⟩
    intro f d found abi flag
    have typed : (ImpureType.ofExpr? d.type).any (·.isObjectField) = true := by
      simp only [boxedABI,Bool.and_eq_true] at abi
      exact abi.2
    cases ty : ImpureType.ofExpr? d.type with
    | none => simp [ty] at typed
    | some t =>
      exact ⟨t,rfl,((good f (covered_listed (cover rfl) found abi flag) d t found ty).2 _ calls).2
        rfl abi flag⟩

/-- One invariant for the selected entry, everything it calls or captures,
and every closure target when something is applied. -/
structure CertifiedClosures (a : WordSize) (m : Module) (entry : Name) (lax : Bool := false) :
    Prop where
  init : m.initOrder = []
  target : ∃ d, ∃ R : Assumptions a true true lax,
    m.program.findDecl? entry = some d ∧ Target R m entry d.params ∧
    ∀ base, Rules true m (Ready R m base) base

/-- The reached declarations that a body may call by the ordinary rules, and the
imports with a borrowed result, which the wider rules only read through. Without
the wider rules every reached declaration must have an owned result. -/
def splitLending (wide : Bool) (m : Module) (names : List Name) : List Name × List Name :=
  if wide then names.partition fun f => !((m.metaOf f).resultMode == .borrowed) else (names,[])

def checkAllLending (m : Module) : (fs : List Name) →
    CheckResult (∀ f ∈ fs, ∃ d attr t, Lending m f d attr t)
  | [] => .ok ⟨by simp⟩
  | f :: fs => do
    let ⟨_,here⟩ ← checkLending m f
    let rest ← checkAllLending m fs
    return ⟨by
      intro g mem
      rcases List.mem_cons.mp mem with rfl | mem
      · exact ⟨_,_,_,here⟩
      · exact rest.down g mem⟩

def certifyClosures (wide : Bool) (a : WordSize) (m : Module) (entry : Name) (lax : Bool := false) :
    CheckResult (CertifiedClosures a m entry lax) := do
  let init ← require (m.initOrder = []) "initialization"
  let ⟨d,found⟩ ← get (m.program.findDecl? entry) "unknown entry"
  let ⟨t,ty⟩ ← get (ImpureType.ofExpr? d.type) "entry type"
  if empty : d.params.isEmpty then
    let kind ← require ((m.metaOf entry).initClass = .simpleGround ∨
      (m.metaOf entry).initClass = .closedLazy ∧ (m.metaOf entry).eager = false) "initializer"
    match body : d.value with
    | .extern _ => throw "nullary import"
    | .code k =>
      let (app,reached) := closureNames m ((uses k).contains none) ((uses k).filterMap id).eraseDups
      let (names,lent) := splitLending wide m reached
      let _ ← checkAllLending m lent
      let good ← checkAllClosures wide app a m names lax names
      let cover ← require (app = true → Covered m names) "closure target"
      let proof ← runClosures app wide lax a m names t [] k
      return ⟨by
        obtain ⟨R,calls,rules⟩ := closure_certificate good.down cover.down
        exact ⟨init.down,d,R,found,
          constant found (by simpa [Array.isEmpty] using empty) ty body (proof.down R calls)
            kind.down,rules⟩⟩
  else
    let (app,reached) := closureNames m false [entry]
    let (names,lent) := splitLending wide m reached
    let _ ← checkAllLending m lent
    let good ← checkAllClosures wide app a m names lax names
    let cover ← require (app = true → Covered m names) "closure target"
    let here ← require (entry ∈ names)
      (if entry ∈ lent then "borrowed import result" else "entry")
    return ⟨by
      obtain ⟨R,calls,rules⟩ := closure_certificate good.down cover.down
      exact ⟨init.down,d,R,found,
        Enters.target ((good.down entry here.down d t found ty).2 R calls).1,rules⟩⟩

end Fir.LeanIR.Spec.RC

namespace Fir.LeanIR.Spec
open Lean

/-- Check an entry and its direct callees. An unsupported instruction in a
reachable body rejects the entry. Other declarations still need Module.WF. -/
def checkWith (tier : Bool) (a : WordSize) (m : Module) (entry : Name) : Except String Unit :=
  if !checkModule a m then .error "module"
  else
    match RC.certify tier a m entry with
    | .ok _ => .ok ()
    | .error why => .error why

abbrev checkOwnership := checkWith false

/-- The erased program may fault on a data guard. Continuing steps must
still preserve the full source ownership judgment. -/
abbrev checkTier1Ownership := checkWith true

variable {a : WordSize} {m : Module} {entry : Name} {xs : Array (Value a)}
  {base : List Location} {rt : Runtime a} {o : ExternalOracle a}

/-- The host may retain additional shares or lend the same share multiple
times. Each borrowed pointer must be among the retained shares. -/
structure EntryArgs (m : Module) (entry : Name) (xs : Array (Value a))
    (base : List Location) : Prop where
  params : ∃ d, m.program.findDecl? entry = some d ∧ RC.Inputs d.params.toList xs.toList
  held : ∀ i ∈ (Roots.arguments {owned := base} m entry xs).borrowed, i ∈ base

theorem certified_ready {tier : Bool} (checked : checkWith tier a m entry = .ok ())
    (args : EntryArgs m entry xs base) (rt : Runtime a) :
    m.WF a ∧ ∃ R : RC.Assumptions a tier, RC.Rules tier m (RC.Ready R m base) base ∧
      RC.Ready R m base (start m entry xs rt) (RC.cut []) := by
  unfold checkWith at checked
  split at checked
  · contradiction
  next passed =>
    have wf := checkModule_sound (show checkModule a m from by simpa using passed)
    cases h : RC.certify tier a m entry with
    | error => simp [h] at checked
    | ok proof =>
      obtain ⟨init,d,R,found,call,rules⟩ := proof.down
      obtain ⟨d',e,inputs⟩ := args.params
      rw [found] at e; cases e
      refine ⟨wf,R,rules base,?_⟩
      rw [start,init]
      apply RC.ready
      intro _ p
      refine ⟨RC.cut [],.control (.entry ⟨rfl,.refl _,fun _ mem => .inl mem⟩),?_⟩
      intro oracle _ next stepEq
      change Sum.inr (α := Outcome a) (State.mk (.call entry xs) [] rt) = Sum.inr next at stepEq
      cases stepEq
      refine call xs rt inputs ?_
      have h := args.held
      rw [RC.actual_roots found] at h
      exact h

theorem certified_sound {tier : Bool} (checked : checkWith tier a m entry = .ok ())
    (args : EntryArgs m entry xs base) (rt : Runtime a) :
    m.WF a ∧ ∃ inv : State a → Cut a → Prop, RC.Rules tier m inv base ∧
      inv (start m entry xs rt) (RC.cut []) := by
  obtain ⟨wf,R,rules,here⟩ := certified_ready checked args rt
  exact ⟨wf,RC.Ready R m base,rules,here⟩

theorem checkOwnership_sound (checked : checkOwnership a m entry = .ok ())
    (args : EntryArgs m entry xs base) (rt : Runtime a) :
    m.WF a ∧ ∃ inv : State a → Cut a → Prop, WellOwned m inv base ∧
      inv (start m entry xs rt) (RC.cut []) := by
  obtain ⟨wf,inv,rules,here⟩ := certified_sound (tier := false) checked args rt
  exact ⟨wf,inv,rules.strict,here⟩

/-- Source preservation for checked output. The checker supplies the
invariant, all instruction rules and a single guide for every reached cut. -/
theorem source_preservation (checked : checkOwnership a m entry = .ok ())
    (args : EntryArgs m entry xs base)
    (init : Owned m (start m entry xs rt) [] noSlots base)
    (adm : ExternalOracle.Admissible m o) (p : ExclusivityPolicy a) :
    ∃ g : Nat → Cut a, Guided m p o (start m entry xs rt) g base ∧
      ∀ n s, atTime m p o (start m entry xs rt) n = .inr s →
        Owned m s (g n).vars (g n).slots base ∧
        ∀ next, step m p o s = .inr next →
          StepUse m s next (g n).slots (g (n+1)).slots
            (locals (g n).vars base) (locals (g (n+1)).vars base) := by
  obtain ⟨wf,_,rules,beginAt⟩ := checkOwnership_sound checked args rt
  obtain ⟨g,_,guide⟩ := rules.guided wf adm beginAt init p
  exact ⟨g,guide,fun _ _ atN =>
    ⟨guide.owned wf adm atN,fun _ stepEq => guide.stepUse wf adm atN stepEq⟩⟩

theorem checked_executes (checked : checkOwnership a m entry = .ok ())
    (args : EntryArgs m entry xs base)
    (init : Owned m (start m entry xs rt) [] noSlots base)
    (empty : rt.trace = #[]) (adm : ExternalOracle.Admissible m o) (p : ExclusivityPolicy a) :
    ∃ b, Executes m p o entry xs rt b ∧ Fir.Compiler.Behavior.isSafe b ∧
      ∀ c, Executes m p o entry xs rt c → b = c := by
  obtain ⟨wf,_,rules,beginAt⟩ := checkOwnership_sound checked args rt
  obtain ⟨b,run,unique⟩ := executes_unique m p o entry xs rt empty
  exact ⟨b,run,rules.safe wf adm beginAt init run,unique⟩

/-- A single sequence of cuts over the concrete run. At each time the
same invariant witnesses both the current cut and every continuing step.
The last implication identifies the only possible source of UB. With `clo`
the binding facts are those of a certificate with closures. With `lax` the
argument of a call at an erased or void parameter is only known to be an object
word; the machine replaces it by the erased value. -/
structure Preserved (m : Module) (p : ExclusivityPolicy a) (o : ExternalOracle a)
    (startState : State a) (base : List Location) (g : Nat → Cut a) (clo : Bool := false)
    (lax : Bool := false) :
    Prop where
  initial : g 0 = RC.cut []
  represented : ∀ n s, atTime m p o startState n = .inr s → RC.Represented m s clo lax
  owned : ∀ n s, atTime m p o startState n = .inr s →
    Owned m s (g n).vars (g n).slots base
  stepUse : ∀ n s, atTime m p o startState n = .inr s → ∀ next, step m p o s = .inr next →
    StepUse m s next (g n).slots (g (n+1)).slots
      (locals (g n).vars base) (locals (g (n+1)).vars base)
  guard : ∀ n s, atTime m p o startState n = .inr s → ∀ tr,
    step m p o s = .inl (.goesWrong tr) → ShapeGuard m s
  boundary : ∀ n s, atTime m p o startState n = .inr s → Boundary m s (g n).slots (locals (g n).vars base)

/-- At every external call of the run, the caller owns or borrows the arguments
and no object that they reach has an open field. Other objects may have some. No
loan depends only on a share that the call consumes. -/
theorem Preserved.externalCall {m : Module} {p : ExclusivityPolicy a} {o : ExternalOracle a}
    {startState : State a} {base : List Location} {g : Nat → Cut a} {clo lax : Bool}
    (ok : Preserved m p o startState base g clo lax)
    {n : Nat} {q : Request a} {fr : List (Frame a)} {rt : Runtime a}
    (at_ : atTime m p o startState n = .inr ⟨.call q.name q.args,fr,rt⟩) (rule : HostRule m q) :
    CallState m rt (codeRoots m fr (g n).vars base) q (g n).slots := by
  obtain ⟨closed,backed⟩ := (ok.boundary n _ at_).call q rfl rule
  refine ⟨?_,closed,backed⟩
  obtain ⟨_,d,find,_,ps,_⟩ := rule.dispatch
  have args : State.roots ⟨.call q.name q.args,fr,rt⟩ m (locals (g n).vars base) =
      requestRoots (codeRoots m fr (g n).vars base) q := by
    simp only [State.roots,Roots.arguments,find,requestRoots,ps]
  exact args ▸ (ok.owned n _ at_).heap

/-- When the entry returns, the result and the shares of the host pay for the
whole heap, and no field is open. -/
theorem Preserved.finalReturn {m : Module} {p : ExclusivityPolicy a} {o : ExternalOracle a}
    {startState : State a} {base : List Location} {g : Nat → Cut a} {clo lax : Bool}
    (ok : Preserved m p o startState base g clo lax)
    {n : Nat} {v : Value a} {mode : ResultMode} {fr : List (Frame a)} {rt : Runtime a}
    (at_ : atTime m p o startState n = .inr ⟨.ret v mode,fr,rt⟩) (final : Final fr) :
    Owned m ⟨.ret v mode,fr,rt⟩ [] noSlots base := by
  have own := ok.owned n _ at_
  have shut : (g n).slots = noSlots := (ok.boundary n _ at_).returned v mode rfl final
  have bare : (g n).vars = [] := by
    have al := own.aligned
    unfold Aligned at al
    rcases final with rfl | rfl | ⟨_,rfl⟩ <;> simpa [bindings] using al
  rwa [shut,bare] at own

/-- Any certificate of the erased tier gives one guide for the whole run,
whether or not its assumptions allow closures. -/
theorem ready_preservation {clo lax : Bool} {R : RC.Assumptions a true clo lax} (wf : m.WF a)
    (rules : RC.Rules true m (RC.Ready R m base) base)
    (here : RC.Ready R m base (start m entry xs rt) (RC.cut []))
    (init : Owned m (start m entry xs rt) [] noSlots base)
    (adm : ExternalOracle.Admissible m o) (p : ExclusivityPolicy a) :
    ∃ inv : State a → Cut a → Prop, RC.Rules true m inv base ∧
      ∃ g : Nat → Cut a, Preserved m p o (start m entry xs rt) base g clo lax ∧
        ∀ n s, atTime m p o (start m entry xs rt) n = .inr s → inv s (g n) := by
  let inv := RC.Ready R m base
  let initial : Cut a := RC.cut []
  let atN := atTime m p o (start m entry xs rt)
  let valid := fun n (c : Cut a) => ∀ s, atN n = .inr s → inv s c ∧ Owned m s c.vars c.slots base
  have zero : valid 0 initial := by
    intro s e; change Sum.inr (α := Outcome a) _ = _ at e
    cases e; exact ⟨here,init⟩
  have extend (n) (c : {c // valid n c}) :
      ∃ d : {d // valid (n+1) d}, ∀ s, atN n = .inr s →
        (∀ next, step m p o s = .inr next →
          StepUse m s next c.val.slots d.val.slots (locals c.val.vars base) (locals d.val.vars base)) ∧
        (∀ tr, step m p o s = .inl (.goesWrong tr) → ShapeGuard m s) ∧ Boundary m s c.val.slots (locals c.val.vars base) := by
    cases now : atN n with
    | inl =>
      refine ⟨⟨initial,?_⟩,by intros; contradiction⟩
      intro s e; unfold atN at now e; rw [atTime,now] at e; contradiction
    | inr s =>
      obtain ⟨mem,own⟩ := c.property s now
      obtain ⟨dst,rule,closed⟩ := rules s _ mem own p
      have use : (∀ next, step m p o s = .inr next →
          Aligned dst.vars next.control next.frames ∧ StepUse m s next c.val.slots dst.slots
            (locals c.val.vars base) (locals dst.vars base)) ∧
          (∀ tr, step m p o s = .inl (.goesWrong tr) → ShapeGuard m s) ∧ Boundary m s c.val.slots (locals c.val.vars base) := by
        rcases rule with plain | ⟨_,shut,soft⟩
        · have run := plain.progress (policy := p) wf adm own
          refine ⟨?_,fun tr bad => (run.safe tr bad).elim,plain.boundary⟩
          intro t e
          cases run with
          | done act => rw [act] at e; contradiction
          | more act paid post => rw [act] at e; cases e; exact ⟨post.aligned,paid⟩
        · exact ⟨(soft o adm wf).1,(soft o adm wf).2,shut⟩
      refine ⟨⟨dst,?_⟩,fun t e => by cases e; exact ⟨fun u h => (use.1 u h).2,use.2⟩⟩
      intro t e
      unfold atN at now e; rw [atTime,now] at e
      change step m p o s = .inr t at e
      obtain ⟨al,paid⟩ := use.1 t e
      exact ⟨closed o adm t e,al,step_ownership wf adm own.heap paid e⟩
  let seq : ∀ n, {c // valid n c} := Nat.rec (motive := fun n => {c // valid n c})
    ⟨initial,zero⟩ (fun n c => (extend n c).choose)
  exact ⟨inv,rules,fun n => (seq n).val,
    ⟨rfl,fun n s e => ((seq n).property s e).1.represented,
     fun n s e => ((seq n).property s e).2,
     fun n s e => ((extend n (seq n)).choose_spec s e).1,
     fun n s e => ((extend n (seq n)).choose_spec s e).2.1,
     fun n s e => ((extend n (seq n)).choose_spec s e).2.2⟩,
    fun n s e => ((seq n).property s e).1⟩

theorem tier1_preservation (checked : checkTier1Ownership a m entry = .ok ())
    (args : EntryArgs m entry xs base)
    (init : Owned m (start m entry xs rt) [] noSlots base)
    (adm : ExternalOracle.Admissible m o) (p : ExclusivityPolicy a) :
    ∃ inv : State a → Cut a → Prop, RC.Rules true m inv base ∧
      ∃ g : Nat → Cut a, Preserved m p o (start m entry xs rt) base g ∧
        ∀ n s, atTime m p o (start m entry xs rt) n = .inr s → inv s (g n) := by
  obtain ⟨wf,_,rules,here⟩ := certified_ready (tier := true) checked args rt
  exact ready_preservation wf rules here init adm p

/-- The extra premise only concerns the representation guards left to
the typed producer. It is unused by tier1_preservation. -/
theorem tier1_safe (checked : checkTier1Ownership a m entry = .ok ())
    (args : EntryArgs m entry xs base)
    (init : Owned m (start m entry xs rt) [] noSlots base)
    (adm : ExternalOracle.Admissible m o) (p : ExclusivityPolicy a)
    (shape : ∀ n s, atTime m p o (start m entry xs rt) n = .inr s →
      ¬ ShapeGuard m s)
    {b : Outcome a} (run : Executes m p o entry xs rt b) : Fir.Compiler.Behavior.isSafe b := by
  obtain ⟨_,_,_,proof,_⟩ := tier1_preservation checked args init adm p
  obtain ⟨_,raw,path,rfl⟩ := run
  apply public_safe
  cases path with
  | reactive | silent => trivial
  | @finite n b stop =>
    induction n with
    | zero => rw [atTime] at stop; contradiction
    | succ n ih =>
      rw [atTime] at stop
      cases e : atTime m p o (start m entry xs rt) n with
      | inl => rw [e] at stop; cases stop; exact ih e
      | inr s =>
        rw [e] at stop
        cases raw <;> try trivial
        exact shape _ _ e (proof.guard _ _ e _ stop)

/-! ## The check with closures -/

/-- As `checkTier1Ownership`, and when that rejects the entry, the check with
the closure rules: partial applications and applications of local values in
the reached bodies, and every closure target when one of them applies a
value. -/
def checkTier1Closures (a : WordSize) (m : Module) (entry : Name) : Except String Unit :=
  match checkTier1Ownership a m entry with
  | .ok _ => .ok ()
  | .error _ =>
    if !checkModule a m then .error "module"
    else
      match RC.certifyClosures false a m entry with
      | .ok _ => .ok ()
      | .error why => .error why

/-- What the check without closures accepts, the check with closures accepts. -/
theorem checkTier1Closures_of_ownership (checked : checkTier1Ownership a m entry = .ok ()) :
    checkTier1Closures a m entry = .ok () := by
  simp [checkTier1Closures,checked]

/-- The binding facts without closures are among those with closures. -/
theorem represented_closures {s : State a} (h : RC.Represented m s) : RC.Represented m s true := by
  obtain ⟨c,fr,rt⟩ := s
  unfold RC.Represented at h ⊢
  cases c with
  | code sc k =>
    cases k with
    | «let» d k =>
      simp only [RC.bindingCheck,Option.getD_some,RC.KeptProducer] at h ⊢
      cases e : d.value <;> simp only [e] at h ⊢ <;> first | exact h | exact h.elim
    | _ => exact h
  | _ => exact h

theorem Preserved.closures {m : Module} {p : ExclusivityPolicy a} {o : ExternalOracle a}
    {startState : State a} {base : List Location} {g : Nat → Cut a}
    (ok : Preserved m p o startState base g) : Preserved m p o startState base g true :=
  ⟨ok.initial,fun n s e => represented_closures (ok.represented n s e),ok.owned,ok.stepUse,
    ok.guard,ok.boundary⟩

/-- A certificate with closures guides the whole run. -/
theorem certified_closures_preservation {lax : Bool} (wf : m.WF a)
    (proof : RC.CertifiedClosures a m entry lax)
    (args : EntryArgs m entry xs base)
    (init : Owned m (start m entry xs rt) [] noSlots base)
    (adm : ExternalOracle.Admissible m o) (p : ExclusivityPolicy a) :
    ∃ inv : State a → Cut a → Prop, RC.Rules true m inv base ∧
      ∃ g : Nat → Cut a, Preserved m p o (start m entry xs rt) base g true lax ∧
        ∀ n s, atTime m p o (start m entry xs rt) n = .inr s → inv s (g n) := by
  obtain ⟨start0,d,R,found,call,rules⟩ := proof
  obtain ⟨d',e,inputs⟩ := args.params
  rw [found] at e; cases e
  refine ready_preservation wf (rules base) ?_ init adm p
  rw [start,start0]
  apply RC.ready
  intro _ p
  refine ⟨RC.cut [],.control (.entry ⟨rfl,.refl _,fun _ mem => .inl mem⟩),?_⟩
  intro oracle _ next stepEq
  change Sum.inr (α := Outcome a) (State.mk (.call entry xs) [] rt) = Sum.inr next at stepEq
  cases stepEq
  refine call xs rt inputs ?_
  have h := args.held
  rw [RC.actual_roots found] at h
  exact h


/-- Every state that the run of a checked entry reaches has its guide, also
when the reached bodies build and apply closures. -/
theorem closures_preservation (checked : checkTier1Closures a m entry = .ok ())
    (args : EntryArgs m entry xs base)
    (init : Owned m (start m entry xs rt) [] noSlots base)
    (adm : ExternalOracle.Admissible m o) (p : ExclusivityPolicy a) :
    ∃ inv : State a → Cut a → Prop, RC.Rules true m inv base ∧
      ∃ g : Nat → Cut a, Preserved m p o (start m entry xs rt) base g true ∧
        ∀ n s, atTime m p o (start m entry xs rt) n = .inr s → inv s (g n) := by
  unfold checkTier1Closures at checked
  split at checked
  next plain =>
    obtain ⟨inv,rules,g,ok,guide⟩ := tier1_preservation (xs := xs) (base := base) (rt := rt) (o := o)
      (by cases h : checkTier1Ownership a m entry <;> simp_all) args init adm p
    exact ⟨inv,rules,g,ok.closures,guide⟩
  next =>
    split at checked
    · contradiction
    next passed =>
      have wf := checkModule_sound (show checkModule a m from by simpa using passed)
      cases h : RC.certifyClosures false a m entry with
      | error => simp [h] at checked
      | ok proof => exact certified_closures_preservation wf proof.down args init adm p

/-! ## The check with the wider rules -/

/-- As `checkTier1Closures`, and when that rejects the entry, the same check
with the wider rules for an erased value bound at type `tagged`, for a
constant that is retained later and for the arms of a case distinction. The first error is the one reported. -/
def checkTier1Wide (a : WordSize) (m : Module) (entry : Name) : Except String Unit :=
  match checkTier1Closures a m entry with
  | .ok _ => .ok ()
  | .error why =>
    if !checkModule a m then .error why
    else
      match RC.certifyClosures true a m entry with
      | .ok _ => .ok ()
      | .error _ => .error why

/-- What the check with closures accepts, the check with the wider rules accepts. -/
theorem checkTier1Wide_of_closures (checked : checkTier1Closures a m entry = .ok ()) :
    checkTier1Wide a m entry = .ok () := by
  simp [checkTier1Wide,checked]

theorem wide_preservation (checked : checkTier1Wide a m entry = .ok ())
    (args : EntryArgs m entry xs base)
    (init : Owned m (start m entry xs rt) [] noSlots base)
    (adm : ExternalOracle.Admissible m o) (p : ExclusivityPolicy a) :
    ∃ inv : State a → Cut a → Prop, RC.Rules true m inv base ∧
      ∃ g : Nat → Cut a, Preserved m p o (start m entry xs rt) base g true ∧
        ∀ n s, atTime m p o (start m entry xs rt) n = .inr s → inv s (g n) := by
  unfold checkTier1Wide at checked
  split at checked
  next plain =>
    exact closures_preservation (by cases h : checkTier1Closures a m entry <;> simp_all)
      args init adm p
  next =>
    split at checked
    · contradiction
    next passed =>
      have wf := checkModule_sound (show checkModule a m from by simpa using passed)
      cases h : RC.certifyClosures true a m entry with
      | error => simp [h] at checked
      | ok proof => exact certified_closures_preservation wf proof.down args init adm p

/-! ## The check with local values at erased parameters -/

/-- As `checkTier1Wide`, and when that rejects the entry, the same check with
the rule that a call or a capture may pass a local object word at an erased or
void parameter of a declaration with a body. Lean's boxed wrappers do so. The
argument is spent. The first error is the one reported. -/
def checkTier1Erased (a : WordSize) (m : Module) (entry : Name) : Except String Unit :=
  match checkTier1Wide a m entry with
  | .ok _ => .ok ()
  | .error why =>
    if !checkModule a m then .error why
    else
      match RC.certifyClosures true a m entry (lax := true) with
      | .ok _ => .ok ()
      | .error _ => .error why

/-- What the check with the wider rules accepts, this check accepts. -/
theorem checkTier1Erased_of_wide (checked : checkTier1Wide a m entry = .ok ()) :
    checkTier1Erased a m entry = .ok () := by
  simp [checkTier1Erased,checked]

/-- The binding facts without the rule for erased parameters are among those with it. -/
theorem represented_lax {s : State a} (h : RC.Represented m s true) :
    RC.Represented m s true true := by
  obtain ⟨c,fr,rt⟩ := s
  unfold RC.Represented at h ⊢
  cases c with
  | code sc k =>
    cases k with
    | «let» d k =>
      simp only [RC.bindingCheck,Option.getD_some,RC.KeptProducer] at h ⊢
      cases e : d.value <;> simp only [e] at h ⊢ <;> try exact h
      case fap =>
        obtain ⟨⟨decl,vs,used,tier,found,mapped,pass⟩,rest⟩ := h
        exact ⟨⟨decl,vs,used,tier,found,mapped,pass.lax⟩,rest⟩
      case pap =>
        obtain ⟨⟨decl,vs,used,tier,found,abi,flag,under,mapped,pass⟩,rest⟩ := h
        exact ⟨⟨decl,vs,used,tier,found,abi,flag,under,mapped,RC.Passed.lax pass⟩,rest⟩
    | _ => exact h
  | _ => exact h

theorem Preserved.relaxed {m : Module} {p : ExclusivityPolicy a} {o : ExternalOracle a}
    {startState : State a} {base : List Location} {g : Nat → Cut a}
    (ok : Preserved m p o startState base g true) : Preserved m p o startState base g true true :=
  ⟨ok.initial,fun n s e => represented_lax (ok.represented n s e),ok.owned,ok.stepUse,
    ok.guard,ok.boundary⟩

/-- As `wide_preservation`. Only the binding facts differ: at a call they do
not say that the argument of an erased parameter is the erased value, since it
may be a small number. If it is a heap reference the run goes wrong at the
call, by the guard `ShapeGuard.argument`. -/
theorem erased_preservation (checked : checkTier1Erased a m entry = .ok ())
    (args : EntryArgs m entry xs base)
    (init : Owned m (start m entry xs rt) [] noSlots base)
    (adm : ExternalOracle.Admissible m o) (p : ExclusivityPolicy a) :
    ∃ inv : State a → Cut a → Prop, RC.Rules true m inv base ∧
      ∃ g : Nat → Cut a, Preserved m p o (start m entry xs rt) base g true true ∧
        ∀ n s, atTime m p o (start m entry xs rt) n = .inr s → inv s (g n) := by
  unfold checkTier1Erased at checked
  split at checked
  next plain =>
    obtain ⟨inv,rules,g,ok,guide⟩ := wide_preservation (xs := xs) (base := base) (rt := rt) (o := o)
      (by cases h : checkTier1Wide a m entry <;> simp_all) args init adm p
    exact ⟨inv,rules,g,ok.relaxed,guide⟩
  next =>
    split at checked
    · contradiction
    next passed =>
      have wf := checkModule_sound (show checkModule a m from by simpa using passed)
      cases h : RC.certifyClosures true a m entry (lax := true) with
      | error => simp [h] at checked
      | ok proof => exact certified_closures_preservation wf proof.down args init adm p

end Fir.LeanIR.Spec
