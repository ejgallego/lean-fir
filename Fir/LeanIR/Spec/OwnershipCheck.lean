import Fir.LeanIR.Spec.OwnershipEntry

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

private def require (P : Prop) [Decidable P] (reason : String) : CheckResult P :=
  if h : P then .ok ⟨h⟩ else .error reason

private def get {α : Type} (o : Option α) (reason : String) :
    Except String {x // o = some x} :=
  match o with
  | some x => .ok ⟨x,rfl⟩
  | none => .error reason

abbrev CheckCall (a : WordSize) (m : Module) :=
  ∀ f (d : Decl) t, m.program.findDecl? f = some d → ImpureType.ofExpr? d.type = some t →
    CheckResult (Callable a m f d.params t)

private def checkLet (a : WordSize) (m : Module) (call : CheckCall a m) (result : ImpureType)
    (Γ : Context) (d : LCNF.LetDecl .impure) (k : Code)
    (next : ∀ Δ, CheckResult (Body a m result Δ k)) :
    CheckResult (Body a m result Γ (.let d k)) := do
  let ⟨u,ty⟩ ← get (ImpureType.ofExpr? d.type) "let type"
  let leaf := fun t (rule : Atomic a m Γ d t) => do
    let fit ← require (fits t u) "let representation"
    let tail ← next (bind Γ d t)
    pure (Cert.mk (atom ty fit.down rule tail.down))
  match rhs : d.value with
  | .lit l => leaf (literalType a l) (literal_ok rhs)
  | .erased => leaf .erased (erased_ok rhs)
  | .ctor info args =>
    let layout ← require (layoutFits a .leanC info) "constructor layout"
    let size ← require (args.size = info.size) "constructor size"
    if ref : info.isRef then
      let obj ← require (ImpureType.ofExpr? d.type = some .object) "constructor type"
      let ⟨Δ,ev⟩ ← get (arguments Γ (fields args.toList) args.toList) "constructor arguments"
      let tail ← next (bind Δ d .object)
      return ⟨constructor_ok obj.down rhs ref layout.down size.down ev tail.down⟩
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
    let callee ← call f d' t found repr
    let fit ← require (fits t u) "call representation"
    let ps := d'.params.toList
    let ⟨Δ,ev⟩ ← get (arguments Γ (signature ps) args.toList) "call arguments"
    let kept ← require (held Δ ps args.toList) "loan across move"
    let tail ← next (bind Δ d t)
    return ⟨send rhs ty found callee.down fit.down ev kept.down tail.down⟩
  | .oproj .. => throw "object projection"
  | .sproj .. | .uproj .. => throw "scalar projection"
  | .unbox .. => throw "unbox"
  | .pap .. | .fvar .. => throw "closure"
  | .isShared .. => throw "isShared"
  | .reset .. | .reuse .. => throw "unexpanded reset"

def checkCode (a : WordSize) (m : Module) (call : CheckCall a m) (result : ImpureType)
    (Γ : Context) : (k : Code) → CheckResult (Body a m result Γ k)
  | .let d k => checkLet a m call result Γ d k (fun Δ => checkCode a m call result Δ k)
  | .return x => do
    let ⟨(t,Δ),use⟩ ← get (access .spend x Γ) "return without ownership"
    let fit ← require (fits t result) "return type"
    let done ← require (spent Δ) "outstanding shares"
    return ⟨ret use fit.down done.down⟩
  | .inc x (n+1) check false k => do
    let ⟨(t,Δ),use⟩ ← get (access (.inc n) x Γ) "retain after move"
    let valid ← require (rcType t check) "retain representation"
    let tail ← checkCode a m call result Δ k
    return ⟨inc use valid.down tail.down⟩
  | .dec x 1 check false none k => do
    let ⟨(t,Δ),use⟩ ← get (access .spend x Γ) "release without ownership"
    let valid ← require (rcType t check) "release representation"
    let tail ← checkCode a m call result Δ k
    return ⟨dec use valid.down tail.down⟩
  | .inc .. | .dec .. => throw "persistent or sized RC"
  | .jp .. | .jmp .. => throw "join"
  | .cases .. => throw "cases"
  | .unreach .. => throw "unreachable"
  | .oset .. | .uset .. | .sset .. | .del .. | .setTag .. => throw "destructive update"

local instance : DecidableEq FVarId := fun x y => decidable_of_iff (x == y) beq_iff_eq

/-- The depth bounds static unfolding of the direct call graph only. Running
out rejects the entry. It does not change execution or limit the theorem. -/
def checkCall (a : WordSize) (m : Module) : Nat → CheckCall a m
  | 0 => fun _ _ _ _ _ => throw "call depth"
  | depth+1 => fun f d t found ty => do
    let reg ← require ((m.metaOf f).initClass = .regular) "nullary or initializer"
    let ne ← require (d.params.isEmpty = false) "nullary call"
    match kind : d.value with
    | .code k =>
      let proof ← checkCode a m (checkCall a m depth) t (parameters d.params.toList) k
      return ⟨regular found reg.down ne.down ty kind proof.down⟩
    | .extern attr =>
      let unique ← require (d.params.toList.map (·.fvarId)).Nodup "duplicate parameter"
      let leaf ← require (isPanicCore f attr = false) "panicCore"
      let value ← require ((t == .erased || t == .void) = false) "void import"
      let mode ← require ((m.metaOf f).resultMode = .owned) "borrowed import result"
      return ⟨foreign found reg.down ne.down ty kind unique.down leaf.down value.down mode.down⟩

structure Certified (a : WordSize) (m : Module) (entry : Name) : Prop where
  init : m.initOrder = []
  target : ∃ d, m.program.findDecl? entry = some d ∧ Target a m entry d.params

def certify (a : WordSize) (m : Module) (entry : Name) : CheckResult (Certified a m entry) := do
  let init ← require (m.initOrder = []) "initialization"
  let ⟨d,found⟩ ← get (m.program.findDecl? entry) "unknown entry"
  let ⟨t,ty⟩ ← get (ImpureType.ofExpr? d.type) "entry type"
  if empty : d.params.isEmpty then
    let kind ← require ((m.metaOf entry).initClass = .simpleGround ∨
      (m.metaOf entry).initClass = .closedLazy ∧ (m.metaOf entry).eager = false) "initializer"
    match body : d.value with
    | .extern _ => throw "nullary import"
    | .code k =>
      let proof ← checkCode a m (checkCall a m m.program.decls.size) t [] k
      return ⟨⟨init.down,d,found,
        constant found (by simpa [Array.isEmpty] using empty) ty body proof.down kind.down⟩⟩
  else
    let proof ← checkCall a m m.program.decls.size entry d t found ty
    return ⟨⟨init.down,d,found,Callable.target proof.down⟩⟩

end Fir.LeanIR.Spec.RC

namespace Fir.LeanIR.Spec
open Lean

/-- Check an entry and its direct callees. An unsupported instruction in a
reachable body rejects the entry. Other declarations still need Module.WF. -/
def checkOwnership (a : WordSize) (m : Module) (entry : Name) : Except String Unit :=
  if !checkModule a m then .error "module"
  else
    match RC.certify a m entry with
    | .ok _ => .ok ()
    | .error why => .error why

variable {a : WordSize} {m : Module} {entry : Name} {xs : Array (Value a)}
  {base : List Location} {rt : Runtime a} {o : ExternalOracle a}

/-- The host may retain additional shares or lend the same share multiple
times. Each borrowed pointer must be among the retained shares. -/
structure EntryArgs (m : Module) (entry : Name) (xs : Array (Value a))
    (base : List Location) : Prop where
  params : ∃ d, m.program.findDecl? entry = some d ∧ RC.Inputs d.params.toList xs.toList
  held : ∀ i ∈ (Roots.arguments {owned := base} m entry xs).borrowed, i ∈ base

theorem checkOwnership_sound (checked : checkOwnership a m entry = .ok ())
    (args : EntryArgs m entry xs base) (rt : Runtime a) :
    m.WF a ∧ WellOwned m (RC.Ready (a := a) m base) base ∧
      RC.Ready m base (start m entry xs rt) (RC.cut []) := by
  unfold checkOwnership at checked
  split at checked
  · contradiction
  next passed =>
    have wf := checkModule_sound (show checkModule a m from by simpa using passed)
    cases h : RC.certify a m entry with
    | error => simp [h] at checked
    | ok proof =>
      obtain ⟨init,d,found,call⟩ := proof.down
      obtain ⟨d',e,inputs⟩ := args.params
      rw [found] at e; cases e
      refine ⟨wf,RC.ready_rules,?_⟩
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
  obtain ⟨wf,rules,beginAt⟩ := checkOwnership_sound checked args rt
  obtain ⟨g,_,guide⟩ := rules.guided wf adm beginAt init p
  exact ⟨g,guide,fun _ _ atN =>
    ⟨guide.owned wf adm atN,fun _ stepEq => guide.stepUse wf adm atN stepEq⟩⟩

theorem checked_executes (checked : checkOwnership a m entry = .ok ())
    (args : EntryArgs m entry xs base)
    (init : Owned m (start m entry xs rt) [] noSlots base)
    (empty : rt.trace = #[]) (adm : ExternalOracle.Admissible m o) (p : ExclusivityPolicy a) :
    ∃ b, Executes m p o entry xs rt b ∧ Fir.Compiler.Behavior.isSafe b ∧
      ∀ c, Executes m p o entry xs rt c → b = c := by
  obtain ⟨wf,rules,beginAt⟩ := checkOwnership_sound checked args rt
  obtain ⟨b,run,unique⟩ := executes_unique m p o entry xs rt empty
  exact ⟨b,run,rules.safe wf adm beginAt init run,unique⟩

end Fir.LeanIR.Spec
