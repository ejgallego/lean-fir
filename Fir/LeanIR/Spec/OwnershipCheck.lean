import Fir.LeanIR.Spec.OwnershipJoin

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

/-- The declarations to be checked, each once. Bodies may call any of them. -/
def Listed (m : Module) (names : List Name) (f : Name) (d : Decl) (t : ImpureType) : Prop :=
  f ∈ names ∧ m.program.findDecl? f = some d ∧ ImpureType.ofExpr? d.type = some t

/-- A body is checked against the declarations it may call. -/
def Checked (tier : Bool) (a : WordSize) (m : Module) (names : List Name) (result : ImpureType)
    (J : Sites) (Γ : Context) (k : Code) : Prop :=
  ∀ R : Assumptions a tier,
    (∀ f d t, Listed m names f d t → Callable R m f d.params t) → Body R m result Γ k J

private def checkLet (tier : Bool) (a : WordSize) (m : Module) (names : List Name) (result : ImpureType)
    (J : Sites) (Γ : Context) (d : LCNF.LetDecl .impure) (k : Code)
    (next : ∀ Δ, CheckResult (Checked tier a m names result J Δ k)) :
    CheckResult (Checked tier a m names result J Γ (.let d k)) := do
  let ⟨u,ty⟩ ← get (ImpureType.ofExpr? d.type) "let type"
  let leaf := fun t (rule : Atomic a m Γ d t) => do
    let fit ← require (fits t u) "let representation"
    let tail ← next (bind Γ d t)
    pure (Cert.mk fun R calls => atom ty fit.down rule (tail.down R calls))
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
    let fit ← require (fits t u) "call representation"
    let ps := d'.params.toList
    let ⟨Δ,ev⟩ ← get (arguments Γ (signature ps) args.toList) "call arguments"
    let kept ← require (held Δ ps args.toList) "loan across move"
    let tail ← next (bind Δ d t)
    return ⟨fun R calls => send rhs ty found (calls f d' t ⟨listed.down,found,repr⟩) fit.down ev kept.down (tail.down R calls)⟩
  | .oproj .. => throw "object projection"
  | .sproj .. | .uproj .. => throw "scalar projection"
  | .unbox .. => throw "unbox"
  | .pap .. | .fvar .. => throw "closure"
  | .isShared .. => throw "isShared"
  | .reset .. | .reuse .. => throw "unexpanded reset"

/-- Lexical continuations checked against the context left at a jump.
A jump cannot invoke a continuation newer than the one it targets. -/
def Plans (tier : Bool) (a : WordSize) (m : Module) (names : List Name) (result : ImpureType)
    (J : Sites) :=
  ∀ j d n L, site j J = some (d,n,L) → ∀ Γ, CheckResult (Checked tier a m names result L Γ d.value)

def noPlans : Plans tier a m names result [] :=
  fun _ _ _ _ ev => by contradiction

local instance : DecidableEq FVarId := fun x y => decidable_of_iff (x == y) beq_iff_eq

def addPlan (rest : Plans tier a m names result J) (f : LCNF.FunDecl .impure) (len : Nat)
    (body : ∀ Γ, CheckResult (Checked tier a m names result J Γ f.value)) :
    Plans tier a m names result ((f,len)::J) := by
  intro j d n L ev
  by_cases same : j = f.fvarId
  · simp [site,same] at ev
    obtain ⟨rfl,rfl,rfl⟩ := ev
    exact body
  · exact rest j d n L (by simpa [site,same] using ev)

mutual
def checkCode (tier : Bool) (a : WordSize) (m : Module) (names : List Name) (result : ImpureType)
    (J : Sites) (plans : Plans tier a m names result J) (Γ : Context) : (k : Code) → CheckResult (Checked tier a m names result J Γ k)
  | .let d k => checkLet tier a m names result J Γ d k (fun Δ => checkCode tier a m names result J plans Δ k)
  | .return x => do
    let ⟨(t,Δ),use⟩ ← get (access .spend x Γ) "return without ownership"
    let fit ← require (fits t result) "return type"
    let done ← require (spent Δ) "outstanding shares"
    return ⟨fun _ _ => ret use fit.down done.down⟩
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
  | .inc .. | .dec .. => throw "persistent RC"
  | .jp d k => do
    let more := addPlan plans d Γ.length fun Δ => checkCode tier a m names result J plans Δ d.value
    let tail ← checkCode tier a m names result ((d,Γ.length)::J) more Γ k
    return ⟨fun R calls => declareJoin (tail.down R calls)⟩
  | .jmp j args => do
    let ⟨(d,n,L),ev⟩ ← get (site j J) "jump target"
    let owned ← require (unborrowed d.params.toList) "borrowed join parameter"
    let ⟨Δ,pass⟩ ← get (arguments Γ (signature d.params.toList) args.toList) "jump arguments"
    let drop ← require (spent (Δ.take (Δ.length - n))) "leaked jump locals"
    let proof ← plans j d n L ev (parameters d.params.toList (Δ.drop (Δ.length - n)))
    return ⟨fun R calls => jump ev owned.down pass drop.down (proof.down R calls)⟩
  | .cases cs => do
    let ⟨(t,_),use⟩ ← get (access .read cs.discr Γ) "branch after move"
    let cover ← require (tier = true ∨ covers t cs.alts) "data-dependent cases"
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
    | cases d; simp_wf; simp only [LCNF.FunDecl.value]; omega
    | rcases cs with ⟨_,_,_,⟨alts⟩⟩; simp_all [LCNF.Cases.alts]; omega

def checkArms (tier : Bool) (a : WordSize) (m : Module) (names : List Name) (result : ImpureType)
    (J : Sites) (plans : Plans tier a m names result J) (Γ : Context) :
    (alts : List (LCNF.Alt .impure)) →
    CheckResult (∀ alt ∈ alts, Checked tier a m names result J Γ alt.getCode)
  | [] => .ok ⟨by simp⟩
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
end


/-- A declaration body or import, assuming only the listed signatures. -/
def Good (tier : Bool) (a : WordSize) (m : Module) (names : List Name) (f : Name) : Prop :=
  ∀ d t, m.program.findDecl? f = some d → ImpureType.ofExpr? d.type = some t →
    ∀ R : Assumptions a tier,
      (∀ f d t, Listed m names f d t → Callable R m f d.params t) → Enters R m f d.params t

def checkDecl (tier : Bool) (a : WordSize) (m : Module) (names : List Name) (f : Name) :
    CheckResult (Good tier a m names f) := do
  let ⟨d,found⟩ ← get (m.program.findDecl? f) "unknown callee"
  let ⟨t,ty⟩ ← get (ImpureType.ofExpr? d.type) "callee type"
  let reg ← require ((m.metaOf f).initClass = .regular) "nullary or initializer"
  let ne ← require (d.params.isEmpty = false) "nullary call"
  match kind : d.value with
  | .code k =>
    let proof ← checkCode tier a m names t [] noPlans (parameters d.params.toList) k
    return ⟨by
      intro d' t' found' ty' R calls
      rw [found] at found'; cases found'
      rw [ty] at ty'; cases ty'
      exact regular found reg.down ne.down ty kind (proof.down R calls)⟩
  | .extern attr =>
    let unique ← require (d.params.toList.map (·.fvarId)).Nodup "duplicate parameter"
    let leaf ← require (isPanicCore f attr = false) "panicCore"
    let value ← require ((t == .erased || t == .void) = false) "void import"
    let mode ← require ((m.metaOf f).resultMode = .owned) "borrowed import result"
    return ⟨by
      intro d' t' found' ty' R _
      rw [found] at found'; cases found'
      rw [ty] at ty'; cases ty'
      exact foreign found reg.down ne.down ty kind unique.down leaf.down value.down mode.down⟩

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
    | cases d; simp_wf; simp only [LCNF.FunDecl.value]; omega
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

theorem listed_rules {tier : Bool} {names : List Name} (good : ∀ f ∈ names, Good tier a m names f) {base : List Location} :
    Rules tier m (Ready (a := a) (Pending (tier := tier) (Listed m names) m) m base) base :=
  pending_rules fun f d t p => good f p.1 d t p.2.1 p.2.2 _ fun _ _ _ => assumed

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
      let proof ← checkCode tier a m names t [] noPlans [] k
      return ⟨⟨init.down,d,_,found,
        constant found (by simpa [Array.isEmpty] using empty) ty body
          (proof.down _ fun _ _ _ => assumed) kind.down,fun _ => listed_rules good.down⟩⟩
  else
    let names := reach m size [entry] [entry]
    let good ← checkAll tier a m names names
    let here ← require (entry ∈ names) "entry"
    return ⟨⟨init.down,d,_,found,
      Enters.target (good.down entry here.down d t found ty _ fun _ _ _ => assumed),
      fun _ => listed_rules good.down⟩⟩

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

theorem certified_sound {tier : Bool} (checked : checkWith tier a m entry = .ok ())
    (args : EntryArgs m entry xs base) (rt : Runtime a) :
    m.WF a ∧ ∃ inv : State a → Cut a → Prop, RC.Rules tier m inv base ∧
      inv (start m entry xs rt) (RC.cut []) := by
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
      refine ⟨wf,_,rules base,?_⟩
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
The last implication identifies the only possible source of UB. -/
structure Preserved (m : Module) (p : ExclusivityPolicy a) (o : ExternalOracle a)
    (startState : State a) (base : List Location) (g : Nat → Cut a) : Prop where
  initial : g 0 = RC.cut []
  owned : ∀ n s, atTime m p o startState n = .inr s →
    Owned m s (g n).vars (g n).slots base
  stepUse : ∀ n s, atTime m p o startState n = .inr s → ∀ next, step m p o s = .inr next →
    StepUse m s next (g n).slots (g (n+1)).slots
      (locals (g n).vars base) (locals (g (n+1)).vars base)
  guard : ∀ n s, atTime m p o startState n = .inr s → ∀ tr,
    step m p o s = .inl (.goesWrong tr) → ShapeGuard s

theorem tier1_preservation (checked : checkTier1Ownership a m entry = .ok ())
    (args : EntryArgs m entry xs base)
    (init : Owned m (start m entry xs rt) [] noSlots base)
    (adm : ExternalOracle.Admissible m o) (p : ExclusivityPolicy a) :
    ∃ inv : State a → Cut a → Prop, RC.Rules true m inv base ∧
      ∃ g : Nat → Cut a, Preserved m p o (start m entry xs rt) base g ∧
        ∀ n s, atTime m p o (start m entry xs rt) n = .inr s → inv s (g n) := by
  obtain ⟨wf,inv,rules,here⟩ := certified_sound (tier := true) checked args rt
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
        (∀ tr, step m p o s = .inl (.goesWrong tr) → ShapeGuard s) := by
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
          (∀ tr, step m p o s = .inl (.goesWrong tr) → ShapeGuard s) := by
        rcases rule with plain | ⟨_,soft⟩
        · have run := plain.progress (policy := p) wf adm own
          refine ⟨?_,fun tr bad => (run.safe tr bad).elim⟩
          intro t e
          cases run with
          | done act => rw [act] at e; contradiction
          | more act paid post => rw [act] at e; cases e; exact ⟨post.aligned,paid⟩
        · exact soft o adm wf
      refine ⟨⟨dst,?_⟩,fun t e => by cases e; exact ⟨fun u h => (use.1 u h).2,use.2⟩⟩
      intro t e
      unfold atN at now e; rw [atTime,now] at e
      change step m p o s = .inr t at e
      obtain ⟨al,paid⟩ := use.1 t e
      exact ⟨closed o adm t e,al,step_ownership wf adm own.heap paid e⟩
  let seq : ∀ n, {c // valid n c} := Nat.rec (motive := fun n => {c // valid n c})
    ⟨initial,zero⟩ (fun n c => (extend n c).choose)
  exact ⟨inv,rules,fun n => (seq n).val,
    ⟨rfl,fun n s e => ((seq n).property s e).2,
     fun n s e => ((extend n (seq n)).choose_spec s e).1,
     fun n s e => ((extend n (seq n)).choose_spec s e).2⟩,
    fun n s e => ((seq n).property s e).1⟩

/-- The extra premise only concerns the representation guards left to
the typed producer. It is unused by tier1_preservation. -/
theorem tier1_safe (checked : checkTier1Ownership a m entry = .ok ())
    (args : EntryArgs m entry xs base)
    (init : Owned m (start m entry xs rt) [] noSlots base)
    (adm : ExternalOracle.Admissible m o) (p : ExclusivityPolicy a)
    (shape : ∀ n s, atTime m p o (start m entry xs rt) n = .inr s →
      ShapeGuard s → ∀ tr, step m p o s ≠ .inl (.goesWrong tr))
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
        exact shape _ _ e (proof.guard _ _ e _ stop) _ stop

end Fir.LeanIR.Spec
