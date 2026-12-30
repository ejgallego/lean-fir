import Fir.LeanIR.Spec.OwnershipTier
import Fir.LeanIR.Spec.OwnershipAnchor

/-! Composition of local ownership proofs. A continuation accounts for the
suspended caller. The active context is checked without access to its
bindings, and may borrow only from shares retained by the caller. -/
namespace Fir.LeanIR.Spec.RC
open Lean Lean.Compiler
variable {a : WordSize} {m : Module} {base : List Location} {s : State a} {c : Cut a}
  {γ δ σ : Locals a} {fr : List (Frame a)} {Γ Δ : Context} {sc : Scope a}
  {t u result : ImpureType} {x : FVarId} {k : Code} {rt : Runtime a}
  {tier clo lax : Bool} {R : Assumptions a tier clo lax} {J : Sites} {hold : List Location}
  {F G : Cells a} {Φ Ψ : Facts}

/-- One checked instruction, landing in a later set. -/
def Steps (tier : Bool) (m : Module) (base : List Location) (later : State a → Cut a → Prop)
    (s : State a) (c : Cut a) : Prop :=
  Owned m s c.vars c.slots base → ∀ p : ExclusivityPolicy a, ∃ dst, Permitted tier m base p s c dst ∧
    ∀ o : ExternalOracle a, ExternalOracle.Admissible m o →
      ∀ next, step m p o s = .inr next → later next dst

/-- A listed constant is backed by a body whose class permits a direct
call. Both the code and the metadata come from the declaration checker. -/
def ConstantBody (m : Module) (f : Name) : Prop :=
  ∃ d k, m.program.findDecl? f = some d ∧ d.value = .code k ∧
    ((m.metaOf f).initClass = .simpleGround ∨
      (m.metaOf f).initClass = .closedLazy ∧ (m.metaOf f).eager = false)

/-- A local producer checked without using the declaration table. -/
@[simp] def NonCall : LCNF.LetValue .impure → Prop
  | .pap .. | .fvar .. | .fap .. => False
  | _ => True

/-- The argument traversal has succeeded on this caller's scope. Keep its
typed values so erased argument positions can be recovered even when a
different position still needs a runtime representation check. With `lax` the
argument at an erased or void parameter is only known to be an object word. -/
def NamedArguments (m : Module) (sc : Scope a) (f : Name) (args : Array Arg)
    (lax : Bool := false) : Prop :=
  match lax with
  | false => ∃ (decl : Decl) (vs : Array (Value a)) (used : List Location) (tier : Bool),
    m.program.findDecl? f = some decl ∧ args.mapM sc.arg = .ok vs ∧
    Passed (callSignature tier decl.params.toList) vs.toList used
  | true => ∃ (decl : Decl) (vs : Array (Value a)) (used : List Location) (tier : Bool),
    m.program.findDecl? f = some decl ∧ args.mapM sc.arg = .ok vs ∧
    Passed (laxSignature tier decl.params.toList) vs.toList used

/-- The captures of a partial application were checked against the first
parameters of a closure target. As for a call, one of them may still need a
runtime representation check. -/
def Captures (m : Module) (sc : Scope a) (f : Name) (args : Array Arg)
    (lax : Bool := false) : Prop :=
  ∃ (decl : Decl) (vs : Array (Value a)) (used : List Location) (tier : Bool),
    m.program.findDecl? f = some decl ∧ boxedABI decl = true ∧
    (m.metaOf f).boxedABI = true ∧ args.size < decl.params.size ∧
    args.mapM sc.arg = .ok vs ∧
    Passed (signatureFor lax tier (decl.params.toList.take args.size)) vs.toList used

/-- The arguments of an application are object words, and there is one. -/
def BoxedArguments (sc : Scope a) (args : Array Arg) : Prop :=
  args.isEmpty = false ∧ ∃ (vs : Array (Value a)) (used : List Location),
    args.mapM sc.arg = .ok vs ∧ Passed (fields args.toList) vs.toList used

/-- A checked binding cannot introduce a closure operation, unless the
certificate allows closures (`clo`, off by default). With `lax`, also off by
default, a local object word may stand at an erased parameter. For producers
which require a kept destination the continuation receives the original value.
A nullary call also carries its checked constant declaration. -/
def KeptProducer (m : Module) (sc : Scope a) (d : LCNF.LetDecl .impure)
    (clo : Bool := false) (lax : Bool := false) : Prop :=
  match d.value, clo with
  | .lit _, _ | .ctor .., _ | .box .., _ | .oproj .., _ =>
      ∀ t, ImpureType.ofExpr? d.type = some t → t ≠ .erased ∧ t ≠ .void
  | .fap f args, _ => NamedArguments m sc f args lax ∧
      (args = #[] → ConstantBody m f ∧
      ∀ t, ImpureType.ofExpr? d.type = some t → t ≠ .erased ∧ t ≠ .void)
  | .pap f args, true => Captures m sc f args lax ∧
      ∀ t, ImpureType.ofExpr? d.type = some t → t ≠ .erased ∧ t ≠ .void
  | .fvar _ args, true => BoxedArguments sc args ∧
      ∀ t, ImpureType.ofExpr? d.type = some t → t ≠ .erased ∧ t ≠ .void
  | other, _ => NonCall other

theorem keptProducer_of_type {d : LCNF.LetDecl .impure}
    (ty : ImpureType.ofExpr? d.type = some t) (kept : t ≠ .erased ∧ t ≠ .void)
    (direct : NonCall d.value) :
    KeptProducer m sc d clo lax := by
  have all : ∀ u, ImpureType.ofExpr? d.type = some u → u ≠ .erased ∧ u ≠ .void := by
    intro u h
    cases ty.symm.trans h
    exact kept
  unfold KeptProducer
  cases eq : d.value <;> first | exact all | rw [eq] at direct; exact direct | rw [eq] at direct; contradiction

theorem namedArguments {f : Name} {args : Array Arg} {decl : Decl} {vs : Array (Value a)}
    {used : List Location} {loose : Bool} (found : m.program.findDecl? f = some decl)
    (mapped : args.mapM sc.arg = .ok vs) (kept : loose = true → lax = true)
    (passed : Passed (signatureFor loose tier decl.params.toList) vs.toList used) :
    NamedArguments m sc f args lax := by
  cases lax with
  | false =>
    cases loose with
    | false => exact ⟨decl,vs,used,tier,found,mapped,passed⟩
    | true => cases kept rfl
  | true => exact ⟨decl,vs,used,tier,found,mapped,passed.relax (lax := true) fun _ => rfl⟩

/-- Calls checked against a nonempty parameter list cannot enter the cache
protocol. Use the arity witness already supplied by argument checking. -/
theorem keptProducer_lax {d : LCNF.LetDecl .impure} {f : Name} {args : Array Arg}
    {decl : Decl} {vs : Array (Value a)} {used : List Location} {loose : Bool}
    (rhs : d.value = .fap f args) (found : m.program.findDecl? f = some decl)
    (nonempty : decl.params.isEmpty = false)
    (mapped : args.mapM sc.arg = .ok vs)
    (kept : loose = true → lax = true)
    (passed : Passed (signatureFor loose tier decl.params.toList) vs.toList used) :
    KeptProducer m sc d clo lax := by
  simp only [KeptProducer, rhs]
  refine ⟨namedArguments found mapped kept passed,?_⟩
  intro eq
  subst args
  rw [Array.mapM_eq_mapM_toList] at mapped
  change Except.ok #[] = Except.ok vs at mapped
  cases mapped
  have nil : signatureFor loose tier decl.params.toList = [] := by
    generalize signatureFor loose tier decl.params.toList = ts at passed ⊢
    cases passed
    rfl
  have empty : decl.params.isEmpty = true := by
    cases loose <;> simpa [signatureFor, laxSignature, callSignature, Array.isEmpty] using nil
  exact (Bool.false_ne_true (nonempty.symm.trans empty)).elim

theorem keptProducer_call {d : LCNF.LetDecl .impure} {f : Name} {args : Array Arg}
    {decl : Decl} {vs : Array (Value a)} {used : List Location}
    (rhs : d.value = .fap f args) (found : m.program.findDecl? f = some decl)
    (nonempty : decl.params.isEmpty = false)
    (mapped : args.mapM sc.arg = .ok vs)
    (passed : Passed (callSignature tier decl.params.toList) vs.toList used) :
    KeptProducer m sc d clo lax :=
  keptProducer_lax (loose := false) rhs found nonempty mapped nofun passed

/-- On a successful return, `checkedValue` preserves the local. A failing
representation guard has no successful outcome to preserve. -/
def ReturnFixed (sc : Scope a) (x : FVarId) : Prop :=
  ∀ t v w, sc.result = some t → sc.get x = .ok v → checkedValue v t = .ok w → w = v

theorem returnFixed_of_check {v : Value a} (res : sc.result = some t)
    (get : sc.get x = .ok v) (ok : HasType v t ∨ checkedValue v t = .error .invalid) :
    ReturnFixed sc x := by
  intro u w w' ur wr h
  cases res.symm.trans ur
  cases get.symm.trans wr
  rcases ok with val | bad
  · exact Except.ok.inj (h.symm.trans val)
  · rw [bad] at h; contradiction

/-- The actual arguments of a successful jump already satisfy the original
parameter types, including erased parameters. -/
def JumpInputs (sc : Scope a) (j : FVarId) (args : Array Arg) : Prop :=
  ∀ (jc : Join a) vs e, sc.joins.lookup j = some jc → args.mapM sc.arg = .ok vs →
    bindParams jc.env jc.decl.params vs = .ok e → Inputs jc.decl.params.toList vs.toList

theorem jumpInputs_of_check {j : FVarId} {args : Array Arg}
    {jc : Join a} {vs : Array (Value a)}
    (found : sc.joins.lookup j = some jc) (values : args.mapM sc.arg = .ok vs)
    (ok : Inputs jc.decl.params.toList vs.toList ∨ Mismatch jc.decl.params.toList vs.toList) :
    JumpInputs sc j args := by
  intro k ws e fk fw bind
  cases found.symm.trans fk
  cases values.symm.trans fw
  rcases ok with good | mismatch
  · exact good
  · rw [mismatch.bindAt] at bind; contradiction

/-- Only the binding instructions need an additional fact. Keep that fact
with the checker derivation, independently of the ownership and fault rules
which permit a broader set of machine steps. -/
def bindingCheck (m : Module) :
    Control a → (clo : Bool := false) → (lax : Bool := false) → Option Prop
  | .code sc (.let d _), clo, lax => some (KeptProducer m sc d clo lax)
  | .code sc (.return x), _, _ => some (ReturnFixed sc x)
  | .code sc (.jmp j args), _, _ => some (JumpInputs sc j args)
  | _, _, _ => none

def Represented (m : Module) (s : State a) (clo : Bool := false) (lax : Bool := false) : Prop :=
  (bindingCheck m s.control clo lax).getD True

/-- Ask for the checker fact at the corresponding introduction sites.
For all other instructions this reduces to the original step proof. -/
def WithCheck (m : Module) (s : State a) (P : Prop) (clo : Bool := false) (lax : Bool := false) : Prop :=
  match bindingCheck m s.control clo lax with
  | some check => check ∧ P
  | none => P

theorem withCheck_iff {P : Prop} : WithCheck m s P clo lax ↔ Represented m s clo lax ∧ P := by
  unfold WithCheck Represented
  cases bindingCheck m s.control clo lax <;> simp

/-- States that are safe assuming R after at least one step. With R empty
this is membership in a WellOwned invariant. Assumptions close recursion. -/
def Ready (R : Assumptions a tier clo lax) (m : Module) (base : List Location)
    (s : State a) (c : Cut a) : Prop :=
  ∃ inv : State a → Cut a → Prop,
    (∀ s c, inv s c → WithCheck m s (Steps tier m base (fun t d => inv t d ∨ R base t d) s c) clo lax) ∧ inv s c

abbrev Soon (R : Assumptions a tier clo lax) (m : Module) (base : List Location)
    (s : State a) (c : Cut a) : Prop := Ready R m base s c ∨ R base s c

theorem ready_step (here : Ready R m base s c) : Steps tier m base (Soon R m base) s c := by
  obtain ⟨inv,rules,here⟩ := here
  intro pre p
  obtain ⟨dst,rule,more⟩ := (withCheck_iff.mp (rules s c here)).2 pre p
  exact ⟨dst,rule,fun o adm next e => (more o adm next e).imp (fun h => ⟨inv,rules,h⟩) id⟩

theorem Ready.represented (here : Ready R m base s c) : Represented m s clo lax := by
  obtain ⟨inv,rules,here⟩ := here
  exact (withCheck_iff.mp (rules s c here)).1

theorem soonWith (h : WithCheck m s (Steps tier m base (Soon R m base) s c) clo lax) :
    Ready R m base s c := by
  refine ⟨fun st src => (st = s ∧ src = c) ∨ Ready R m base st src,?_,.inl ⟨rfl,rfl⟩⟩
  intro st src here
  have plan : Represented m st clo lax ∧ Steps tier m base (Soon R m base) st src := by
    rcases here with ⟨rfl,rfl⟩ | valid
    · exact withCheck_iff.mp h
    · exact ⟨valid.represented,ready_step valid⟩
  refine withCheck_iff.mpr ⟨plan.1,?_⟩
  intro pre p
  obtain ⟨dst,rule,next⟩ := plan.2 pre p
  exact ⟨dst,rule,fun o adm st e => (next o adm st e).imp .inr id⟩

theorem readyWith (h : WithCheck m s (Steps tier m base (Ready R m base) s c) clo lax) :
    Ready R m base s c := by
  obtain ⟨checked,h⟩ := withCheck_iff.mp h
  exact soonWith (withCheck_iff.mpr ⟨checked,fun pre p =>
    let ⟨d,rule,next⟩ := h pre p; ⟨d,rule,fun o adm st e => .inl (next o adm st e)⟩⟩)

def Plain (m : Module) (base : List Location) (later : State a → Cut a → Prop)
    (s : State a) (c : Cut a) : Prop :=
  Owned m s c.vars c.slots base → ∀ p : ExclusivityPolicy a, ∃ dst, Instruction m base s c dst ∧
    ∀ o : ExternalOracle a, ExternalOracle.Admissible m o →
      ∀ next, step m p o s = .inr next → later next dst

theorem soon (h : WithCheck m s (Plain m base (Soon R m base) s c) clo lax) :
    Ready R m base s c := by
  obtain ⟨checked,h⟩ := withCheck_iff.mp h
  exact soonWith (withCheck_iff.mpr ⟨checked,fun pre p =>
    let ⟨d,rule,next⟩ := h pre p; ⟨d,.inl rule,next⟩⟩)

theorem ready (h : WithCheck m s (Plain m base (Ready R m base) s c) clo lax) :
    Ready R m base s c := by
  obtain ⟨checked,h⟩ := withCheck_iff.mp h
  exact readyWith (withCheck_iff.mpr ⟨checked,fun pre p =>
    let ⟨d,rule,next⟩ := h pre p; ⟨d,.inl rule,next⟩⟩)

theorem Ready.mono {S : Assumptions a tier clo lax}
    (sub : ∀ b s c, R b s c → S b s c) (h : Ready R m base s c) : Ready S m base s c := by
  obtain ⟨inv,rules,here⟩ := h
  refine ⟨inv,fun s c h => ?_,here⟩
  obtain ⟨checked,plan⟩ := withCheck_iff.mp (rules s c h)
  refine withCheck_iff.mpr ⟨checked,?_⟩
  intro pre p
  obtain ⟨d,rule,next⟩ := plan pre p
  exact ⟨d,rule,fun o adm st e => (next o adm st e).imp id (sub _ _ _)⟩

/-- Assumptions that are themselves Ready can be discharged. -/
theorem collapse (all : ∀ s c, R base s c → Ready R m base s c) :
    Rules tier m (Ready R m base) base := by
  intro s c here pre p
  obtain ⟨d,rule,next⟩ := ready_step here pre p
  exact ⟨d,rule,fun o adm st e => (next o adm st e).elim id (all _ _)⟩

/-- The slots that the bindings hold open are the open slots of the state. -/
abbrev cut (γ : Locals a) : Cut a := ⟨γ,holes γ⟩

/-- Suspended bodies. Their shares count towards the roots, and the cells `F` that they list are anchored in the bindings
`σ`. The body that runs keeps these cells. -/
structure Stack (m : Module) (base : List Location) (fr : List (Frame a)) (σ : Locals a) (F : Cells a)
    (held : List Location) : Prop where
  aligned : env σ = bindings (.ret .erased) fr
  saved : ∀ r, savedRoots m fr r = {r with owned := held ++ r.owned}
  cells : ∀ c ∈ F, Anchored F (locals σ base).owned (holes σ) c.loc
  loans : ∀ i ∈ (locals σ base).borrowed, Anchored F (locals σ base).owned (holes σ) i

/-- The cells of the frames come back as they were. -/
def Returns (R : Assumptions a tier clo lax) (m : Module) (base : List Location) (fr : List (Frame a)) (σ : Locals a)
    (t : ImpureType) (F : Cells a) : Prop :=
  ∀ v rt, HasType v t → Kept rt.heap F → Ready R m base ⟨.ret v,fr,rt⟩ (cut σ)

/-- What holds in a body: the bindings fit the context, the listed cells are as they were, the facts hold, and each loan
has an anchor. -/
structure Here (J : Sites) (result : ImpureType) (Φ : Facts) (F : Cells a) (base : List Location) (σ : Locals a)
    (h : Heap a) (sc : Scope a) (Γ : Context) (γ : Locals a) (G : Cells a) : Prop where
  model : Models (locals σ base).owned Γ γ
  names : sc.env = env γ
  res : sc.result = some result
  joins : Captured J sc.joins sc.env
  more : ∀ c ∈ F, c ∈ G
  kept : Kept h G
  facts : Φ.Hold G (Anchored F (locals σ base).owned (holes σ)) sc.env
  loans : ∀ i ∈ (locals (γ ++ σ) base).borrowed, Anchored G (locals (γ ++ σ) base).owned (holes (γ ++ σ)) i

def Body {a : WordSize} {tier clo lax : Bool} (R : Assumptions a tier clo lax) (m : Module) (result : ImpureType) (Γ : Context) (k : Code) (J : Sites := [])
    (Φ : Facts := []) : Prop :=
  ∀ {base fr σ F hold}, Stack m base fr σ F hold → Returns R m base fr σ result F →
    ∀ (rt : Runtime a) (sc : Scope a) (γ : Locals a) (G : Cells a), Here J result Φ F base σ rt.heap sc Γ γ G →
      Ready R m base ⟨.code sc k,fr,rt⟩ (cut (γ ++ σ))

theorem splitRoots (γ σ : Locals a) (base : List Location) :
    (locals (γ ++ σ) base).owned = (locals γ (locals σ base).owned).owned ∧
    (locals (γ ++ σ) base).borrowed =
      (locals γ (locals σ base).owned).borrowed ++ (locals σ base).borrowed := by
  induction γ with
  | nil => exact ⟨rfl,rfl⟩
  | cons b γ ih =>
    cases b with
    | mk x v r => cases r <;> cases e : v.loc? <;> simp [locals,e,ih.1,ih.2]

/-- Adding a value commutes with the held shares up to their order. -/
theorem heldAdd (r : Roots) (v : Value a) (b : Bool) (hold : List Location) :
    (Roots.add {r with owned := hold ++ r.owned} v b).owned.Perm (hold ++ (r.add v b).owned) ∧
    (Roots.add {r with owned := hold ++ r.owned} v b).borrowed = (r.add v b).borrowed := by
  cases e : v.loc? <;> cases b <;> simp [Roots.add,e]
  exact List.perm_middle.symm

theorem Stack.done (stack : Stack m base [] σ F hold) : holes σ = noSlots := by
  have := stack.aligned
  cases σ with
  | nil => rfl
  | cons => simp [env,bindings] at this

theorem Stack.align (stack : Stack m base fr σ F hold) (eq : sc.env = env γ) :
    Aligned (γ ++ σ) (.code sc k) fr := by
  change env (γ ++ σ) = sc.env ++ bindings (.ret .erased) fr
  rw [eq,← stack.aligned]; exact List.map_append

theorem Stack.owners (stack : Stack m base fr σ F hold) (γ : Locals a) :
    (codeRoots m fr (γ ++ σ) base).owned = hold ++ (locals γ (locals σ base).owned).owned := by
  rw [codeRoots,stack.saved]; exact congrArg (hold ++ ·) (splitRoots γ σ base).1

theorem Stack.lenders (stack : Stack m base fr σ F hold) (γ : Locals a) :
    (codeRoots m fr (γ ++ σ) base).borrowed =
      (locals γ (locals σ base).owned).borrowed ++ (locals σ base).borrowed := by
  rw [codeRoots,stack.saved]; exact (splitRoots γ σ base).2

/-- A change of the lexical owners is the same change of the roots: the held
shares stay in place. -/
theorem Stack.under {δ : Locals a} {ts : List Location}
    (stack : Stack m base fr σ F hold)
    (move : (locals δ (locals σ base).owned).owned.Perm
      (ts ++ (locals γ (locals σ base).owned).owned)) :
    (codeRoots m fr (δ ++ σ) base).owned.Perm (ts ++ (codeRoots m fr (γ ++ σ) base).owned) := by
  rw [stack.owners,stack.owners]
  refine (move.append_left hold).trans ?_
  rw [← List.append_assoc,← List.append_assoc]
  exact List.perm_append_comm.append_right _

theorem Stack.same {δ : Locals a} (stack : Stack m base fr σ F hold)
    (move : (locals δ (locals σ base).owned).owned.Perm (locals γ (locals σ base).owned).owned) :
    (codeRoots m fr (δ ++ σ) base).owned.Perm (codeRoots m fr (γ ++ σ) base).owned :=
  stack.under (ts := []) move

theorem pendingRoots (xs : List (Value a)) (r : Roots) :
    (xs.foldl (fun acc v => acc.add v) r).owned = (xs.filterMap Value.loc?).reverse ++ r.owned ∧
    (xs.foldl (fun acc v => acc.add v) r).borrowed = r.borrowed := by
  induction xs generalizing r with
  | nil => exact ⟨rfl,rfl⟩
  | cons v xs ih =>
    obtain ⟨own,loan⟩ := ih (r.add v)
    simp only [List.foldl_cons]
    rw [own,loan]
    cases e : v.loc? <;> simp [Roots.add,e]

/-- A pending application holds the shares of its arguments. This is how a
stack comes to hold shares; no rule of first-order code pushes such a frame. -/
theorem Stack.apply (stack : Stack m base fr σ F hold) (xs : Array (Value a)) :
    Stack m base (.apply xs :: fr) σ F
      (hold ++ (xs.toList.filterMap Value.loc?).reverse) := by
  refine ⟨?_,fun r => ?_,stack.cells,stack.loans⟩
  · rw [stack.aligned]; simp [bindings]
  · have h := pendingRoots xs.toList r
    change savedRoots m fr (xs.foldl (fun acc v => acc.add v) r) = _
    rw [stack.saved,← Array.foldl_toList]
    cases r' : xs.toList.foldl (fun acc v => acc.add v) r with
    | mk o b =>
      rw [r'] at h
      simp only at h
      simp [h.1,h.2]

/-! ### Open objects

An open object has one share, and the binding that holds it is no operand. So a
step reaches neither the objects that the body holds open nor those of a frame
below. -/

theorem holes_under (same : holes δ = holes γ) : holes (δ ++ σ) = holes (γ ++ σ) := by
  funext i j; rw [holes_append,holes_append,same]

/-- A step that keeps the roles `hollow` keeps the open slots. -/
theorem framedStep {h : Runtime a} (same : holes δ = holes γ) (rule : DataRule m base h fr sc (γ ++ σ) (δ ++ σ) k)
    (framed : Framed h.heap (holes (γ ++ σ)) (codeRoots m fr (δ ++ σ) base)) :
    Instruction m base ⟨.code sc k,fr,h⟩ (cut (γ ++ σ)) (cut (δ ++ σ)) := by
  rw [show cut (δ ++ σ) = ⟨δ ++ σ,holes (γ ++ σ)⟩ by rw [cut,holes_under same]]
  exact .framed rule framed

theorem controlStep {ctrl : Control a} (same : holes δ = holes γ)
    (rule : ControlRule m base rt (γ ++ σ) (δ ++ σ) (holes (γ ++ σ)) ctrl fr) :
    Instruction m base ⟨ctrl,fr,rt⟩ (cut (γ ++ σ)) (cut (δ ++ σ)) := by
  rw [show cut (δ ++ σ) = ⟨δ ++ σ,holes (γ ++ σ)⟩ by rw [cut,holes_under same]]
  exact .control rule

theorem Stack.count (stack : Stack m base fr σ F hold) (i : Location) :
    hollows σ i ≤ (codeRoots m fr σ base).owned.count i := by
  have := countLocals σ base i
  rw [codeRoots,stack.saved,List.count_append]
  omega

theorem Stack.reserved (stack : Stack m base fr σ F hold) :
    Reserved (holes σ) (codeRoots m fr σ base).shares := by
  intro i ne
  obtain ⟨j,opened⟩ := Classical.not_forall.mp ne
  exact Nat.lt_of_lt_of_le (holes_hollows (by simpa using opened)) (stack.count i)

/-- The body cannot name an open object. -/
theorem Stack.sealed {i : Location} {j : Nat} (stack : Stack m base fr σ F hold)
    (one : (codeRoots m fr (γ ++ σ) base).owned.count i = 1) (free : i ∉ (codeRoots m fr (γ ++ σ) base).borrowed)
    (read : Reads x v (γ ++ σ)) (opened : holes (γ ++ σ) i j) : v.loc? ≠ some i := by
  intro e
  rw [codeRoots,stack.saved] at one free
  rw [List.count_append] at one
  rcases reads_root (l := base) read e with loan | more
  · exact free loan
  · have := holes_hollows opened
    omega

theorem Stack.apart {h : Heap a} {i : Location} {j : Nat} (stack : Stack m base fr σ F hold)
    (pre : Permissions h (holes (γ ++ σ)) (codeRoots m fr (γ ++ σ) base)) (read : Reads x v (γ ++ σ))
    (opened : holes (γ ++ σ) i j) : v.loc? ≠ some i :=
  stack.sealed (pre.openSlot i j opened).1 (pre.openSlot i j opened).2.2.1 read opened

theorem Stack.closedRead {h : Heap a} {i : Location} (stack : Stack m base fr σ F hold)
    (framed : Framed h (holes (γ ++ σ)) (codeRoots m fr (γ ++ σ) base)) (read : Reads x v (γ ++ σ))
    (e : v.loc? = some i) : Closed (holes (γ ++ σ)) i := fun j => Bool.eq_false_iff.mpr fun opened =>
  stack.sealed (framed.owned i j opened) (fun mem => by simp [framed.away i mem j] at opened) read opened e

theorem _root_.Fir.LeanIR.Spec.Permissions.inside {h : Heap a} {ω : OpenSlots} {r : Roots} (pre : Permissions h ω r)
    (ok : Maintained m h ω r.shares) {i : Location} {j : Nat} (opened : ω i j) : i < h.size := by
  obtain ⟨_,e,_⟩ := ok.account.liveAt (i := i) (Nat.add_pos_left (by
    change 0 < List.count i r.owned; rw [(pre.openSlot i j opened).1]; exact Nat.one_pos) _)
  exact (Array.getElem?_eq_some_iff.mp e).choose

/-- What a step must keep, from the counts and the loans. -/
theorem Stack.framed {h : Heap a} {δ : Locals a} (stack : Stack m base fr σ F hold)
    (pre : Permissions h (holes (γ ++ σ)) (codeRoots m fr (γ ++ σ) base)) (back : ∀ i ∈ (codeRoots m fr (δ ++ σ) base).borrowed,
      CallerOwned h (holes (γ ++ σ)) (codeRoots m fr (δ ++ σ) base) i)
    (same : holes δ = holes γ)
    (loans : ∀ i ∈ (locals δ (locals σ base).owned).borrowed, i ∈ (locals γ (locals σ base).owned).borrowed)
    (once : ∀ i j, holes (γ ++ σ) i j → (codeRoots m fr (δ ++ σ) base).owned.count i ≤ 1) :
    Framed h (holes (γ ++ σ)) (codeRoots m fr (δ ++ σ) base) := by
  refine ⟨fun i j opened => ?_,fun i mem j => ?_,back⟩
  · have := once i j opened
    rw [← holes_under same] at opened
    have some := holes_hollows opened
    have := countLocals (δ ++ σ) base i
    rw [codeRoots,stack.saved,List.count_append] at *
    omega
  · refine Bool.eq_false_iff.mpr fun opened => (pre.openSlot i j opened).2.2.1 ?_
    rw [stack.lenders] at mem ⊢
    exact List.mem_append.mpr ((List.mem_append.mp mem).imp (loans i) id)

theorem Stack.gain {h : Heap a} {δ : Locals a} {w : Value a} {n : Nat}
    (stack : Stack m base fr σ F hold)
    (pre : Permissions h (holes (γ ++ σ)) (codeRoots m fr (γ ++ σ) base)) (back : ∀ i ∈ (codeRoots m fr (δ ++ σ) base).borrowed,
      CallerOwned h (holes (γ ++ σ)) (codeRoots m fr (δ ++ σ) base) i)
    (same : holes δ = holes γ)
    (loans : ∀ i ∈ (locals δ (locals σ base).owned).borrowed, i ∈ (locals γ (locals σ base).owned).borrowed)
    (away : ∀ i j, holes (γ ++ σ) i j → w.loc? ≠ some i)
    (move : (codeRoots m fr (δ ++ σ) base).owned.Perm
      (tokens w n ++ (codeRoots m fr (γ ++ σ) base).owned)) :
    Framed h (holes (γ ++ σ)) (codeRoots m fr (δ ++ σ) base) := by
  refine stack.framed pre back same loans fun i j opened => ?_
  have none : (tokens w n).count i = 0 := by
    have ne := away i j opened
    cases e : w.loc? with
    | none => simp [tokens,e]
    | some l => rw [e] at ne; simp [tokens,e,List.count_replicate]; exact fun h => (ne (by rw [h])).elim
  rw [move.count_eq,List.count_append,none,(pre.openSlot i j opened).1]
  exact Nat.le_refl _

theorem Stack.spend {h : Heap a} {δ : Locals a} {ts : List Location}
    (stack : Stack m base fr σ F hold)
    (pre : Permissions h (holes (γ ++ σ)) (codeRoots m fr (γ ++ σ) base)) (back : ∀ i ∈ (codeRoots m fr (δ ++ σ) base).borrowed,
      CallerOwned h (holes (γ ++ σ)) (codeRoots m fr (δ ++ σ) base) i)
    (same : holes δ = holes γ)
    (loans : ∀ i ∈ (locals δ (locals σ base).owned).borrowed, i ∈ (locals γ (locals σ base).owned).borrowed)
    (move : (codeRoots m fr (γ ++ σ) base).owned.Perm (ts ++ (codeRoots m fr (δ ++ σ) base).owned)) :
    Framed h (holes (γ ++ σ)) (codeRoots m fr (δ ++ σ) base) := by
  refine stack.framed pre back same loans fun i j opened => ?_
  have := (pre.openSlot i j opened).1
  rw [move.count_eq,List.count_append] at this
  omega

/-- A new owned name for a value that is not open. -/
theorem Stack.fresh {h : Heap a} {ω : OpenSlots} {δ : Locals a} {y : FVarId} {w : Value a}
    (stack : Stack m base fr σ F hold)
    (framed : Framed h ω (codeRoots m fr (δ ++ σ) base)) (away : ∀ i j, ω i j → w.loc? ≠ some i)
    :
    Framed h ω (codeRoots m fr ((⟨y,w,.own 0⟩ :: δ) ++ σ) base) := by
  have same : (locals (⟨y,w,.own 0⟩ :: δ) (locals σ base).owned).borrowed =
      (locals δ (locals σ base).owned).borrowed := by cases e : w.loc? <;> simp [locals,e]
  have lent : ∀ i ∈ (codeRoots m fr ((⟨y,w,.own 0⟩ :: δ) ++ σ) base).borrowed,
      i ∈ (codeRoots m fr (δ ++ σ) base).borrowed := by
    intro i mem; rw [stack.lenders] at mem ⊢; rwa [same] at mem
  refine ⟨fun i j opened => ?_,fun i mem => framed.away i (lent i mem),
    fun i mem => (framed.loans i (lent i mem)).mono fun l mem => ?_⟩
  · have old := framed.owned i j opened
    have ne := away i j opened
    rw [stack.owners,List.count_append] at old ⊢
    cases e : w.loc? with
    | none => simpa [locals,e] using old
    | some l =>
      rw [e] at ne
      have : l ≠ i := fun h => ne (by rw [h])
      simpa [locals,e,List.count_cons,this] using old
  · rw [stack.owners] at mem ⊢
    refine List.mem_append.mpr ((List.mem_append.mp mem).imp_right fun mem => ?_)
    cases e : w.loc? <;> simp [locals,e,mem]

theorem extend {v : Value a} (read : Reads x v γ) (σ : Locals a) : Reads x v (γ ++ σ) := by
  induction read with
  | here ne => exact .here ne
  | there ne _ ih => exact .there ne ih

theorem _root_.Fir.LeanIR.Spec.Backed.mono {h : Heap a} {r s : Roots} {i : Location} (b : Backed h r i)
    (sub : ∀ l ∈ r.owned, l ∈ s.owned) : Backed h s i := by
  induction b with
  | own mem => exact .own (sub _ mem)
  | permanent per => exact .permanent per
  | field _ e lc ev pt ih => exact .field ih e lc ev pt

theorem _root_.Fir.LeanIR.Spec.Backed.push {h : Heap a} {r : Roots} {i : Location} (b : Backed h r i) (c : HeapCell a) :
    Backed (h.push c) r i := by
  have keep {j : Nat} {d : HeapCell a} (e : h[j]? = some d) : (h.push c)[j]? = some d := by
    have ne := Nat.ne_of_lt (Array.getElem?_eq_some_iff.mp e).choose
    rw [Array.getElem?_push]; simp [ne,e]
  induction b with
  | own mem => exact .own mem
  | permanent per => obtain ⟨d,e,rest⟩ := per; exact .permanent ⟨d,keep e,rest⟩
  | field _ e lc ev pt ih => exact .field ih (keep e) lc ev pt

/-- The destination of a step that binds a value with a share. The heap may have a new cell. -/
theorem Stack.bindTo {h g : Heap a} (stack : Stack m base fr σ F hold) (y : FVarId) (w : Value a)
    (names : sc.env = env γ) (grow : g = h ∨ ∃ c, g = h.push c)
    (back : ∀ i ∈ (codeRoots m fr (γ ++ σ) base).borrowed, Backed h (codeRoots m fr (γ ++ σ) base) i) :
    Destination m base g (boundScope sc y w) fr ((⟨y,w,.own 0⟩ :: γ) ++ σ) := by
  refine ⟨fun _ => stack.align (sc := boundScope sc y w) (congrArg ((y,w) :: ·) names),fun i mem => ?_⟩
  have old : i ∈ (codeRoots m fr (γ ++ σ) base).borrowed := by
    rw [stack.lenders] at mem ⊢
    cases e : w.loc? <;> simpa [locals,e] using mem
  have path := (back i old).mono (s := codeRoots m fr ((⟨y,w,.own 0⟩ :: γ) ++ σ) base) (by
    intro l mem
    rw [stack.owners] at mem ⊢
    refine List.mem_append.mpr ((List.mem_append.mp mem).imp_right fun mem => ?_)
    cases e : w.loc? <;> simp [locals,e,mem])
  rcases grow with rfl | ⟨c,rfl⟩
  · exact path
  · exact path.push c

/-! ### Anchors of the frames below -/

theorem Stack.ownersLive (stack : Stack m base fr σ F hold) {o : OpenSlots}
    (pre : Ownership m rt (codeRoots m fr γ base) o) : ∀ i ∈ (locals γ base).owned, LiveAt rt.heap i :=
  fun i mem => pre.rootsLive i (List.mem_append_left _ (by
    rw [codeRoots,stack.saved]; exact List.mem_append_right _ mem))

theorem ownedBelow (γ σ : Locals a) (base : List Location) :
    ∀ i ∈ (locals σ base).owned, i ∈ (locals (γ ++ σ) base).owned := by
  intro i mem
  rw [(splitRoots γ σ base).1]
  have := countLocals γ (locals σ base).owned i
  have : 0 < (locals σ base).owned.count i := List.count_pos_iff.mpr mem
  exact List.count_pos_iff.mp (by omega)

/-- The body that runs cannot open a cell that a frame below reaches. So the paths of the frames are also its paths. -/
theorem Stack.lift (stack : Stack m base fr σ F hold) {i : Location}
    (pre : Ownership m rt (codeRoots m fr (γ ++ σ) base) (holes (γ ++ σ))) (kept : Kept rt.heap F)
    (path : Anchored F (locals σ base).owned (holes σ) i) (same : holes δ = holes γ) :
    Anchored F (locals (δ ++ σ) base).owned (holes (δ ++ σ)) i ∧ LiveAt rt.heap i ∧ ∀ j, holes γ i j = false := by
  induction path with
  | @own i mem =>
    refine ⟨.own (ownedBelow δ σ base _ mem),stack.ownersLive pre _ (ownedBelow γ σ base _ mem),fun j => ?_⟩
    refine Bool.eq_false_iff.mpr fun opened => ?_
    have one := (pre.permissions.openSlot _ j (by rw [holes_append,opened]; rfl)).1
    rw [stack.owners,List.count_append] at one
    have := countLocals γ (locals σ base).owned i
    have := holes_hollows opened
    have := List.count_pos_iff.mpr mem
    omega
  | field cell _ field shut pt ih =>
    obtain ⟨path,⟨d,e,ld⟩,closed⟩ := ih
    obtain ⟨d',e',eq,_⟩ := kept _ cell
    rw [e] at e'; cases e'
    rw [← eq] at field
    have edge := edge_count (o := holes (γ ++ σ)) e ld field (by rw [holes_append,closed,shut]; rfl) pt
    refine ⟨.field cell path (eq ▸ field) (by rw [holes_append,same,closed,shut]; rfl) pt,
      pre.maintained.account.liveAt (Nat.add_pos_right _ edge),fun j => Bool.eq_false_iff.mpr fun opened => ?_⟩
    have zero := (pre.permissions.openSlot _ j (by rw [holes_append,opened]; rfl)).2.1
    exact Nat.lt_irrefl 0 (zero ▸ edge)

/-- Anchored loans have their paths in the heap. -/
theorem Stack.backs (stack : Stack m base fr σ F hold) {h : Heap a} {o : OpenSlots} {r : Shares} (ok : Maintained m h o r)
    (kept : Kept h G) (live : ∀ i ∈ (locals γ base).owned, LiveAt h i)
    (loans : ∀ i ∈ (locals γ base).borrowed, Anchored G (locals γ base).owned o i) :
    ∀ i ∈ (codeRoots m fr γ base).borrowed, CallerOwned h o (codeRoots m fr γ base) i ∧
      Backed h (codeRoots m fr γ base) i := by
  intro i mem
  rw [codeRoots,stack.saved] at mem
  have := (loans i mem).caller (s := codeRoots m fr γ base) ok kept live (by
    rw [codeRoots,stack.saved]; exact fun _ h => List.mem_append_right _ h)
  exact ⟨this.1,this.2.1⟩

theorem Stack.lenderLive (stack : Stack m base fr σ F hold) {h : Heap a}
    (ok : Maintained m h (holes γ) (codeRoots m fr γ base).shares) (kept : Kept h G)
    (loans : ∀ i ∈ (locals γ base).borrowed, Anchored G (locals γ base).owned (holes γ) i) :
    ∀ i ∈ (codeRoots m fr γ base).borrowed, LiveAt h i := by
  have live : ∀ i ∈ (locals γ base).owned, LiveAt h i := fun i mem =>
    ok.account.liveAt (Nat.add_pos_left (List.count_pos_iff.mpr (by
      rw [codeRoots,stack.saved]; exact List.mem_append_right _ mem)) _)
  exact fun i mem => ((stack.backs ok kept live loans) i mem).1.survives (.refl _) ok

/-! ### Steps of a body -/

section
variable {J : Sites} {h' : Heap a}

/-- More shares and no new loan. -/
theorem Here.grow (here : Here J result Φ F base σ rt.heap sc Γ γ G) (post : Models (locals σ base).owned Δ δ)
    (same : env δ = env γ) (still : holes δ = holes γ)
    (own : ∀ i ∈ (locals γ (locals σ base).owned).owned, i ∈ (locals δ (locals σ base).owned).owned)
    (less : ∀ i ∈ (locals δ (locals σ base).owned).borrowed, i ∈ (locals γ (locals σ base).owned).borrowed)
    (kept : Kept h' G) : Here J result Φ F base σ h' sc Δ δ G := by
  refine ⟨post,here.names.trans same.symm,here.res,here.joins,here.more,kept,here.facts,fun i mem => ?_⟩
  rw [holes_under still]
  refine (here.loans i ?_).mono (fun _ mem => mem) fun l mem => ?_
  · rw [(splitRoots _ _ _).2] at mem ⊢
    exact List.mem_append.mpr ((List.mem_append.mp mem).imp_left (less i))
  · rw [(splitRoots _ _ _).1] at mem ⊢; exact own l mem

/-- After a share is spent, the check `steady` finds the anchors again. -/
theorem Here.spend (here : Here J result Φ F base σ rt.heap sc Γ γ G) (stack : Stack m base fr σ F hold)
    (pre : Ownership m rt (codeRoots m fr (γ ++ σ) base) (holes (γ ++ σ)))
    (post : Models (locals σ base).owned Δ δ) (same : env δ = env γ) (still : holes δ = holes γ)
    (sub : Subreads γ δ) (ok : steady Φ Δ) (kept : Kept h' G) : Here J result Φ F base σ h' sc Δ δ G := by
  have below : ∀ i, Anchored F (locals σ base).owned (holes σ) i →
      Anchored G (locals (δ ++ σ) base).owned (holes (δ ++ σ)) i := fun i path =>
    ((stack.lift pre (fun c mem => here.kept c (here.more c mem)) path still).1).mono here.more fun _ h => h
  have al := here.names.trans same.symm
  refine ⟨post,al,here.res,here.joins,here.more,kept,here.facts,fun i mem => ?_⟩
  rw [(splitRoots _ _ _).2] at mem
  rcases List.mem_append.mp mem with own | old
  · refine steady_anchored post ok (al ▸ here.facts) (frame := (locals σ base).owned) ?_ ?_ below i own
    · rw [(splitRoots _ _ _).1]; exact fun _ h => h
    · intro f _ p _ u read i pt j
      rw [holes_under still]
      exact Bool.eq_false_iff.mpr fun opened => stack.apart pre.permissions (extend (sub _ _ read) σ) opened pt
  · exact below i (stack.loans i old)

/-- A new name for a value with a share. -/
theorem Here.bind (here : Here J result Φ F base σ rt.heap sc Γ γ G) (z : FVarId) (val : HasType v t) {n : Nat}
    (kept : Kept h' G) :
    Here J result (prune Φ z) F base σ h' (boundScope sc z v) (⟨z,t,.own n⟩ :: Γ) (⟨z,v,.own n⟩ :: γ) G := by
  refine ⟨.cons val trivial here.model,congrArg ((z,v) :: ·) here.names,here.res,here.joins.push,here.more,kept,
    here.facts.push z v,fun i mem => ?_⟩
  have eq : (locals ((⟨z,v,.own n⟩ :: γ) ++ σ) base).borrowed = (locals (γ ++ σ) base).borrowed := by
    cases e : v.loc? <;> simp [locals,e]
  rw [eq] at mem
  exact (here.loans i mem).mono (fun _ h => h) fun l mem => by cases e : v.loc? <;> simp [locals,e,mem]

theorem Here.weaken (here : Here J result Φ F base σ rt.heap sc Γ γ G) (sub : ∀ f ∈ Ψ, f ∈ Φ) :
    Here J result Ψ F base σ rt.heap sc Γ γ G :=
  ⟨here.model,here.names,here.res,here.joins,here.more,here.kept,here.facts.sub sub,here.loans⟩

/-- Across a call only the anchored cells are kept. -/
theorem Here.trim (here : Here J result Φ F base σ rt.heap sc Δ δ G) (stack : Stack m base fr σ F hold)
    (pre : Ownership m rt (codeRoots m fr (γ ++ σ) base) (holes (γ ++ σ))) (still : holes δ = holes γ) :
    Here J result (survive Δ Φ) F base σ rt.heap sc Δ δ
      (RC.trim G (locals (δ ++ σ) base).owned (holes (δ ++ σ))) := by
  refine ⟨here.model,here.names,here.res,here.joins,fun c mem => ?_,fun c mem => here.kept c (trim_sub c mem),?_,
    fun i mem => (here.loans i mem).trim⟩
  · refine List.mem_filter.mpr ⟨here.more c mem,?_⟩
    have := (stack.lift pre (fun c mem => here.kept c (here.more c mem)) (stack.cells c mem) still).1
    simpa using this.mono here.more fun _ h => h
  · rw [here.names]
    refine Facts.Hold.trim (frame := (locals σ base).owned) here.model (here.names ▸ here.facts) fun i mem => ?_
    rcases List.mem_append.mp mem with own | loan
    · exact .own (by rw [(splitRoots _ _ _).1]; exact own)
    · exact here.loans i (by rw [(splitRoots _ _ _).2]; exact List.mem_append_left _ loan)

/-- The body waits for a call. The frames now include its bindings. -/
theorem Here.suspend (here : Here J result Φ F base σ rt.heap sc Γ γ G) (stack : Stack m base fr σ F hold)
    (cells : ∀ c ∈ G, Anchored G (locals (γ ++ σ) base).owned (holes (γ ++ σ)) c.loc) (y : FVarId) (u : ImpureType) (k : Code) :
    Stack m base (.bind sc y u k :: fr) (γ ++ σ) G hold :=
  ⟨stack.align (k := k) here.names,stack.saved,cells,here.loans⟩

end

theorem extendArgs {args : Array Arg} {vs : Array (Value a)}
    (ops : Operands γ sc args vs) (σ : Locals a) : Operands (γ ++ σ) sc args vs := by
  refine ⟨ops.1,fun x h => ?_⟩
  obtain ⟨v,read⟩ := ops.2 x h
  exact ⟨_,extend read _⟩

theorem finish (v : Value a) (rt : Runtime a) : Ready R m base ⟨.ret v,[],rt⟩ (cut []) := by
  apply ready
  intro _ p
  refine ⟨cut [],.finish,?_⟩
  intro o _ next e
  simp only [step,advance] at e
  cases obs : observe rt.heap v with
  | ok => rw [obs] at e; contradiction
  | error fault => rw [obs] at e; cases fault <;> contradiction

theorem stopped {p : ExclusivityPolicy a} (soft : tier = true) (guard : ShapeGuard m s)
    (stop : ∀ (o : ExternalOracle a) next, step m p o s ≠ .inr next)
    (closed : Boundary m s c.slots (locals c.vars base) := by exact .of_code nofun) :
    ∃ dst, Permitted tier m base p s c dst ∧
      ∀ o : ExternalOracle a, ExternalOracle.Admissible m o →
        ∀ next, step m p o s = .inr next → Ready R m base next dst :=
  ⟨c,.inr ⟨soft,closed,fun o _ _ => ⟨fun t e => (stop o t e).elim,fun _ _ => guard⟩⟩,
    fun o _ t e => (stop o t e).elim⟩

theorem Stack.callerBacked {ω : OpenSlots} {q : Request a} (stack : Stack m base fr σ F hold)
    (back : ∀ i ∈ (actuals q.params.toList q.args.toList (locals σ base)).borrowed,
      CallerOwned rt.heap ω (locals σ base) i) :
    CallerBacked rt.heap ω (codeRoots m fr σ base) q := by
  rw [codeRoots,stack.saved]
  intro i mem
  simp only [requestRoots,← Array.foldl_toList,Array.toList_zip] at mem
  exact (back i ((heldArgs _ _ _ hold).2 ▸ mem)).mono
    fun _ own => List.mem_append_right _ own

/-- The host answers a typed request. Without the tier, the name must have no
condition on its arguments. -/
theorem hosted {ω : OpenSlots} {q : Request a} {γ : Locals a} {p : ExclusivityPolicy a} (rule : HostRule m q)
    (free : (tier || unconditioned a q.name q.publicIO) = true)
    (reserve : Reserved ω (codeRoots m fr γ base).shares)
    (pre : Owned m ⟨.call q.name q.args,fr,rt⟩ γ ω base)
    (back : CallerBacked rt.heap ω (codeRoots m fr γ base) q)
    (tail : ∀ o : ExternalOracle a, ExternalOracle.Admissible m o →
      ∀ next, step m p o ⟨.call q.name q.args,fr,rt⟩ = .inr next → Ready R m base next ⟨γ,ω⟩) :
    ∃ dst, Permitted tier m base p ⟨.call q.name q.args,fr,rt⟩ ⟨γ,ω⟩ dst ∧
      ∀ o : ExternalOracle a, ExternalOracle.Admissible m o →
        ∀ next, step m p o ⟨.call q.name q.args,fr,rt⟩ = .inr next → Ready R m base next dst := by
  cases typed : q.typed rt.heap with
  | true => exact ⟨_,.inl (.framedHost q rule typed reserve back),tail⟩
  | false =>
    cases tier with
    | false =>
      rw [Request.typed_of_unconditioned (by simpa using free)] at typed
      contradiction
    | true =>
      exact stopped rfl (.domain q rule typed)
        (fun o next h => by rw [rule.untyped_stop typed] at h; contradiction) (.of_host rule (rule.closed reserve pre) back)

theorem ret (get : access .spend x Γ = some (t,Δ)) (fit : edgeFits tier t result)
    (done : spent Δ) : Body R m result Γ (.return x) J Φ := by
  intro base fr σ F hold stack cont rt sc γ G here
  have model := here.model; have eq := here.names; have res := here.res
  obtain ⟨v,δ,read,ty,post,same,_,move⟩ := access_sound model get
  have op := operand read eq
  obtain val | ⟨soft,kind,orig,bad⟩ := edge_type ty fit
  case inr =>
    apply readyWith
    refine ⟨returnFixed_of_check res op.lookup (.inr bad),?_⟩
    intro pre p
    exact stopped soft (.result op.lookup (fun _ pt => pre.live (extend read _) pt) res kind orig bad)
      fun o next h => by
        simp [step,advance,runCode,op.lookup,res,bad,Bind.bind,Except.bind] at h
  have check : checkedValue v result = .ok v := val
  apply ready
  refine ⟨returnFixed_of_check res op.lookup (.inl val),?_⟩
  intro pre p
  have gone : holes γ = holes ([] : Locals a) :=
    (access_holes model get post same).symm.trans (post.holeless (spent_solid done post))
  refine ⟨cut σ,controlStep (δ := []) gone.symm (.result (v := v) (w := v) ⟨op.lookup,extend read _⟩
    (by rw [res]; exact check) ⟨stack.aligned,?_⟩),?_⟩
  · change (locals γ (locals σ base).owned).owned.Perm
      (tokens v ++ (locals δ (locals σ base).owned).owned) at move
    rw [post.allSpent done] at move
    simp only [atCut,State.roots,codeRoots,stack.saved]
    constructor
    · rw [(splitRoots γ σ base).1]
      refine (heldAdd (locals σ base) v false hold).1.trans (List.Perm.append_left hold ?_)
      change ((locals σ base).add v false).owned.Perm _
      cases e : v.loc? <;> simpa [Roots.add,tokens,e] using move.symm
    · intro i mem
      left
      have mode : (ResultMode.owned == ResultMode.borrowed) = false := by decide
      rw [mode] at mem
      have mem' : i ∈ (locals σ base).borrowed := by
        cases e : v.loc? <;> simp [Roots.add,e] at mem ⊢
        all_goals assumption
      rw [(splitRoots γ σ base).2]
      exact List.mem_append_right _ mem'
  · intro o _ next e
    simp [step,advance,runCode,op.lookup,res,check,Bind.bind,Except.bind,pure,Except.pure] at e
    subst next; exact cont _ _ val fun c mem => here.kept c (here.more c mem)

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

/-- Assign the shares anew before the current instruction. The machine does not move. -/
theorem before {s : State a} {src dst : Cut a} (soft : tier = true)
    (code : ∃ sc k, s.control = .code sc k)
    (ghost : Owned m s src.vars src.slots base → Ghost s.rt.heap src.slots (s.roots m (locals src.vars base)).shares
      dst.slots (s.roots m (locals dst.vars base)).shares)
    (align : Aligned dst.vars s.control s.frames)
    (perm : Owned m s src.vars src.slots base →
      Maintained m s.rt.heap dst.slots (s.roots m (locals dst.vars base)).shares →
      Permissions s.rt.heap dst.slots (s.roots m (locals dst.vars base)))
    (tail : Owned m s src.vars src.slots base → Ready R m base s dst)
    (repr : Represented m s clo lax) : Ready R m base s src := by
  apply soonWith
  refine withCheck_iff.mpr ⟨repr,?_⟩
  intro pre p
  have ghost := ghost pre
  have maint := ghost.preserves pre.heap.maintained
  have mid : Owned m s dst.vars dst.slots base :=
    ⟨align,maint.ownership (perm pre maint) pre.heap.global⟩
  obtain ⟨cut',rule,more⟩ := ready_step (tail pre) mid p
  refine ⟨cut',.inr ⟨soft,.of_code (by obtain ⟨_,_,e⟩ := code; simp [e])
    (by obtain ⟨_,_,e⟩ := code; intro _ _ h; rw [e] at h; cases h),fun oracle adm wf => ?_⟩,more⟩
  have check : (∀ next, step m p oracle s = .inr next →
      Aligned cut'.vars next.control next.frames ∧
      StepUse m s next dst.slots cut'.slots (locals dst.vars base) (locals cut'.vars base)) ∧
      (∀ tr, step m p oracle s = .inl (.goesWrong tr) → ShapeGuard m s) := by
    rcases rule with rule | gate
    · have progress := rule.progress (policy := p) wf adm mid
      refine ⟨?_,fun tr h => (progress.safe tr h).elim⟩
      intro next act
      cases progress with
      | done e => rw [e] at act; contradiction
      | more e use post => rw [e] at act; cases act; exact ⟨post.aligned,use⟩
    · exact gate.2.2 oracle adm wf
  refine ⟨fun next act => ?_,check.2⟩
  obtain ⟨al,⟨_,_,_,_,first,step,last⟩,rights⟩ := check.1 next act
  exact ⟨al,⟨_,_,_,_,ghost.trans first,step,last⟩,rights⟩

/-- Forget some loans. The rules that spend a share ask that the loans that are left have another anchor. -/
theorem forgetAt (soft : tier = true) (bs : List Bool) (stack : Stack m base fr σ F hold)
    (here : Here J result Φ F base σ rt.heap sc Γ γ G)
    (tail : ∀ δ, Here J result Φ F base σ rt.heap sc (forget bs Γ) δ G → Ready R m base ⟨.code sc k,fr,rt⟩ (cut (δ ++ σ))) :
    Ready R m base ⟨.code sc k,fr,rt⟩ (cut (γ ++ σ)) := by
  obtain ⟨δ,post,same,still,roots⟩ := here.model.forget bs
  obtain ⟨own,less⟩ := roots (locals σ base).owned
  have next := here.grow post same still (fun _ mem => by rw [own]; exact mem) less here.kept
  have ready := tail δ next
  have eq : (codeRoots m fr (δ ++ σ) base).owned = (codeRoots m fr (γ ++ σ) base).owned := by
    rw [stack.owners,stack.owners,own]
  apply before (dst := cut (δ ++ σ)) soft ⟨_,_,rfl⟩ _ (stack.align next.names) _ (fun _ => ready) ready.represented
  · intro _
    change Ghost rt.heap (holes (γ ++ σ)) (codeRoots m fr (γ ++ σ) base).shares (holes (δ ++ σ))
      (codeRoots m fr (δ ++ σ) base).shares
    unfold Roots.shares
    rw [eq,holes_under still]
    exact .refl
  · intro pre maint
    refine ⟨?_,?_⟩
    · intro i mem
      have live := stack.ownersLive (γ := γ ++ σ) pre.heap
      have := (stack.backs maint here.kept (fun i mem => live i (by
        rw [(splitRoots _ _ _).1] at mem ⊢; rwa [own] at mem)) next.loans i mem).1
      cases this with
      | own mem => exact .inl mem
      | permanent e lc fx => exact .inr (.inr ⟨_,e,lc,fx⟩)
      | field _ e lc field shut pt => exact .inr (.inl ⟨_,_,_,_,e,lc,field,shut,pt⟩)
    · intro i j opened
      change holes (δ ++ σ) i j at opened
      rw [holes_under still] at opened
      obtain ⟨one,zero,free,shape⟩ := pre.heap.permissions.openSlot i j opened
      refine ⟨by change (codeRoots m fr (δ ++ σ) base).owned.count i = 1; rw [eq]; exact one,
        by change slotCount rt.heap (holes (δ ++ σ)) i = 0; rw [holes_under still]; exact zero,fun mem => free ?_,shape⟩
      change i ∈ (codeRoots m fr (δ ++ σ) base).borrowed at mem
      change i ∈ (codeRoots m fr (γ ++ σ) base).borrowed
      rw [stack.lenders] at mem ⊢
      exact List.mem_append.mpr ((List.mem_append.mp mem).imp_left (less i))

theorem forgetLoans (soft : tier = true) (bs : List Bool) (tail : Body R m result (forget bs Γ) k J Φ) :
    Body R m result Γ k J Φ :=
  fun stack cont rt sc _ G here => forgetAt soft bs stack here fun δ next => tail stack cont rt sc δ G next

theorem Body.weaken (sub : ∀ f ∈ Ψ, f ∈ Φ) (tail : Body R m result Γ k J Ψ) : Body R m result Γ k J Φ :=
  fun stack cont rt sc γ G here => tail stack cont rt sc γ G (here.weaken sub)

theorem envBorrowed (γ : Locals a) : ∀ i ∈ (locals γ []).borrowed, i ∈ (env γ).filterMap (·.2.loc?) := by
  induction γ with
  | nil => simp [locals]
  | cons b γ ih =>
    obtain ⟨y,w,r⟩ := b
    intro i mem
    cases r <;> cases e : w.loc? <;> simp [locals,e,env] at mem ih ⊢ <;> grind

theorem envLoans (γ : Locals a) (l r : List Location) : (locals γ l).borrowed = (locals γ r).borrowed := by
  induction γ with
  | nil => rfl
  | cons b γ ih => obtain ⟨y,w,q⟩ := b; cases q <;> cases e : w.loc? <;> simp [locals,e,ih]

/-- What the checker must know about the code does not depend on the frames or on the heap counts. -/
theorem Body.represented {J : Sites} {b : List Location} {low : Location → Prop} {h : Heap a} {t : List (Frame a)}
    (tail : Body R m result Γ k J Φ)
    (model : Models b Γ γ) (names : sc.env = env γ) (res : sc.result = some result) (js : Captured J sc.joins sc.env)
    (kept : Kept h G) (facts : Φ.Hold G low sc.env) : Represented m ⟨.code sc k,t,rt⟩ clo lax := by
  let all := (env γ).filterMap (·.2.loc?)
  have stack : Stack m all [] ([] : Locals a) [] [] := ⟨rfl,fun _ => rfl,by simp,by simp [locals]⟩
  refine (tail stack (fun v rt _ _ => finish v rt) {rt with heap := h} sc γ G
    ⟨model.any,names,res,js,by simp,kept,?_,?_⟩).represented
  · intro f mem
    obtain ⟨w,look,holds⟩ := facts f mem
    refine ⟨w,look,?_⟩
    revert holds
    cases f.origin with
    | frame =>
      intro _ i pt
      obtain ⟨_,_,eq,_⟩ := List.lookup_eq_some_iff.mp look
      refine .own (List.mem_filterMap.mpr ⟨(f.name,w),?_,pt⟩)
      rw [← names,eq]; simp
    | _ => exact id
  · intro i mem
    rw [List.append_nil] at mem ⊢
    have base := envLoans γ all []
    refine .own ((ownedBelow γ [] all) i ?_ |> fun h => by simpa using h)
    exact envBorrowed γ i (base ▸ mem)

theorem inc {n : Nat} {check : Bool}
    (get : access (.inc n) x Γ = some (t,Δ)) (valid : rcType t check)
    (tail : Body R m result Δ k J Φ) : Body R m result Γ (.inc x (n+1) check false k) J Φ := by
  intro base fr σ F hold stack cont rt sc γ G here
  have model := here.model
  obtain ⟨v,δ,read,ty,post,same,_,move⟩ := access_sound model get
  obtain ⟨obj,guard⟩ := rc_repr ty valid
  have op := operand read here.names
  apply ready
  intro pre p
  have moved := stack.under move
  have still := access_holes model get post same
  have sub : ∀ i ∈ (locals γ (locals σ base).owned).owned, i ∈ (locals δ (locals σ base).owned).owned :=
    fun i mem => (List.Perm.mem_iff (show List.Perm _ (tokens v (n+1) ++ _) from move)).mpr (List.mem_append_right _ mem)
  have less := borrowSubset (frame := (locals σ base).owned) model get post same
  have next := fun h' => here.grow (h' := h') post same still sub less
  have live : ∀ i ∈ (locals (δ ++ σ) base).owned, LiveAt rt.heap i := by
    intro i mem
    rw [(splitRoots _ _ _).1] at mem
    rcases List.mem_append.mp ((List.Perm.mem_iff (show List.Perm _ (tokens v (n+1) ++ _) from move)).mp mem) with new | old
    · exact pre.live (extend read σ) (by
        cases e : v.loc? <;> simp [tokens,e] at new; subst new; exact e)
    · exact stack.ownersLive pre.heap i (by rw [(splitRoots _ _ _).1]; exact old)
  have back := stack.backs (γ := δ ++ σ) (by rw [holes_under still]; exact pre.heap.maintained) here.kept live
    (next _ here.kept).loans
  rw [holes_under still] at back
  refine ⟨cut (δ ++ σ),framedStep still (.inc ⟨op.lookup,extend read _⟩ obj (Nat.succ_pos _) guard
    ⟨fun _ => stack.align (next _ here.kept).names,fun i mem => (back i mem).2⟩ moved)
    (stack.gain pre.heap.permissions (fun i mem => (back i mem).1) still less
      (fun _ _ opened => stack.apart pre.heap.permissions (extend read σ) opened) moved),?_⟩
  · intro o _ after stepEq
    have run := code_step stepEq
    simp only [runCode,op.lookup,Bind.bind,Except.bind] at run
    cases e : retains rt.heap v (n+1) check <;> rw [e] at run
    · contradiction
    · cases run; exact tail stack cont _ sc δ G (next _ (here.kept.move (.retain_run e)))

/-- The shape of each step that only spends shares. -/
theorem Here.spent {J : Sites} {ts : List Location} (here : Here J result Φ F base σ rt.heap sc Γ γ G)
    (stack : Stack m base fr σ F hold) (pre : Ownership m rt (codeRoots m fr (γ ++ σ) base) (holes (γ ++ σ)))
    (post : Models (locals σ base).owned Δ δ) (same : env δ = env γ) (still : holes δ = holes γ)
    (sub : Subreads γ δ) (ok : steady Φ Δ)
    (less : ∀ i ∈ (locals δ (locals σ base).owned).borrowed, i ∈ (locals γ (locals σ base).owned).borrowed)
    (move : (locals γ (locals σ base).owned).owned.Perm (ts ++ (locals δ (locals σ base).owned).owned)) :
    (codeRoots m fr (γ ++ σ) base).owned.Perm (ts ++ (codeRoots m fr (δ ++ σ) base).owned) ∧
    Destination m base rt.heap sc fr (δ ++ σ) ∧ Framed rt.heap (holes (γ ++ σ)) (codeRoots m fr (δ ++ σ) base) := by
  have next := here.spend stack pre post same still sub ok here.kept
  have moved := stack.under move
  have back := stack.backs (γ := δ ++ σ) (by rw [holes_under still]; exact pre.maintained) here.kept
    (fun i mem => stack.ownersLive pre i (by
      rw [(splitRoots _ _ _).1] at mem ⊢
      exact move.mem_iff.mpr (List.mem_append_right _ mem))) next.loans
  rw [holes_under still] at back
  exact ⟨moved,⟨fun _ => stack.align next.names,fun i mem => (back i mem).2⟩,
    stack.spend pre.permissions (fun i mem => (back i mem).1) still less moved⟩

/-- A body that has not moved. -/
theorem Here.still {J : Sites} (here : Here J result Φ F base σ rt.heap sc Γ γ G) (stack : Stack m base fr σ F hold)
    (pre : Ownership m rt (codeRoots m fr (γ ++ σ) base) (holes (γ ++ σ))) :
    (∀ i ∈ (codeRoots m fr (γ ++ σ) base).borrowed, Backed rt.heap (codeRoots m fr (γ ++ σ) base) i) ∧
    Framed rt.heap (holes (γ ++ σ)) (codeRoots m fr (γ ++ σ) base) := by
  have back := stack.backs pre.maintained here.kept (stack.ownersLive pre) here.loans
  exact ⟨fun i mem => (back i mem).2,stack.framed pre.permissions (fun i mem => (back i mem).1) rfl
    (fun _ mem => mem) fun i j opened => Nat.le_of_eq (pre.permissions.openSlot i j opened).1⟩

theorem Here.at {J : Sites} {h h' : Heap a} (here : Here J result Φ F base σ h sc Γ γ G) (kept : Kept h' G) :
    Here J result Φ F base σ h' sc Γ γ G :=
  ⟨here.model,here.names,here.res,here.joins,here.more,kept,here.facts,here.loans⟩

theorem dec {check : Bool}
    (get : access .spend x Γ = some (t,Δ)) (valid : rcType t check) (ok : steady Φ Δ)
    (tail : Body R m result Δ k J Φ) : Body R m result Γ (.dec x 1 check false none k) J Φ := by
  intro base fr σ F hold stack cont rt sc γ G here
  have model := here.model
  obtain ⟨v,δ,read,ty,post,same,sub,move⟩ := access_sound model get
  obtain ⟨obj,guard⟩ := rc_repr ty valid
  have op := operand read here.names
  apply ready
  intro pre p
  have still := access_holes model get post same
  obtain ⟨moved,dest,framed⟩ := here.spent stack pre.heap post same still sub ok (borrowSubset model get post same) move
  refine ⟨cut (δ ++ σ),framedStep still (.dec ⟨op.lookup,extend read _⟩ obj guard
    (referenceFields pre.heap) dest moved) framed,?_⟩
  · intro o _ after stepEq
    have run := code_step stepEq
    simp only [runCode,op.lookup,Bind.bind,Except.bind,ensure,beq_self_eq_true,↓reduceIte] at run
    cases e : Spec.release rt.heap v check none <;> rw [e] at run
    · contradiction
    · cases run
      exact tail stack cont _ sc δ G (here.spend stack pre.heap post same still sub ok (here.kept.move (.release_run e)))

end Fir.LeanIR.Spec.RC
