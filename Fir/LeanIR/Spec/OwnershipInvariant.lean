import Fir.LeanIR.Spec.OwnershipTier

/-! Composition of local ownership proofs. A continuation accounts for the
suspended caller. The active context is checked without access to its
bindings, and may borrow only from shares retained by the caller. -/
namespace Fir.LeanIR.Spec.RC
open Lean Lean.Compiler
variable {a : WordSize} {m : Module} {base : List Location} {s : State a} {c : Cut a}
  {γ δ σ : Locals a} {fr : List (Frame a)} {Γ Δ : Context} {sc : Scope a}
  {t u result : ImpureType} {x : FVarId} {k : Code} {rt : Runtime a}
  {tier clo lax : Bool} {R : Assumptions a tier clo lax} {J : Sites} {hold : List Location}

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

abbrev cut (γ : Locals a) : Cut a := ⟨γ,noSlots⟩

/-- The frames below a body. They add the shares `held` to the owners and
leave the loans alone: these are the arguments of pending applications. The
frames of first-order code hold nothing, which is the default. -/
structure Stack (m : Module) (base : List Location) (fr : List (Frame a))
    (σ : Locals a) (fund : List Location := (locals σ base).owned)
    (held : List Location := []) : Prop where
  aligned : env σ = bindings (.ret .erased) fr
  saved : ∀ r, savedRoots m fr r = {r with owned := held ++ r.owned}
  loans : ∀ i ∈ (locals σ base).borrowed, i ∈ fund

def Returns (R : Assumptions a tier clo lax) (m : Module) (base : List Location) (fr : List (Frame a)) (σ : Locals a)
    (t : ImpureType) : Prop :=
  ∀ v rt, HasType v t → Ready R m base ⟨.ret v,fr,rt⟩ (cut σ)

def Body {a : WordSize} {tier clo lax : Bool} (R : Assumptions a tier clo lax) (m : Module) (result : ImpureType) (Γ : Context) (k : Code) (J : Sites := []) : Prop :=
  ∀ {base fr σ hold}, Stack m base fr σ (held := hold) → Returns R m base fr σ result →
    ∀ (rt : Runtime a) (sc : Scope a) (γ : Locals a),
      Models (locals σ base).owned Γ γ → sc.env = env γ → sc.result = some result → Captured J sc.joins sc.env →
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

theorem Stack.align {fund} (stack : Stack m base fr σ fund hold) (eq : sc.env = env γ) :
    Aligned (γ ++ σ) (.code sc k) fr := by
  change env (γ ++ σ) = sc.env ++ bindings (.ret .erased) fr
  rw [eq,← stack.aligned]; exact List.map_append

theorem Stack.owners {fund} (stack : Stack m base fr σ fund hold) (γ : Locals a) :
    (codeRoots m fr (γ ++ σ) base).owned = hold ++ (locals γ (locals σ base).owned).owned := by
  rw [codeRoots,stack.saved]; exact congrArg (hold ++ ·) (splitRoots γ σ base).1

theorem Stack.lenders {fund} (stack : Stack m base fr σ fund hold) (γ : Locals a) :
    (codeRoots m fr (γ ++ σ) base).borrowed =
      (locals γ (locals σ base).owned).borrowed ++ (locals σ base).borrowed := by
  rw [codeRoots,stack.saved]; exact (splitRoots γ σ base).2

/-- A change of the lexical owners is the same change of the roots: the held
shares stay in place. -/
theorem Stack.under {fund} {δ : Locals a} {ts : List Location}
    (stack : Stack m base fr σ fund hold)
    (move : (locals δ (locals σ base).owned).owned.Perm
      (ts ++ (locals γ (locals σ base).owned).owned)) :
    (codeRoots m fr (δ ++ σ) base).owned.Perm (ts ++ (codeRoots m fr (γ ++ σ) base).owned) := by
  rw [stack.owners,stack.owners]
  refine (move.append_left hold).trans ?_
  rw [← List.append_assoc,← List.append_assoc]
  exact List.perm_append_comm.append_right _

theorem Stack.same {fund} {δ : Locals a} (stack : Stack m base fr σ fund hold)
    (move : (locals δ (locals σ base).owned).owned.Perm (locals γ (locals σ base).owned).owned) :
    (codeRoots m fr (δ ++ σ) base).owned.Perm (codeRoots m fr (γ ++ σ) base).owned :=
  stack.under (ts := []) move

/-- The loans of a body are backed by its own shares, never by the held ones. -/
theorem Stack.lexical (stack : Stack m base fr σ (held := hold))
    (model : Models (locals σ base).owned Γ γ) :
    ∀ i ∈ (locals (γ ++ σ) base).borrowed, i ∈ (locals (γ ++ σ) base).owned := by
  rw [(splitRoots γ σ base).1,(splitRoots γ σ base).2]
  intro i mem
  exact model.kept i ((List.mem_append.mp mem).elim (model.loans i) (stack.loans i))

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
theorem Stack.apply {fund} (stack : Stack m base fr σ fund hold) (xs : Array (Value a)) :
    Stack m base (.apply xs :: fr) σ fund
      (hold ++ (xs.toList.filterMap Value.loc?).reverse) := by
  refine ⟨?_,fun r => ?_,stack.loans⟩
  · rw [stack.aligned]; simp [bindings]
  · have h := pendingRoots xs.toList r
    change savedRoots m fr (xs.foldl (fun acc v => acc.add v) r) = _
    rw [stack.saved,← Array.foldl_toList]
    cases r' : xs.toList.foldl (fun acc v => acc.add v) r with
    | mk o b =>
      rw [r'] at h
      simp only at h
      simp [h.1,h.2]

theorem Stack.backed (stack : Stack m base fr σ (held := hold))
    (model : Models (locals σ base).owned Γ γ) :
    ∀ i ∈ (codeRoots m fr (γ ++ σ) base).borrowed,
      i ∈ (codeRoots m fr (γ ++ σ) base).owned := by
  rw [codeRoots,stack.saved]
  exact fun i mem => List.mem_append_right _ (stack.lexical model i mem)

theorem Stack.dest {h : Heap a} (stack : Stack m base fr σ (held := hold))
    (model : Models (locals σ base).owned Γ γ) (eq : sc.env = env γ) :
    Destination m base h sc fr (γ ++ σ) :=
  ⟨fun _ => stack.align eq,fun i mem => .own (stack.backed model i mem)⟩

theorem extend {v : Value a} (read : Reads x v γ) (σ : Locals a) : Reads x v (γ ++ σ) := by
  induction read with
  | here ne => exact .here ne
  | there ne _ ih => exact .there ne ih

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

/-- The loans of an import are backed when paths from the bindings of the
suspended caller lead to them. -/
theorem Stack.callerBacked {fund} {q : Request a} (stack : Stack m base fr σ fund hold)
    (back : ∀ i ∈ (actuals q.params.toList q.args.toList (locals σ base)).borrowed,
      Backed rt.heap (locals σ base) i) :
    CallerBacked rt.heap noSlots (codeRoots m fr σ base) q := by
  rw [codeRoots,stack.saved]
  intro i mem
  simp only [requestRoots,← Array.foldl_toList,Array.toList_zip] at mem
  exact (back i ((heldArgs _ _ _ hold).2 ▸ mem)).callerOwned
    fun _ own => List.mem_append_right _ own

/-- The host answers a typed request. Without the tier, the name must have no
condition on its arguments. -/
theorem hosted {q : Request a} {γ : Locals a} {p : ExclusivityPolicy a} (rule : HostRule m q)
    (free : (tier || unconditioned a q.name q.publicIO) = true)
    (back : CallerBacked rt.heap noSlots (codeRoots m fr γ base) q)
    (tail : ∀ o : ExternalOracle a, ExternalOracle.Admissible m o →
      ∀ next, step m p o ⟨.call q.name q.args,fr,rt⟩ = .inr next → Ready R m base next ⟨γ,noSlots⟩) :
    ∃ dst, Permitted tier m base p ⟨.call q.name q.args,fr,rt⟩ ⟨γ,noSlots⟩ dst ∧
      ∀ o : ExternalOracle a, ExternalOracle.Admissible m o →
        ∀ next, step m p o ⟨.call q.name q.args,fr,rt⟩ = .inr next → Ready R m base next dst := by
  cases typed : q.typed rt.heap with
  | true => exact ⟨_,.inl (.host q rule typed back),tail⟩
  | false =>
    cases tier with
    | false =>
      rw [Request.typed_of_unconditioned (by simpa using free)] at typed
      contradiction
    | true =>
      exact stopped rfl (.domain q rule typed)
        (fun o next h => by rw [rule.untyped_stop typed] at h; contradiction) (.of_host rule (fun _ _ _ => rfl) back)

theorem ret (get : access .spend x Γ = some (t,Δ)) (fit : edgeFits tier t result)
    (done : spent Δ) : Body R m result Γ (.return x) J := by
  intro base fr σ hold stack cont rt sc γ model eq res js
  obtain ⟨v,δ,read,ty,post,_,_,move⟩ := access_sound model get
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
  intro _ p
  refine ⟨cut σ,.control (.result (v := v) (w := v) ⟨op.lookup,extend read _⟩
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
      right
      refine ⟨?_,fun _ => rfl⟩
      refine (heldAdd (locals σ base) v false hold).1.mem_iff.mpr (List.mem_append_right _ ?_)
      replace mem : i ∈ ((locals σ base).add v false).borrowed := by
        rw [← (heldAdd (locals σ base) v false hold).2]; exact mem
      change i ∈ ((locals σ base).add v false).owned
      cases e : v.loc? <;> simp [Roots.add,e] at mem ⊢
      · exact stack.loans i mem
      · exact .inr (stack.loans i mem)
  · intro o _ next e
    simp [step,advance,runCode,op.lookup,res,check,Bind.bind,Except.bind,pure,Except.pure] at e
    subst next; exact cont _ _ val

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

theorem inc {n : Nat} {check : Bool}
    (get : access (.inc n) x Γ = some (t,Δ)) (valid : rcType t check)
    (tail : Body R m result Δ k J) : Body R m result Γ (.inc x (n+1) check false k) J := by
  intro base fr σ hold stack cont rt sc γ model eq res js
  obtain ⟨v,δ,read,ty,post,same,_,move⟩ := access_sound model get
  obtain ⟨obj,guard⟩ := rc_repr ty valid
  have op := operand read eq
  have align := eq.trans same.symm
  apply ready
  intro _ p
  refine ⟨cut (δ ++ σ),.data (.inc ⟨op.lookup,extend read _⟩ obj (Nat.succ_pos _) guard
    (stack.dest post align) ?_),?_⟩
  · exact stack.under move
  · intro o _ next stepEq
    have run := code_step stepEq
    simp only [runCode,op.lookup,Bind.bind,Except.bind] at run
    cases e : retains rt.heap v (n+1) check <;> rw [e] at run
    · contradiction
    · cases run; exact tail stack cont _ sc δ post align res js

theorem dec {check : Bool}
    (get : access .spend x Γ = some (t,Δ)) (valid : rcType t check)
    (tail : Body R m result Δ k J) : Body R m result Γ (.dec x 1 check false none k) J := by
  intro base fr σ hold stack cont rt sc γ model eq res js
  obtain ⟨v,δ,read,ty,post,same,_,move⟩ := access_sound model get
  obtain ⟨obj,guard⟩ := rc_repr ty valid
  have op := operand read eq
  have align := eq.trans same.symm
  apply ready
  intro pre p
  refine ⟨cut (δ ++ σ),.data (.dec ⟨op.lookup,extend read _⟩ obj guard
    (referenceFields pre.heap) (stack.dest post align) ?_),?_⟩
  · exact stack.under move
  · intro o _ next stepEq
    have run := code_step stepEq
    simp only [runCode,op.lookup,Bind.bind,Except.bind,ensure,beq_self_eq_true,↓reduceIte] at run
    cases e : release rt.heap v check none <;> rw [e] at run
    · contradiction
    · cases run; exact tail stack cont _ sc δ post align res js

end Fir.LeanIR.Spec.RC
