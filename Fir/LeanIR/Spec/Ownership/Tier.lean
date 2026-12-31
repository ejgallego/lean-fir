module

public import Fir.LeanIR.Spec.Ownership.Args

/-!
# Tier 1

The strict check accepts only programs in which every step is proved safe. Tier 1
also accepts steps that are safe only if a value has the representation of its Lean
type, which LCNF no longer states. `ShapeGuard` lists the conditions that such a run
can fail. The checks of closures, of the wide class and of erased arguments extend
Tier 1.
-/

@[expose] public section
namespace Fir.LeanIR.Spec
open Lean Lean.Compiler
variable {a : WordSize} {m : Module} {base : List Location} {s : State a} {c : Cut a}


/-- Diagnostics for the boundary with typed source data. The discriminator
and heap reads must have an operand. Dead references do not qualify. -/
def Readable (rt : Runtime a) (v : Value a) := ∀ i, pointsTo v i → LiveAt rt.heap i

/-- Representation checks for data extracted from an erased value.
These predicates mention payloads and scalar widths only. -/
def ReadShape (h : Heap a) (v : Value a) (t : ImpureType) :
    LCNF.LetValue .impure → Prop
  | .oproj i _ => ∃ obj w, ctorAt h v = .ok obj ∧ obj.objectFields[i]? = some w ∧
      checkedValue w t = .ok w
  | .uproj i _ => ∃ obj j w, ctorAt h v = .ok obj ∧ obj.usizeIndex i = .ok j ∧
      obj.usizeFields[j]? = some (some w) ∧
      checkedValue (.scalar (.usize w) : Value a) t = .ok (.scalar (.usize w))
  | .sproj i off _ => ∃ obj st w, ctorAt h v = .ok obj ∧ t = .scalar st ∧
      obj.read i off st = .ok w ∧ checkedValue (.scalar w) t = .ok (.scalar w)
  | .unbox _ => ∃ st w, t = .scalar st ∧ unbox h v st = .ok w ∧
      checkedValue (.scalar w) t = .ok (.scalar w)
  | .isShared _ => v.loc?.isSome
  | _ => False

/-- A live string. -/
def Message (h : Heap a) (v : Value a) : Prop :=
  ∃ i c s, v = .object (.heap i) ∧ h[i]? = some c ∧ c.live ∧ c.object = .string s

inductive ShapeGuard (m : Module) : State a → Prop where
  | cases {rt : Runtime a} {sc : Scope a} {fr} {cs : LCNF.Cases .impure} {v} : sc.get cs.discr = .ok v → Readable rt v →
      (¬ ∃ n alt, discriminator rt.heap v = .ok n ∧ cs.alts.find? (chooses n) = some alt ∧
        AltReady v alt) → ShapeGuard m ⟨.code sc (.cases cs),fr,rt⟩
  | unreach {sc fr rt e} : ShapeGuard m ⟨.code sc (.unreach e),fr,rt⟩
  | sized {rt : Runtime a} {sc : Scope a} {fr} {x k n check v} : sc.get x = .ok v → Readable rt v →
      ¬ ReleaseForm rt.heap v check (some n) →
      ShapeGuard m ⟨.code sc (.dec x 1 check false (some n) k),fr,rt⟩

  | read {rt : Runtime a} {sc : Scope a} {fr k v x t} {d : LCNF.LetDecl .impure} :
      sc.get x = .ok v → Readable rt v →
      ((∃ i, d.value = .oproj i x) ∨ (∃ i, d.value = .uproj i x) ∨
       (∃ i off, d.value = .sproj i off x) ∨ d.value = .unbox x ∨ d.value = .isShared x) →
      ImpureType.ofExpr? d.type = some t → ¬ ReadShape rt.heap v t d.value →
      ShapeGuard m ⟨.code sc (.let d k),fr,rt⟩
  | word {rt : Runtime a} {sc : Scope a} {fr x slot y k i c} :
      sc.get x = .ok (.object (.heap i)) → rt.heap[i]? = some c → c.exclusive →
      (¬ ∃ obj : Constructor a, c.object = .ctor obj ∧ obj.layout.numObjs ≤ slot ∧
        slot < obj.layout.numObjs + obj.layout.numUSizes) →
      ShapeGuard m ⟨.code sc (.uset x slot y k),fr,rt⟩
  | scalarSlot {rt : Runtime a} {sc : Scope a} {fr x slot off y e k i c st} :
      sc.get x = .ok (.object (.heap i)) → rt.heap[i]? = some c → c.exclusive →
      ImpureType.ofExpr? e = some (.scalar st) → st ≠ .usize →
      (¬ ∃ obj : Constructor a, c.object = .ctor obj ∧ slot = obj.layout.numObjs + obj.layout.numUSizes ∧
        off + st.byteWidth a ≤ obj.layout.scalarBytes) →
      ShapeGuard m ⟨.code sc (.sset x slot off y e k),fr,rt⟩
  | argument {rt : Runtime a} {fr f d} {args : Array (Value a)} :
      m.program.findDecl? f = some d → RC.Mismatch d.params.toList args.toList →
      ShapeGuard m ⟨.call f args,fr,rt⟩
  /-- A private primitive on arguments that Lean's typing excludes. -/
  | domain {rt : Runtime a} {fr} (q : Request a) :
      HostRule m q → q.typed rt.heap = false → ShapeGuard m ⟨.call q.name q.args,fr,rt⟩
  /-- The message of a panic report is no live string. -/
  | report {rt : Runtime a} {fr} (q : Request a) {v msg} :
      Dispatched m q.name q.args q → isPanicCore q.name q.attr = true → q.args.toList = [.erased,v,msg] →
      ¬ Message rt.heap msg → ShapeGuard m ⟨.call q.name q.args,fr,rt⟩
  | jump {rt : Runtime a} {sc : Scope a} {fr j} {args : Array Arg} {vs : Array (Value a)} {jc : Join a} :
      sc.joins.lookup j = some jc → args.mapM sc.arg = .ok vs →
      RC.Mismatch jc.decl.params.toList vs.toList →
      ShapeGuard m ⟨.code sc (.jmp j args),fr,rt⟩
  | result {rt : Runtime a} {sc : Scope a} {fr x v t} :
      sc.get x = .ok v → Readable rt v → sc.result = some t →
      (t = .object ∨ t = .tagged) → RC.HasType v .tobject → checkedValue v t = .error .invalid →
      ShapeGuard m ⟨.code sc (.return x),fr,rt⟩
  | bind {rt : Runtime a} {sc fr x t k v} :
      checkedValue v t = .error .invalid →
      ShapeGuard m ⟨.ret v,.bind sc x t k :: fr,rt⟩
  /-- The captures of a partial application do not fit the first parameters. -/
  | capture {rt : Runtime a} {sc : Scope a} {fr k f args vs decl} {d : LCNF.LetDecl .impure} :
      d.value = .pap f args → m.program.findDecl? f = some decl → args.mapM sc.arg = .ok vs →
      RC.Mismatch (decl.params.extract 0 args.size).toList vs.toList →
      ShapeGuard m ⟨.code sc (.let d k),fr,rt⟩
  /-- The applied value is no live closure that accepts the arguments. -/
  | apply {rt : Runtime a} {fr fn xs} :
      Readable rt fn → ¬ ApplyShape m rt.heap fn xs → ShapeGuard m ⟨.apply fn xs,fr,rt⟩

/-- A partial application whose captures do not fit does not continue. -/
theorem ShapeGuard.capture_stop {m : Module} {p : ExclusivityPolicy a} {rt : Runtime a}
    {sc : Scope a} {fr : List (Frame a)} {k : Code} {f : Name} {args : Array Arg}
    {vs : Array (Value a)} {decl : Decl} {d : LCNF.LetDecl .impure}
    (rhs : d.value = .pap f args) (find : m.program.findDecl? f = some decl)
    (read : args.mapM sc.arg = .ok vs)
    (bad : RC.Mismatch (decl.params.extract 0 args.size).toList vs.toList)
    (o : ExternalOracle a) (next : State a) :
    step m p o ⟨.code sc (.let d k),fr,rt⟩ ≠ .inr next := by
  intro h
  by_cases g : ((m.metaOf f).boxedABI = true ∧ boxedABI decl = true) ∧ args.size < decl.params.size <;>
    cases ty : ImpureType.ofExpr? d.type <;>
    simp [step,advance,runCode,evalLet,rhs,ty,find,read,need,ensure,bad.bindAt [],Bind.bind,
      Except.bind,g] at h

/-- An application without the shape does not continue. -/
theorem ShapeGuard.apply_stop {m : Module} {p : ExclusivityPolicy a} {rt : Runtime a}
    {fr : List (Frame a)} {fn : Value a} {xs : Array (Value a)}
    (none : ¬ ApplyShape m rt.heap fn xs) (o : ExternalOracle a) (next : State a) :
    step m p o ⟨.apply fn xs,fr,rt⟩ ≠ .inr next :=
  ApplyShape.stop (st := ⟨.apply fn xs,fr,rt⟩) rfl none next

/-- At an external call the arguments reach no object with an open field, and
no loan depends only on a share that the call consumes. This does not depend on
the reply: the host may also refuse or panic. The roots `r` are those of the
saved bindings. -/
def CallReady (m : Module) (s : State a) (o : OpenSlots) (r : Roots) : Prop :=
  ∀ q : Request a, s.control = .call q.name q.args → HostRule m q →
    (∀ l, Reachable s.rt.heap q.args l → Closed o l) ∧
      CallerBacked s.rt.heap o (savedRoots m s.frames r) q

theorem CallReady.of_code {m : Module} {s : State a} {o : OpenSlots} {r : Roots}
    (code : ∀ f xs, s.control ≠ .call f xs) :
    CallReady m s o r := fun _ at_ => (code _ _ at_).elim

theorem HostRule.closed {m : Module} {q : Request a} {γ : Locals a} {fr : List (Frame a)} {rt : Runtime a}
    {o : OpenSlots} {base : List Location} (rule : HostRule m q)
    (reserve : Reserved o (codeRoots m fr γ base).shares)
    (pre : Owned m ⟨.call q.name q.args,fr,rt⟩ γ o base) :
    ∀ l, Reachable rt.heap q.args l → Closed o l := by
  obtain ⟨_,d,find,_,ps,_⟩ := rule.dispatch
  have args : State.roots ⟨.call q.name q.args,fr,rt⟩ m (locals γ base) =
      requestRoots (codeRoots m fr γ base) q := by
    simp only [State.roots,Roots.arguments,find,requestRoots,ps]
  exact requestClosed rule.valid.binds reserve (args ▸ pre.heap)

/-- A call whose arguments do not fit is not an external call. -/
theorem CallReady.mismatch {m : Module} {f : Name} {d : Decl} {args : Array (Value a)}
    {fr : List (Frame a)} {rt : Runtime a} {o : OpenSlots} {r : Roots} (found : m.program.findDecl? f = some d)
    (bad : RC.Mismatch d.params.toList args.toList) : CallReady m ⟨.call f args,fr,rt⟩ o r := by
  intro q at_ rule
  cases at_
  obtain ⟨_,_,find,_,_,_,_,_,_,bound,_⟩ := rule.dispatch
  cases found.symm.trans find
  rw [RC.Mismatch.bindAt bad []] at bound
  cases bound

/-- The states in which the entry returns to the host, or to the frame that
stores the value of a constant entry. -/
def Final (fr : List (Frame a)) : Prop := fr = [] ∨ ∃ f, fr = [.cache f]

/-- No field is open when the entry returns. -/
def ClosedReturn (s : State a) (o : OpenSlots) : Prop :=
  ∀ v mode, s.control = .ret v mode → Final s.frames → o = noSlots

/-- An import whose arguments bind has parameters and a value. The host answers
it, or it is the panic report, which the machine answers itself. -/
def Importable (m : Module) (s : State a) : Prop :=
  ∀ f xs, s.control = .call f xs → ∀ d attr, m.program.findDecl? f = some d → d.value = .extern attr →
    ∀ env, bindParams [] d.params xs = .ok env →
      d.params.isEmpty = false ∧
        ∀ t, ImpureType.ofExpr? d.type = some t → (t == .erased || t == .void) = false

/-- What every state of a checked run satisfies where it meets the host. The
guards of the erased tier do not change it. -/
structure Boundary (m : Module) (s : State a) (o : OpenSlots) (r : Roots) : Prop where
  call : CallReady m s o r
  returned : ClosedReturn s o
  importable : Importable m s

theorem Importable.of_code {m : Module} {s : State a} (code : ∀ f xs, s.control ≠ .call f xs) :
    Importable m s := fun _ _ at_ => (code _ _ at_).elim

theorem Boundary.of_code {m : Module} {s : State a} {o : OpenSlots} {r : Roots}
    (code : ∀ f xs, s.control ≠ .call f xs)
    (ret : ClosedReturn s o := by
      first
        | exact nofun
        | (intro _ _ _ fin; rcases fin with fin | fin | ⟨_,fin⟩ <;> cases fin)) : Boundary m s o r :=
  ⟨.of_code code,ret,.of_code code⟩

/-- A call of a declaration with a body meets no host. -/
theorem Boundary.of_body {m : Module} {f : Name} {xs : Array (Value a)} {d : Decl} {k : Code}
    {fr : List (Frame a)} {rt : Runtime a} {o : OpenSlots} {r : Roots}
    (found : m.program.findDecl? f = some d) (body : d.value = .code k) :
    Boundary m ⟨.call f xs,fr,rt⟩ o r := by
  refine ⟨?_,nofun,?_⟩
  · intro q at_ host
    cases at_
    obtain ⟨_,_,find,ext,_⟩ := host.dispatch
    cases found.symm.trans find
    rw [body] at ext; cases ext
  · intro _ _ at_ _ _ find ext
    cases at_
    cases found.symm.trans find
    rw [body] at ext; cases ext

theorem Boundary.of_host {m : Module} {q : Request a} {fr : List (Frame a)} {rt : Runtime a}
    {o : OpenSlots} {r : Roots} (rule : HostRule m q)
    (shut : ∀ l, Reachable rt.heap q.args l → Closed o l)
    (back : CallerBacked rt.heap o (savedRoots m fr r) q) :
    Boundary m ⟨.call q.name q.args,fr,rt⟩ o r := by
  refine ⟨?_,nofun,?_⟩
  · intro q' at_ rule'
    have same : q = q' := by
      obtain ⟨name,params,result,args,io,attr,mode⟩ := q'
      cases at_
      exact rule'.unique rule.dispatch
    subst same; exact ⟨shut,back⟩
  intro _ _ at_ _ _ find ext env bound
  cases at_
  obtain ⟨_,d,find',ext',ps,ty,_⟩ := rule.dispatch
  cases find.symm.trans find'
  cases ext.symm.trans ext'
  refine ⟨?_,fun t h => ?_⟩
  · have size := (RC.bindParams_typed bound).1
    have some := rule.nonempty
    simpa [Array.isEmpty,size] using some
  · cases ty.symm.trans h
    exact rule.value

/-- The machine does not ask the host about a call outside the typing. -/
theorem HostRule.untyped_stop {m : Module} {q : Request a} (rule : HostRule m q)
    {p : ExclusivityPolicy a} {fr : List (Frame a)} {rt : Runtime a} (bad : q.typed rt.heap = false)
    (o : ExternalOracle a) : step m p o ⟨.call q.name q.args,fr,rt⟩ = .inl (.goesWrong rt.trace) := by
  rw [step,rule.advance_eq]
  simp [external,ensure,bad,bind,Except.bind]

theorem Boundary.mismatch {m : Module} {f : Name} {d : Decl} {args : Array (Value a)}
    {fr : List (Frame a)} {rt : Runtime a} {o : OpenSlots} {r : Roots} (found : m.program.findDecl? f = some d)
    (bad : RC.Mismatch d.params.toList args.toList) : Boundary m ⟨.call f args,fr,rt⟩ o r := by
  refine ⟨.mismatch found bad,nofun,?_⟩
  intro _ _ at_ _ _ find _ env bound
  cases at_
  cases found.symm.trans find
  rw [bad.bindAt []] at bound; cases bound

theorem Instruction.boundary {m : Module} {base : List Location} {s : State a} {c dst : Cut a}
    (rule : Instruction m base s c dst) (pre : Owned m s c.vars c.slots base) :
    Boundary m s c.slots (locals c.vars base) := by
  cases rule with
  | data | framed | framedProject | framedRetain => exact .of_code nofun
  | framedHost q rule typed reserve back => exact .of_host rule (rule.closed reserve pre) back
  | host q rule typed back => exact .of_host rule (fun _ _ _ => rfl) back
  | ground rule =>
    cases rule with
    | enter found _ _ body => exact .of_body found body
    | hit found _ _ body => exact .of_body found body
    | cache => exact .of_code nofun fun _ _ _ _ => rfl
  | finish => exact .of_code nofun fun _ _ _ _ => rfl
  | control rule =>
    cases rule with
    | enter args code => exact .of_body args.found code
    | _ => exact .of_code nofun

namespace RC

/-- A plain instruction or a checked Tier 1 step. The latter must account
for every continuing transition and explain any undefined behavior. -/
def Permitted (tier : Bool) (m : Module) (base : List Location) (p : ExclusivityPolicy a)
    (s : State a) (c dst : Cut a) : Prop :=
  Instruction m base s c dst ∨ tier = true ∧ Boundary m s c.slots (locals c.vars base) ∧
    ∀ o : ExternalOracle a, ExternalOracle.Admissible m o → m.WF a →
      (∀ next, step m p o s = .inr next →
        Aligned dst.vars next.control next.frames ∧ StepUse m s next c.slots dst.slots
          (locals c.vars base) (locals dst.vars base)) ∧
      (∀ tr, step m p o s = .inl (.goesWrong tr) → ShapeGuard m s)

def Rules (tier : Bool) (m : Module) (inv : State a → Cut a → Prop)
    (base : List Location) : Prop :=
  ∀ s c, inv s c → Owned m s c.vars c.slots base → ∀ p : ExclusivityPolicy a,
    ∃ dst, Permitted tier m base p s c dst ∧
      ∀ o : ExternalOracle a, ExternalOracle.Admissible m o →
        ∀ next, step m p o s = .inr next → inv next dst

theorem Rules.strict {inv : State a → Cut a → Prop} (h : Rules false m inv base) :
    WellOwned m inv base := by
  intro s c mem own p
  obtain ⟨dst,rule,tail⟩ := h s c mem own p
  exact ⟨dst,rule.elim id (fun h => by cases h.1),tail⟩

/-- The second flag says whether the certificate may contain closure
operations, the third whether a local object word may be passed at an erased
or void parameter. Both are off by default, so `Assumptions a tier` is the
present set. -/
structure Assumptions (a : WordSize) (_tier : Bool) (_closures : Bool := false)
    (_lax : Bool := false) where
  holds : List Location → State a → Cut a → Prop

instance {tier clo lax : Bool} : CoeFun (Assumptions a tier clo lax)
    (fun _ => List Location → State a → Cut a → Prop) := ⟨Assumptions.holds⟩

abbrev Sites := List (LCNF.FunDecl .impure × Nat)
abbrev Joins (a : WordSize) := List (FVarId × Join a)

/-- A bind extends the active environment but never changes the suffix
captured by a join. The number of saved registers is a static quantity. -/
inductive Captured : Sites → Joins a → Env a → Prop where
  | nil {e} : Captured [] [] e
  | cons {J js e} (d : LCNF.FunDecl .impure) (front : Env a) :
      Captured J js e →
      Captured ((d,e.length)::J) ((d.fvarId,⟨d,e,js⟩)::js) (front ++ e)

theorem Captured.prepend {J js e} (ok : Captured (a := a) J js e) (prefixEnv : Env a) :
    Captured J js (prefixEnv ++ e) := by
  cases ok with
  | nil => exact .nil
  | cons d front old => rw [← List.append_assoc]; exact .cons d _ old

theorem Captured.push {J js e} (ok : Captured (a := a) J js e) {x v} :
    Captured J js ((x,v) :: e) := ok.prepend [(x,v)]

end RC
end Fir.LeanIR.Spec
