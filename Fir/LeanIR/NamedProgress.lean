import Fir.LeanIR.NamedSafety

/-!
A call promises a property of any value it returns. Its body may call itself
or other members of the family. Each suspended caller must handle every
result allowed by the callee. The proof proceeds by induction on execution
prefixes and needs no measure on arguments or recursion depth.

By default each selected byte must have an arm. A caller can instead name
the missing cases it wants to diagnose. In that mode `Valid.classify`
provides safety or an actual prefix ending at one of those cases.
-/

namespace Fir.LeanIR.Impure.NamedProgress

open Lean Lean.Compiler

/-- An unranked call family relates a function name and argument array to a
postcondition on any value the call may return, without a termination bound. -/
abbrev Calls := Name → Array Value → (Value → Prop) → Prop

/-- A permitted exception to coverage names the exact case and tag. -/
abbrev Gaps := LCNF.Cases .impure → UInt8 → Prop

/-- The derivation follows the syntax of one body. The call rule uses
the family contract even when the callee is the current function. -/
inductive Block (allow : Gaps) (calls : Calls) (post : Value → Prop) :
    Env → LCNF.Code .impure → Prop where
  /-- Returning a bound local yields a value satisfying `post`. -/
  | ret {env id v} (read : lookup env id = some v) (ok : post v) :
      Block allow calls post env (.return id)
  /-- Branching on a `UInt8` discriminant requires a covered arm or default. -/
  | branch {env} {cs : LCNF.Cases .impure} {tag : UInt8} {body}
      (read : lookup env cs.discr = some (.scalar (.uint8 tag)))
      (covered : chooseAlt tag.toNat cs.alts.toList = some body)
      (arm : Block allow calls post env body) :
      Block allow calls post env (.cases cs)
  /-- A missing arm is an explicit diagnostic, never a successful return. -/
  | missing {env} {cs : LCNF.Cases .impure} {tag : UInt8}
      (read : lookup env cs.discr = some (.scalar (.uint8 tag)))
      (none : chooseAlt tag.toNat cs.alts.toList = none)
      (allowed : allow cs tag) :
      Block allow calls post env (.cases cs)
  /-- Saturated internal named call with typed resumption for every value
  satisfying `retPost`. -/
  | call {env} {d : LCNF.LetDecl .impure} {name args vs retPost tail}
      (site : d.value = .fap name args)
      (read : evalArgs env args = .ok vs)
      (use : calls name vs retPost)
      (resume : ∀ v, retPost v → Block allow calls post (bind env d.fvarId v) tail) :
      Block allow calls post env (.let d tail)
  /-- A caller must be ready for any address allocated by boxing. -/
  | box64 {env} {d : LCNF.LetDecl .impure} {id x tail}
      (site : d.value = .box LCNF.ImpureType.uint64 id)
      (read : lookup env id = some (.scalar (.uint64 x)))
      (rest : ∀ ref, Block allow calls post (bind env d.fvarId (.object ref)) tail) :
      Block allow calls post env (.let d tail)
  /-- The constructor rule checks the arity and hides the object identity. -/
  | ctor {env} {d : LCNF.LetDecl .impure} {info args vs tail}
      (site : d.value = .ctor info args)
      (read : evalArgs env args = .ok vs)
      (arity : vs.size = info.size)
      (rest : ∀ ref, Block allow calls post (bind env d.fvarId (.object ref)) tail) :
      Block allow calls post env (.let d tail)

/-- Validate every call in `calls` against its actual positive-arity code
declaration in `p`, with no `Nat` descent or termination premise. -/
def Valid (p : ImpureProgram) (calls : Calls) (allow : Gaps := fun _ _ => False) : Prop :=
  ∀ ⦃name args post⦄, calls name args post →
    ∃ d body env, p.findDecl? name = some d ∧ d.value = .code body ∧
      0 < args.size ∧ args.size = d.params.size ∧ bindParams d.params args = .ok env ∧
      Block allow calls post env body

/-- Forget the `Nat` step bound of a ranked `NamedSafety.Calls` contract. -/
def forgetBound (calls : NamedSafety.Calls) : Calls :=
  fun name args post => ∃ n, calls name args post n

/-- Every ranked `NamedSafety.Block` derivation forgets to an unranked `Block`. -/
theorem Block.ofRanked {calls : NamedSafety.Calls} {post : Value → Prop}
    {env : Env} {code : LCNF.Code .impure} {n : Nat}
    (h : NamedSafety.Block calls post env code n) :
    Block (fun _ _ => False) (forgetBound calls) post env code := by
  induction h with
  | ret read ok => exact .ret read ok
  | branch read covered _ ih => exact .branch read covered ih
  | call site read use _ ih => exact .call site read ⟨_, use⟩ ih
  | box64 site read _ ih => exact .box64 site read ih
  | ctor site read arity _ ih => exact .ctor site read arity ih

/-- A bounded contract gives a progress contract for the same calls. -/
theorem Valid.ofRanked {p : ImpureProgram} {calls : NamedSafety.Calls}
    (valid : NamedSafety.Valid p calls) :
    Valid p (forgetBound calls) := by
  intro name args post h
  obtain ⟨n, use⟩ := h
  obtain ⟨d, body, env, _, found, defn, pos, arity, bound, _, block⟩ := valid use
  exact ⟨d, body, env, found, defn, pos, arity, bound, Block.ofRanked block⟩

/-- Each saved `.bind` frame expects a value satisfying
its callee postcondition `here` and resumes into a valid block for `outer`. -/
inductive Frames (allow : Gaps) (calls : Calls) (post : Value → Prop) :
    (Value → Prop) → List Frame → Prop where
  | nil : Frames allow calls post post []
  | bind {env id tail joins here outer fs}
      (resume : ∀ v, here v → Block allow calls outer (Impure.bind env id v) tail)
      (rest : Frames allow calls post outer fs) :
      Frames allow calls post here (.bind id tail env joins :: fs)

/-- Active machine control paired with the postcondition expected by the top of
the resumption stack. -/
inductive Active (allow : Gaps) (calls : Calls) (here : Value → Prop) :
    Env → Control → Prop where
  | entry {env name args} (use : calls name args here) :
      Active allow calls here env (.invokeName name args)
  | body {env code} (checked : Block allow calls here env code) :
      Active allow calls here env (.code code)
  | result {env v} (ok : here v) :
      Active allow calls here env (.yielded v)

/-- Unranked finite-prefix state invariant for closed internal named calls. -/
def State (allow : Gaps) (p : ImpureProgram) (calls : Calls) (post : Value → Prop)
    (s : MachineState) : Prop :=
  s.program = p ∧ ∃ here, Active allow calls here s.env s.control ∧
    Frames allow calls post here s.frames

/-- A byte-valued selection without a matching branch or default. -/
def Miss (allow : Gaps) (s : MachineState) : Prop :=
  ∃ (cs : LCNF.Cases .impure) (b : UInt8), s.control = .code (.cases cs) ∧
    lookup s.env cs.discr = some (.scalar (.uint8 b)) ∧
    chooseAlt b.toNat cs.alts.toList = none ∧ allow cs b

private theorem Miss.done {allow : Gaps} {s : MachineState} (bad : Miss allow s) :
    coreStep s = .done (observe s (.fault .invalidCases)) := by
  obtain ⟨cs, b, ctrl, read, none, _⟩ := bad
  simp only [coreStep, ctrl, lookupValue, read, getTag, NamedSafety.byteTag, none]
  rfl

theorem Miss.faults {allow : Gaps} {s : MachineState} (bad : Miss allow s) (impl : ExternalImpl) :
    executeStep impl s = .done (observe s (.fault .invalidCases)) := by
  rw [executeStep, bad.done]

variable {allow : Gaps} {p : ImpureProgram} {calls : Calls} {post : Value → Prop}

/-- One-step progress and preservation for the unranked state invariant. -/
theorem State.advances (valid : Valid p calls allow) {s : MachineState}
    (ok : State allow p calls post s) :
    Safety.Advances NamedSafety.closed post (State allow p calls post) s ∨ Miss allow s := by
  obtain ⟨prog, ctrl, env, joins, fs, rt⟩ := s
  obtain ⟨rfl, here, active, frames⟩ := ok
  cases active with
  | entry use =>
    obtain ⟨d, body, env', found, defn, pos, arity, bound, block⟩ := valid use
    apply Or.inl
    apply Safety.Advances.internal
    · simp [coreStep, invokeDecl, found, defn, ← arity, Array.isEmpty,
        Nat.ne_of_gt pos, bound]
      rfl
    exact ⟨rfl, here, .body block, frames⟩
  | result hv =>
    cases frames with
    | nil => exact .inl (.returned rfl rfl hv)
    | bind resume rest =>
      apply Or.inl
      apply Safety.Advances.internal
      · simp only [coreStep]
        rfl
      exact ⟨rfl, _, .body (resume _ hv), rest⟩
  | body checked =>
    cases checked with
    | ret read hv =>
      apply Or.inl
      apply Safety.Advances.internal
      · simp only [coreStep, lookupValue, read]
        rfl
      exact ⟨rfl, here, .result hv, frames⟩
    | branch read covered arm =>
      apply Or.inl
      apply Safety.Advances.internal
      · simp only [coreStep, lookupValue, read, getTag, NamedSafety.byteTag, covered]
        rfl
      exact ⟨rfl, here, .body arm, frames⟩
    | missing read none allowed => exact .inr ⟨_, _, rfl, read, none, allowed⟩
    | call site read use resume =>
      apply Or.inl
      apply Safety.Advances.internal
      · simp only [coreStep, evalLetValue, site, read,
          Except.bind, Bind.bind, Pure.pure, Except.pure, pushBindFrame]
        rfl
      exact ⟨rfl, _, .entry use, .bind resume frames⟩
    | box64 site read rest =>
      apply Or.inl
      apply Safety.Advances.internal
      · simp only [coreStep, evalLetValue, site, lookupValue, read,
          Except.bind, Bind.bind, Pure.pure, Except.pure]
        rfl
      exact ⟨rfl, here, .body (rest _), frames⟩
    | ctor site read arity rest =>
      obtain ⟨_, _, allocated⟩ := NamedSafety.constructorObject rt arity
      apply Or.inl
      apply Safety.Advances.internal
      · simp only [coreStep, evalLetValue, site, read,
          Except.bind, Bind.bind, Pure.pure, Except.pure, allocated]
        rfl
      exact ⟨rfl, here, .body (rest _), frames⟩

theorem State.initial {entry : Name} {args : Array Value}
    (call : calls entry args post) (rt : RuntimeState := {}) :
    State allow p calls post (initialState p entry args rt) :=
  ⟨rfl, post, .entry call, .nil⟩

/-- A closed control point either takes an internal step or finishes.
An allowed gap finishes with a diagnostic. -/
theorem State.internal {s : MachineState} (valid : Valid p calls allow)
    (ok : State allow p calls post s) :
    (∃ t, coreStep s = .next t ∧ State allow p calls post t) ∨
    ∃ o, coreStep s = .done o := by
  rcases ok.advances valid with h | miss
  · cases h.progress with
    | @returned v code clear _ =>
      exact .inr ⟨observe s (.returned v), by simp [coreStep, code, clear]⟩
    | step step =>
      cases step with
      | internal go => exact .inl ⟨_, go, h.preserve _ (.internal go)⟩
      | external _ no => exact no.elim
  exact .inr ⟨_, miss.done⟩

variable {s t : MachineState} {n : Nat} {impl : ExternalImpl}

/-- The same prefix is valid under every external specification.
Even a run that ends in a missing case preserves the invariant up to that point. -/
theorem State.after (valid : Valid p calls allow) (ok : State allow p calls post s)
    (path : ExecSteps impl n s t) :
    State allow p calls post t ∧ ∀ spec, Steps spec n s t := by
  induction path with
  | refl => exact ⟨ok, fun _ => .refl _⟩
  | step head _ ih =>
    rcases ok.internal valid with ⟨_, go, next⟩ | ⟨_, done⟩
    · simp only [executeStep, go, ExecResult.next.injEq] at head
      cases head
      obtain ⟨last, rest⟩ := ih next
      exact ⟨last, fun spec => .step (.internal go) (rest spec)⟩
    simp [executeStep, done] at head

/-- Neither the protocol nor the provider restricts a closed prefix.
The endpoint and the number of transitions agree exactly. -/
theorem State.steps_iff (valid : Valid p calls allow) (ok : State allow p calls post s)
    (spec : ExternalSpec) (impl : ExternalImpl) :
    Steps spec n s t ↔ ExecSteps impl n s t := by
  refine ⟨?_, fun path => (ok.after valid path).2 spec⟩
  intro path
  induction path with
  | refl => exact .refl _
  | step head _ ih =>
    rcases ok.internal valid with ⟨_, go, next⟩ | ⟨_, done⟩
    · cases head with
      | internal eq =>
        cases CoreResult.next.inj (go.symm.trans eq)
        exact .step (by rw [executeStep, go]) (ih next)
      | external eq => cases go.symm.trans eq
    cases head with
    | internal eq | external eq => cases done.symm.trans eq

/-- Completed observations include the missing-case fault.
There is no reachable request where a provider error could add an observation. -/
theorem State.done_iff (valid : Valid p calls allow) (ok : State allow p calls post s)
    (impl : ExternalImpl) {o : Observation} :
    coreStep s = .done o ↔ executeStep impl s = .done o := by
  rcases ok.internal valid with ⟨_, go, _⟩ | ⟨_, done⟩
  · simp [executeStep, go]
  simp [executeStep, done]

/-- If safety fails, some interpreter prefix reaches a missing case.
No external operation is reachable, so the implementation is arbitrary. -/
theorem Valid.classify (valid : Valid p calls allow) {entry : Name} {args : Array Value}
    (call : calls entry args post) (rt : RuntimeState) (impl : ExternalImpl) :
    Safety.Safe NamedSafety.closed post (initialState p entry args rt) ∨
    ∃ n t, run (n + 1) impl (initialState p entry args rt) = .outOfFuel t ∧ Miss allow t := by
  by_cases absent : ∃ n t,
      run (n + 1) impl (initialState p entry args rt) = .outOfFuel t ∧ Miss allow t
  · exact .inr absent
  left
  let I := fun s => State allow p calls post s ∧
    ∀ n t, run n impl s = .outOfFuel t → ¬ Miss allow t
  apply Safety.invariant (I := I)
  · rintro s ⟨ok, noMiss⟩
    obtain h | missing := ok.advances valid
    · refine ⟨h.progress, fun t st => ⟨h.preserve _ st, ?_⟩⟩
      intro n u eq
      cases st with
      | internal next =>
        apply noMiss (n + 1) u
        rw [run, executeStep, next]
        exact eq
      | external _ impossible => exact impossible.elim
    · exact (noMiss 0 s rfl missing).elim
  · refine ⟨State.initial call rt, ?_⟩
    rintro (_ | n) t eq miss
    · cases RunResult.outOfFuel.inj eq
      obtain ⟨_, _, ctrl, _⟩ := miss
      contradiction
    · exact absent ⟨n, t, eq, miss⟩

theorem Valid.safe (valid : Valid p calls) {entry : Name} {args : Array Value}
    (call : calls entry args post) (rt : RuntimeState := {}) :
    Safety.Safe NamedSafety.closed post (initialState p entry args rt) :=
  (valid.classify call rt rejectExternals).resolve_right (by
    rintro ⟨_, _, _, _, _, _, _, _, impossible⟩
    exact impossible)

end Fir.LeanIR.Impure.NamedProgress
