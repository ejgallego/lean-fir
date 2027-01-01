module

public import FirTalos.Binary.SilentRuns
public import FirTalos.Binary.Endless

/-!
# Leaving out decrements: the simulation

The linker leaves out a checked decrement of a local that holds a small number.
Both machines here have the same host. `Code` relates the code before and after.
`sim_runs` says that the runs are the same if the site condition holds along the
run before the pass. The run after the pass can have fewer steps.

Kinds of locals belong to a function, and a machine state does not say which
function runs. `Active` follows the calls of a run and names the functions.
-/

@[expose] public section

set_option autoImplicit false

namespace FirTalos.DecrementPass

open Wasm FirTalos.Correctness FirTalos.GenericTargetMachine FirTalos.Binary.Endless
open FirTalos.TailCallRefinement FirTalos.SilentRuns Fir.Compiler

/-- What the pass may do in one function. -/
structure Rules where
  /-- The old and the new index of a callee. -/
  call : Nat → Nat → Prop
  /-- A read of this local and a call of this old callee are left out. -/
  drop : Nat → Nat → Prop

/-- An instruction that the machine leaves to `execOne`. -/
def Flat : Instruction → Prop
  | .block .. | .loop .. | .iff .. | .br _ | .call _ | .ret => False
  | _ => True

/-- Control never passes these instructions. -/
def Stops : Instruction → Prop
  | .ret | .br _ | .unreachable => True
  | _ => False

/-- Code before and after the pass. What follows a stop is dead. -/
inductive Code (r : Rules) : Program → Program → Prop
  | nil : Code r [] []
  | plain {i : Instruction} {p q : Program} : Flat i → Code r p q →
      Code r (i :: p) (i :: q)
  | stop {i : Instruction} {p q : Program} : Stops i → Code r (i :: p) (i :: q)
  | call {k k' : Nat} {p q : Program} : r.call k k' → Code r p q → Code r (.call k :: p) (.call k' :: q)
  | drop {i k : Nat} {p q : Program} : r.drop i k → Code r p q → Code r (.localGet i :: .call k :: p) q
  | block {a b : Nat} {c c' p q : Program} : Code r c c' → Code r p q →
      Code r (.block a b c :: p) (.block a b c' :: q)
  | loop {a b : Nat} {c c' p q : Program} : Code r c c' → Code r p q →
      Code r (.loop a b c :: p) (.loop a b c' :: q)
  | iff {a b : Nat} {c c' d d' p q : Program} : Code r c c' → Code r d d' → Code r p q →
      Code r (.iff a b c d :: p) (.iff a b c' d' :: q)

/-- The two indices name the same host function, or the same function of the module. -/
inductive Callee {σ : Type} (m n : Module) (env env' : HostEnv σ) (k k' : Nat) : Prop
  | host {imp imp' : ImportDecl} : m.imports[k]? = some imp → n.imports[k']? = some imp' →
      imp'.params.length = imp.params.length → imp'.results.length = imp.results.length →
      env'.funcs[k']? = env.funcs[k]? → Callee m n env env' k k'
  | func : m.imports[k]? = none → n.imports[k']? = none →
      k' - n.imports.length = k - m.imports.length → Callee m n env env' k k'

/-- An import with one parameter and no result. -/
def Release (m : Module) (k : Nat) : Prop :=
  ∃ imp, m.imports[k]? = some imp ∧ imp.params.length = 1 ∧ imp.results.length = 0

/-- A function before and after the pass. -/
structure Func (r : Rules) (f g : Function) : Prop where
  params : g.params = f.params
  locals : g.locals = f.locals
  results : g.results = f.results
  body : Code r f.body g.body

/-- The two modules, with the source `F` of each function. -/
structure Linked {σ F : Type} (R : F → Rules) (fns : Nat → Option F) (atomic : Instruction → Bool)
    (m n : Module) (env env' : HostEnv σ) : Prop where
  same : ∀ {i}, atomic i = true → Flat i → ∀ (st : Store σ) ls,
    execOne 1 n st ls i env' = execOne 1 m st ls i env
  get : ∀ i, atomic (.localGet i) = true
  callee : ∀ {f k k'}, (R f).call k k' → Callee m n env env' k k'
  body : ∀ {j f}, fns j = some f → ∃ g g', m.funcs[j]? = some g ∧ n.funcs[j]? = some g' ∧ Func (R f) g g'
  missing : ∀ {j}, fns j = none → m.funcs[j]? = none ∧ n.funcs[j]? = none
  drops : ∀ {f i k}, (R f).drop i k → Release m k

section Machine

variable {σ E Q F : Type}

/-- How one step changes the list of active functions, the running one first. -/
inductive Moves (fns : Nat → Option F) (m : Module) (a a' : StructuredWasmState σ) :
    List F → List F → Prop
  | stay {fs : List F} : callDepth a'.frames = callDepth a.frames → Moves fns m a a' fs fs
  | enter {k : Nat} {g : F} {fs : List F} {ls : Locals} {p : Program} :
      a.control = .running ls (.call k :: p) → m.imports[k]? = none →
      fns (k - m.imports.length) = some g →
      callDepth a'.frames = callDepth a.frames + 1 → Moves fns m a a' fs (g :: fs)
  | leave {f : F} {fs : List F} : callDepth a.frames = callDepth a'.frames + 1 →
      Moves fns m a a' (f :: fs) fs

/-- The functions that are active at each time of a run. -/
inductive Active (fns : Nat → Option F) (m : Module) (step : Step σ E Q)
    (start : StructuredWasmState σ) (f₀ : F) : Nat → List F → Prop
  | start : Active fns m step start f₀ 0 [f₀]
  | step {t : Nat} {fs gs : List F} {a a' : StructuredWasmState σ} : Active fns m step start f₀ t fs →
      atTime step start t = .inr a → atTime step start (t + 1) = .inr a' →
      Moves fns m a a' fs gs → Active fns m step start f₀ (t + 1) gs

/-- At each decrement that is left out, the local holds a word on which the checked
call returns and changes nothing. -/
def DropsHold (R : F → Rules) (fns : Nat → Option F) (m : Module) (env : HostEnv σ) (step : Step σ E Q)
    (start : StructuredWasmState σ) (f₀ : F) : Prop :=
  ∀ {t s f fs ls i k p}, atTime step start t = .inr s → Active fns m step start f₀ t (f :: fs) →
    s.control = .running ls (.localGet i :: .call k :: p) → (R f).drop i k →
    ∃ w h, ls.get i = some (.i32 w) ∧ env.funcs[k]? = some h ∧ h.invoke s.store [.i32 w] = .Return [] s.store

/-- Frames before and after the pass, with the active functions. -/
inductive Frames (R : F → Rules) : List F → List StructuredWasmFrame → List StructuredWasmFrame → Prop
  | nil {f : F} : Frames R [f] [] []
  | label {f : F} {fs : List F} {r : Nat} {below : List Value} {p q : Program}
      {a b : List StructuredWasmFrame} : Code (R f) p q → Frames R (f :: fs) a b →
      Frames R (f :: fs) (.label r below p :: a) (.label r below q :: b)
  | loop {f : F} {fs : List F} {c r : Nat} {below : List Value} {d d' p q : Program}
      {a b : List StructuredWasmFrame} : Code (R f) d d' → Code (R f) p q → Frames R (f :: fs) a b →
      Frames R (f :: fs) (.loop c r below d p :: a) (.loop c r below d' q :: b)
  | call {f g : F} {fs : List F} {r : Nat} {below : List Value} {ls : Locals} {p q : Program}
      {a b : List StructuredWasmFrame} : Code (R f) p q → Frames R (f :: fs) a b →
      Frames R (g :: f :: fs) (.call r below ls p :: a) (.call r below ls q :: b)

inductive Control (r : Rules) (m n : Module) (env env' : HostEnv σ) (st : Store σ) :
    StructuredWasmControl → StructuredWasmControl → Prop
  | running {ls : Locals} {p q : Program} : Code r p q → Control r m n env env' st (.running ls p) (.running ls q)
  | breaking {l : Nat} {ls : Locals} : Control r m n env env' st (.breaking l ls) (.breaking l ls)
  | returning {vs : List Value} : Control r m n env env' st (.returning vs) (.returning vs)
  | halted {vs : List Value} : Control r m n env env' st (.halted vs) (.halted vs)

/-- States before and after the pass. -/
structure Related (R : F → Rules) (m n : Module) (env env' : HostEnv σ) (f : F) (fs : List F)
    (a b : StructuredWasmState σ) : Prop where
  store : b.store = a.store
  control : Control (R f) m n env env' a.store a.control b.control
  frames : Frames R (f :: fs) a.frames b.frames

theorem Frames.depth {R : F → Rules} {fs : List F} {a b : List StructuredWasmFrame} (h : Frames R fs a b) :
    callDepth a = callDepth b := by
  induction h <;> simp_all [callDepth]

end Machine

/-! ## Calls of the host -/

section Host

variable {σ : Type} {m n : Module} {env env' : HostEnv σ} {st : Store σ} {ls : Locals}

theorem host_call {k : Nat} {imp : ImportDecl} {h : HostFn σ} (found : m.imports[k]? = some imp)
    (host : env.funcs[k]? = some h) :
    execOne 1 m st ls (.call k) env =
      match h.invoke st (ls.values.take imp.params.length).reverse with
      | .Return vs st' => .Fallthrough st'
          { ls with values := vs.take imp.results.length ++ ls.values.drop imp.params.length }
      | .Trap st' msg => .Trap st' msg
      | .Throw st' tag args => .Throwing tag args st' ls := by
  rw [execOne.eq_def]
  simp only [Wasm.run.eq_def, found, host]
  cases h.invoke st (ls.values.take imp.params.length).reverse <;> rfl

theorem host_call_none {k : Nat} {imp : ImportDecl} (found : m.imports[k]? = some imp)
    (host : env.funcs[k]? = none) :
    ∃ msg, execOne 1 m st ls (.call k) env = .Invalid msg := by
  rw [execOne.eq_def]
  simp only [Wasm.run.eq_def, found, host]
  exact ⟨_, rfl⟩

end Host

/-! ## One step -/

section Steps

variable {σ E Q F : Type} {R : F → Rules} {fns : Nat → Option F} {atomic : Instruction → Bool}
  {m n : Module} {env env' : HostEnv σ} {trace : Store σ → Array E}
  {terminal : Store σ → List Value → Behavior E Q ExhaustionWitness}
  {classify : Nat → Store σ → Behavior E Q ExhaustionWitness}

/-- What the machine does with the result of one instruction. -/
def settle (trace : Store σ → Array E) (classify : Nat → Store σ → Behavior E Q ExhaustionWitness)
    (t : Nat) (st : Store σ) (p : Program) (fr : List StructuredWasmFrame) :
    Continuation σ → Sum (Behavior E Q ExhaustionWitness) (StructuredWasmState σ)
  | .Fallthrough st' ls' => .inr ⟨st', .running ls' p, fr⟩
  | .Trap st' _ => .inl (classify t st')
  | _ => .inl (.goesWrong (trace st))

theorem step_atomic {i : Instruction} (h : Flat i) (t : Nat) (st : Store σ)
    (ls : Locals) (p : Program) (fr : List StructuredWasmFrame) :
    targetStepWithTerminal atomic trace terminal classify m env t ⟨st, .running ls (i :: p), fr⟩ =
      if atomic i then settle trace classify t st p fr (execOne 1 m st ls i env)
      else .inl (.goesWrong (trace st)) := by
  cases i <;> first | exact absurd h id | rfl

theorem step_import {k : Nat} {imp : ImportDecl} (h : m.imports[k]? = some imp) (t : Nat) (st : Store σ)
    (ls : Locals) (p : Program) (fr : List StructuredWasmFrame) :
    targetStepWithTerminal atomic trace terminal classify m env t ⟨st, .running ls (.call k :: p), fr⟩ =
      settle trace classify t st p fr (execOne 1 m st ls (.call k) env) := by
  simp only [targetStepWithTerminal, h]
  generalize execOne 1 m st ls _ env = c
  cases c <;> rfl

/-- Both machines make one step. -/
def Locked (R : F → Rules) (fns : Nat → Option F) (atomic : Instruction → Bool) (m n : Module)
    (env env' : HostEnv σ) (trace : Store σ → Array E)
    (terminal : Store σ → List Value → Behavior E Q ExhaustionWitness)
    (classify : Nat → Store σ → Behavior E Q ExhaustionWitness)
    (t : Nat) (f : F) (fs : List F) (a b : StructuredWasmState σ) : Prop :=
  (∃ c, targetStepWithTerminal atomic trace terminal classify m env t a = .inl c ∧
    ∀ k, ∃ d, targetStepWithTerminal atomic trace terminal classify n env' k b = .inl d ∧
      BehaviorMatch classify d c) ∨
  ∃ a' b' g gs, targetStepWithTerminal atomic trace terminal classify m env t a = .inr a' ∧
    (∀ k, targetStepWithTerminal atomic trace terminal classify n env' k b = .inr b') ∧
    Moves fns m a a' (f :: fs) (g :: gs) ∧ Related R m n env env' g gs a' b'

variable {t : Nat} {f : F} {fs : List F} {st : Store σ} {ls : Locals} {fr gr : List StructuredWasmFrame}

/-- The two machines run one instruction with the same result. -/
theorem locked_same {c d : Continuation σ} {a b : StructuredWasmState σ} {p q : Program} (eq : d = c)
    (left : ∀ t, targetStepWithTerminal atomic trace terminal classify m env t a = settle trace classify t a.store p a.frames c)
    (right : ∀ t, targetStepWithTerminal atomic trace terminal classify n env' t b = settle trace classify t b.store q b.frames d)
    (store : b.store = a.store) (frames : Frames R (f :: fs) a.frames b.frames)
    (rest : ∀ st' ls', c = .Fallthrough st' ls' →
      Control (R f) m n env env' st' (.running ls' p) (.running ls' q)) :
    Locked R fns atomic m n env env' trace terminal classify t f fs a b := by
  subst eq
  cases d with
  | Fallthrough st' ls' =>
    exact .inr ⟨_, _, f, fs, left t, right, .stay rfl, rfl, rest _ _ rfl, frames⟩
  | Trap st' msg =>
    exact .inl ⟨_, left t, fun k => ⟨_, right k, .inr ⟨k, t, st', rfl, rfl⟩⟩⟩
  | _ => exact .inl ⟨_, left t, fun k => ⟨_, right k, .inl (by simp only [store])⟩⟩

theorem locked_atomic (L : Linked R fns atomic m n env env') {i : Instruction} {p q : Program}
    (h : Flat i) (frames : Frames R (f :: fs) fr gr)
    (rest : ∀ st' ls', execOne 1 m st ls i env = .Fallthrough st' ls' →
      Control (R f) m n env env' st' (.running ls' p) (.running ls' q)) :
    Locked R fns atomic m n env env' trace terminal classify t f fs
      ⟨st, .running ls (i :: p), fr⟩ ⟨st, .running ls (i :: q), gr⟩ := by
  cases yes : atomic i with
  | true =>
    exact locked_same (L.same yes h st ls)
      (fun t => by rw [step_atomic h, ite_eq_left yes]) (fun t => by rw [step_atomic h, ite_eq_left yes]) rfl frames rest
  | false =>
    exact .inl ⟨_, by rw [step_atomic h, ite_eq_right (by simp [yes])],
      fun k => ⟨_, by rw [step_atomic h, ite_eq_right (by simp [yes])], .inl rfl⟩⟩

/-- The same host function under two indices. -/
theorem same_host {k k' : Nat} {imp imp' : ImportDecl} (h : m.imports[k]? = some imp)
    (h' : n.imports[k']? = some imp') (ps : imp'.params.length = imp.params.length)
    (rs : imp'.results.length = imp.results.length) (host : env'.funcs[k']? = env.funcs[k]?) :
    execOne 1 n st ls (.call k') env' = execOne 1 m st ls (.call k) env ∨
      ((∃ e, execOne 1 n st ls (.call k') env' = .Invalid e) ∧ ∃ e, execOne 1 m st ls (.call k) env = .Invalid e) := by
  cases g : env.funcs[k]? with
  | none => exact .inr ⟨host_call_none h' (host.trans g), host_call_none h g⟩
  | some hf => exact .inl (by rw [host_call h' (host.trans g), host_call h g, ps, rs])

theorem locked_call (L : Linked R fns atomic m n env env') {k k' : Nat} {p q : Program}
    (h : Callee m n env env' k k') (code : Code (R f) p q) (frames : Frames R (f :: fs) fr gr) :
    Locked R fns atomic m n env env' trace terminal classify t f fs
      ⟨st, .running ls (.call k :: p), fr⟩ ⟨st, .running ls (.call k' :: q), gr⟩ := by
  cases h with
  | @host imp imp' h h' ps rs host =>
    obtain eq | ⟨⟨e, right⟩, e', left⟩ := same_host (st := st) (ls := ls) h h' ps rs host
    · exact locked_same eq (fun t => step_import h t ..) (fun t => step_import h' t ..) rfl frames
        fun _ _ _ => .running code
    · exact .inl ⟨.goesWrong (trace st), by rw [step_import h, left]; rfl,
        fun k => ⟨.goesWrong (trace st), by rw [step_import h', right]; rfl, .inl rfl⟩⟩
  | func h h' index =>
    cases found : fns (k - m.imports.length) with
    | none =>
      obtain ⟨g, g'⟩ := L.missing found
      rw [← index] at g'
      exact .inl ⟨.goesWrong (trace st), by simp only [targetStepWithTerminal, h, g],
        fun _ => ⟨.goesWrong (trace st), by simp only [targetStepWithTerminal, h', g'], .inl rfl⟩⟩
    | some callee =>
      obtain ⟨g, g', at_, at', F⟩ := L.body found
      rw [← index] at at'
      refine .inr ⟨⟨st, .running (g.toLocals (ls.values.take g.numParams).reverse) g.body,
          .call g.results.length (ls.values.drop g.numParams) ls p :: fr⟩,
        ⟨st, .running (g.toLocals (ls.values.take g.numParams).reverse) g'.body,
          .call g.results.length (ls.values.drop g.numParams) ls q :: gr⟩, callee, f :: fs,
        by simp only [targetStepWithTerminal, h, at_], fun _ => ?_,
        .enter rfl h found rfl, rfl, .running F.body, .call code frames⟩
      simp only [targetStepWithTerminal, h', at', Function.toLocals, Function.numParams, F.params, F.locals,
        F.results]

theorem locked_code (L : Linked R fns atomic m n env env') {p q : Program} (code : Code (R f) p q)
    (frames : Frames R (f :: fs) fr gr)
    (keep : ¬ ∃ i k p', p = .localGet i :: .call k :: p' ∧ (R f).drop i k ∧ Code (R f) p' q) :
    Locked R fns atomic m n env env' trace terminal classify t f fs
      ⟨st, .running ls p, fr⟩ ⟨st, .running ls q, gr⟩ := by
  cases code with
  | nil =>
    cases frames with
    | nil => exact .inr ⟨_, _, f, [], rfl, fun _ => rfl, .stay rfl, rfl, .halted, .nil⟩
    | label c fr => exact .inr ⟨_, _, f, fs, rfl, fun _ => rfl, .stay rfl, rfl, .running c, fr⟩
    | loop _ c fr => exact .inr ⟨_, _, f, fs, rfl, fun _ => rfl, .stay rfl, rfl, .running c, fr⟩
    | call c fr => exact .inr ⟨_, _, _, _, rfl, fun _ => rfl, .leave rfl, rfl, .running c, fr⟩
  | plain h rest => exact locked_atomic L h frames fun _ _ _ => .running rest
  | @stop i p q h =>
    cases i <;> try exact absurd h id
    case ret => exact .inr ⟨_, _, f, fs, rfl, fun _ => rfl, .stay rfl, rfl, .returning, frames⟩
    case br => exact .inr ⟨_, _, f, fs, rfl, fun _ => rfl, .stay rfl, rfl, .breaking, frames⟩
    case unreachable =>
      refine locked_atomic L trivial frames fun _ _ e => ?_
      rw [execOne.eq_def] at e
      cases e
  | call h rest => exact locked_call L (L.callee h) rest frames
  | drop h rest => exact absurd ⟨_, _, _, rfl, h, rest⟩ keep
  | block c rest =>
    exact .inr ⟨_, _, f, fs, rfl, fun _ => rfl, .stay rfl, rfl, .running c, .label rest frames⟩
  | loop c rest =>
    exact .inr ⟨_, _, f, fs, rfl, fun _ => rfl, .stay rfl, rfl, .running c, .loop c rest frames⟩
  | @iff a b c c' d d' p q hc hd rest =>
    obtain ⟨ps, lcs, vs⟩ := ls
    rcases vs with _ | ⟨v, vs⟩
    · exact .inl ⟨_, rfl, fun _ => ⟨_, rfl, .inl rfl⟩⟩
    cases v
    case i32 x =>
      by_cases zero : x = 0
      · subst zero
        exact .inr ⟨_, _, f, fs, rfl, fun _ => rfl, .stay rfl, rfl, .running hd, .label rest frames⟩
      · refine .inr ⟨⟨st, .running ⟨ps, lcs, vs⟩ c, .label b (vs.drop a) p :: fr⟩,
          ⟨st, .running ⟨ps, lcs, vs⟩ c', .label b (vs.drop a) q :: gr⟩, f, fs, ?_, fun _ => ?_,
          .stay rfl, rfl, .running hc, .label rest frames⟩ <;>
        · simp only [targetStepWithTerminal]
          exact ite_eq_right zero
    all_goals exact .inl ⟨_, rfl, fun _ => ⟨_, rfl, .inl rfl⟩⟩

theorem locked_state (L : Linked R fns atomic m n env env') {a b : StructuredWasmState σ}
    (rel : Related R m n env env' f fs a b)
    (keep : ∀ ls p q, a.control = .running ls p → b.control = .running ls q →
      ¬ ∃ i k p', p = .localGet i :: .call k :: p' ∧ (R f).drop i k ∧ Code (R f) p' q) :
    Locked R fns atomic m n env env' trace terminal classify t f fs a b := by
  obtain ⟨st, control, fr⟩ := a
  obtain ⟨st', control', gr⟩ := b
  obtain ⟨store, control, frames⟩ := rel
  dsimp only at store control frames
  subst store
  cases control with
  | running code =>
    exact locked_code L code frames (keep _ _ _ rfl rfl)
  | halted =>
    cases frames <;> exact .inl ⟨_, rfl, fun _ => ⟨_, rfl, .inl rfl⟩⟩
  | returning =>
    cases frames with
    | nil => exact .inr ⟨_, _, f, [], rfl, fun _ => rfl, .stay rfl, rfl, .halted, .nil⟩
    | label c fr => exact .inr ⟨_, _, f, fs, rfl, fun _ => rfl, .stay rfl, rfl, .returning, fr⟩
    | loop _ c fr => exact .inr ⟨_, _, f, fs, rfl, fun _ => rfl, .stay rfl, rfl, .returning, fr⟩
    | call c fr => exact .inr ⟨_, _, _, _, rfl, fun _ => rfl, .leave rfl, rfl, .running c, fr⟩
  | @breaking l ls =>
    cases l <;> cases frames
    case succ.label c fr => exact .inr ⟨_, _, f, fs, rfl, fun _ => rfl, .stay rfl, rfl, .breaking, fr⟩
    case succ.loop c _ fr => exact .inr ⟨_, _, f, fs, rfl, fun _ => rfl, .stay rfl, rfl, .breaking, fr⟩
    case zero.label c fr => exact .inr ⟨_, _, f, fs, rfl, fun _ => rfl, .stay rfl, rfl, .running c, fr⟩
    case zero.loop c d fr =>
      exact .inr ⟨_, _, f, fs, rfl, fun _ => rfl, .stay rfl, rfl, .running c, .loop c d fr⟩
    all_goals exact .inl ⟨_, rfl, fun _ => ⟨_, rfl, .inl rfl⟩⟩

/-- The machine before the pass runs a pair that is left out: two steps, same store
and same locals. -/
theorem drop_steps (L : Linked R fns atomic m n env env') {i k : Nat} {w : UInt32} {h : HostFn σ} {p : Program}
    (dropped : (R f).drop i k) (local_ : ls.get i = some (.i32 w)) (host : env.funcs[k]? = some h)
    (nothing : h.invoke st [.i32 w] = .Return [] st) :
    ∃ mid : StructuredWasmState σ, mid.store = st ∧ mid.frames = fr ∧
      targetStepWithTerminal atomic trace terminal classify m env t
        ⟨st, .running ls (.localGet i :: .call k :: p), fr⟩ = .inr mid ∧
      ∀ t', targetStepWithTerminal atomic trace terminal classify m env t' mid = .inr ⟨st, .running ls p, fr⟩ := by
  obtain ⟨imp, h1, h2, h3⟩ := L.drops dropped
  refine ⟨⟨st, .running { ls with values := .i32 w :: ls.values } (.call k :: p), fr⟩, rfl, rfl, ?_, fun t' => ?_⟩
  · rw [step_atomic (by trivial), ite_eq_left (L.get i), execOne.eq_def]
    simp only [local_, settle]
  · rw [step_import h1, host_call h1 host, h2, h3]
    simp only [List.take_succ_cons, List.take_zero, List.reverse_cons, List.reverse_nil, List.nil_append, nothing,
      settle, List.drop_succ_cons, List.drop_zero]

end Steps

/-! ## Runs -/

section Runs

variable {σ E Q F : Type} {R : F → Rules} {fns : Nat → Option F} {atomic : Instruction → Bool}
  {m n : Module} {env env' : HostEnv σ} {trace : Store σ → Array E}
  {terminal : Store σ → List Value → Behavior E Q ExhaustionWitness}
  {classify : Nat → Store σ → Behavior E Q ExhaustionWitness}

/-- States that match, with the functions that are active. -/
def Now (R : F → Rules) (fns : Nat → Option F) (m n : Module) (env env' : HostEnv σ) (step : Step σ E Q)
    (start : StructuredWasmState σ) (f₀ : F) (t : Nat) (a b : StructuredWasmState σ) : Prop :=
  atTime step start t = .inr a ∧ ∃ f fs, Active fns m step start f₀ t (f :: fs) ∧ Related R m n env env' f fs a b

theorem matched (L : Linked R fns atomic m n env env') {start : StructuredWasmState σ} {f₀ : F}
    (drops : DropsHold R fns m env (targetStepWithTerminal atomic trace terminal classify m env) start f₀) :
    Matched (targetStepWithTerminal atomic trace terminal classify m env)
      (targetStepWithTerminal atomic trace terminal classify n env') start (BehaviorMatch classify)
      (Now R fns m n env env' (targetStepWithTerminal atomic trace terminal classify m env) start f₀) where
  here := fun ⟨now, f, fs, _, rel⟩ => ⟨now, rel.store⟩
  next := by
    intro t a b h
    have one : ∀ {t a f fs},
        atTime (targetStepWithTerminal atomic trace terminal classify m env) start t = .inr a →
        Active fns m (targetStepWithTerminal atomic trace terminal classify m env) start f₀ t (f :: fs) →
        Related R m n env env' f fs a b →
        (∀ ls p q, a.control = .running ls p → b.control = .running ls q →
          ¬ ∃ i k p', p = .localGet i :: .call k :: p' ∧ (R f).drop i k ∧ Code (R f) p' q) →
        ∃ k u, atTime (targetStepWithTerminal atomic trace terminal classify m env) start (t + k) = .inr u ∧
          (∀ j, j ≤ k → ∃ v, atTime (targetStepWithTerminal atomic trace terminal classify m env) start (t + j) =
            .inr v ∧ v.store = b.store) ∧
          ((∃ c, targetStepWithTerminal atomic trace terminal classify m env (t + k) u = .inl c ∧
            ∀ n', ∃ d, targetStepWithTerminal atomic trace terminal classify n env' n' b = .inl d ∧
              BehaviorMatch classify d c) ∨
            ∃ u' b', targetStepWithTerminal atomic trace terminal classify m env (t + k) u = .inr u' ∧
              (∀ n', targetStepWithTerminal atomic trace terminal classify n env' n' b = .inr b') ∧
              Now R fns m n env env' (targetStepWithTerminal atomic trace terminal classify m env) start f₀
                (t + k + 1) u' b') := by
      intro t a f fs now active rel keep
      refine ⟨0, a, now, fun j hj => ?_, ?_⟩
      · obtain rfl : j = 0 := by omega
        exact ⟨a, now, rel.store.symm⟩
      · obtain stop | ⟨a', b', g, gs, h1, h2, h3, h4⟩ :=
          locked_state (trace := trace) (terminal := terminal) (classify := classify) (t := t) L rel keep
        · exact .inl stop
        · have now' : atTime (targetStepWithTerminal atomic trace terminal classify m env) start (t + 1) =
            .inr a' := by rw [atTime_succ, now]; exact h1
          exact .inr ⟨a', b', h1, h2, now', g, gs, .step active now now' h3, h4⟩
    obtain ⟨now, f, fs, active, rel⟩ := h
    obtain ⟨st, control, fr⟩ := a
    obtain ⟨st', control', gr⟩ := b
    obtain ⟨store, control, frames⟩ := rel
    dsimp only at store control frames
    subst store
    cases control with
    | @running ls p q code =>
      induction size : p.length using Nat.strongRecOn generalizing t p with
      | _ size ih =>
      subst size
      by_cases dropped : ∃ i k p', p = .localGet i :: .call k :: p' ∧ (R f).drop i k ∧ Code (R f) p' q
      · obtain ⟨i, k, p', rfl, d, code'⟩ := dropped
        obtain ⟨w, h, h1, h2, h3⟩ := drops now active rfl d
        obtain ⟨mid, s1, s2, s3, s4⟩ := drop_steps (trace := trace) (terminal := terminal) (classify := classify)
          (t := t) (fr := fr) (p := p') L d h1 h2 h3
        have at1 : atTime (targetStepWithTerminal atomic trace terminal classify m env) start (t + 1) =
          .inr mid := by rw [atTime_succ, now]; exact s3
        have at2 : atTime (targetStepWithTerminal atomic trace terminal classify m env) start (t + 1 + 1) =
          .inr ⟨st', .running ls p', fr⟩ := by rw [atTime_succ, at1]; exact s4 _
        obtain ⟨j, u, u1, u2, u3⟩ := ih p'.length (by simp only [List.length_cons]; omega) (t := t + 1 + 1) (p := p')
          (.step (.step active now at1 (.stay (by rw [s2]))) at1 at2 (.stay (by rw [s2]))) code' at2 rfl
        refine ⟨j + 2, u, ?_, fun j' hj => ?_, ?_⟩
        · rw [show t + (j + 2) = t + 1 + 1 + j by omega]; exact u1
        · match j', hj with
          | 0, _ => exact ⟨_, now, rfl⟩
          | 1, _ => exact ⟨_, at1, s1⟩
          | j' + 2, hj =>
            rw [show t + (j' + 2) = t + 1 + 1 + j' by omega]
            exact u2 j' (by omega)
        · rw [show t + (j + 2) = t + 1 + 1 + j by omega]; exact u3
      · refine one now active ⟨rfl, .running code, frames⟩ fun ls' p' q' e e' => ?_
        cases e
        cases e'
        exact dropped
    | breaking => exact one now active ⟨rfl, .breaking, frames⟩ fun _ _ _ e => by cases e
    | returning => exact one now active ⟨rfl, .returning, frames⟩ fun _ _ _ e => by cases e
    | halted => exact one now active ⟨rfl, .halted, frames⟩ fun _ _ _ e => by cases e

/-- The runs after the pass are the runs before it. `BehaviorMatch` is equality, or
two traps with the same store: the number of steps before a trap can differ. -/
theorem sim_runs (L : Linked R fns atomic m n env env') {st : Store σ} {ls : Locals} {p q : Program} {f₀ : F}
    (world : Store σ → Nat) (code : Code (R f₀) p q)
    (drops : DropsHold R fns m env (targetStepWithTerminal atomic trace terminal classify m env)
      ⟨st, .running ls p, []⟩ f₀) :
    (∀ b, TraceRuns (targetStepWithTerminal atomic trace terminal classify n env') (fun x => trace x.store)
        (fun x => world x.store) ⟨st, .running ls q, []⟩ b →
      ∃ c, TraceRuns (targetStepWithTerminal atomic trace terminal classify m env) (fun x => trace x.store)
        (fun x => world x.store) ⟨st, .running ls p, []⟩ c ∧ BehaviorMatch classify b c) ∧
    (∀ c, TraceRuns (targetStepWithTerminal atomic trace terminal classify m env) (fun x => trace x.store)
        (fun x => world x.store) ⟨st, .running ls p, []⟩ c →
      ∃ b, TraceRuns (targetStepWithTerminal atomic trace terminal classify n env') (fun x => trace x.store)
        (fun x => world x.store) ⟨st, .running ls q, []⟩ b ∧ BehaviorMatch classify b c) :=
  (matched L drops).runs (start' := ⟨st, .running ls q, []⟩)
    ⟨rfl, f₀, [], .start, rfl, .running code, .nil⟩ (BehaviorMatch.refl classify) trace world

end Runs

end FirTalos.DecrementPass
