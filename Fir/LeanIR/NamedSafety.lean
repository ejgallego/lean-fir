import Fir.LeanIR.Safety

/-!
A first source language for positive-arity named calls. A call contract
relates arguments to a value predicate and an upper bound on transitions
through the callee, including entry but excluding the caller's resumption.
These are source steps, not bytes, Wasm gas or a stack-space estimate.

The rules inspect syntax, local bindings and tags. They do not evaluate the
machine or take its success as a premise. They permit construction of objects
but no heap reads, mutation, release or reuse. Object identity is opaque.
-/

namespace Fir.LeanIR.Impure.NamedSafety

open Lean Lean.Compiler

/-- One contract can describe several functions, including their internal calls. -/
abbrev Calls := Name → Array Value → (Value → Prop) → Nat → Prop

/-- A block checks the continuation for *every* possible callee result.
Selection of a branch needs coverage for the actual discriminant. -/
inductive Block (calls : Calls) (post : Value → Prop) :
    Env → LCNF.Code .impure → Nat → Prop where
  /-- Reading the return operand takes one step to a yield. -/
  | ret {env id v} (read : lookup env id = some v) (ok : post v) :
      Block calls post env (.return id) 1
  /-- Cover the actual byte by an explicit arm or a default. -/
  | branch {env} {cs : LCNF.Cases .impure} {tag : UInt8} {body k}
      (read : lookup env cs.discr = some (.scalar (.uint8 tag)))
      (covered : chooseAlt tag.toNat cs.alts.toList = some body)
      (arm : Block calls post env body k) :
      Block calls post env (.cases cs) (k + 1)
  /-- Besides both block costs, pay one step to save the binding and one to resume it. -/
  | call {env} {d : LCNF.LetDecl .impure} {name args vs retPost cost tail k}
      (site : d.value = .fap name args)
      (read : evalArgs env args = .ok vs)
      (use : calls name vs retPost cost)
      (resume : ∀ v, retPost v → Block calls post (bind env d.fvarId v) tail k) :
      Block calls post env (.let d tail) (cost + k + 2)
  /-- The continuation cannot depend on a particular allocation address. -/
  | box64 {env} {d : LCNF.LetDecl .impure} {id x tail k}
      (site : d.value = .box LCNF.ImpureType.uint64 id)
      (read : lookup env id = some (.scalar (.uint64 x)))
      (rest : ∀ ref, Block calls post (bind env d.fvarId (.object ref)) tail k) :
      Block calls post env (.let d tail) (k + 1)
  /-- Arity suffices for construction. No projection or ownership claim follows. -/
  | ctor {env} {d : LCNF.LetDecl .impure} {info args vs tail k}
      (site : d.value = .ctor info args)
      (read : evalArgs env args = .ok vs)
      (arity : vs.size = info.size)
      (rest : ∀ ref, Block calls post (bind env d.fvarId (.object ref)) tail k) :
      Block calls post env (.let d tail) (k + 1)

/-- Validate every claimed call against the declaration actually found.
A recursive call must fit strictly inside its caller's bound. The bound
and postcondition may depend on the inputs. -/
def Valid (p : ImpureProgram) (calls : Calls) : Prop :=
  ∀ ⦃name args post n⦄, calls name args post n →
    ∃ d body env k, p.findDecl? name = some d ∧ d.value = .code body ∧
      0 < args.size ∧ args.size = d.params.size ∧ bindParams d.params args = .ok env ∧
      k < n ∧ Block calls post env body k

variable {p : ImpureProgram} {calls : Calls} {post : Value → Prop}

private inductive Frames (calls : Calls) (post : Value → Prop) :
    (Value → Prop) → List Frame → Nat → Prop where
  | nil : Frames calls post post [] 0
  | bind {env id tail joins here outer k fs m}
      (resume : ∀ v, here v → Block calls outer (Impure.bind env id v) tail k)
      (rest : Frames calls post outer fs m) :
      Frames calls post here (.bind id tail env joins :: fs) (k + m + 1)

private inductive Active (calls : Calls) (here : Value → Prop) :
    Env → Control → Nat → Prop where
  | entry {env name args n} (use : calls name args here n) :
      Active calls here env (.invokeName name args) n
  | body {env code k} (checked : Block calls here env code k) :
      Active calls here env (.code code) k
  | result {env v} (ok : here v) : Active calls here env (.yielded v) 0

private def State (p : ImpureProgram) (calls : Calls) (post : Value → Prop)
    (n : Nat) (s : MachineState) : Prop :=
  s.program = p ∧ ∃ here k m, Active calls here s.env s.control k ∧
    Frames calls post here s.frames m ∧ n = k + m

/-- No external operation is in the domain of this fragment. -/
def closed : ExternalSpec := fun _ _ _ => False

private theorem byteTag (x : UInt8) :
    (ScalarValue.uint8 x).toUInt64.toNat = x.toNat := by
  change (UInt64.ofNat x.toNat).toNat = _
  have : x.toNat < 256 := x.toNat_lt
  rw [UInt64.toNat_ofNat', Nat.mod_eq_of_lt (by omega)]

private theorem constructorObject (rt : RuntimeState) {info : LCNF.CtorInfo}
    {vs : Array Value} (arity : vs.size = info.size) :
    ∃ rt' ref, allocCtor rt info vs = .ok (rt', .object ref) := by
  simp [allocCtor, arity, Pure.pure, Except.pure]
  split <;> exact ⟨_, _, rfl⟩

private theorem decrease (valid : Valid p calls) (n : Nat) (s : MachineState)
    (ok : State p calls post n s) :
    Safety.Advances closed post (fun t => ∃ j < n, State p calls post j t) s := by
  obtain ⟨prog, ctrl, env, joins, fs, rt⟩ := s
  obtain ⟨rfl, here, k, m, active, frames, rfl⟩ := ok
  cases active with
  | entry use =>
    obtain ⟨d, body, env', j, found, defn, pos, arity, bound, lt, block⟩ := valid use
    apply Safety.Advances.internal
    · simp [coreStep, invokeDecl, found, defn, ← arity, Array.isEmpty,
        Nat.ne_of_gt pos, bound]
      rfl
    exact ⟨j + m, by omega, rfl, here, j, m, .body block, frames, rfl⟩
  | result hv =>
    cases frames with
    | nil => exact .returned rfl rfl hv
    | bind resume rest =>
      apply Safety.Advances.internal
      · simp only [coreStep]
        rfl
      refine ⟨_ + _, ?_, rfl, _, _, _, .body (resume _ hv), rest, rfl⟩
      omega
  | body checked =>
    cases checked with
    | ret read hv =>
      apply Safety.Advances.internal
      · simp only [coreStep, lookupValue, read]
        rfl
      exact ⟨0 + m, by omega, rfl, here, 0, m, .result hv, frames, rfl⟩
    | branch read covered arm =>
      apply Safety.Advances.internal
      · simp only [coreStep, lookupValue, read, getTag,
          byteTag, covered]
        rfl
      refine ⟨_ + m, ?_, rfl, here, _, m, .body arm, frames, rfl⟩
      omega
    | call site read use resume =>
      apply Safety.Advances.internal
      · simp only [coreStep, evalLetValue, site, read,
          Except.bind, Bind.bind, Pure.pure, Except.pure, pushBindFrame]
        rfl
      refine ⟨_ + _, ?_, rfl, _, _, _, .entry use, .bind resume frames, rfl⟩
      omega
    | box64 site read rest =>
      apply Safety.Advances.internal
      · simp only [coreStep, evalLetValue, site, lookupValue, read,
          Except.bind, Bind.bind, Pure.pure, Except.pure]
        rfl
      refine ⟨_ + m, ?_, rfl, here, _, m, .body (rest _), frames, rfl⟩
      omega
    | ctor site read arity rest =>
      obtain ⟨_, _, allocated⟩ := constructorObject rt arity
      apply Safety.Advances.internal
      · simp only [coreStep, evalLetValue, site, read,
          Except.bind, Bind.bind, Pure.pure, Except.pure, allocated]
        rfl
      refine ⟨_ + m, ?_, rfl, here, _, m, .body (rest _), frames, rfl⟩
      omega

variable {entry : Name} {args : Array Value} {n : Nat}

private theorem initial (call : calls entry args post n) (rt : RuntimeState) :
    State p calls post n (initialState p entry args rt) :=
  ⟨rfl, post, n, 0, .entry call, .nil, rfl⟩

theorem serves_closed (impl : ExternalImpl) : impl.Serves closed := by
  rintro _ _ ⟨_, h⟩
  exact False.elim h

/-- All prefixes are safe, including ones shorter than the bound. -/
theorem Valid.safe (valid : Valid p calls) (call : calls entry args post n)
    (rt : RuntimeState := {}) : Safety.Safe closed post (initialState p entry args rt) := by
  apply Safety.invariant (I := fun s => ∃ k, State p calls post k s) _ ⟨_, initial call rt⟩
  rintro s ⟨k, h⟩
  have step := decrease valid k s h
  refine ⟨step.progress, ?_⟩
  intro t transition
  obtain ⟨j, _, ok⟩ := step.preserve t transition
  exact ⟨j, ok⟩

/-- The source run is a conclusion, for any implementation of externals
and even with pre-existing globals. Positive arity bypasses the cache. -/
theorem Valid.returns (valid : Valid p calls) (call : calls entry args post n)
    (impl : ExternalImpl) {fuel : Nat} (room : n < fuel) (rt : RuntimeState := {}) :
    ∃ t v, runProgram fuel impl p entry args rt = .done (observe t (.returned v)) ∧ post v :=
  Safety.bounded (decrease valid) (initial call rt)
    (serves_closed impl) room

end Fir.LeanIR.Impure.NamedSafety
