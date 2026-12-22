import FirBlueprint.Targets.ScalarRouting.Forward
import Fir.LeanIR.NamedProgress
import FirBlueprint.Targets.SourceFuel

/-!
# Behavior under source safety

Separate the two consequences of the forward simulation. A finite
answer is stable across all larger budgets. A diverging source yields
one execution of the generated function, with unbounded call depth.
The source safety premise is discharged for covered inputs by typing.
-/

open Lean Fir.Wasm Fir.Wasm.Concrete Fir.LeanIR.Impure
open FirTalos.Concrete FirTalos.Correctness
open FirBlueprint.Targets.UnifiedFragment
open FirBlueprint.Targets.SourceFuel
open Fir.LeanIR (ImpureProgram)

namespace Fir.Scalar

variable {p : ImpureProgram} {e : Name} {c : UnifiedCompilation}
    {st : _root_.Wasm.Store Host} {index : Nat} {fn : _root_.Wasm.Function}
    {abi : AbiKind} {args : Array Value} {inputs : List _root_.Wasm.Value} {post : Value → Prop}

/-- The single sequence is pinned to every executable prefix. -/
theorem forever_of_no_result {init : MachineState}
    (more : ¬ ∃ n o, Fir.LeanIR.Impure.run n rejectExternals init = .done o) :
    ∃ run : SourceRun rejectExternals, run.state 0 = init ∧
      ∀ n, Fir.LeanIR.Impure.run n rejectExternals init = .outOfFuel (run.state n) := by
  have all : ∀ n, ∃ t, Fir.LeanIR.Impure.run n rejectExternals init = .outOfFuel t := by
    intro n
    cases eq : Fir.LeanIR.Impure.run n rejectExternals init with
    | done o => exact False.elim (more ⟨n, o, eq⟩)
    | outOfFuel t => exact ⟨t, rfl⟩
  let states := fun i => Classical.choose (all i)
  have h : ∀ i, Fir.LeanIR.Impure.run i rejectExternals init = .outOfFuel (states i) :=
    fun i => Classical.choose_spec (all i)
  have next : ∀ i, executeStep rejectExternals (states i) = .next (states (i+1)) := by
    intro i
    have eq := h (i+1)
    rw [run_after_steps (exhausted_iff.mp (h i)) 1, Fir.LeanIR.Impure.run] at eq
    cases step : executeStep rejectExternals (states i) <;> rw [step] at eq
    · exact congrArg ExecResult.next (RunResult.outOfFuel.inj eq)
    · contradiction
  exact ⟨⟨states, next⟩, RunResult.outOfFuel.inj (h 0).symm, h⟩

/-- All observations, stack-depth witnesses and recursive entries refer
to these two specific paths. Interpreter budgets are unrelated. -/
structure Loop (p : ImpureProgram) (e : Name) (c : UnifiedCompilation)
    (st : _root_.Wasm.Store Host) (index : Nat) (fn : _root_.Wasm.Function)
    (abi : AbiKind) (args : Array Value) (inputs : List _root_.Wasm.Value)
    (src : SourceRun rejectExternals) (dst : TargetRun c.target c.hosts) : Prop where
  /-- The source starts with the named request and a fresh runtime. -/
  initial : src.state 0 = initialState p e args {}
  /-- Every fuel budget reaches the corresponding state on this source path. -/
  source : ∀ n, runProgram n rejectExternals p e args = .outOfFuel (src.state n)
  /-- The target starts at the compiled function with the given operand stack. -/
  entry : dst.state 0 = StructuredWasmState.functionEntry fn st inputs
  /-- After source entry, the same cuts witness simulation and a chain of pending calls. -/
  matched : Matched p c abi src dst
  /-- The Talos interpreter exhausts every gas budget for this invocation. -/
  exhausted : ∀ gas, _root_.Wasm.run gas c.target.wasmModule index st inputs c.hosts.env = .OutOfFuel
  /-- No finite structured execution from this entry reaches a halted state with an empty stack. -/
  noHalt : ∀ n store results, ¬ FinitePath (StructuredWasmStep c.target.wasmModule c.hosts.env)
    n (dst.state 0) ⟨store, .halted results, []⟩

/-- In this lowering a diverging invocation eventually exceeds each
fixed stack bound. Determinism extends the statement from the constructed
trajectory to any reachable state at that target step count. -/
theorem Loop.stack_growth {src dst}
    (loop : Loop p e c st index fn abi args inputs src dst) (limit : Nat) :
    ∃ start, ∀ n ≥ start, ∀ t,
      FinitePath (StructuredWasmStep c.target.wasmModule c.hosts.env) n
        (StructuredWasmState.functionEntry fn st inputs) t → limit < depth t.frames := by
  obtain ⟨k, _, spine⟩ := loop.matched
  obtain ⟨start, large⟩ := spine.unbounded limit
  refine ⟨start, ?_⟩
  intro n le t path
  rw [← loop.entry] at path
  rw [← (dst.finitePath_prefix n).structured_eq path]
  exact large n le

def MatchedLoop (p : ImpureProgram) (e : Name) (c : UnifiedCompilation)
    (st : _root_.Wasm.Store Host) (index : Nat) (fn : _root_.Wasm.Function)
    (abi : AbiKind) (args : Array Value) (inputs : List _root_.Wasm.Value) : Prop :=
  ∃ src dst, Loop p e c st index fn abi args inputs src dst

def Behavior (p : ImpureProgram) (e : Name) (c : UnifiedCompilation)
    (st : _root_.Wasm.Store Host) (index : Nat) (fn : _root_.Wasm.Function)
    (abi : AbiKind) (args : Array Value) (inputs : List _root_.Wasm.Value)
    (post : Value → Prop) : Prop :=
    (∃ fuel v, runProgram fuel rejectExternals p e args = .done (ReturnedObservation {} v) ∧
      post v ∧ Finished c.target c.hosts index
        (StructuredWasmState.functionEntry fn st inputs) st inputs {} v abi []) ∨
    MatchedLoop p e c st index fn abi args inputs

variable (forward : Preserves p e c st index fn abi args inputs)
include forward

theorem Preserves.diverges
    (never : ¬ ∃ fuel obs, runProgram fuel rejectExternals p e args = .done obs) :
    MatchedLoop p e c st index fn abi args inputs := by
  obtain ⟨src, start, more⟩ := forever_of_no_result never
  obtain ⟨dst, entry, matchRun, exhausted⟩ := forward.infinite src start
  exact ⟨src, dst, start, more, entry, matchRun, exhausted, fun _ _ _ => dst.structured_no_halt⟩

/-- No budget is fixed. A safe invocation returns with related results, or
both runners exhaust every budget and follow one matched infinite execution. -/
theorem Preserves.behavior
    (safe : Safety.Safe NamedSafety.closed post (initialState p e args {})) :
    Behavior p e c st index fn abi args inputs post := by
  by_cases done : ∃ n obs, runProgram n rejectExternals p e args = .done obs
  · obtain ⟨n, o, eq⟩ := done
    have success := safe.run (NamedSafety.serves_closed rejectExternals) n
    unfold runProgram at eq
    rw [eq] at success
    obtain ⟨v, returned, ok⟩ := success
    obtain ⟨rfl, runs⟩ := forward.finite eq returned
    exact .inl ⟨n, v, eq, ok, runs⟩
  · exact .inr (forward.diverges done)

omit forward in
theorem Finished.atGas {target hosts v origin}
    (hit : Finished target hosts index origin st inputs {} v abi [])
    (gas : Nat) (responded : _root_.Wasm.run gas target.wasmModule index st inputs hosts.env ≠
      .OutOfFuel) :
    ∃ raw, _root_.Wasm.run gas target.wasmModule index st inputs hosts.env = .Success [raw] st ∧
      RefinedReturnPost {} v abi [] st [raw] := by
  obtain ⟨raw, _, rel, limit, reply⟩ := hit
  have run := reply (max limit gas) (Nat.le_max_left _ _)
  rw [_root_.Wasm.run_fuel_mono (Nat.le_max_right _ _) responded] at run
  exact ⟨raw, run, rel⟩

omit forward in
/-- Any non-timeout result, even with very little gas, must be a success
with the original store, and must reflect an actual source return. -/
theorem Behavior.reflects
    (certified : Behavior p e c st index fn abi args inputs post)
    (gas : Nat) (done : _root_.Wasm.run gas c.target.wasmModule index st inputs c.hosts.env ≠
      .OutOfFuel) :
    ∃ fuel v raw,
      runProgram fuel rejectExternals p e args = .done (ReturnedObservation {} v) ∧ post v ∧
      _root_.Wasm.run gas c.target.wasmModule index st inputs c.hosts.env = .Success [raw] st ∧
      RefinedReturnPost {} v abi [] st [raw] := by
  rcases certified with ⟨n, v, returned, ok, hit⟩ |
    ⟨_, _, loop⟩
  · obtain ⟨raw, eq, rel⟩ := hit.atGas gas done
    exact ⟨n, v, raw, returned, ok, eq, rel⟩
  · exact False.elim (done (loop.exhausted gas))

omit forward in
/-- No reachable structured state after a certified invocation is stuck.
If it halts, it agrees with the source and the executable runner. -/
theorem Behavior.progress
    (safe : Behavior p e c st index fn abi args inputs post)
    {n now} (visited : FinitePath (StructuredWasmStep c.target.wasmModule c.hosts.env) n
      (StructuredWasmState.functionEntry fn st inputs) now) :
    (∃ next, StructuredWasmStep c.target.wasmModule c.hosts.env now next) ∨
    ∃ fuel v raw rest, now = ⟨st, .halted (raw :: rest), []⟩ ∧
      runProgram fuel rejectExternals p e args = .done (ReturnedObservation {} v) ∧
      post v ∧ RefinedReturnPost {} v abi [] st [raw] ∧
      ∃ limit, ∀ gas ≥ limit, _root_.Wasm.run gas c.target.wasmModule index st inputs c.hosts.env =
        .Success [raw] st := by
  rcases safe with ⟨fuel, v, src, ok, hit⟩ | ⟨_, dst, loop⟩
  · obtain ⟨word, ⟨rest, _, suffix⟩, related, answer⟩ := hit.after visited
    cases suffix with
    | refl => exact .inr ⟨fuel, v, word, rest, rfl, src, ok, related, answer⟩
    | cons head _ => exact .inl ⟨_, head⟩
  · rw [← loop.entry] at visited
    rw [← (dst.finitePath_prefix n).structured_eq visited]
    exact .inl ⟨_, dst.step_next n⟩

end Fir.Scalar
