import FirBlueprint.Targets.ScalarRouting.Step
import FirBlueprint.Targets.ScalarRouting.Structured

/-!
# Finite and infinite executions

The same simulation supplies each source prefix on a single infinite
target path and the final yield on a terminating run. The execution
witness keeps the selected source and target indices for each call.
-/

open Lean Lean.Compiler Fir.Wasm Fir.Wasm.Concrete Fir.LeanIR.Impure
open FirTalos (AdaptedModule)
open FirTalos.Concrete FirTalos.Correctness
open Fir.LeanIR (ImpureProgram)
namespace Fir.Scalar

variable {p : ImpureProgram} {sym : Fir.Wasm.Module}
  {target : AdaptedModule} {hosts : ResolvedHosts} {impl : ExternalImpl}
  {root : AbiKind} {w : RefinementWitness} {s : MachineState} {t : StructuredWasmState Host}

abbrev SourceRun (impl : ExternalImpl) := InfiniteTrajectory (sourceExecutionSystem impl).step
abbrev TargetRun (target : AdaptedModule) (hosts : ResolvedHosts) :=
  InfiniteTrajectory (StructuredWasmStep target.wasmModule hosts.env)

theorem sourceWindow {src : SourceRun impl} (i n : Nat) :
    ExecSteps impl n (src.state i) (src.state (i+n)) := by
  induction n generalizing i with
  | zero => exact .refl _
  | succ n ih =>
    rw [show i+(n+1) = i+1+n by omega]
    exact .step (src.step_next i) (ih (i+1))

/-- The same runtime, store, refinement witness and root ABI govern every
cut. The cut function k may repeat a target index during a silent step.
Each segment records evidence for exactly the chosen successor. -/
structure Tracks (p : ImpureProgram) (sym : Fir.Wasm.Module)
    (target : AdaptedModule) (hosts : ResolvedHosts) (impl : ExternalImpl) (root : AbiKind)
    (w : RefinementWitness) (src : SourceRun impl) (dst : TargetRun target hosts)
    (k : Nat → Nat) : Prop where
  /-- Every declaration body satisfies the scalar restrictions. -/
  fragment : Fragment p
  /-- The initial states are matched before any target step. -/
  zero : k 0 = 0
  /-- Later source states cannot select earlier target positions. -/
  mono : ∀ i j, i ≤ j → k i ≤ k j
  /-- Some cut lies strictly beyond any given target position. -/
  cofinal : ∀ n, ∃ i, n < k i
  /-- Each cut relates the two states using the original runtime and store. -/
  link : ∀ i, LinkedAt p sym target hosts impl root w (src.state 0).runtime
    (dst.state 0).store (src.state i) (dst.state (k i))
  /-- A source step with an empty target segment strictly decreases the control rank. -/
  stutter : ∀ i, k (i+1) = k i →
    compilerStructuredControlRank (src.state (i+1)) < compilerStructuredControlRank (src.state i)
  /-- Each staged invocation enters its callee in one step on this path. -/
  segment : ∀ i, OnEntry p sym target hosts impl root w (src.state i) (src.state (i+1))
    (dst.state (k i)) (k (i+1) - k i) (dst.state (k (i+1)))

/-- At every cut the original refinement relates the world and trace. -/
theorem Tracks.observes {src dst k}
    (run : Tracks p sym target hosts impl root w src dst k) (i : Nat) :
    ConcretePrefixObservationRel (sourcePrefixObservation (src.state i))
      (concretePrefixObservation (dst.state (k i)).store) :=
  (run.link i).observes

theorem Tracks.enter {src dst k i name xs}
    (run : Tracks p sym target hosts impl root w src dst k)
    (staged : (src.state i).control = .invokeName name xs) :
    k (i+1) = k i + 1 ∧
    Nonempty (CallEntry p sym target hosts impl root w name xs (src.state i) (src.state (i+1))
      (dst.state (k i)) (dst.state (k (i+1)))) := by
  obtain ⟨one, hit⟩ := run.segment i name xs staged
  exact ⟨by omega, hit⟩

theorem tracks (fragment : Fragment p) (active : Active p s)
    (rel : ConcreteStructuredRootedPreciseCodeGlobalOutcomeAt p sym target hosts impl root w s t)
    (src : SourceRun impl) (start : src.state 0 = s) :
    ∃ dst : TargetRun target hosts, dst.state 0 = t ∧
      ∃ k, Tracks p sym target hosts impl root w src dst k := by
  subst s
  let sim := simulation fragment sym target hosts impl root w (src.state 0).runtime t.store
  have init : sim.relation (src.state 0) t := ⟨active, rel, rfl, rfl⟩
  obtain ⟨dst, first, k, zero, mono, large, strict, cuts⟩ := sim.toGeneric.matchInfiniteWith src init
    (fun i => OnEntry p sym target hosts impl root w (src.state i) (src.state (i+1)))
    (fun i _ link => LinkedAt.advance link fragment (src.step_next i))
  refine ⟨dst, first, k, fragment, zero, mono, large, ?_, strict, fun i => (cuts i).2.2⟩
  rw [first]
  exact fun i => (cuts i).1

/-- The returned word appears at the top of the same physical stack at
the structured halt and as the result in the executable interpreter.
Unwinding removes the function's other operands, retaining the caller tail.
A closed run ends with its initial store. An effectful run supplies the final store. -/
def Finished (target : AdaptedModule) (hosts : ResolvedHosts)
    (index : Nat) (start : StructuredWasmState Host) (store : _root_.Wasm.Store Host)
    (inputs : List _root_.Wasm.Value) (rt : RuntimeState) (v : Value) (kind : AbiKind)
    (tail : List _root_.Wasm.Value) (finalStore : _root_.Wasm.Store Host := store) : Prop :=
  ∃ raw,
    (∃ rest, FiniteReaches (StructuredWasmStep target.wasmModule hosts.env)
      start ⟨finalStore, .halted (raw :: rest), []⟩) ∧
    RefinedReturnPost rt v kind tail finalStore (raw :: tail) ∧
    ∃ limit, ∀ gas ≥ limit,
      _root_.Wasm.run gas target.wasmModule index store inputs hosts.env =
        .Success (raw :: tail) finalStore

theorem Finished.after {index st inputs rt v tail} {n}
    (success : Finished target hosts index t st inputs rt v root tail)
    {later} (steps : FinitePath (StructuredWasmStep target.wasmModule hosts.env) n t later) :
    Finished target hosts index later st inputs rt v root tail := by
  obtain ⟨word, ⟨rest, path⟩, post, answer⟩ := success
  exact ⟨word, ⟨rest, steps.toHalt path⟩, post, answer⟩

/-- Read back a validated final yield on the chosen target path.
Only the closed caller needs to prove that the final store is unchanged. -/
theorem finishAt {index : Nat} {fn : _root_.Wasm.Function} {n}
    {store : _root_.Wasm.Store Host} {parameters tail : List _root_.Wasm.Value}
    {v : Value}
    (adapted : FirTalos.adapt sym = .ok target)
    (internal : target.wasmModule.imports[index]? = none)
    (selected : target.wasmModule.funcs[index - target.wasmModule.imports.length]? = some fn)
    (results : fn.results.length = 1) (arity : parameters.length = fn.numParams)
    (path : FinitePath (StructuredWasmStep target.wasmModule hosts.env) n
      (StructuredWasmState.functionEntry fn store (parameters ++ tail)) t)
    (paired : ConcreteStructuredRootedPreciseCodeGlobalOutcomeAt p sym target hosts impl root w s t)
    (control : s.control = .yielded v) (empty : s.frames = []) :
    Finished target hosts index (StructuredWasmState.functionEntry fn store (parameters ++ tail))
      store (parameters ++ tail) s.runtime v root tail t.store := by
  obtain ⟨_, _, last, locals, raw, _, _, yielded, frames⟩ :=
    paired.terminalYield_of_control control empty
  obtain ⟨_, unwind⟩ := yielded.finitePath_halted frames empty
  have total := path.trans unwind
  rw [yielded.targetStoreEq]
  refine ⟨raw, ⟨locals.values, _, total⟩, yielded.refinedReturnPost tail, ?_⟩
  obtain ⟨bound, runs⟩ := StructuredWasmStep.finitePath_run_of_adapt adapted internal selected total
  have keep : (parameters ++ tail).drop fn.numParams = tail := by rw [← arity]; simp
  refine ⟨bound, fun gas enough => ?_⟩
  simpa only [results, List.take_succ_cons, List.take_zero,
    List.cons_append, List.nil_append, keep] using runs gas enough

/-- The same step law in the terminating case. The final yield includes
all remaining labels and the actual saved operand tail. -/
theorem finish (fragment : Fragment p)
    {ctx : Fir.Wasm.Context} {code : LCNF.Code .impure} {fn : Fir.Wasm.Function}
    (spec : ConcreteSupportedFunction p ctx code sym fn target hosts)
    {store : _root_.Wasm.Store Host} {parameters tail : List _root_.Wasm.Value}
    {obs : Observation} {v : Value}
    (arity : parameters.length = spec.targetFunction.numParams)
    (active : Active p s)
    (rel : ConcreteStructuredRootedPreciseCodeGlobalOutcomeAt p sym target hosts impl
      spec.sourceResultKind w s
      (StructuredWasmState.functionEntry spec.targetFunction store (parameters ++ tail)))
    (evaluation : ExecEvaluates impl s obs) (returned : obs.outcome = .returned v) :
    obs = ReturnedObservation s.runtime v ∧
      Finished target hosts spec.targetFunctionIndex
        (StructuredWasmState.functionEntry spec.targetFunction store (parameters ++ tail)) store
        (parameters ++ tail) s.runtime v spec.sourceResultKind tail := by
  obtain ⟨count, final, path, done⟩ := evaluation
  let sim := simulation fragment sym target hosts impl spec.sourceResultKind w s.runtime store
  obtain ⟨_, _, targetPath, linked, _⟩ :=
    sim.execSteps (targetBefore := StructuredWasmState.functionEntry spec.targetFunction
      store (parameters ++ tail)) ⟨active, rel, rfl, rfl⟩ path
  obtain ⟨control, empty, same⟩ := sourceExecReturned_terminal done returned
  have result := finishAt spec.adapted spec.notImport spec.targetFunctionFound
    spec.singleResult arity targetPath linked.paired control empty
  rw [linked.store, linked.runtime] at result
  refine ⟨?_, result⟩
  rw [← linked.runtime]
  simpa only [observe, ReturnedObservation] using same

end Fir.Scalar
