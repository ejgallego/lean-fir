import FirBlueprint.Targets.NamedTerminal
import FirBlueprint.Targets.NamedStack
import FirBlueprint.Targets.ExternalReplay

/-! Shared named-execution transport from a concrete terminating trace.
A single body or entry derivation determines the terminal runtime, least
source fuel, and caller-suffix export refinement, including any store
predicate such as an exact heap-cursor charge. -/

open Lean Lean.Compiler Fir.Wasm Fir.Wasm.Concrete Fir.LeanIR.Impure
open FirTalos.Concrete FirTalos.Correctness

namespace FirBlueprint.Targets

/-- Inclusion preserves each intermediate state, including the final runtime. -/
theorem ExternalReplay.Included.steps {small large : ExternalImpl}
    (incl : ExternalReplay.Included small large) {n : Nat} {s t : MachineState}
    (path : ExecSteps small n s t) : ExecSteps large n s t := by
  induction path with
  | refl => exact .refl _
  | step step _ ih => exact .step (incl.advance step) ih

/-- Every external implementation is included in itself. -/
theorem ExternalReplay.Included.refl (impl : ExternalImpl) :
    ExternalReplay.Included impl impl :=
  fun _ _ _ ok => ok

end FirBlueprint.Targets

namespace FirBlueprint.Targets.UnifiedFragment.ReuseClosureExtension.NamedEntry

/-- Given a concrete terminating named execution and an empty-suffix export
proof at that terminal runtime, derive the unframed yield, exact fuel
threshold, and arbitrary caller-suffix export while preserving any additional
store predicate `extra`. -/
theorem namedReturn_of_entryTrace
    {program : Fir.LeanIR.ImpureProgram} {name : Name} {args : Array Value}
    {rt : RuntimeState} {impl : ExternalImpl} {n : Nat} {src : MachineState}
    {obs : Observation} {v : Value}
    {env : Wasm.HostEnv Host} {m : Wasm.Module} {label : String}
    {idx : Nat} {fn : Wasm.Function} {initial : Wasm.Store Host}
    {parameters : List Wasm.Value} {kind : AbiKind}
    {extra : Wasm.Store Host → Prop}
    (steps : ExecSteps impl (n + 1) (initialState program name args rt) src)
    (done : executeStep impl src = .done obs)
    (returned : obs.outcome = .returned v)
    (exported : m.findExport label = some idx)
    (internal : m.imports[idx]? = none)
    (found : m.funcs[idx - m.imports.length]? = some fn)
    (arity : parameters.length = fn.numParams)
    (targetRun : ConcreteExportTerminatesWith env m label initial parameters
      (fun last vs => RefinedReturnPost src.runtime v kind [] last vs ∧ extra last)) :
    src.control = .yielded v ∧ src.frames = [] ∧
      obs = ReturnedObservation src.runtime v ∧
      (∀ fuel actual, runProgram fuel impl program name args rt = .done actual ↔
        n + 2 ≤ fuel ∧ actual = obs) ∧
      ∀ tail, ConcreteExportTerminatesWith env m label initial (parameters ++ tail)
        (fun last vs => RefinedReturnPost src.runtime v kind tail last vs ∧ extra last) := by
  obtain ⟨control, empty, obsEq⟩ := executeStep_done_returned done returned
  refine ⟨control, empty, obsEq,
    fun fuel actual => SourceFuel.result_iff (fuel := fuel) (actual := actual) steps done,
    fun tail => export_append_callerTail exported internal found arity targetRun tail
      (fun _ _ post => ⟨refinedReturnPost_append_tail post.1 tail, post.2⟩)⟩

/-- Plain `RefinedReturnPost` specialization of `namedReturn_of_entryTrace`
when no extra store predicate is tracked. -/
theorem namedReturn_of_entryTrace_plain
    {program : Fir.LeanIR.ImpureProgram} {name : Name} {args : Array Value}
    {rt : RuntimeState} {impl : ExternalImpl} {n : Nat} {src : MachineState}
    {obs : Observation} {v : Value}
    {env : Wasm.HostEnv Host} {m : Wasm.Module} {label : String}
    {idx : Nat} {fn : Wasm.Function} {initial : Wasm.Store Host}
    {parameters : List Wasm.Value} {kind : AbiKind}
    (steps : ExecSteps impl (n + 1) (initialState program name args rt) src)
    (done : executeStep impl src = .done obs)
    (returned : obs.outcome = .returned v)
    (exported : m.findExport label = some idx)
    (internal : m.imports[idx]? = none)
    (found : m.funcs[idx - m.imports.length]? = some fn)
    (arity : parameters.length = fn.numParams)
    (targetRun : ConcreteExportTerminatesWith env m label initial parameters
      (RefinedReturnPost src.runtime v kind [])) :
    src.control = .yielded v ∧ src.frames = [] ∧
      obs = ReturnedObservation src.runtime v ∧
      (∀ fuel actual, runProgram fuel impl program name args rt = .done actual ↔
        n + 2 ≤ fuel ∧ actual = obs) ∧
      ∀ tail, ConcreteExportTerminatesWith env m label initial (parameters ++ tail)
        (RefinedReturnPost src.runtime v kind tail) := by
  obtain ⟨control, empty, obsEq, runs, suffixes⟩ :=
    namedReturn_of_entryTrace (extra := fun _ => True) steps done returned
      exported internal found arity
      (by
        obtain ⟨i, lookup, bound, run⟩ := targetRun
        exact ⟨i, lookup, bound, fun f hf => by
          obtain ⟨vs, last, ok, post⟩ := run f hf
          exact ⟨vs, last, ok, post, trivial⟩⟩)
  refine ⟨control, empty, obsEq, runs, fun tail => ?_⟩
  obtain ⟨i, lookup, bound, run⟩ := suffixes tail
  exact ⟨i, lookup, bound, fun f hf => by
    obtain ⟨vs, last, ok, post, _⟩ := run f hf
    exact ⟨vs, last, ok, post⟩⟩

/-- Lift a single concrete returning body trace across an entry transition and
an external-handler inclusion, recovering the full terminal state, exact named
fuel threshold, and arbitrary caller-suffix export with store predicate `extra`. -/
theorem namedReturn_of_bodyTrace
    {program : Fir.LeanIR.ImpureProgram} {name : Name} {args : Array Value}
    {rt : RuntimeState} {small large : ExternalImpl} {n : Nat}
    {bodyState src : MachineState} {obs : Observation} {v : Value}
    {env : Wasm.HostEnv Host} {m : Wasm.Module} {label : String}
    {idx : Nat} {fn : Wasm.Function} {initial : Wasm.Store Host}
    {parameters : List Wasm.Value} {kind : AbiKind}
    {extra : Wasm.Store Host → Prop}
    (start : executeStep large (initialState program name args rt) = .next bodyState)
    (incl : FirBlueprint.Targets.ExternalReplay.Included small large)
    (trace : ExecSteps small n bodyState src)
    (done : executeStep small src = .done obs)
    (returned : obs.outcome = .returned v)
    (exported : m.findExport label = some idx)
    (internal : m.imports[idx]? = none)
    (found : m.funcs[idx - m.imports.length]? = some fn)
    (arity : parameters.length = fn.numParams)
    (targetRun : ConcreteExportTerminatesWith env m label initial parameters
      (fun last vs => RefinedReturnPost src.runtime v kind [] last vs ∧ extra last)) :
    ExecSteps large n bodyState src ∧
      ExecSteps large (n + 1) (initialState program name args rt) src ∧
      executeStep large src = .done obs ∧
      src.control = .yielded v ∧ src.frames = [] ∧
      obs = ReturnedObservation src.runtime v ∧
      (∀ fuel actual, runProgram fuel large program name args rt = .done actual ↔
        n + 2 ≤ fuel ∧ actual = obs) ∧
      ∀ tail, ConcreteExportTerminatesWith env m label initial (parameters ++ tail)
        (fun last vs => RefinedReturnPost src.runtime v kind tail last vs ∧ extra last) := by
  have replayed : ExecSteps large n bodyState src := incl.steps trace
  have full : ExecSteps large (n + 1) (initialState program name args rt) src :=
    .step start replayed
  have terminal : executeStep large src = .done obs :=
    FirBlueprint.Targets.ExternalReplay.terminal (large := large) done returned
  obtain ⟨control, empty, obsEq, runs, suffixes⟩ :=
    namedReturn_of_entryTrace full terminal returned exported internal found arity targetRun
  exact ⟨replayed, full, terminal, control, empty, obsEq, runs, suffixes⟩

/-- Specialization of `namedReturn_of_bodyTrace` to a `ConcreteSupportedExport`
with an arbitrary export label `label`. -/
theorem supportedExport_namedReturn_of_bodyTrace
    {program : Fir.LeanIR.ImpureProgram} {ctx : Fir.Wasm.Context} {body : LCNF.Code .impure}
    {sym : Fir.Wasm.Module} {fn : Fir.Wasm.Function} {target : FirTalos.AdaptedModule}
    {hosts : ResolvedHosts} {label : String} {name : Name} {args : Array Value}
    {rt : RuntimeState} {small large : ExternalImpl} {n : Nat}
    {bodyState src : MachineState} {obs : Observation} {v : Value}
    {initial : Wasm.Store Host} {parameters : List Wasm.Value}
    {extra : Wasm.Store Host → Prop}
    (spec : ConcreteSupportedExport program ctx body sym fn target hosts label)
    (arity : parameters.length = spec.targetFunction.numParams)
    (start : executeStep large (initialState program name args rt) = .next bodyState)
    (incl : FirBlueprint.Targets.ExternalReplay.Included small large)
    (trace : ExecSteps small n bodyState src)
    (done : executeStep small src = .done obs)
    (returned : obs.outcome = .returned v)
    (targetRun : ConcreteExportTerminatesWith hosts.env target.wasmModule label initial parameters
      (fun last vs => RefinedReturnPost src.runtime v spec.sourceResultKind [] last vs ∧ extra last)) :
    ExecSteps large n bodyState src ∧
      ExecSteps large (n + 1) (initialState program name args rt) src ∧
      executeStep large src = .done obs ∧
      src.control = .yielded v ∧ src.frames = [] ∧
      obs = ReturnedObservation src.runtime v ∧
      (∀ fuel actual, runProgram fuel large program name args rt = .done actual ↔
        n + 2 ≤ fuel ∧ actual = obs) ∧
      ∀ tail, ConcreteExportTerminatesWith hosts.env target.wasmModule label initial
        (parameters ++ tail)
        (fun last vs => RefinedReturnPost src.runtime v spec.sourceResultKind tail last vs ∧ extra last) :=
  namedReturn_of_bodyTrace start incl trace done returned
    spec.exported spec.notImport spec.targetFunctionFound arity targetRun

/-- Discharge the universal `onReturn`-style body premise (for any postcondition
`P` indexed by the terminal runtime) from one concrete terminating body trace
and its empty-suffix target proof, via step determinism. -/
theorem onReturn_of_bodyTrace
    {impl : ExternalImpl} {bodyState src : MachineState}
    {n : Nat} {obs : Observation} {v : Value}
    {env : Wasm.HostEnv Host} {m : Wasm.Module} {label : String}
    {initial : Wasm.Store Host} {parameters : List Wasm.Value}
    {P : RuntimeState → Wasm.Store Host → List Wasm.Value → Prop}
    (trace : ExecSteps impl n bodyState src)
    (done : executeStep impl src = .done obs)
    (targetRun : ConcreteExportTerminatesWith env m label initial parameters (P src.runtime)) :
    ∀ n' last,
      ExecSteps impl n' bodyState last →
      executeStep impl last = .done obs →
      obs.outcome = .returned v →
      ConcreteExportTerminatesWith env m label initial parameters (P last.runtime) := by
  intro _ last steps' done' _
  obtain ⟨_, rfl, _⟩ := execSteps_terminal_unique steps' done' trace done
  exact targetRun

end FirBlueprint.Targets.UnifiedFragment.ReuseClosureExtension.NamedEntry
