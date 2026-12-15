import FirBlueprint.Targets.NamedFirstStep
import FirBlueprint.Targets.NamedSteps
import FirBlueprint.Targets.NamedRooted
import FirBlueprint.Targets.NamedEvidence

open Lean Lean.Compiler Fir.Wasm Fir.Wasm.Concrete Fir.LeanIR.Impure
open FirTalos FirTalos.Concrete FirTalos.Correctness
open FirBlueprint.Contracts

namespace FirBlueprint.Targets.UnifiedFragment.ReuseClosureExtension.NamedEntry

variable {p : Fir.LeanIR.ImpureProgram} {name : Name} {ctx : Fir.Wasm.Context}
  {body : LCNF.Code .impure} {sym : Fir.Wasm.Module} {fn : Fir.Wasm.Function}
  {target : AdaptedModule} {hosts : FirTalos.Concrete.ResolvedHosts}
  {impl : ExternalImpl} {args : Array Value} {rt : RuntimeState} {env : Env}
  {initial : Wasm.Store Host} {inputs : List Wasm.Value}
  {fuel : Nat} {obs : Observation} {v : Value}

/-- The selected export's own declaration supplies the lookup and code.
A successful binding enforces exact arity, so the positive call enters
the simulation state directly with no continuation. -/
theorem enter_export
    (spec : ConcreteSupportedExport p ctx body sym fn target hosts name.toString)
    (selected : spec.sourceDeclaration.name = name)
    (positive : 0 < spec.sourceDeclaration.params.size)
    (bound : bindParams spec.sourceDeclaration.params args = .ok env)
    (rt : RuntimeState) :
    coreStep (initialState p name args rt) = .next (sourceCodeState ctx rt env body) := by
  simp only [sourceCodeState, spec.contextProgram]
  refine coreStep_initialState_code_iff.mpr ⟨_, ?_, spec.sourceDeclarationBody, positive, bound⟩
  simpa only [selected] using spec.sourceDeclarationFound

/-- Direct named transport from a single concrete returning body trace and its
empty-suffix export proof, without quantifying over arbitrary body paths or
requiring a separate `runProgram` witness. Preserves any store predicate `extra`. -/
theorem transport_of_bodyTrace
    {n : Nat} {src : MachineState} {extra : Wasm.Store Host → Prop}
    (spec : ConcreteSupportedExport p ctx body sym fn target hosts name.toString)
    (selected : spec.sourceDeclaration.name = name)
    (positive : 0 < spec.sourceDeclaration.params.size)
    (bound : bindParams spec.sourceDeclaration.params args = .ok env)
    (arity : inputs.length = spec.targetFunction.numParams)
    (trace : ExecSteps impl n (sourceCodeState ctx rt env body) src)
    (done : executeStep impl src = .done obs)
    (success : obs.outcome = .returned v)
    (targetRun : ConcreteExportTerminatesWith hosts.env target.wasmModule name.toString
      initial inputs (fun last vs =>
        RefinedReturnPost src.runtime v spec.sourceResultKind [] last vs ∧ extra last)) :
    ExecSteps impl (n + 1) (initialState p name args rt) src ∧
      src.control = .yielded v ∧ src.frames = [] ∧
      obs = ReturnedObservation src.runtime v ∧
      (∀ f actual, runProgram f impl p name args rt = .done actual ↔
        n + 2 ≤ f ∧ actual = obs) ∧
      ∀ tail, ConcreteExportTerminatesWith hosts.env target.wasmModule name.toString
        initial (inputs ++ tail) (fun last vs =>
          RefinedReturnPost src.runtime v spec.sourceResultKind tail last vs ∧ extra last) := by
  have step := executeStep_of_coreStep_next impl (enter_export spec selected positive bound rt)
  obtain ⟨_, full, _, control, empty, obsEq, runs, suffixes⟩ :=
    supportedExport_namedReturn_of_bodyTrace spec arity step
      (FirBlueprint.Targets.ExternalReplay.Included.refl impl) trace done success targetRun
  exact ⟨full, control, empty, obsEq, runs, suffixes⟩

/-- Store-predicate-preserving form of `transport`. -/
theorem transport_withStore
    {extra : Wasm.Store Host → Prop}
    (spec : ConcreteSupportedExport p ctx body sym fn target hosts name.toString)
    (selected : spec.sourceDeclaration.name = name)
    (positive : 0 < spec.sourceDeclaration.params.size)
    (bound : bindParams spec.sourceDeclaration.params args = .ok env)
    (arity : inputs.length = spec.targetFunction.numParams)
    (onReturn : ∀ n last, ExecSteps impl n (sourceCodeState ctx rt env body) last →
      executeStep impl last = .done obs → obs.outcome = .returned v →
      ConcreteExportTerminatesWith hosts.env target.wasmModule name.toString
        initial inputs (fun last' vs =>
          RefinedReturnPost last.runtime v spec.sourceResultKind [] last' vs ∧ extra last'))
    (ran : runProgram fuel impl p name args rt = .done obs)
    (success : obs.outcome = .returned v) :
    ∃ n last,
      ExecSteps impl n (sourceCodeState ctx rt env body) last ∧
      ExecSteps impl (n + 1) (initialState p name args rt) last ∧
      executeStep impl last = .done obs ∧
      last.control = .yielded v ∧ last.frames = [] ∧
      obs = ReturnedObservation last.runtime v ∧
      (∀ f actual, runProgram f impl p name args rt = .done actual ↔
        n + 2 ≤ f ∧ actual = obs) ∧
      ∀ tail, ConcreteExportTerminatesWith hosts.env target.wasmModule name.toString
        initial (inputs ++ tail) (fun last' vs =>
          RefinedReturnPost last.runtime v spec.sourceResultKind tail last' vs ∧ extra last') := by
  have step := executeStep_of_coreStep_next impl (enter_export spec selected positive bound rt)
  cases fuel with
  | zero => cases ran
  | succ fuel =>
    have bodyRun : run fuel impl (sourceCodeState ctx rt env body) = .done obs :=
      (run_succ_eq step fuel).symm.trans ran
    obtain ⟨n, _, last, steps, done, _, _, _, _⟩ :=
      run_done_returned_unique_terminal bodyRun success
    obtain ⟨full, control, empty, report, runs, suffixes⟩ :=
      transport_of_bodyTrace spec selected positive bound arity steps done success
        (onReturn n last steps done success)
    exact ⟨n, last, steps, full, done, control, empty, report, runs, suffixes⟩

/-- Transport a body result for this invocation. The body proof only has
to cover paths ending in the observed return, with an empty caller suffix.
The two executions share a terminal state, including globals and the
allocation frontier. No global current-step law is used here. -/
theorem transport
    (spec : ConcreteSupportedExport p ctx body sym fn target hosts name.toString)
    (selected : spec.sourceDeclaration.name = name)
    (positive : 0 < spec.sourceDeclaration.params.size)
    (bound : bindParams spec.sourceDeclaration.params args = .ok env)
    (arity : inputs.length = spec.targetFunction.numParams)
    (onReturn : ∀ n last, ExecSteps impl n (sourceCodeState ctx rt env body) last →
      executeStep impl last = .done obs → obs.outcome = .returned v →
      ConcreteExportTerminatesWith hosts.env target.wasmModule name.toString
        initial inputs (RefinedReturnPost last.runtime v spec.sourceResultKind []))
    (ran : runProgram fuel impl p name args rt = .done obs)
    (success : obs.outcome = .returned v) :
    ∃ n last,
      ExecSteps impl n (sourceCodeState ctx rt env body) last ∧
      ExecSteps impl (n + 1) (initialState p name args rt) last ∧
      executeStep impl last = .done obs ∧
      last.control = .yielded v ∧ last.frames = [] ∧
      obs = ReturnedObservation last.runtime v ∧
      (∀ f, runProgram f impl p name args rt = .done obs ↔ n + 2 ≤ f) ∧
      ∀ tail, ConcreteExportTerminatesWith hosts.env target.wasmModule name.toString
        initial (inputs ++ tail) (RefinedReturnPost last.runtime v spec.sourceResultKind tail) := by
  obtain ⟨n, last, steps, full, done, control, empty, report, runs, suffixes⟩ :=
    transport_withStore (extra := fun _ => True) spec selected positive bound arity
      (fun n last s d r => by
        obtain ⟨idx, found, boundFuel, run⟩ := onReturn n last s d r
        exact ⟨idx, found, boundFuel, fun f hf => by
          obtain ⟨vs, final, ok, post⟩ := run f hf
          exact ⟨vs, final, ok, post, trivial⟩⟩)
      ran success
  refine ⟨n, last, steps, full, done, control, empty, report,
    fun f => by simpa only [and_true] using runs f obs,
    fun tail => ?_⟩
  obtain ⟨idx, found, boundFuel, run⟩ := suffixes tail
  exact ⟨idx, found, boundFuel, fun f hf => by
    obtain ⟨vs, final, ok, post, _⟩ := run f hf
    exact ⟨vs, final, ok, post⟩⟩

/-- Under the existing uniform current-step laws, the production rooted
simulation supplies the body proof for this named invocation. -/
theorem transport_rooted
    (spec : ConcreteSupportedExport p ctx body sym fn target hosts name.toString)
    (selected : spec.sourceDeclaration.name = name)
    (positive : 0 < spec.sourceDeclaration.params.size)
    (bound : bindParams spec.sourceDeclaration.params args = .ok env)
    {w : RefinementWitness} {facts : ReuseCapacityFacts} {reserve : Nat}
    (caches : ctx.cachedDeclarations = cachedDeclarationNames p)
    (entry : LCNFEntryCondition spec impl facts reserve rt env initial w inputs)
    (admission : ConcreteStructuredCompilerCurrentStepAdmission p sym target hosts impl)
    (space : ConcreteStructuredCurrentStepAddressSpaceSafety p sym target hosts impl)
    (ran : runProgram fuel impl p name args rt = .done obs)
    (success : obs.outcome = .returned v) :
    ∃ n last,
      ExecSteps impl n (sourceCodeState ctx rt env body) last ∧
      ExecSteps impl (n + 1) (initialState p name args rt) last ∧
      executeStep impl last = .done obs ∧
      last.control = .yielded v ∧ last.frames = [] ∧
      obs = ReturnedObservation last.runtime v ∧
      (∀ f, runProgram f impl p name args rt = .done obs ↔ n + 2 ≤ f) ∧
      ∀ tail, ConcreteExportTerminatesWith hosts.env target.wasmModule name.toString
        initial (inputs ++ tail) (RefinedReturnPost last.runtime v spec.sourceResultKind tail) := by
  refine transport spec selected positive bound entry.1 ?_ ran success
  intro _ _ steps done returned
  simpa only [List.append_nil] using terminatesWith_of_rootedExecSteps_tail
    (tail := []) spec admission space caches entry steps done returned

end FirBlueprint.Targets.UnifiedFragment.ReuseClosureExtension.NamedEntry
