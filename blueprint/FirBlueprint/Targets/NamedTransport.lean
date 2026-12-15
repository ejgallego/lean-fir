import FirBlueprint.Targets.NamedFirstStep
import FirBlueprint.Targets.NamedSteps
import FirBlueprint.Targets.NamedTerminal
import FirBlueprint.Targets.NamedRooted
import FirBlueprint.Targets.NamedStack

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
  have step := executeStep_of_coreStep_next impl (enter_export spec selected positive bound rt)
  cases fuel with
  | zero => cases ran
  | succ fuel =>
    have bodyRun : run fuel impl (sourceCodeState ctx rt env body) = .done obs :=
      (run_succ_eq step fuel).symm.trans ran
    obtain ⟨n, _, last, steps, done, control, empty, report, _⟩ :=
      run_done_returned_unique_terminal bodyRun success
    have path := ExecSteps.step step steps
    refine ⟨n, last, steps, path, done, control, empty, report, ?_,
      exportCallerSuffixTransport_at spec arity (onReturn n last steps done success)⟩
    intro f
    simpa only [and_true, runProgram] using
      (SourceFuel.result_iff (fuel := f) (actual := obs) path done)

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
