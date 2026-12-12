import FirBlueprint.Targets.RootedInvariant
import FirBlueprint.Contracts.SuccessfulExport

/-! Exact-root termination from initial invariant membership. The
finite-runtime and uniform address laws remain the production ones. -/

open FirBlueprint.Contracts

namespace FirBlueprint.Targets.Rooted

open Fir.Wasm Fir.Wasm.Concrete Fir.LeanIR.Impure FirTalos.Correctness FirTalos.Concrete

variable {program : Fir.LeanIR.ImpureProgram} {sym : Fir.Wasm.Module}
  {target : FirTalos.AdaptedModule} {hosts : ResolvedHosts} {impl : ExternalImpl}
  {I : MachineState → Prop} {s t : MachineState} {root : AbiKind}
  {w : RefinementWitness} {physical : StructuredWasmState Host}

variable {ctx : Fir.Wasm.Context} {code : Lean.Compiler.LCNF.Code .impure}
  {fn : Fir.Wasm.Function} {name : String} {obs : Observation} {value : Value}
  {parameters tail : List Wasm.Value} {st : Wasm.Store Host}

theorem functionReturn
    (spec : ConcreteSupportedFunction program ctx code sym fn target hosts)
    (laws : ConcreteStructuredSourceInvariantLaws program sym target hosts impl I)
    (finite : ConcreteStructuredCurrentStepFiniteRuntimeSafety program sym target hosts impl)
    (space : ConcreteStructuredCurrentStepAddressSpaceSafety program sym target hosts impl)
    (arity : parameters.length = spec.targetFunction.numParams)
    (initial : I s)
    (related : ConcreteStructuredRootedPreciseCodeGlobalOutcomeAt program sym target hosts impl
      spec.sourceResultKind w s (StructuredWasmState.functionEntry spec.targetFunction st
        (parameters ++ tail)))
    {count : Nat} (steps : ExecSteps impl count s t)
    (done : executeStep impl t = .done obs)
    (returned : obs.outcome = .returned value) :
    I t ∧ Wasm.TerminatesWith hosts.env target.wasmModule spec.targetFunctionIndex st
      (parameters ++ tail) (RefinedReturnPost t.runtime value spec.sourceResultKind tail) := by
  obtain ⟨_, _, _, path, invariant, terminal, _⟩ :=
    follow laws finite space initial related steps
  obtain ⟨control, empty, _⟩ := sourceExecReturned_terminal done returned
  obtain ⟨_, _, _, _, _, _, _, yielded, frames⟩ :=
    terminal.terminalYield_of_control control empty
  exact ⟨invariant, spec.terminatesWith_of_structuredYield arity path yielded frames empty⟩

theorem exportReturn
    (spec : ConcreteSupportedExport program ctx code sym fn target hosts name)
    (laws : ConcreteStructuredSourceInvariantLaws program sym target hosts impl I)
    (finite : ConcreteStructuredCurrentStepFiniteRuntimeSafety program sym target hosts impl)
    (space : ConcreteStructuredCurrentStepAddressSpaceSafety program sym target hosts impl)
    (caches : ctx.cachedDeclarations = Fir.Wasm.cachedDeclarationNames program)
    {facts budget rt env}
    (entry : LCNFEntryCondition spec impl facts budget rt env st w parameters)
    (initial : I (sourceCodeState ctx rt env code))
    (evaluation : ExecEvaluates impl (sourceCodeState ctx rt env code) obs)
    (returned : obs.outcome = .returned value) :
    ∃ final, obs = ReturnedObservation final value ∧
      ConcreteExportTerminatesWith hosts.env target.wasmModule name st parameters
        (RefinedReturnPost final value spec.sourceResultKind []) := by
  obtain ⟨count, last, steps, done⟩ := evaluation
  have root : ConcreteStructuredRootedPreciseCodeGlobalOutcomeAt program sym target hosts
      impl spec.sourceResultKind w (sourceCodeState ctx rt env code)
      (StructuredWasmState.functionEntry spec.targetFunction st (parameters ++ [])) := by
    simpa only [List.append_nil, StructuredWasmState.functionEntry,
      concreteStructuredFunctionEntry, ← entry.1, List.take_length] using
      spec.rootedPreciseCodeGlobalRoot caches entry.2
  obtain ⟨_, ran⟩ := functionReturn spec.toConcreteSupportedFunction laws finite space
    entry.1 initial root steps done returned
  refine ⟨last.runtime, ?_, spec.targetFunctionIndex, spec.exported, ?_⟩
  · simpa only [observe, ReturnedObservation] using (sourceExecReturned_terminal done returned).2.2
  · simpa only [List.append_nil] using ran

def Initialized (spec : ConcreteSupportedExport program ctx code sym fn target hosts name)
    (impl : ExternalImpl) (I : MachineState → Prop) : Prop :=
  ∀ {facts budget rt env st w parameters},
    LCNFEntryCondition spec impl facts budget rt env st w parameters →
    I (sourceCodeState ctx rt env code)

theorem success (spec : ConcreteSupportedExport program ctx code sym fn target hosts name)
    (contract : ExternalSpec)
    (laws : ConcreteStructuredSourceInvariantLaws program sym target hosts impl I)
    (initialized : Initialized spec impl I) :
    P_success spec contract impl := by
  intro _ finite space caches _ _ _ _ _ _ _ entry _ _ evaluated returned
  exact exportReturn spec laws finite space caches entry (initialized entry) evaluated returned

end FirBlueprint.Targets.Rooted
