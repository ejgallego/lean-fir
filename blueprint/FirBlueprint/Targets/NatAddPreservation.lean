import FirBlueprint.Targets.NatAddCapture
import FirBlueprint.Targets.NatAddProvider
import FirBlueprint.Targets.NatAddTargetCall
import FirBlueprint.Targets.NatAddCompilation
import FirTalos.ConcreteSupportedExportCorrectness

/-!
Preservation for the captured binary Nat.add entry from represented current
arguments. The source call and concrete provider are executed, and allocation
success follows from explicit headroom. The final source runtime includes the
actual ordered external event.
-/
set_option autoImplicit false

open private validationExternals from Fir.Validation.LCNF

namespace FirBlueprint.Targets

open Lean Lean.Compiler Fir.Wasm Fir.Wasm.Concrete Fir.LeanIR.Impure FirTalos
open FirTalos.Concrete FirTalos.Correctness

private theorem binaryNaturalRequestRelated
    (operation : ExternalOperation) (witness : RefinementWitness)
    (leftWord rightWord : Word32) (leftValue rightValue : Value)
    (parameterCount : operation.paramTypes.size = 2)
    (parameterKinds : operation.signature.params = #[.tobject, .tobject])
    (leftRelated : ValueRel witness .tobject (.word32 leftWord) leftValue)
    (rightRelated : ValueRel witness .tobject (.word32 rightWord) rightValue) :
    ConcreteExternalRequestRel witness
      (concreteExternalRequest operation .tobject #[.word32 leftWord, .word32 rightWord])
      (operation.request #[leftValue, rightValue]) := by
  refine {
    name := rfl
    paramTypes := rfl
    resultType := rfl
    paramTypesSize := by simpa [concreteExternalRequest, parameterKinds] using parameterCount
    paramKindsSize := by simp [concreteExternalRequest, parameterKinds, ExternalOperation.request]
    argsSize := rfl
    arguments := ?_ }
  intro index kind lane value kindFound laneFound valueFound
  cases index with
  | zero =>
      simp [concreteExternalRequest, parameterKinds, ExternalOperation.request] at kindFound laneFound valueFound
      subst kind lane value
      exact leftRelated
  | succ index =>
      cases index with
      | zero =>
          simp [concreteExternalRequest, parameterKinds, ExternalOperation.request] at kindFound laneFound valueFound
          subst kind lane value
          exact rightRelated
      | succ index =>
          simp [concreteExternalRequest, parameterKinds] at kindFound

private theorem natAddNamedObservation
    (runtime : RuntimeState) (leftValue rightValue : Value) (left right : Nat)
    (leftArgument : NatArgument runtime leftValue left)
    (rightArgument : NatArgument runtime rightValue right)
    (observation : Observation)
    (evaluation : ExecEvaluates validationExternals
      (initialState natAddProgram natAddDeclaration.name #[leftValue, rightValue] runtime)
      observation) :
    observation = ReturnedObservation
        (natAddCapturedFinalRuntime runtime leftValue rightValue left right)
        (natAddCapturedFinalValue runtime left right) := by
  obtain ⟨count, final, actualSteps, actualDone⟩ := evaluation
  obtain ⟨steps, done, _⟩ :=
    natAddCapturedExecution runtime leftValue rightValue left right leftArgument rightArgument
  have same := ExecSteps.final_eq_of_done actualSteps actualDone steps done
  subst final
  exact ExecResult.done.inj (actualDone.symm.trans done)

/-- Two represented current natural inputs determine the real primitive call
and its complete successful-return postcondition. The provider identity is a
deployment premise; neither its response nor allocation success is assumed.
Metadata alignment and the exact source event are retained. -/
theorem natAddPrimitiveReturnOfRelatedInputs
    (operation : ExternalOperation)
    (named : operation.name = ``Nat.add)
    (parameterCount : operation.paramTypes.size = 2)
    (parameterKinds : operation.signature.params = #[.tobject, .tobject])
    (runtime : RuntimeState) (initial : Wasm.Store Host)
    (witness : RefinementWitness) (leftValue rightValue : Value)
    (leftWord rightWord : Word32) (left right remainingBytes : Nat)
    (related : ConcreteRuntimeRel initial.host.runtime witness runtime)
    (installed : initial.host.externals = natAddProvider)
    (leftRelated : ValueRel witness .tobject (.word32 leftWord) leftValue)
    (rightRelated : ValueRel witness .tobject (.word32 rightWord) rightValue)
    (leftArgument : NatArgument runtime leftValue left)
    (rightArgument : NatArgument runtime rightValue right)
    (budget : initial.host.runtime.heap.AddressSpaceBudget remainingBytes)
    (fits : naturalAllocationBytes (left + right) ≤ remainingBytes) :
    ∃ final physical,
      (externalFn operation .tobject).invoke initial
          [physicalOfLane (.word32 leftWord), physicalOfLane (.word32 rightWord)] =
        .Return [physical] final ∧
      RefinedReturnPost
        (natAddCapturedFinalRuntime runtime leftValue rightValue left right)
        (natAddCapturedFinalValue runtime left right) .tobject [] final [physical] ∧
      final.host.runtime.heap.AddressSpaceBudget
        (remainingBytes - naturalAllocationBytes (left + right)) := by
  have requestRelated := binaryNaturalRequestRelated operation witness
    leftWord rightWord leftValue rightValue parameterCount parameterKinds leftRelated rightRelated
  have inputs : NatAddInputs (operation.request #[leftValue, rightValue]) runtime left right :=
    ⟨named, leftValue, rightValue, rfl, leftArgument, rightArgument⟩
  have semanticCalled := (validation_natAdd inputs).1
  have handler : Contracts.NaturalImport.HandlerAt natAddProvider
      (concreteExternalRequest operation .tobject #[.word32 leftWord, .word32 rightWord])
      initial.host.runtime (left + right) :=
    natAddProvider_handlerAt related requestRelated
      (by simpa [concreteExternalRequest] using parameterKinds) rfl inputs
  rw [← installed] at handler
  have decoded : decodePhysicalLanes 0 operation.signature.params.toList
      [physicalOfLane (.word32 leftWord), physicalOfLane (.word32 rightWord)] =
      .ok [.word32 leftWord, .word32 rightWord] := by
    simp [parameterKinds, decodePhysicalLanes, decodePhysicalLane, physicalOfLane,
      AbiKind.valueType, Word32.ofUInt32_ofNat_value, Bind.bind, Except.bind,
      Pure.pure, Except.pure]
  obtain ⟨result, word, afterWitness, _, _, _, post, operationStep, failureClear,
      residualBudget, _⟩ :=
    Contracts.NaturalImport.externalStep_of_budget operation initial
      [physicalOfLane (.word32 leftWord), physicalOfLane (.word32 rightWord)]
      [.word32 leftWord, .word32 rightWord] #[leftValue, rightValue] witness
      runtime validationExternals (left + right) remainingBytes decoded related
      requestRelated handler semanticCalled budget fits
  refine ⟨_, _, operationStep, ?_, residualBudget⟩
  refine ⟨afterWitness, _, ?_, failureClear, ?_, rfl⟩
  · simpa [replaceRuntime, clearFailure, semanticExternalRuntimeAfter,
      natAddCapturedFinalRuntime, semanticExternalEvent, ExternalOperation.request,
      named] using post.runtime
  · exact physicalOfLane_related post.value

/-- Successful execution of the actual named captured source is preserved by
its actual compiled export. Static lowering, canonical ABI classification,
and the cache equation construct the target and resolved hosts before any
invocation is selected. At invocation time, only represented live operands,
the installed provider identity, and allocation headroom are required.

The supplied source execution selects the returned value and observation;
determinism identifies its complete final state with the captured execution.
The target run is derived from the installed primitive and generated body,
with Talos arguments in operand-stack order `[right, left]`. -/
theorem natAddExportPreservationOfCanonicalAbiAndCacheEmpty
    {source : Fir.Wasm.Module}
    (lowered : lowerSupported natAddProgram = .ok source)
    (canonical : abiKind? LCNF.ImpureType.tobject = .ok (some .tobject))
    (cacheEmpty : cachedDeclarationNames natAddProgram = #[]) :
    ∃ (target : FirTalos.AdaptedModule) (hosts : FirTalos.Concrete.ResolvedHosts),
      FirTalos.adapt source = .ok target ∧
      FirTalos.Concrete.resolveHosts source = .ok hosts ∧
      ∀ (runtime : RuntimeState) (initial : Wasm.Store Host)
        (witness : RefinementWitness) (leftValue rightValue : Value)
        (leftWord rightWord : Word32) (left right remainingBytes : Nat),
        ConcreteRuntimeRel initial.host.runtime witness runtime →
        initial.host.externals = natAddProvider →
        ValueRel witness .tobject (.word32 leftWord) leftValue →
        ValueRel witness .tobject (.word32 rightWord) rightValue →
        NatArgument runtime leftValue left →
        NatArgument runtime rightValue right →
        initial.host.runtime.heap.AddressSpaceBudget remainingBytes →
        naturalAllocationBytes (left + right) ≤ remainingBytes →
        ∀ (observation : Observation) (value : Value),
          ExecEvaluates validationExternals
            (initialState natAddProgram natAddDeclaration.name
              #[leftValue, rightValue] runtime) observation →
          observation.outcome = .returned value →
          ∃ resultRuntime,
            observation = ReturnedObservation resultRuntime value ∧
            ConcreteExportTerminatesWith hosts.env target.wasmModule
              natAddDeclaration.name.toString initial
              [physicalOfLane (.word32 rightWord), physicalOfLane (.word32 leftWord)]
              (RefinedReturnPost resultRuntime value .tobject []) := by
  obtain ⟨target, adapted⟩ :=
    natAddAdaptationOfCanonicalAbiAndCacheEmpty lowered canonical cacheEmpty
  obtain ⟨hosts, resolved, hostInstalled⟩ :=
    natAddResolvedHostsOfCanonicalAbiAndCacheEmpty lowered canonical cacheEmpty
  refine ⟨target, hosts, adapted, resolved, ?_⟩
  intro runtime initial witness leftValue rightValue leftWord rightWord left right
    remainingBytes related installed leftRelated rightRelated leftArgument rightArgument
    budget fits observation value evaluation success
  have observed := natAddNamedObservation runtime leftValue rightValue left right
    leftArgument rightArgument observation evaluation
  have returnedValue : natAddCapturedFinalValue runtime left right = value := by
    simpa [observed, ReturnedObservation] using success
  subst value
  obtain ⟨final, physical, primitiveCall, post, _⟩ :=
    natAddPrimitiveReturnOfRelatedInputs natAddExternalOperation rfl rfl rfl
      runtime initial witness leftValue rightValue leftWord rightWord left right
      remainingBytes related installed leftRelated rightRelated leftArgument rightArgument
      budget fits
  obtain ⟨index, exported, bound, targetRuns⟩ :=
    natAddTargetExportOfPrimitiveCall lowered canonical adapted hostInstalled primitiveCall
  refine ⟨natAddCapturedFinalRuntime runtime leftValue rightValue left right,
    observed, index, exported, bound, ?_⟩
  intro fuel enough
  obtain ⟨values, reached, execution, reachedEq, valuesEq⟩ := targetRuns fuel enough
  subst reached values
  exact ⟨[physical], final, execution, post⟩

/-- Actual compilation and host resolution precede every represented invocation
of the retained Nat.add capture. The runtime hypotheses apply only at entry. -/
theorem natAddCompilerPreservation :
    ∃ (source : Fir.Wasm.Module) (target : FirTalos.AdaptedModule)
      (hosts : FirTalos.Concrete.ResolvedHosts),
      lowerSupported natAddProgram = .ok source ∧
      FirTalos.adapt source = .ok target ∧
      FirTalos.Concrete.resolveHosts source = .ok hosts ∧
      ∀ (runtime : RuntimeState) (initial : Wasm.Store Host)
        (witness : RefinementWitness) (leftValue rightValue : Value)
        (leftWord rightWord : Word32) (left right remainingBytes : Nat),
        ConcreteRuntimeRel initial.host.runtime witness runtime →
        initial.host.externals = natAddProvider →
        ValueRel witness .tobject (.word32 leftWord) leftValue →
        ValueRel witness .tobject (.word32 rightWord) rightValue →
        NatArgument runtime leftValue left →
        NatArgument runtime rightValue right →
        initial.host.runtime.heap.AddressSpaceBudget remainingBytes →
        naturalAllocationBytes (left + right) ≤ remainingBytes →
        ∀ (observation : Observation) (value : Value),
          ExecEvaluates validationExternals
            (initialState natAddProgram natAddDeclaration.name
              #[leftValue, rightValue] runtime) observation →
          observation.outcome = .returned value →
          ∃ resultRuntime,
            observation = ReturnedObservation resultRuntime value ∧
            ConcreteExportTerminatesWith hosts.env target.wasmModule
              natAddDeclaration.name.toString initial
              [physicalOfLane (.word32 rightWord), physicalOfLane (.word32 leftWord)]
              (RefinedReturnPost resultRuntime value .tobject []) := by
  obtain ⟨source, lowered⟩ := natAddSupportedLowering.2
  obtain ⟨target, hosts, adapted, resolved, preserves⟩ :=
    natAddExportPreservationOfCanonicalAbiAndCacheEmpty lowered abiKind?_tobject natAddCacheEmpty
  exact ⟨source, target, hosts, lowered, adapted, resolved, preserves⟩

end FirBlueprint.Targets
