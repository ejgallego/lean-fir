import FirBlueprint.Targets.BinaryNaturalRequest
import FirBlueprint.Targets.NatAddCapture
import FirBlueprint.Targets.NatAddProvider
-- Retained solely for transitive-import compatibility with unleased downstream
-- NatAdd* consumers; unused by the preservation proofs below.
import FirBlueprint.Targets.NatAddTargetCall
import FirBlueprint.Targets.NatAddCompilation
import FirBlueprint.Targets.NatFragment
import FirBlueprint.Targets.NatFragmentPreservation
import FirTalos.ConcreteSupportedExportCorrectness

/-!
Preservation for the captured binary Nat.add entry from represented current
arguments. The primitive-call return law remains an independent control with
arbitrary matching external metadata and residual address-space budget, while
the fixed-capture export theorems specialize `NatFragment.natFragmentCompilerPreservation`
via the exact allocation-cost identity.
-/
set_option autoImplicit false

open private validationExternals from Fir.Validation.LCNF

namespace FirBlueprint.Targets

open Lean Lean.Compiler Fir.Wasm Fir.Wasm.Concrete Fir.LeanIR.Impure FirTalos
open FirTalos.Concrete FirTalos.Correctness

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

private theorem natAddAllocationBytes_eq (left right : Nat) :
    NatFragment.namedAllocationBytes natAddProgram ``sourceNatAdd left right =
      naturalAllocationBytes (left + right) :=
  rfl

/-- Successful execution of the actual named captured source is preserved by
its actual compiled export. Static lowering, canonical ABI classification,
and the cache equation construct the target and resolved hosts before any
invocation is selected. At invocation time, only represented live operands,
the installed provider identity, and allocation headroom are required.

This conditional export theorem specializes `NatFragment.natFragmentCompilerPreservation`
using uniqueness of `lowerSupported` and the exact allocation identity,
preserving its public signature for existing consumers. -/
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
  let _ := canonical
  let _ := cacheEmpty
  obtain ⟨symbolic, target, hosts, lowered', _, adapted, resolved, preserves⟩ :=
    NatFragment.natFragmentCompilerPreservation
      NatFragment.natAddSourceProgram NatFragment.natAddCanonicalTObjectProgram
  cases Except.ok.inj (lowered'.symm.trans lowered)
  refine ⟨target, hosts, adapted, resolved, ?_⟩
  intro runtime initial witness leftValue rightValue leftWord rightWord left right
    remainingBytes related installed leftRelated rightRelated leftArgument rightArgument
    budget fits
  exact preserves runtime initial witness leftValue rightValue leftWord rightWord left right
    remainingBytes related installed leftRelated rightRelated leftArgument rightArgument
    budget ((natAddAllocationBytes_eq left right).trans_le fits)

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
  obtain ⟨source, target, hosts, lowered, _, adapted, resolved, preserves⟩ :=
    NatFragment.natFragmentCompilerPreservation
      NatFragment.natAddSourceProgram NatFragment.natAddCanonicalTObjectProgram
  refine ⟨source, target, hosts, lowered, adapted, resolved, ?_⟩
  intro runtime initial witness leftValue rightValue leftWord rightWord left right
    remainingBytes related installed leftRelated rightRelated leftArgument rightArgument
    budget fits
  exact preserves runtime initial witness leftValue rightValue leftWord rightWord left right
    remainingBytes related installed leftRelated rightRelated leftArgument rightArgument
    budget ((natAddAllocationBytes_eq left right).trans_le fits)

end FirBlueprint.Targets
