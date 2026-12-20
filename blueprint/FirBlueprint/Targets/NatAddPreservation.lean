import FirBlueprint.Targets.NatAddStep
import FirBlueprint.Targets.NatFragment
import FirBlueprint.Targets.NatFragmentPreservation

/-! Specialize the general Nat-fragment proof at the captured binary addition. -/

set_option autoImplicit false

open private validationExternals from Fir.Validation.LCNF

namespace FirBlueprint.Targets

open Lean Lean.Compiler Fir.Wasm Fir.Wasm.Concrete Fir.LeanIR.Impure FirTalos
open FirTalos.Concrete FirTalos.Correctness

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
  -- The computed charge reduces to naturalAllocationBytes (left + right).
  exact ⟨source, target, hosts, lowered, adapted, resolved, preserves⟩

/-- A caller that has already lowered the capture gets the same export.
The fragment theorem supplies the ABI and cache facts independently. -/
theorem natAddExportPreservationOfCanonicalAbiAndCacheEmpty
    {source : Fir.Wasm.Module}
    (lowered : lowerSupported natAddProgram = .ok source) :
    abiKind? LCNF.ImpureType.tobject = .ok (some .tobject) →
    cachedDeclarationNames natAddProgram = #[] →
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
  intro _ _
  obtain ⟨_, target, hosts, lowered', result⟩ := natAddCompilerPreservation
  cases Except.ok.inj (lowered'.symm.trans lowered)
  exact ⟨target, hosts, result⟩

end FirBlueprint.Targets
