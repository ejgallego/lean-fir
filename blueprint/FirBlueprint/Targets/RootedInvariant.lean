import FirTalos.ConcreteRootedTerminal

/-! Pair the existing precise root relation with a source invariant.
Only the code case consumes source readiness. The six other cases use
the same rooted producers as the production seven-focus dispatcher. -/

namespace FirBlueprint.Targets.Rooted

open Fir.Wasm Fir.Wasm.Concrete Fir.LeanIR.Impure FirTalos.Correctness FirTalos.Concrete

variable {program : Fir.LeanIR.ImpureProgram} {sym : Fir.Wasm.Module}
  {target : FirTalos.AdaptedModule} {hosts : ResolvedHosts} {impl : ExternalImpl}
  {I : MachineState → Prop} {s t : MachineState} {root : AbiKind}
  {w : RefinementWitness} {physical : StructuredWasmState Host}

theorem advance
    (ready : ConcreteStructuredSourceReadyAt program sym target hosts impl s)
    (finite : ConcreteStructuredCurrentStepFiniteRuntimeSafety program sym target hosts impl)
    (space : ConcreteStructuredCurrentStepAddressSpaceSafety program sym target hosts impl)
    (related : ConcreteStructuredRootedPreciseCodeGlobalOutcomeAt program sym target hosts
      impl root w s physical)
    (sourceStep : executeStep impl s = .next t) :
    ∃ count after nextWitness,
      FinitePath (StructuredWasmStep target.wasmModule hosts.env) count physical after ∧
      ConcreteStructuredRootedPreciseCodeGlobalOutcomeAt program sym target hosts impl
        root nextWitness t after ∧
      (count = 0 → compilerStructuredControlRank t < compilerStructuredControlRank s) := by
  cases related with
  | code active related rooted =>
    have safe := ready.code _ active related sourceStep
    have fits := finite.code _ active related sourceStep
    obtain ⟨_, admitted⟩ := related.core.admit_of_source_safe_step safe fits sourceStep
    have paid := space.code related.core.core sourceStep admitted
    exact related.advance_atRoot_of_admission active rooted admitted paid sourceStep
  | directReady related rooted =>
      obtain ⟨after, path, calleeSpec, activeResult, next, nextRoot, _⟩ :=
        related.advance_enterAtRoot_of_step rooted sourceStep
      exact ⟨1, after, w, path, .code activeResult next nextRoot, by omega⟩
  | saturatedReady related rooted =>
      obtain ⟨after, nextStore, physicalArgs, matcherCount, argumentCount, callRuntime,
          path, positive, calleeSpec, activeResult, next, nextRoot, _⟩ :=
        related.advance_enterAtRoot_of_step rooted sourceStep
      exact ⟨3 * (matcherCount + 1) + argumentCount + 1, after, w,
        path, .code activeResult next nextRoot, by omega⟩
  | lazyReady related rooted =>
      cases related.path with
      | hit sourceValue semanticFound =>
          obtain ⟨physical, after, path, next, nextRoot⟩ :=
            related.advance_hitAtRoot_of_step rooted semanticFound sourceStep
          exact ⟨4, after, w, path, .externalBind next nextRoot, by omega⟩
      | miss calleeCode internal resultClassified notObject notTObject semanticEmpty =>
          obtain ⟨calleeContext, calleeFunction, row, after, path,
              calleeSpec, activeResult, next, nextRoot, _⟩ :=
            related.advance_missAtRoot_of_step rooted internal resultClassified
              notObject notTObject semanticEmpty sourceStep
          exact ⟨3, after, w, path, .code activeResult next nextRoot, by omega⟩
  | externalReady related rooted =>
      obtain ⟨nextStore, nextWitness, physicalResult, after, path, _extends, next, nextRoot⟩ :=
        related.advance_bindAtRoot_of_step rooted sourceStep
      exact ⟨1, after, nextWitness, path, .externalBind next nextRoot, by omega⟩
  | externalBind related rooted =>
      obtain ⟨after, resumedLocals, path, next, nextRoot, _⟩ :=
        related.advance_codeAtRoot_of_step rooted sourceStep
      exact ⟨1, after, w, path, .code related.activeResult next nextRoot, by omega⟩
  | returned related rooted =>
      obtain ⟨count, after, path, positive, next⟩ :=
        related.advance_atRoot_of_step rooted sourceStep
      exact ⟨count, after, w, path, next.toRootedPreciseGlobal, by omega⟩

def simulation
    (laws : ConcreteStructuredSourceInvariantLaws program sym target hosts impl I)
    (finite : ConcreteStructuredCurrentStepFiniteRuntimeSafety program sym target hosts impl)
    (space : ConcreteStructuredCurrentStepAddressSpaceSafety program sym target hosts impl)
    (root : AbiKind) :
    ConcreteGeneratedTraceSimulation impl target.wasmModule hosts.env where
  relation := fun s physical => I s ∧ ∃ w,
    ConcreteStructuredRootedPreciseCodeGlobalOutcomeAt program sym target hosts impl root w s physical
  rank := compilerStructuredControlRank
  observes := by
    rintro s physical ⟨_, _, related⟩
    exact related.toValidatedGlobalAt.toValidatedGlobal.toSupportedGlobal.observes
  advance := by
    rintro s t physical ⟨invariant, w, related⟩ step
    obtain ⟨count, after, nextWitness, path, next, rank⟩ :=
      Rooted.advance (laws.ready invariant) finite space related step
    exact ⟨count, after, path, ⟨laws.preserved invariant step, nextWitness, next⟩, rank⟩

theorem follow {count : Nat}
    (laws : ConcreteStructuredSourceInvariantLaws program sym target hosts impl I)
    (finite : ConcreteStructuredCurrentStepFiniteRuntimeSafety program sym target hosts impl)
    (space : ConcreteStructuredCurrentStepAddressSpaceSafety program sym target hosts impl)
    (initial : I s)
    (related : ConcreteStructuredRootedPreciseCodeGlobalOutcomeAt program sym target hosts
      impl root w s physical)
    (steps : ExecSteps impl count s t) :
    ∃ n after nextWitness, FinitePath (StructuredWasmStep target.wasmModule hosts.env) n physical after ∧
      I t ∧ ConcreteStructuredRootedPreciseCodeGlobalOutcomeAt program sym target hosts impl
        root nextWitness t after ∧
      ConcretePrefixObservationRel (sourcePrefixObservation t) (concretePrefixObservation after.store) := by
  obtain ⟨n, after, path, ⟨invariant, nextWitness, next⟩, observations⟩ :=
    (simulation laws finite space root).execSteps ⟨initial, w, related⟩ steps
  exact ⟨n, after, nextWitness, path, invariant, next, observations⟩

end FirBlueprint.Targets.Rooted
