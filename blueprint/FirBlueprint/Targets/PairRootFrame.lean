import FirBlueprint.Targets.PairInvariant
import FirTalos.ConcreteReuseCapacityCacheCorrectness

/-! Positive-budget root frame construction for any generated internal
declaration with represented parameters. -/

open Lean Lean.Compiler Fir.Wasm Fir.Wasm.Concrete Fir.LeanIR.Impure
open FirTalos.Concrete FirTalos.Correctness

namespace FirBlueprint.Targets.UnifiedFragment.ReuseClosureExtension.PairProgram.Invocation

/-- Build the concrete ownership and local-frame invariants at an arbitrary
address-space reserve `reserve`, together with the target parameter arity. -/
theorem ownershipFrame
    {p d ctx code sym fn target kinds args values sourceEnv w runtime reserve}
    {st : Wasm.Store Host}
    (row : ConcreteGeneratedInternalDeclaration p d ctx code sym fn target)
    (known : declarationParameterKinds? p d = some kinds)
    (bound : bindParams d.params values = .ok sourceEnv)
    (represented : ConstructorArgumentsRelated w kinds.toList args values.toList)
    (rt : ConcreteRuntimeRel st.host.runtime w runtime)
    (clear : st.host.failure? = none)
    (tables : ClosureTablesAgree st w)
    (space : st.host.runtime.heap.AddressSpaceBudget reserve) :
    ConcreteReuseCapacityPureExternalOwnershipFrame fn rejectExternals [] reserve runtime sourceEnv
      st (row.targetFunction.toLocals args) w ∧
    args.length = row.targetFunction.numParams := by
  have n := row.parameterKindsSize known
  have length := congrArg List.length (row.sourceParameterBindings known)
  simp only [Array.length_toList, List.length_map, List.length_zip] at length
  rw [← n] at length
  have arity : args.length = fn.params.size := by
    simpa using represented.physicalLength.trans (by simpa using length.symm)
  obtain ⟨params, locals, _⟩ := function_preserves_signature row.functionAdapted
  have rel : StateRelated fn runtime sourceEnv st (row.targetFunction.toLocals args) w :=
    ⟨rt, clear, row.entryEnvLocalsRelatedOfBoundParameters known bound represented⟩
  refine ⟨⟨⟨⟨rel.withEmptyReuseCapacity, ?_, ?_, ?_⟩, ?_, ?_, ?_⟩, tables.descriptors⟩, ?_⟩
  · intro _ _ _ _ h
    cases h
  · simp [ConcreteLocalFrameAligned, Wasm.Function.toLocals, locals, arity]
  · exact space
  · intro _ _ _ _ _ _ _ _ _ _ h
    contradiction
  · intro _ _ _ _ _ _ _ _ _ _ h
    contradiction
  · intro _ _ _ _ _ _ _ _ h
    contradiction
  · simp [Wasm.Function.numParams, params, arity]

/-- Build the production cache, ownership, frame, global and closure-ABI
invariants from any generated row with represented parameters at any
address-space reserve fitting below `wordModulus`, together with the target
parameter arity. -/
theorem rootFrame
    {p d ctx code sym fn target kinds args values sourceEnv reserve}
    (row : ConcreteGeneratedInternalDeclaration p d ctx code sym fn target)
    (adapted : FirTalos.adapt sym = .ok target)
    (cache : LazyCacheValidationFacts sym)
    (known : declarationParameterKinds? p d = some kinds)
    (bound : bindParams d.params values = .ok sourceEnv)
    (represented : ConstructorArgumentsRelated
      (initialWitness (closureDispatch sym) (closureDescriptors sym)) kinds.toList args values.toList)
    (fit : heapBase + reserve ≤ wordModulus) :
    ConcreteReuseCapacityCacheAbiFrame ctx sym fn rejectExternals [] reserve {} sourceEnv
      (initialStore sym target.wasmModule) (row.targetFunction.toLocals args)
      (initialWitness (closureDispatch sym) (closureDescriptors sym)) ∧
    args.length = row.targetFunction.numParams := by
  obtain ⟨frame, arity⟩ := ownershipFrame (st := initialStore sym target.wasmModule)
    row known bound represented
    (ConcreteRuntimeRel.moduleInitial _ _ (cacheDeclarations sym)) rfl ⟨rfl, rfl⟩
    ⟨show 0 < heapBase by decide, fit⟩
  exact ⟨⟨ConcreteReuseCapacityCacheFrame.adaptedInitial frame cache adapted ⟨rfl, rfl⟩,
    ClosureAllocationsAbiAligned.initial _ _ _⟩, arity⟩

end FirBlueprint.Targets.UnifiedFragment.ReuseClosureExtension.PairProgram.Invocation
