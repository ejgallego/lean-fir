import FirBlueprint.Targets.UnifiedUnderapplicationFrame

open Lean Lean.Compiler Fir.Wasm Fir.Wasm.Concrete Fir.LeanIR.Impure
open FirTalos FirTalos.Concrete FirTalos.Correctness

namespace FirBlueprint.Targets.UnifiedFragment.ReuseClosureExtension

/-- Composing the real adapted fixed-capture reads and compiled new-argument
prefix for an underapplied closure with the partial-application host call
preserves the unified execution frame, retains the continuation reserve, and
transports header capacities. -/
theorem compiledUnderapplication_preservesExecutionState
    {program : Fir.LeanIR.ImpureProgram}
    {context : Fir.Wasm.Context}
    {sourceCode : LCNF.Code .impure}
    {sourceModule : Fir.Wasm.Module}
    {sourceFunction : Fir.Wasm.Function}
    {targetModule : AdaptedModule}
    {hosts : FirTalos.Concrete.ResolvedHosts}
    (spec : ConcreteSupportedFunction program context sourceCode sourceModule
      sourceFunction targetModule hosts)
    {labels : LabelContext}
    {provider : ConcreteExternalImpl}
    {runtime : RuntimeState}
    {sourceEnv : Env}
    {store : Wasm.Store Host}
    {locals : Wasm.Locals}
    {witness : RefinementWitness}
    {application : ClosureApplication}
    {reserve : Nat}
    {target : LCNF.Decl .impure}
    {closureId : FVarId} {closureIndex : Nat} {address : Word32}
    {args : Array (LCNF.Arg .impure)}
    {argumentCode : List Fir.Wasm.Instruction}
    {captureKinds argumentKinds parameterKinds : Array AbiKind}
    {captures newValues : Array Value}
    {targetArgs : Wasm.Program}
    {resultKind : AbiKind}
    {targetId descriptorId : UInt32}
    (closureFound :
      findFVar? (functionBindings sourceFunction) closureId = some closureIndex)
    (closureLocal : locals.get closureIndex =
      some (.i32 (UInt32.ofNat address.value)))
    (combinedAdapted : instructions sourceModule sourceFunction labels
      (Fir.Wasm.compileFixedClosureFields closureId target parameterKinds.size
        captures.size parameterKinds ++ argumentCode) = .ok targetArgs)
    (applicationFound : store.host.closureApplication? = some application)
    (applicationRelated : ClosureApplicationRel witness application address
      target.name parameterKinds.size captureKinds captures)
    (captureKindsRefine : Fir.Wasm.kindsRefine captureKinds
      (parameterKinds.extract 0 captureKinds.size) = true)
    (argumentsCompiled : Fir.Wasm.compileArgs context args =
      .ok (argumentCode, argumentKinds))
    (argumentsEvaluated : evalArgs sourceEnv args = .ok newValues)
    (envRelated :
      EnvLocalsRelated witness (functionBindings sourceFunction) sourceEnv locals)
    (argumentsRefine : Fir.Wasm.kindsRefine argumentKinds
      (parameterKinds.extract captures.size (captures.size + argumentKinds.size)) = true)
    (under : captures.size + argumentKinds.size < parameterKinds.size)
    (arityFits : parameterKinds.size < UInt32.size)
    (heapResult : resultKind = .object ∨ resultKind = .tobject)
    (targetIdEq : closureTargetId store.host.closureDispatch target.name = .ok targetId)
    (targetLookup : store.host.closureDispatch.lookup? targetId = some target.name)
    (descriptorIdEq : closureDescriptorId store.host.closureDescriptors
      (parameterKinds.extract 0 (captures.size + argumentKinds.size)) = .ok descriptorId)
    (descriptorLookup : store.host.closureDescriptors.lookup? descriptorId =
      some (parameterKinds.extract 0 (captures.size + argumentKinds.size)))
    (state : ExecutionState provider runtime store witness
      ((ClosureLayout.ofCaptures
        (parameterKinds.extract 0 (captures.size + argumentKinds.size))).allocationBytes +
        reserve)) :
    ∃ (physicalArgs : List Wasm.Value) (next : Wasm.Store Host)
      (word : Word32) (nextWitness : RefinementWitness),
      ClosureArgumentAssembly targetModule.wasmModule hosts.env targetArgs
        physicalArgs store locals ∧
      (partialApplyFn target.name parameterKinds.size
          (captures.size + argumentKinds.size)
          (parameterKinds.extract 0 (captures.size + argumentKinds.size)) resultKind).invoke
        store physicalArgs =
        .Return [.i32 (UInt32.ofNat word.value)] next ∧
      ExecutionState provider
        (semanticClosureResult runtime target.name parameterKinds.size (captures ++ newValues))
        next nextWitness reserve ∧
      PhysicalValueRel nextWitness resultKind (.i32 (UInt32.ofNat word.value))
        (.object (.heap runtime.nextLocation)) ∧
      witness.Extends nextWitness ∧
      HeaderCapacityTransport store.host.runtime.heap next.host.runtime.heap witness ∧
      nextWitness = witness.bindClosure runtime.nextLocation word target.name parameterKinds.size
        (parameterKinds.extract 0 (captures.size + argumentKinds.size)) := by
  obtain ⟨targetCaptures, targetArguments, capturesAdapted, argumentsAdapted, targetEq⟩ :=
    instructions_append_eq_ok combinedAdapted
  subst targetArgs
  have stateRelated :
      FirTalos.Concrete.StateRelated sourceFunction runtime sourceEnv store locals witness :=
    ⟨state.related, state.clear, envRelated⟩
  obtain ⟨physicalNewArgs, argumentsReady, _, newArguments⟩ :=
    constructorArgsReady_of_compileArgs spec.localsAligned argumentsCompiled
      argumentsAdapted argumentsEvaluated stateRelated
  obtain ⟨physicalCaptures, next, word, nextWitness,
      capturesAssembly, invoked, nextState, resultRel, growth, capacity, binding⟩ :=
    underapplication_preservesExecutionState spec closureFound closureLocal
      capturesAdapted applicationFound applicationRelated captureKindsRefine
      newArguments argumentsRefine under arityFits heapResult targetIdEq
      targetLookup descriptorIdEq descriptorLookup state
  exact ⟨physicalCaptures ++ physicalNewArgs, next, word, nextWitness,
    capturesAssembly.append
      (ClosureArgumentAssembly.ofConstructorArgsReady argumentsReady),
    invoked, nextState, resultRel, growth, capacity, binding⟩

end FirBlueprint.Targets.UnifiedFragment.ReuseClosureExtension
