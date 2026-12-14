import FirBlueprint.Targets.UnifiedReuseClosureExtension

open Lean Lean.Compiler Fir.Wasm Fir.Wasm.Concrete Fir.LeanIR.Impure
open FirTalos FirTalos.Concrete FirTalos.Correctness

namespace FirBlueprint.Targets.UnifiedFragment.ReuseClosureExtension

private theorem extract_zero_add_toList {α : Type} (xs : Array α) (a b : Nat) :
    (xs.extract 0 a).toList ++ (xs.extract a (a + b)).toList =
      (xs.extract 0 (a + b)).toList := by
  simp only [Array.toList_extract, List.extract_eq_take_drop, List.drop_zero,
    Nat.sub_zero, Nat.add_sub_cancel_left]
  have h1 : (xs.toList.take (a + b)).take a = xs.toList.take a := by
    rw [List.take_take, Nat.min_eq_left (Nat.le_add_right a b)]
  have h2 : (xs.toList.take (a + b)).drop a = (xs.toList.drop a).take b := by
    rw [List.drop_take, Nat.add_sub_cancel_left]
  rw [← h1, ← h2, List.take_append_drop]

private theorem clearFailure_eq_self_of_failure_none {store : Wasm.Store Host}
    (clear : store.host.failure? = none) :
    clearFailure store = store := by
  cases store
  rename_i host
  cases host
  simp_all [clearFailure]

/-- Composing the real adapted fixed-capture reads for an underapplied closure
with the partial-application host call preserves the unified execution frame,
retains the continuation reserve, and transports header capacities. -/
theorem underapplication_preservesExecutionState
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
    {store : Wasm.Store Host}
    {locals : Wasm.Locals}
    {witness : RefinementWitness}
    {application : ClosureApplication}
    {reserve : Nat}
    {target : LCNF.Decl .impure}
    {closureId : FVarId} {closureIndex : Nat} {address : Word32}
    {captureKinds argumentKinds parameterKinds : Array AbiKind}
    {captures newValues : Array Value}
    {physicalNewArgs : List Wasm.Value}
    {targetCaptures : Wasm.Program}
    {resultKind : AbiKind}
    {targetId descriptorId : UInt32}
    (closureFound :
      findFVar? (functionBindings sourceFunction) closureId = some closureIndex)
    (closureLocal : locals.get closureIndex =
      some (.i32 (UInt32.ofNat address.value)))
    (capturesAdapted : instructions sourceModule sourceFunction labels
      (Fir.Wasm.compileFixedClosureFields closureId target parameterKinds.size
        captures.size parameterKinds) = .ok targetCaptures)
    (applicationFound : store.host.closureApplication? = some application)
    (applicationRelated : ClosureApplicationRel witness application address
      target.name parameterKinds.size captureKinds captures)
    (captureKindsRefine : Fir.Wasm.kindsRefine captureKinds
      (parameterKinds.extract 0 captureKinds.size) = true)
    (newArguments : ConstructorArgumentsRelated witness argumentKinds.toList
      physicalNewArgs newValues.toList)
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
    ∃ (physicalCaptures : List Wasm.Value) (next : Wasm.Store Host)
      (word : Word32) (nextWitness : RefinementWitness),
      ClosureArgumentAssembly targetModule.wasmModule hosts.env targetCaptures
        physicalCaptures store locals ∧
      (partialApplyFn target.name parameterKinds.size
          (captures.size + argumentKinds.size)
          (parameterKinds.extract 0 (captures.size + argumentKinds.size)) resultKind).invoke
        store (physicalCaptures ++ physicalNewArgs) =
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
  have failureClear : clearFailure store = store :=
    clearFailure_eq_self_of_failure_none state.clear
  have rows :=
    ClosureCaptureRows.prefix applicationRelated.captureKindsSize captureKindsRefine
      captures.size (Nat.le_refl _)
  obtain ⟨physicalCaptures, capturesAssembly, capturesRelated⟩ :=
    rows.assembly_of_adapted spec rfl closureFound closureLocal
      (by simpa [Fir.Wasm.compileFixedClosureFields] using capturesAdapted)
      applicationFound applicationRelated rfl failureClear
  have capturesRelated' :
      ConstructorArgumentsRelated witness
        (parameterKinds.extract 0 captures.size).toList
        physicalCaptures captures.toList := by
    simpa [Array.toList_extract, List.extract_eq_take_drop] using capturesRelated
  have newArgumentsExpected :
      ConstructorArgumentsRelated witness
        (parameterKinds.extract captures.size (captures.size + argumentKinds.size)).toList
        physicalNewArgs newValues.toList :=
    newArguments.ofKindsRefine argumentsRefine
  have combinedOperands :
      ConstructorArgumentsRelated witness
        (parameterKinds.extract 0 (captures.size + argumentKinds.size)).toList
        (physicalCaptures ++ physicalNewArgs)
        (captures ++ newValues).toList := by
    rw [← extract_zero_add_toList parameterKinds captures.size argumentKinds.size,
      Array.toList_append]
    exact capturesRelated'.append newArgumentsExpected
  have combinedSize :
      (parameterKinds.extract 0 (captures.size + argumentKinds.size)).size =
        captures.size + argumentKinds.size := by
    rw [Array.size_extract]
    omega
  have combinedUnder :
      (parameterKinds.extract 0 (captures.size + argumentKinds.size)).size <
        parameterKinds.size := by
    rw [combinedSize]
    exact under
  obtain ⟨next, word, nextWitness, invoked, nextState, resultRel, growth, capacity, binding⟩ :=
    partialApply_preservesExecutionState state heapResult combinedOperands
      combinedUnder arityFits targetIdEq targetLookup descriptorIdEq descriptorLookup
  rw [combinedSize] at invoked
  exact ⟨physicalCaptures, next, word, nextWitness,
    capturesAssembly, invoked, nextState, resultRel, growth, capacity, binding⟩

end FirBlueprint.Targets.UnifiedFragment.ReuseClosureExtension
