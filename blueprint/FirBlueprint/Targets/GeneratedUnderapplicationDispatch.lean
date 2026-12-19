import FirBlueprint.Targets.ClosureAddresses
import FirBlueprint.Targets.PapEntry
import FirBlueprint.Targets.ClosureReadiness
import FirBlueprint.Targets.ClosureLowerTables
import FirBlueprint.Targets.ClosureImportOrigin
import FirBlueprint.Targets.ClosureTableSizes
import FirBlueprint.Targets.ClosureStaticCall
import FirBlueprint.Targets.ClosureTakeFrame

open Lean Lean.Compiler Fir.Wasm Fir.Wasm.Concrete Fir.LeanIR.Impure
open FirTalos FirTalos.Concrete FirTalos.Correctness

namespace FirBlueprint.Targets.UnifiedFragment.ReuseClosureExtension


/-- Execute an underapplied let using the compiler's installed tables and a
successful source take. The generated import supplies both IDs. Consumption
leaves the allocation cursor in place. Both rows refer only to earlier
cells. The new witness retains the tables. -/
theorem generatedUnderapplication_dispatch
    {program : Fir.LeanIR.ImpureProgram} {context : Fir.Wasm.Context}
    {sourceCode : LCNF.Code .impure} {sm : Fir.Wasm.Module} {sf : Fir.Wasm.Function}
    {module : AdaptedModule} {hosts : FirTalos.Concrete.ResolvedHosts}
    (spec : ConcreteSupportedFunction program context sourceCode sm sf module hosts)
    {labels : LabelContext} {target : LCNF.Decl .impure}
    {decl : LCNF.LetDecl .impure} {sourceEnv : Env}
    (site : SaturatedClosureCallSite context decl sourceEnv)
    {parameterKinds : Array AbiKind} {resultIndex : Nat}
    {source : List Fir.Wasm.Instruction} {code : Wasm.Program}
    (compiled : compileLetValue context decl = .ok source)
    (adaptedCode : instructions sm sf labels source = .ok code)
    {provider : ConcreteExternalImpl} {runtime : RuntimeState}
    {initial : Wasm.Store Host} {locals : Wasm.Locals} {witness : RefinementWitness}
    {location : Location} {consumed : RuntimeState}
    {captures : Array Value} {reserve : Nat}
    (selectedTarget : target ∈ (context.closureCandidates?.getD context.program.decls).toList)
    (parameters : declarationParameterKinds? context.program target = some parameterKinds)
    (under : captures.size + site.argumentKinds.size < parameterKinds.size)
    (heapResult : site.resultKind = .object ∨ site.resultKind = .tobject)
    (argumentsRefine : kindsRefine site.argumentKinds
      (parameterKinds.extract captures.size (captures.size + site.argumentKinds.size)) = true)
    (sourceClosure : site.sourceClosure = .object (.heap location))
    (resultFound : findFVar? (functionBindings sf) decl.fvarId = some resultIndex)
    (resultValid : resultIndex < locals.params.length + locals.locals.length)
    (envRelated : EnvLocalsRelated witness (functionBindings sf) sourceEnv locals)
    (taken : takeClosureApplication runtime location =
      .ok (consumed, target.name, target.params.size, captures))
    (bounds : CaptureRoom runtime location captures)
    (aligned : ClosureAllocationsAbiAligned context.program witness)
    (dispatch : witness.closureDispatch = sm.closureDispatch)
    (descriptors : witness.closureDescriptors = sm.closureDescriptors)
    (size : sm.runtimeOperations.size ≤ UInt32.size)
    (state : ExecutionState provider runtime initial witness
      ((ClosureLayout.ofCaptures
        (parameterKinds.extract 0 (captures.size + site.argumentKinds.size))).allocationBytes +
        reserve)) :
    ∃ (next : Wasm.Store Host) (updated : Wasm.Locals)
        (nextWitness : RefinementWitness),
      consumed.nextLocation = runtime.nextLocation ∧
      (∀ l, Value.object (.heap l) ∈ (captures ++ site.semanticArgs).toList →
        l < consumed.nextLocation) ∧
      nextWitness.closureDispatch = sm.closureDispatch ∧
      nextWitness.closureDescriptors = sm.closureDescriptors ∧
      ExecutionState provider
        (semanticClosureResult consumed target.name parameterKinds.size (captures ++ site.semanticArgs))
        next nextWitness reserve ∧
      ClosureAllocationsAbiAligned context.program nextWitness ∧
      witness.Extends nextWitness ∧
      HeaderCapacityTransport initial.host.runtime.heap next.host.runtime.heap witness ∧
      updated.params.length + updated.locals.length =
        locals.params.length + locals.locals.length ∧
      ∀ (externals : ExternalImpl) (continuation : LCNF.Code .impure),
        FirTalos.Concrete.CallLetStepSimulates context sf module.wasmModule hosts.env
          externals decl continuation code runtime
          (semanticClosureResult consumed target.name parameterKinds.size (captures ++ site.semanticArgs))
          sourceEnv (.object (.heap consumed.nextLocation)) initial next locals updated
          resultIndex witness nextWitness := by
  rw [← declarationParameterKinds?_size_of_some parameters] at taken
  obtain ⟨cell, found, live, objectEq, _⟩ := takeClosure_cases taken
  have capacity := saturated_capture_capacity found bounds
  obtain ⟨cursor, _⟩ := closureTake_frame taken
  obtain ⟨id, call⟩ := underapplication_callIndex spec site compiled adaptedCode
    selectedTarget parameters under heapResult argumentsRefine resultFound
  have lowered := LazyCacheGeneratedEnvironment.lower_of_lowerSupported spec.lowered
  obtain ⟨operations, targets, fields⟩ := closureTables_of_lower
    (names := none) (program := program) lowered
  have member := runtimeOperation_of_callIndex lowered call
  rw [← operations] at member
  obtain ⟨targetCount, fieldCount⟩ := closureTableSizes_le sm.runtimeOperations
  have table := dispatch.trans targets
  have descriptorsEq := descriptors.trans fields
  obtain ⟨targetId, descriptorId, targetOk, descriptorOk⟩ :=
    closureIds_of_operation member table descriptorsEq
      (by rw [table]; exact targetCount.trans size)
      (by rw [descriptorsEq]; exact fieldCount.trans size)
  obtain ⟨next, updated, nextWitness, post, abi, extendsWitness, frame, width, sim⟩ :=
    compiledUnderapplication_dispatch spec site compiled adaptedCode selectedTarget parameters
      under heapResult argumentsRefine sourceClosure resultFound resultValid envRelated found
      live objectEq capacity taken aligned targetOk descriptorOk state
  have fixed := closureCapturesBeforeNext state.related.heap found live objectEq
  have supplied := heapArgumentsBeforeNext state.related.heap envRelated site.argumentsEvaluated
  refine ⟨next, updated, nextWitness, cursor, ?_,
    extendsWitness.closureDispatch.trans dispatch,
    extendsWitness.closureDescriptors.trans descriptors,
    post, abi, extendsWitness, frame, width, sim⟩
  intro l mem
  rw [Array.toList_append, List.mem_append] at mem
  rw [cursor]
  exact mem.elim (fixed l) (supplied l)


end FirBlueprint.Targets.UnifiedFragment.ReuseClosureExtension
