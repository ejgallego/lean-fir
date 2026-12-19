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
pre-call count bound. The generated import supplies both IDs. Consumption
leaves the allocation cursor in place and the new witness retains the tables. -/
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
    {location : Location} {cell : HeapCell}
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
    (found : findCell? runtime.heap location = some cell)
    (live : cell.live = true)
    (objectEq : cell.object = .closure target.name parameterKinds.size captures)
    (owned : 0 < cell.rc ∨ cell.persistent = true)
    (capturesLive : ∀ l, Value.object (.heap l) ∈ captures.toList →
      ∃ c, findCell? runtime.heap l = some c ∧ c.live = true)
    (bounds : ∀ loc c, findCell? runtime.heap loc = some c → c.live = true →
      c.rc + (captures.toList.countP fun v => match v with
        | .object (.heap l) => l == loc
        | _ => false) < UInt32.size)
    (aligned : ClosureAllocationsAbiAligned context.program witness)
    (dispatch : witness.closureDispatch = sm.closureDispatch)
    (descriptors : witness.closureDescriptors = sm.closureDescriptors)
    (size : sm.runtimeOperations.size ≤ UInt32.size)
    (state : ExecutionState provider runtime initial witness
      ((ClosureLayout.ofCaptures
        (parameterKinds.extract 0 (captures.size + site.argumentKinds.size))).allocationBytes +
        reserve)) :
    ∃ (consumed : RuntimeState) (next : Wasm.Store Host) (updated : Wasm.Locals)
        (nextWitness : RefinementWitness),
      Fir.LeanIR.Impure.takeClosureApplication runtime location =
        .ok (consumed, target.name, parameterKinds.size, captures) ∧
      consumed.nextLocation = runtime.nextLocation ∧
      nextWitness.closureDispatch = sm.closureDispatch ∧
      nextWitness.closureDescriptors = sm.closureDescriptors ∧
      ExecutionState provider
        (semanticClosureResult consumed target.name parameterKinds.size (captures ++ site.semanticArgs))
        next nextWitness reserve ∧
      ClosureAllocationsAbiAligned context.program nextWitness ∧
      witness.Extends nextWitness ∧
      HeaderCapacityTransport initial.host.runtime.heap next.host.runtime.heap witness ∧
      ∀ (externals : ExternalImpl) (continuation : LCNF.Code .impure),
        FirTalos.Concrete.CallLetStepSimulates context sf module.wasmModule hosts.env
          externals decl continuation code runtime
          (semanticClosureResult consumed target.name parameterKinds.size (captures ++ site.semanticArgs))
          sourceEnv (.object (.heap consumed.nextLocation)) initial next locals updated
          resultIndex witness nextWitness := by
  obtain ⟨⟨consumed, taken⟩, capacity⟩ :=
    closureApplication_ready found live objectEq owned capturesLive (.of_bound bounds)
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
  obtain ⟨next, updated, nextWitness, post, abi, extendsWitness, frame, sim⟩ :=
    compiledUnderapplication_dispatch spec site compiled adaptedCode selectedTarget parameters
      under heapResult argumentsRefine sourceClosure resultFound resultValid envRelated found
      live objectEq capacity taken aligned targetOk descriptorOk state
  exact ⟨consumed, next, updated, nextWitness, taken, cursor,
    extendsWitness.closureDispatch.trans dispatch,
    extendsWitness.closureDescriptors.trans descriptors,
    post, abi, extendsWitness, frame, sim⟩


end FirBlueprint.Targets.UnifiedFragment.ReuseClosureExtension
