import FirBlueprint.Targets.GeneratedUnderapplicationDispatch
import FirBlueprint.Targets.PapSourceStep
import FirBlueprint.Targets.PapCompileInversion
import FirBlueprint.Targets.PapArgumentFold
import FirBlueprint.Targets.PapParameterKinds
import FirBlueprint.Targets.PapAdaptation
import FirBlueprint.Targets.PapInstalledIds
import FirBlueprint.Targets.PapResultSlot
import FirBlueprint.Targets.PapBodyWp

open Lean Lean.Compiler Fir.Wasm Fir.Wasm.Concrete Fir.LeanIR.Impure
open FirTalos FirTalos.Concrete FirTalos.Correctness

namespace FirBlueprint.Targets.UnifiedFragment.ReuseClosureExtension


open private targetLookupOfId descriptorLookupOfId
  from FirBlueprint.Targets.UnifiedUnderapplicationDispatch

/-- Execute a compiled partial-application let whose captured parameters have
ordinary physical lanes. The compiler's argument fold and adapted import
supply the operands and the two installed IDs. The new descriptor refines
the target prefix so it can be used by a subsequent call. -/
theorem compiledPap_dispatch
    {program : Fir.LeanIR.ImpureProgram} {context : Fir.Wasm.Context}
    {sourceCode : LCNF.Code .impure} {sm : Fir.Wasm.Module} {sf : Fir.Wasm.Function}
    {module : AdaptedModule} {hosts : FirTalos.Concrete.ResolvedHosts}
    (spec : ConcreteSupportedFunction program context sourceCode sm sf module hosts)
    {labels : LabelContext} {target : LCNF.Decl .impure} {pap : LCNF.LetDecl .impure}
    {env : Env} {fixed : Array (LCNF.Arg .impure)} {captures : Array Value}
    {provider : ConcreteExternalImpl} {runtime : RuntimeState}
    {initial : Wasm.Store Host} {locals : Wasm.Locals} {witness : RefinementWitness}
    {papKind : AbiKind} {fields : Array AbiKind} {reserve : Nat}
    {papSource argCode : List Fir.Wasm.Instruction} {papCode : Wasm.Program}
    (producer : pap.value = .pap target.name fixed)
    (targetFound : context.program.findDecl? target.name = some target)
    (compiled : compileLetValue context pap = .ok papSource)
    (adapted : instructions sm sf labels papSource = .ok papCode)
    (kindEq : checkedAbiKind pap.type = .ok papKind)
    (resultCompiled : getLocal context pap.fvarId = .ok (.localGet pap.fvarId, papKind))
    (heapResult : papKind = .object ∨ papKind = .tobject)
    (regular : ∀ p ∈ target.params.extract 0 fixed.size, ∃ k, checkedAbiKind? p.type = .ok (some k))
    (ordinary : compileArgs context fixed = .ok (argCode, fields))
    (evaluated : evalArgs env fixed = .ok captures)
    (arityFits : target.params.size < UInt32.size)
    (refines : ∀ params, declarationParameterKinds? context.program target = some params →
      kindsRefine fields (params.extract 0 fields.size) = true)
    (lengths : (functionBindings sf).length = locals.params.length + locals.locals.length)
    (envRelated : EnvLocalsRelated witness (functionBindings sf) env locals)
    (aligned : ClosureAllocationsAbiAligned context.program witness)
    (dispatch : witness.closureDispatch = sm.closureDispatch)
    (descriptors : witness.closureDescriptors = sm.closureDescriptors)
    (size : sm.imports.size ≤ UInt32.size)
    (state : ExecutionState provider runtime initial witness
      ((ClosureLayout.ofCaptures fields).allocationBytes + reserve)) :
    let allocated := semanticClosureResult runtime target.name target.params.size captures
    ∃ (index : Nat) (next : Wasm.Store Host) (updated : Wasm.Locals)
        (nextWitness : RefinementWitness),
      findFVar? (functionBindings sf) pap.fvarId = some index ∧
      (functionBindings sf).length = updated.params.length + updated.locals.length ∧
      ExecutionState provider allocated next nextWitness reserve ∧
      ClosureAllocationsAbiAligned context.program nextWitness ∧
      witness.Extends nextWitness ∧
      EnvLocalsRelated nextWitness (functionBindings sf)
        (bind env pap.fvarId (.object (.heap runtime.nextLocation))) updated ∧
      HeaderCapacityTransport initial.host.runtime.heap next.host.runtime.heap witness ∧
      ∀ (externals : ExternalImpl) (continuation : LCNF.Code .impure),
        FirTalos.Concrete.CallLetStepSimulates context sf module.wasmModule hosts.env
          externals pap continuation papCode runtime allocated env
          (.object (.heap runtime.nextLocation)) initial next locals updated
          index witness nextWitness := by
  obtain ⟨callee, kind, emitted, actual, lookupTarget, kindAt, under, partialOk, generated⟩ :=
    papCompile_invert producer compiled
  cases Option.some.inj (targetFound.symm.trans lookupTarget)
  cases Except.ok.inj (kindEq.symm.trans kindAt)
  obtain ⟨params, checked, known, paramSize⟩ := papParameters_of_partial partialOk
  have same := papArguments_regular partialOk checked under.le paramSize regular
  cases Except.ok.inj (ordinary.symm.trans same)
  rw [generated] at adapted
  obtain ⟨prefixCode, id, argsAdapted, call, codeEq⟩ := papAdapt_invert adapted
  have lowered := LazyCacheGeneratedEnvironment.lower_of_lowerSupported spec.lowered
  obtain ⟨tid, did, targetId, descriptorId⟩ :=
    papIds_of_call lowered call dispatch descriptors size
  rw [state.tables.dispatch] at targetId
  rw [← state.tables.descriptors] at descriptorId
  have related : FirTalos.Concrete.StateRelated sf runtime env initial locals witness :=
    ⟨state.related, state.clear, envRelated⟩
  obtain ⟨physical, ready, _, operands⟩ :=
    constructorArgsReady_of_compileArgs spec.localsAligned ordinary argsAdapted evaluated related
  have count : fields.size = fixed.size :=
    (show captures.size = fields.size by simpa using operands.semanticLength).symm.trans
      (evalArgs_size_of_ok evaluated)
  obtain ⟨next, word, nextWitness, invoke, post, result, extension, frame, binding⟩ :=
    partialApply_preservesExecutionState state heapResult operands
      (count.symm ▸ under) arityFits targetId (targetLookupOfId targetId)
      descriptorId (descriptorLookupOfId descriptorId)
  obtain ⟨index, found, resultAt, _, write⟩ := papResult_slot spec resultCompiled lengths
  obtain ⟨updated, resultSet, preserved⟩ := write word
  have bound := related.bindAfter extension post.related post.clear found resultAt result resultSet
  have abi : ClosureAllocationsAbiAligned context.program nextWitness := by
    rw [binding]
    exact aligned.bindClosure ⟨target, params, targetFound, known, paramSize.symm, refines _ known⟩
  refine ⟨index, next, updated, nextWitness, found, lengths.trans preserved.symm,
    post, abi, extension, bound.2.2, frame, ?_⟩
  intro externals continuation
  have fewer : captures.size < target.params.size := by
    rw [evalArgs_size_of_ok evaluated]
    exact under
  refine ⟨papSource_step producer evaluated targetFound fewer externals continuation,
    related, bound, ?_⟩
  rw [codeEq]
  rw [← count] at call
  exact papBody_wp spec call (ClosureArgumentAssembly.ofConstructorArgsReady ready) invoke resultSet


end FirBlueprint.Targets.UnifiedFragment.ReuseClosureExtension
