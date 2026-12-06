import FirBlueprint.Targets.UnifiedFragmentValues

open Lean Lean.Compiler Fir.Wasm Fir.Wasm.Concrete Fir.LeanIR.Impure
open FirTalos FirTalos.Concrete FirTalos.Correctness
open FirBlueprint.Contracts.UnifiedFragment
open FirBlueprint.Targets (NatArgument)

namespace FirBlueprint.Targets.UnifiedFragment

open FirBlueprint.Targets.ArrayFragment (ArrayExternalBudget ArrayArguments externErases arrayExternalProvider)
open private natRequest declarationRequest from FirBlueprint.Targets.UnifiedFragmentExecution
open private FirBlueprint.Targets.ScalarFragment.scalarObjectOperand from FirBlueprint.Targets.ScalarFragmentUniversalPreservation
open private FirBlueprint.Targets.ArrayFragment.TypedArguments
  FirBlueprint.Targets.ArrayFragment.TypedArguments.nil
  FirBlueprint.Targets.ArrayFragment.TypedArguments.object
  FirBlueprint.Targets.ArrayFragment.TypedArguments.erased
  FirBlueprint.Targets.ArrayFragment.TypedArguments.decode
  FirBlueprint.Targets.ArrayFragment.TypedArguments.objects
  FirBlueprint.Targets.ArrayFragment.TypedArguments.request
  FirBlueprint.Targets.ArrayFragment.arrayRequest
  from FirBlueprint.Targets.ArrayFragmentPreservation
open private validationExternals from Fir.Validation.LCNF

private theorem externalKinds {program entry decl data op actual}
    (src : UnifiedProgram program entry) (mem : decl ∈ program.decls.toList)
    (external : decl.value = .extern data) (name : UnifiedExternal.ofName decl.name = some op)
    (matchDecl : ExternalOperationMatchesDeclaration actual decl) :
    declarationParameterKinds? program decl = some op.params ∧
    effectiveDeclarationResultKind? decl = some op.resultKind ∧
    actual.signature = op.signature := by
  obtain ⟨selected, imp, chosen, imported, _, sig, _, params, result⟩ :=
    unifiedExternalImport src mem external
  obtain rfl := Option.some.inj (chosen.symm.trans name)
  exact ⟨params, result, (Except.ok.inj (matchDecl.signature.symm.trans
    (externalImport_metadata imported).2.2)).trans sig⟩

theorem ValueRun.naturalExternal {program entry ctx scope decl targetDecl args declared kind symbolic fn labels
    tape code runtime env st ls w leftV rightV left right reserve op data target hosts}
    (src : UnifiedProgram program entry) (ctxProg : ctx.program = program)
    (layout : LocalLayoutAligned ctx fn) (align : ConcreteStructuredValidationLocalsAgree ctx scope)
    (found : program.findDecl? targetDecl.name = some targetDecl)
    (binder : decl.value = .fap targetDecl.name args) (ann : unifiedAbi? decl.type = some declared)
    (admit : checkLet program scope declared decl.value = true) (chosen : supportedLetDeclKind? program scope decl = some kind)
    (compiled : compileLetValue ctx decl = .ok tape) (adapted : instructions symbolic fn labels tape = .ok code)
    (evaluated : evalArgs env args = .ok #[leftV,rightV])
    (external : targetDecl.value = .extern data) (name : NatOperation.ofName targetDecl.name = some op)
    (leftArg : NatArgument runtime leftV left) (rightArg : NatArgument runtime rightV right)
    (calls : ConcreteExternalCallsAligned program symbolic target hosts) (valid : hosts.env.Satisfies target.wasmModule hosts.spec)
    (state : ExecutionState unifiedProvider runtime st w (naturalBytes (NatOperation.evaluate op left right) + reserve))
    (frame : LocalFrame fn w env ls) :
    ValueRun target.wasmModule hosts code st ls w
      (semanticExternalRuntimeAfter (natRequest targetDecl leftV rightV) runtime (naturalResponse runtime (NatOperation.evaluate op left right)))
      kind (naturalResponse runtime (NatOperation.evaluate op left right)).value reserve := by
  have mem := Array.mem_toList_iff.mpr (Array.mem_of_find?_eq_some found)
  obtain ⟨ps, _, _, _, psEq, res, idx, rfl, ready, prs⟩ := namedCallArguments ctxProg layout align
    found binder ann admit chosen compiled adapted evaluated ⟨state.related, state.clear, frame.related⟩
  obtain ⟨actual, rk, imp, nm, matched, rkEq, im, hi, contract, paramCount, resultCount⟩ := calls found ⟨_, external⟩ idx
  have recognized : UnifiedExternal.ofName targetDecl.name = some (.nat op) := by
    simp [UnifiedExternal.ofName, name, Option.orElse]
  obtain ⟨p, q, sig⟩ := externalKinds src mem external recognized matched
  obtain rfl := Option.some.inj (psEq.symm.trans p)
  obtain rfl := Option.some.inj (res.symm.trans q)
  have eq : rk = op.resultKind := by
    simpa [sig, UnifiedExternal.signature, UnifiedExternal.resultKind] using congrArg Array.toList rkEq.symm
  subst rk
  cases prs with | cons a rest =>
    cases rest with | cons b last =>
      cases last
      obtain ⟨l, rfl, lrel⟩ := FirBlueprint.Targets.ScalarFragment.scalarObjectOperand a
      obtain ⟨r, rfl, rrel⟩ := FirBlueprint.Targets.ScalarFragment.scalarObjectOperand b
      have request : actual.request #[leftV,rightV] = natRequest targetDecl leftV rightV := by
        simp [FirTalos.ExternalOperation.request, natRequest, declarationRequest, matched.name, matched.paramTypes, matched.resultType]
      obtain ⟨_, _, _, ext, ran, next, repr⟩ := naturalExternalHostStep actual (nm ▸ name)
        (by simpa [sig, UnifiedExternal.signature, UnifiedExternal.params] using matched.paramTypesSize)
        (congrArg Signature.params sig) state lrel rrel leftArg rightArg
      rw [request] at next
      exact ValueRun.host ready frame.empty im valid hi contract
        (by simpa [sig, UnifiedExternal.signature, UnifiedExternal.params] using paramCount)
        resultCount ran ext next (physicalOfLane_related repr)

private theorem typedObjectArguments {w : RefinementWitness} {physicals : List Wasm.Value}
    {values : List Value} (n : Nat)
    (args : ConstructorArgumentsRelated w (List.replicate n .tobject) physicals values) :
    ∃ (lanes : List LaneValue), physicals = lanes.map physicalOfLane ∧
      FirBlueprint.Targets.ArrayFragment.TypedArguments w (List.replicate n .tobject) lanes values := by
  induction n generalizing physicals values with
  | zero =>
    cases args
    exact ⟨[], rfl, FirBlueprint.Targets.ArrayFragment.TypedArguments.nil⟩
  | succ n ih =>
    rw [List.replicate_succ] at args ⊢
    cases args with
    | cons head tail =>
      obtain ⟨word, rfl, repr⟩ := FirBlueprint.Targets.ScalarFragment.scalarObjectOperand head
      obtain ⟨lanes, rfl, rest⟩ := ih tail
      exact ⟨.word32 word :: lanes, rfl, FirBlueprint.Targets.ArrayFragment.TypedArguments.object repr rest⟩

private theorem typedArrayArguments {w : RefinementWitness} {physicals : List Wasm.Value}
    {values : List Value} (op : ArrayOperation)
    (args : ConstructorArgumentsRelated w (UnifiedExternal.array op).params.toList physicals values) :
    ∃ (lanes : List LaneValue), physicals = lanes.map physicalOfLane ∧
      FirBlueprint.Targets.ArrayFragment.TypedArguments w (UnifiedExternal.array op).params.toList lanes values ∧
      ArrayArguments w true lanes values := by
  have kinds : (UnifiedExternal.array op).params.toList = .erased :: List.replicate op.objectArity .tobject := by
    simp [UnifiedExternal.params]
  rw [kinds] at args ⊢
  cases args with
  | cons head tail =>
    cases head with
    | word32 repr =>
      cases repr
      obtain ⟨lanes, rfl, typed⟩ := typedObjectArguments op.objectArity tail
      refine ⟨.word32 Word32.zero :: lanes, rfl,
        FirBlueprint.Targets.ArrayFragment.TypedArguments.erased typed, ?_⟩
      exact .erased (FirBlueprint.Targets.ArrayFragment.TypedArguments.objects typed)
    | word64 repr => cases repr
    | float32Bits repr => cases repr
    | float64Bits repr => cases repr

private theorem arrayName_notNat {name : Name} {op : ArrayOperation}
    (named : ArrayOperation.ofName name = some op) : NatOperation.ofName name = none := by
  unfold ArrayOperation.ofName at named
  split at named
  · rename_i h; rw [beq_iff_eq.mp h]; rfl
  · split at named
    · rename_i h; rw [beq_iff_eq.mp h]; rfl
    · split at named
      · rename_i h; rw [beq_iff_eq.mp h]; rfl
      · split at named
        · rename_i h; rw [beq_iff_eq.mp h]; rfl
        · contradiction

/-- An array import consumes exactly the reservation specified by its verified
source operation and preserves the continuation's closure tables. -/
private theorem arrayExternalHostStep (operation : FirTalos.ExternalOperation)
    {op : ArrayOperation} (name : ArrayOperation.ofName operation.name = some op)
    (arity : operation.paramTypes.size = operation.signature.params.size)
    {runtime response cost values initial w reserve lanes}
    (step : ArrayExternalBudget runtime operation.name values response cost)
    (state : ExecutionState unifiedProvider runtime initial w (cost + reserve))
    (typed : FirBlueprint.Targets.ArrayFragment.TypedArguments w operation.signature.params.toList lanes values.toList)
    (arguments : ArrayArguments w true lanes values.toList) :
    ∃ after physical next, w.Extends next ∧
      (externalFn operation .tobject).invoke initial (lanes.map physicalOfLane) = .Return [physical] after ∧
      ExecutionState unifiedProvider (semanticExternalRuntimeAfter (operation.request values) runtime response)
        after next reserve ∧ PhysicalValueRel next .tobject physical response.value := by
  have noNat := arrayName_notNat name
  have notAdd : operation.name ≠ ``Nat.add := by
    intro eq
    rw [eq] at noNat
    cases noNat
  have erases : externErases operation.name = true := by simp [externErases, notAdd]
  obtain ⟨rsp, next, _, semantic, concrete, post, _, rest⟩ :=
    step.refines state.related (erases ▸ arguments) operation.paramTypes operation.resultType
      operation.signature.params (fun eq => (notAdd eq).elim)
      state.budget (Nat.le_add_right ..)
  have installed : initial.host.externals.call (concreteExternalRequest operation .tobject lanes.toArray)
      initial.host.runtime = .ok rsp := by
    rw [state.installed]
    simpa [unifiedProvider, noNat, concreteExternalRequest,
      FirBlueprint.Targets.ArrayFragment.arrayRequest] using concrete
  obtain ⟨invoked, _, related, repr⟩ := externalStep_of_refines operation .tobject initial
    (lanes.map physicalOfLane) lanes values w runtime validationExternals next rsp response
    (FirBlueprint.Targets.ArrayFragment.TypedArguments.decode typed 0) state.related
    (FirBlueprint.Targets.ArrayFragment.TypedArguments.request typed operation .tobject arity Array.toArray_toList.symm)
    installed semantic post
  refine ⟨_, _, next, post.witnessExtension, invoked, ⟨related, ?_, state.installed, rfl, ?_, ?_⟩, repr⟩
  · exact step.fields state.objects operation.paramTypes operation.resultType
  · exact ⟨post.witnessExtension.closureDispatch.trans state.tables.dispatch,
      state.tables.descriptors.trans post.witnessExtension.closureDescriptors.symm⟩
  · change rsp.heap.AddressSpaceBudget reserve
    simpa using rest

theorem ValueRun.arrayExternal {program entry ctx scope decl targetDecl args declared kind symbolic fn labels
    tape code runtime env st ls w values response cost reserve op data target hosts}
    (src : UnifiedProgram program entry) (ctxProg : ctx.program = program)
    (layout : LocalLayoutAligned ctx fn) (align : ConcreteStructuredValidationLocalsAgree ctx scope)
    (found : program.findDecl? targetDecl.name = some targetDecl)
    (binder : decl.value = .fap targetDecl.name args) (ann : unifiedAbi? decl.type = some declared)
    (admit : checkLet program scope declared decl.value = true) (chosen : supportedLetDeclKind? program scope decl = some kind)
    (compiled : compileLetValue ctx decl = .ok tape) (adapted : instructions symbolic fn labels tape = .ok code)
    (evaluated : evalArgs env args = .ok values)
    (external : targetDecl.value = .extern data) (name : ArrayOperation.ofName targetDecl.name = some op)
    (step : ArrayExternalBudget runtime targetDecl.name values response cost)
    (calls : ConcreteExternalCallsAligned program symbolic target hosts) (valid : hosts.env.Satisfies target.wasmModule hosts.spec)
    (state : ExecutionState unifiedProvider runtime st w (cost + reserve)) (frame : LocalFrame fn w env ls) :
    ValueRun target.wasmModule hosts code st ls w
      (semanticExternalRuntimeAfter (declarationRequest targetDecl values) runtime response)
      kind response.value reserve := by
  have mem := Array.mem_toList_iff.mpr (Array.mem_of_find?_eq_some found)
  obtain ⟨ps, _, _, _, psEq, res, idx, rfl, ready, prs⟩ := namedCallArguments ctxProg layout align
    found binder ann admit chosen compiled adapted evaluated ⟨state.related, state.clear, frame.related⟩
  obtain ⟨actual, rk, imp, nm, matched, rkEq, im, hi, contract, paramCount, resultCount⟩ := calls found ⟨_, external⟩ idx
  have noNat := arrayName_notNat name
  have recognized : UnifiedExternal.ofName targetDecl.name = some (.array op) := by
    simp [UnifiedExternal.ofName, name, noNat, Option.orElse]
  obtain ⟨p, q, sig⟩ := externalKinds src mem external recognized matched
  obtain rfl := Option.some.inj (psEq.symm.trans p)
  obtain rfl := Option.some.inj (res.symm.trans q)
  have eq : rk = .tobject := by
    simpa [sig, UnifiedExternal.signature, UnifiedExternal.resultKind] using congrArg Array.toList rkEq.symm
  subst rk
  obtain ⟨lanes, rfl, typed, arguments⟩ := typedArrayArguments op prs
  have request : actual.request values = declarationRequest targetDecl values := by
    simp [FirTalos.ExternalOperation.request, declarationRequest, matched.name, matched.paramTypes, matched.resultType]
  have typed' : FirBlueprint.Targets.ArrayFragment.TypedArguments w actual.signature.params.toList lanes values.toList := by
    rw [sig]
    exact typed
  have arrayStep : ArrayExternalBudget runtime actual.name values response cost := nm.symm ▸ step
  obtain ⟨_, _, _, ext, ran, next, repr⟩ :=
    arrayExternalHostStep actual (nm ▸ name) matched.paramTypesSize arrayStep state typed' arguments
  rw [request] at next
  have arity : imp.params.length = (lanes.map physicalOfLane).length := by
    rw [paramCount, sig]
    simpa only [UnifiedExternal.signature, Array.length_toList] using prs.physicalLength.symm
  exact ValueRun.host ready frame.empty im valid hi contract arity resultCount ran ext next repr

end FirBlueprint.Targets.UnifiedFragment
