import FirBlueprint.Targets.CompiledPapRcCall
import FirBlueprint.Targets.CompiledProjectionStep

open Lean Lean.Compiler Fir.Wasm Fir.Wasm.Concrete Fir.LeanIR.Impure
open FirTalos FirTalos.Concrete FirTalos.Correctness

namespace FirBlueprint.Targets.UnifiedFragment.ReuseClosureExtension

/-- Apply the result of an underapplication, saturating a projection
callback. Both calls use the same target and the same input ownership
budget. The resulting lookup identifies the projected argument across
all three rows. Heap references from the two captured rows stay live. -/
theorem compiledPap_rc_reapply
    {program : Fir.LeanIR.ImpureProgram} {context : Fir.Wasm.Context}
    {sourceCode : LCNF.Code .impure} {sm : Fir.Wasm.Module} {sf : Fir.Wasm.Function}
    {module : AdaptedModule} {hosts : FirTalos.Concrete.ResolvedHosts}
    (spec : ConcreteSupportedFunction program context sourceCode sm sf module hosts)
    {labels : LabelContext} {target : LCNF.Decl .impure} {pap : LCNF.LetDecl .impure}
    {env : Env} {fixed : Array (LCNF.Arg .impure)} {captures : Array Value}
    {provider : ConcreteExternalImpl} {runtime : RuntimeState}
    {initial : Wasm.Store Host} {locals : Wasm.Locals} {witness : RefinementWitness}
    {papKind : AbiKind} {fields : Array AbiKind} {reserve : Nat}
    {steps : List (Bool × Nat)} {owners : Nat} {k : LCNF.Code .impure} {code : Wasm.Program}
    (producer : pap.value = .pap target.name fixed)
    (targetFound : context.program.findDecl? target.name = some target)
    (kindEq : checkedAbiKind pap.type = .ok papKind)
    (resultCompiled : getLocal context pap.fvarId = .ok (.localGet pap.fvarId, papKind))
    (heapResult : papKind = .object ∨ papKind = .tobject)
    (row : PapOperands context target fixed env captures fields)
    (evaluated : evalArgs env fixed = .ok captures)
    (arityFits : target.params.size < UInt32.size)
    {decl : LCNF.LetDecl .impure} {args : Array (LCNF.Arg .impure)}
    {newCode : List Fir.Wasm.Instruction}
    {params newKinds : Array AbiKind} {callKind : AbiKind} {values : Array Value}
    {names : Option (Array Name)}
    (parameters : declarationParameterKinds? context.program target = some params)
    (fixedRefine : kindsRefine fields (params.extract 0 fields.size) = true)
    (candidates : context.closureCandidates? = names.map fun ns =>
      context.program.decls.filter fun d => ns.contains d.name)
    (allowed : names.elim True (fun ns => ns.contains target.name = true))
    (call : decl.value = .fvar pap.fvarId args)
    (nonempty : args.isEmpty = false)
    {last : LCNF.LetDecl .impure} {lastArgs : Array (LCNF.Arg .impure)}
    {lastKinds : Array AbiKind} {lastCode : List Fir.Wasm.Instruction}
    {lastValues : Array Value} {lastKind : AbiKind}
    (adapted : CodeAdapted context sm sf labels
      (.let pap (rcPrefix pap.fvarId steps (.let decl (.let last k)))) code)
    (balance : rcBalance 1 steps = some owners)
    (callKindEq : checkedAbiKind decl.type = .ok callKind)
    (callSlot : getLocal context decl.fvarId = .ok (.localGet decl.fvarId, callKind))
    (heapCall : callKind = .object ∨ callKind = .tobject)
    (newCompiled : compileArgs context args = .ok (newCode, newKinds))
    (arguments : evalArgs (bind env pap.fvarId (.object (.heap runtime.nextLocation))) args =
      .ok values)
    (under : captures.size + newKinds.size < params.size)
    (newRefine : kindsRefine newKinds
      (params.extract captures.size (captures.size + newKinds.size)) = true)
    (again : last.value = .fvar decl.fvarId lastArgs)
    (positive : lastArgs.isEmpty = false)
    (lastKindEq : checkedAbiKind last.type = .ok lastKind)
    (lastSlot : getLocal context last.fvarId = .ok (.localGet last.fvarId, lastKind))
    (lastCompiled : compileArgs context lastArgs = .ok (lastCode, lastKinds))
    (lastEvaluated : evalArgs (bind (bind env pap.fvarId (.object (.heap runtime.nextLocation)))
      decl.fvarId (.object (.heap (runtime.nextLocation + 1)))) lastArgs = .ok lastValues)
    (saturated : (captures ++ values).size + lastKinds.size = params.size)
    (lastRefine : kindsRefine lastKinds (params.extract (captures ++ values).size params.size) = true)
    {id : FVarId} {res : AbiKind}
    (caches : context.cachedDeclarations = cachedDeclarationNames context.program)
    (projection : target.value = .code (.return id))
    (effective : effectiveDeclarationResultKind? target = some res)
    (result : res.refines lastKind = true)
    (safe : ∀ kind, findLocalKind? (semanticParameterLocalKinds target.params.toList
      params.toList) id = some kind → kind.refines res = true ∨
        (lastKind.isObjectLike = true → lastKind = .tobject))
    (room : EnlargedRoom runtime owners captures values)
    (lengths : (functionBindings sf).length = locals.params.length + locals.locals.length)
    (envRelated : EnvLocalsRelated witness (functionBindings sf) env locals)
    (aligned : ClosureAllocationsAbiAligned context.program witness)
    (dispatch : witness.closureDispatch = sm.closureDispatch)
    (descriptors : witness.closureDescriptors = sm.closureDescriptors)
    (size : sm.imports.size ≤ UInt32.size)
    (state : ExecutionState provider runtime initial witness
      ((ClosureLayout.ofCaptures fields).allocationBytes +
        ((ClosureLayout.ofCaptures (params.extract 0 (captures.size + newKinds.size))).allocationBytes +
          reserve))) :
    let middleEnv := bind env pap.fvarId (.object (.heap runtime.nextLocation))
    let nextEnv := bind middleEnv decl.fvarId (.object (.heap (runtime.nextLocation + 1)))
    ∃ (value : Value) (calleeEnv : Env) (rest : Wasm.Program) (final : RuntimeState)
        (next : Wasm.Store Host) (updated : Wasm.Locals) (nextWitness : RefinementWitness),
      let finalEnv := bind nextEnv last.fvarId value
      bindParams target.params (captures ++ values ++ lastValues) = .ok calleeEnv ∧
      lookup calleeEnv id = some value ∧
      (∃ (i : Nat) (param : LCNF.Param .impure), target.params[i]? = some param ∧ param.fvarId = id ∧
        (captures ++ values ++ lastValues)[i]? = some value) ∧
      (∀ l, Value.object (.heap l) ∈ (captures ++ values).toList →
        ∃ c, findCell? final.heap l = some c ∧ c.live = true) ∧
      final.nextLocation = runtime.nextLocation + 2 ∧
      ExecutionState provider final next nextWitness reserve ∧
      ClosureAllocationsAbiAligned context.program nextWitness ∧
      nextWitness.closureDispatch = sm.closureDispatch ∧
      nextWitness.closureDescriptors = sm.closureDescriptors ∧
      witness.Extends nextWitness ∧
      HeaderCapacityTransport initial.host.runtime.heap next.host.runtime.heap witness ∧
      FirTalos.Concrete.StateRelated sf final finalEnv next updated nextWitness ∧
      CodeAdapted context sm sf labels k rest ∧
      ∀ (externals : ExternalImpl),
        (ExecSteps externals (steps.length + 8)
          { program := context.program, control := .code (.let pap (rcPrefix pap.fvarId steps (.let decl (.let last k))))
            env, runtime }
          { program := context.program, control := .code k, env := finalEnv, runtime := final }) ∧
        ∀ tail Q,
          FirTalos.Concrete.CodeWP context sm sf labels module.wasmModule hosts.env
            final finalEnv k rest next updated nextWitness tail Q →
          FirTalos.Concrete.CodeWP context sm sf labels module.wasmModule hosts.env
            runtime env (.let pap (rcPrefix pap.fvarId steps (.let decl (.let last k))))
            code
            initial locals witness tail Q := by
  obtain ⟨refs, bound⟩ := room.first (heapArgumentsBeforeNext state.related.heap envRelated evaluated)
  obtain ⟨tailCode, before, store, frame, w, _, _, ⟨after, taken, same⟩, ready, hit, cursor,
      callState, abi, tables, desc, grew, firstFrame, width, related, tailAdapted, firstRun⟩ :=
    compiledPap_rc_underapply spec producer targetFound kindEq resultCompiled heapResult row
      evaluated arityFits parameters fixedRefine candidates allowed call nonempty adapted
      balance callKindEq callSlot heapCall newCompiled arguments under newRefine refs bound
      lengths envRelated aligned dispatch descriptors size state
  obtain ⟨live, capacity⟩ := ready.mp room
  obtain ⟨value, calleeEnv, rest, next, updated, binding, read, position, post,
      stepFrame, shared, adaptedTail, run⟩ :=
    compiledProjection_step spec targetFound parameters candidates allowed again positive
      tailAdapted lastKindEq lastSlot caches projection effective result safe lastCompiled
      lastEvaluated saturated lastRefine (lookup_bind_self _ _ _) hit rfl rfl taken capacity
      width related.2.2 abi callState
  refine ⟨value, calleeEnv, rest, after, next, updated, w, binding, read, position, ?_,
    (closureTake_frame taken).1.trans cursor, post, abi, tables, desc, grew,
    HeaderCapacityTransport.transAcross firstFrame (WitnessTransport.ofExtension grew) stepFrame,
    shared, adaptedTail, ?_⟩
  · intro l m
    rw [same l m]
    exact live l m
  intro externals
  obtain ⟨firstSource, firstWP⟩ := firstRun externals
  obtain ⟨lastSource, lastWP⟩ := run externals
  exact ⟨appendSourceSteps (m := steps.length + 4) (n := 4) firstSource (lastSource [] []),
    fun tail Q h => firstWP tail Q (lastWP tail Q h)⟩

end FirBlueprint.Targets.UnifiedFragment.ReuseClosureExtension
