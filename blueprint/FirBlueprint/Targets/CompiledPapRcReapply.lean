import FirBlueprint.Targets.PipelineArity
import FirBlueprint.Targets.CompiledPapRcCall
import FirBlueprint.Targets.CompiledProjectionStep

open Lean Lean.Compiler Fir.Wasm Fir.Wasm.Concrete Fir.LeanIR.Impure
open FirTalos FirTalos.Concrete FirTalos.Correctness

namespace FirBlueprint.Targets.UnifiedFragment.ReuseClosureExtension

/-- Apply an enlarged closure to saturate a projection callback.
Allow a checked count schedule on each parent. The initial ownership
condition checks liveness only for rows retained by a shared receiver.
The result characterizes survival and records both count changes. -/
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
    {later : List (Bool × Nat)} {remaining : Nat}
    (adapted : CodeAdapted context sm sf labels
      (.let pap (rcPrefix pap.fvarId steps (.let decl (rcPrefix decl.fvarId later (.let last k))))) code)
    (balance : rcBalance 1 steps = some owners)
    (nextBalance : rcBalance 1 later = some remaining)
    (callKindEq : checkedAbiKind decl.type = .ok callKind)
    (callSlot : getLocal context decl.fvarId = .ok (.localGet decl.fvarId, callKind))
    (heapCall : callKind = .object ∨ callKind = .tobject)
    (newCompiled : compileArgs context args = .ok (newCode, newKinds))
    (arguments : evalArgs (bind env pap.fvarId (.object (.heap runtime.nextLocation))) args =
      .ok values)
    (newRefine : kindsRefine newKinds
      (params.extract captures.size (captures.size + newKinds.size)) = true)
    (again : last.value = .fvar decl.fvarId lastArgs)
    (positive : lastArgs.isEmpty = false)
    (lastKindEq : checkedAbiKind last.type = .ok lastKind)
    (lastSlot : getLocal context last.fvarId = .ok (.localGet last.fvarId, lastKind))
    (lastCompiled : compileArgs context lastArgs = .ok (lastCode, lastKinds))
    (lastEvaluated : evalArgs (bind (bind env pap.fvarId (.object (.heap runtime.nextLocation)))
      decl.fvarId (.object (.heap (runtime.nextLocation + 1)))) lastArgs = .ok lastValues)
    (arity : fixed.size + args.size + lastArgs.size = target.params.size)
    (lastRefine : kindsRefine lastKinds (params.extract (captures ++ values).size params.size) = true)
    {id : FVarId} {res : AbiKind}
    (projection : target.value = .code (.return id))
    (effective : effectiveDeclarationResultKind? target = some res)
    (result : res.refines lastKind = true)
    (safe : ∀ kind, findLocalKind? (semanticParameterLocalKinds target.params.toList
      params.toList) id = some kind → kind.refines res = true ∨
        (lastKind.isObjectLike = true → lastKind = .tobject))
    (room : ReapplyRoom runtime owners remaining captures values)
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
      ProjectedValue context.program target id (captures ++ values ++ lastValues) value ∧
      (EnlargedLive runtime owners captures values ↔
        ∀ l, Value.object (.heap l) ∈ (captures ++ values).toList →
          ∃ c, findCell? final.heap l = some c ∧ c.live = true) ∧
      findCell? final.heap (runtime.nextLocation + 1) =
        some { semanticClosureCell target.name target.params.size (captures ++ values) with
          rc := remaining - 1, live := decide (1 < remaining) } ∧
      findCell? final.heap runtime.nextLocation =
        some (cellAfterTake remaining (captures ++ values) runtime.nextLocation
          { semanticClosureCell target.name target.params.size captures with
            rc := owners - 1, live := decide (1 < owners) }) ∧
      (∀ l, l < runtime.nextLocation → findCell? final.heap l =
        ((findCell? runtime.heap l).map (cellAfterTake owners captures l)).map
          (cellAfterTake remaining (captures ++ values) l)) ∧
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
        (ExecSteps externals (steps.length + 4 + later.length + 4)
          { program := context.program
            control := .code (.let pap (rcPrefix pap.fvarId steps
              (.let decl (rcPrefix decl.fvarId later (.let last k)))))
            env, runtime }
          { program := context.program, control := .code k, env := finalEnv, runtime := final }) ∧
        ∀ tail Q,
          FirTalos.Concrete.CodeWP context sm sf labels module.wasmModule hosts.env
            final finalEnv k rest next updated nextWitness tail Q →
          FirTalos.Concrete.CodeWP context sm sf labels module.wasmModule hosts.env
            runtime env (.let pap (rcPrefix pap.fvarId steps
              (.let decl (rcPrefix decl.fvarId later (.let last k)))))
            code initial locals witness tail Q := by
  have under : captures.size + newKinds.size < params.size := by
    rw [evalArgs_size_of_ok evaluated, compileArgs_size_of_ok newCompiled,
      declarationParameterKinds?_size_of_some parameters, ← arity]
    have ne : lastArgs.size ≠ 0 := by simpa [Array.isEmpty] using positive
    omega
  have saturated : (captures ++ values).size + lastKinds.size = params.size := by
    rw [Array.size_append, evalArgs_size_of_ok evaluated, evalArgs_size_of_ok arguments,
      compileArgs_size_of_ok lastCompiled, declarationParameterKinds?_size_of_some parameters]
    exact arity
  have earlier := heapArgumentsBeforeNext state.related.heap envRelated evaluated
  obtain ⟨counts, refs, second⟩ := (reapplyRoom_iff earlier).mp room
  obtain ⟨tailCode, before, store, frame, w, first, older, ⟨_, _, absent⟩, canRetain, ready, hit, cursor,
      callState, abi, tables, desc, grew, firstFrame, width, related, tailAdapted, firstRun⟩ :=
    compiledPap_rc_underapply spec producer targetFound kindEq resultCompiled heapResult row
      evaluated arityFits parameters fixedRefine candidates allowed call nonempty adapted
      balance callKindEq callSlot heapCall newCompiled arguments under newRefine refs
      (counts.first earlier)
      lengths envRelated aligned dispatch descriptors size state
  -- Editing only the enlarged parent cannot touch its captures.
  have kindOk : callKind.refines .tobject = true := by
    rcases heapCall with rfl | rfl <;> rfl
  obtain ⟨middle, current, body, atCall, cursor', same, currentState, countFrame,
      callAdapted, countRun, countWP⟩ :=
    rcPrefix_simulates spec callSlot kindOk (by simp [lookupValue]) related.2.2
      tailAdapted hit rfl rfl nextBalance callState
  have capacity := canRetain.mp counts
  obtain ⟨preserve, capacityNow⟩ := rcCapture_transport same absent capacity
  have owned := (rcBalance_accounting Nat.zero_lt_one (by decide) nextBalance).1
  obtain ⟨after, taken⟩ :=
    (takeClosureApplication_iff atCall rfl rfl).mpr
      ⟨.inl owned, fun _ many => preserve (ready.mp (second many))⟩
  obtain ⟨finalParent, children⟩ := rcCall_cells atCall rfl taken absent
  obtain ⟨value, calleeEnv, rest, next, updated, binding, read, position, post,
      stepFrame, shared, adaptedTail, run⟩ :=
    compiledProjection_step spec targetFound parameters candidates allowed again positive
      callAdapted lastKindEq lastSlot projection effective result safe lastCompiled
      lastEvaluated saturated lastRefine (lookup_bind_self _ _ _) taken capacityNow
      width related.2.2 abi currentState
  -- Compose both frame guarantees with the intervening count edits.
  refine ⟨value, calleeEnv, rest, after, next, updated, w, binding, read, position, ?_,
    finalParent, ?_, ?_, (closureTake_frame taken).1.trans (cursor'.trans cursor),
    post, abi, tables, desc, grew, HeaderCapacityTransport.transAcross firstFrame
      (WitnessTransport.ofExtension grew)
      (HeaderCapacityTransport.transAcross countFrame (WitnessTransport.refl w) stepFrame),
    shared, adaptedTail, ?_⟩
  · refine ready.trans ?_
    apply forall_congr'
    intro l
    apply forall_congr'
    intro m
    have ne : l ≠ runtime.nextLocation + 1 := fun e => absent (e ▸ m)
    rw [children _ ne, same _ ne]
    cases findCell? before.heap l with
    | none => simp
    | some c =>
      by_cases h : remaining = 1 ∨ c.persistent = true <;> simp [cellAfterTake, h]
  · have ne := Nat.ne_of_lt (Nat.lt_succ_self runtime.nextLocation)
    rw [children _ ne, same _ ne, first, Option.map_some]
  · intro l h
    have ne := Nat.ne_of_lt (Nat.lt_succ_of_lt h)
    rw [children _ ne, same _ ne, older _ h]
  intro externals
  obtain ⟨firstSource, firstWP⟩ := firstRun externals
  obtain ⟨lastSource, lastWP⟩ := run externals
  exact ⟨appendSourceSteps (appendSourceSteps firstSource (countRun externals)) (lastSource [] []),
    fun tail Q h => firstWP tail Q (countWP tail Q (lastWP tail Q h))⟩

end FirBlueprint.Targets.UnifiedFragment.ReuseClosureExtension
