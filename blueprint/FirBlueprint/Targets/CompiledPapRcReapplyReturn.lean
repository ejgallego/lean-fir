import FirBlueprint.Targets.PipelineSlots
import FirBlueprint.Targets.CompiledPapRcReapply
import FirBlueprint.Targets.ApplyCallerInput
import FirBlueprint.Targets.ApplyEntryFuel
import FirBlueprint.Targets.ApplyExport

open Lean Lean.Compiler Fir.Wasm Fir.Wasm.Concrete Fir.LeanIR.Impure
open FirTalos FirTalos.Concrete FirTalos.Correctness

namespace FirBlueprint.Targets.UnifiedFragment.ReuseClosureExtension

/-- Execute the two closure applications, including both ownership schedules,
from any represented initial runtime and a prepared entry frame. Return the
selected argument to any caller with the exact source fuel threshold
and the lookup effects of both takes. The combined captures remain
live exactly when the initial survival test holds. -/
theorem compiledPap_rc_reapply_from_frame
    {program : Fir.LeanIR.ImpureProgram} {context : Fir.Wasm.Context}
    {sm : Fir.Wasm.Module} {sf : Fir.Wasm.Function}
    {module : AdaptedModule} {hosts : FirTalos.Concrete.ResolvedHosts}
    {label : String} {target : LCNF.Decl .impure} {pap : LCNF.LetDecl .impure}
    {env : Env} {fixed : Array (LCNF.Arg .impure)} {captures : Array Value}
    {provider : ConcreteExternalImpl} {runtime : RuntimeState}
    {initial : Wasm.Store Host} {witness : RefinementWitness}
    {papKind : AbiKind} {fields : Array AbiKind} {reserve : Nat}
    {steps : List (Bool × Nat)} {owners : Nat}
    (producer : pap.value = .pap target.name fixed)
    (targetFound : context.program.findDecl? target.name = some target)
    (kindEq : checkedAbiKind pap.type = .ok papKind)
    (heapResult : papKind = .object ∨ papKind = .tobject)
    {fixedCode : List Fir.Wasm.Instruction}
    (fixedCompiled : compilePartialArguments context target fixed = .ok (fixedCode, fields))
    (erased : ∀ pair ∈ (target.params.extract 0 fixed.size).toList.zip fixed.toList,
      checkedAbiKind? pair.1.type = .ok none → evalArg env pair.2 = .ok .erased)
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
    (spec : ConcreteSupportedExport program context
      (.let pap (rcPrefix pap.fvarId steps
        (.let decl (rcPrefix decl.fvarId later (.let last (.return last.fvarId))))))
      sm sf module hosts label)
    {actuals : Array Value}
    (entry : actuals.isEmpty = false)
    (bound : bindParams spec.sourceDeclaration.params actuals = .ok env)
    {inputs : List Wasm.Value}
    (inputSize : inputs.length = spec.targetFunction.numParams)
    (frame : LocalFrame sf witness env (spec.targetFunction.toLocals inputs.reverse))
    (balance : rcBalance 1 steps = some owners)
    (nextBalance : rcBalance 1 later = some remaining)
    (callKindEq : checkedAbiKind decl.type = .ok callKind)
    (heapCall : callKind = .object ∨ callKind = .tobject)
    (newCompiled : compileArgs context args = .ok (newCode, newKinds))
    (arguments : evalArgs (bind env pap.fvarId (.object (.heap runtime.nextLocation))) args =
      .ok values)
    (newRefine : kindsRefine newKinds
      (params.extract captures.size (captures.size + newKinds.size)) = true)
    (again : last.value = .fvar decl.fvarId lastArgs)
    (positive : lastArgs.isEmpty = false)
    (lastKindEq : checkedAbiKind last.type = .ok lastKind)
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
    (aligned : ClosureAllocationsAbiAligned context.program witness)
    (dispatch : witness.closureDispatch = sm.closureDispatch)
    (descriptors : witness.closureDescriptors = sm.closureDescriptors)
    (size : sm.imports.size ≤ UInt32.size)
    (state : ExecutionState provider runtime initial witness
      ((ClosureLayout.ofCaptures fields).allocationBytes +
        ((ClosureLayout.ofCaptures (params.extract 0 (captures.size + newKinds.size))).allocationBytes +
          reserve))) :
    ∃ (value : Value) (final : RuntimeState) (next : Wasm.Store Host)
        (nextWitness : RefinementWitness) (physical : Wasm.Value),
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
      PhysicalValueRel nextWitness lastKind physical value ∧
      (∀ externals fuel obs,
        runProgram fuel externals program spec.sourceDeclaration.name actuals runtime = .done obs ↔
          steps.length + later.length + 11 ≤ fuel ∧ obs = ReturnedObservation final value) ∧
      (∀ externals fuel,
        (∃ st, runProgram fuel externals program spec.sourceDeclaration.name actuals runtime =
          .outOfFuel st) ↔ fuel < steps.length + later.length + 11) ∧
      (∀ callerTail, ConcreteExportTerminatesWith hosts.env module.wasmModule label
        initial (inputs ++ callerTail) (ExactReturnPost next physical callerTail)) ∧
      ((projectedKind? context.program target id).any (·.refines spec.sourceResultKind) = true →
        ∀ tail, ConcreteExportTerminatesWith hosts.env module.wasmModule label
          initial (inputs ++ tail) (RefinedReturnPost final value spec.sourceResultKind tail)) := by
  obtain ⟨resultCompiled, callSlot, nextAligned⟩ :=
    projection_generated_slots spec.toConcreteSupportedFunction producer call kindEq callKindEq
  have lastSlot := (rcPrefix_call_slot nextAligned again lastKindEq).1
  have row := papOperands_void erased fixedCompiled evaluated
  obtain ⟨value, _, rest, final, next, updated, nextWitness, _, _, position,
      live, second, first, older, cursor, post, abi, table, desc, growth, capacity,
      related, returned, run⟩ :=
    compiledPap_rc_reapply spec.toConcreteSupportedFunction producer targetFound kindEq
      resultCompiled heapResult row evaluated arityFits parameters fixedRefine candidates
      allowed call nonempty spec.bodyAdapted balance nextBalance callKindEq callSlot
      heapCall newCompiled arguments newRefine again positive lastKindEq lastSlot
      lastCompiled lastEvaluated arity lastRefine projection effective result safe
      room frame.slots.symm frame.related aligned dispatch descriptors size state
  obtain ⟨physical, repr, exportRun⟩ := generated_projection_export
    spec inputSize related returned (lookup_bind_self _ _ _) lastSlot (run rejectExternals).2
  rw [show steps.length + later.length + 11 = steps.length + 4 + later.length + 4 + 3 by omega]
  refine ⟨value, final, next, nextWitness, physical, position, live, second, first,
    older, cursor, post, abi, table, desc, growth, capacity, repr, ?_, ?_, exportRun,
    fun fits tail => position.exported fits post.related post.clear repr (exportRun tail)⟩
  · intro externals
    exact projection_entry_fuel spec entry bound (run externals).1 (lookup_bind_self _ _ _)
  · intro externals
    exact projection_entry_outOfFuel_exists_iff spec entry bound (run externals).1
      (lookup_bind_self _ _ _)

/-- A named export runs the two closure applications, including both
ownership schedules, from any represented initial runtime. Return the
selected argument to any caller with the exact source fuel threshold
and the lookup effects of both takes. The combined captures remain
live exactly when the initial survival test holds. -/
theorem compiledPap_rc_reapply_return
    {program : Fir.LeanIR.ImpureProgram} {context : Fir.Wasm.Context}
    {sm : Fir.Wasm.Module} {sf : Fir.Wasm.Function}
    {module : AdaptedModule} {hosts : FirTalos.Concrete.ResolvedHosts}
    {label : String} {target : LCNF.Decl .impure} {pap : LCNF.LetDecl .impure}
    {env : Env} {fixed : Array (LCNF.Arg .impure)} {captures : Array Value}
    {provider : ConcreteExternalImpl} {runtime : RuntimeState}
    {initial : Wasm.Store Host} {witness : RefinementWitness}
    {papKind : AbiKind} {fields : Array AbiKind} {reserve : Nat}
    {steps : List (Bool × Nat)} {owners : Nat}
    (producer : pap.value = .pap target.name fixed)
    (targetFound : context.program.findDecl? target.name = some target)
    (kindEq : checkedAbiKind pap.type = .ok papKind)
    (heapResult : papKind = .object ∨ papKind = .tobject)
    {fixedCode : List Fir.Wasm.Instruction}
    (fixedCompiled : compilePartialArguments context target fixed = .ok (fixedCode, fields))
    (erased : ∀ pair ∈ (target.params.extract 0 fixed.size).toList.zip fixed.toList,
      checkedAbiKind? pair.1.type = .ok none → evalArg env pair.2 = .ok .erased)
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
    (spec : ConcreteSupportedExport program context
      (.let pap (rcPrefix pap.fvarId steps
        (.let decl (rcPrefix decl.fvarId later (.let last (.return last.fvarId))))))
      sm sf module hosts label)
    {actuals : Array Value}
    (entry : actuals.isEmpty = false)
    (bound : bindParams spec.sourceDeclaration.params actuals = .ok env)
    {inputs : List Wasm.Value} {inputKinds : Array AbiKind}
    (indexEq : spec.targetFunctionIndex = sm.imports.size + spec.sourceFunctionIndex)
    (known : declarationParameterKinds? program spec.sourceDeclaration = some inputKinds)
    (inputsRelated : ConstructorArgumentsRelated witness
      inputKinds.toList inputs.reverse actuals.toList)
    (balance : rcBalance 1 steps = some owners)
    (nextBalance : rcBalance 1 later = some remaining)
    (callKindEq : checkedAbiKind decl.type = .ok callKind)
    (heapCall : callKind = .object ∨ callKind = .tobject)
    (newCompiled : compileArgs context args = .ok (newCode, newKinds))
    (arguments : evalArgs (bind env pap.fvarId (.object (.heap runtime.nextLocation))) args =
      .ok values)
    (newRefine : kindsRefine newKinds
      (params.extract captures.size (captures.size + newKinds.size)) = true)
    (again : last.value = .fvar decl.fvarId lastArgs)
    (positive : lastArgs.isEmpty = false)
    (lastKindEq : checkedAbiKind last.type = .ok lastKind)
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
    (aligned : ClosureAllocationsAbiAligned context.program witness)
    (dispatch : witness.closureDispatch = sm.closureDispatch)
    (descriptors : witness.closureDescriptors = sm.closureDescriptors)
    (size : sm.imports.size ≤ UInt32.size)
    (state : ExecutionState provider runtime initial witness
      ((ClosureLayout.ofCaptures fields).allocationBytes +
        ((ClosureLayout.ofCaptures (params.extract 0 (captures.size + newKinds.size))).allocationBytes +
          reserve))) :
    ∃ (value : Value) (final : RuntimeState) (next : Wasm.Store Host)
        (nextWitness : RefinementWitness) (physical : Wasm.Value),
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
      PhysicalValueRel nextWitness lastKind physical value ∧
      (∀ externals fuel obs,
        runProgram fuel externals program spec.sourceDeclaration.name actuals runtime = .done obs ↔
          steps.length + later.length + 11 ≤ fuel ∧ obs = ReturnedObservation final value) ∧
      (∀ externals fuel,
        (∃ st, runProgram fuel externals program spec.sourceDeclaration.name actuals runtime =
          .outOfFuel st) ↔ fuel < steps.length + later.length + 11) ∧
      (∀ callerTail, ConcreteExportTerminatesWith hosts.env module.wasmModule label
        initial (inputs ++ callerTail) (ExactReturnPost next physical callerTail)) ∧
      ((projectedKind? context.program target id).any (·.refines spec.sourceResultKind) = true →
        ∀ tail, ConcreteExportTerminatesWith hosts.env module.wasmModule label
          initial (inputs ++ tail) (RefinedReturnPost final value spec.sourceResultKind tail)) := by
  obtain ⟨envRelated, lengths, inputSize⟩ := supportedExport_entry spec indexEq known bound inputsRelated
  exact compiledPap_rc_reapply_from_frame (runtime := runtime) (provider := provider)
    (reserve := reserve) (names := names) producer targetFound kindEq heapResult
    fixedCompiled erased evaluated arityFits parameters fixedRefine candidates allowed
    call nonempty spec entry bound inputSize ⟨envRelated, lengths.symm, rfl⟩ balance
    nextBalance callKindEq heapCall newCompiled arguments newRefine again positive
    lastKindEq lastCompiled lastEvaluated arity lastRefine projection effective result
    safe room aligned dispatch descriptors size state

end FirBlueprint.Targets.UnifiedFragment.ReuseClosureExtension
