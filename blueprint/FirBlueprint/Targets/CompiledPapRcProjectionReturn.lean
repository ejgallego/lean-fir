import FirBlueprint.Targets.CompiledPapRcProject
import FirBlueprint.Targets.ApplyCallerInput
import FirBlueprint.Targets.ApplyExport
import FirBlueprint.Targets.ApplyEntryFuel
import FirBlueprint.Targets.ApplyEntryCells
import FirBlueprint.Targets.PapEntry

open Lean Lean.Compiler Fir.Wasm Fir.Wasm.Concrete Fir.LeanIR.Impure
open FirTalos FirTalos.Concrete FirTalos.Correctness

namespace FirBlueprint.Targets.UnifiedFragment.ReuseClosureExtension


/-- Execute the named export with a prepared concrete heap and related arguments. The source
and Wasm return the selected argument with the same closure lifetime.
The source fuel threshold includes entry, both bindings and return. -/
theorem compiledPap_rc_projection_return_at
    {program : Fir.LeanIR.ImpureProgram} {context : Fir.Wasm.Context}
    {sm : Fir.Wasm.Module} {sf : Fir.Wasm.Function}
    {module : AdaptedModule} {hosts : FirTalos.Concrete.ResolvedHosts}
    {target : LCNF.Decl .impure} {pap : LCNF.LetDecl .impure}
    {env : Env} {fixed : Array (LCNF.Arg .impure)} {captures : Array Value}
    {provider : ConcreteExternalImpl} {start : Wasm.Store Host} {w : RefinementWitness}
    {label : String}
    {papKind : AbiKind} {fields : Array AbiKind} {reserve : Nat}
    {steps : List (Bool × Nat)} {owners : Nat}
    (producer : pap.value = .pap target.name fixed)
    (targetFound : context.program.findDecl? target.name = some target)
    (kindEq : checkedAbiKind pap.type = .ok papKind)
    (resultCompiled : getLocal context pap.fvarId = .ok (.localGet pap.fvarId, papKind))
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
    (spec : ConcreteSupportedExport program context
      (.let pap (rcPrefix pap.fvarId steps (.let decl (.return decl.fvarId)))) sm sf module hosts label)
    {actuals : Array Value}
    (positive : actuals.isEmpty = false)
    (bound : bindParams spec.sourceDeclaration.params actuals = .ok env)
    {inputs : List Wasm.Value} {inputKinds : Array AbiKind}
    (indexEq : spec.targetFunctionIndex = sm.imports.size + spec.sourceFunctionIndex)
    (known : declarationParameterKinds? program spec.sourceDeclaration = some inputKinds)
    (inputsRelated : ConstructorArgumentsRelated w
      inputKinds.toList inputs.reverse actuals.toList)
    (balance : rcBalance 1 steps = some owners)
    (callKindEq : checkedAbiKind decl.type = .ok callKind)
    (callSlot : getLocal context decl.fvarId = .ok (.localGet decl.fvarId, callKind))
    {id : FVarId} {res : AbiKind}
    (caches : context.cachedDeclarations = cachedDeclarationNames context.program)
    (projection : target.value = .code (.return id))
    (effective : effectiveDeclarationResultKind? target = some res)
    (result : res.refines callKind = true)
    (safe : ∀ kind, findLocalKind? (semanticParameterLocalKinds target.params.toList
      params.toList) id = some kind → kind.refines res = true ∨
        (callKind.isObjectLike = true → callKind = .tobject))
    (newCompiled : compileArgs context args = .ok (newCode, newKinds))
    (arguments : evalArgs (bind env pap.fvarId (.object (.heap 0))) args =
      .ok values)
    (saturated : captures.size + newKinds.size = params.size)
    (newRefine : kindsRefine newKinds
      (params.extract captures.size params.size) = true)
    (size : sm.imports.size ≤ UInt32.size)
    (state : ExecutionState provider {} start w
      ((ClosureLayout.ofCaptures fields).allocationBytes + reserve))
    (aligned : ClosureAllocationsAbiAligned context.program w)
    (dispatch : w.closureDispatch = sm.closureDispatch)
    (descriptors : w.closureDescriptors = sm.closureDescriptors) :
    let final : RuntimeState :=
      { heap := [(0, { semanticClosureCell target.name target.params.size captures with
          rc := owners - 1, live := decide (1 < owners) })]
        nextLocation := 1 }
    ∃ (value : Value) (next : Wasm.Store Host) (nextWitness : RefinementWitness)
        (physical : Wasm.Value),
      (∃ (i : Nat) (param : LCNF.Param .impure), target.params[i]? = some param ∧ param.fvarId = id ∧
        (captures ++ values)[i]? = some value) ∧
      ExecutionState provider final next nextWitness reserve ∧
      w.Extends nextWitness ∧
      PhysicalValueRel nextWitness callKind physical value ∧
      (∀ externals fuel obs,
        runProgram fuel externals program spec.sourceDeclaration.name actuals = .done obs ↔
          steps.length + 8 ≤ fuel ∧ obs = ReturnedObservation final value) ∧
      (∀ externals fuel,
        (∃ state, runProgram fuel externals program spec.sourceDeclaration.name actuals =
          .outOfFuel state) ↔ fuel < steps.length + 8) ∧
      ∀ callerTail, ConcreteExportTerminatesWith hosts.env module.wasmModule label
        start (inputs ++ callerTail)
        (ExactReturnPost next physical callerTail) := by
  obtain ⟨envRelated, lengths, inputSize⟩ :=
    supportedExport_entry spec indexEq known bound inputsRelated
  have noHeap := noHeapCaptures_of_empty state.related.heap envRelated evaluated
  have row := papOperands_void erased fixedCompiled evaluated
  obtain ⟨value, calleeEnv, rest, final, next, updated, nextWitness, _, _, position,
      ⟨strict, before, prefixRun, taken⟩, _, _, _, post, _, _, _, growth, _, related, returned, run⟩ :=
    compiledPap_rc_project spec.toConcreteSupportedFunction producer targetFound kindEq
      resultCompiled heapResult row evaluated arityFits parameters fixedRefine candidates
      allowed call nonempty spec.bodyAdapted balance callKindEq callSlot caches projection
      effective result safe newCompiled arguments saturated newRefine
      (fun l h => (noHeap l h).elim) (fun l _ h => (noHeap l h).elim)
      lengths envRelated aligned dispatch descriptors size state
  obtain ⟨source, exactTake⟩ := applyEntry_pap_rc_take_empty
    (k := .let decl (.return decl.fvarId)) producer targetFound evaluated strict balance noHeap
  have prefixSteps := prefixRun rejectExternals
  rw [Nat.add_comm] at prefixSteps
  have same := congrArg MachineState.runtime (execSteps_same_count prefixSteps (source rejectExternals))
  dsimp only at same
  subst before
  have finalEq := congrArg Prod.fst (Except.ok.inj (taken.symm.trans exactTake))
  dsimp only at finalEq
  subst final
  obtain ⟨physical, repr, exportRun⟩ := generated_projection_export
    spec inputSize related returned (lookup_bind_self _ _ _) callSlot (run rejectExternals).2
  refine ⟨value, next, nextWitness, physical, position, post, growth, repr, ?_, ?_, exportRun⟩
  · intro externals
    exact projection_entry_fuel spec positive bound (run externals).1 (lookup_bind_self _ _ _)
  · intro externals
    exact projection_entry_outOfFuel_exists_iff spec positive bound (run externals).1
      (lookup_bind_self _ _ _)

/-- At the initial store the byte bound alone supplies the runtime invariants. -/
theorem compiledPap_rc_projection_return
    {program : Fir.LeanIR.ImpureProgram} {context : Fir.Wasm.Context}
    {sm : Fir.Wasm.Module} {sf : Fir.Wasm.Function}
    {module : AdaptedModule} {hosts : FirTalos.Concrete.ResolvedHosts}
    {target : LCNF.Decl .impure} {pap : LCNF.LetDecl .impure}
    {env : Env} {fixed : Array (LCNF.Arg .impure)} {captures : Array Value}
    {provider : ConcreteExternalImpl} {label : String}
    {papKind : AbiKind} {fields : Array AbiKind} {reserve : Nat}
    {steps : List (Bool × Nat)} {owners : Nat}
    (producer : pap.value = .pap target.name fixed)
    (targetFound : context.program.findDecl? target.name = some target)
    (kindEq : checkedAbiKind pap.type = .ok papKind)
    (resultCompiled : getLocal context pap.fvarId = .ok (.localGet pap.fvarId, papKind))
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
    (spec : ConcreteSupportedExport program context
      (.let pap (rcPrefix pap.fvarId steps (.let decl (.return decl.fvarId)))) sm sf module hosts label)
    {actuals : Array Value}
    (positive : actuals.isEmpty = false)
    (bound : bindParams spec.sourceDeclaration.params actuals = .ok env)
    {inputs : List Wasm.Value} {inputKinds : Array AbiKind}
    (indexEq : spec.targetFunctionIndex = sm.imports.size + spec.sourceFunctionIndex)
    (known : declarationParameterKinds? program spec.sourceDeclaration = some inputKinds)
    (inputsRelated : ConstructorArgumentsRelated
      (initialWitness sm.closureDispatch sm.closureDescriptors)
      inputKinds.toList inputs.reverse actuals.toList)
    (balance : rcBalance 1 steps = some owners)
    (callKindEq : checkedAbiKind decl.type = .ok callKind)
    (callSlot : getLocal context decl.fvarId = .ok (.localGet decl.fvarId, callKind))
    {id : FVarId} {res : AbiKind}
    (caches : context.cachedDeclarations = cachedDeclarationNames context.program)
    (projection : target.value = .code (.return id))
    (effective : effectiveDeclarationResultKind? target = some res)
    (result : res.refines callKind = true)
    (safe : ∀ kind, findLocalKind? (semanticParameterLocalKinds target.params.toList
      params.toList) id = some kind → kind.refines res = true ∨
        (callKind.isObjectLike = true → callKind = .tobject))
    (newCompiled : compileArgs context args = .ok (newCode, newKinds))
    (arguments : evalArgs (bind env pap.fvarId (.object (.heap 0))) args =
      .ok values)
    (saturated : captures.size + newKinds.size = params.size)
    (newRefine : kindsRefine newKinds
      (params.extract captures.size params.size) = true)
    (size : sm.imports.size ≤ UInt32.size)
    (fits : heapBase +
      ((ClosureLayout.ofCaptures fields).allocationBytes + reserve) ≤ wordModulus) :
    let final : RuntimeState :=
      { heap := [(0, { semanticClosureCell target.name target.params.size captures with
          rc := owners - 1, live := decide (1 < owners) })]
        nextLocation := 1 }
    ∃ (value : Value) (next : Wasm.Store Host) (nextWitness : RefinementWitness)
        (physical : Wasm.Value),
      (∃ (i : Nat) (param : LCNF.Param .impure), target.params[i]? = some param ∧ param.fvarId = id ∧
        (captures ++ values)[i]? = some value) ∧
      ExecutionState provider final next nextWitness reserve ∧
      (initialWitness sm.closureDispatch sm.closureDescriptors).Extends nextWitness ∧
      PhysicalValueRel nextWitness callKind physical value ∧
      (∀ externals fuel obs,
        runProgram fuel externals program spec.sourceDeclaration.name actuals = .done obs ↔
          steps.length + 8 ≤ fuel ∧ obs = ReturnedObservation final value) ∧
      (∀ externals fuel,
        (∃ state, runProgram fuel externals program spec.sourceDeclaration.name actuals =
          .outOfFuel state) ↔ fuel < steps.length + 8) ∧
      ∀ callerTail, ConcreteExportTerminatesWith hosts.env module.wasmModule label
        (initialStore sm module.wasmModule provider) (inputs ++ callerTail)
        (ExactReturnPost next physical callerTail) := by
  obtain ⟨state, aligned⟩ :=
    papInitial_state sm module.wasmModule context.program provider _ fits
  exact compiledPap_rc_projection_return_at (names := names) (reserve := reserve)
    producer targetFound kindEq resultCompiled heapResult fixedCompiled erased evaluated
    arityFits parameters fixedRefine candidates allowed call nonempty spec positive bound
    indexEq known inputsRelated balance callKindEq callSlot caches projection effective
    result safe newCompiled arguments saturated newRefine size state aligned rfl rfl

end FirBlueprint.Targets.UnifiedFragment.ReuseClosureExtension
