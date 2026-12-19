import FirBlueprint.Targets.PipelineSlots
import FirBlueprint.Targets.PapEntry
import FirBlueprint.Targets.ApplyEntryFuel
import FirBlueprint.Targets.ApplyExport
import FirBlueprint.Targets.CompiledPapRcCall

open Lean Lean.Compiler Fir.Wasm Fir.Wasm.Concrete Fir.LeanIR.Impure
open FirTalos FirTalos.Concrete FirTalos.Correctness

namespace FirBlueprint.Targets.UnifiedFragment.ReuseClosureExtension

/-- From a nonempty saturated entry call, the LCNF runner and the
named Wasm export both return the second fresh closure. Entry rules
out heap captures of the first closure, so no reference-count bounds
on captured locations are required. The fresh result can always be
taken on the source side. Survival of the first parent exactly decides
liveness if it is captured. A subsequent host match needs count room
only when this parent is captured and survives. -/
theorem compiledPap_rc_return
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
    {inputs : List Wasm.Value}
    (inputSize : inputs.length = spec.targetFunction.numParams)
    (balance : rcBalance 1 steps = some owners)
    (callKindEq : checkedAbiKind decl.type = .ok callKind)
    (heapCall : callKind = .object ∨ callKind = .tobject)
    (newCompiled : compileArgs context args = .ok (newCode, newKinds))
    (arguments : evalArgs (bind env pap.fvarId (.object (.heap 0))) args =
      .ok values)
    (under : captures.size + newKinds.size < params.size)
    (newRefine : kindsRefine newKinds
      (params.extract captures.size (captures.size + newKinds.size)) = true)
    (lengths : (functionBindings sf).length =
      (spec.targetFunction.toLocals inputs.reverse).params.length +
      (spec.targetFunction.toLocals inputs.reverse).locals.length)
    (envRelated : EnvLocalsRelated
      (initialWitness sm.closureDispatch sm.closureDescriptors) (functionBindings sf) env
      (spec.targetFunction.toLocals inputs.reverse))
    (size : sm.imports.size ≤ UInt32.size)
    (fits : heapBase +
      ((ClosureLayout.ofCaptures fields).allocationBytes +
        ((ClosureLayout.ofCaptures (params.extract 0 (captures.size + newKinds.size))).allocationBytes +
          reserve)) ≤ wordModulus) :
    let value := Value.object (.heap 1)
    ∃ (final : RuntimeState) (next : Wasm.Store Host) (nextWitness : RefinementWitness)
        (physical : Wasm.Value),
      findCell? final.heap 1 =
        some (semanticClosureCell target.name target.params.size (captures ++ values)) ∧
      final.nextLocation = 2 ∧
      (∃ after, Fir.LeanIR.Impure.takeClosureApplication final 1 =
        .ok (after, target.name, target.params.size, captures ++ values) ∧
        ((Value.object (.heap 0) ∈ values.toList → 1 < owners) ↔
          ∀ l, Value.object (.heap l) ∈ (captures ++ values).toList →
            ∃ cell, findCell? final.heap l = some cell ∧ cell.live = true) ∧
        ((Value.object (.heap 0) ∈ values.toList → 1 < owners →
            owners - 1 + values.toList.countP (retainsLocation 0) < UInt32.size) →
          ∃ address following application kinds,
            nextWitness.locations.lookup? 1 = some address ∧
            (closureMatchesFn target.name target.params.size (captures ++ values).size).invoke
              next [physical] = .Return [.i32 1] following ∧
            following.host.closureApplication? = some application ∧
            ClosureApplicationRel nextWitness application address target.name target.params.size
              kinds (captures ++ values) ∧
            ClosureMatchStoreFrame next following ∧
            HeaderCapacityTransport next.host.runtime.heap following.host.runtime.heap nextWitness ∧
            ExecutionState provider after following nextWitness reserve)) ∧
      ExecutionState provider final next nextWitness reserve ∧
      (initialWitness sm.closureDispatch sm.closureDescriptors).Extends nextWitness ∧
      PhysicalValueRel nextWitness callKind physical value ∧
      (∀ externals fuel obs,
        runProgram fuel externals program spec.sourceDeclaration.name actuals = .done obs ↔
          steps.length + 7 ≤ fuel ∧ obs = ReturnedObservation final value) ∧
      ∀ callerTail, ConcreteExportTerminatesWith hosts.env module.wasmModule label
        (initialStore sm module.wasmModule provider) (inputs ++ callerTail)
        (ExactReturnPost next physical callerTail) := by
  obtain ⟨resultCompiled, callSlot, _⟩ :=
    projection_generated_slots spec.toConcreteSupportedFunction producer call kindEq callKindEq
  obtain ⟨state, aligned, noHeap⟩ :=
    papEntry_ready (program := context.program) (provider := provider) (wasm := module.wasmModule)
      fits envRelated evaluated
  have row := papOperands_void erased fixedCompiled evaluated
  obtain ⟨rest, final, next, updated, nextWitness, _, _, follow, counts, alive, combined, cursor, post, _, _, _,
      growth, _, _, related, returned, run⟩ :=
    compiledPap_rc_underapply spec.toConcreteSupportedFunction producer targetFound kindEq resultCompiled heapResult row
      evaluated arityFits parameters fixedRefine candidates allowed call nonempty spec.bodyAdapted balance
      callKindEq callSlot heapCall newCompiled arguments under newRefine
      (fun _ l h => (noHeap l h).elim) (fun l _ h => (noHeap l h).elim)
      lengths envRelated aligned rfl rfl size state
  obtain ⟨physical, repr, exportRun⟩ := generated_projection_export
    spec inputSize related returned (lookup_bind_self _ _ _) callSlot (run rejectExternals).2
  refine ⟨final, next, nextWitness, physical, combined, cursor, ?_, post, growth, repr, ?_, exportRun⟩
  · obtain ⟨after, take, _⟩ := follow
    refine ⟨after, take, ?_, ?_⟩
    · exact Iff.trans ⟨fun h => ⟨h, fun l lt => (Nat.not_lt_zero l lt).elim⟩, fun h => h.1⟩ alive
    intro parentBound
    have room := counts.mp ⟨parentBound, fun l _ lt => (Nat.not_lt_zero l lt).elim⟩
    obtain ⟨address, word, mapped⟩ := repr.heapAddress
    obtain ⟨following, app, kinds, hit, rest⟩ := closureMatch_preservesExecutionState
      post mapped combined rfl rfl (saturated_capture_capacity combined room) take
    exact ⟨address, following, app, kinds, mapped, by rw [word]; exact hit, rest⟩
  · intro externals
    exact projection_entry_fuel spec positive bound (run externals).1 (lookup_bind_self _ _ _)

end FirBlueprint.Targets.UnifiedFragment.ReuseClosureExtension
