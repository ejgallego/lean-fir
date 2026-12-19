import FirBlueprint.Targets.TerminalReturn
import FirBlueprint.Targets.ObjectCallOperands
import FirBlueprint.Targets.NamedGenerated
import FirBlueprint.Targets.PipelineArity
import FirBlueprint.Targets.CompiledPapRcReturn
import FirBlueprint.Targets.UnifiedFragmentFunctions

open Lean Lean.Compiler Fir.Wasm Fir.Wasm.Concrete Fir.LeanIR.Impure
open FirTalos FirTalos.Concrete FirTalos.Correctness

namespace FirBlueprint.Targets.UnifiedFragment.ReuseClosureExtension

/-- Strict underapplication from a checked ordinary compilation. The
callback need not be a projection or even return. The source rows may
include scalar and erased kinds. The supplied arguments must fit at the
actual capture count, independently of any other viable call site.
The returned closure inhabits the declared kind exactly when the
export does not require a tag. -/
theorem checked_underapplication_return
    {program : Fir.LeanIR.ImpureProgram} {compiled : UnifiedCompilation}
    {entry target : LCNF.Decl .impure} {pap decl : LCNF.LetDecl .impure}
    {fixed args : Array (LCNF.Arg .impure)}
    {steps : List (Bool × Nat)} {owners reserve : Nat}
    {actuals : Array Value} {inputs : List Wasm.Value} {inputKinds : Array AbiKind}
    {entryKind : AbiKind} {provider : ConcreteExternalImpl}
    (checked : checkUnifiedCompilation program = .ok compiled)
    (flow : closureFlowSafeProgram program = true)
    (entryFound : program.findDecl? entry.name = some entry)
    (entryCode : entry.value = .code
      (.let pap (rcPrefix pap.fvarId steps (.let decl (.return decl.fvarId)))))
    (entryResult : abiKind? entry.type = .ok (some entryKind))
    (producer : pap.value = .pap target.name fixed)
    (call : decl.value = .fvar pap.fvarId args)
    (papType : checkedAbiKind pap.type = .ok .tobject)
    (callType : checkedAbiKind decl.type = .ok .tobject)
    (targetFound : program.findDecl? target.name = some target)
    (nonempty : args.isEmpty = false)
    (typed : CallRowFits program entry target pap.fvarId inputKinds fixed args)
    (under : fixed.size + args.size < target.params.size)
    (known : declarationParameterKinds? program entry = some inputKinds)
    (positive : actuals.isEmpty = false)
    (inputsRelated : ConstructorArgumentsRelated
      (initialWitness compiled.symbolic.closureDispatch compiled.symbolic.closureDescriptors)
      inputKinds.toList inputs.reverse actuals.toList)
    (balance : rcBalance 1 steps = some owners)
    (arityFits : target.params.size < UInt32.size)
    (size : compiled.symbolic.imports.size ≤ UInt32.size)
    (fits : heapBase +
      (align8 (headerBytes + Fir.Wasm.Concrete.target.semanticSlotBytes * fixed.size) +
        (align8 (headerBytes + Fir.Wasm.Concrete.target.semanticSlotBytes *
          (fixed.size + args.size)) + reserve)) ≤ wordModulus) :
    ∃ (env : Env) (captures values : Array Value),
      bindParams entry.params actuals = .ok env ∧
      lookup env pap.fvarId = none ∧
      evalArgs env fixed = .ok captures ∧
      evalArgs (bind env pap.fvarId (.object (.heap 0))) args = .ok values ∧
      let value := Value.object (.heap 1)
      ∃ (final : RuntimeState) (next : Wasm.Store Host) (nextWitness : RefinementWitness)
          (physical : Wasm.Value),
        findCell? final.heap 1 =
          some (semanticClosureCell target.name target.params.size (captures ++ values)) ∧
        final.nextLocation = 2 ∧
        (∃ after, Fir.LeanIR.Impure.takeClosureApplication final 1 =
          .ok (after, target.name, target.params.size, captures ++ values) ∧
          ((0 < binderUses pap.fvarId args → 1 < owners) ↔
            ∀ l, Value.object (.heap l) ∈ (captures ++ values).toList →
              ∃ cell, findCell? final.heap l = some cell ∧ cell.live = true) ∧
          ((0 < binderUses pap.fvarId args → 1 < owners →
              owners - 1 + binderUses pap.fvarId args < UInt32.size) →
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
        (initialWitness compiled.symbolic.closureDispatch compiled.symbolic.closureDescriptors).Extends nextWitness ∧
        PhysicalValueRel nextWitness .tobject physical value ∧
        (∀ externals fuel obs,
          runProgram fuel externals program entry.name actuals = .done obs ↔
            steps.length + 7 ≤ fuel ∧ obs = ReturnedObservation final value) ∧
        (∀ callerTail, ConcreteExportTerminatesWith compiled.hosts.env compiled.target.wasmModule entry.name.toString
          (initialStore compiled.symbolic compiled.target.wasmModule provider) (inputs ++ callerTail)
          (ExactReturnPost next physical callerTail)) ∧
        ∀ tail, ConcreteExportTerminatesWith compiled.hosts.env compiled.target.wasmModule entry.name.toString
          (initialStore compiled.symbolic compiled.target.wasmModule provider) (inputs ++ tail)
          (RefinedReturnPost final value entryKind tail) ↔ entryKind ≠ .tagged := by
  obtain ⟨context, sf, row, spec, entryEq, sameFn, _, unfiltered, _, _⟩ :=
    NamedEntry.named_generated_export flow checked entryFound entryCode entryResult
  have found : context.program.findDecl? target.name = some target := by
    rw [spec.contextProgram, targetFound]
  have known' : declarationParameterKinds? program spec.sourceDeclaration = some inputKinds := by
    rw [entryEq, known]
  obtain ⟨env, captures, fixedCode, fields, newCode, newKinds, params, bound, fresh,
      evaluated, supplied, fixedCompiled, newCompiled, parameters, erased,
      fixedRefine, newRefine, bytes, rest⟩ :=
    classified_call_operands spec.toConcreteSupportedFunction producer call papType found
      (by rw [spec.contextProgram, entryEq]; exact typed) known' inputsRelated
  have compatible := (rest _ callType).returned (declared := entryKind) spec.sourceResultSelected (by
    rw [entryEq]
    exact entryResult)
  obtain ⟨values, arguments⟩ := supplied (.object (.heap 0))
  obtain ⟨frame, inputSize⟩ :=
    generatedEntryFrame row known (by rw [← entryEq]; exact bound) inputsRelated
  rw [← sameFn] at frame inputSize
  have count : captures.size + newKinds.size = fixed.size + args.size := by
    rw [evalArgs_size_of_ok evaluated, compileArgs_size_of_ok newCompiled]
  have arity := declarationParameterKinds?_size_of_some parameters
  have strict : captures.size + newKinds.size < params.size := by
    rwa [count, arity]
  have callResult := compiledPap_rc_return (provider := provider) (reserve := reserve)
    (names := none) producer found papType (.inr rfl) fixedCompiled erased
    evaluated arityFits parameters fixedRefine unfiltered trivial call nonempty spec
    positive bound (by simpa using inputSize.symm) balance callType (.inr rfl) newCompiled arguments
    strict newRefine frame.slots.symm frame.related size (by
      simpa only [ClosureLayout.ofCaptures, bytes, Array.size_extract, arity,
        count, Nat.min_eq_right under.le, Nat.min_eq_left under.le, Nat.sub_zero] using fits)
  rw [entryEq] at callResult bound
  have heap := (ConcreteRuntimeRel.moduleInitial compiled.symbolic.closureDispatch
    compiled.symbolic.closureDescriptors (cacheDeclarations compiled.symbolic)).heap
  have occurrences : values.toList.countP (retainsLocation 0) = binderUses pap.fvarId args :=
    freshArgumentCount heap frame.related arguments
  have used : Value.object (.heap 0) ∈ values.toList ↔ 0 < binderUses pap.fvarId args := by
    rw [← occurrences, Nat.pos_iff_ne_zero, ne_eq, retainCount_eq_zero, not_not]
  simp only [used, occurrences] at callResult
  obtain ⟨final, next, witness, physical, cell, location, use, post, grows, repr, run, exportRun⟩ :=
    callResult
  refine ⟨env, captures, values, bound, fresh, evaluated, arguments, final, next, witness, physical,
    cell, location, use, post, grows, repr, run, exportRun, ?_⟩
  intro tail
  rw [compatible_export_iff compatible post.related post.clear repr (exportRun tail)]
  simp

end FirBlueprint.Targets.UnifiedFragment.ReuseClosureExtension
