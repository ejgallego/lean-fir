import FirBlueprint.Targets.TerminalReturn
import FirBlueprint.Targets.ObjectCallOperands
import FirBlueprint.Targets.NamedGenerated
import FirBlueprint.Targets.CallEffectiveResult
import FirBlueprint.Targets.PipelineArity
import FirBlueprint.Targets.CompiledPapRcProjectionReturn

open Lean Lean.Compiler Fir.Wasm Fir.Wasm.Concrete Fir.LeanIR.Impure
open FirTalos FirTalos.Concrete FirTalos.Correctness

namespace FirBlueprint.Targets.UnifiedFragment.ReuseClosureExtension

/-- From checked, unfiltered compilation and a prepared concrete store to exact execution. The only
program shapes here are a single caller with a checked ownership
schedule and a plain parameter return. The arguments can have mixed
kinds. The selected value comes from the combined rows. The compiler
may refine the callback result. Scalars retain their exact kind and
object results use the general object kind at the call. The validated
slot is compatible with the declared return kind. -/
theorem checked_projection_return_at
    {program : Fir.LeanIR.ImpureProgram} {compiled : UnifiedCompilation}
    {entry target : LCNF.Decl .impure} {pap decl : LCNF.LetDecl .impure}
    {fixed args : Array (LCNF.Arg .impure)} {id : FVarId}
    {steps : List (Bool × Nat)} {owners reserve : Nat}
    {entryKind callKind : AbiKind}
    {actuals : Array Value} {inputs : List Wasm.Value} {inputKinds : Array AbiKind}
    {provider : ConcreteExternalImpl} {start : Wasm.Store Host} {w : RefinementWitness}
    (checked : checkUnifiedCompilation program = .ok compiled)
    (flow : closureFlowSafeProgram program = true)
    (entryFound : program.findDecl? entry.name = some entry)
    (entryCode : entry.value = .code
      (.let pap (rcPrefix pap.fvarId steps (.let decl (.return decl.fvarId)))))
    (entryResult : abiKind? entry.type = .ok (some entryKind))
    (producer : pap.value = .pap target.name fixed)
    (call : decl.value = .fvar pap.fvarId args)
    (papType : checkedAbiKind pap.type = .ok .tobject)
    (callType : checkedAbiKind decl.type = .ok callKind)
    (objectResult : callKind.isObjectLike = true → callKind = .tobject)
    (targetFound : program.findDecl? target.name = some target)
    (projection : target.value = .code (.return id))
    (targetResult : ∃ kind, abiKind? target.type = .ok (some kind) ∧ kind.refines callKind = true)
    (nonempty : args.isEmpty = false)
    (rowFits : CallRowFits program entry target pap.fvarId inputKinds fixed args)
    (saturation : fixed.size + args.size = target.params.size)
    (known : declarationParameterKinds? program entry = some inputKinds)
    (positive : actuals.isEmpty = false)
    (inputsRelated : ConstructorArgumentsRelated w
      inputKinds.toList inputs.reverse actuals.toList)
    (balance : rcBalance 1 steps = some owners)
    (arityFits : target.params.size < UInt32.size)
    (size : compiled.symbolic.imports.size ≤ UInt32.size)
    (state : ExecutionState provider {} start w
      (align8 (headerBytes + Fir.Wasm.Concrete.target.semanticSlotBytes * fixed.size) + reserve))
    (aligned : ClosureAllocationsAbiAligned program w)
    (dispatch : w.closureDispatch = compiled.symbolic.closureDispatch)
    (descriptors : w.closureDescriptors = compiled.symbolic.closureDescriptors) :
    callKind.leanCompatible entryKind = true ∧
    ∃ (env : Env) (captures values : Array Value),
      bindParams entry.params actuals = .ok env ∧
      lookup env pap.fvarId = none ∧
      evalArgs env fixed = .ok captures ∧
      evalArgs (bind env pap.fvarId (.object (.heap 0))) args = .ok values ∧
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
          runProgram fuel externals program entry.name actuals = .done obs ↔
            steps.length + 8 ≤ fuel ∧ obs = ReturnedObservation final value) ∧
        (∀ externals fuel,
          (∃ state, runProgram fuel externals program entry.name actuals =
            .outOfFuel state) ↔ fuel < steps.length + 8) ∧
        ∀ callerTail, ConcreteExportTerminatesWith compiled.hosts.env compiled.target.wasmModule entry.name.toString
          start (inputs ++ callerTail)
          (ExactReturnPost next physical callerTail) := by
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
      (by rw [spec.contextProgram, entryEq]; exact rowFits) known' inputsRelated
  have compatible := (rest _ callType).returned (declared := entryKind) spec.sourceResultSelected (by
    rw [entryEq]
    exact entryResult)
  obtain ⟨values, arguments⟩ := supplied (.object (.heap 0))
  obtain ⟨_, declared, result⟩ := targetResult
  obtain ⟨_, effective, refines⟩ := effectiveDeclarationResultKind?_of_abiKind? target declared
  have saturated := (pipelineArity_eval_compile_iff evaluated newCompiled parameters).mpr saturation
  rw [saturated] at newRefine
  obtain ⟨frame, inputSize⟩ :=
    generatedEntryFrame row known (by rw [← entryEq]; exact bound) inputsRelated
  rw [← sameFn] at frame inputSize
  have callResult := compiledPap_rc_projection_from_frame (provider := provider) (reserve := reserve)
    (names := none) producer found papType (.inr rfl) fixedCompiled erased
    evaluated arityFits parameters fixedRefine unfiltered trivial call nonempty spec
    positive bound (by simpa using inputSize.symm) frame balance callType
    projection effective (FirTalos.Concrete.AbiKind.refines_trans refines result)
    (fun _ _ => .inr objectResult) newCompiled arguments
    saturated newRefine size (by simpa only [ClosureLayout.ofCaptures, bytes] using state)
    (by rw [spec.contextProgram]; exact aligned) dispatch descriptors
  rw [entryEq] at callResult bound
  exact ⟨compatible, env, captures, values, bound, fresh, evaluated, arguments, callResult⟩

/-- At the initial store the byte bound alone supplies the runtime invariants. -/
theorem checked_projection_return
    {program : Fir.LeanIR.ImpureProgram} {compiled : UnifiedCompilation}
    {entry target : LCNF.Decl .impure} {pap decl : LCNF.LetDecl .impure}
    {fixed args : Array (LCNF.Arg .impure)} {id : FVarId}
    {steps : List (Bool × Nat)} {owners reserve : Nat}
    {entryKind callKind : AbiKind}
    {actuals : Array Value} {inputs : List Wasm.Value} {inputKinds : Array AbiKind}
    {provider : ConcreteExternalImpl}
    (checked : checkUnifiedCompilation program = .ok compiled)
    (flow : closureFlowSafeProgram program = true)
    (entryFound : program.findDecl? entry.name = some entry)
    (entryCode : entry.value = .code
      (.let pap (rcPrefix pap.fvarId steps (.let decl (.return decl.fvarId)))))
    (entryResult : abiKind? entry.type = .ok (some entryKind))
    (producer : pap.value = .pap target.name fixed)
    (call : decl.value = .fvar pap.fvarId args)
    (papType : checkedAbiKind pap.type = .ok .tobject)
    (callType : checkedAbiKind decl.type = .ok callKind)
    (objectResult : callKind.isObjectLike = true → callKind = .tobject)
    (targetFound : program.findDecl? target.name = some target)
    (projection : target.value = .code (.return id))
    (targetResult : ∃ kind, abiKind? target.type = .ok (some kind) ∧ kind.refines callKind = true)
    (nonempty : args.isEmpty = false)
    (rowFits : CallRowFits program entry target pap.fvarId inputKinds fixed args)
    (saturation : fixed.size + args.size = target.params.size)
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
        reserve) ≤ wordModulus) :
    ∃ (env : Env) (captures values : Array Value),
      bindParams entry.params actuals = .ok env ∧
      lookup env pap.fvarId = none ∧
      evalArgs env fixed = .ok captures ∧
      evalArgs (bind env pap.fvarId (.object (.heap 0))) args = .ok values ∧
      let final : RuntimeState :=
        { heap := [(0, { semanticClosureCell target.name target.params.size captures with
            rc := owners - 1, live := decide (1 < owners) })]
          nextLocation := 1 }
      ∃ (value : Value) (next : Wasm.Store Host) (nextWitness : RefinementWitness)
          (physical : Wasm.Value),
        (∃ (i : Nat) (param : LCNF.Param .impure), target.params[i]? = some param ∧ param.fvarId = id ∧
          (captures ++ values)[i]? = some value) ∧
        ExecutionState provider final next nextWitness reserve ∧
        (initialWitness compiled.symbolic.closureDispatch compiled.symbolic.closureDescriptors).Extends nextWitness ∧
        PhysicalValueRel nextWitness callKind physical value ∧
        (∀ externals fuel obs,
          runProgram fuel externals program entry.name actuals = .done obs ↔
            steps.length + 8 ≤ fuel ∧ obs = ReturnedObservation final value) ∧
        (∀ externals fuel,
          (∃ state, runProgram fuel externals program entry.name actuals =
            .outOfFuel state) ↔ fuel < steps.length + 8) ∧
        ∀ callerTail, ConcreteExportTerminatesWith compiled.hosts.env compiled.target.wasmModule entry.name.toString
          (initialStore compiled.symbolic compiled.target.wasmModule provider) (inputs ++ callerTail)
          (ExactReturnPost next physical callerTail) := by
  obtain ⟨state, aligned⟩ :=
    papInitial_state compiled.symbolic compiled.target.wasmModule program provider _ fits
  exact (checked_projection_return_at (reserve := reserve) checked flow entryFound entryCode
    entryResult producer call papType callType objectResult targetFound projection targetResult
    nonempty rowFits saturation known positive inputsRelated balance arityFits size
    state aligned rfl rfl).2

end FirBlueprint.Targets.UnifiedFragment.ReuseClosureExtension
