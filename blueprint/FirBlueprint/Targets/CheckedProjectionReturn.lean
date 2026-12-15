import FirBlueprint.Targets.PipelineFresh
import FirBlueprint.Targets.PipelineExport
import FirBlueprint.Targets.PipelineOperands
import FirBlueprint.Targets.ProjectionOperandScope
import FirBlueprint.Targets.PipelineDirect
import FirBlueprint.Targets.PipelineActualKinds
import FirBlueprint.Targets.PipelineABI
import FirBlueprint.Targets.PipelineArity
import FirBlueprint.Targets.CompiledPapRcProjectionReturn
import FirBlueprint.Targets.ApplyPrefixABI
import FirBlueprint.Targets.UnifiedReuseClosureExtension
import FirBlueprint.Targets.CallSupportedParams

open Lean Lean.Compiler Fir.Wasm Fir.Wasm.Concrete Fir.LeanIR.Impure
open FirTalos FirTalos.Concrete FirTalos.Correctness

namespace FirBlueprint.Targets.UnifiedFragment.ReuseClosureExtension

open private compilationEquations from FirBlueprint.Targets.UnifiedReuseClosureExtension

private theorem projection_inputs_bound
    {program : Fir.LeanIR.ImpureProgram} {entry : LCNF.Decl .impure}
    {inputKinds : Array AbiKind} {actuals : Array Value} {inputs : List Wasm.Value}
    {witness : RefinementWitness}
    (known : declarationParameterKinds? program entry = some inputKinds)
    (related : ConstructorArgumentsRelated witness inputKinds.toList inputs.reverse actuals.toList) :
    ∃ env, bindParams entry.params actuals = .ok env := by
  have count : actuals.size = inputKinds.size := by simpa using related.semanticLength
  simp [bindParams, count.trans (declarationParameterKinds?_size_of_some known)]

/-- From checked, unfiltered compilation and a prepared concrete store to exact execution. The only
program shapes here are a single caller with a checked ownership
schedule and a plain parameter return. All inputs to the second call
are variables. The value comes from the chosen position in the
concatenation of the two argument arrays. -/
theorem checked_projection_return_at
    {program : Fir.LeanIR.ImpureProgram} {compiled : UnifiedCompilation}
    {entry target : LCNF.Decl .impure} {pap decl : LCNF.LetDecl .impure}
    {fixed args : Array (LCNF.Arg .impure)} {id : FVarId}
    {steps : List (Bool × Nat)} {owners reserve : Nat}
    {actuals : Array Value} {inputs : List Wasm.Value} {inputKinds : Array AbiKind}
    {provider : ConcreteExternalImpl} {start : Wasm.Store Host} {w : RefinementWitness}
    (checked : checkUnifiedCompilation program = .ok compiled)
    (flow : closureFlowSafeProgram program = true)
    (entryFound : program.findDecl? entry.name = some entry)
    (entryCode : entry.value = .code
      (.let pap (rcPrefix pap.fvarId steps (.let decl (.return decl.fvarId)))))
    (entryResult : abiKind? entry.type = .ok (some .tobject))
    (producer : pap.value = .pap target.name fixed)
    (call : decl.value = .fvar pap.fvarId args)
    (papType : checkedAbiKind pap.type = .ok .tobject)
    (callType : checkedAbiKind decl.type = .ok .tobject)
    (targetFound : program.findDecl? target.name = some target)
    (projection : target.value = .code (.return id))
    (targetResult : abiKind? target.type = .ok (some .tobject))
    (targetKinds : ∀ p ∈ target.params, abiKind? p.type = .ok (some .tobject))
    (nonempty : args.isEmpty = false)
    (allVars : ∀ a ∈ args, ∃ x, a = .fvar x)
    (saturation : fixed.size + args.size = target.params.size)
    (known : declarationParameterKinds? program entry = some inputKinds)
    (objects : ∀ kind ∈ inputKinds.toList, kind = .tobject)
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
        PhysicalValueRel nextWitness .tobject physical value ∧
        (∀ externals fuel obs,
          runProgram fuel externals program entry.name actuals = .done obs ↔
            steps.length + 8 ≤ fuel ∧ obs = ReturnedObservation final value) ∧
        (∀ externals fuel,
          (∃ state, runProgram fuel externals program entry.name actuals =
            .outOfFuel state) ↔ fuel < steps.length + 8) ∧
        ∀ callerTail, ConcreteExportTerminatesWith compiled.hosts.env compiled.target.wasmModule entry.name.toString
          start (inputs ++ callerTail)
          (ExactReturnPost next physical callerTail) := by
  obtain ⟨lowered, _, adapted, resolved⟩ := compilationEquations checked
  obtain ⟨context, sf, spec, caches, entryEq, unfiltered, indexEq⟩ :=
    canonical_projection_export flow lowered adapted resolved entryFound entryCode entryResult
  have found : context.program.findDecl? target.name = some target := by
    rw [spec.contextProgram, targetFound]
  obtain ⟨env, bound⟩ := projection_inputs_bound known inputsRelated
  have bound' : bindParams spec.sourceDeclaration.params actuals = .ok env := by
    rw [entryEq, bound]
  have fresh := pipeline_entry_pap_fresh spec.toConcreteSupportedFunction bound'
  have known' : declarationParameterKinds? program spec.sourceDeclaration = some inputKinds := by
    rw [entryEq, known]
  obtain ⟨fixedCode, fields, newCode, newKinds, papSlot, fixedCompiled, callSlot,
      newCompiled, _⟩ := projection_compiled_operands spec.toConcreteSupportedFunction
    producer found call nonempty papType callType

  obtain ⟨scope, captures, values, evaluated, arguments⟩ :=
    projection_operands_evaluate spec.programSupported entryFound entryCode producer call known bound
  have parameters := direct_projection_parameters (program := context.program) projection targetKinds
  have effective := direct_projection_effective_result projection targetResult targetKinds
  have saturated := (pipelineArity_eval_compile_iff evaluated newCompiled parameters).mpr saturation
  have newObjects := projection_argument_objects_of_entry_or_pap spec.toConcreteSupportedFunction
    known' objects papSlot rfl newCompiled (by simpa using allVars) (by rw [entryEq]; exact scope)
  have fixedRefine := partial_prefix_refines fixedCompiled parameters (by simp)
  have newRefine := homogeneous_suffix_refines (by simp) newObjects saturated
  have erased := direct_projection_void_erased_vacuous targetKinds env fixed
  have bytes := (partial_prefix_compatible fixedCompiled parameters).1
  have callResult := compiledPap_rc_projection_return_at (provider := provider) (reserve := reserve)
    (names := none) producer found papType papSlot (.inr rfl) fixedCompiled erased
    evaluated arityFits parameters fixedRefine unfiltered trivial call nonempty spec
    positive bound' indexEq known' inputsRelated balance callType callSlot (by rw [spec.contextProgram]; exact caches)
    projection effective rfl (fun _ _ => .inr (fun _ => rfl)) newCompiled arguments
    saturated newRefine size (by simpa only [ClosureLayout.ofCaptures, bytes] using state)
    (by rw [spec.contextProgram]; exact aligned) dispatch descriptors
  rw [entryEq] at callResult
  exact ⟨env, captures, values, bound, fresh, evaluated, arguments, callResult⟩

/-- At the initial store the byte bound alone supplies the runtime invariants. -/
theorem checked_projection_return
    {program : Fir.LeanIR.ImpureProgram} {compiled : UnifiedCompilation}
    {entry target : LCNF.Decl .impure} {pap decl : LCNF.LetDecl .impure}
    {fixed args : Array (LCNF.Arg .impure)} {id : FVarId}
    {steps : List (Bool × Nat)} {owners reserve : Nat}
    {actuals : Array Value} {inputs : List Wasm.Value} {inputKinds : Array AbiKind}
    {provider : ConcreteExternalImpl}
    (checked : checkUnifiedCompilation program = .ok compiled)
    (flow : closureFlowSafeProgram program = true)
    (entryFound : program.findDecl? entry.name = some entry)
    (entryCode : entry.value = .code
      (.let pap (rcPrefix pap.fvarId steps (.let decl (.return decl.fvarId)))))
    (entryResult : abiKind? entry.type = .ok (some .tobject))
    (producer : pap.value = .pap target.name fixed)
    (call : decl.value = .fvar pap.fvarId args)
    (papType : checkedAbiKind pap.type = .ok .tobject)
    (callType : checkedAbiKind decl.type = .ok .tobject)
    (targetFound : program.findDecl? target.name = some target)
    (projection : target.value = .code (.return id))
    (targetResult : abiKind? target.type = .ok (some .tobject))
    (targetKinds : ∀ p ∈ target.params, abiKind? p.type = .ok (some .tobject))
    (nonempty : args.isEmpty = false)
    (allVars : ∀ a ∈ args, ∃ x, a = .fvar x)
    (saturation : fixed.size + args.size = target.params.size)
    (known : declarationParameterKinds? program entry = some inputKinds)
    (objects : ∀ kind ∈ inputKinds.toList, kind = .tobject)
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
        PhysicalValueRel nextWitness .tobject physical value ∧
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
  exact checked_projection_return_at (reserve := reserve) checked flow entryFound entryCode
    entryResult producer call papType callType targetFound projection targetResult targetKinds
    nonempty allVars saturation known objects positive inputsRelated balance arityFits size
    state aligned rfl rfl

end FirBlueprint.Targets.UnifiedFragment.ReuseClosureExtension
