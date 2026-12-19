import FirBlueprint.Targets.PipelineFresh
import FirBlueprint.Targets.PipelineOperands
import FirBlueprint.Targets.ProjectionOperandScope
import FirBlueprint.Targets.PipelineDirect
import FirBlueprint.Targets.PipelineActualKinds
import FirBlueprint.Targets.PipelineABI
import FirBlueprint.Targets.PipelineArity
import FirBlueprint.Targets.ApplyPrefixABI
import FirBlueprint.Targets.ApplyProjectionABI

open Lean Lean.Compiler Fir.Wasm Fir.Wasm.Concrete Fir.LeanIR.Impure
open FirTalos FirTalos.Concrete FirTalos.Correctness

namespace FirBlueprint.Targets.UnifiedFragment.ReuseClosureExtension

private theorem related_inputs_bound
    {program : Fir.LeanIR.ImpureProgram} {entry : LCNF.Decl .impure}
    {inputKinds : Array AbiKind} {actuals : Array Value} {inputs : List Wasm.Value}
    {witness : RefinementWitness}
    (known : declarationParameterKinds? program entry = some inputKinds)
    (related : ConstructorArgumentsRelated witness inputKinds.toList inputs.reverse actuals.toList) :
    ∃ env, bindParams entry.params actuals = .ok env := by
  have count : actuals.size = inputKinds.size := by simpa using related.semanticLength
  simp [bindParams, count.trans (declarationParameterKinds?_size_of_some known)]

/-- For a generated PAP and one nonempty variable row, recover the
operand evaluations and compiled instructions from the supported caller.
Both underapplication and saturation use the same parameter interval.
No result or body shape of the callback is needed. -/
theorem object_call_operands
    {program : Fir.LeanIR.ImpureProgram} {context : Fir.Wasm.Context}
    {sm : Fir.Wasm.Module} {sf : Fir.Wasm.Function}
    {module : AdaptedModule} {hosts : FirTalos.Concrete.ResolvedHosts}
    {target : LCNF.Decl .impure} {pap decl : LCNF.LetDecl .impure}
    {fixed args : Array (LCNF.Arg .impure)} {k : LCNF.Code .impure}
    {steps : List (Bool × Nat)} {w : RefinementWitness}
    {actuals : Array Value} {inputs : List Wasm.Value} {inputKinds : Array AbiKind}
    (spec : ConcreteSupportedFunction program context
      (.let pap (rcPrefix pap.fvarId steps (.let decl k))) sm sf module hosts)
    (producer : pap.value = .pap target.name fixed)
    (call : decl.value = .fvar pap.fvarId args)
    (papType : checkedAbiKind pap.type = .ok .tobject)
    (callType : checkedAbiKind decl.type = .ok .tobject)
    (targetFound : context.program.findDecl? target.name = some target)
    (targetKinds : ∀ p ∈ target.params.extract 0 (fixed.size + args.size),
      declarationParamKind? context.program target p = some .tobject)
    (nonempty : args.isEmpty = false)
    (allVars : ∀ a ∈ args, ∃ x, a = .fvar x)
    (fits : fixed.size + args.size ≤ target.params.size)
    (known : declarationParameterKinds? program spec.sourceDeclaration = some inputKinds)
    (objects : ∀ kind ∈ inputKinds.toList, kind = .tobject)
    (inputsRelated : ConstructorArgumentsRelated w
      inputKinds.toList inputs.reverse actuals.toList) :
    ∃ env captures values fixedCode fields newCode newKinds params,
      bindParams spec.sourceDeclaration.params actuals = .ok env ∧
      lookup env pap.fvarId = none ∧
      evalArgs env fixed = .ok captures ∧
      evalArgs (bind env pap.fvarId (.object (.heap 0))) args = .ok values ∧
      compilePartialArguments context target fixed = .ok (fixedCode, fields) ∧
      compileArgs context args = .ok (newCode, newKinds) ∧
      declarationParameterKinds? context.program target = some params ∧
      (∀ pair ∈ (target.params.extract 0 fixed.size).toList.zip fixed.toList,
        checkedAbiKind? pair.1.type = .ok none → evalArg env pair.2 = .ok .erased) ∧
      kindsRefine fields (params.extract 0 fields.size) = true ∧
      kindsRefine newKinds (params.extract captures.size (captures.size + newKinds.size)) = true ∧
      fields.size = fixed.size := by
  obtain ⟨env, bound⟩ := related_inputs_bound known inputsRelated
  have fresh := pipeline_entry_pap_fresh spec bound
  obtain ⟨fixedCode, fields, newCode, newKinds, papSlot, fixedCompiled, _, newCompiled, _⟩ :=
    projection_compiled_operands spec producer targetFound call nonempty papType callType
  obtain ⟨scope, captures, values, evaluated, arguments⟩ :=
    projection_operands_evaluate spec.programSupported spec.sourceDeclarationFound
      spec.sourceDeclarationBody producer call known bound
  obtain ⟨params, _, parameters, arity⟩ := papParameters_of_partial fixedCompiled
  have width := (partial_prefix_compatible fixedCompiled parameters).1
  have counts : captures.size + newKinds.size = fixed.size + args.size := by
    rw [evalArgs_size_of_ok evaluated, compileArgs_size_of_ok newCompiled]
  have present : ∀ p ∈ target.params.extract 0 fixed.size, ∃ kind, abiKind? p.type = .ok (some kind) := by
    intro p hp
    obtain ⟨i, h, rfl⟩ := Array.mem_extract_iff_getElem.mp hp
    have found := targetKinds _ (Array.mem_extract_iff_getElem.mpr ⟨i, by omega, rfl⟩)
    unfold declarationParamKind? at found
    split at found
    · cases found
    · exact ⟨_, by assumption⟩
    · cases found
  have newObjects := projection_argument_objects_of_entry_or_pap spec
    known objects papSlot rfl newCompiled (by simpa using allVars) scope
  exact ⟨env, captures, values, fixedCode, fields, newCode, newKinds, params, bound, fresh,
    evaluated, arguments, fixedCompiled, newCompiled, parameters,
    value_prefix_void_erased_vacuous env fixed present,
    partial_prefix_refines fixedCompiled parameters
      (fun k hk _ => object_parameter_slice parameters targetKinds (by omega) k hk),
    homogeneous_slice_refines (object_parameter_slice parameters targetKinds counts.le)
      newObjects (by omega), width⟩

end FirBlueprint.Targets.UnifiedFragment.ReuseClosureExtension
