import FirBlueprint.Targets.PipelineValidateArgs
import FirBlueprint.Targets.PipelineArgNames
import FirBlueprint.Targets.PipelineValues
import FirBlueprint.Targets.ReturnParameterKinds

open Lean Lean.Compiler Fir.Wasm Fir.Wasm.Concrete Fir.LeanIR.Impure
open FirTalos FirTalos.Concrete FirTalos.Correctness

namespace FirBlueprint.Targets.UnifiedFragment.ReuseClosureExtension

/-- Successful support checks place the fixed arguments in the entry
frame. The supplied arguments may also name the newly bound closure.
Both evaluations therefore succeed for every successful invocation. -/
theorem projection_operands_evaluate
    {program : Fir.LeanIR.ImpureProgram} {entry : LCNF.Decl .impure}
    {pap decl : LCNF.LetDecl .impure} {steps : List (Bool × Nat)} {k : LCNF.Code .impure}
    {name : Name} {fixed args : Array (LCNF.Arg .impure)} {inputKinds : Array AbiKind}
    {env : Env} {actuals : Array Value}
    (supported : WasmSupported program)
    (found : program.findDecl? entry.name = some entry)
    (body : entry.value = .code (.let pap (rcPrefix pap.fvarId steps (.let decl k))))
    (producer : pap.value = .pap name fixed)
    (call : decl.value = .fvar pap.fvarId args)
    (known : declarationParameterKinds? program entry = some inputKinds)
    (bound : bindParams entry.params actuals = .ok env) :
    (∀ y, .fvar y ∈ args.toList →
      (∃ p ∈ entry.params.toList, p.fvarId = y) ∨ y = pap.fvarId) ∧
    ∃ captures values, evalArgs env fixed = .ok captures ∧
      evalArgs (bind env pap.fvarId (.object (.heap 0))) args = .ok values := by
  obtain ⟨locals, papKind, _, added, _, checked, supplied⟩ :=
    supported_pap_rcPrefix_closureCall supported found body producer call
  have aligned := validated_semantic_parameters added known
  have extended := congrArg (fun ls => insertLocal ls pap.fvarId papKind) aligned
  have scope : ∀ y, .fvar y ∈ args.toList →
      (∃ p ∈ entry.params.toList, p.fvarId = y) ∨ y = pap.fvarId := by
    intro y member
    simpa using fvar_arg_mem_params_or_eq_of_supportedClosureCall supplied extended
      (Array.mem_toList_iff.mp member)
  refine ⟨scope, evalArgs_ok_pap_operands bound ?_ ?_⟩
  · intro y member
    obtain ⟨p, mem, rfl⟩ :=
      fvar_arg_mem_params_of_supportedPartialApply checked aligned (Array.mem_toList_iff.mp member)
    exact ⟨p, Array.mem_toList_iff.mpr mem, rfl⟩
  · intro y member
    rcases scope y member with ⟨p, mem, rfl⟩ | rfl
    · exact .inr ⟨p, mem, rfl⟩
    · exact .inl rfl

end FirBlueprint.Targets.UnifiedFragment.ReuseClosureExtension
