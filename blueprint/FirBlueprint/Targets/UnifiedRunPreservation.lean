import FirBlueprint.Targets.UnifiedRecovery
import FirBlueprint.Targets.UnifiedNamedExecution

/-! From a successful source run to termination of its compiled export. -/

open Lean Lean.Compiler Fir.Wasm Fir.Wasm.Concrete Fir.LeanIR.Impure
open FirTalos FirTalos.Concrete FirTalos.Correctness
open FirBlueprint.Contracts.UnifiedFragment
open private validationExternals from Fir.Validation.LCNF

namespace FirBlueprint.Targets.UnifiedFragment

/-- Fix the compiled module and the result ABI before any invocation. Given
a safe successful named run, recover the source runtime behind its observation
and realize that runtime and returned value in the generated Wasm export. -/
theorem unifiedRunPreservation {program entry decl body paramKinds resultKind}
    (source : UnifiedProgram program entry)
    (found : program.findDecl? entry = some decl) (code : decl.value = .code body)
    (positive : 0 < decl.params.size)
    (parameters : declarationParameterKinds? program decl = some paramKinds)
    (result : effectiveDeclarationResultKind? decl = some resultKind) :
    ∃ symbolic target hosts, lowerSupported program = .ok symbolic ∧ validateModule symbolic = .ok () ∧
      FirTalos.adapt symbolic = .ok target ∧ FirTalos.Concrete.resolveHosts symbolic = .ok hosts ∧
      ∀ {runtime initial w reserve args env fuel obs value} {physical : List Wasm.Value},
        ExecutionState unifiedProvider runtime initial w reserve →
        bindParams decl.params args = .ok env →
        ConstructorArgumentsRelated w paramKinds.toList physical.reverse args.toList →
        SafeInvocation fuel reserve program entry args runtime →
        runProgram fuel validationExternals program entry args runtime = .done obs →
        obs.outcome = .returned value →
        ∃ final, obs = ReturnedObservation final value ∧
          ConcreteExportTerminatesWith hosts.env target.wasmModule entry.toString initial physical
            (RefinedReturnPost final value resultKind []) := by
  obtain ⟨symbolic, target, hosts, lowered, validated, adapted, resolved, agree⟩ :=
    unifiedNamedExecution source found code positive parameters result
  refine ⟨symbolic, target, hosts, lowered, validated, adapted, resolved, ?_⟩
  intro runtime initial w reserve args env fuel obs value physical state bound operands safe done returned
  obtain ⟨final, bytes, execution, fits, same⟩ :=
    unifiedExecution_of_runProgram source found code positive bound state.charge_lt safe done returned
  have enough : ExecutionState unifiedProvider runtime initial w bytes :=
    { state with budget := state.budget.weaken fits }
  exact ⟨final, same, (agree enough bound operands execution).2⟩

end FirBlueprint.Targets.UnifiedFragment
