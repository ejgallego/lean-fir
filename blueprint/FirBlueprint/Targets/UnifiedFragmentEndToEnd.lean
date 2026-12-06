import FirBlueprint.Targets.UnifiedFragmentModuleAcceptance
import FirBlueprint.Targets.UnifiedFragmentPreservation

open Lean Lean.Compiler Fir.Wasm Fir.Wasm.Concrete Fir.LeanIR.Impure
open FirTalos FirTalos.Concrete FirTalos.Correctness
open FirBlueprint.Contracts.UnifiedFragment

namespace FirBlueprint.Targets.UnifiedFragment

/-- An admitted source execution terminates in the generated and validated
Wasm export. The argument list is in the target operand stack's order. -/
theorem unifiedEndToEndPreservation {program entry decl body env final value totalBytes
    runtime w start inputValues paramKinds resultKind} {physicalArgs : List Wasm.Value}
    (source : UnifiedProgram program entry)
    (clear : start.host.failure? = none) (installed : start.host.externals = unifiedProvider)
    (related : ConcreteRuntimeRel start.host.runtime w runtime)
    (objects : FirBlueprint.Targets.CoreFragment.AllObjectFields runtime) (tables : ClosureTablesAgree start w)
    (budget : start.host.runtime.heap.AddressSpaceBudget totalBytes)
    (found : program.findDecl? entry = some decl) (sourceBody : decl.value = .code body)
    (bound : bindParams decl.params inputValues = .ok env)
    (parameters : declarationParameterKinds? program decl = some paramKinds)
    (operands : ConstructorArgumentsRelated w paramKinds.toList physicalArgs.reverse inputValues.toList)
    (result : effectiveDeclarationResultKind? decl = some resultKind)
    (execution : UnifiedExecutionBudget program [] runtime env body final (.returned value) totalBytes) :
    ∃ symbolic target hosts, lowerSupported program = .ok symbolic ∧ validateModule symbolic = .ok () ∧
      FirTalos.adapt symbolic = .ok target ∧ FirTalos.Concrete.resolveHosts symbolic = .ok hosts ∧
      ConcreteExportTerminatesWith hosts.env target.wasmModule entry.toString start physicalArgs
        (RefinedReturnPost final value resultKind []) := by
  obtain ⟨_, _, _, _, symbolic, target, hosts, lowered, validated, adapted, resolved⟩ :=
    unifiedCompilerAcceptance_sourceOnly source
  refine ⟨symbolic, target, hosts, lowered, validated, adapted, resolved, ?_⟩
  simpa only [List.reverse_reverse] using unifiedCompilerPreservation source lowered adapted resolved
    clear installed related objects tables budget found sourceBody bound parameters operands result execution

end FirBlueprint.Targets.UnifiedFragment
