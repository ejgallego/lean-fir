import FirBlueprint.Targets.SourceFuel
import FirBlueprint.Targets.UnifiedInterpreter
import FirBlueprint.Targets.UnifiedFragmentEndToEnd

/-! Agreement of named source and Wasm runs on unified derivations.
Compilation and the result ABI are fixed before the input is chosen. -/

open Lean Lean.Compiler Fir.Wasm Fir.Wasm.Concrete Fir.LeanIR.Impure
open FirTalos FirTalos.Concrete FirTalos.Correctness
open FirBlueprint.Contracts.UnifiedFragment
open private validationExternals from Fir.Validation.LCNF

namespace FirBlueprint.Targets.UnifiedFragment

/-- Enough address space for the charged path implies the strict bound
used by the interpreter's Array externals, since address zero is reserved. -/
theorem ExecutionState.charge_lt {provider runtime initial w bytes}
    (state : ExecutionState provider runtime initial w bytes) : bytes < UInt32.size := by
  have pos := state.budget.cursorPositive
  have fits := state.budget.endWithinAddressSpace
  change _ + bytes ≤ UInt32.size at fits
  omega

/-- One successful compilation suffices for all related invocations of
this positive-arity entry. Both machines return the result of the same
body derivation. The interpreter fuel threshold and target termination
witness are consequences of the derivation and the invocation conditions. -/
theorem unifiedNamedExecution {program entry decl body paramKinds resultKind}
    (source : UnifiedProgram program entry)
    (found : program.findDecl? entry = some decl) (code : decl.value = .code body)
    (positive : 0 < decl.params.size)
    (parameters : declarationParameterKinds? program decl = some paramKinds)
    (result : effectiveDeclarationResultKind? decl = some resultKind) :
    ∃ symbolic target hosts, lowerSupported program = .ok symbolic ∧ validateModule symbolic = .ok () ∧
      FirTalos.adapt symbolic = .ok target ∧ FirTalos.Concrete.resolveHosts symbolic = .ok hosts ∧
      ∀ {runtime initial w bytes args env final value} {physical : List Wasm.Value},
        ExecutionState unifiedProvider runtime initial w bytes →
        bindParams decl.params args = .ok env →
        ConstructorArgumentsRelated w paramKinds.toList physical.reverse args.toList →
        UnifiedExecutionBudget program [] runtime env body final (.returned value) bytes →
        (∃ limit, ∀ fuel ≥ limit, runProgram fuel validationExternals program entry args runtime =
          .done (ReturnedObservation final value)) ∧
        ConcreteExportTerminatesWith hosts.env target.wasmModule entry.toString initial physical
          (RefinedReturnPost final value resultKind []) := by
  obtain ⟨_, _, _, _, symbolic, target, hosts, lowered, validated, adapted, resolved⟩ :=
    unifiedCompilerAcceptance_sourceOnly source
  refine ⟨symbolic, target, hosts, lowered, validated, adapted, resolved, ?_⟩
  intro runtime initial w bytes args env final value physical state bound operands execution
  constructor
  · exact SourceFuel.evaluates_iff_eventually_done.mp
      (execution.entryEvaluates source found code positive bound state.charge_lt)
  · simpa only [List.reverse_reverse] using
      unifiedCompilerPreservation source lowered adapted resolved state.clear state.installed
        state.related state.objects state.tables state.budget found code bound parameters operands result execution

end FirBlueprint.Targets.UnifiedFragment
