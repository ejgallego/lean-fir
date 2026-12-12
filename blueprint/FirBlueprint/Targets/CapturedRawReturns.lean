import FirBlueprint.Targets.UnifiedStaticGuards
import FirBlueprint.Targets.CapturedMeasured

/-! Any raw return of these Lean captures can be metered and compiled.
Mathematical specifications of the inputs are needed only to identify
the numerical answer in advance. -/

open Lean Lean.Compiler Fir.Wasm Fir.Wasm.Concrete Fir.LeanIR.Impure
open Fir.LeanIR (ImpureProgram)
open FirTalos.Concrete FirTalos.Correctness
open FirBlueprint.Contracts.UnifiedFragment
open FirBlueprint.Targets.CapturedCorePrograms FirBlueprint.Targets.CapturedObjectFamilyPrograms
open FirBlueprint.Targets.CapturedRealAlgorithms
open FirBlueprint.Targets.UnifiedFragment.ArrayExtension
open private validationExternals from Fir.Validation.LCNF
open private Compiles from FirBlueprint.Targets.UnifiedArrayExtension

namespace FirBlueprint.Targets.UnifiedFragment.Static

set_option maxRecDepth 8192 in
theorem captures :
    check capturedAffineNat = true ∧ check capturedRecursiveLength = true ∧
    check capturedListSum = true := by
  constructor
  · cbv
  constructor <;> cbv

/-- Input specifications and a prior charge are absent. A returned
observation supplies a full runtime, a sharp threshold and a least
reserve. The store and physical operands can be chosen afterwards. -/
def RawExport (program : ImpureProgram) (entry : Name) (kinds : Array AbiKind)
    (result : AbiKind) : Prop :=
  ∃ symbolic target hosts, Compiles program symbolic target hosts ∧
    ∀ {runtime args fuel obs value}, Array.size args = kinds.size →
      runProgram fuel validationExternals program entry args runtime = .done obs →
      obs.outcome = .returned value →
      ∃ final bytes threshold, obs = ReturnedObservation final value ∧ threshold ≤ fuel ∧
        Captures.MeasuredReturn program entry args runtime final value threshold bytes ∧
        (∀ reserve, SafeInvocation fuel reserve program entry args runtime ↔ bytes ≤ reserve) ∧
        ∀ {initial w} {physical : List Wasm.Value},
          ExecutionState unifiedProvider runtime initial w bytes →
          ConstructorArgumentsRelated w kinds.toList physical.reverse args.toList →
          ConcreteExportTerminatesWith hosts.env target.wasmModule entry.toString initial physical
            (RefinedReturnPost final value result [])

theorem rawExport {program entry decl body kinds result}
    (checked : check program = true)
    (source : UnifiedProgram program entry)
    (found : program.findDecl? entry = some decl) (code : decl.value = .code body)
    (positive : 0 < decl.params.size)
    (parameters : declarationParameterKinds? program decl = some kinds)
    (kind : effectiveDeclarationResultKind? decl = some result) :
    RawExport program entry kinds result := by
  obtain ⟨sym, target, hosts, lowered, validated, adapted, resolved, agree⟩ :=
    unifiedNamedExecution source found code positive parameters kind
  refine ⟨sym, target, hosts, ⟨lowered, validated, adapted, resolved⟩, ?_⟩
  intro runtime args fuel obs value arity done returned
  have count := declarationParameterKinds?_size_of_some parameters
  have binds : ∃ env, bindParams decl.params args = .ok env := by
    simp [bindParams, arity, count]
  obtain ⟨env, bound⟩ := binds
  obtain ⟨final, bytes, execution, same⟩ :=
    unifiedExecution_of_guards source found code positive bound (guards checked _ _ _) done returned
  obtain ⟨n, lt, last, steps, finish⟩ := SourceFuel.done_iff.mp done
  have paid : Captures.MeasuredReturn program entry args runtime final value (n + 1) bytes := by
    apply Captures.MeasuredReturn.of_run_iff source found code positive bound execution
    intro f actual
    have raw := SourceFuel.result_iff (fuel := f) (actual := actual) steps finish
    rw [same] at raw
    exact raw
  exact ⟨final, bytes, n + 1, same, lt, paid, fun _ => paid.reserve_iff lt,
    fun state operands => (agree state bound operands execution).2⟩

set_option maxRecDepth 8192 in
theorem capturedReturns :
    RawExport capturedAffineNat ``sourceAffineNat #[.tobject, .tobject] .tobject ∧
    RawExport capturedRecursiveLength ``sourceRecursiveLength #[.tobject] .tobject ∧
    RawExport capturedListSum ``sourceListSum #[.tobject] .tobject := by
  exact ⟨rawExport captures.1 capturedAffineNat_unifiedProgram affineDecl.findDecl affineDecl.body
      (by decide) (by cbv) (by cbv),
    rawExport captures.2.1 capturedRecursiveLength_unifiedProgram recursiveLengthDecl.findDecl
      recursiveLengthDecl.body (by decide) (by cbv) (by cbv),
    rawExport captures.2.2 capturedListSum_unifiedProgram sumDecl.findDecl sumDecl.body
      (by decide) (by cbv) (by cbv)⟩

end FirBlueprint.Targets.UnifiedFragment.Static
