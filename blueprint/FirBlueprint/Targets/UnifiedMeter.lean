import FirBlueprint.Targets.SourceMeter
import FirBlueprint.Targets.UnifiedDirectMeter
import FirBlueprint.Targets.UnifiedExternalMeter
import FirBlueprint.Targets.UnifiedRunPreservation

/-! Running the source interpreter and checking unified safety in one traversal. -/

open Lean Lean.Compiler Fir.Wasm Fir.Wasm.Concrete Fir.LeanIR.Impure
open Fir.LeanIR (ImpureProgram)
open FirTalos FirTalos.Concrete FirTalos.Correctness
open FirBlueprint.Contracts.UnifiedFragment
open FirBlueprint.Targets.SourceMeter
open private validationExternals from Fir.Validation.LCNF

namespace FirBlueprint.Targets.UnifiedFragment

def letCharge? (s : MachineState) (decl : LCNF.LetDecl .impure) : Option Nat :=
  match decl.value with
  | .fap name args =>
    match s.program.findDecl? name with
    | none => none
    | some target =>
      match target.value with
      | .code _ => some 0
      | .extern _ =>
        match evalArgs s.env args with
        | .error _ => none
        | .ok values => externalCharge? s.runtime name values
  | _ => directCharge? s decl

def localCharge? (s : MachineState) : Option Nat :=
  match s.control with
  | .code (.let decl _) => letCharge? s decl
  | .code (.inc id amount _ _ _) => if incrementFits s id amount then some 0 else none
  | _ => some 0

private theorem letCharge?_iff {s next : MachineState} {decl : LCNF.LetDecl .impure}
    {tail : LCNF.Code .impure} {cost : Nat}
    (control : s.control = .code (.let decl tail))
    (step : executeStep validationExternals s = .next next) :
    letCharge? s decl = some cost ↔ LetCharge s decl cost := by
  unfold letCharge? LetCharge
  cases binder : decl.value <;> try exact directCharge?_iff
  case fap name args _ =>
    dsimp only
    cases found : s.program.findDecl? name with
    | none => simp
    | some target =>
      dsimp only
      cases code : target.value with
      | code => simp [eq_comm]
      | extern =>
        cases operands : evalArgs s.env args with
        | error =>
          simp [executeStep, coreStep, control, evalLetValue, binder, operands,
            Bind.bind, Except.bind, fail] at step
        | ok values => simp [externalCharge?_iff]

theorem localCharge?_exact : Exact validationExternals localCharge? LocalCharge := by
  intro s next cost step
  unfold localCharge? LocalCharge
  cases ctrl : s.control with
  | code code =>
    cases code <;> try exact (show some 0 = some cost ↔ cost = 0 from by simp [eq_comm])
    case «let» => exact letCharge?_iff ctrl step
    case inc =>
      dsimp only
      split <;> rename_i h <;> rw [← incrementFits_iff] <;> simp [h, eq_comm]
  | _ => simp [eq_comm]

/-- On success the charge is the least reserve satisfying source safety at
this fuel. A rejected operation gives `none`. An accepted fault or exhausted
prefix retains the interpreter's exact result. -/
def measuredProgram (fuel : Nat) (program : ImpureProgram) (entry : Name)
    (args : Array Value) (runtime : RuntimeState := {}) : Option (RunResult × Nat) :=
  measure validationExternals localCharge? fuel (initialState program entry args runtime)

theorem measuredProgram_iff {fuel reserve program entry args runtime out} :
    (∃ bytes ≤ reserve, measuredProgram fuel program entry args runtime = some (out, bytes)) ↔
      runProgram fuel validationExternals program entry args runtime = out ∧
        SafeInvocation fuel reserve program entry args runtime := by
  constructor
  · rintro ⟨bytes, fits, result⟩
    exact ⟨run_eq result, (sufficient_iff localCharge?_exact result).mpr fits⟩
  · rintro ⟨rfl, safe⟩
    exact (safe_iff localCharge?_exact).mp safe

/-- A single source computation supplies both the successful run and the
resource evidence used by the compiled export theorem. -/
theorem unifiedMeasuredPreservation {program entry decl body paramKinds resultKind}
    (source : UnifiedProgram program entry)
    (found : program.findDecl? entry = some decl) (code : decl.value = .code body)
    (positive : 0 < decl.params.size)
    (parameters : declarationParameterKinds? program decl = some paramKinds)
    (result : effectiveDeclarationResultKind? decl = some resultKind) :
    ∃ symbolic target hosts, lowerSupported program = .ok symbolic ∧ validateModule symbolic = .ok () ∧
      FirTalos.adapt symbolic = .ok target ∧ FirTalos.Concrete.resolveHosts symbolic = .ok hosts ∧
      ∀ {runtime initial w bytes args env fuel obs value} {physical : List Wasm.Value},
        ExecutionState unifiedProvider runtime initial w bytes →
        bindParams decl.params args = .ok env →
        ConstructorArgumentsRelated w paramKinds.toList physical.reverse args.toList →
        measuredProgram fuel program entry args runtime = some (.done obs, bytes) →
        obs.outcome = .returned value →
        ∃ final, obs = ReturnedObservation final value ∧
          ConcreteExportTerminatesWith hosts.env target.wasmModule entry.toString initial physical
            (RefinedReturnPost final value resultKind []) := by
  obtain ⟨symbolic, target, hosts, lowered, validated, adapted, resolved, preserve⟩ :=
    unifiedRunPreservation source found code positive parameters result
  refine ⟨symbolic, target, hosts, lowered, validated, adapted, resolved, ?_⟩
  intro runtime initial w bytes args env fuel obs value physical state bound operands measured returned
  obtain ⟨done, safe⟩ := measuredProgram_iff.mp ⟨bytes, Nat.le_refl _, measured⟩
  exact preserve state bound operands safe done returned

end FirBlueprint.Targets.UnifiedFragment
