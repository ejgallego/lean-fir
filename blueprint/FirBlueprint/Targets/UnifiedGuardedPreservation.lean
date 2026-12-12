import FirBlueprint.Targets.UnifiedMeasuredExecution

/-! Exact remaining hypotheses for recovery from a raw source return.
A caller can establish these independently of the allocation charge. -/

open Lean Lean.Compiler Fir.Wasm Fir.Wasm.Concrete Fir.LeanIR.Impure
open Fir.LeanIR (ImpureProgram)
open FirTalos FirTalos.Concrete FirTalos.Correctness
open FirBlueprint.Contracts.UnifiedFragment
open FirBlueprint.Targets.SourceSafety
open private validationExternals from Fir.Validation.LCNF

namespace FirBlueprint.Targets.UnifiedFragment

variable {program : ImpureProgram} {entry : Name} {decl : LCNF.Decl .impure}
  {body : LCNF.Code .impure} {args : Array Value} {runtime : RuntimeState}
  {env : Env} {value : Value} {fuel bytes : Nat} {obs : Observation}

theorem GuardsHold.of_measured
    (measured : measuredProgram fuel program entry args runtime = some (.done obs, bytes))
    (returned : obs.outcome = .returned value) :
    GuardsHold (initialState program entry args runtime) := by
  obtain ⟨done, safe⟩ := measuredProgram_iff.mp ⟨bytes, Nat.le_refl _, measured⟩
  have runner : GuardedRun validationExternals LocalCharge obs fuel bytes
      (initialState program entry args runtime) := ⟨done, ⟨value, returned⟩, safe⟩
  intro count current next path head
  obtain ⟨_, _, _, _, rest⟩ := runner.suffix path
  obtain ⟨_, _, _, charge, _, _⟩ := rest.advance head
  exact charge.guard

/-- On a raw return the four guards characterize success of the
meter. This equivalence has no allocation or representability premise. -/
theorem guards_iff_measured
    (source : UnifiedProgram program entry) (found : program.findDecl? entry = some decl)
    (code : decl.value = .code body) (positive : 0 < decl.params.size)
    (bound : bindParams decl.params args = .ok env)
    (done : runProgram fuel validationExternals program entry args runtime = .done obs)
    (returned : obs.outcome = .returned value) :
    GuardsHold (initialState program entry args runtime) ↔
      ∃ bytes, measuredProgram fuel program entry args runtime = some (.done obs, bytes) := by
  constructor
  · intro guard
    obtain ⟨final, bytes, execution, same⟩ :=
      unifiedExecution_of_guards source found code positive bound guard done returned
    exact ⟨bytes, (unifiedMeasured_atFuel_iff source found code positive bound returned).mpr
      ⟨done, final, execution, same⟩⟩
  · rintro ⟨_, measured⟩
    exact GuardsHold.of_measured measured returned

/-- A rejected return has a reachable, advancing source step where
one of the four guards fails. This witness precludes all reserves. -/
theorem rejected_iff
    (source : UnifiedProgram program entry) (found : program.findDecl? entry = some decl)
    (code : decl.value = .code body) (positive : 0 < decl.params.size)
    (bound : bindParams decl.params args = .ok env)
    (done : runProgram fuel validationExternals program entry args runtime = .done obs)
    (returned : obs.outcome = .returned value) :
    measuredProgram fuel program entry args runtime = none ↔
      ∃ count current next, ExecSteps validationExternals count
        (initialState program entry args runtime) current ∧
        executeStep validationExternals current = .next next ∧ ¬ StepGuard current := by
  have equiv := guards_iff_measured source found code positive bound done returned
  have neg := not_congr equiv
  unfold GuardsHold at neg
  push Not at neg
  rw [neg]
  cases eq : measuredProgram fuel program entry args runtime with
  | none => simp
  | some p =>
    obtain ⟨result, cost⟩ := p
    have same := (SourceMeter.run_eq eq).symm.trans done
    subst result
    simp

/-- Fix the compiled export before the invocation. On a guarded raw
return, recover the full runtime and least sufficient charge. Each
represented initial store with that much room runs to the same return
relation. The charge need not fit any store for the source conclusions. -/
theorem unifiedGuardedPreservation {paramKinds resultKind}
    (source : UnifiedProgram program entry)
    (found : program.findDecl? entry = some decl) (code : decl.value = .code body)
    (positive : 0 < decl.params.size)
    (parameters : declarationParameterKinds? program decl = some paramKinds)
    (result : effectiveDeclarationResultKind? decl = some resultKind) :
    ∃ symbolic target hosts, lowerSupported program = .ok symbolic ∧ validateModule symbolic = .ok () ∧
      FirTalos.adapt symbolic = .ok target ∧ FirTalos.Concrete.resolveHosts symbolic = .ok hosts ∧
      ∀ {runtime args env fuel obs value},
        bindParams decl.params args = .ok env →
        GuardsHold (initialState program entry args runtime) →
        runProgram fuel validationExternals program entry args runtime = .done obs →
        obs.outcome = .returned value →
        ∃ final bytes, obs = ReturnedObservation final value ∧
          measuredProgram fuel program entry args runtime = some (.done obs, bytes) ∧
          (∀ reserve, SafeInvocation fuel reserve program entry args runtime ↔ bytes ≤ reserve) ∧
          ∀ {initial w} {physical : List Wasm.Value},
            ExecutionState unifiedProvider runtime initial w bytes →
            ConstructorArgumentsRelated w paramKinds.toList physical.reverse args.toList →
            ConcreteExportTerminatesWith hosts.env target.wasmModule entry.toString initial physical
              (RefinedReturnPost final value resultKind []) := by
  obtain ⟨sym, target, hosts, lowered, validated, adapted, resolved, agree⟩ :=
    unifiedNamedExecution source found code positive parameters result
  refine ⟨sym, target, hosts, lowered, validated, adapted, resolved, ?_⟩
  intro runtime args env fuel obs value bound guard done returned
  obtain ⟨final, bytes, execution, same⟩ :=
    unifiedExecution_of_guards source found code positive bound guard done returned
  have measured := (unifiedMeasured_atFuel_iff (bytes := bytes)
    source found code positive bound returned).mpr ⟨done, final, execution, same⟩
  exact ⟨final, bytes, same, measured, fun _ => SourceMeter.sufficient_iff localCharge?_exact measured,
    fun state operands => (agree state bound operands execution).2⟩

end FirBlueprint.Targets.UnifiedFragment
