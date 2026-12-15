import FirBlueprint.Targets.PapScanModule
import FirBlueprint.Targets.PapScanTables
import FirBlueprint.Targets.PapScanMinimal
import FirBlueprint.Targets.PairValidatedFocus
import FirBlueprint.Targets.PairScheduleMultiplicity

open FirTalos FirTalos.Concrete FirTalos.Correctness Fir.Wasm.Concrete
open Lean Lean.Compiler Fir.Wasm Fir.LeanIR.Impure
open Fir.LeanIR (ImpureProgram)

namespace FirBlueprint.Targets.UnifiedFragment.ReuseClosureExtension.PapTargets

open PairProgram PairProgram.Invocation

/-- Tie the scanner to both code generation and every reached source focus
after allocation. A strict reduction in the import count preserves the
projection's target index and the capture descriptor. -/
theorem filtered_lowering_and_admission (q : Invocation) :
    lowerSupported q.source = .ok q.symbolicModule ∧
    lowerSupportedWithClosureTargets q.source (targets q.source) = .ok (pairModule q) ∧
    (pairModule q).imports.size + 4 = q.symbolicModule.imports.size ∧
    ClosureDispatchTable.lookup? (pairModule q).closureDispatch 0 = some `project ∧
    (pairModule q).closureDescriptors = q.symbolicModule.closureDescriptors ∧
    ∀ impl facts k s code, ExecSteps impl (k + 2) q.start s → s.control = .code code →
      ConcreteStructuredSourceAdmissionSafeAt (q.selectedContext (targets q.source))
        (pairModule q) impl .tobject facts s.runtime s.env s code ∧
      ConcreteStructuredFiniteRuntimeSafeAt (q.selectedContext (targets q.source))
        s.runtime s.env code := by
  obtain ⟨ordinary, count⟩ := q.lowered_schedule_exact
  refine ⟨ordinary, pairModule_lowered q, ?_, pairModule_closureDispatch_lookup_zero q, ?_, ?_⟩
  · rw [count, pairModule_imports_size_eq]
    omega
  · rw [pairModule_closureDescriptors, q.symbolicModule_closureDescriptors]
  · intro impl facts
    exact (q.reachable_admission_iff _ impl (pairModule q) facts).mpr
      (papCoverage_targets q.source)

/-- Of the filters admitting every reached post-allocation focus, those
excluding the caller yield exactly the same declaration row as the scan.
The ordering and multiplicity of the supplied names do not matter. -/
theorem minimal_context_iff (q : Invocation) (names : Array Name)
    (impl : ExternalImpl) (sym : Fir.Wasm.Module) (facts : ReuseCapacityFacts) :
    (q.selectedContext names).closureCandidates? = some (candidates q.source) ↔
      `main ∉ names ∧
      ∀ k s code, ExecSteps impl (k + 2) q.start s → s.control = .code code →
        ConcreteStructuredSourceAdmissionSafeAt (q.selectedContext names) sym impl .tobject
          facts s.runtime s.env s code ∧
        ConcreteStructuredFiniteRuntimeSafeAt (q.selectedContext names) s.runtime s.env code := by
  rw [q.reachable_admission_iff, q.coverage_iff, candidates_pairInvocation]
  change some ([project q.first, entry q.steps].toArray.filter fun d => names.contains d.name) =
    some #[project q.first] ↔ _
  have apart : project q.first ≠ entry q.steps := by
    intro eq
    have := congrArg (·.name) eq
    exact (by decide : (`project : Name) ≠ `main) this
  have name1 : (project q.first).name = `project := rfl
  have name2 : (entry q.steps).name = `main := rfl
  rw [Option.some.injEq, List.filter_toArray]
  by_cases a : `main ∈ names <;> by_cases b : `project ∈ names <;>
    simp [name1, name2, a, b, Ne.symm apart]

end FirBlueprint.Targets.UnifiedFragment.ReuseClosureExtension.PapTargets
