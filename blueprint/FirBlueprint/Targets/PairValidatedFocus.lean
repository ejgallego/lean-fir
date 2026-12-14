import FirBlueprint.Targets.PairResidualAdmission
import FirBlueprint.Targets.PairCallContext
import FirBlueprint.Targets.PairSupportedRows
import FirBlueprint.Targets.PairInvariant
import FirBlueprint.Targets.PairProgramReturn
import FirTalos.ConcreteResumableWasm

open Lean Lean.Compiler Fir.Wasm Fir.Wasm.Concrete Fir.LeanIR.Impure
open Fir.LeanIR.InterpreterExamples FirTalos FirTalos.Concrete FirTalos.Correctness

namespace FirBlueprint.Targets.UnifiedFragment.ReuseClosureExtension.PairProgram.Invocation


variable (q : Invocation)

variable {ctx : Fir.Wasm.Context} {sym : Fir.Wasm.Module} {impl : ExternalImpl}
  {facts : ReuseCapacityFacts} {s : MachineState} {code bodyCode : LCNF.Code .impure}
  {fn : Fir.Wasm.Function} {target : AdaptedModule} {hosts : FirTalos.Concrete.ResolvedHosts}

/-- On an aligned residual focus, the only table conditions that survive
source admission concern the unique closure-application state. -/
theorem focus_iff (inv : q.Residual s) (control : s.control = .code code)
    (spec : ConcreteSupportedFunction q.source ctx bodyCode sym fn target hosts)
    (aligned : ConcreteStructuredAlignedValidationState q.source ctx spec.sourceResultKind code) :
    ConcreteStructuredSourceAdmissionSafeAt ctx sym impl spec.sourceResultKind facts
      s.runtime s.env s code ↔
    (s = q.counted q.owners [] →
      (∀ d ∈ (ctx.closureCandidates?.getD ctx.program.decls).toList,
        d ∈ ctx.program.decls.toList) ∧
      project q.first ∈ (ctx.closureCandidates?.getD ctx.program.decls).toList) := by
  obtain ⟨kind, rows⟩ := q.supported_rows spec
  rw [kind] at aligned ⊢
  rw [q.residual_admission_iff inv control]
  by_cases atCall : s = q.counted q.owners []
  · subst s
    cases Control.code.inj control
    have locals : ctx.localKinds = functionBindings (entryRow q.steps) := by
      rcases rows with ⟨_, _, _, projectLocals⟩ | ⟨_, _, _, entryLocals⟩
      · exact False.elim (q.localKinds_ne_projectRow aligned projectLocals)
      · exact entryLocals
    rw [q.resolution_iff spec.contextProgram locals]
  · simp [atCall]

/-- At every other focus even an unspecified candidate table suffices
for the production readiness judgment. -/
theorem off_call_ready (inv : q.Residual s) (other : s ≠ q.counted q.owners []) :
    ConcreteStructuredSourceReadyAt q.source sym target hosts impl s := by
  constructor
  intro context fnCode function spec labels entryRuntime sourceRuntime entryStore targetStore
    entryWitness witness functionResult expected facts remaining sourceEnv sourceCode targetLocals
    targetCode after physical active related step
  have focus := related.core.core.focus
  have aligned := related.core.validation
  rw [← active] at aligned ⊢
  rw [← focus.sourceRuntimeEq, ← focus.sourceEnvEq]
  exact (q.focus_iff inv focus.sourceControlEq spec aligned).mpr fun eq => (other eq).elim

theorem unfiltered_focus (inv : q.Residual s) (control : s.control = .code code)
    (spec : ConcreteSupportedFunction q.source ctx bodyCode sym fn target hosts)
    (aligned : ConcreteStructuredAlignedValidationState q.source ctx spec.sourceResultKind code)
    (allRows : ctx.closureCandidates? = none) :
    ConcreteStructuredSourceAdmissionSafeAt ctx sym impl spec.sourceResultKind facts
      s.runtime s.env s code := by
  apply (q.focus_iff inv control spec aligned).mpr
  intro _
  rw [allRows, spec.contextProgram]
  exact ⟨fun _ h => h, by simp [source, program]⟩

/-- A test on the source sites is necessary and sufficient for admission
and finite runtime safety of *all* code encountered after creation. The
reverse implication uses a reached state, not just an invariant case. -/
theorem reachable_admission_iff (names : Array Name) (impl : ExternalImpl)
    (sym : Fir.Wasm.Module) (facts : ReuseCapacityFacts) :
    (∀ k s code, ExecSteps impl (k + 2) q.start s → s.control = .code code →
      ConcreteStructuredSourceAdmissionSafeAt (q.selectedContext names) sym impl .tobject
        facts s.runtime s.env s code ∧
      ConcreteStructuredFiniteRuntimeSafeAt (q.selectedContext names) s.runtime s.env code) ↔
    PapCoverage q.source (some names) := by
  constructor
  · intro admits
    exact (q.call_admission_iff names (sym := sym) (impl := impl) (facts := facts)).mp
      (admits _ _ _ (q.reaches_call impl) rfl).1
  · intro covers k s code steps control
    have inv := q.after_allocation steps
    exact ⟨q.filtered_admission covers inv control, q.residual_finite inv control⟩

end FirBlueprint.Targets.UnifiedFragment.ReuseClosureExtension.PairProgram.Invocation
