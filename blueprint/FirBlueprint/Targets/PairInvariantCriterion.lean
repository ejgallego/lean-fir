import FirBlueprint.Targets.PairValidatedFocus
import FirBlueprint.Targets.PairInvariant
import FirBlueprint.Targets.PairProgramReturn
import FirTalos.ConcreteResumableWasm

open Lean Lean.Compiler Fir.Wasm Fir.Wasm.Concrete Fir.LeanIR.Impure
open Fir.LeanIR.InterpreterExamples FirTalos FirTalos.Concrete FirTalos.Correctness

namespace FirBlueprint.Targets.UnifiedFragment.ReuseClosureExtension.PairProgram.Invocation


variable (q : Invocation)

variable {sym : Fir.Wasm.Module} {impl : ExternalImpl} {target : AdaptedModule}
  {hosts : FirTalos.Concrete.ResolvedHosts}

/-- In the production source invariant laws the only remaining readiness
question after creation is at the saturated call itself. -/
theorem residual_laws_iff :
    ConcreteStructuredSourceInvariantLaws q.source sym target hosts impl q.Residual ↔
      ConcreteStructuredSourceReadyAt q.source sym target hosts impl (q.counted q.owners []) := by
  constructor
  · intro laws
    exact laws.ready (q.after_allocation (q.reaches_call impl))
  · intro ready
    refine ⟨?_, fun inv step => q.preserve inv step⟩
    intro s inv
    by_cases call : s = q.counted q.owners []
    · exact call.symm ▸ ready
    · exact q.off_call_ready inv call

/-- This criterion is exact even if the client chooses its own current-state
invariant with fewer states than the explicit residual one. -/
theorem invariant_after_creation_iff :
    (∃ inv, ConcreteStructuredSourceInvariantLaws q.source sym target hosts impl inv ∧
      inv (q.counted 1 q.steps)) ↔
    ConcreteStructuredSourceReadyAt q.source sym target hosts impl (q.counted q.owners []) := by
  constructor
  · rintro ⟨inv, laws, initial⟩
    have trace := q.countTrace_steps impl (rest := []) q.balanced
    rw [List.append_nil] at trace
    have forward {k a b} (steps : ExecSteps impl k a b) (ha : inv a) : inv b := by
      induction steps with
      | refl => exact ha
      | step head _ ih => exact ih (laws.preserved ha head)
    exact laws.ready (forward trace initial)
  · intro ready
    exact ⟨q.Residual, q.residual_laws_iff.mpr ready,
      .counts 1 q.steps (by decide) (by decide) q.balanced⟩

/-- No invariant containing the named start can skip readiness of the
actual entry body. This obstruction also applies to the canonical
hereditary readiness predicate. -/
theorem entry_obstruction
    (failed : ¬ ConcreteStructuredSourceReadyAt q.source sym target hosts impl q.initialBody) :
    (¬ ∃ inv, ConcreteStructuredSourceInvariantLaws q.source sym target hosts impl inv ∧
      inv q.start) ∧
    ¬ ConcreteStructuredReachablySourceReady q.source sym target hosts impl q.start := by
  have enter : executeStep impl q.start = .next q.initialBody := by
    simp [executeStep, q.start_step]
  constructor
  · rintro ⟨inv, laws, start⟩
    exact failed (laws.ready (laws.preserved start enter))
  · intro hereditary
    exact failed (hereditary (.step enter (.refl _)))

end FirBlueprint.Targets.UnifiedFragment.ReuseClosureExtension.PairProgram.Invocation
