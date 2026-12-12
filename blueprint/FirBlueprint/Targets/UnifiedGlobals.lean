import FirBlueprint.Targets.UnifiedFragmentExecution
import FirTalos.ConcreteReuseCapacityCorrectness

/-! No operation in the unified body language can publish a lazy global.
The source named-entry protocol publishes outside the body. -/

open Lean Fir.LeanIR.Impure Fir.Wasm.Concrete
open FirTalos.Concrete

namespace FirBlueprint.Targets.UnifiedFragment

theorem UnifiedLetExecution.globals {program runtime env decl middle value cost}
    (step : UnifiedLetExecution program runtime env decl middle value cost) :
    middle.globals = runtime.globals := by
  cases step with
  | lit => exact literal_preserves_globals _ _
  | ctor _ _ allocated => exact allocCtor_preserves_globals allocated
  | box _ _ boxed => exact box_preserves_globals boxed
  | proj | unbox | natExternal | arrayExternal => rfl

theorem UnifiedExecutionBudget.globals {program joins runtime env code final outcome bytes}
    (execution : UnifiedExecutionBudget program joins runtime env code final outcome bytes) :
    final.globals = runtime.globals := by
  induction execution with
  | ret | jump => rfl
  | letBind step _ ih => exact ih.trans step.globals
  | cases _ _ ih | pass _ _ ih => exact ih
  | call _ _ _ _ _ _ _ first last | «catch» _ _ first last => exact last.trans first
  | inc _ changed _ _ ih =>
    unfold incValue at changed
    apply ih.trans
    split at changed <;> try contradiction
    · exact (incLocation_runtimeAux changed).globals
    · cases changed
      rfl
  | dec _ changed _ ih => exact ih.trans (decValue_runtimeAux changed).globals

/-- After a miss, the postcondition for the body excludes refinement of
the published runtime. Even changing the witness cannot repair this. -/
theorem UnifiedExecutionBudget.excludesPublication {program joins runtime env code final value bytes}
    {entry : Name} {kind : Fir.Wasm.AbiKind} {stack results : List Wasm.Value} {store : Wasm.Store Host}
    (execution : UnifiedExecutionBudget program joins runtime env code final (.returned value) bytes)
    (miss : findGlobal? runtime.globals entry = none)
    (body : RefinedReturnPost final value kind stack store results) :
    ¬ ∃ witness, ConcreteRuntimeRel store.host.runtime witness (final.setGlobal entry value) := by
  obtain ⟨_, _, related, _⟩ := body
  rintro ⟨_, published⟩
  obtain ⟨slot, lane, found, initialized, _⟩ :=
    published.globals.semanticToConcrete entry value (by
      simp [RuntimeState.setGlobal, insertGlobal, findGlobal?])
  obtain ⟨_, present, _⟩ :=
    related.globals.concreteToSemantic entry slot lane found initialized
  rw [execution.globals, miss] at present
  contradiction

end FirBlueprint.Targets.UnifiedFragment
