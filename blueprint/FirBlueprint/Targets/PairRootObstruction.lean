import FirBlueprint.Targets.PairInvariant
import FirBlueprint.Targets.PairInvoke
import FirBlueprint.Targets.PairPapBoundary
import FirBlueprint.Contracts.SuccessfulExport

/-!
Obstructions at the validated root of `PairProgram`: given any supported
`"main"` export of `q.source` with matching cached declarations and an
`LCNFEntryCondition` at the empty runtime and `q.parameters`, the actual
`spec.validatedCodeRoot` lands at `q.initialBody`, which steps unconditionally
via `PairInvoke.initialBody_step` while its opening partial-application `let`
is rejected by `PairPapBoundary`. Consequently, neither ordinary source
readiness, nor schema-indexed source readiness (for any constructor schema),
nor uniform current-step compiler admission can hold.
-/

set_option autoImplicit false

open Lean Lean.Compiler Fir.LeanIR.Impure Fir.Wasm Fir.Wasm.Concrete
open FirTalos FirTalos.Concrete FirTalos.Correctness

namespace FirBlueprint.Targets.UnifiedFragment.ReuseClosureExtension.PairProgram.Invocation

section RootObstruction

variable (q : Invocation)
  {ctx : Fir.Wasm.Context} {sym : Fir.Wasm.Module} {fn : Fir.Wasm.Function}
  {target : AdaptedModule} {hosts : FirTalos.Concrete.ResolvedHosts}
  {impl : ExternalImpl} {facts : ReuseCapacityFacts} {remaining : Nat}
  {initial : Wasm.Store Host} {witness : RefinementWitness}
  {params : List Wasm.Value}

private theorem sourceCodeState_eq_initialBody
    (spec : ConcreteSupportedExport q.source ctx (body q.steps) sym fn target hosts "main") :
    sourceCodeState ctx {} q.parameters (body q.steps) = q.initialBody := by
  simp [sourceCodeState, initialBody, spec.contextProgram]

private theorem initialBody_executeStep :
    executeStep impl q.initialBody = .next (q.counted 1 q.steps) := by
  simp [executeStep, q.initialBody_step]

/-- Any supported `"main"` export of `q.source` with a valid concrete entry
frame obstructs `ConcreteStructuredSourceReadyAt` at `q.initialBody`. -/
theorem initialBody_not_sourceReadyAt
    (spec : ConcreteSupportedExport q.source ctx (body q.steps) sym fn target hosts "main")
    (contextCaches : ctx.cachedDeclarations = cachedDeclarationNames q.source)
    (entry : FirBlueprint.Contracts.LCNFEntryCondition spec impl facts remaining {}
      q.parameters initial witness params) :
    ¬ ConcreteStructuredSourceReadyAt q.source sym target hosts impl q.initialBody := by
  intro ready
  have root := spec.validatedCodeRoot contextCaches entry.2
  rw [q.sourceCodeState_eq_initialBody spec] at root
  have safe := ready.code spec.toConcreteSupportedFunction rfl root q.initialBody_executeStep
  exact pap_not_sourceAdmissionSafeAt rfl (pap_not_reuseBudgetedDirectSupported rfl) safe

/-- Any supported `"main"` export of `q.source` with a valid concrete entry
frame obstructs `ConcreteStructuredSchemaSourceReadyAt` at `q.initialBody`
for every constructor schema. -/
theorem initialBody_not_schemaSourceReadyAt
    {schema : ConstructorSchema}
    (spec : ConcreteSupportedExport q.source ctx (body q.steps) sym fn target hosts "main")
    (contextCaches : ctx.cachedDeclarations = cachedDeclarationNames q.source)
    (entry : FirBlueprint.Contracts.LCNFEntryCondition spec impl facts remaining {}
      q.parameters initial witness params) :
    ¬ ConcreteStructuredSchemaSourceReadyAt schema q.source sym target hosts impl q.initialBody := by
  intro ready
  have root := spec.validatedCodeRoot contextCaches entry.2
  rw [q.sourceCodeState_eq_initialBody spec] at root
  have safe := ready.code spec.toConcreteSupportedFunction rfl root q.initialBody_executeStep
  exact pap_not_schemaSourceAdmissionSafeAt rfl safe

/-- Any supported `"main"` export of `q.source` with a valid concrete entry
frame obstructs uniform `ConcreteStructuredCompilerCurrentStepAdmission`. -/
theorem not_currentStepAdmission
    (spec : ConcreteSupportedExport q.source ctx (body q.steps) sym fn target hosts "main")
    (contextCaches : ctx.cachedDeclarations = cachedDeclarationNames q.source)
    (entry : FirBlueprint.Contracts.LCNFEntryCondition spec impl facts remaining {}
      q.parameters initial witness params) :
    ¬ ConcreteStructuredCompilerCurrentStepAdmission q.source sym target hosts impl := by
  intro admission
  have root := spec.validatedCodeRoot contextCaches entry.2
  rw [q.sourceCodeState_eq_initialBody spec] at root
  obtain ⟨_requiredBytes, step⟩ :=
    admission.code spec.toConcreteSupportedFunction rfl root q.initialBody_executeStep
  exact pap_not_codeStepAdmission rfl step

end RootObstruction

end FirBlueprint.Targets.UnifiedFragment.ReuseClosureExtension.PairProgram.Invocation
