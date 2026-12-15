import FirBlueprint.Targets.ObjectBoundaryReached
import FirBlueprint.Targets.PairPapBoundary
import FirBlueprint.Contracts.SuccessfulExport
import FirTalos.ConcreteResumableWasm

/-!
Root-entry admission obstructions for `ObjectBoundary.Shape`.

At the opening partial-application binding `capture` of `s.code` (reached at
`s.entryBody a b` after one step from `s.start a b`), none of the current-step
or source-readiness admission predicates—ordinary or schema-indexed—can hold.
Unlike the saturation failure at `s.atCall a b` (which depends on
`s.taggedParam = true ∨ s.taggedBinder = true`), this obstruction holds
unconditionally for all four `Shape` variants, all payloads `a b : UInt64`, and
every `ExternalImpl`, given any supported export of `s.source` for `s.code`
with matching context caches and an `LCNFEntryCondition`.
-/

set_option autoImplicit false

open Lean Lean.Compiler Fir.Wasm Fir.Wasm.Concrete Fir.LeanIR.InterpreterExamples Fir.LeanIR.Impure
open FirTalos FirTalos.Concrete FirTalos.Correctness
open FirBlueprint.Contracts FirBlueprint.Targets.UnifiedFragment.ReuseClosureExtension
open PairProgram

namespace FirBlueprint.Targets.UnifiedFragment.ReuseClosureExtension.ObjectBoundary.Shape

section CodeObstruction

variable (s : Shape)
  {ctx : Fir.Wasm.Context} {sym : Fir.Wasm.Module} {impl : ExternalImpl}
  {result : AbiKind} {facts : ReuseCapacityFacts}
  {runtime : RuntimeState} {env : Env} {cost : Nat} {state : MachineState}
  {schema : ConstructorSchema}

/-- The opening partial-application binding `capture` of `s.code` is never
admitted by `ConcreteStructuredCodeStepAdmission`, for any `Shape` and context. -/
theorem code_not_codeStepAdmission :
    ¬ ConcreteStructuredCodeStepAdmission ctx sym impl result facts runtime env cost s.code :=
  Invocation.pap_not_codeStepAdmission rfl

/-- The opening partial-application binding `capture` of `s.code` is never
admitted by `ConcreteStructuredSourceAdmissionSafeAt`, for any `Shape` and
context. -/
theorem code_not_sourceAdmissionSafeAt :
    ¬ ConcreteStructuredSourceAdmissionSafeAt ctx sym impl result facts runtime env state s.code :=
  Invocation.pap_not_sourceAdmissionSafeAt rfl (Invocation.pap_not_reuseBudgetedDirectSupported rfl)

/-- Schema-aware step admission likewise rejects `s.code` for every
`ConstructorSchema`, `Shape`, and context. -/
theorem code_not_schemaCodeStepAdmission :
    ¬ ConcreteStructuredSchemaCodeStepAdmission schema ctx sym impl result facts runtime env cost
      s.code :=
  Invocation.pap_not_schemaCodeStepAdmission rfl

/-- Schema-aware source admission safety likewise rejects `s.code` for every
`ConstructorSchema`, `Shape`, and context. -/
theorem code_not_schemaSourceAdmissionSafeAt :
    ¬ ConcreteStructuredSchemaSourceAdmissionSafeAt schema ctx sym impl result facts runtime env
      state s.code :=
  Invocation.pap_not_schemaSourceAdmissionSafeAt rfl

end CodeObstruction

section RootObstruction

variable (s : Shape) (a b : UInt64)
  {ctx : Fir.Wasm.Context} {sym : Fir.Wasm.Module} {fn : Fir.Wasm.Function}
  {target : AdaptedModule} {hosts : FirTalos.Concrete.ResolvedHosts}
  {exportName : String}
  {impl : ExternalImpl} {facts : ReuseCapacityFacts} {remaining : Nat}
  {initial : Wasm.Store Host} {witness : RefinementWitness}
  {params : List Wasm.Value}

private theorem sourceCodeState_eq_entryBody
    (spec : ConcreteSupportedExport s.source ctx s.code sym fn target hosts exportName) :
    sourceCodeState ctx {} (pair a b).parameters s.code = s.entryBody a b := by
  simp [sourceCodeState, entryBody, spec.contextProgram]

private theorem start_executeStep :
    executeStep impl (s.start a b) = .next (s.entryBody a b) := by
  simp [executeStep, s.start_step a b]

private theorem entryBody_executeStep :
    executeStep impl (s.entryBody a b) = .next (s.atCall a b) := by
  simp [executeStep, s.entryBody_step a b]

private theorem entryBody_evaluates :
    ExecEvaluates impl (s.entryBody a b)
      (ReturnedObservation (pair a b).consumed (.object (.tagged b))) := by
  have steps : ExecSteps impl 7 (s.start a b) (s.finished a b) := s.source_steps a b impl
  cases steps with
  | step hFirst hRest =>
    rw [s.start_executeStep a b] at hFirst
    cases hFirst
    exact ⟨6, s.finished a b, hRest, by simp [executeStep, s.coreStep_finished a b, pair,
      Invocation.answer, Invocation.right]⟩

private theorem entry_invariant_obstruction
    (failed : ¬ ConcreteStructuredSourceReadyAt s.source sym target hosts impl (s.entryBody a b)) :
    (¬ ∃ inv, ConcreteStructuredSourceInvariantLaws s.source sym target hosts impl inv ∧
      inv (s.start a b)) ∧
    ¬ ConcreteStructuredReachablySourceReady s.source sym target hosts impl (s.start a b) := by
  have enter : executeStep impl (s.start a b) = .next (s.entryBody a b) :=
    s.start_executeStep a b
  constructor
  · rintro ⟨inv, laws, start⟩
    exact failed (laws.ready (laws.preserved start enter))
  · intro hereditary
    exact failed (hereditary (.step enter (.refl _)))

private theorem start_schemaSourceStep (schema : ConstructorSchema) :
    ConstructorSchema.SourceStep impl (s.start a b) (s.entryBody a b) schema schema := by
  refine .preserved (s.start_executeStep a b) ?_
  rintro ⟨_, h⟩
  simp [ConstructorSchema.DirectLetShapeAt, start, initialState] at h

/-- Any supported export of `s.source` at `s.code` with matching context caches
and a valid concrete entry frame obstructs `ConcreteStructuredSourceReadyAt` at
`s.entryBody a b`, unconditionally across all four `Shape` variants. -/
theorem entryBody_not_sourceReadyAt
    (spec : ConcreteSupportedExport s.source ctx s.code sym fn target hosts exportName)
    (contextCaches : ctx.cachedDeclarations = cachedDeclarationNames s.source)
    (entry : LCNFEntryCondition spec impl facts remaining {} (pair a b).parameters
      initial witness params) :
    ¬ ConcreteStructuredSourceReadyAt s.source sym target hosts impl (s.entryBody a b) := by
  intro ready
  have root := spec.validatedCodeRoot contextCaches entry.2
  rw [s.sourceCodeState_eq_entryBody a b spec] at root
  have safe := ready.code spec.toConcreteSupportedFunction rfl root (s.entryBody_executeStep a b)
  exact s.code_not_sourceAdmissionSafeAt safe

/-- Any supported export of `s.source` at `s.code` with matching context caches
and a valid concrete entry frame obstructs `ConcreteStructuredSchemaSourceReadyAt`
at `s.entryBody a b` for every constructor schema. -/
theorem entryBody_not_schemaSourceReadyAt
    {schema : ConstructorSchema}
    (spec : ConcreteSupportedExport s.source ctx s.code sym fn target hosts exportName)
    (contextCaches : ctx.cachedDeclarations = cachedDeclarationNames s.source)
    (entry : LCNFEntryCondition spec impl facts remaining {} (pair a b).parameters
      initial witness params) :
    ¬ ConcreteStructuredSchemaSourceReadyAt schema s.source sym target hosts impl
      (s.entryBody a b) := by
  intro ready
  have root := spec.validatedCodeRoot contextCaches entry.2
  rw [s.sourceCodeState_eq_entryBody a b spec] at root
  have safe := ready.code spec.toConcreteSupportedFunction rfl root (s.entryBody_executeStep a b)
  exact s.code_not_schemaSourceAdmissionSafeAt safe

/-- Any supported export of `s.source` at `s.code` with matching context caches
and a valid concrete entry frame obstructs uniform
`ConcreteStructuredCompilerCurrentStepAdmission`. -/
theorem not_currentStepAdmission
    (spec : ConcreteSupportedExport s.source ctx s.code sym fn target hosts exportName)
    (contextCaches : ctx.cachedDeclarations = cachedDeclarationNames s.source)
    (entry : LCNFEntryCondition spec impl facts remaining {} (pair a b).parameters
      initial witness params) :
    ¬ ConcreteStructuredCompilerCurrentStepAdmission s.source sym target hosts impl := by
  intro admission
  have root := spec.validatedCodeRoot contextCaches entry.2
  rw [s.sourceCodeState_eq_entryBody a b spec] at root
  obtain ⟨_requiredBytes, step⟩ :=
    admission.code spec.toConcreteSupportedFunction rfl root (s.entryBody_executeStep a b)
  exact s.code_not_codeStepAdmission step

/-- Consolidated root-entry obstruction for `ObjectBoundary.Shape`, parallel to
`PairProgram.Invocation.creation_boundary` without requiring
`checkUnifiedCompilation`. The entry body evaluates cleanly to the supplied tag
`b`, while the opening PAP capture unconditionally obstructs current-step
admission, ordinary and schema-indexed source readiness at `s.entryBody a b`,
ordinary and schema-indexed source invariants from `s.start a b`, and hereditary
source readiness from `s.start a b`—even when `s.taggedParam = false` and
`s.taggedBinder = false`. -/
theorem entry_creation_boundary
    (spec : ConcreteSupportedExport s.source ctx s.code sym fn target hosts exportName)
    (contextCaches : ctx.cachedDeclarations = cachedDeclarationNames s.source)
    (entry : LCNFEntryCondition spec impl facts remaining {} (pair a b).parameters
      initial witness params) :
    ExecEvaluates impl (s.entryBody a b)
      (ReturnedObservation (pair a b).consumed (.object (.tagged b))) ∧
    (¬ ConcreteStructuredCompilerCurrentStepAdmission s.source sym target hosts impl) ∧
    (¬ ConcreteStructuredSourceReadyAt s.source sym target hosts impl (s.entryBody a b)) ∧
    (∀ schema, ¬ ConcreteStructuredSchemaSourceReadyAt schema s.source sym target hosts impl
      (s.entryBody a b)) ∧
    (¬ ∃ inv, ConcreteStructuredSourceInvariantLaws s.source sym target hosts impl inv ∧
      inv (s.start a b)) ∧
    (¬ ConcreteStructuredReachablySourceReady s.source sym target hosts impl (s.start a b)) ∧
    (¬ ∃ inv, ConcreteStructuredSchemaSourceInvariantLaws s.source sym target hosts impl inv ∧
      ∃ schema, inv (s.start a b) schema) := by
  have failed := s.entryBody_not_sourceReadyAt a b spec contextCaches entry
  have schemaFailed : ∀ schema,
      ¬ ConcreteStructuredSchemaSourceReadyAt schema s.source sym target hosts impl
        (s.entryBody a b) :=
    fun _ => s.entryBody_not_schemaSourceReadyAt a b spec contextCaches entry
  obtain ⟨noInv, noReach⟩ := s.entry_invariant_obstruction a b failed
  refine ⟨s.entryBody_evaluates a b, s.not_currentStepAdmission a b spec contextCaches entry,
    failed, schemaFailed, noInv, noReach, ?_⟩
  rintro ⟨inv, laws, schema, startInv⟩
  exact schemaFailed schema (laws.ready (laws.preserved startInv (s.start_schemaSourceStep a b schema)))

end RootObstruction

end FirBlueprint.Targets.UnifiedFragment.ReuseClosureExtension.ObjectBoundary.Shape
